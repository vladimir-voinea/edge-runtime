use std::collections::HashMap;
use std::convert::Infallible;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use anyhow::{anyhow, bail, Context, Error};
use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};
use deno_core::serde_json::{self, json};
use ext_workers::context::{
  UserWorkerMsgs, UserWorkerRuntimeOpts, WorkerContextInitOpts,
  WorkerRuntimeOpts,
};
use hmac::{Hmac, Mac};
use hyper_v014::body::to_bytes;
use hyper_v014::header::{
  CONNECTION, CONTENT_LENGTH, HOST, TE, TRANSFER_ENCODING, UPGRADE,
};
use hyper_v014::service::{make_service_fn, service_fn};
use hyper_v014::{Body, Request, Response, Server, StatusCode, Uri};
use log::{error, info, warn};
use reqwest_v011::Client;
use sha2::Sha256;
use tokio::net::{TcpListener, TcpStream};
use tokio::process::{Child, Command};
use tokio::sync::{mpsc, oneshot, Mutex};
use tokio::time::{sleep, timeout};
use tokio_util::sync::CancellationToken;

use crate::server::ServerFlags;
use crate::worker;
use crate::worker::pool::WorkerPoolPolicy;
use crate::worker::TerminationToken;

const FUNCTIONS_PREFIX: &str = "/functions/v1";
const DEFAULT_POOL_SIZE: usize = 1;
const DEFAULT_STARTUP_TIMEOUT_MS: u64 = 5_000;
const DEFAULT_REQUEST_TIMEOUT_MS: u64 = 60_000;
const DEFAULT_PROTOCOL: &str = "http";
const SUPABASE_ENV_KEYS: &[&str] = &[
  "SUPABASE_URL",
  "SUPABASE_ANON_KEY",
  "SUPABASE_SERVICE_ROLE_KEY",
  "SUPABASE_DB_URL",
];

type HmacSha256 = Hmac<Sha256>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionRuntime {
  Deno,
  Process,
}

impl FunctionRuntime {
  fn parse(value: &str) -> Result<Self, Error> {
    match value {
      "deno" => Ok(Self::Deno),
      "process" => Ok(Self::Process),
      value => bail!("unsupported function runtime `{}`", value),
    }
  }
}

#[derive(Debug, Clone)]
pub struct FunctionConfig {
  pub enabled: bool,
  pub verify_jwt: bool,
  pub runtime: FunctionRuntime,
  pub protocol: String,
  pub command: Vec<String>,
  pub cwd: Option<PathBuf>,
  pub pool_size: usize,
  pub startup_timeout_ms: u64,
  pub request_timeout_ms: u64,
  pub import_map: Option<PathBuf>,
  pub entrypoint: Option<PathBuf>,
  pub static_files: Vec<String>,
  pub env: HashMap<String, String>,
}

impl Default for FunctionConfig {
  fn default() -> Self {
    Self {
      enabled: true,
      verify_jwt: true,
      runtime: FunctionRuntime::Deno,
      protocol: DEFAULT_PROTOCOL.to_string(),
      command: Vec::new(),
      cwd: None,
      pool_size: DEFAULT_POOL_SIZE,
      startup_timeout_ms: DEFAULT_STARTUP_TIMEOUT_MS,
      request_timeout_ms: DEFAULT_REQUEST_TIMEOUT_MS,
      import_map: None,
      entrypoint: None,
      static_files: Vec::new(),
      env: HashMap::new(),
    }
  }
}

#[derive(Debug, Clone, Default)]
pub struct FunctionsConfig {
  pub functions: HashMap<String, FunctionConfig>,
}

#[derive(Debug, Clone)]
enum ConfigSection {
  None,
  Function(String),
  FunctionEnv(String),
}

impl FunctionsConfig {
  pub fn from_file(path: impl AsRef<Path>) -> Result<Self, Error> {
    let path = path.as_ref();
    let source = std::fs::read_to_string(path)
      .with_context(|| format!("failed to read {}", path.display()))?;

    Self::parse_toml_subset(&source)
      .with_context(|| format!("failed to parse {}", path.display()))
  }

  pub fn parse_toml_subset(source: &str) -> Result<Self, Error> {
    let mut section = ConfigSection::None;
    let mut functions: HashMap<String, FunctionConfig> = HashMap::new();

    for (line_idx, raw_line) in source.lines().enumerate() {
      let line = strip_comment(raw_line).trim().to_string();
      if line.is_empty() {
        continue;
      }

      if line.starts_with('[') {
        section = parse_section(&line).with_context(|| {
          format!("invalid section on line {}", line_idx + 1)
        })?;

        match &section {
          ConfigSection::Function(slug) | ConfigSection::FunctionEnv(slug) => {
            functions.entry(slug.clone()).or_default();
          }
          ConfigSection::None => {}
        }

        continue;
      }

      let Some((key, value)) = line.split_once('=') else {
        bail!("invalid assignment on line {}", line_idx + 1);
      };

      let key = key.trim();
      let value = value.trim();

      match &section {
        ConfigSection::Function(slug) => {
          let function = functions.entry(slug.clone()).or_default();
          apply_function_value(function, key, value).with_context(|| {
            format!("invalid value for functions.{}.{}", slug, key)
          })?;
        }

        ConfigSection::FunctionEnv(slug) => {
          let env_key = key.trim_matches('"').to_string();
          let env_value = parse_string(value)?;
          functions
            .entry(slug.clone())
            .or_default()
            .env
            .insert(env_key, env_value);
        }

        ConfigSection::None => {}
      }
    }

    for (slug, function) in &functions {
      validate_function_config(slug, function)?;
    }

    Ok(Self { functions })
  }
}

fn parse_section(line: &str) -> Result<ConfigSection, Error> {
  let name = line
    .strip_prefix('[')
    .and_then(|it| it.strip_suffix(']'))
    .ok_or_else(|| anyhow!("missing section brackets"))?
    .trim();

  if !name.starts_with("functions.") {
    return Ok(ConfigSection::None);
  }

  let parts = name.split('.').collect::<Vec<_>>();
  match parts.as_slice() {
    ["functions", slug] => Ok(ConfigSection::Function(trim_key(slug))),
    ["functions", slug, "env"] => {
      Ok(ConfigSection::FunctionEnv(trim_key(slug)))
    }
    _ => bail!("unsupported functions section `{}`", name),
  }
}

fn strip_comment(line: &str) -> String {
  let mut in_quote = false;
  let mut escaped = false;
  let mut out = String::new();

  for ch in line.chars() {
    if escaped {
      out.push(ch);
      escaped = false;
      continue;
    }

    match ch {
      '\\' if in_quote => {
        out.push(ch);
        escaped = true;
      }
      '"' => {
        out.push(ch);
        in_quote = !in_quote;
      }
      '#' if !in_quote => break,
      _ => out.push(ch),
    }
  }

  out
}

fn trim_key(value: &str) -> String {
  value.trim().trim_matches('"').to_string()
}

fn parse_string(value: &str) -> Result<String, Error> {
  let value = value.trim();
  if value.starts_with('"') && value.ends_with('"') && value.len() >= 2 {
    return serde_json::from_str::<String>(value).map_err(Into::into);
  }

  bail!("expected string value")
}

fn parse_optional_path(value: &str) -> Result<Option<PathBuf>, Error> {
  let value = parse_string(value)?;
  Ok((!value.is_empty()).then(|| PathBuf::from(value)))
}

fn parse_string_array(value: &str) -> Result<Vec<String>, Error> {
  let value = value.trim();
  if !value.starts_with('[') || !value.ends_with(']') {
    bail!("expected string array");
  }

  let inner = value
    .strip_prefix('[')
    .and_then(|it| it.strip_suffix(']'))
    .unwrap()
    .trim();

  if inner.is_empty() {
    return Ok(Vec::new());
  }

  let mut values = Vec::new();
  let mut current = String::new();
  let mut in_quote = false;
  let mut escaped = false;

  for ch in inner.chars() {
    if escaped {
      current.push(ch);
      escaped = false;
      continue;
    }

    match ch {
      '\\' if in_quote => {
        current.push(ch);
        escaped = true;
      }
      '"' => {
        current.push(ch);
        in_quote = !in_quote;
      }
      ',' if !in_quote => {
        values.push(parse_string(current.trim())?);
        current.clear();
      }
      _ => current.push(ch),
    }
  }

  if !current.trim().is_empty() {
    values.push(parse_string(current.trim())?);
  }

  Ok(values)
}

fn parse_bool(value: &str) -> Result<bool, Error> {
  match value.trim() {
    "true" => Ok(true),
    "false" => Ok(false),
    _ => bail!("expected boolean value"),
  }
}

fn parse_u64(value: &str) -> Result<u64, Error> {
  value.trim().parse::<u64>().map_err(Into::into)
}

fn parse_usize(value: &str) -> Result<usize, Error> {
  value.trim().parse::<usize>().map_err(Into::into)
}

fn apply_function_value(
  function: &mut FunctionConfig,
  key: &str,
  value: &str,
) -> Result<(), Error> {
  match key {
    "enabled" => function.enabled = parse_bool(value)?,
    "verify_jwt" => function.verify_jwt = parse_bool(value)?,
    "runtime" => {
      function.runtime = FunctionRuntime::parse(&parse_string(value)?)?
    }
    "protocol" => function.protocol = parse_string(value)?,
    "command" => function.command = parse_string_array(value)?,
    "cwd" => function.cwd = parse_optional_path(value)?,
    "pool_size" => function.pool_size = parse_usize(value)?,
    "startup_timeout_ms" => function.startup_timeout_ms = parse_u64(value)?,
    "request_timeout_ms" => function.request_timeout_ms = parse_u64(value)?,
    "import_map" => function.import_map = parse_optional_path(value)?,
    "entrypoint" => function.entrypoint = parse_optional_path(value)?,
    "static_files" => function.static_files = parse_string_array(value)?,
    key => bail!("unknown functions config key `{}`", key),
  }

  Ok(())
}

fn validate_function_config(
  slug: &str,
  function: &FunctionConfig,
) -> Result<(), Error> {
  if function.pool_size == 0 {
    bail!("functions.{}.pool_size must be at least 1", slug);
  }

  if function.runtime == FunctionRuntime::Process {
    if function.protocol != DEFAULT_PROTOCOL {
      bail!(
        "functions.{}.protocol must be `http` for process runtime",
        slug
      );
    }

    if function.command.is_empty() {
      bail!("functions.{}.command is required for process runtime", slug);
    }
  }

  Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct FunctionRoute {
  slug: String,
  worker_path_and_query: String,
}

fn resolve_route(uri: &Uri) -> Result<FunctionRoute, Response<Body>> {
  let path = uri.path();
  let stripped = path
    .strip_prefix(FUNCTIONS_PREFIX)
    .filter(|rest| rest.is_empty() || rest.starts_with('/'))
    .unwrap_or(path);

  let stripped = stripped.trim_start_matches('/');
  let mut parts = stripped.splitn(2, '/');
  let slug = parts.next().unwrap_or_default();

  if slug.is_empty() {
    return Err(json_response(
      StatusCode::BAD_REQUEST,
      json!({ "msg": "missing function name in request" }),
    ));
  }

  let suffix = match parts.next() {
    Some(rest) if !rest.is_empty() => format!("/{}", rest),
    _ => "/".to_string(),
  };

  let worker_path_and_query = match uri.query() {
    Some(query) => format!("{}?{}", suffix, query),
    None => suffix,
  };

  Ok(FunctionRoute {
    slug: slug.to_string(),
    worker_path_and_query,
  })
}

pub struct FunctionsGateway {
  functions: HashMap<String, FunctionExecutor>,
  jwt_secret: Option<String>,
  deno_pool_token: Option<TerminationToken>,
}

impl FunctionsGateway {
  pub async fn from_config_path(
    config_path: impl AsRef<Path>,
    functions_root: impl AsRef<Path>,
  ) -> Result<Self, Error> {
    let config_path = config_path.as_ref();
    let config = FunctionsConfig::from_file(config_path)?;
    let config_dir = config_path
      .parent()
      .unwrap_or_else(|| Path::new("."))
      .to_path_buf();
    Self::from_config_with_config_dir(config, functions_root, config_dir).await
  }

  pub async fn from_config(
    config: FunctionsConfig,
    functions_root: impl AsRef<Path>,
  ) -> Result<Self, Error> {
    let functions_root = functions_root.as_ref().to_path_buf();
    let config_dir = functions_root
      .parent()
      .unwrap_or(functions_root.as_path())
      .to_path_buf();
    Self::from_config_with_config_dir(config, functions_root, config_dir).await
  }

  async fn from_config_with_config_dir(
    config: FunctionsConfig,
    functions_root: impl AsRef<Path>,
    config_dir: impl AsRef<Path>,
  ) -> Result<Self, Error> {
    let functions_root = functions_root.as_ref().to_path_buf();
    let config_dir = config_dir.as_ref().to_path_buf();
    let mut functions = HashMap::new();
    let client = Client::new();
    let has_deno_functions = config.functions.values().any(|function| {
      function.enabled && function.runtime == FunctionRuntime::Deno
    });

    let (deno_pool_token, deno_worker_pool_tx) = if has_deno_functions {
      let token = TerminationToken::new();
      let flags = Arc::new(ServerFlags {
        request_buffer_size: Some(16 * 1024),
        ..Default::default()
      });
      let (_, tx) = worker::create_user_worker_pool(
        flags,
        WorkerPoolPolicy::default(),
        None,
        Some(token.clone()),
        Vec::new(),
        None,
      )
      .await?;
      (Some(token), Some(tx))
    } else {
      (None, None)
    };

    for (slug, function) in config.functions {
      if !function.enabled {
        continue;
      }

      let executor = match function.runtime {
        FunctionRuntime::Deno => FunctionExecutor::Deno(DenoExecutor {
          slug: slug.clone(),
          function,
          functions_root: functions_root.clone(),
          config_dir: config_dir.clone(),
          worker_pool_tx: deno_worker_pool_tx
            .as_ref()
            .expect("deno pool must exist")
            .clone(),
        }),
        FunctionRuntime::Process => {
          let pool = Arc::new(ProcessHttpExecutor::new(
            slug.clone(),
            function,
            functions_root.clone(),
            config_dir.clone(),
            client.clone(),
          )?);
          pool.warm();
          FunctionExecutor::Process(pool)
        }
      };

      functions.insert(slug, executor);
    }

    Ok(Self {
      functions,
      jwt_secret: std::env::var("JWT_SECRET").ok(),
      deno_pool_token,
    })
  }

  pub async fn listen(self, addr: SocketAddr) -> Result<(), Error> {
    let gateway = Arc::new(self);
    let shutdown_gateway = gateway.clone();
    let service = make_service_fn(move |_| {
      let gateway = gateway.clone();
      async move {
        Ok::<_, Infallible>(service_fn(move |req| {
          let gateway = gateway.clone();
          async move { Ok::<_, Infallible>(gateway.handle(req).await) }
        }))
      }
    });

    info!("functions gateway listening on {}", addr);

    Server::bind(&addr)
      .serve(service)
      .with_graceful_shutdown(async {
        if let Err(err) = tokio::signal::ctrl_c().await {
          warn!("failed to listen for shutdown signal: {}", err);
        }
      })
      .await?;

    shutdown_gateway.shutdown().await;
    Ok(())
  }

  async fn shutdown(&self) {
    if let Some(token) = &self.deno_pool_token {
      token.cancel_and_wait().await;
    }
  }

  async fn handle(&self, req: Request<Body>) -> Response<Body> {
    let route = match resolve_route(req.uri()) {
      Ok(route) => route,
      Err(response) => return response,
    };

    let Some(executor) = self.functions.get(&route.slug) else {
      return json_response(
        StatusCode::NOT_FOUND,
        json!({ "msg": "function not found" }),
      );
    };

    if executor.verify_jwt() && req.method() != http_v02::Method::OPTIONS {
      if let Err(response) =
        verify_request_jwt(&req, self.jwt_secret.as_deref())
      {
        return response;
      }
    }

    executor.execute(req, route.worker_path_and_query).await
  }
}

enum FunctionExecutor {
  Deno(DenoExecutor),
  Process(Arc<ProcessHttpExecutor>),
}

impl FunctionExecutor {
  fn verify_jwt(&self) -> bool {
    match self {
      Self::Deno(executor) => executor.function.verify_jwt,
      Self::Process(executor) => executor.config.verify_jwt,
    }
  }

  async fn execute(
    &self,
    req: Request<Body>,
    worker_path_and_query: String,
  ) -> Response<Body> {
    match self {
      Self::Deno(executor) => {
        executor.execute(req, worker_path_and_query).await
      }
      Self::Process(executor) => {
        executor.execute(req, worker_path_and_query).await
      }
    }
  }
}

struct DenoExecutor {
  slug: String,
  function: FunctionConfig,
  functions_root: PathBuf,
  config_dir: PathBuf,
  worker_pool_tx: mpsc::UnboundedSender<UserWorkerMsgs>,
}

impl DenoExecutor {
  async fn execute(
    &self,
    req: Request<Body>,
    worker_path_and_query: String,
  ) -> Response<Body> {
    let service_path = self.function_dir();
    let env_vars = function_env(&self.slug, &self.function);

    let (create_tx, create_rx) = oneshot::channel::<
      Result<ext_workers::context::CreateUserWorkerResult, Error>,
    >();
    let worker_opts = WorkerContextInitOpts {
      service_path: service_path.clone(),
      no_module_cache: false,
      no_npm: None,
      env_vars,
      conf: WorkerRuntimeOpts::UserWorker(UserWorkerRuntimeOpts {
        worker_timeout_ms: self.function.request_timeout_ms,
        ..Default::default()
      }),
      static_patterns: self.function.static_files.clone(),
      timing: None,
      maybe_eszip: None,
      maybe_module_code: None,
      maybe_entrypoint: self.entrypoint(),
      maybe_s3_fs_config: None,
      maybe_tmp_fs_config: None,
      maybe_otel_config: None,
    };

    if self
      .worker_pool_tx
      .send(UserWorkerMsgs::Create(worker_opts, create_tx))
      .is_err()
    {
      return json_response(
        StatusCode::BAD_GATEWAY,
        json!({ "msg": "Deno worker pool is unavailable" }),
      );
    }

    let worker = match create_rx.await {
      Ok(Ok(worker)) => worker,
      Ok(Err(err)) => {
        error!("failed to create Deno worker {}: {:#}", self.slug, err);
        return json_response(
          StatusCode::BAD_GATEWAY,
          json!({ "msg": "failed to create Deno worker" }),
        );
      }
      Err(err) => {
        error!("Deno worker create channel closed: {}", err);
        return json_response(
          StatusCode::BAD_GATEWAY,
          json!({ "msg": "failed to create Deno worker" }),
        );
      }
    };

    let req = match rewrite_request_uri(req, &worker_path_and_query) {
      Ok(req) => req,
      Err(err) => {
        return json_response(
          StatusCode::BAD_REQUEST,
          json!({ "msg": err.to_string() }),
        )
      }
    };

    let (response_tx, response_rx) = oneshot::channel::<
      Result<ext_workers::context::SendRequestResult, Error>,
    >();
    let conn_token = CancellationToken::new();

    if self
      .worker_pool_tx
      .send(UserWorkerMsgs::SendRequest(
        worker.key,
        req,
        response_tx,
        Some(conn_token),
      ))
      .is_err()
    {
      return json_response(
        StatusCode::BAD_GATEWAY,
        json!({ "msg": "Deno worker pool is unavailable" }),
      );
    }

    let response_fut = async {
      let (response, request_end_tx) = response_rx
        .await
        .context("Deno worker response channel closed")??;
      collect_response(response, Some(request_end_tx)).await
    };

    match timeout(
      Duration::from_millis(self.function.request_timeout_ms),
      response_fut,
    )
    .await
    {
      Ok(Ok(response)) => response,
      Ok(Err(err)) => {
        error!("Deno worker {} failed: {:#}", self.slug, err);
        json_response(
          StatusCode::BAD_GATEWAY,
          json!({ "msg": "Deno worker failed" }),
        )
      }
      Err(_) => json_response(
        StatusCode::GATEWAY_TIMEOUT,
        json!({ "msg": "Deno worker request timed out" }),
      ),
    }
  }

  fn function_dir(&self) -> PathBuf {
    match &self.function.cwd {
      Some(cwd) => resolve_path(&self.config_dir, cwd),
      None => self.functions_root.join(&self.slug),
    }
  }

  fn entrypoint(&self) -> Option<String> {
    self.function.entrypoint.as_ref().map(|entrypoint| {
      if entrypoint.is_absolute() {
        entrypoint.to_string_lossy().into_owned()
      } else {
        resolve_path(&self.config_dir, entrypoint)
          .to_string_lossy()
          .into_owned()
      }
    })
  }
}

struct ProcessHttpExecutor {
  slug: String,
  config: FunctionConfig,
  workers: Vec<Arc<Mutex<ProcessWorker>>>,
  available_tx: mpsc::Sender<usize>,
  available_rx: Mutex<mpsc::Receiver<usize>>,
  client: Client,
}

impl ProcessHttpExecutor {
  fn new(
    slug: String,
    config: FunctionConfig,
    functions_root: PathBuf,
    config_dir: PathBuf,
    client: Client,
  ) -> Result<Self, Error> {
    let (available_tx, available_rx) = mpsc::channel(config.pool_size);
    let workers = (0..config.pool_size)
      .map(|idx| {
        Arc::new(Mutex::new(ProcessWorker {
          slug: slug.clone(),
          config: config.clone(),
          functions_root: functions_root.clone(),
          config_dir: config_dir.clone(),
          index: idx,
          child: None,
          port: None,
        }))
      })
      .collect::<Vec<_>>();

    for idx in 0..config.pool_size {
      available_tx
        .try_send(idx)
        .map_err(|err| anyhow!("failed to initialize worker queue: {}", err))?;
    }

    Ok(Self {
      slug,
      config,
      workers,
      available_tx,
      available_rx: Mutex::new(available_rx),
      client,
    })
  }

  fn warm(self: &Arc<Self>) {
    for worker in &self.workers {
      let worker = worker.clone();
      tokio::spawn(async move {
        let mut worker = worker.lock().await;
        if let Err(err) = worker.ensure_started().await {
          warn!(
            "failed to warm process worker {}#{}: {:#}",
            worker.slug, worker.index, err
          );
        }
      });
    }
  }

  async fn execute(
    &self,
    req: Request<Body>,
    worker_path_and_query: String,
  ) -> Response<Body> {
    let worker_idx = match self.available_rx.lock().await.recv().await {
      Some(idx) => idx,
      None => {
        return json_response(
          StatusCode::SERVICE_UNAVAILABLE,
          json!({ "msg": "process worker pool is unavailable" }),
        )
      }
    };

    let response = self
      .execute_on_worker(worker_idx, req, worker_path_and_query)
      .await;
    if self.available_tx.send(worker_idx).await.is_err() {
      warn!("failed to return process worker {} to queue", worker_idx);
    }

    response
  }

  async fn execute_on_worker(
    &self,
    worker_idx: usize,
    req: Request<Body>,
    worker_path_and_query: String,
  ) -> Response<Body> {
    let worker = self.workers[worker_idx].clone();
    let (port, request_timeout_ms) = {
      let mut worker = worker.lock().await;
      match worker.ensure_started().await {
        Ok(port) => (port, worker.config.request_timeout_ms),
        Err(err) => {
          error!(
            "failed to start process worker {}#{}: {:#}",
            self.slug, worker_idx, err
          );
          return json_response(
            StatusCode::BAD_GATEWAY,
            json!({ "msg": "failed to start process worker" }),
          );
        }
      }
    };

    let forward_fut =
      forward_process_request(&self.client, port, req, &worker_path_and_query);

    match timeout(Duration::from_millis(request_timeout_ms), forward_fut).await
    {
      Ok(Ok(response)) => response,
      Ok(Err(err)) => {
        warn!(
          "process worker {}#{} request failed: {:#}",
          self.slug, worker_idx, err
        );
        let mut worker = worker.lock().await;
        worker.stop().await;
        json_response(
          StatusCode::BAD_GATEWAY,
          json!({ "msg": "process worker request failed" }),
        )
      }
      Err(_) => {
        warn!(
          "process worker {}#{} request timed out",
          self.slug, worker_idx
        );
        let mut worker = worker.lock().await;
        worker.stop().await;
        json_response(
          StatusCode::GATEWAY_TIMEOUT,
          json!({ "msg": "process worker request timed out" }),
        )
      }
    }
  }
}

struct ProcessWorker {
  slug: String,
  config: FunctionConfig,
  functions_root: PathBuf,
  config_dir: PathBuf,
  index: usize,
  child: Option<Child>,
  port: Option<u16>,
}

impl ProcessWorker {
  async fn ensure_started(&mut self) -> Result<u16, Error> {
    if let Some(child) = &mut self.child {
      match child.try_wait()? {
        Some(status) => {
          warn!(
            "process worker {}#{} exited with {}",
            self.slug, self.index, status
          );
          self.child = None;
          self.port = None;
        }
        None => {
          return self.port.context("running process worker missing port");
        }
      }
    }

    self.start().await
  }

  async fn start(&mut self) -> Result<u16, Error> {
    let port = reserve_local_port().await?;
    let command = self
      .config
      .command
      .first()
      .context("process runtime command is empty")?;
    let cwd = self.cwd();
    let env_vars = function_env(&self.slug, &self.config);

    let mut child_command = Command::new(command);
    child_command
      .args(self.config.command.iter().skip(1))
      .current_dir(&cwd)
      .env("PORT", port.to_string())
      .envs(env_vars)
      .stdout(Stdio::inherit())
      .stderr(Stdio::inherit());

    info!(
      "starting process worker {}#{} on 127.0.0.1:{}",
      self.slug, self.index, port
    );

    let mut child = child_command
      .spawn()
      .with_context(|| format!("failed to spawn `{}`", command))?;

    match timeout(
      Duration::from_millis(self.config.startup_timeout_ms),
      wait_for_tcp_ready(port),
    )
    .await
    {
      Ok(Ok(())) => {
        self.port = Some(port);
        self.child = Some(child);
        Ok(port)
      }
      Ok(Err(err)) => {
        let _ = child.kill().await;
        let _ = child.wait().await;
        Err(err)
      }
      Err(_) => {
        let _ = child.kill().await;
        let _ = child.wait().await;
        bail!("process worker startup timed out")
      }
    }
  }

  async fn stop(&mut self) {
    if let Some(mut child) = self.child.take() {
      let _ = child.kill().await;
      let _ = child.wait().await;
    }

    self.port = None;
  }

  fn cwd(&self) -> PathBuf {
    match &self.config.cwd {
      Some(cwd) => resolve_path(&self.config_dir, cwd),
      None => self.functions_root.join(&self.slug),
    }
  }
}

async fn reserve_local_port() -> Result<u16, Error> {
  let listener = TcpListener::bind(("127.0.0.1", 0)).await?;
  let port = listener.local_addr()?.port();
  drop(listener);
  Ok(port)
}

async fn wait_for_tcp_ready(port: u16) -> Result<(), Error> {
  loop {
    match TcpStream::connect(("127.0.0.1", port)).await {
      Ok(_) => return Ok(()),
      Err(_) => sleep(Duration::from_millis(25)).await,
    }
  }
}

async fn forward_process_request(
  client: &Client,
  port: u16,
  req: Request<Body>,
  worker_path_and_query: &str,
) -> Result<Response<Body>, Error> {
  let (parts, body) = req.into_parts();
  let body = to_bytes(body).await?;
  let url = format!("http://127.0.0.1:{}{}", port, worker_path_and_query);
  let mut request = client.request(parts.method, url).body(body);

  for (name, value) in parts.headers.iter() {
    if is_hop_by_hop_header(name) {
      continue;
    }

    request = request.header(name, value);
  }

  let response = request.send().await?;
  let status = response.status();
  let headers = response.headers().clone();
  let body = response.bytes().await?;
  let mut builder = Response::builder().status(status);

  for (name, value) in headers.iter() {
    if is_hop_by_hop_header(name) {
      continue;
    }

    builder = builder.header(name, value);
  }

  Ok(builder.body(Body::from(body))?)
}

fn is_hop_by_hop_header(name: &http_v02::HeaderName) -> bool {
  name == CONNECTION
    || name == HOST
    || name == CONTENT_LENGTH
    || name == TRANSFER_ENCODING
    || name == TE
    || name == UPGRADE
}

fn resolve_path(root: &Path, path: &Path) -> PathBuf {
  if path.is_absolute() {
    path.to_path_buf()
  } else {
    root.join(path)
  }
}

fn function_env(
  slug: &str,
  config: &FunctionConfig,
) -> HashMap<String, String> {
  let mut env_vars = std::env::vars().collect::<HashMap<_, _>>();
  env_vars.insert("SUPABASE_FUNCTION_NAME".to_string(), slug.to_string());

  for key in SUPABASE_ENV_KEYS {
    if let Ok(value) = std::env::var(key) {
      env_vars.insert((*key).to_string(), value);
    }
  }

  for (key, value) in &config.env {
    let value = resolve_env_value(value).unwrap_or_else(|| value.clone());
    env_vars.insert(key.clone(), value);
  }

  env_vars
}

fn resolve_env_value(value: &str) -> Option<String> {
  let name = value.strip_prefix("env(")?.strip_suffix(')')?;
  std::env::var(name).ok()
}

fn rewrite_request_uri(
  req: Request<Body>,
  path_and_query: &str,
) -> Result<Request<Body>, Error> {
  let (mut parts, body) = req.into_parts();
  parts.uri = path_and_query.parse::<Uri>()?;
  Ok(Request::from_parts(parts, body))
}

async fn collect_response(
  response: Response<Body>,
  request_end_tx: Option<mpsc::UnboundedSender<()>>,
) -> Result<Response<Body>, Error> {
  let (parts, body) = response.into_parts();
  let body = to_bytes(body).await?;

  if let Some(tx) = request_end_tx {
    let _ = tx.send(());
  }

  Ok(Response::from_parts(parts, Body::from(body)))
}

fn verify_request_jwt(
  req: &Request<Body>,
  jwt_secret: Option<&str>,
) -> Result<(), Response<Body>> {
  let auth = match req
    .headers()
    .get(http_v02::header::AUTHORIZATION)
    .and_then(|value| value.to_str().ok())
  {
    Some(value) => value,
    None => {
      return Err(json_response(
        StatusCode::UNAUTHORIZED,
        json!({ "msg": "Missing authorization header" }),
      ))
    }
  };

  let token = match auth.strip_prefix("Bearer ") {
    Some(token) => token,
    None => {
      return Err(json_response(
        StatusCode::UNAUTHORIZED,
        json!({ "msg": "Auth header is not 'Bearer {token}'" }),
      ))
    }
  };

  match jwt_secret {
    Some(secret) if verify_hs256_jwt(token, secret) => Ok(()),
    _ => Err(json_response(
      StatusCode::UNAUTHORIZED,
      json!({ "msg": "Invalid JWT" }),
    )),
  }
}

fn verify_hs256_jwt(token: &str, secret: &str) -> bool {
  let parts = token.split('.').collect::<Vec<_>>();
  let [header, payload, signature] = parts.as_slice() else {
    return false;
  };

  let Ok(header_json) = URL_SAFE_NO_PAD.decode(header) else {
    return false;
  };
  let Ok(header_json) =
    serde_json::from_slice::<serde_json::Value>(&header_json)
  else {
    return false;
  };

  if header_json.get("alg").and_then(|it| it.as_str()) != Some("HS256") {
    return false;
  }

  let Ok(payload_json) = URL_SAFE_NO_PAD.decode(payload) else {
    return false;
  };
  let Ok(payload_json) =
    serde_json::from_slice::<serde_json::Value>(&payload_json)
  else {
    return false;
  };

  if let Some(exp) = payload_json.get("exp").and_then(|it| it.as_u64()) {
    let now = SystemTime::now()
      .duration_since(UNIX_EPOCH)
      .map(|it| it.as_secs())
      .unwrap_or_default();
    if exp < now {
      return false;
    }
  }

  let Ok(signature) = URL_SAFE_NO_PAD.decode(signature) else {
    return false;
  };
  let Ok(mut mac) = HmacSha256::new_from_slice(secret.as_bytes()) else {
    return false;
  };
  mac.update(format!("{}.{}", header, payload).as_bytes());
  mac.verify_slice(&signature).is_ok()
}

fn json_response(
  status: StatusCode,
  value: serde_json::Value,
) -> Response<Body> {
  Response::builder()
    .status(status)
    .header(http_v02::header::CONTENT_TYPE, "application/json")
    .body(Body::from(value.to_string()))
    .expect("response builder should accept static headers")
}

#[cfg(test)]
mod tests {
  use super::*;

  fn signed_hs256_jwt(payload: serde_json::Value, secret: &str) -> String {
    let header = URL_SAFE_NO_PAD.encode(r#"{"alg":"HS256","typ":"JWT"}"#);
    let payload = URL_SAFE_NO_PAD.encode(payload.to_string());
    let mut mac = HmacSha256::new_from_slice(secret.as_bytes()).unwrap();
    mac.update(format!("{}.{}", header, payload).as_bytes());
    let signature = URL_SAFE_NO_PAD.encode(mac.finalize().into_bytes());
    format!("{}.{}.{}", header, payload, signature)
  }

  #[test]
  fn parses_process_and_deno_functions() {
    let config = FunctionsConfig::parse_toml_subset(
      r#"
      [functions.image_resize]
      runtime = "process"
      protocol = "http"
      command = ["./target/release/image_resize", "--fast"]
      cwd = "./functions/image_resize"
      pool_size = 2
      startup_timeout_ms = 5000
      request_timeout_ms = 60000
      verify_jwt = false

      [functions.image_resize.env]
      LOCAL_ONLY = "env(LOCAL_ONLY)"

      [functions.hello]
      runtime = "deno"
      entrypoint = "./functions/hello/main.ts"
      import_map = "./functions/hello/deno.json"
      static_files = ["./functions/hello/*.html"]
      "#,
    )
    .unwrap();

    let process = config.functions.get("image_resize").unwrap();
    assert_eq!(process.runtime, FunctionRuntime::Process);
    assert_eq!(
      process.command,
      vec![
        "./target/release/image_resize".to_string(),
        "--fast".to_string()
      ]
    );
    assert_eq!(process.cwd, Some(PathBuf::from("./functions/image_resize")));
    assert_eq!(process.pool_size, 2);
    assert!(!process.verify_jwt);
    assert_eq!(
      process.env.get("LOCAL_ONLY"),
      Some(&"env(LOCAL_ONLY)".to_string())
    );

    let deno = config.functions.get("hello").unwrap();
    assert_eq!(deno.runtime, FunctionRuntime::Deno);
    assert_eq!(
      deno.entrypoint,
      Some(PathBuf::from("./functions/hello/main.ts"))
    );
    assert_eq!(
      deno.import_map,
      Some(PathBuf::from("./functions/hello/deno.json"))
    );
    assert_eq!(
      deno.static_files,
      vec!["./functions/hello/*.html".to_string()]
    );
  }

  #[test]
  fn rejects_invalid_process_config() {
    let err = FunctionsConfig::parse_toml_subset(
      r#"
      [functions.bad]
      runtime = "process"
      "#,
    )
    .unwrap_err();

    assert!(err.to_string().contains("command is required"));
  }

  #[test]
  fn resolves_functions_v1_route_to_worker_path() {
    let uri = "/functions/v1/image_resize/thumbs/a.png?w=64"
      .parse::<Uri>()
      .unwrap();

    assert_eq!(
      resolve_route(&uri).unwrap(),
      FunctionRoute {
        slug: "image_resize".to_string(),
        worker_path_and_query: "/thumbs/a.png?w=64".to_string(),
      }
    );
  }

  #[test]
  fn resolves_kong_stripped_route_to_worker_path() {
    let uri = "/image_resize/thumbs/a.png?w=64".parse::<Uri>().unwrap();

    assert_eq!(
      resolve_route(&uri).unwrap(),
      FunctionRoute {
        slug: "image_resize".to_string(),
        worker_path_and_query: "/thumbs/a.png?w=64".to_string(),
      }
    );
  }

  #[test]
  fn verifies_self_hosted_hs256_jwt() {
    let token = signed_hs256_jwt(json!({ "role": "anon" }), "secret");

    assert!(verify_hs256_jwt(&token, "secret"));
    assert!(!verify_hs256_jwt(&token, "wrong-secret"));
  }
}
