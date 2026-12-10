//! Configuration loader (`[compiler]` -> `STAVE_GPU_HEAP_MAX`), runtime socket path
//! derivation, and Unix socket client for the resident stage1 daemon.

use std::collections::BTreeSet;
use std::fmt;
use std::fs;
use std::io::{ErrorKind, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::time::Duration;

use crate::daemon_proto::{
    self, BuildRequest, CheckRequest, DiagFrame, DoneFrame, ErrorFrame, EvictRequest, HelloAckFrame,
    HelloRequest, PROTOCOL_VERSION, ProgressFrame, ProtoError, Request, Response, StatsFrame,
};

/// Default `[compiler] gpu_mem` percentage of free device memory (`contracts/resident-protocol.md`).
pub const DEFAULT_GPU_MEM_PCT: u8 = 50;

/// Default `[compiler] idle_exit` timeout in seconds (30 minutes).
pub const DEFAULT_IDLE_EXIT_SECS: u64 = 30 * 60;

/// Minimum allowed resolved `heap_max` cap (`contracts/gpu-program.md`: 64 MiB).
pub const MIN_HEAP_MAX_BYTES: u64 = 64 * 1024 * 1024;

const MAX_TOML_DEPTH: usize = 64;

/// Parsed `[compiler] gpu_mem` / `STAVE_GPU_HEAP_MAX` budget specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuMemSpec {
    Percent(u8),
    Bytes(u64),
}

impl GpuMemSpec {
    /// Parses a `[compiler] gpu_mem` or `STAVE_GPU_HEAP_MAX` value matching `contracts/gpu-program.md`:
    /// either `1..=100` followed by `%`, or a positive non-zero-prefixed integer followed directly
    /// by `B`, `KiB`, `MiB`, `GiB`, or `TiB` (at least 64 MiB).
    pub fn parse(s: &str) -> Result<Self, ConfigError> {
        if let Some(pct_str) = s.strip_suffix('%') {
            if pct_str.is_empty()
                || pct_str.starts_with('0')
                || !pct_str.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(ConfigError::InvalidGpuMem {
                    value: s.to_string(),
                    reason: "expected an integer 1..=100 followed by `%`",
                });
            }
            let pct = pct_str.parse::<u8>().ok().filter(|&n| (1..=100).contains(&n)).ok_or_else(|| {
                ConfigError::InvalidGpuMem {
                    value: s.to_string(),
                    reason: "percentage must be between 1% and 100%",
                }
            })?;
            return Ok(Self::Percent(pct));
        }

        let digits = s.bytes().take_while(u8::is_ascii_digit).count();
        let (num, unit) = s.split_at(digits);
        if num.is_empty() || num.starts_with('0') {
            return Err(ConfigError::InvalidGpuMem {
                value: s.to_string(),
                reason: "expected a size like `24GiB` or a percentage like `50%`",
            });
        }
        let shift = match unit {
            "B" => 0,
            "KiB" => 10,
            "MiB" => 20,
            "GiB" => 30,
            "TiB" => 40,
            _ => {
                return Err(ConfigError::InvalidGpuMem {
                    value: s.to_string(),
                    reason: "unit must be one of B, KiB, MiB, GiB, TiB, or %",
                });
            }
        };
        let n = num.parse::<u64>().map_err(|_| ConfigError::InvalidGpuMem {
            value: s.to_string(),
            reason: "size integer overflows u64",
        })?;
        let bytes = n.checked_mul(1u64 << shift).ok_or_else(|| ConfigError::InvalidGpuMem {
            value: s.to_string(),
            reason: "size in bytes overflows u64",
        })?;
        if bytes < MIN_HEAP_MAX_BYTES {
            return Err(ConfigError::BelowMinimum { bytes, min: MIN_HEAP_MAX_BYTES });
        }
        Ok(Self::Bytes(bytes))
    }

    /// Resolves this budget specification to concrete bytes given `free_device_bytes`.
    pub fn resolve_bytes(self, free_device_bytes: u64) -> Result<u64, ConfigError> {
        let resolved = match self {
            Self::Bytes(b) => b,
            Self::Percent(pct) => ((u128::from(free_device_bytes) * u128::from(pct)) / 100) as u64,
        };
        if resolved < MIN_HEAP_MAX_BYTES {
            return Err(ConfigError::BelowMinimum { bytes: resolved, min: MIN_HEAP_MAX_BYTES });
        }
        Ok(resolved)
    }

    /// Formats this budget as a `STAVE_GPU_HEAP_MAX` value matching `contracts/gpu-program.md`.
    pub fn to_env_value(self) -> String {
        match self {
            Self::Percent(pct) => format!("{pct}%"),
            Self::Bytes(bytes) => format_size_bytes(bytes),
        }
    }

    /// Formats a concrete `STAVE_GPU_HEAP_MAX` value, resolving percentages to byte counts when
    /// `free_device_bytes` is known.
    pub fn resolve_env_value(self, free_device_bytes: Option<u64>) -> Result<String, ConfigError> {
        match free_device_bytes {
            Some(free) => Ok(format_size_bytes(self.resolve_bytes(free)?)),
            None => Ok(self.to_env_value()),
        }
    }
}

impl fmt::Display for GpuMemSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_env_value())
    }
}

fn format_size_bytes(bytes: u64) -> String {
    const UNITS: [(&str, u64); 4] =
        [("TiB", 1 << 40), ("GiB", 1 << 30), ("MiB", 1 << 20), ("KiB", 1 << 10)];
    if bytes > 0 {
        for (unit, mult) in UNITS {
            if bytes.is_multiple_of(mult) {
                return format!("{}{unit}", bytes / mult);
            }
        }
    }
    format!("{bytes}B")
}

/// Parses `[compiler] idle_exit` duration strings (`<positive integer><s|m|h>`).
pub fn parse_idle_exit_secs(s: &str) -> Result<u64, ConfigError> {
    let digits = s.bytes().take_while(u8::is_ascii_digit).count();
    let (num, unit) = s.split_at(digits);
    if num.is_empty() || num.starts_with('0') {
        return Err(ConfigError::InvalidIdleExit {
            value: s.to_string(),
            reason: "expected a positive duration like `30m`, `120s`, or `2h`",
        });
    }
    let mult: u64 = match unit {
        "s" => 1,
        "m" => 60,
        "h" => 3600,
        _ => {
            return Err(ConfigError::InvalidIdleExit {
                value: s.to_string(),
                reason: "duration unit must be s, m, or h",
            });
        }
    };
    let n = num.parse::<u64>().map_err(|_| ConfigError::InvalidIdleExit {
        value: s.to_string(),
        reason: "duration integer overflows u64",
    })?;
    n.checked_mul(mult).ok_or_else(|| ConfigError::InvalidIdleExit {
        value: s.to_string(),
        reason: "duration in seconds overflows u64",
    })
}

/// Effective `[compiler]` configuration for the resident stage1 daemon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompilerConfig {
    pub gpu_mem: GpuMemSpec,
    pub gpu_mem_raw: String,
    pub idle_exit_secs: u64,
    pub idle_exit_raw: String,
}

impl Default for CompilerConfig {
    fn default() -> Self {
        Self {
            gpu_mem: GpuMemSpec::Percent(DEFAULT_GPU_MEM_PCT),
            gpu_mem_raw: format!("{DEFAULT_GPU_MEM_PCT}%"),
            idle_exit_secs: DEFAULT_IDLE_EXIT_SECS,
            idle_exit_raw: "30m".to_string(),
        }
    }
}

impl CompilerConfig {
    /// Returns the user config path from `XDG_CONFIG_HOME` or `HOME`.
    pub fn user_config_path_with(xdg_config_home: Option<&str>, home: Option<&str>) -> Option<PathBuf> {
        if let Some(xdg) = xdg_config_home.map(str::trim).filter(|s| !s.is_empty()) {
            return Some(PathBuf::from(xdg).join("stave").join("config.toml"));
        }
        home.map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|h| PathBuf::from(h).join(".config").join("stave").join("config.toml"))
    }

    /// Returns `$XDG_CONFIG_HOME/stave/config.toml` (fallback `~/.config/stave/config.toml`).
    pub fn user_config_path() -> Option<PathBuf> {
        let xdg = std::env::var("XDG_CONFIG_HOME").ok();
        let home = std::env::var("HOME").ok();
        Self::user_config_path_with(xdg.as_deref(), home.as_deref())
    }

    /// Returns the project manifest path for a package directory or single `.stv` file root.
    pub fn project_config_path(project_root: &Path) -> PathBuf {
        let is_single_stv =
            project_root.extension().is_some_and(|e| e == "stv") || project_root.is_file();
        if is_single_stv {
            project_root
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .join("stave.toml")
        } else {
            project_root.join("stave.toml")
        }
    }

    /// Loads defaults, applies user config if present, then overrides key-by-key from project
    /// `stave.toml` if present.
    pub fn load(project_root: Option<&Path>) -> Result<Self, ConfigError> {
        let user_path = Self::user_config_path();
        let project_path = project_root.map(Self::project_config_path);
        Self::load_from_paths(user_path.as_deref(), project_path.as_deref())
    }

    /// Loads config from explicit optional user and project TOML file paths.
    pub fn load_from_paths(
        user_path: Option<&Path>,
        project_path: Option<&Path>,
    ) -> Result<Self, ConfigError> {
        let mut cfg = Self::default();
        if let Some(path) = user_path {
            cfg.apply_file_if_present(path)?;
        }
        if let Some(path) = project_path {
            cfg.apply_file_if_present(path)?;
        }
        Ok(cfg)
    }

    /// Loads config from explicit optional user and project TOML strings.
    pub fn load_from_toml(user_toml: Option<&str>, project_toml: Option<&str>) -> Result<Self, ConfigError> {
        let mut cfg = Self::default();
        if let Some(text) = user_toml {
            cfg.apply_toml(text, Path::new("config.toml"))?;
        }
        if let Some(text) = project_toml {
            cfg.apply_toml(text, Path::new("stave.toml"))?;
        }
        Ok(cfg)
    }

    /// Value to assign to `STAVE_GPU_HEAP_MAX` when launching the daemon.
    pub fn gpu_heap_max_env(&self) -> String {
        self.gpu_mem.to_env_value()
    }

    /// Resolves `STAVE_GPU_HEAP_MAX` using an optional explicit environment override first, then
    /// this config's `[compiler] gpu_mem`, optionally resolving percentages against free memory.
    pub fn resolve_gpu_heap_max(
        &self,
        env_override: Option<&str>,
        free_device_bytes: Option<u64>,
    ) -> Result<String, ConfigError> {
        let spec = match env_override.map(str::trim).filter(|s| !s.is_empty()) {
            Some(v) => GpuMemSpec::parse(v)?,
            None => self.gpu_mem,
        };
        spec.resolve_env_value(free_device_bytes)
    }

    fn apply_file_if_present(&mut self, path: &Path) -> Result<(), ConfigError> {
        match fs::read_to_string(path) {
            Ok(text) => self.apply_toml(&text, path),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
            Err(e) => Err(ConfigError::Io { path: path.to_path_buf(), message: e.to_string() }),
        }
    }

    fn apply_toml(&mut self, text: &str, path: &Path) -> Result<(), ConfigError> {
        let parsed = parse_compiler_toml(text, path)?;
        if let Some(raw) = parsed.gpu_mem {
            self.gpu_mem = GpuMemSpec::parse(&raw)?;
            self.gpu_mem_raw = raw;
        }
        if let Some(raw) = parsed.idle_exit {
            self.idle_exit_secs = parse_idle_exit_secs(&raw)?;
            self.idle_exit_raw = raw;
        }
        Ok(())
    }
}

/// Errors loading or validating `[compiler]` configuration and `STAVE_GPU_HEAP_MAX`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConfigError {
    Io { path: PathBuf, message: String },
    TomlSyntax { path: PathBuf, line: usize, message: String },
    DuplicateKey { path: PathBuf, key: String },
    UnknownCompilerKey { path: PathBuf, key: String },
    WrongType { path: PathBuf, key: &'static str, expected: &'static str },
    InvalidGpuMem { value: String, reason: &'static str },
    BelowMinimum { bytes: u64, min: u64 },
    InvalidIdleExit { value: String, reason: &'static str },
}

impl fmt::Display for ConfigError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path, message } => write!(f, "cannot read {}: {message}", path.display()),
            Self::TomlSyntax { path, line, message } => {
                write!(f, "{}:{line}: invalid TOML: {message}", path.display())
            }
            Self::DuplicateKey { path, key } => {
                write!(f, "{}: duplicate key `{key}`", path.display())
            }
            Self::UnknownCompilerKey { path, key } => {
                write!(f, "{}: unknown `[compiler]` key `{key}`", path.display())
            }
            Self::WrongType { path, key, expected } => {
                write!(f, "{}: `[compiler]` key `{key}` must be a {expected}", path.display())
            }
            Self::InvalidGpuMem { value, reason } => {
                write!(f, "invalid gpu_mem `{value}`: {reason}")
            }
            Self::BelowMinimum { bytes, min } => write!(
                f,
                "heap_max resolves to {} MiB ({bytes} bytes), below the {} MiB minimum",
                bytes / (1024 * 1024),
                min / (1024 * 1024)
            ),
            Self::InvalidIdleExit { value, reason } => {
                write!(f, "invalid idle_exit `{value}`: {reason}")
            }
        }
    }
}

impl std::error::Error for ConfigError {}

/// Errors from socket path derivation, handshakes, or client RPC frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClientError {
    InvalidBuildId(String),
    Proto(ProtoError),
    Io { context: &'static str, kind: ErrorKind, message: String },
    ProtocolVersionMismatch { expected: u16, got: u16 },
    BuildIdMismatch { expected: String, got: String, reason: Option<String> },
    UnexpectedFrame { expected: &'static str, got: &'static str },
    DaemonError(ErrorFrame),
    DaemonDied { log_path: Option<PathBuf> },
    Config(ConfigError),
}

impl ClientError {
    fn io(context: &'static str, err: std::io::Error) -> Self {
        Self::Io { context, kind: err.kind(), message: err.to_string() }
    }

    pub fn is_not_running_io(&self) -> bool {
        matches!(
            self,
            Self::Io { kind: ErrorKind::NotFound | ErrorKind::ConnectionRefused, .. }
        )
    }
}

impl fmt::Display for ClientError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidBuildId(id) => write!(f, "invalid build id `{id}`"),
            Self::Proto(e) => write!(f, "daemon protocol error: {e}"),
            Self::Io { context, message, .. } => write!(f, "{context}: {message}"),
            Self::ProtocolVersionMismatch { expected, got } => {
                write!(f, "daemon protocol version mismatch: expected {expected}, got {got}")
            }
            Self::BuildIdMismatch { expected, got, reason } => match reason {
                Some(r) => write!(f, "daemon build id mismatch: expected {expected}, got {got} ({r})"),
                None => write!(f, "daemon build id mismatch: expected {expected}, got {got}"),
            },
            Self::UnexpectedFrame { expected, got } => {
                write!(f, "unexpected daemon frame `{got}`, expected `{expected}`")
            }
            Self::DaemonError(e) => write!(f, "{}", e.report),
            Self::DaemonDied { log_path } => match log_path {
                Some(p) => write!(f, "stage1 daemon died (log: {})", p.display()),
                None => f.write_str("stage1 daemon died"),
            },
            Self::Config(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for ClientError {}

impl From<ProtoError> for ClientError {
    fn from(e: ProtoError) -> Self {
        Self::Proto(e)
    }
}

impl From<ConfigError> for ClientError {
    fn from(e: ConfigError) -> Self {
        Self::Config(e)
    }
}

/// Validates that `build_id` is safe as a socket/log filename suffix.
pub fn validate_build_id(build_id: &str) -> Result<(), ClientError> {
    let valid = !build_id.is_empty()
        && build_id.len() <= 64
        && build_id.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_');
    if valid { Ok(()) } else { Err(ClientError::InvalidBuildId(build_id.to_string())) }
}

/// Whether `build_id` matches the 16-lowercase-hex-digit canonical format.
pub fn is_canonical_build_id(build_id: &str) -> bool {
    build_id.len() == 16 && build_id.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Current process effective UID derived via safe std metadata/env lookups.
pub fn current_uid() -> u32 {
    use std::os::unix::fs::MetadataExt;
    if let Ok(meta) = fs::metadata("/proc/self") {
        return meta.uid();
    }
    if let Some(uid) = std::env::var("UID").ok().and_then(|s| s.parse::<u32>().ok()) {
        return uid;
    }
    if let Some(home) = std::env::var_os("HOME")
        && let Ok(meta) = fs::metadata(home)
    {
        return meta.uid();
    }
    0
}

/// Derives the runtime directory `$XDG_RUNTIME_DIR/stave` or `/tmp/stave-<uid>`.
pub fn runtime_dir_with(xdg_runtime_dir: Option<&str>, uid: u32) -> PathBuf {
    if let Some(dir) = xdg_runtime_dir.map(str::trim).filter(|s| !s.is_empty()) {
        PathBuf::from(dir).join("stave")
    } else {
        PathBuf::from(format!("/tmp/stave-{uid}"))
    }
}

/// Derives the daemon Unix socket path from explicit `XDG_RUNTIME_DIR` and `uid`.
pub fn socket_path_with(
    xdg_runtime_dir: Option<&str>,
    uid: u32,
    build_id: &str,
) -> Result<PathBuf, ClientError> {
    validate_build_id(build_id)?;
    Ok(runtime_dir_with(xdg_runtime_dir, uid).join(format!("stage1-{build_id}.sock")))
}

/// Derives the daemon log path from explicit `XDG_RUNTIME_DIR` and `uid`.
pub fn log_path_with(
    xdg_runtime_dir: Option<&str>,
    uid: u32,
    build_id: &str,
) -> Result<PathBuf, ClientError> {
    validate_build_id(build_id)?;
    Ok(runtime_dir_with(xdg_runtime_dir, uid).join(format!("stage1-{build_id}.log")))
}

/// Derives `$XDG_RUNTIME_DIR/stave/stage1-<build id>.sock` (fallback `/tmp/stave-<uid>/...`).
pub fn socket_path(build_id: &str) -> Result<PathBuf, ClientError> {
    let xdg = std::env::var("XDG_RUNTIME_DIR").ok();
    socket_path_with(xdg.as_deref(), current_uid(), build_id)
}

/// Derives `$XDG_RUNTIME_DIR/stave/stage1-<build id>.log` (fallback `/tmp/stave-<uid>/...`).
pub fn log_path(build_id: &str) -> Result<PathBuf, ClientError> {
    let xdg = std::env::var("XDG_RUNTIME_DIR").ok();
    log_path_with(xdg.as_deref(), current_uid(), build_id)
}

/// Creates the runtime socket directory with mode `0700` if absent.
pub fn ensure_runtime_dir(dir: &Path) -> Result<(), ClientError> {
    use std::os::unix::fs::DirBuilderExt;
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(dir)
        .map_err(|e| ClientError::io("cannot create daemon runtime directory", e))
}

/// Terminal outcome of a compile/check stream.
#[derive(Clone, Debug, PartialEq)]
pub enum StreamOutcome {
    Done(DoneFrame),
    Error(ErrorFrame),
}

/// Collected stream frames from a `Build` or `Check` RPC.
#[derive(Clone, Debug, PartialEq)]
pub struct BuildStream {
    pub diagnostics: Vec<DiagFrame>,
    pub progress: Vec<ProgressFrame>,
    pub stats: Option<StatsFrame>,
    pub outcome: StreamOutcome,
}

impl BuildStream {
    pub const fn exit_code(&self) -> i32 {
        match &self.outcome {
            StreamOutcome::Done(d) => d.exit_code,
            StreamOutcome::Error(e) => e.exit_code,
        }
    }

    pub const fn is_ok(&self) -> bool {
        self.exit_code() == 0
    }

    pub const fn done(&self) -> Option<&DoneFrame> {
        match &self.outcome {
            StreamOutcome::Done(d) => Some(d),
            StreamOutcome::Error(_) => None,
        }
    }

    pub const fn error(&self) -> Option<&ErrorFrame> {
        match &self.outcome {
            StreamOutcome::Done(_) => None,
            StreamOutcome::Error(e) => Some(e),
        }
    }
}

/// Unix domain socket client speaking the resident daemon protocol.
pub struct DaemonClient {
    stream: UnixStream,
    log_path: Option<PathBuf>,
}

impl DaemonClient {
    /// Connects to the resident daemon socket at `socket_path`.
    pub fn connect(socket_path: &Path) -> Result<Self, ClientError> {
        let stream = UnixStream::connect(socket_path)
            .map_err(|e| ClientError::io("cannot connect to stage1 daemon", e))?;
        Ok(Self::from_stream(stream))
    }

    /// Connects to `socket_path` and configures optional read/write timeouts.
    pub fn connect_with_timeout(socket_path: &Path, timeout: Option<Duration>) -> Result<Self, ClientError> {
        let client = Self::connect(socket_path)?;
        client.set_read_timeout(timeout)?;
        client.set_write_timeout(timeout)?;
        Ok(client)
    }

    /// Wraps an already-connected `UnixStream` (for socket-pair testing and custom transports).
    pub fn from_stream(stream: UnixStream) -> Self {
        Self { stream, log_path: None }
    }

    /// Attaches the daemon log path included in `DaemonDied` diagnostics.
    pub fn with_log_path(mut self, log_path: PathBuf) -> Self {
        self.log_path = Some(log_path);
        self
    }

    pub fn set_read_timeout(&self, timeout: Option<Duration>) -> Result<(), ClientError> {
        self.stream
            .set_read_timeout(timeout)
            .map_err(|e| ClientError::io("cannot set daemon socket read timeout", e))
    }

    pub fn set_write_timeout(&self, timeout: Option<Duration>) -> Result<(), ClientError> {
        self.stream
            .set_write_timeout(timeout)
            .map_err(|e| ClientError::io("cannot set daemon socket write timeout", e))
    }

    pub fn send_request(&mut self, req: &Request) -> Result<(), ClientError> {
        daemon_proto::write_request(&mut self.stream, req)?;
        self.stream.flush().map_err(|e| ClientError::io("cannot flush daemon request", e))
    }

    pub fn recv_response(&mut self) -> Result<Response, ClientError> {
        match daemon_proto::read_response(&mut self.stream) {
            Ok(resp) => Ok(resp),
            Err(ProtoError::UnexpectedEof) => {
                Err(ClientError::DaemonDied { log_path: self.log_path.clone() })
            }
            Err(ProtoError::Io {
                kind: ErrorKind::ConnectionReset | ErrorKind::BrokenPipe | ErrorKind::UnexpectedEof,
                ..
            }) => Err(ClientError::DaemonDied { log_path: self.log_path.clone() }),
            Err(e) => Err(ClientError::Proto(e)),
        }
    }

    pub fn recv_response_or_eof(&mut self) -> Result<Option<Response>, ClientError> {
        match daemon_proto::read_response_or_eof(&mut self.stream) {
            Ok(resp) => Ok(resp),
            Err(ProtoError::UnexpectedEof) => {
                Err(ClientError::DaemonDied { log_path: self.log_path.clone() })
            }
            Err(e) => Err(ClientError::Proto(e)),
        }
    }

    /// Sends `Hello` and verifies matching protocol version and `build_id`.
    pub fn handshake(&mut self, expected_build_id: &str) -> Result<HelloAckFrame, ClientError> {
        self.send_request(&Request::Hello(HelloRequest {
            build_id: expected_build_id.to_string(),
            protocol_version: PROTOCOL_VERSION,
        }))?;
        match self.recv_response()? {
            Response::HelloAck(ack) => {
                if ack.protocol_version != PROTOCOL_VERSION {
                    return Err(ClientError::ProtocolVersionMismatch {
                        expected: PROTOCOL_VERSION,
                        got: ack.protocol_version,
                    });
                }
                if !ack.accepted || ack.build_id != expected_build_id {
                    return Err(ClientError::BuildIdMismatch {
                        expected: expected_build_id.to_string(),
                        got: ack.build_id,
                        reason: ack.mismatch_reason,
                    });
                }
                Ok(*ack)
            }
            Response::Error(err) => Err(ClientError::DaemonError(err)),
            other => Err(ClientError::UnexpectedFrame { expected: "HelloAck", got: other.kind_name() }),
        }
    }

    /// Sends a `Build` request and collects the entire response stream until `Done` or `Error`.
    pub fn build(&mut self, req: &BuildRequest) -> Result<BuildStream, ClientError> {
        self.build_streaming(req, &mut |_| {}, &mut |_| {})
    }

    /// Sends a `Build` request, streaming diagnostics and progress to callbacks as they arrive.
    pub fn build_streaming(
        &mut self,
        req: &BuildRequest,
        on_diag: &mut dyn FnMut(&DiagFrame),
        on_progress: &mut dyn FnMut(&ProgressFrame),
    ) -> Result<BuildStream, ClientError> {
        self.send_request(&Request::Build(Box::new(req.clone())))?;
        self.collect_compile_stream(on_diag, on_progress)
    }

    /// Sends a `Check` request and collects the entire response stream until `Done` or `Error`.
    pub fn check(&mut self, req: &CheckRequest) -> Result<BuildStream, ClientError> {
        self.check_streaming(req, &mut |_| {}, &mut |_| {})
    }

    /// Sends a `Check` request, streaming diagnostics and progress to callbacks as they arrive.
    pub fn check_streaming(
        &mut self,
        req: &CheckRequest,
        on_diag: &mut dyn FnMut(&DiagFrame),
        on_progress: &mut dyn FnMut(&ProgressFrame),
    ) -> Result<BuildStream, ClientError> {
        self.send_request(&Request::Check(Box::new(req.clone())))?;
        self.collect_compile_stream(on_diag, on_progress)
    }

    fn collect_compile_stream(
        &mut self,
        on_diag: &mut dyn FnMut(&DiagFrame),
        on_progress: &mut dyn FnMut(&ProgressFrame),
    ) -> Result<BuildStream, ClientError> {
        let mut diagnostics = Vec::new();
        let mut progress = Vec::new();
        let mut stats = None;
        loop {
            match self.recv_response()? {
                Response::Diag(d) => {
                    on_diag(&d);
                    diagnostics.push(d);
                }
                Response::Progress(p) => {
                    on_progress(&p);
                    progress.push(p);
                }
                Response::Stats(s) => stats = Some(*s),
                Response::Done(d) => {
                    return Ok(BuildStream {
                        diagnostics,
                        progress,
                        stats,
                        outcome: StreamOutcome::Done(*d),
                    });
                }
                Response::Error(e) => {
                    return Ok(BuildStream {
                        diagnostics,
                        progress,
                        stats,
                        outcome: StreamOutcome::Error(e),
                    });
                }
                Response::HelloAck(_) => {
                    return Err(ClientError::UnexpectedFrame {
                        expected: "Diag|Progress|Stats|Done|Error",
                        got: "HelloAck",
                    });
                }
            }
        }
    }

    /// Requests current daemon status and heap telemetry.
    pub fn status(&mut self) -> Result<StatsFrame, ClientError> {
        self.send_request(&Request::Status)?;
        match self.recv_response()? {
            Response::Stats(s) => Ok(*s),
            Response::Error(e) => Err(ClientError::DaemonError(e)),
            other => Err(ClientError::UnexpectedFrame { expected: "Stats", got: other.kind_name() }),
        }
    }

    /// Evicts cached sessions for `root`.
    pub fn evict(&mut self, root: &str) -> Result<DoneFrame, ClientError> {
        self.send_request(&Request::Evict(EvictRequest { root: root.to_string() }))?;
        loop {
            match self.recv_response()? {
                Response::Progress(_) => {}
                Response::Done(d) => return Ok(*d),
                Response::Error(e) => return Err(ClientError::DaemonError(e)),
                other => {
                    return Err(ClientError::UnexpectedFrame { expected: "Done", got: other.kind_name() });
                }
            }
        }
    }

    /// Requests daemon shutdown, returning optional completion confirmation or `None` if the
    /// daemon closed the socket directly.
    pub fn shutdown(&mut self) -> Result<Option<DoneFrame>, ClientError> {
        self.send_request(&Request::Shutdown)?;
        match self.recv_response_or_eof() {
            Ok(Some(Response::Done(d))) => Ok(Some(*d)),
            Ok(None) => Ok(None),
            Ok(Some(Response::Error(e))) => Err(ClientError::DaemonError(e)),
            Ok(Some(other)) => Err(ClientError::UnexpectedFrame {
                expected: "Done",
                got: other.kind_name(),
            }),
            Err(ClientError::DaemonDied { .. }) => Ok(None),
            Err(e) => Err(e),
        }
    }
}

#[derive(Default)]
struct RawCompilerTable {
    gpu_mem: Option<String>,
    idle_exit: Option<String>,
}

#[derive(Clone, Debug)]
enum TomlVal {
    Str(String),
    InlineTable(Vec<(Vec<String>, TomlVal)>),
    Other,
}

struct TomlScanner<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
    path: &'a Path,
}

impl<'a> TomlScanner<'a> {
    fn new(text: &'a str, path: &'a Path) -> Self {
        Self { src: text.as_bytes(), pos: 0, line: 1, path }
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T, ConfigError> {
        Err(ConfigError::TomlSyntax { path: self.path.to_path_buf(), line: self.line, message: msg.into() })
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn advance(&mut self, n: usize) {
        for &b in &self.src[self.pos..self.pos + n] {
            if b == b'\n' {
                self.line += 1;
            }
        }
        self.pos += n;
    }

    fn ws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t')) {
            self.pos += 1;
        }
    }

    fn skip_comment(&mut self) {
        if self.peek() == Some(b'#') {
            while let Some(b) = self.peek() {
                if b == b'\n' {
                    break;
                }
                self.pos += 1;
            }
        }
    }

    fn ws_nl(&mut self) {
        loop {
            self.ws();
            self.skip_comment();
            match self.peek() {
                Some(b'\n') => self.advance(1),
                Some(b'\r') if self.src.get(self.pos + 1) == Some(&b'\n') => self.advance(2),
                _ => return,
            }
        }
    }

    fn eol(&mut self) -> Result<(), ConfigError> {
        self.ws();
        self.skip_comment();
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.advance(1);
                Ok(())
            }
            Some(b'\r') if self.src.get(self.pos + 1) == Some(&b'\n') => {
                self.advance(2);
                Ok(())
            }
            Some(b) => self.err(format!("unexpected character `{}` at end of line", char::from(b))),
        }
    }

    fn simple_key(&mut self) -> Result<String, ConfigError> {
        match self.peek() {
            Some(b'"') => self.basic_string(),
            Some(b'\'') => self.literal_string(),
            Some(_) => {
                let start = self.pos;
                while matches!(
                    self.peek(),
                    Some(b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b'-')
                ) {
                    self.pos += 1;
                }
                if self.pos == start {
                    return self.err("expected key");
                }
                Ok(String::from_utf8_lossy(&self.src[start..self.pos]).into_owned())
            }
            None => self.err("expected key"),
        }
    }

    fn dotted_key(&mut self) -> Result<Vec<String>, ConfigError> {
        let mut parts = vec![self.simple_key()?];
        loop {
            let save = self.pos;
            self.ws();
            if self.peek() == Some(b'.') {
                self.pos += 1;
                self.ws();
                parts.push(self.simple_key()?);
            } else {
                self.pos = save;
                return Ok(parts);
            }
        }
    }

    fn hex_char(&mut self, digits: usize) -> Result<char, ConfigError> {
        let mut v = 0u32;
        for _ in 0..digits {
            let d = match self.peek() {
                Some(c @ b'0'..=b'9') => c - b'0',
                Some(c @ b'a'..=b'f') => c - b'a' + 10,
                Some(c @ b'A'..=b'F') => c - b'A' + 10,
                _ => return self.err("invalid unicode escape"),
            };
            v = v * 16 + u32::from(d);
            self.pos += 1;
        }
        char::from_u32(v).ok_or_else(|| ConfigError::TomlSyntax {
            path: self.path.to_path_buf(),
            line: self.line,
            message: "invalid unicode scalar value".to_string(),
        })
    }

    fn basic_string(&mut self) -> Result<String, ConfigError> {
        self.pos += 1; // opening `"`
        if self.src[self.pos..].starts_with(b"\"\"") {
            self.pos += 2;
            return self.multiline_basic_string();
        }
        let mut out = Vec::new();
        loop {
            match self.peek() {
                Some(b'"') => {
                    self.pos += 1;
                    break;
                }
                Some(b'\\') => {
                    self.pos += 1;
                    let esc = self.peek();
                    self.pos += usize::from(esc.is_some());
                    let ch = match esc {
                        Some(b'"') => '"',
                        Some(b'\\') => '\\',
                        Some(b'n') => '\n',
                        Some(b't') => '\t',
                        Some(b'r') => '\r',
                        Some(b'b') => '\u{8}',
                        Some(b'f') => '\u{c}',
                        Some(b'e') => '\u{1b}',
                        Some(b'u') => self.hex_char(4)?,
                        Some(b'U') => self.hex_char(8)?,
                        _ => return self.err("invalid string escape"),
                    };
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                Some(b'\n' | b'\r') | None => return self.err("unterminated string"),
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
            }
        }
        String::from_utf8(out).map_err(|_| ConfigError::TomlSyntax {
            path: self.path.to_path_buf(),
            line: self.line,
            message: "invalid UTF-8 in string".to_string(),
        })
    }

    fn multiline_basic_string(&mut self) -> Result<String, ConfigError> {
        if self.peek() == Some(b'\n') {
            self.advance(1);
        } else if self.src[self.pos..].starts_with(b"\r\n") {
            self.advance(2);
        }
        let mut out = Vec::new();
        loop {
            if self.src[self.pos..].starts_with(b"\"\"\"") {
                self.pos += 3;
                break;
            }
            match self.peek() {
                Some(b'\\') => {
                    self.pos += 1;
                    match self.peek() {
                        Some(b'"') => {
                            out.push(b'"');
                            self.pos += 1;
                        }
                        Some(b'\\') => {
                            out.push(b'\\');
                            self.pos += 1;
                        }
                        Some(b'n') => {
                            out.push(b'\n');
                            self.pos += 1;
                        }
                        Some(b't') => {
                            out.push(b'\t');
                            self.pos += 1;
                        }
                        Some(b'r') => {
                            out.push(b'\r');
                            self.pos += 1;
                        }
                        Some(b'\n' | b'\r' | b' ' | b'\t') => self.ws_nl(),
                        _ => return self.err("invalid multiline escape"),
                    }
                }
                Some(b'\n') => {
                    out.push(b'\n');
                    self.advance(1);
                }
                Some(c) => {
                    out.push(c);
                    self.pos += 1;
                }
                None => return self.err("unterminated multiline string"),
            }
        }
        String::from_utf8(out).map_err(|_| ConfigError::TomlSyntax {
            path: self.path.to_path_buf(),
            line: self.line,
            message: "invalid UTF-8 in string".to_string(),
        })
    }

    fn literal_string(&mut self) -> Result<String, ConfigError> {
        self.pos += 1; // opening `'`
        if self.src[self.pos..].starts_with(b"''") {
            self.pos += 2;
            if self.peek() == Some(b'\n') {
                self.advance(1);
            } else if self.src[self.pos..].starts_with(b"\r\n") {
                self.advance(2);
            }
            let start = self.pos;
            while !self.src[self.pos..].starts_with(b"'''") {
                if self.peek().is_none() {
                    return self.err("unterminated multiline literal string");
                }
                self.advance(1);
            }
            let text = std::str::from_utf8(&self.src[start..self.pos]).map_err(|_| ConfigError::TomlSyntax {
                path: self.path.to_path_buf(),
                line: self.line,
                message: "invalid UTF-8 in string".to_string(),
            })?;
            self.pos += 3;
            return Ok(text.to_string());
        }
        let start = self.pos;
        loop {
            match self.peek() {
                Some(b'\'') => break,
                Some(b'\n' | b'\r') | None => return self.err("unterminated literal string"),
                Some(_) => self.pos += 1,
            }
        }
        let s = std::str::from_utf8(&self.src[start..self.pos]).map_err(|_| ConfigError::TomlSyntax {
            path: self.path.to_path_buf(),
            line: self.line,
            message: "invalid UTF-8 in string".to_string(),
        })?;
        self.pos += 1;
        Ok(s.to_string())
    }

    fn value(&mut self, depth: usize) -> Result<TomlVal, ConfigError> {
        if depth > MAX_TOML_DEPTH {
            return self.err("nesting exceeds maximum depth");
        }
        match self.peek() {
            Some(b'"') => self.basic_string().map(TomlVal::Str),
            Some(b'\'') => self.literal_string().map(TomlVal::Str),
            Some(b'[') => {
                self.pos += 1;
                loop {
                    self.ws_nl();
                    if self.peek() == Some(b']') {
                        self.pos += 1;
                        return Ok(TomlVal::Other);
                    }
                    let _ = self.value(depth + 1)?;
                    self.ws_nl();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(TomlVal::Other);
                        }
                        _ => return self.err("expected `,` or `]` in array"),
                    }
                }
            }
            Some(b'{') => {
                self.pos += 1;
                let mut entries = Vec::new();
                let mut seen = BTreeSet::new();
                loop {
                    self.ws();
                    if self.peek() == Some(b'}') {
                        self.pos += 1;
                        return Ok(TomlVal::InlineTable(entries));
                    }
                    let k = self.dotted_key()?;
                    if !seen.insert(k.clone()) {
                        return Err(ConfigError::DuplicateKey {
                            path: self.path.to_path_buf(),
                            key: k.join("."),
                        });
                    }
                    self.ws();
                    if self.peek() != Some(b'=') {
                        return self.err("expected `=` in inline table");
                    }
                    self.pos += 1;
                    self.ws();
                    let v = self.value(depth + 1)?;
                    entries.push((k, v));
                    self.ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(TomlVal::InlineTable(entries));
                        }
                        _ => return self.err("expected `,` or `}` in inline table"),
                    }
                }
            }
            Some(_) => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if matches!(b, b' ' | b'\t' | b'\n' | b'\r' | b'#' | b',' | b']' | b'}') {
                        break;
                    }
                    self.pos += 1;
                }
                if self.pos == start {
                    return self.err("expected value");
                }
                Ok(TomlVal::Other)
            }
            None => self.err("expected value"),
        }
    }
}

fn parse_compiler_toml(text: &str, path: &Path) -> Result<RawCompilerTable, ConfigError> {
    let mut sc = TomlScanner::new(text, path);
    let mut out = RawCompilerTable::default();
    let mut table: Vec<String> = Vec::new();
    let mut seen_headers: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut seen_keys: BTreeSet<Vec<String>> = BTreeSet::new();

    loop {
        sc.ws_nl();
        if sc.peek().is_none() {
            return Ok(out);
        }
        if sc.peek() == Some(b'[') {
            sc.pos += 1;
            let is_array_table = sc.peek() == Some(b'[');
            if is_array_table {
                sc.pos += 1;
            }
            sc.ws();
            let header = sc.dotted_key()?;
            sc.ws();
            if sc.peek() != Some(b']') {
                return sc.err("expected `]` after table header");
            }
            sc.pos += 1;
            if is_array_table {
                if sc.peek() != Some(b']') {
                    return sc.err("expected `]]` after array table header");
                }
                sc.pos += 1;
            }
            sc.eol()?;
            if !is_array_table && (!seen_headers.insert(header.clone()) || seen_keys.contains(&header)) {
                let key = header.join(".");
                return Err(ConfigError::DuplicateKey { path: path.to_path_buf(), key });
            }
            table = header;
            continue;
        }

        let rel_key = sc.dotted_key()?;
        sc.ws();
        if sc.peek() != Some(b'=') {
            return sc.err("expected `=` after key");
        }
        sc.pos += 1;
        sc.ws();
        let val = sc.value(0)?;
        sc.eol()?;

        let mut full = table.clone();
        full.extend(rel_key);
        if !seen_keys.insert(full.clone()) {
            return Err(ConfigError::DuplicateKey { path: path.to_path_buf(), key: full.join(".") });
        }
        apply_compiler_entry(&mut out, &full, val, path)?;
    }
}

fn apply_compiler_entry(
    out: &mut RawCompilerTable,
    full_key: &[String],
    val: TomlVal,
    path: &Path,
) -> Result<(), ConfigError> {
    match full_key {
        [sec] if sec == "compiler" => match val {
            TomlVal::InlineTable(entries) => {
                for (sub, sub_val) in entries {
                    let mut nested = vec!["compiler".to_string()];
                    nested.extend(sub);
                    apply_compiler_entry(out, &nested, sub_val, path)?;
                }
            }
            _ => {
                return Err(ConfigError::WrongType {
                    path: path.to_path_buf(),
                    key: "compiler",
                    expected: "table",
                });
            }
        },
        [sec, key] if sec == "compiler" => match key.as_str() {
            "gpu_mem" => match val {
                TomlVal::Str(s) => out.gpu_mem = Some(s),
                _ => {
                    return Err(ConfigError::WrongType {
                        path: path.to_path_buf(),
                        key: "gpu_mem",
                        expected: "string",
                    });
                }
            },
            "idle_exit" => match val {
                TomlVal::Str(s) => out.idle_exit = Some(s),
                _ => {
                    return Err(ConfigError::WrongType {
                        path: path.to_path_buf(),
                        key: "idle_exit",
                        expected: "string",
                    });
                }
            },
            _ => {
                return Err(ConfigError::UnknownCompilerKey { path: path.to_path_buf(), key: key.clone() });
            }
        },
        [sec, sub, ..] if sec == "compiler" => {
            return Err(ConfigError::UnknownCompilerKey { path: path.to_path_buf(), key: sub.clone() });
        }
        _ => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::os::unix::net::UnixStream;
    use std::thread;

    use crate::daemon_proto::{
        BuildCommand, BuildOptions, CompilerMode, DiagSeverity, DumpFlags, HeapBudget, PackageFile,
        RanOn, StageTimingWire, TargetKind, read_request, write_response,
    };

    use super::*;

    #[test]
    fn gpu_mem_spec_parsing_and_resolution() {
        assert_eq!(GpuMemSpec::parse("50%"), Ok(GpuMemSpec::Percent(50)));
        assert_eq!(GpuMemSpec::parse("1%"), Ok(GpuMemSpec::Percent(1)));
        assert_eq!(GpuMemSpec::parse("100%"), Ok(GpuMemSpec::Percent(100)));
        assert_eq!(GpuMemSpec::parse("65536KiB"), Ok(GpuMemSpec::Bytes(64 * 1024 * 1024)));
        assert_eq!(GpuMemSpec::parse("64MiB"), Ok(GpuMemSpec::Bytes(64 * 1024 * 1024)));
        assert_eq!(GpuMemSpec::parse("24GiB"), Ok(GpuMemSpec::Bytes(24 * 1024 * 1024 * 1024)));
        assert_eq!(GpuMemSpec::parse("1TiB"), Ok(GpuMemSpec::Bytes(1024 * 1024 * 1024 * 1024)));
        assert_eq!(GpuMemSpec::parse("67108864B"), Ok(GpuMemSpec::Bytes(64 * 1024 * 1024)));

        // Resolution against free memory (48 GiB)
        let free_48g = 48 * 1024 * 1024 * 1024;
        assert_eq!(GpuMemSpec::Percent(50).resolve_bytes(free_48g), Ok(24 * 1024 * 1024 * 1024));
        assert_eq!(GpuMemSpec::Percent(50).resolve_env_value(Some(free_48g)), Ok("24GiB".to_string()));
        assert_eq!(GpuMemSpec::Percent(50).resolve_env_value(None), Ok("50%".to_string()));
        assert_eq!(GpuMemSpec::Bytes(24 * 1024 * 1024 * 1024).to_env_value(), "24GiB");

        // Percentage resolving below 64 MiB fails
        assert!(matches!(
            GpuMemSpec::Percent(50).resolve_bytes(100 * 1024 * 1024),
            Err(ConfigError::BelowMinimum { .. })
        ));

        for bad in [
            "", "0%", "101%", "050%", "-5%", "50 %", "512KiB", "32MiB", "0MiB", "064MiB", "1.5GiB",
            "24GB", "24 GiB", "10_0MiB", "+64MiB", "64",
        ] {
            assert!(GpuMemSpec::parse(bad).is_err(), "{bad:?}");
        }
    }

    #[test]
    fn config_precedence_and_toml_edge_cases() {
        let def = CompilerConfig::default();
        assert_eq!(def.gpu_mem, GpuMemSpec::Percent(50));
        assert_eq!(def.gpu_heap_max_env(), "50%");
        assert_eq!(def.idle_exit_secs, 1800);

        let user = r#"
# global compiler defaults
[compiler]
gpu_mem = "24GiB"
idle_exit = "1h"
"#;
        let project = r#"
name = "app"
kind = "bin"

[dependencies]
prims = { path = "prims/cpu" }

[target."x86_64-linux-v3".dependencies]
extra = { path = "extra", }

[run]
stack = "8MiB"

[compiler]
gpu_mem = '75%'
"#;
        let cfg = CompilerConfig::load_from_toml(Some(user), Some(project)).unwrap();
        assert_eq!(cfg.gpu_mem, GpuMemSpec::Percent(75));
        assert_eq!(cfg.gpu_mem_raw, "75%");
        // Project overrode `gpu_mem` only; `idle_exit` remains from user config.
        assert_eq!(cfg.idle_exit_secs, 3600);
        assert_eq!(cfg.idle_exit_raw, "1h");
        assert_eq!(cfg.gpu_heap_max_env(), "75%");
        assert_eq!(
            cfg.resolve_gpu_heap_max(Some("12GiB"), Some(48 * 1024 * 1024 * 1024)),
            Ok("12GiB".to_string())
        );

        // Dotted and inline table forms
        let dotted = "compiler.gpu_mem = \"128MiB\"\ncompiler.idle_exit = \"45s\"\n";
        let cfg_dotted = CompilerConfig::load_from_toml(None, Some(dotted)).unwrap();
        assert_eq!(cfg_dotted.gpu_mem, GpuMemSpec::Bytes(128 * 1024 * 1024));
        assert_eq!(cfg_dotted.idle_exit_secs, 45);

        let inline = "compiler = { gpu_mem = \"256MiB\", idle_exit = \"5m\" }\n";
        let cfg_inline = CompilerConfig::load_from_toml(None, Some(inline)).unwrap();
        assert_eq!(cfg_inline.gpu_mem, GpuMemSpec::Bytes(256 * 1024 * 1024));
        assert_eq!(cfg_inline.idle_exit_secs, 300);

        // Validation errors
        assert!(matches!(
            CompilerConfig::load_from_toml(Some("[compiler]\ngpu_mem = 50\n"), None),
            Err(ConfigError::WrongType { key: "gpu_mem", .. })
        ));
        assert!(matches!(
            CompilerConfig::load_from_toml(Some("[compiler]\nunknown = \"x\"\n"), None),
            Err(ConfigError::UnknownCompilerKey { .. })
        ));
        assert!(matches!(
            CompilerConfig::load_from_toml(Some("[compiler]\ngpu_mem = \"50%\"\ngpu_mem = \"60%\"\n"), None),
            Err(ConfigError::DuplicateKey { .. })
        ));
    }

    #[test]
    fn config_files_and_user_path_resolution() {
        assert_eq!(
            CompilerConfig::user_config_path_with(Some("/xdg/cfg"), Some("/home/u")),
            Some(PathBuf::from("/xdg/cfg/stave/config.toml"))
        );
        assert_eq!(
            CompilerConfig::user_config_path_with(Some(""), Some("/home/u")),
            Some(PathBuf::from("/home/u/.config/stave/config.toml"))
        );
        assert_eq!(CompilerConfig::user_config_path_with(None, None), None);

        let tmp = std::env::temp_dir().join(format!("stave_daemon_cfg_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(tmp.join("proj")).unwrap();
        let user_cfg = tmp.join("user_config.toml");
        let proj_toml = tmp.join("proj/stave.toml");
        fs::write(&user_cfg, "[compiler]\ngpu_mem = \"16GiB\"\nidle_exit = \"20m\"\n").unwrap();
        fs::write(&proj_toml, "name = \"p\"\n[compiler]\ngpu_mem = \"131072KiB\"\n").unwrap();

        let loaded = CompilerConfig::load_from_paths(Some(&user_cfg), Some(&proj_toml)).unwrap();
        assert_eq!(loaded.gpu_mem, GpuMemSpec::Bytes(128 * 1024 * 1024));
        assert_eq!(loaded.gpu_heap_max_env(), "128MiB");
        assert_eq!(loaded.idle_exit_secs, 1200);
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn socket_and_log_path_derivation() {
        let id = "3f2a9c0d17e4b852";
        assert!(is_canonical_build_id(id));
        assert!(!is_canonical_build_id("3F2A9C0D17E4B852"));
        assert!(!is_canonical_build_id("short"));

        assert_eq!(
            socket_path_with(Some("/run/user/1000"), 1000, id).unwrap(),
            PathBuf::from("/run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock")
        );
        assert_eq!(
            log_path_with(Some("/run/user/1000"), 1000, id).unwrap(),
            PathBuf::from("/run/user/1000/stave/stage1-3f2a9c0d17e4b852.log")
        );
        assert_eq!(
            socket_path_with(None, 1000, id).unwrap(),
            PathBuf::from("/tmp/stave-1000/stage1-3f2a9c0d17e4b852.sock")
        );
        assert_eq!(
            log_path_with(Some(""), 42, id).unwrap(),
            PathBuf::from("/tmp/stave-42/stage1-3f2a9c0d17e4b852.log")
        );

        for bad in ["", "../evil", "a/b", "a\0b", "x.y"] {
            assert!(matches!(socket_path_with(None, 1000, bad), Err(ClientError::InvalidBuildId(_))));
        }

        let dir = std::env::temp_dir().join(format!("stave_runtime_dir_{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let nested = dir.join("stave");
        ensure_runtime_dir(&nested).unwrap();
        assert!(nested.is_dir());
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(fs::metadata(&nested).unwrap().permissions().mode() & 0o777, 0o700);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn unix_stream_pair_handshake_build_evict_and_shutdown() {
        let (client_sock, mut server_sock) = UnixStream::pair().unwrap();
        let build_id = "3f2a9c0d17e4b852".to_string();
        let heap = HeapBudget {
            free_device_bytes: 48 * 1024 * 1024 * 1024,
            total_device_bytes: 48 * 1024 * 1024 * 1024,
            heap_max_bytes: 24 * 1024 * 1024 * 1024,
            heap_used_bytes: 512 * 1024 * 1024,
            gpu_mem_spec: "50%".to_string(),
        };

        let srv_build_id = build_id.clone();
        let srv_heap = heap.clone();
        let server = thread::spawn(move || {
            // 1. Handshake
            let req = read_request(&mut server_sock).unwrap();
            assert_eq!(
                req,
                Request::Hello(HelloRequest {
                    build_id: srv_build_id.clone(),
                    protocol_version: PROTOCOL_VERSION,
                })
            );
            write_response(
                &mut server_sock,
                &Response::hello_ack(HelloAckFrame {
                    accepted: true,
                    build_id: srv_build_id.clone(),
                    protocol_version: PROTOCOL_VERSION,
                    device_name: "NVIDIA RTX A6000".to_string(),
                    cc_major: 8,
                    cc_minor: 6,
                    heap: srv_heap.clone(),
                    mismatch_reason: None,
                }),
            )
            .unwrap();

            // 2. Build streaming: Progress -> Diag -> Stats -> Done
            let req = read_request(&mut server_sock).unwrap();
            assert!(matches!(req, Request::Build(_)));
            write_response(
                &mut server_sock,
                &Response::Progress(ProgressFrame {
                    stage: "lex".to_string(),
                    ms: 1.5,
                    items: 100,
                    rounds: Some(1),
                    fallbacks: Some(0),
                }),
            )
            .unwrap();
            write_response(
                &mut server_sock,
                &Response::Diag(DiagFrame {
                    json: r#"{"kind":"diagnostic","code":"E0201"}"#.to_string(),
                    severity: DiagSeverity::Warning,
                    code: "E0201".to_string(),
                }),
            )
            .unwrap();
            write_response(
                &mut server_sock,
                &Response::stats(StatsFrame {
                    build_id: srv_build_id.clone(),
                    device_name: "NVIDIA RTX A6000".to_string(),
                    cc_major: 8,
                    cc_minor: 6,
                    heap: srv_heap,
                    sessions: 1,
                    idle_secs: 0,
                    idle_exit_secs: 1800,
                    idle_exit_spec: "30m".to_string(),
                    socket_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock".to_string(),
                    log_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.log".to_string(),
                    pid: Some(1234),
                }),
            )
            .unwrap();
            write_response(
                &mut server_sock,
                &Response::done(DoneFrame {
                    exit_code: 0,
                    artifact: Some("./app".to_string()),
                    summary: "compiled on GPU (stage1, NVIDIA RTX A6000) in 12 ms".to_string(),
                    timings: vec![StageTimingWire {
                        stage: "lex".to_string(),
                        ms: 1.5,
                        items: 100,
                        rounds: Some(1),
                        fallbacks: Some(0),
                    }],
                    ran_on: RanOn::Gpu,
                }),
            )
            .unwrap();

            // 3. Evict
            assert_eq!(
                read_request(&mut server_sock).unwrap(),
                Request::Evict(EvictRequest { root: "/proj/app".to_string() })
            );
            write_response(
                &mut server_sock,
                &Response::done(DoneFrame {
                    exit_code: 0,
                    artifact: None,
                    summary: "evicted 1 sessions".to_string(),
                    timings: vec![],
                    ran_on: RanOn::Gpu,
                }),
            )
            .unwrap();

            // 4. Shutdown
            assert_eq!(read_request(&mut server_sock).unwrap(), Request::Shutdown);
            write_response(
                &mut server_sock,
                &Response::done(DoneFrame {
                    exit_code: 0,
                    artifact: None,
                    summary: "daemon shutting down".to_string(),
                    timings: vec![],
                    ran_on: RanOn::Gpu,
                }),
            )
            .unwrap();
        });

        let mut client = DaemonClient::from_stream(client_sock);
        let ack = client.handshake(&build_id).unwrap();
        assert!(ack.accepted);
        assert_eq!(ack.device_name, "NVIDIA RTX A6000");

        let mut diags_seen = Vec::new();
        let mut stages_seen = Vec::new();
        let req = BuildRequest {
            root: "/proj/app".to_string(),
            command: BuildCommand::Build,
            options: BuildOptions {
                compiler: CompilerMode::Auto,
                target: TargetKind::X86_64LinuxV2,
                release: true,
                timings: true,
                alloc_check: false,
                diagnostics: daemon_proto::DiagMode::Human,
                dumps: DumpFlags::IR,
                dump_dir: Some("dumps".to_string()),
                features: vec![],
                out_path: Some("./app".to_string()),
                test_panic_at: None,
                test_lex_sparse_slots: None,
            },
            files: vec![PackageFile {
                path: "src/main.stv".to_string(),
                mtime_ns: 42,
                size: 120,
                hash128: [7u8; 16],
            }],
        };
        let stream = client
            .build_streaming(&req, &mut |d| diags_seen.push(d.code.clone()), &mut |p| {
                stages_seen.push(p.stage.clone())
            })
            .unwrap();
        assert!(stream.is_ok());
        assert_eq!(diags_seen, ["E0201"]);
        assert_eq!(stages_seen, ["lex"]);
        assert!(stream.stats.is_some());
        assert_eq!(stream.done().unwrap().artifact.as_deref(), Some("./app"));

        let evicted = client.evict("/proj/app").unwrap();
        assert_eq!(evicted.summary, "evicted 1 sessions");

        let down = client.shutdown().unwrap().unwrap();
        assert_eq!(down.summary, "daemon shutting down");
        server.join().unwrap();
    }

    #[test]
    fn unix_stream_pair_mismatch_and_daemon_died_eof() {
        let (client_sock, mut server_sock) = UnixStream::pair().unwrap();
        let server = thread::spawn(move || {
            let _ = read_request(&mut server_sock).unwrap();
            write_response(
                &mut server_sock,
                &Response::hello_ack(HelloAckFrame {
                    accepted: false,
                    build_id: "aaaaaaaaaaaaaaaa".to_string(),
                    protocol_version: PROTOCOL_VERSION,
                    device_name: "NVIDIA RTX A6000".to_string(),
                    cc_major: 8,
                    cc_minor: 6,
                    heap: HeapBudget {
                        free_device_bytes: 1024 * 1024 * 1024,
                        total_device_bytes: 1024 * 1024 * 1024,
                        heap_max_bytes: 512 * 1024 * 1024,
                        heap_used_bytes: 0,
                        gpu_mem_spec: "50%".to_string(),
                    },
                    mismatch_reason: Some("stale daemon".to_string()),
                }),
            )
            .unwrap();
        });
        let mut client = DaemonClient::from_stream(client_sock);
        let err = client.handshake("bbbbbbbbbbbbbbbb").unwrap_err();
        assert!(matches!(err, ClientError::BuildIdMismatch { .. }));
        server.join().unwrap();

        // Abrupt EOF mid-Check reports DaemonDied with log path.
        let (client_sock, mut server_sock) = UnixStream::pair().unwrap();
        let server = thread::spawn(move || {
            let _ = read_request(&mut server_sock).unwrap();
            drop(server_sock);
        });
        let mut client =
            DaemonClient::from_stream(client_sock).with_log_path(PathBuf::from("/tmp/stage1.log"));
        let err = client
            .check(&CheckRequest {
                root: ".".to_string(),
                options: BuildOptions::new(TargetKind::X86_64LinuxV2),
                files: vec![],
            })
            .unwrap_err();
        assert_eq!(err, ClientError::DaemonDied { log_path: Some(PathBuf::from("/tmp/stage1.log")) });
        server.join().unwrap();

        // Check streaming returning an Error frame (panic report) and Status frame.
        let (client_sock, mut server_sock) = UnixStream::pair().unwrap();
        let server = thread::spawn(move || {
            let req = read_request(&mut server_sock).unwrap();
            assert!(matches!(req, Request::Check(_)));
            write_response(
                &mut server_sock,
                &Response::Error(ErrorFrame {
                    exit_code: 3,
                    code: None,
                    report: "panic: StackOverflow".to_string(),
                    is_panic: true,
                }),
            )
            .unwrap();

            assert_eq!(read_request(&mut server_sock).unwrap(), Request::Status);
            write_response(
                &mut server_sock,
                &Response::stats(StatsFrame {
                    build_id: "3f2a9c0d17e4b852".to_string(),
                    device_name: "NVIDIA RTX A6000".to_string(),
                    cc_major: 8,
                    cc_minor: 6,
                    heap: HeapBudget {
                        free_device_bytes: 1024 * 1024 * 1024,
                        total_device_bytes: 1024 * 1024 * 1024,
                        heap_max_bytes: 512 * 1024 * 1024,
                        heap_used_bytes: 64 * 1024 * 1024,
                        gpu_mem_spec: "50%".to_string(),
                    },
                    sessions: 3,
                    idle_secs: 4,
                    idle_exit_secs: 1800,
                    idle_exit_spec: "30m".to_string(),
                    socket_path: "/tmp/s.sock".to_string(),
                    log_path: "/tmp/s.log".to_string(),
                    pid: Some(77),
                }),
            )
            .unwrap();
        });
        let mut client = DaemonClient::from_stream(client_sock);
        let res = client
            .check(&CheckRequest {
                root: ".".to_string(),
                options: BuildOptions::new(TargetKind::GpuSm86),
                files: vec![],
            })
            .unwrap();
        assert_eq!(res.exit_code(), 3);
        assert_eq!(res.error().unwrap().report, "panic: StackOverflow");
        let st = client.status().unwrap();
        assert_eq!((st.sessions, st.pid), (3, Some(77)));
        server.join().unwrap();
    }
}
