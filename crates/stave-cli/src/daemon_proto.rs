//! Wire framing and CBOR map codec for the resident stage1 daemon protocol
//! (`contracts/resident-protocol.md`).
//!
//! Each wire message is framed as a 4-byte little-endian payload length followed by a definite-length
//! CBOR map containing a `"kind"` field. The `Fail` frame layout `{ "kind": "Fail", "exit": 3,
//! "report": <text> }` aligns byte-for-byte with [`PANIC_SINK_CBOR_PREFIX`] used by the GPU shim
//! panic sink (`contracts/host-channel.md` opcode 42).

use std::fmt;
use std::io::{ErrorKind, Read, Write};
use std::str::FromStr;

use stave_driver::select::CompilerChoice;
use stave_target::{A64Ext, Triple, X86Level};

/// Current wire protocol version (`Hello.protocol`).
pub const PROTOCOL_VERSION: u16 = 1;

/// Maximum wire frame payload size (16 MiB).
pub const MAX_FRAME_LEN: usize = 16 * 1024 * 1024;

/// Maximum UTF-8 string or byte string length in any wire field (4 MiB).
pub const MAX_STRING_LEN: usize = 4 * 1024 * 1024;

/// Maximum source file entries in a single `Build` request.
pub const MAX_FILES: usize = 262_144;

/// Maximum target feature strings in build options.
pub const MAX_FEATURES: usize = 256;

/// Maximum stage timing entries in a completion frame.
pub const MAX_TIMINGS: usize = 128;

/// Maximum key-value entries allowed in a single CBOR map.
pub const MAX_MAP_ENTRIES: usize = 64;

/// Maximum CBOR container nesting depth.
pub const MAX_CBOR_DEPTH: usize = 16;

/// CBOR map prefix `{ "kind": "Fail", "exit": 3, "report": ` registered with the GPU shim's
/// panic sink (opcode 42).
pub const PANIC_SINK_CBOR_PREFIX: &[u8] = &[
    0xA3, // map(3)
    0x64, b'k', b'i', b'n', b'd', // "kind"
    0x64, b'F', b'a', b'i', b'l', // "Fail"
    0x64, b'e', b'x', b'i', b't', // "exit"
    0x03, // 3
    0x66, b'r', b'e', b'p', b'o', b'r', b't', // "report"
];

/// Canonical dump stage names in `contracts/stage-gates.md` order.
const DUMP_STAGE_NAMES: [&str; 16] = [
    "tokens", "items", "ast", "strings", "names", "sigs", "kinds", "types", "mir", "flow", "borrow", "lir",
    "ir", "opt", "diags", "stats",
];

/// Errors produced when framing, encoding, or decoding protocol messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProtoError {
    EmptyFrame,
    FrameTooLarge { len: usize, max: usize },
    UnexpectedEof,
    InvalidCbor(&'static str),
    IndefiniteLength,
    UnsupportedTag(u64),
    DuplicateKey(String),
    MissingField(&'static str),
    UnknownKind(String),
    InvalidUtf8,
    InvalidValue(&'static str),
    CountTooLarge { what: &'static str, count: usize, max: usize },
    TrailingBytes { remaining: usize },
    Io { kind: ErrorKind, message: String },
}

impl ProtoError {
    fn from_io(err: std::io::Error) -> Self {
        if err.kind() == ErrorKind::UnexpectedEof {
            Self::UnexpectedEof
        } else {
            Self::Io { kind: err.kind(), message: err.to_string() }
        }
    }
}

impl fmt::Display for ProtoError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyFrame => f.write_str("empty protocol frame"),
            Self::FrameTooLarge { len, max } => {
                write!(f, "protocol frame too large: {len} bytes (max {max})")
            }
            Self::UnexpectedEof => f.write_str("unexpected end of protocol frame"),
            Self::InvalidCbor(msg) => write!(f, "invalid CBOR payload: {msg}"),
            Self::IndefiniteLength => f.write_str("indefinite-length CBOR items are not allowed"),
            Self::UnsupportedTag(tag) => write!(f, "unsupported CBOR semantic tag: {tag}"),
            Self::DuplicateKey(key) => write!(f, "duplicate CBOR map key `{key}`"),
            Self::MissingField(field) => write!(f, "missing required protocol field `{field}`"),
            Self::UnknownKind(kind) => write!(f, "unknown message kind `{kind}`"),
            Self::InvalidUtf8 => f.write_str("invalid UTF-8 string in protocol frame"),
            Self::InvalidValue(what) => write!(f, "invalid protocol value for {what}"),
            Self::CountTooLarge { what, count, max } => {
                write!(f, "{what} count too large: {count} (max {max})")
            }
            Self::TrailingBytes { remaining } => {
                write!(f, "trailing bytes in protocol frame: {remaining} unconsumed")
            }
            Self::Io { message, .. } => write!(f, "protocol I/O error: {message}"),
        }
    }
}

impl std::error::Error for ProtoError {}

impl From<std::io::Error> for ProtoError {
    fn from(err: std::io::Error) -> Self {
        Self::from_io(err)
    }
}

/// `--compiler auto|cpu|gpu` selection mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum CompilerMode {
    #[default]
    Auto,
    Cpu,
    Gpu,
}

impl CompilerMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "auto" => Some(Self::Auto),
            "cpu" => Some(Self::Cpu),
            "gpu" => Some(Self::Gpu),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Cpu => "cpu",
            Self::Gpu => "gpu",
        }
    }
}

impl fmt::Display for CompilerMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for CompilerMode {
    type Err = ProtoError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s).ok_or(ProtoError::InvalidValue("compiler mode"))
    }
}

impl From<CompilerChoice> for CompilerMode {
    fn from(c: CompilerChoice) -> Self {
        match c {
            CompilerChoice::Auto => Self::Auto,
            CompilerChoice::Cpu => Self::Cpu,
            CompilerChoice::Gpu => Self::Gpu,
        }
    }
}

impl From<CompilerMode> for CompilerChoice {
    fn from(m: CompilerMode) -> Self {
        match m {
            CompilerMode::Auto => CompilerChoice::Auto,
            CompilerMode::Cpu => CompilerChoice::Cpu,
            CompilerMode::Gpu => CompilerChoice::Gpu,
        }
    }
}

/// Supported Stave compilation target triples.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetKind {
    X86_64LinuxV2,
    X86_64LinuxV3,
    X86_64LinuxV4,
    Aarch64Linux,
    Aarch64LinuxSve,
    Aarch64LinuxSve2,
    GpuSm86,
}

impl TargetKind {
    pub const ALL: [Self; 7] = [
        Self::X86_64LinuxV2,
        Self::X86_64LinuxV3,
        Self::X86_64LinuxV4,
        Self::Aarch64Linux,
        Self::Aarch64LinuxSve,
        Self::Aarch64LinuxSve2,
        Self::GpuSm86,
    ];

    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "x86_64-linux" | "x86_64-linux-v2" => Some(Self::X86_64LinuxV2),
            "x86_64-linux-v3" => Some(Self::X86_64LinuxV3),
            "x86_64-linux-v4" => Some(Self::X86_64LinuxV4),
            "aarch64-linux" => Some(Self::Aarch64Linux),
            "aarch64-linux+sve" => Some(Self::Aarch64LinuxSve),
            "aarch64-linux+sve2" => Some(Self::Aarch64LinuxSve2),
            "gpu-sm86" => Some(Self::GpuSm86),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64LinuxV2 => "x86_64-linux-v2",
            Self::X86_64LinuxV3 => "x86_64-linux-v3",
            Self::X86_64LinuxV4 => "x86_64-linux-v4",
            Self::Aarch64Linux => "aarch64-linux",
            Self::Aarch64LinuxSve => "aarch64-linux+sve",
            Self::Aarch64LinuxSve2 => "aarch64-linux+sve2",
            Self::GpuSm86 => "gpu-sm86",
        }
    }

    /// Whether stage1 v1 supports code generation for this target.
    pub const fn is_stage1_codegen_supported(self) -> bool {
        !matches!(self, Self::Aarch64Linux | Self::Aarch64LinuxSve | Self::Aarch64LinuxSve2)
    }
}

impl fmt::Display for TargetKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for TargetKind {
    type Err = ProtoError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s).ok_or(ProtoError::InvalidValue("target"))
    }
}

impl From<Triple> for TargetKind {
    fn from(t: Triple) -> Self {
        match t {
            Triple::X86_64(X86Level::V2) => Self::X86_64LinuxV2,
            Triple::X86_64(X86Level::V3) => Self::X86_64LinuxV3,
            Triple::X86_64(X86Level::V4) => Self::X86_64LinuxV4,
            Triple::Aarch64(A64Ext::Base) => Self::Aarch64Linux,
            Triple::Aarch64(A64Ext::Sve) => Self::Aarch64LinuxSve,
            Triple::Aarch64(A64Ext::Sve2) => Self::Aarch64LinuxSve2,
            Triple::GpuSm86 => Self::GpuSm86,
        }
    }
}

impl From<TargetKind> for Triple {
    fn from(t: TargetKind) -> Self {
        match t {
            TargetKind::X86_64LinuxV2 => Triple::X86_64(X86Level::V2),
            TargetKind::X86_64LinuxV3 => Triple::X86_64(X86Level::V3),
            TargetKind::X86_64LinuxV4 => Triple::X86_64(X86Level::V4),
            TargetKind::Aarch64Linux => Triple::Aarch64(A64Ext::Base),
            TargetKind::Aarch64LinuxSve => Triple::Aarch64(A64Ext::Sve),
            TargetKind::Aarch64LinuxSve2 => Triple::Aarch64(A64Ext::Sve2),
            TargetKind::GpuSm86 => Triple::GpuSm86,
        }
    }
}

/// Bitmask of `--dump` stages matching `contracts/stage-gates.md`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub struct DumpFlags(u32);

impl DumpFlags {
    pub const NONE: Self = Self(0);
    pub const TOKENS: Self = Self(1 << 0);
    pub const ITEMS: Self = Self(1 << 1);
    pub const AST: Self = Self(1 << 2);
    pub const STRINGS: Self = Self(1 << 3);
    pub const NAMES: Self = Self(1 << 4);
    pub const SIGS: Self = Self(1 << 5);
    pub const KINDS: Self = Self(1 << 6);
    pub const TYPES: Self = Self(1 << 7);
    pub const MIR: Self = Self(1 << 8);
    pub const FLOW: Self = Self(1 << 9);
    pub const BORROW: Self = Self(1 << 10);
    pub const LIR: Self = Self(1 << 11);
    pub const IR: Self = Self(1 << 12);
    pub const OPT: Self = Self(1 << 13);
    pub const DIAGS: Self = Self(1 << 14);
    pub const STATS: Self = Self(1 << 15);
    pub const ALL_MASK: u32 = (1 << 16) - 1;

    pub const fn from_bits(bits: u32) -> Result<Self, ProtoError> {
        if (bits & !Self::ALL_MASK) != 0 {
            Err(ProtoError::InvalidValue("dump flags"))
        } else {
            Ok(Self(bits))
        }
    }

    pub const fn bits(self) -> u32 {
        self.0
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub fn insert(&mut self, other: Self) {
        self.0 |= other.0;
    }

    pub fn from_stage_name(name: &str) -> Option<Self> {
        DUMP_STAGE_NAMES.iter().position(|&n| n == name).map(|idx| Self(1u32 << idx))
    }

    pub fn from_names<'a>(names: impl IntoIterator<Item = &'a str>) -> Result<Self, ProtoError> {
        let mut flags = Self::NONE;
        for name in names {
            let bit = Self::from_stage_name(name).ok_or(ProtoError::InvalidValue("dump stage"))?;
            flags.insert(bit);
        }
        Ok(flags)
    }

    pub fn from_csv(csv: &str) -> Result<Self, ProtoError> {
        if csv.is_empty() {
            return Ok(Self::NONE);
        }
        Self::from_names(csv.split(','))
    }

    pub fn to_names(self) -> Vec<&'static str> {
        DUMP_STAGE_NAMES
            .iter()
            .enumerate()
            .filter_map(|(i, &name)| ((self.0 & (1u32 << i)) != 0).then_some(name))
            .collect()
    }
}

/// Diagnostic formatting mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum DiagMode {
    #[default]
    Human,
    Json,
}

impl DiagMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "human" => Some(Self::Human),
            "json" => Some(Self::Json),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Human => "human",
            Self::Json => "json",
        }
    }
}

/// Build subcommand sent in `BuildRequest` (`contracts/resident-protocol.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum BuildCommand {
    #[default]
    Build,
    Check,
    Test,
    RunBuild,
}

impl BuildCommand {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "build" => Some(Self::Build),
            "check" => Some(Self::Check),
            "test" => Some(Self::Test),
            "run-build" => Some(Self::RunBuild),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Build => "build",
            Self::Check => "check",
            Self::Test => "test",
            Self::RunBuild => "run-build",
        }
    }
}

/// Execution backend reported in `DoneFrame` (`contracts/resident-protocol.md`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum RanOn {
    #[default]
    Gpu,
    CpuStage1,
    CpuStage0,
}

impl RanOn {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "gpu" => Some(Self::Gpu),
            "cpu (stage1)" => Some(Self::CpuStage1),
            "cpu (stage0)" => Some(Self::CpuStage0),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Gpu => "gpu",
            Self::CpuStage1 => "cpu (stage1)",
            Self::CpuStage0 => "cpu (stage0)",
        }
    }
}

/// GPU device description returned in `HelloOk`, `Mismatch`, and `StatusOk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeviceInfo {
    pub name: String,
    pub cc_major: u16,
    pub cc_minor: u16,
    pub free_mem: u64,
}

/// Device heap budget and memory telemetry derived from daemon responses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeapBudget {
    pub free_device_bytes: u64,
    pub heap_max_bytes: u64,
    pub heap_used_bytes: u64,
    pub gpu_mem_spec: String,
}

impl HeapBudget {
    pub const fn available_headroom_bytes(&self) -> u64 {
        self.heap_max_bytes.saturating_sub(self.heap_used_bytes)
    }
}

/// Client handshake request (`{ "kind": "Hello", "build_id", "protocol": 1 }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelloRequest {
    pub build_id: String,
    pub protocol: u16,
}

/// Metadata and canonical big-endian XXH3-128 content hash of one package file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageFile {
    pub path: String,
    pub mtime_ns: i64,
    pub size: u64,
    /// Canonical big-endian XXH3-128 digest encoded as a 16-byte CBOR byte string.
    pub hash128: [u8; 16],
}

/// Compilation options carried inside `BuildRequest.options`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildOptions {
    pub compiler: CompilerMode,
    pub target: TargetKind,
    pub release: bool,
    pub timings: bool,
    pub alloc_check: bool,
    pub diagnostics: DiagMode,
    pub dumps: DumpFlags,
    pub dump_dir: Option<String>,
    pub features: Vec<String>,
    pub out_path: Option<String>,
    pub test_panic_at: Option<String>,
    pub test_lex_sparse_slots: Option<u32>,
}

impl BuildOptions {
    pub fn new(target: TargetKind) -> Self {
        Self {
            compiler: CompilerMode::Auto,
            target,
            release: false,
            timings: false,
            alloc_check: false,
            diagnostics: DiagMode::Human,
            dumps: DumpFlags::NONE,
            dump_dir: None,
            features: Vec::new(),
            out_path: None,
            test_panic_at: None,
            test_lex_sparse_slots: None,
        }
    }
}

/// Compile request payload (`{ "kind": "Build", "root", "command", "options", "files" }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildRequest {
    pub root: String,
    pub command: BuildCommand,
    pub options: BuildOptions,
    pub files: Vec<PackageFile>,
}

/// Request to drop cached sessions for one package root (`{ "kind": "Evict", "root" }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvictRequest {
    pub root: String,
}

/// Client-to-daemon request frames (`contracts/resident-protocol.md`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    Hello(HelloRequest),
    Build(Box<BuildRequest>),
    Status,
    Evict(EvictRequest),
    Shutdown,
}

impl Request {
    pub fn build(req: BuildRequest) -> Self {
        Self::Build(Box::new(req))
    }

    pub fn check(root: String, options: BuildOptions, files: Vec<PackageFile>) -> Self {
        Self::Build(Box::new(BuildRequest { root, command: BuildCommand::Check, options, files }))
    }

    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::Hello(_) => "Hello",
            Self::Build(_) => "Build",
            Self::Status => "Status",
            Self::Evict(_) => "Evict",
            Self::Shutdown => "Shutdown",
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, ProtoError> {
        let mut out = Vec::with_capacity(64);
        match self {
            Self::Hello(h) => {
                put_map_len(&mut out, 3);
                put_kv_text(&mut out, "kind", "Hello")?;
                put_kv_text(&mut out, "build_id", &h.build_id)?;
                put_kv_u64(&mut out, "protocol", u64::from(h.protocol))?;
            }
            Self::Build(b) => {
                put_map_len(&mut out, 5);
                put_kv_text(&mut out, "kind", "Build")?;
                put_kv_text(&mut out, "root", &b.root)?;
                put_kv_text(&mut out, "command", b.command.as_str())?;
                put_text(&mut out, "options")?;
                encode_build_options(&mut out, &b.options)?;
                put_text(&mut out, "files")?;
                encode_files(&mut out, &b.files)?;
            }
            Self::Status => {
                put_map_len(&mut out, 1);
                put_kv_text(&mut out, "kind", "Status")?;
            }
            Self::Evict(e) => {
                put_map_len(&mut out, 2);
                put_kv_text(&mut out, "kind", "Evict")?;
                put_kv_text(&mut out, "root", &e.root)?;
            }
            Self::Shutdown => {
                put_map_len(&mut out, 1);
                put_kv_text(&mut out, "kind", "Shutdown")?;
            }
        }
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ProtoError> {
        let map = decode_root_map(bytes)?;
        let kind = map.req_text("kind")?;
        match kind.as_str() {
            "Hello" => {
                let build_id = map.req_text("build_id")?;
                let protocol = map.req_u16("protocol")?;
                Ok(Self::Hello(HelloRequest { build_id, protocol }))
            }
            "Build" => {
                let root = map.req_text("root")?;
                let cmd_str = map.req_text("command")?;
                let command =
                    BuildCommand::parse(&cmd_str).ok_or(ProtoError::InvalidValue("build command"))?;
                let options = decode_build_options(map.req_map("options")?)?;
                let files = decode_files(map.req_array("files")?)?;
                Ok(Self::Build(Box::new(BuildRequest { root, command, options, files })))
            }
            "Status" => Ok(Self::Status),
            "Evict" => Ok(Self::Evict(EvictRequest { root: map.req_text("root")? })),
            "Shutdown" => Ok(Self::Shutdown),
            other => Err(ProtoError::UnknownKind(other.to_string())),
        }
    }
}

/// Handshake acknowledgement (`HelloOk` or `Mismatch`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelloAckFrame {
    pub build_id: String,
    pub device: DeviceInfo,
    pub heap_max: u64,
    pub reason: Option<String>,
}

/// Streamed per-stage progress update (`{ "kind": "Progress", "stage", "ms" }`).
#[derive(Clone, Debug, PartialEq)]
pub struct ProgressFrame {
    pub stage: String,
    pub ms: f64,
}

/// Streamed canonical diagnostic JSON object (`{ "kind": "Diag", "json" }`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiagFrame {
    pub json: String,
}

/// Per-stage timing summary carried inside [`DoneFrame`].
#[derive(Clone, Debug, PartialEq)]
pub struct StageTimingWire {
    pub stage: String,
    pub ms: f64,
    pub items: u64,
    pub rounds: Option<u64>,
    pub fallbacks: Option<u64>,
}

/// Terminal success or diagnostic-failure completion frame (`Done`).
#[derive(Clone, Debug, PartialEq)]
pub struct DoneFrame {
    pub exit_code: i32,
    pub artifact: Option<String>,
    pub summary: String,
    pub timings: Vec<StageTimingWire>,
    pub ran_on: RanOn,
}

/// Terminal error or device panic frame (`Fail`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailFrame {
    pub exit_code: i32,
    pub report: String,
}

/// Resident daemon status response (`StatusOk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatusOkFrame {
    pub build_id: String,
    pub device: DeviceInfo,
    pub heap_max: u64,
    pub heap_used: u64,
    pub sessions: u32,
    pub idle_s: u64,
    pub gpu_mem: String,
    pub idle_exit: String,
    pub socket_path: Option<String>,
    pub log_path: Option<String>,
    pub pid: Option<u32>,
}

impl StatusOkFrame {
    pub fn heap_budget(&self) -> HeapBudget {
        HeapBudget {
            free_device_bytes: self.device.free_mem,
            heap_max_bytes: self.heap_max,
            heap_used_bytes: self.heap_used,
            gpu_mem_spec: self.gpu_mem.clone(),
        }
    }
}

/// Daemon-to-client response stream frames (`contracts/resident-protocol.md`).
#[derive(Clone, Debug, PartialEq)]
pub enum Response {
    HelloOk(Box<HelloAckFrame>),
    Mismatch(Box<HelloAckFrame>),
    Progress(ProgressFrame),
    Diag(DiagFrame),
    Done(Box<DoneFrame>),
    Fail(FailFrame),
    StatusOk(Box<StatusOkFrame>),
}

impl Response {
    pub fn hello_ok(ack: HelloAckFrame) -> Self {
        Self::HelloOk(Box::new(ack))
    }

    pub fn mismatch(ack: HelloAckFrame) -> Self {
        Self::Mismatch(Box::new(ack))
    }

    pub fn done(d: DoneFrame) -> Self {
        Self::Done(Box::new(d))
    }

    pub fn status_ok(s: StatusOkFrame) -> Self {
        Self::StatusOk(Box::new(s))
    }

    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::HelloOk(_) => "HelloOk",
            Self::Mismatch(_) => "Mismatch",
            Self::Progress(_) => "Progress",
            Self::Diag(_) => "Diag",
            Self::Done(_) => "Done",
            Self::Fail(_) => "Fail",
            Self::StatusOk(_) => "StatusOk",
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, ProtoError> {
        let mut out = Vec::with_capacity(64);
        match self {
            Self::HelloOk(h) => encode_hello_ack(&mut out, "HelloOk", h)?,
            Self::Mismatch(h) => encode_hello_ack(&mut out, "Mismatch", h)?,
            Self::Progress(p) => {
                put_map_len(&mut out, 3);
                put_kv_text(&mut out, "kind", "Progress")?;
                put_kv_text(&mut out, "stage", &p.stage)?;
                put_kv_f64_nonneg(&mut out, "ms", p.ms)?;
            }
            Self::Diag(d) => {
                put_map_len(&mut out, 2);
                put_kv_text(&mut out, "kind", "Diag")?;
                put_kv_text(&mut out, "json", &d.json)?;
            }
            Self::Done(d) => {
                if d.timings.len() > MAX_TIMINGS {
                    return Err(ProtoError::CountTooLarge {
                        what: "timings",
                        count: d.timings.len(),
                        max: MAX_TIMINGS,
                    });
                }
                let nfields = 5 + usize::from(d.artifact.is_some());
                put_map_len(&mut out, nfields);
                put_kv_text(&mut out, "kind", "Done")?;
                put_kv_int(&mut out, "exit", i64::from(d.exit_code))?;
                if let Some(art) = &d.artifact {
                    put_kv_text(&mut out, "artifact", art)?;
                }
                put_kv_text(&mut out, "summary", &d.summary)?;
                put_text(&mut out, "timings")?;
                put_array_len(&mut out, d.timings.len());
                for t in &d.timings {
                    let tfields = 3 + usize::from(t.rounds.is_some()) + usize::from(t.fallbacks.is_some());
                    put_map_len(&mut out, tfields);
                    put_kv_text(&mut out, "stage", &t.stage)?;
                    put_kv_f64_nonneg(&mut out, "ms", t.ms)?;
                    put_kv_u64(&mut out, "items", t.items)?;
                    if let Some(r) = t.rounds {
                        put_kv_u64(&mut out, "rounds", r)?;
                    }
                    if let Some(fb) = t.fallbacks {
                        put_kv_u64(&mut out, "fallbacks", fb)?;
                    }
                }
                put_kv_text(&mut out, "ran_on", d.ran_on.as_str())?;
            }
            Self::Fail(f) => {
                // Keep exact {kind, exit, report} field order to match PANIC_SINK_CBOR_PREFIX.
                put_map_len(&mut out, 3);
                put_kv_text(&mut out, "kind", "Fail")?;
                put_kv_int(&mut out, "exit", i64::from(f.exit_code))?;
                put_kv_text(&mut out, "report", &f.report)?;
            }
            Self::StatusOk(s) => {
                let nfields = 9
                    + usize::from(s.socket_path.is_some())
                    + usize::from(s.log_path.is_some())
                    + usize::from(s.pid.is_some());
                put_map_len(&mut out, nfields);
                put_kv_text(&mut out, "kind", "StatusOk")?;
                put_kv_text(&mut out, "build_id", &s.build_id)?;
                put_text(&mut out, "device")?;
                encode_device(&mut out, &s.device)?;
                put_kv_u64(&mut out, "heap_max", s.heap_max)?;
                put_kv_u64(&mut out, "heap_used", s.heap_used)?;
                put_kv_u64(&mut out, "sessions", u64::from(s.sessions))?;
                put_kv_u64(&mut out, "idle_s", s.idle_s)?;
                put_kv_text(&mut out, "gpu_mem", &s.gpu_mem)?;
                put_kv_text(&mut out, "idle_exit", &s.idle_exit)?;
                if let Some(sock) = &s.socket_path {
                    put_kv_text(&mut out, "socket", sock)?;
                }
                if let Some(log) = &s.log_path {
                    put_kv_text(&mut out, "log", log)?;
                }
                if let Some(pid) = s.pid {
                    put_kv_u64(&mut out, "pid", u64::from(pid))?;
                }
            }
        }
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ProtoError> {
        let map = decode_root_map(bytes)?;
        let kind = map.req_text("kind")?;
        match kind.as_str() {
            "HelloOk" => decode_hello_ack(&map).map(|h| Self::HelloOk(Box::new(h))),
            "Mismatch" => decode_hello_ack(&map).map(|h| Self::Mismatch(Box::new(h))),
            "Progress" => {
                let stage = map.req_text("stage")?;
                let ms = map.req_f64_nonneg("ms")?;
                Ok(Self::Progress(ProgressFrame { stage, ms }))
            }
            "Diag" => Ok(Self::Diag(DiagFrame { json: map.req_text("json")? })),
            "Done" => {
                let exit_code = map.req_i32("exit")?;
                let artifact = map.opt_text("artifact")?;
                let summary = map.req_text("summary")?;
                let timings_arr = map.req_array("timings")?;
                if timings_arr.len() > MAX_TIMINGS {
                    return Err(ProtoError::CountTooLarge {
                        what: "timings",
                        count: timings_arr.len(),
                        max: MAX_TIMINGS,
                    });
                }
                let mut timings = Vec::with_capacity(timings_arr.len());
                for item in timings_arr {
                    let tm = item.as_map("timing entry")?;
                    let stage = tm.req_text("stage")?;
                    let ms = tm.req_f64_nonneg("ms")?;
                    let items = tm.req_u64("items")?;
                    let rounds = tm.opt_u64("rounds")?;
                    let fallbacks = tm.opt_u64("fallbacks")?;
                    timings.push(StageTimingWire { stage, ms, items, rounds, fallbacks });
                }
                let ran_on_str = map.req_text("ran_on")?;
                let ran_on = RanOn::parse(&ran_on_str).ok_or(ProtoError::InvalidValue("ran_on"))?;
                Ok(Self::Done(Box::new(DoneFrame { exit_code, artifact, summary, timings, ran_on })))
            }
            "Fail" => {
                let exit_code = map.req_i32("exit")?;
                let report = map.req_text("report")?;
                Ok(Self::Fail(FailFrame { exit_code, report }))
            }
            "StatusOk" => {
                let build_id = map.req_text("build_id")?;
                let device = decode_device(map.req_map("device")?)?;
                let heap_max = map.req_u64("heap_max")?;
                let heap_used = map.req_u64("heap_used")?;
                let sessions = map.req_u32("sessions")?;
                let idle_s = map.req_u64("idle_s")?;
                let gpu_mem = map.req_text("gpu_mem")?;
                let idle_exit = map.req_text("idle_exit")?;
                let socket_path = map.opt_text("socket")?;
                let log_path = map.opt_text("log")?;
                let pid = map.opt_u32("pid")?;
                Ok(Self::StatusOk(Box::new(StatusOkFrame {
                    build_id,
                    device,
                    heap_max,
                    heap_used,
                    sessions,
                    idle_s,
                    gpu_mem,
                    idle_exit,
                    socket_path,
                    log_path,
                    pid,
                })))
            }
            other => Err(ProtoError::UnknownKind(other.to_string())),
        }
    }
}

/// Writes one length-prefixed (`u32` little-endian) frame payload.
pub fn write_frame(w: &mut dyn Write, payload: &[u8]) -> Result<(), ProtoError> {
    if payload.is_empty() {
        return Err(ProtoError::EmptyFrame);
    }
    if payload.len() > MAX_FRAME_LEN {
        return Err(ProtoError::FrameTooLarge { len: payload.len(), max: MAX_FRAME_LEN });
    }
    w.write_all(&(payload.len() as u32).to_le_bytes())?;
    w.write_all(payload)?;
    Ok(())
}

/// Reads one length-prefixed (`u32` little-endian) frame payload, returning `Ok(None)` only on
/// clean EOF before the 4-byte length header.
pub fn read_frame_or_eof(r: &mut dyn Read) -> Result<Option<Vec<u8>>, ProtoError> {
    read_frame_or_eof_bounded(r, MAX_FRAME_LEN)
}

/// Reads one length-prefixed frame with a custom upper bound on payload bytes.
pub fn read_frame_or_eof_bounded(r: &mut dyn Read, max_len: usize) -> Result<Option<Vec<u8>>, ProtoError> {
    let mut len_buf = [0u8; 4];
    let mut first = [0u8; 1];
    loop {
        match r.read(&mut first) {
            Ok(0) => return Ok(None),
            Ok(_) => {
                len_buf[0] = first[0];
                break;
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(e) => return Err(ProtoError::from_io(e)),
        }
    }
    r.read_exact(&mut len_buf[1..]).map_err(ProtoError::from_io)?;
    let len = u32::from_le_bytes(len_buf) as usize;
    if len == 0 {
        return Err(ProtoError::EmptyFrame);
    }
    if len > max_len {
        return Err(ProtoError::FrameTooLarge { len, max: max_len });
    }
    let mut buf = vec![0u8; len];
    r.read_exact(&mut buf).map_err(ProtoError::from_io)?;
    Ok(Some(buf))
}

/// Reads one length-prefixed frame payload, treating EOF as [`ProtoError::UnexpectedEof`].
pub fn read_frame(r: &mut dyn Read) -> Result<Vec<u8>, ProtoError> {
    read_frame_or_eof(r)?.ok_or(ProtoError::UnexpectedEof)
}

/// Encodes and writes a [`Request`] CBOR frame.
pub fn write_request(w: &mut dyn Write, req: &Request) -> Result<(), ProtoError> {
    let bytes = req.encode()?;
    write_frame(w, &bytes)
}

/// Reads and decodes a [`Request`] CBOR frame, returning `Ok(None)` on clean EOF between frames.
pub fn read_request_or_eof(r: &mut dyn Read) -> Result<Option<Request>, ProtoError> {
    match read_frame_or_eof(r)? {
        Some(bytes) => Request::decode(&bytes).map(Some),
        None => Ok(None),
    }
}

/// Reads and decodes a [`Request`] CBOR frame.
pub fn read_request(r: &mut dyn Read) -> Result<Request, ProtoError> {
    let bytes = read_frame(r)?;
    Request::decode(&bytes)
}

/// Encodes and writes a [`Response`] CBOR frame.
pub fn write_response(w: &mut dyn Write, resp: &Response) -> Result<(), ProtoError> {
    let bytes = resp.encode()?;
    write_frame(w, &bytes)
}

/// Reads and decodes a [`Response`] CBOR frame, returning `Ok(None)` on clean EOF between frames.
pub fn read_response_or_eof(r: &mut dyn Read) -> Result<Option<Response>, ProtoError> {
    match read_frame_or_eof(r)? {
        Some(bytes) => Response::decode(&bytes).map(Some),
        None => Ok(None),
    }
}

/// Reads and decodes a [`Response`] CBOR frame.
pub fn read_response(r: &mut dyn Read) -> Result<Response, ProtoError> {
    let bytes = read_frame(r)?;
    Response::decode(&bytes)
}

fn encode_device(out: &mut Vec<u8>, d: &DeviceInfo) -> Result<(), ProtoError> {
    put_map_len(out, 3);
    put_kv_text(out, "name", &d.name)?;
    put_text(out, "cc")?;
    put_array_len(out, 2);
    put_u64(out, u64::from(d.cc_major));
    put_u64(out, u64::from(d.cc_minor));
    put_kv_u64(out, "free", d.free_mem)
}

fn decode_device(m: &CborMap) -> Result<DeviceInfo, ProtoError> {
    let name = m.req_text("name")?;
    let cc = m.req_array("cc")?;
    if cc.len() != 2 {
        return Err(ProtoError::InvalidValue("device cc"));
    }
    let cc_major = cc[0].as_u16("cc major")?;
    let cc_minor = cc[1].as_u16("cc minor")?;
    let free_mem = m.req_u64("free")?;
    Ok(DeviceInfo { name, cc_major, cc_minor, free_mem })
}

fn encode_hello_ack(out: &mut Vec<u8>, kind: &str, h: &HelloAckFrame) -> Result<(), ProtoError> {
    let nfields = 4 + usize::from(h.reason.is_some());
    put_map_len(out, nfields);
    put_kv_text(out, "kind", kind)?;
    put_kv_text(out, "build_id", &h.build_id)?;
    put_text(out, "device")?;
    encode_device(out, &h.device)?;
    put_kv_u64(out, "heap_max", h.heap_max)?;
    if let Some(reason) = &h.reason {
        put_kv_text(out, "reason", reason)?;
    }
    Ok(())
}

fn decode_hello_ack(m: &CborMap) -> Result<HelloAckFrame, ProtoError> {
    let build_id = m.req_text("build_id")?;
    let device = decode_device(m.req_map("device")?)?;
    let heap_max = m.req_u64("heap_max")?;
    let reason = m.opt_text("reason")?;
    Ok(HelloAckFrame { build_id, device, heap_max, reason })
}

fn encode_build_options(out: &mut Vec<u8>, opts: &BuildOptions) -> Result<(), ProtoError> {
    if opts.features.len() > MAX_FEATURES {
        return Err(ProtoError::CountTooLarge {
            what: "features",
            count: opts.features.len(),
            max: MAX_FEATURES,
        });
    }
    let nfields = 8
        + usize::from(opts.dump_dir.is_some())
        + usize::from(opts.out_path.is_some())
        + usize::from(opts.test_panic_at.is_some())
        + usize::from(opts.test_lex_sparse_slots.is_some());
    put_map_len(out, nfields);
    put_kv_text(out, "compiler", opts.compiler.as_str())?;
    put_kv_text(out, "target", opts.target.as_str())?;
    put_kv_bool(out, "release", opts.release)?;
    put_kv_bool(out, "timings", opts.timings)?;
    put_kv_bool(out, "alloc_check", opts.alloc_check)?;
    put_kv_text(out, "diagnostics", opts.diagnostics.as_str())?;
    let dump_names = opts.dumps.to_names();
    put_text(out, "dump")?;
    put_array_len(out, dump_names.len());
    for name in dump_names {
        put_text(out, name)?;
    }
    put_text(out, "features")?;
    put_array_len(out, opts.features.len());
    for feat in &opts.features {
        put_text(out, feat)?;
    }
    if let Some(dir) = &opts.dump_dir {
        put_kv_text(out, "dump_dir", dir)?;
    }
    if let Some(p) = &opts.out_path {
        put_kv_text(out, "out_path", p)?;
    }
    if let Some(stage) = &opts.test_panic_at {
        put_kv_text(out, "test_panic_at", stage)?;
    }
    if let Some(slots) = opts.test_lex_sparse_slots {
        put_kv_u64(out, "test_lex_sparse_slots", u64::from(slots))?;
    }
    Ok(())
}

fn decode_build_options(m: &CborMap) -> Result<BuildOptions, ProtoError> {
    let compiler = match m.opt_text("compiler")? {
        Some(s) => CompilerMode::parse(&s).ok_or(ProtoError::InvalidValue("compiler mode"))?,
        None => CompilerMode::Auto,
    };
    let target_str = m.req_text("target")?;
    let target = TargetKind::parse(&target_str).ok_or(ProtoError::InvalidValue("target"))?;
    let release = m.req_bool("release")?;
    let timings = m.opt_bool("timings")?.unwrap_or(false);
    let alloc_check = m.opt_bool("alloc_check")?.unwrap_or(false);
    let diag_str = m.req_text("diagnostics")?;
    let diagnostics = DiagMode::parse(&diag_str).ok_or(ProtoError::InvalidValue("diagnostics mode"))?;

    let dump_arr = m.req_array("dump")?;
    if dump_arr.len() > DUMP_STAGE_NAMES.len() {
        return Err(ProtoError::CountTooLarge {
            what: "dump",
            count: dump_arr.len(),
            max: DUMP_STAGE_NAMES.len(),
        });
    }
    let mut dumps = DumpFlags::NONE;
    for item in dump_arr {
        let name = item.as_text("dump stage")?;
        let bit = DumpFlags::from_stage_name(name).ok_or(ProtoError::InvalidValue("dump stage"))?;
        dumps.insert(bit);
    }

    let feat_arr = m.req_array("features")?;
    if feat_arr.len() > MAX_FEATURES {
        return Err(ProtoError::CountTooLarge { what: "features", count: feat_arr.len(), max: MAX_FEATURES });
    }
    let mut features = Vec::with_capacity(feat_arr.len());
    for item in feat_arr {
        features.push(item.as_text("feature")?.to_string());
    }

    let dump_dir = m.opt_text("dump_dir")?;
    let out_path = m.opt_text("out_path")?;
    let test_panic_at = m.opt_text("test_panic_at")?;
    let test_lex_sparse_slots = m.opt_u32("test_lex_sparse_slots")?;
    Ok(BuildOptions {
        compiler,
        target,
        release,
        timings,
        alloc_check,
        diagnostics,
        dumps,
        dump_dir,
        features,
        out_path,
        test_panic_at,
        test_lex_sparse_slots,
    })
}

fn encode_files(out: &mut Vec<u8>, files: &[PackageFile]) -> Result<(), ProtoError> {
    if files.len() > MAX_FILES {
        return Err(ProtoError::CountTooLarge { what: "files", count: files.len(), max: MAX_FILES });
    }
    put_array_len(out, files.len());
    for f in files {
        put_map_len(out, 4);
        put_kv_text(out, "path", &f.path)?;
        put_kv_int(out, "mtime", f.mtime_ns)?;
        put_kv_u64(out, "size", f.size)?;
        put_text(out, "hash128")?;
        put_bytes(out, &f.hash128)?;
    }
    Ok(())
}

fn decode_files(arr: &[CborVal]) -> Result<Vec<PackageFile>, ProtoError> {
    if arr.len() > MAX_FILES {
        return Err(ProtoError::CountTooLarge { what: "files", count: arr.len(), max: MAX_FILES });
    }
    let mut files = Vec::with_capacity(arr.len());
    for item in arr {
        let fm = item.as_map("file entry")?;
        let path = fm.req_text("path")?;
        let mtime_ns = fm.req_i64("mtime")?;
        let size = fm.req_u64("size")?;
        let hash_bytes = fm.req_bytes("hash128")?;
        if hash_bytes.len() != 16 {
            return Err(ProtoError::InvalidValue("hash128 length"));
        }
        let mut hash128 = [0u8; 16];
        hash128.copy_from_slice(hash_bytes);
        files.push(PackageFile { path, mtime_ns, size, hash128 });
    }
    Ok(files)
}

fn put_major_arg(out: &mut Vec<u8>, major: u8, val: u64) {
    let prefix = major << 5;
    if val <= 23 {
        out.push(prefix | (val as u8));
    } else if val <= u64::from(u8::MAX) {
        out.push(prefix | 24);
        out.push(val as u8);
    } else if val <= u64::from(u16::MAX) {
        out.push(prefix | 25);
        out.extend_from_slice(&(val as u16).to_be_bytes());
    } else if val <= u64::from(u32::MAX) {
        out.push(prefix | 26);
        out.extend_from_slice(&(val as u32).to_be_bytes());
    } else {
        out.push(prefix | 27);
        out.extend_from_slice(&val.to_be_bytes());
    }
}

fn put_u64(out: &mut Vec<u8>, v: u64) {
    put_major_arg(out, 0, v);
}

fn put_int(out: &mut Vec<u8>, v: i64) {
    if v >= 0 {
        put_major_arg(out, 0, v as u64);
    } else {
        put_major_arg(out, 1, (-1i128 - i128::from(v)) as u64);
    }
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) -> Result<(), ProtoError> {
    if b.len() > MAX_STRING_LEN {
        return Err(ProtoError::CountTooLarge { what: "bytes", count: b.len(), max: MAX_STRING_LEN });
    }
    put_major_arg(out, 2, b.len() as u64);
    out.extend_from_slice(b);
    Ok(())
}

fn put_text(out: &mut Vec<u8>, s: &str) -> Result<(), ProtoError> {
    if s.len() > MAX_STRING_LEN {
        return Err(ProtoError::CountTooLarge { what: "string", count: s.len(), max: MAX_STRING_LEN });
    }
    put_major_arg(out, 3, s.len() as u64);
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn put_array_len(out: &mut Vec<u8>, len: usize) {
    put_major_arg(out, 4, len as u64);
}

fn put_map_len(out: &mut Vec<u8>, len: usize) {
    put_major_arg(out, 5, len as u64);
}

fn put_bool(out: &mut Vec<u8>, v: bool) {
    out.push(if v { 0xF5 } else { 0xF4 });
}

fn put_f64_nonneg(out: &mut Vec<u8>, v: f64) -> Result<(), ProtoError> {
    if !v.is_finite() || v < 0.0 {
        return Err(ProtoError::InvalidValue("non-negative finite f64"));
    }
    out.push(0xFB);
    out.extend_from_slice(&v.to_bits().to_be_bytes());
    Ok(())
}

fn put_kv_text(out: &mut Vec<u8>, k: &str, v: &str) -> Result<(), ProtoError> {
    put_text(out, k)?;
    put_text(out, v)
}

fn put_kv_u64(out: &mut Vec<u8>, k: &str, v: u64) -> Result<(), ProtoError> {
    put_text(out, k)?;
    put_u64(out, v);
    Ok(())
}

fn put_kv_int(out: &mut Vec<u8>, k: &str, v: i64) -> Result<(), ProtoError> {
    put_text(out, k)?;
    put_int(out, v);
    Ok(())
}

fn put_kv_bool(out: &mut Vec<u8>, k: &str, v: bool) -> Result<(), ProtoError> {
    put_text(out, k)?;
    put_bool(out, v);
    Ok(())
}

fn put_kv_f64_nonneg(out: &mut Vec<u8>, k: &str, v: f64) -> Result<(), ProtoError> {
    put_text(out, k)?;
    put_f64_nonneg(out, v)
}

#[derive(Clone, Debug)]
enum CborVal {
    UInt(u64),
    NegInt(i64),
    Bytes(Vec<u8>),
    Text(String),
    Array(Vec<CborVal>),
    Map(CborMap),
    Bool(bool),
    Null,
    Float(f64),
}

impl CborVal {
    fn as_text(&self, field: &'static str) -> Result<&str, ProtoError> {
        match self {
            Self::Text(s) => Ok(s.as_str()),
            _ => Err(ProtoError::InvalidValue(field)),
        }
    }

    fn as_map(&self, field: &'static str) -> Result<&CborMap, ProtoError> {
        match self {
            Self::Map(m) => Ok(m),
            _ => Err(ProtoError::InvalidValue(field)),
        }
    }

    fn as_u16(&self, field: &'static str) -> Result<u16, ProtoError> {
        match self {
            Self::UInt(n) => u16::try_from(*n).map_err(|_| ProtoError::InvalidValue(field)),
            _ => Err(ProtoError::InvalidValue(field)),
        }
    }
}

#[derive(Clone, Debug)]
struct CborMap(Vec<(String, CborVal)>);

impl CborMap {
    fn get(&self, key: &str) -> Option<&CborVal> {
        self.0.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    fn req_text(&self, key: &'static str) -> Result<String, ProtoError> {
        match self.get(key) {
            Some(CborVal::Text(s)) => Ok(s.clone()),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn opt_text(&self, key: &'static str) -> Result<Option<String>, ProtoError> {
        match self.get(key) {
            None | Some(CborVal::Null) => Ok(None),
            Some(CborVal::Text(s)) => Ok(Some(s.clone())),
            Some(_) => Err(ProtoError::InvalidValue(key)),
        }
    }

    fn req_bytes(&self, key: &'static str) -> Result<&[u8], ProtoError> {
        match self.get(key) {
            Some(CborVal::Bytes(b)) => Ok(b.as_slice()),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn req_u64(&self, key: &'static str) -> Result<u64, ProtoError> {
        match self.get(key) {
            Some(CborVal::UInt(n)) => Ok(*n),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn opt_u64(&self, key: &'static str) -> Result<Option<u64>, ProtoError> {
        match self.get(key) {
            None | Some(CborVal::Null) => Ok(None),
            Some(CborVal::UInt(n)) => Ok(Some(*n)),
            Some(_) => Err(ProtoError::InvalidValue(key)),
        }
    }

    fn req_u32(&self, key: &'static str) -> Result<u32, ProtoError> {
        let n = self.req_u64(key)?;
        u32::try_from(n).map_err(|_| ProtoError::InvalidValue(key))
    }

    fn opt_u32(&self, key: &'static str) -> Result<Option<u32>, ProtoError> {
        match self.opt_u64(key)? {
            None => Ok(None),
            Some(n) => u32::try_from(n).map(Some).map_err(|_| ProtoError::InvalidValue(key)),
        }
    }

    fn req_u16(&self, key: &'static str) -> Result<u16, ProtoError> {
        let n = self.req_u64(key)?;
        u16::try_from(n).map_err(|_| ProtoError::InvalidValue(key))
    }

    fn req_i64(&self, key: &'static str) -> Result<i64, ProtoError> {
        match self.get(key) {
            Some(CborVal::UInt(n)) => i64::try_from(*n).map_err(|_| ProtoError::InvalidValue(key)),
            Some(CborVal::NegInt(n)) => Ok(*n),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn req_i32(&self, key: &'static str) -> Result<i32, ProtoError> {
        let n = self.req_i64(key)?;
        i32::try_from(n).map_err(|_| ProtoError::InvalidValue(key))
    }

    fn req_bool(&self, key: &'static str) -> Result<bool, ProtoError> {
        match self.get(key) {
            Some(CborVal::Bool(b)) => Ok(*b),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn opt_bool(&self, key: &'static str) -> Result<Option<bool>, ProtoError> {
        match self.get(key) {
            None | Some(CborVal::Null) => Ok(None),
            Some(CborVal::Bool(b)) => Ok(Some(*b)),
            Some(_) => Err(ProtoError::InvalidValue(key)),
        }
    }

    fn req_f64_nonneg(&self, key: &'static str) -> Result<f64, ProtoError> {
        let v = match self.get(key) {
            Some(CborVal::Float(f)) => *f,
            Some(CborVal::UInt(n)) => *n as f64,
            Some(_) => return Err(ProtoError::InvalidValue(key)),
            None => return Err(ProtoError::MissingField(key)),
        };
        if !v.is_finite() || v < 0.0 {
            return Err(ProtoError::InvalidValue(key));
        }
        Ok(v)
    }

    fn req_array(&self, key: &'static str) -> Result<&[CborVal], ProtoError> {
        match self.get(key) {
            Some(CborVal::Array(a)) => Ok(a.as_slice()),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }

    fn req_map(&self, key: &'static str) -> Result<&CborMap, ProtoError> {
        match self.get(key) {
            Some(CborVal::Map(m)) => Ok(m),
            Some(_) => Err(ProtoError::InvalidValue(key)),
            None => Err(ProtoError::MissingField(key)),
        }
    }
}

struct CborDecoder<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> CborDecoder<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take_exact(&mut self, n: usize) -> Result<&'a [u8], ProtoError> {
        let end = self.pos.checked_add(n).ok_or(ProtoError::UnexpectedEof)?;
        let slice = self.buf.get(self.pos..end).ok_or(ProtoError::UnexpectedEof)?;
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, ProtoError> {
        Ok(self.take_exact(1)?[0])
    }

    fn read_arg(&mut self, addtl: u8) -> Result<u64, ProtoError> {
        match addtl {
            0..=23 => Ok(u64::from(addtl)),
            24 => self.read_u8().map(u64::from),
            25 => {
                let b = self.take_exact(2)?;
                Ok(u64::from(u16::from_be_bytes([b[0], b[1]])))
            }
            26 => {
                let b = self.take_exact(4)?;
                Ok(u64::from(u32::from_be_bytes([b[0], b[1], b[2], b[3]])))
            }
            27 => {
                let b = self.take_exact(8)?;
                Ok(u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
            }
            31 => Err(ProtoError::IndefiniteLength),
            _ => Err(ProtoError::InvalidCbor("reserved additional info")),
        }
    }

    fn read_len(&mut self, addtl: u8, what: &'static str, max: usize) -> Result<usize, ProtoError> {
        let raw = self.read_arg(addtl)?;
        let len =
            usize::try_from(raw).map_err(|_| ProtoError::CountTooLarge { what, count: max + 1, max })?;
        if len > max {
            return Err(ProtoError::CountTooLarge { what, count: len, max });
        }
        Ok(len)
    }

    fn read_value(&mut self, depth: usize) -> Result<CborVal, ProtoError> {
        if depth > MAX_CBOR_DEPTH {
            return Err(ProtoError::InvalidCbor("nesting exceeds maximum depth"));
        }
        let head = self.read_u8()?;
        let major = head >> 5;
        let addtl = head & 0x1F;
        match major {
            0 => self.read_arg(addtl).map(CborVal::UInt),
            1 => {
                let raw = self.read_arg(addtl)?;
                if raw > i64::MAX as u64 {
                    return Err(ProtoError::InvalidValue("negative integer out of i64 range"));
                }
                Ok(CborVal::NegInt(-1 - (raw as i64)))
            }
            2 => {
                let len = self.read_len(addtl, "bytes", MAX_STRING_LEN)?;
                let slice = self.take_exact(len)?;
                Ok(CborVal::Bytes(slice.to_vec()))
            }
            3 => {
                let len = self.read_len(addtl, "string", MAX_STRING_LEN)?;
                let slice = self.take_exact(len)?;
                let s = std::str::from_utf8(slice).map_err(|_| ProtoError::InvalidUtf8)?;
                Ok(CborVal::Text(s.to_string()))
            }
            4 => {
                let count = self.read_len(addtl, "array", MAX_FILES)?;
                if count > self.remaining() {
                    return Err(ProtoError::UnexpectedEof);
                }
                let mut items = Vec::with_capacity(count);
                for _ in 0..count {
                    items.push(self.read_value(depth + 1)?);
                }
                Ok(CborVal::Array(items))
            }
            5 => self.read_map(addtl, depth).map(CborVal::Map),
            6 => {
                let tag = self.read_arg(addtl)?;
                Err(ProtoError::UnsupportedTag(tag))
            }
            7 => match addtl {
                20 => Ok(CborVal::Bool(false)),
                21 => Ok(CborVal::Bool(true)),
                22 => Ok(CborVal::Null),
                25 => {
                    let b = self.take_exact(2)?;
                    Ok(CborVal::Float(decode_f16(u16::from_be_bytes([b[0], b[1]]))))
                }
                26 => {
                    let b = self.take_exact(4)?;
                    Ok(CborVal::Float(f64::from(f32::from_be_bytes([b[0], b[1], b[2], b[3]]))))
                }
                27 => {
                    let b = self.take_exact(8)?;
                    let bits = u64::from_be_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
                    Ok(CborVal::Float(f64::from_bits(bits)))
                }
                31 => Err(ProtoError::IndefiniteLength),
                _ => Err(ProtoError::InvalidCbor("unsupported simple/float value")),
            },
            _ => Err(ProtoError::InvalidCbor("invalid major type")),
        }
    }

    fn read_map(&mut self, addtl: u8, depth: usize) -> Result<CborMap, ProtoError> {
        let count = self.read_len(addtl, "map", MAX_MAP_ENTRIES)?;
        if count.saturating_mul(2) > self.remaining() {
            return Err(ProtoError::UnexpectedEof);
        }
        let mut entries: Vec<(String, CborVal)> = Vec::with_capacity(count);
        for _ in 0..count {
            let key = match self.read_value(depth + 1)? {
                CborVal::Text(s) => s,
                _ => return Err(ProtoError::InvalidCbor("map keys must be text strings")),
            };
            if entries.iter().any(|(existing, _)| existing == &key) {
                return Err(ProtoError::DuplicateKey(key));
            }
            let val = self.read_value(depth + 1)?;
            entries.push((key, val));
        }
        Ok(CborMap(entries))
    }

    fn finish(self) -> Result<(), ProtoError> {
        let rem = self.remaining();
        if rem == 0 { Ok(()) } else { Err(ProtoError::TrailingBytes { remaining: rem }) }
    }
}

fn decode_f16(bits: u16) -> f64 {
    let sign = if (bits & 0x8000) != 0 { -1.0 } else { 1.0 };
    let exp = (bits >> 10) & 0x1F;
    let frac = f64::from(bits & 0x03FF);
    if exp == 0 {
        sign * frac * 2.0f64.powi(-24)
    } else if exp == 31 {
        if frac == 0.0 { sign * f64::INFINITY } else { f64::NAN }
    } else {
        sign * (1.0 + frac / 1024.0) * 2.0f64.powi(i32::from(exp) - 15)
    }
}

fn decode_root_map(bytes: &[u8]) -> Result<CborMap, ProtoError> {
    let mut dec = CborDecoder::new(bytes);
    let val = dec.read_value(0)?;
    dec.finish()?;
    match val {
        CborVal::Map(m) => Ok(m),
        _ => Err(ProtoError::InvalidCbor("root value must be a map")),
    }
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    fn sample_device() -> DeviceInfo {
        DeviceInfo {
            name: "NVIDIA RTX A6000".to_string(),
            cc_major: 8,
            cc_minor: 6,
            free_mem: 48 * 1024 * 1024 * 1024,
        }
    }

    fn sample_options() -> BuildOptions {
        BuildOptions {
            compiler: CompilerMode::Gpu,
            target: TargetKind::X86_64LinuxV3,
            release: true,
            timings: true,
            alloc_check: false,
            diagnostics: DiagMode::Json,
            dumps: DumpFlags::TOKENS.union(DumpFlags::IR).union(DumpFlags::OPT),
            dump_dir: Some("/tmp/dumps".to_string()),
            features: vec!["avx2".to_string(), "fma".to_string()],
            out_path: Some("target/app".to_string()),
            test_panic_at: Some("typeck".to_string()),
            test_lex_sparse_slots: Some(4),
        }
    }

    fn sample_files() -> Vec<PackageFile> {
        vec![
            PackageFile { path: "stave.toml".to_string(), mtime_ns: -1, size: 128, hash128: [0x11; 16] },
            PackageFile {
                path: "src/main.stv".to_string(),
                mtime_ns: 1_700_000_001_000_000_000,
                size: 4096,
                hash128: [0xAA, 0xBB, 0xCC, 0xDD, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
            },
        ]
    }

    #[test]
    fn request_roundtrips_all_variants() {
        let requests = vec![
            Request::Hello(HelloRequest { build_id: "3f2a9c0d17e4b852".to_string(), protocol: 1 }),
            Request::build(BuildRequest {
                root: "/work/app".to_string(),
                command: BuildCommand::RunBuild,
                options: sample_options(),
                files: sample_files(),
            }),
            Request::check("/work/lib".to_string(), BuildOptions::new(TargetKind::Aarch64LinuxSve2), vec![]),
            Request::Status,
            Request::Evict(EvictRequest { root: "/work/app".to_string() }),
            Request::Shutdown,
        ];

        for req in &requests {
            let encoded = req.encode().unwrap();
            assert_eq!(encoded[0] >> 5, 5, "root CBOR item must be a map");
            let decoded = Request::decode(&encoded).unwrap();
            assert_eq!(&decoded, req);

            let mut wire = Vec::new();
            write_request(&mut wire, req).unwrap();
            let mut cur = Cursor::new(wire);
            assert_eq!(read_request(&mut cur).unwrap(), *req);
            assert_eq!(read_request_or_eof(&mut cur).unwrap(), None);
        }

        // Verify Build.files[].hash128 is encoded as a 16-byte CBOR byte string (major 2, len 16 = 0x50).
        let build_bytes = requests[1].encode().unwrap();
        let needle: Vec<u8> = std::iter::once(0x50)
            .chain([0xAA, 0xBB, 0xCC, 0xDD, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
            .collect();
        assert!(build_bytes.windows(needle.len()).any(|w| w == needle));
    }

    #[test]
    fn response_roundtrips_all_variants() {
        let responses = vec![
            Response::hello_ok(HelloAckFrame {
                build_id: "3f2a9c0d17e4b852".to_string(),
                device: sample_device(),
                heap_max: 24 * 1024 * 1024 * 1024,
                reason: None,
            }),
            Response::mismatch(HelloAckFrame {
                build_id: "0000000000000000".to_string(),
                device: sample_device(),
                heap_max: 24 * 1024 * 1024 * 1024,
                reason: Some("build id differs".to_string()),
            }),
            Response::Progress(ProgressFrame { stage: "typeck".to_string(), ms: 12.345 }),
            Response::Diag(DiagFrame { json: r#"{"kind":"diagnostic","code":"E0201"}"#.to_string() }),
            Response::status_ok(StatusOkFrame {
                build_id: "3f2a9c0d17e4b852".to_string(),
                device: sample_device(),
                heap_max: 25_769_803_776,
                heap_used: 1_073_741_824,
                sessions: 2,
                idle_s: 12,
                gpu_mem: "50%".to_string(),
                idle_exit: "30m".to_string(),
                socket_path: Some("/run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock".to_string()),
                log_path: Some("/run/user/1000/stave/stage1-3f2a9c0d17e4b852.log".to_string()),
                pid: Some(41733),
            }),
            Response::done(DoneFrame {
                exit_code: 0,
                artifact: Some("./app".to_string()),
                summary: "compiled on GPU (stage1, NVIDIA RTX A6000) in 42 ms".to_string(),
                timings: vec![StageTimingWire {
                    stage: "lex".to_string(),
                    ms: 1.25,
                    items: 1000,
                    rounds: Some(2),
                    fallbacks: Some(0),
                }],
                ran_on: RanOn::Gpu,
            }),
            Response::Fail(FailFrame {
                exit_code: 3,
                report: "panic: Bounds at src/main.stv:10:5".to_string(),
            }),
        ];

        for resp in &responses {
            let encoded = resp.encode().unwrap();
            assert_eq!(encoded[0] >> 5, 5, "root CBOR item must be a map");
            let decoded = Response::decode(&encoded).unwrap();
            assert_eq!(&decoded, resp);

            let mut wire = Vec::new();
            write_response(&mut wire, resp).unwrap();
            let mut cur = Cursor::new(wire);
            assert_eq!(read_response(&mut cur).unwrap(), *resp);
            assert_eq!(read_response_or_eof(&mut cur).unwrap(), None);
        }
    }

    #[test]
    fn fail_frame_matches_panic_sink_cbor_prefix() {
        let report = "panic: OutOfMemory at stage1/src/lex.stv:42:9";
        let fail = Response::Fail(FailFrame { exit_code: 3, report: report.to_string() });
        let encoded = fail.encode().unwrap();
        assert!(encoded.starts_with(PANIC_SINK_CBOR_PREFIX));

        let mut manual = PANIC_SINK_CBOR_PREFIX.to_vec();
        manual.push(0x78); // CBOR text string with 1-byte length
        manual.push(report.len() as u8);
        manual.extend_from_slice(report.as_bytes());
        assert_eq!(encoded, manual);
        assert_eq!(Response::decode(&manual).unwrap(), fail);

        let mut with_trailing = manual.clone();
        with_trailing.push(0x00);
        assert_eq!(Response::decode(&with_trailing), Err(ProtoError::TrailingBytes { remaining: 1 }));
    }

    #[test]
    fn rejects_trailing_bytes_truncation_indefinite_and_corrupt_cbor() {
        let valid = Request::Status.encode().unwrap();
        for n in 0..valid.len() {
            assert_eq!(Request::decode(&valid[..n]), Err(ProtoError::UnexpectedEof), "slice len {n}");
        }

        let mut with_trailing = valid.clone();
        with_trailing.extend_from_slice(&[0xDE, 0xAD]);
        assert_eq!(Request::decode(&with_trailing), Err(ProtoError::TrailingBytes { remaining: 2 }));

        // Non-map root CBOR item
        assert_eq!(Request::decode(&[0x01]), Err(ProtoError::InvalidCbor("root value must be a map")));

        // Indefinite-length map (0xBF ... 0xFF) rejected
        assert_eq!(Request::decode(&[0xBF, 0xFF]), Err(ProtoError::IndefiniteLength));

        // Duplicate map key
        let mut dup = Vec::new();
        put_map_len(&mut dup, 2);
        put_kv_text(&mut dup, "kind", "Status").unwrap();
        put_kv_text(&mut dup, "kind", "Status").unwrap();
        assert_eq!(Request::decode(&dup), Err(ProtoError::DuplicateKey("kind".to_string())));

        // Request decoded as Response and unknown kind
        assert_eq!(Response::decode(&valid), Err(ProtoError::UnknownKind("Status".to_string())));
        let mut missing_kind = Vec::new();
        put_map_len(&mut missing_kind, 0);
        assert_eq!(Request::decode(&missing_kind), Err(ProtoError::MissingField("kind")));
    }

    #[test]
    fn rejects_oversized_empty_and_forged_count_frames() {
        let mut zero_len = Cursor::new(0u32.to_le_bytes().to_vec());
        assert_eq!(read_frame_or_eof(&mut zero_len), Err(ProtoError::EmptyFrame));

        let huge_len = (MAX_FRAME_LEN as u32) + 1;
        let mut oversized = Cursor::new(huge_len.to_le_bytes().to_vec());
        assert_eq!(
            read_frame_or_eof(&mut oversized),
            Err(ProtoError::FrameTooLarge { len: huge_len as usize, max: MAX_FRAME_LEN })
        );

        let mut partial_hdr = Cursor::new(vec![1u8, 2]);
        assert_eq!(read_frame_or_eof(&mut partial_hdr), Err(ProtoError::UnexpectedEof));

        let mut truncated_payload = Vec::new();
        truncated_payload.extend_from_slice(&10u32.to_le_bytes());
        truncated_payload.extend_from_slice(&[0xA1, 0x64, b'k', b'i']);
        assert_eq!(read_frame_or_eof(&mut Cursor::new(truncated_payload)), Err(ProtoError::UnexpectedEof));

        assert_eq!(write_frame(&mut Vec::new(), &[]), Err(ProtoError::EmptyFrame));

        // Forged array count inside a tiny CBOR frame must fail immediately without allocating.
        let mut forged = Vec::new();
        put_map_len(&mut forged, 2);
        put_kv_text(&mut forged, "kind", "Build").unwrap();
        put_text(&mut forged, "files").unwrap();
        put_array_len(&mut forged, 100_000);
        assert_eq!(Request::decode(&forged), Err(ProtoError::UnexpectedEof));
    }

    #[test]
    fn rejects_invalid_utf8_dump_bits_bad_hash128_and_non_finite_floats() {
        // Invalid UTF-8 inside CBOR text string
        let mut bad_utf8 = Vec::new();
        put_map_len(&mut bad_utf8, 2);
        put_kv_text(&mut bad_utf8, "kind", "Evict").unwrap();
        put_text(&mut bad_utf8, "root").unwrap();
        put_major_arg(&mut bad_utf8, 3, 2);
        bad_utf8.extend_from_slice(&[0xFF, 0xFE]);
        assert_eq!(Request::decode(&bad_utf8), Err(ProtoError::InvalidUtf8));

        // Invalid hash128 byte length (8 instead of 16)
        let mut bad_hash = Vec::new();
        put_map_len(&mut bad_hash, 5);
        put_kv_text(&mut bad_hash, "kind", "Build").unwrap();
        put_kv_text(&mut bad_hash, "root", ".").unwrap();
        put_kv_text(&mut bad_hash, "command", "check").unwrap();
        put_text(&mut bad_hash, "options").unwrap();
        encode_build_options(&mut bad_hash, &BuildOptions::new(TargetKind::X86_64LinuxV2)).unwrap();
        put_text(&mut bad_hash, "files").unwrap();
        put_array_len(&mut bad_hash, 1);
        put_map_len(&mut bad_hash, 4);
        put_kv_text(&mut bad_hash, "path", "a.stv").unwrap();
        put_kv_int(&mut bad_hash, "mtime", 0).unwrap();
        put_kv_u64(&mut bad_hash, "size", 1).unwrap();
        put_text(&mut bad_hash, "hash128").unwrap();
        put_bytes(&mut bad_hash, &[0u8; 8]).unwrap();
        assert_eq!(Request::decode(&bad_hash), Err(ProtoError::InvalidValue("hash128 length")));

        assert_eq!(DumpFlags::from_bits(1 << 20), Err(ProtoError::InvalidValue("dump flags")));
        assert_eq!(DumpFlags::from_csv("tokens,bogus"), Err(ProtoError::InvalidValue("dump stage")));
        assert_eq!(DumpFlags::from_csv("stats,tokens").unwrap().to_names(), vec!["tokens", "stats"]);

        let bad_progress = Response::Progress(ProgressFrame { stage: "lex".to_string(), ms: f64::NAN });
        assert_eq!(bad_progress.encode(), Err(ProtoError::InvalidValue("non-negative finite f64")));

        let neg_progress = Response::Progress(ProgressFrame { stage: "lex".to_string(), ms: -0.5 });
        assert_eq!(neg_progress.encode(), Err(ProtoError::InvalidValue("non-negative finite f64")));
    }

    #[test]
    fn compiler_mode_and_target_kind_conversions() {
        for (s, m) in [("auto", CompilerMode::Auto), ("cpu", CompilerMode::Cpu), ("gpu", CompilerMode::Gpu)] {
            assert_eq!(CompilerMode::parse(s), Some(m));
            assert_eq!(m.as_str(), s);
            let choice: CompilerChoice = m.into();
            assert_eq!(CompilerMode::from(choice), m);
        }
        assert_eq!(CompilerMode::parse("GPU"), None);

        assert_eq!(TargetKind::parse("x86_64-linux"), Some(TargetKind::X86_64LinuxV2));
        for t in TargetKind::ALL {
            assert_eq!(TargetKind::parse(t.as_str()), Some(t));
            let triple: Triple = t.into();
            assert_eq!(TargetKind::from(triple), t);
        }
        assert!(TargetKind::X86_64LinuxV4.is_stage1_codegen_supported());
        assert!(TargetKind::GpuSm86.is_stage1_codegen_supported());
        assert!(!TargetKind::Aarch64Linux.is_stage1_codegen_supported());
        assert!(!TargetKind::Aarch64LinuxSve2.is_stage1_codegen_supported());
    }
}
