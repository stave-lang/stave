//! Wire framing and binary codec for the resident stage1 daemon protocol
//! (`contracts/resident-protocol.md`).
//!
//! Each wire message is framed as a 4-byte little-endian payload length followed by a fixed
//! 9-byte header (`STV1`, version `1`, direction, message tag, flags) and a message body.
//! Response decoding also accepts the 3-entry CBOR `Fail` frame produced by the GPU shim's
//! panic sink (`contracts/host-channel.md` opcode 42).

use std::fmt;
use std::io::{ErrorKind, Read, Write};
use std::str::FromStr;

use stave_driver::select::CompilerChoice;
use stave_target::{A64Ext, Triple, X86Level};

/// Magic bytes identifying binary resident-daemon frames.
pub const FRAME_MAGIC: [u8; 4] = *b"STV1";

/// Current wire protocol version.
pub const PROTOCOL_VERSION: u16 = 1;

/// Fixed binary header size inside every frame payload.
pub const HEADER_LEN: usize = 9;

/// Maximum wire frame payload size (16 MiB).
pub const MAX_FRAME_LEN: usize = 16 * 1024 * 1024;

/// Maximum UTF-8 string byte length in any wire field (4 MiB).
pub const MAX_STRING_LEN: usize = 4 * 1024 * 1024;

/// Maximum source file entries in a single compile request.
pub const MAX_FILES: usize = 262_144;

/// Maximum target feature strings in build options.
pub const MAX_FEATURES: usize = 256;

/// Maximum stage timing entries in a completion frame.
pub const MAX_TIMINGS: usize = 128;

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
    "tokens", "items", "ast", "strings", "names", "sigs", "kinds", "types", "mir", "flow", "borrow",
    "lir", "ir", "opt", "diags", "stats",
];

/// Errors produced when framing, encoding, or decoding protocol messages.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProtoError {
    EmptyFrame,
    FrameTooLarge { len: usize, max: usize },
    UnexpectedEof,
    BadMagic([u8; 4]),
    UnsupportedVersion(u16),
    BadDirection { expected: u8, got: u8 },
    UnknownTag(u8),
    NonZeroFlags(u8),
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
            Self::BadMagic(m) => write!(f, "invalid protocol magic: {m:?}"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported protocol version: {v}"),
            Self::BadDirection { expected, got } => {
                write!(f, "unexpected frame direction: expected {expected}, got {got}")
            }
            Self::UnknownTag(t) => write!(f, "unknown message tag: {t}"),
            Self::NonZeroFlags(fl) => write!(f, "non-zero reserved frame flags: {fl:#x}"),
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

/// Wire frame direction byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum FrameDirection {
    Request = 1,
    Response = 2,
}

impl FrameDirection {
    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            1 => Ok(Self::Request),
            2 => Ok(Self::Response),
            other => Err(ProtoError::InvalidValue(if other == 0 {
                "zero frame direction"
            } else {
                "frame direction"
            })),
        }
    }
}

/// Decoded fixed 9-byte header of a binary protocol frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    pub magic: [u8; 4],
    pub version: u16,
    pub direction: FrameDirection,
    pub tag: u8,
    pub flags: u8,
}

impl FrameHeader {
    pub const fn new(direction: FrameDirection, tag: u8) -> Self {
        Self { magic: FRAME_MAGIC, version: PROTOCOL_VERSION, direction, tag, flags: 0 }
    }
}

/// `--compiler auto|cpu|gpu` selection mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum CompilerMode {
    #[default]
    Auto = 0,
    Cpu = 1,
    Gpu = 2,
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

    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            0 => Ok(Self::Auto),
            1 => Ok(Self::Cpu),
            2 => Ok(Self::Gpu),
            _ => Err(ProtoError::InvalidValue("compiler mode")),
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
#[repr(u8)]
pub enum TargetKind {
    X86_64LinuxV2 = 1,
    X86_64LinuxV3 = 2,
    X86_64LinuxV4 = 3,
    Aarch64Linux = 4,
    Aarch64LinuxSve = 5,
    Aarch64LinuxSve2 = 6,
    GpuSm86 = 7,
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

    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            1 => Ok(Self::X86_64LinuxV2),
            2 => Ok(Self::X86_64LinuxV3),
            3 => Ok(Self::X86_64LinuxV4),
            4 => Ok(Self::Aarch64Linux),
            5 => Ok(Self::Aarch64LinuxSve),
            6 => Ok(Self::Aarch64LinuxSve2),
            7 => Ok(Self::GpuSm86),
            _ => Err(ProtoError::InvalidValue("target")),
        }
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
#[repr(u8)]
pub enum DiagMode {
    #[default]
    Human = 0,
    Json = 1,
}

impl DiagMode {
    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            0 => Ok(Self::Human),
            1 => Ok(Self::Json),
            _ => Err(ProtoError::InvalidValue("diagnostics mode")),
        }
    }
}

/// Diagnostic severity level on the stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum DiagSeverity {
    Note = 0,
    Warning = 1,
    Error = 2,
}

impl DiagSeverity {
    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            0 => Ok(Self::Note),
            1 => Ok(Self::Warning),
            2 => Ok(Self::Error),
            _ => Err(ProtoError::InvalidValue("diagnostic severity")),
        }
    }
}

/// Build subcommand sent in `BuildRequest`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum BuildCommand {
    #[default]
    Build = 0,
    Check = 1,
    Test = 2,
    RunBuild = 3,
}

impl BuildCommand {
    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            0 => Ok(Self::Build),
            1 => Ok(Self::Check),
            2 => Ok(Self::Test),
            3 => Ok(Self::RunBuild),
            _ => Err(ProtoError::InvalidValue("build command")),
        }
    }
}

/// Backend that executed a compile request.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
#[repr(u8)]
pub enum RanOn {
    #[default]
    Gpu = 0,
    CpuStage1 = 1,
    CpuStage0 = 2,
}

impl RanOn {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Gpu => "gpu",
            Self::CpuStage1 => "cpu (stage1)",
            Self::CpuStage0 => "cpu (stage0)",
        }
    }

    fn from_wire(b: u8) -> Result<Self, ProtoError> {
        match b {
            0 => Ok(Self::Gpu),
            1 => Ok(Self::CpuStage1),
            2 => Ok(Self::CpuStage0),
            _ => Err(ProtoError::InvalidValue("ran_on")),
        }
    }
}

/// Device heap budget and memory telemetry reported by the resident daemon.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeapBudget {
    pub free_device_bytes: u64,
    pub total_device_bytes: u64,
    pub heap_max_bytes: u64,
    pub heap_used_bytes: u64,
    pub gpu_mem_spec: String,
}

impl HeapBudget {
    pub const fn available_headroom_bytes(&self) -> u64 {
        self.heap_max_bytes.saturating_sub(self.heap_used_bytes)
    }
}

/// Client handshake request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelloRequest {
    pub build_id: String,
    pub protocol_version: u16,
}

/// Metadata and canonical XXH3-128 content hash of one source or manifest file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageFile {
    pub path: String,
    pub mtime_ns: i64,
    pub size: u64,
    /// Canonical big-endian XXH3-128 digest of the file bytes.
    pub hash128: [u8; 16],
}

/// Compilation options shared by `Build` and `Check` requests.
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

/// Full compile/build/test request payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildRequest {
    pub root: String,
    pub command: BuildCommand,
    pub options: BuildOptions,
    pub files: Vec<PackageFile>,
}

/// Type/borrow-check request payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRequest {
    pub root: String,
    pub options: BuildOptions,
    pub files: Vec<PackageFile>,
}

/// Request to drop cached sessions for one package root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvictRequest {
    pub root: String,
}

/// Client-to-daemon request frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Request {
    Hello(HelloRequest),
    Build(Box<BuildRequest>),
    Check(Box<CheckRequest>),
    Status,
    Evict(EvictRequest),
    Shutdown,
}

impl Request {
    const TAG_HELLO: u8 = 1;
    const TAG_BUILD: u8 = 2;
    const TAG_CHECK: u8 = 3;
    const TAG_STATUS: u8 = 4;
    const TAG_EVICT: u8 = 5;
    const TAG_SHUTDOWN: u8 = 6;

    pub fn build(req: BuildRequest) -> Self {
        Self::Build(Box::new(req))
    }

    pub fn check(req: CheckRequest) -> Self {
        Self::Check(Box::new(req))
    }

    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::Hello(_) => "Hello",
            Self::Build(_) => "Build",
            Self::Check(_) => "Check",
            Self::Status => "Status",
            Self::Evict(_) => "Evict",
            Self::Shutdown => "Shutdown",
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, ProtoError> {
        let mut enc = Encoder::new();
        match self {
            Self::Hello(h) => {
                enc.put_header(FrameDirection::Request, Self::TAG_HELLO);
                enc.put_str(&h.build_id)?;
                enc.put_u16(h.protocol_version);
            }
            Self::Build(b) => {
                enc.put_header(FrameDirection::Request, Self::TAG_BUILD);
                enc.put_str(&b.root)?;
                enc.put_u8(b.command as u8);
                enc.put_build_options(&b.options)?;
                enc.put_files(&b.files)?;
            }
            Self::Check(c) => {
                enc.put_header(FrameDirection::Request, Self::TAG_CHECK);
                enc.put_str(&c.root)?;
                enc.put_build_options(&c.options)?;
                enc.put_files(&c.files)?;
            }
            Self::Status => {
                enc.put_header(FrameDirection::Request, Self::TAG_STATUS);
            }
            Self::Evict(e) => {
                enc.put_header(FrameDirection::Request, Self::TAG_EVICT);
                enc.put_str(&e.root)?;
            }
            Self::Shutdown => {
                enc.put_header(FrameDirection::Request, Self::TAG_SHUTDOWN);
            }
        }
        Ok(enc.into_bytes())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ProtoError> {
        let mut dec = Decoder::new(bytes);
        let hdr = dec.get_header(FrameDirection::Request)?;
        let req = match hdr.tag {
            Self::TAG_HELLO => {
                let build_id = dec.get_str(MAX_STRING_LEN)?;
                let protocol_version = dec.get_u16()?;
                Self::Hello(HelloRequest { build_id, protocol_version })
            }
            Self::TAG_BUILD => {
                let root = dec.get_str(MAX_STRING_LEN)?;
                let command = BuildCommand::from_wire(dec.get_u8()?)?;
                let options = dec.get_build_options()?;
                let files = dec.get_files()?;
                Self::Build(Box::new(BuildRequest { root, command, options, files }))
            }
            Self::TAG_CHECK => {
                let root = dec.get_str(MAX_STRING_LEN)?;
                let options = dec.get_build_options()?;
                let files = dec.get_files()?;
                Self::Check(Box::new(CheckRequest { root, options, files }))
            }
            Self::TAG_STATUS => Self::Status,
            Self::TAG_EVICT => {
                let root = dec.get_str(MAX_STRING_LEN)?;
                Self::Evict(EvictRequest { root })
            }
            Self::TAG_SHUTDOWN => Self::Shutdown,
            other => return Err(ProtoError::UnknownTag(other)),
        };
        dec.finish()?;
        Ok(req)
    }
}

/// Handshake acknowledgement (`HelloOk` or `Mismatch`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelloAckFrame {
    pub accepted: bool,
    pub build_id: String,
    pub protocol_version: u16,
    pub device_name: String,
    pub cc_major: u16,
    pub cc_minor: u16,
    pub heap: HeapBudget,
    pub mismatch_reason: Option<String>,
}

/// Streamed canonical diagnostic JSON line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiagFrame {
    pub json: String,
    pub severity: DiagSeverity,
    pub code: String,
}

/// Streamed per-stage progress update.
#[derive(Clone, Debug, PartialEq)]
pub struct ProgressFrame {
    pub stage: String,
    pub ms: f64,
    pub items: u64,
    pub rounds: Option<u64>,
    pub fallbacks: Option<u64>,
}

/// Resident daemon status and heap telemetry (`StatusOk`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatsFrame {
    pub build_id: String,
    pub device_name: String,
    pub cc_major: u16,
    pub cc_minor: u16,
    pub heap: HeapBudget,
    pub sessions: u32,
    pub idle_secs: u64,
    pub idle_exit_secs: u64,
    pub idle_exit_spec: String,
    pub socket_path: String,
    pub log_path: String,
    pub pid: Option<u32>,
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

/// Terminal success or diagnostic-failure completion frame.
#[derive(Clone, Debug, PartialEq)]
pub struct DoneFrame {
    pub exit_code: i32,
    pub artifact: Option<String>,
    pub summary: String,
    pub timings: Vec<StageTimingWire>,
    pub ran_on: RanOn,
}

/// Terminal error or device panic frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErrorFrame {
    pub exit_code: i32,
    pub code: Option<String>,
    pub report: String,
    pub is_panic: bool,
}

/// Daemon-to-client response stream frames.
#[derive(Clone, Debug, PartialEq)]
pub enum Response {
    HelloAck(Box<HelloAckFrame>),
    Diag(DiagFrame),
    Progress(ProgressFrame),
    Stats(Box<StatsFrame>),
    Done(Box<DoneFrame>),
    Error(ErrorFrame),
}

impl Response {
    const TAG_HELLO_ACK: u8 = 1;
    const TAG_DIAG: u8 = 2;
    const TAG_PROGRESS: u8 = 3;
    const TAG_STATS: u8 = 4;
    const TAG_DONE: u8 = 5;
    const TAG_ERROR: u8 = 6;

    pub fn hello_ack(ack: HelloAckFrame) -> Self {
        Self::HelloAck(Box::new(ack))
    }

    pub fn stats(s: StatsFrame) -> Self {
        Self::Stats(Box::new(s))
    }

    pub fn done(d: DoneFrame) -> Self {
        Self::Done(Box::new(d))
    }

    pub const fn kind_name(&self) -> &'static str {
        match self {
            Self::HelloAck(_) => "HelloAck",
            Self::Diag(_) => "Diag",
            Self::Progress(_) => "Progress",
            Self::Stats(_) => "Stats",
            Self::Done(_) => "Done",
            Self::Error(_) => "Error",
        }
    }

    pub fn encode(&self) -> Result<Vec<u8>, ProtoError> {
        let mut enc = Encoder::new();
        match self {
            Self::HelloAck(h) => {
                enc.put_header(FrameDirection::Response, Self::TAG_HELLO_ACK);
                enc.put_bool(h.accepted);
                enc.put_str(&h.build_id)?;
                enc.put_u16(h.protocol_version);
                enc.put_str(&h.device_name)?;
                enc.put_u16(h.cc_major);
                enc.put_u16(h.cc_minor);
                enc.put_heap_budget(&h.heap)?;
                enc.put_opt_str(h.mismatch_reason.as_deref())?;
            }
            Self::Diag(d) => {
                enc.put_header(FrameDirection::Response, Self::TAG_DIAG);
                enc.put_str(&d.json)?;
                enc.put_u8(d.severity as u8);
                enc.put_str(&d.code)?;
            }
            Self::Progress(p) => {
                enc.put_header(FrameDirection::Response, Self::TAG_PROGRESS);
                enc.put_str(&p.stage)?;
                enc.put_f64_nonneg(p.ms)?;
                enc.put_u64(p.items);
                enc.put_opt_u64(p.rounds);
                enc.put_opt_u64(p.fallbacks);
            }
            Self::Stats(s) => {
                enc.put_header(FrameDirection::Response, Self::TAG_STATS);
                enc.put_str(&s.build_id)?;
                enc.put_str(&s.device_name)?;
                enc.put_u16(s.cc_major);
                enc.put_u16(s.cc_minor);
                enc.put_heap_budget(&s.heap)?;
                enc.put_u32(s.sessions);
                enc.put_u64(s.idle_secs);
                enc.put_u64(s.idle_exit_secs);
                enc.put_str(&s.idle_exit_spec)?;
                enc.put_str(&s.socket_path)?;
                enc.put_str(&s.log_path)?;
                enc.put_opt_u32(s.pid);
            }
            Self::Done(d) => {
                enc.put_header(FrameDirection::Response, Self::TAG_DONE);
                enc.put_i32(d.exit_code);
                enc.put_opt_str(d.artifact.as_deref())?;
                enc.put_str(&d.summary)?;
                if d.timings.len() > MAX_TIMINGS {
                    return Err(ProtoError::CountTooLarge {
                        what: "timings",
                        count: d.timings.len(),
                        max: MAX_TIMINGS,
                    });
                }
                enc.put_u32(d.timings.len() as u32);
                for t in &d.timings {
                    enc.put_str(&t.stage)?;
                    enc.put_f64_nonneg(t.ms)?;
                    enc.put_u64(t.items);
                    enc.put_opt_u64(t.rounds);
                    enc.put_opt_u64(t.fallbacks);
                }
                enc.put_u8(d.ran_on as u8);
            }
            Self::Error(e) => {
                enc.put_header(FrameDirection::Response, Self::TAG_ERROR);
                enc.put_i32(e.exit_code);
                enc.put_opt_str(e.code.as_deref())?;
                enc.put_str(&e.report)?;
                enc.put_bool(e.is_panic);
            }
        }
        Ok(enc.into_bytes())
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, ProtoError> {
        if let Some(rest) = bytes.strip_prefix(PANIC_SINK_CBOR_PREFIX) {
            return decode_cbor_fail_report(rest);
        }
        let mut dec = Decoder::new(bytes);
        let hdr = dec.get_header(FrameDirection::Response)?;
        let resp = match hdr.tag {
            Self::TAG_HELLO_ACK => {
                let accepted = dec.get_bool()?;
                let build_id = dec.get_str(MAX_STRING_LEN)?;
                let protocol_version = dec.get_u16()?;
                let device_name = dec.get_str(MAX_STRING_LEN)?;
                let cc_major = dec.get_u16()?;
                let cc_minor = dec.get_u16()?;
                let heap = dec.get_heap_budget()?;
                let mismatch_reason = dec.get_opt_str(MAX_STRING_LEN)?;
                Self::HelloAck(Box::new(HelloAckFrame {
                    accepted,
                    build_id,
                    protocol_version,
                    device_name,
                    cc_major,
                    cc_minor,
                    heap,
                    mismatch_reason,
                }))
            }
            Self::TAG_DIAG => {
                let json = dec.get_str(MAX_STRING_LEN)?;
                let severity = DiagSeverity::from_wire(dec.get_u8()?)?;
                let code = dec.get_str(MAX_STRING_LEN)?;
                Self::Diag(DiagFrame { json, severity, code })
            }
            Self::TAG_PROGRESS => {
                let stage = dec.get_str(MAX_STRING_LEN)?;
                let ms = dec.get_f64_nonneg()?;
                let items = dec.get_u64()?;
                let rounds = dec.get_opt_u64()?;
                let fallbacks = dec.get_opt_u64()?;
                Self::Progress(ProgressFrame { stage, ms, items, rounds, fallbacks })
            }
            Self::TAG_STATS => {
                let build_id = dec.get_str(MAX_STRING_LEN)?;
                let device_name = dec.get_str(MAX_STRING_LEN)?;
                let cc_major = dec.get_u16()?;
                let cc_minor = dec.get_u16()?;
                let heap = dec.get_heap_budget()?;
                let sessions = dec.get_u32()?;
                let idle_secs = dec.get_u64()?;
                let idle_exit_secs = dec.get_u64()?;
                let idle_exit_spec = dec.get_str(MAX_STRING_LEN)?;
                let socket_path = dec.get_str(MAX_STRING_LEN)?;
                let log_path = dec.get_str(MAX_STRING_LEN)?;
                let pid = dec.get_opt_u32()?;
                Self::Stats(Box::new(StatsFrame {
                    build_id,
                    device_name,
                    cc_major,
                    cc_minor,
                    heap,
                    sessions,
                    idle_secs,
                    idle_exit_secs,
                    idle_exit_spec,
                    socket_path,
                    log_path,
                    pid,
                }))
            }
            Self::TAG_DONE => {
                let exit_code = dec.get_i32()?;
                let artifact = dec.get_opt_str(MAX_STRING_LEN)?;
                let summary = dec.get_str(MAX_STRING_LEN)?;
                // Each timing entry has at least: u32 stage_len(4) + f64(8) + u64(8) + 2*tag(2) = 22 bytes.
                let count = dec.get_count("timings", MAX_TIMINGS, 22)?;
                let mut timings = Vec::with_capacity(count);
                for _ in 0..count {
                    let stage = dec.get_str(MAX_STRING_LEN)?;
                    let ms = dec.get_f64_nonneg()?;
                    let items = dec.get_u64()?;
                    let rounds = dec.get_opt_u64()?;
                    let fallbacks = dec.get_opt_u64()?;
                    timings.push(StageTimingWire { stage, ms, items, rounds, fallbacks });
                }
                let ran_on = RanOn::from_wire(dec.get_u8()?)?;
                Self::Done(Box::new(DoneFrame { exit_code, artifact, summary, timings, ran_on }))
            }
            Self::TAG_ERROR => {
                let exit_code = dec.get_i32()?;
                let code = dec.get_opt_str(MAX_STRING_LEN)?;
                let report = dec.get_str(MAX_STRING_LEN)?;
                let is_panic = dec.get_bool()?;
                Self::Error(ErrorFrame { exit_code, code, report, is_panic })
            }
            other => return Err(ProtoError::UnknownTag(other)),
        };
        dec.finish()?;
        Ok(resp)
    }
}

/// Decodes the CBOR text string appended after [`PANIC_SINK_CBOR_PREFIX`].
fn decode_cbor_fail_report(rest: &[u8]) -> Result<Response, ProtoError> {
    let Some(&head) = rest.first() else { return Err(ProtoError::UnexpectedEof) };
    if (head >> 5) != 3 {
        return Err(ProtoError::InvalidValue("cbor text string"));
    }
    let addtl = head & 0x1F;
    let (len, hdr_bytes) = match addtl {
        0..=23 => (usize::from(addtl), 1usize),
        24 => {
            let b = *rest.get(1).ok_or(ProtoError::UnexpectedEof)?;
            (usize::from(b), 2usize)
        }
        25 => {
            let s = rest.get(1..3).ok_or(ProtoError::UnexpectedEof)?;
            (usize::from(u16::from_be_bytes([s[0], s[1]])), 3usize)
        }
        26 => {
            let s = rest.get(1..5).ok_or(ProtoError::UnexpectedEof)?;
            (u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as usize, 5usize)
        }
        27 => {
            let s = rest.get(1..9).ok_or(ProtoError::UnexpectedEof)?;
            let raw = u64::from_be_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]);
            let capped = usize::try_from(raw).map_err(|_| ProtoError::CountTooLarge {
                what: "string",
                count: MAX_STRING_LEN + 1,
                max: MAX_STRING_LEN,
            })?;
            (capped, 9usize)
        }
        _ => return Err(ProtoError::InvalidValue("cbor string length")),
    };
    if len > MAX_STRING_LEN {
        return Err(ProtoError::CountTooLarge { what: "string", count: len, max: MAX_STRING_LEN });
    }
    let end = hdr_bytes.checked_add(len).ok_or(ProtoError::UnexpectedEof)?;
    let text_bytes = rest.get(hdr_bytes..end).ok_or(ProtoError::UnexpectedEof)?;
    if end < rest.len() {
        return Err(ProtoError::TrailingBytes { remaining: rest.len() - end });
    }
    let report = std::str::from_utf8(text_bytes).map_err(|_| ProtoError::InvalidUtf8)?.to_string();
    Ok(Response::Error(ErrorFrame { exit_code: 3, code: None, report, is_panic: true }))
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

/// Encodes and writes a [`Request`] frame.
pub fn write_request(w: &mut dyn Write, req: &Request) -> Result<(), ProtoError> {
    let bytes = req.encode()?;
    write_frame(w, &bytes)
}

/// Reads and decodes a [`Request`] frame, returning `Ok(None)` on clean EOF between frames.
pub fn read_request_or_eof(r: &mut dyn Read) -> Result<Option<Request>, ProtoError> {
    match read_frame_or_eof(r)? {
        Some(bytes) => Request::decode(&bytes).map(Some),
        None => Ok(None),
    }
}

/// Reads and decodes a [`Request`] frame.
pub fn read_request(r: &mut dyn Read) -> Result<Request, ProtoError> {
    let bytes = read_frame(r)?;
    Request::decode(&bytes)
}

/// Encodes and writes a [`Response`] frame.
pub fn write_response(w: &mut dyn Write, resp: &Response) -> Result<(), ProtoError> {
    let bytes = resp.encode()?;
    write_frame(w, &bytes)
}

/// Reads and decodes a [`Response`] frame, returning `Ok(None)` on clean EOF between frames.
pub fn read_response_or_eof(r: &mut dyn Read) -> Result<Option<Response>, ProtoError> {
    match read_frame_or_eof(r)? {
        Some(bytes) => Response::decode(&bytes).map(Some),
        None => Ok(None),
    }
}

/// Reads and decodes a [`Response`] frame.
pub fn read_response(r: &mut dyn Read) -> Result<Response, ProtoError> {
    let bytes = read_frame(r)?;
    Response::decode(&bytes)
}

struct Encoder {
    buf: Vec<u8>,
}

impl Encoder {
    fn new() -> Self {
        Self { buf: Vec::with_capacity(64) }
    }

    fn into_bytes(self) -> Vec<u8> {
        self.buf
    }

    fn put_header(&mut self, dir: FrameDirection, tag: u8) {
        self.buf.extend_from_slice(&FRAME_MAGIC);
        self.put_u16(PROTOCOL_VERSION);
        self.put_u8(dir as u8);
        self.put_u8(tag);
        self.put_u8(0);
    }

    fn put_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn put_bool(&mut self, v: bool) {
        self.buf.push(u8::from(v));
    }

    fn put_u16(&mut self, v: u16) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn put_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn put_i32(&mut self, v: i32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn put_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn put_i64(&mut self, v: i64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn put_f64_nonneg(&mut self, v: f64) -> Result<(), ProtoError> {
        if !v.is_finite() || v < 0.0 {
            return Err(ProtoError::InvalidValue("non-negative finite f64"));
        }
        self.put_u64(v.to_bits());
        Ok(())
    }

    fn put_opt_u32(&mut self, v: Option<u32>) {
        match v {
            None => self.put_u8(0),
            Some(n) => {
                self.put_u8(1);
                self.put_u32(n);
            }
        }
    }

    fn put_opt_u64(&mut self, v: Option<u64>) {
        match v {
            None => self.put_u8(0),
            Some(n) => {
                self.put_u8(1);
                self.put_u64(n);
            }
        }
    }

    fn put_str(&mut self, s: &str) -> Result<(), ProtoError> {
        if s.len() > MAX_STRING_LEN {
            return Err(ProtoError::CountTooLarge { what: "string", count: s.len(), max: MAX_STRING_LEN });
        }
        self.put_u32(s.len() as u32);
        self.buf.extend_from_slice(s.as_bytes());
        Ok(())
    }

    fn put_opt_str(&mut self, s: Option<&str>) -> Result<(), ProtoError> {
        match s {
            None => self.put_u8(0),
            Some(v) => {
                self.put_u8(1);
                self.put_str(v)?;
            }
        }
        Ok(())
    }

    fn put_build_options(&mut self, opts: &BuildOptions) -> Result<(), ProtoError> {
        self.put_u8(opts.compiler as u8);
        self.put_u8(opts.target as u8);
        self.put_bool(opts.release);
        self.put_bool(opts.timings);
        self.put_bool(opts.alloc_check);
        self.put_u8(opts.diagnostics as u8);
        self.put_u32(opts.dumps.bits());
        self.put_opt_str(opts.dump_dir.as_deref())?;
        if opts.features.len() > MAX_FEATURES {
            return Err(ProtoError::CountTooLarge {
                what: "features",
                count: opts.features.len(),
                max: MAX_FEATURES,
            });
        }
        self.put_u32(opts.features.len() as u32);
        for feat in &opts.features {
            self.put_str(feat)?;
        }
        self.put_opt_str(opts.out_path.as_deref())?;
        self.put_opt_str(opts.test_panic_at.as_deref())?;
        self.put_opt_u32(opts.test_lex_sparse_slots);
        Ok(())
    }

    fn put_files(&mut self, files: &[PackageFile]) -> Result<(), ProtoError> {
        if files.len() > MAX_FILES {
            return Err(ProtoError::CountTooLarge {
                what: "files",
                count: files.len(),
                max: MAX_FILES,
            });
        }
        self.put_u32(files.len() as u32);
        for f in files {
            self.put_str(&f.path)?;
            self.put_i64(f.mtime_ns);
            self.put_u64(f.size);
            self.buf.extend_from_slice(&f.hash128);
        }
        Ok(())
    }

    fn put_heap_budget(&mut self, heap: &HeapBudget) -> Result<(), ProtoError> {
        self.put_u64(heap.free_device_bytes);
        self.put_u64(heap.total_device_bytes);
        self.put_u64(heap.heap_max_bytes);
        self.put_u64(heap.heap_used_bytes);
        self.put_str(&heap.gpu_mem_spec)
    }
}

struct Decoder<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> Decoder<'a> {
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

    fn get_header(&mut self, expected_dir: FrameDirection) -> Result<FrameHeader, ProtoError> {
        let m = self.take_exact(4)?;
        let magic = [m[0], m[1], m[2], m[3]];
        if magic != FRAME_MAGIC {
            return Err(ProtoError::BadMagic(magic));
        }
        let version = self.get_u16()?;
        if version != PROTOCOL_VERSION {
            return Err(ProtoError::UnsupportedVersion(version));
        }
        let dir_raw = self.get_u8()?;
        let direction = FrameDirection::from_wire(dir_raw)?;
        if direction != expected_dir {
            return Err(ProtoError::BadDirection { expected: expected_dir as u8, got: dir_raw });
        }
        let tag = self.get_u8()?;
        let flags = self.get_u8()?;
        if flags != 0 {
            return Err(ProtoError::NonZeroFlags(flags));
        }
        Ok(FrameHeader { magic, version, direction, tag, flags })
    }

    fn get_u8(&mut self) -> Result<u8, ProtoError> {
        Ok(self.take_exact(1)?[0])
    }

    fn get_bool(&mut self) -> Result<bool, ProtoError> {
        match self.get_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(ProtoError::InvalidValue("bool")),
        }
    }

    fn get_u16(&mut self) -> Result<u16, ProtoError> {
        let b = self.take_exact(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }

    fn get_u32(&mut self) -> Result<u32, ProtoError> {
        let b = self.take_exact(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn get_i32(&mut self) -> Result<i32, ProtoError> {
        let b = self.take_exact(4)?;
        Ok(i32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn get_u64(&mut self) -> Result<u64, ProtoError> {
        let b = self.take_exact(8)?;
        Ok(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn get_i64(&mut self) -> Result<i64, ProtoError> {
        let b = self.take_exact(8)?;
        Ok(i64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn get_f64_nonneg(&mut self) -> Result<f64, ProtoError> {
        let v = f64::from_bits(self.get_u64()?);
        if !v.is_finite() || v < 0.0 {
            return Err(ProtoError::InvalidValue("non-negative finite f64"));
        }
        Ok(v)
    }

    fn get_opt_u32(&mut self) -> Result<Option<u32>, ProtoError> {
        match self.get_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.get_u32()?)),
            _ => Err(ProtoError::InvalidValue("option tag")),
        }
    }

    fn get_opt_u64(&mut self) -> Result<Option<u64>, ProtoError> {
        match self.get_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.get_u64()?)),
            _ => Err(ProtoError::InvalidValue("option tag")),
        }
    }

    fn get_str(&mut self, max_len: usize) -> Result<String, ProtoError> {
        let len = self.get_u32()? as usize;
        if len > max_len {
            return Err(ProtoError::CountTooLarge { what: "string", count: len, max: max_len });
        }
        let bytes = self.take_exact(len)?;
        std::str::from_utf8(bytes).map(str::to_string).map_err(|_| ProtoError::InvalidUtf8)
    }

    fn get_opt_str(&mut self, max_len: usize) -> Result<Option<String>, ProtoError> {
        match self.get_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.get_str(max_len)?)),
            _ => Err(ProtoError::InvalidValue("option tag")),
        }
    }

    fn get_count(
        &mut self,
        what: &'static str,
        max: usize,
        min_elem_bytes: usize,
    ) -> Result<usize, ProtoError> {
        let count = self.get_u32()? as usize;
        if count > max {
            return Err(ProtoError::CountTooLarge { what, count, max });
        }
        if min_elem_bytes > 0 && count.saturating_mul(min_elem_bytes) > self.remaining() {
            return Err(ProtoError::UnexpectedEof);
        }
        Ok(count)
    }

    fn get_build_options(&mut self) -> Result<BuildOptions, ProtoError> {
        let compiler = CompilerMode::from_wire(self.get_u8()?)?;
        let target = TargetKind::from_wire(self.get_u8()?)?;
        let release = self.get_bool()?;
        let timings = self.get_bool()?;
        let alloc_check = self.get_bool()?;
        let diagnostics = DiagMode::from_wire(self.get_u8()?)?;
        let dumps = DumpFlags::from_bits(self.get_u32()?)?;
        let dump_dir = self.get_opt_str(MAX_STRING_LEN)?;
        let feat_count = self.get_count("features", MAX_FEATURES, 4)?;
        let mut features = Vec::with_capacity(feat_count);
        for _ in 0..feat_count {
            features.push(self.get_str(MAX_STRING_LEN)?);
        }
        let out_path = self.get_opt_str(MAX_STRING_LEN)?;
        let test_panic_at = self.get_opt_str(MAX_STRING_LEN)?;
        let test_lex_sparse_slots = self.get_opt_u32()?;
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

    fn get_files(&mut self) -> Result<Vec<PackageFile>, ProtoError> {
        // Each file entry has >= 36 bytes: path_len(4) + mtime(8) + size(8) + hash128(16).
        let count = self.get_count("files", MAX_FILES, 36)?;
        let mut files = Vec::with_capacity(count);
        for _ in 0..count {
            let path = self.get_str(MAX_STRING_LEN)?;
            let mtime_ns = self.get_i64()?;
            let size = self.get_u64()?;
            let hash_slice = self.take_exact(16)?;
            let mut hash128 = [0u8; 16];
            hash128.copy_from_slice(hash_slice);
            files.push(PackageFile { path, mtime_ns, size, hash128 });
        }
        Ok(files)
    }

    fn get_heap_budget(&mut self) -> Result<HeapBudget, ProtoError> {
        let free_device_bytes = self.get_u64()?;
        let total_device_bytes = self.get_u64()?;
        let heap_max_bytes = self.get_u64()?;
        let heap_used_bytes = self.get_u64()?;
        let gpu_mem_spec = self.get_str(MAX_STRING_LEN)?;
        Ok(HeapBudget {
            free_device_bytes,
            total_device_bytes,
            heap_max_bytes,
            heap_used_bytes,
            gpu_mem_spec,
        })
    }

    fn finish(self) -> Result<(), ProtoError> {
        let rem = self.remaining();
        if rem == 0 { Ok(()) } else { Err(ProtoError::TrailingBytes { remaining: rem }) }
    }
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    fn sample_heap() -> HeapBudget {
        HeapBudget {
            free_device_bytes: 48 * 1024 * 1024 * 1024,
            total_device_bytes: 48 * 1024 * 1024 * 1024,
            heap_max_bytes: 24 * 1024 * 1024 * 1024,
            heap_used_bytes: 1024 * 1024 * 1024,
            gpu_mem_spec: "50%".to_string(),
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
            PackageFile {
                path: "stave.toml".to_string(),
                mtime_ns: 1_700_000_000_123_456_789,
                size: 128,
                hash128: [0x11; 16],
            },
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
            Request::Hello(HelloRequest {
                build_id: "3f2a9c0d17e4b852".to_string(),
                protocol_version: PROTOCOL_VERSION,
            }),
            Request::build(BuildRequest {
                root: "/work/app".to_string(),
                command: BuildCommand::RunBuild,
                options: sample_options(),
                files: sample_files(),
            }),
            Request::check(CheckRequest {
                root: "/work/lib".to_string(),
                options: BuildOptions::new(TargetKind::Aarch64LinuxSve2),
                files: vec![],
            }),
            Request::Status,
            Request::Evict(EvictRequest { root: "/work/app".to_string() }),
            Request::Shutdown,
        ];

        for req in &requests {
            let encoded = req.encode().unwrap();
            assert_eq!(&encoded[..4], &FRAME_MAGIC);
            let decoded = Request::decode(&encoded).unwrap();
            assert_eq!(&decoded, req);

            let mut wire = Vec::new();
            write_request(&mut wire, req).unwrap();
            let mut cur = Cursor::new(wire);
            assert_eq!(read_request(&mut cur).unwrap(), *req);
            assert_eq!(read_request_or_eof(&mut cur).unwrap(), None);
        }
    }

    #[test]
    fn response_roundtrips_all_variants() {
        let responses = vec![
            Response::hello_ack(HelloAckFrame {
                accepted: true,
                build_id: "3f2a9c0d17e4b852".to_string(),
                protocol_version: PROTOCOL_VERSION,
                device_name: "NVIDIA RTX A6000".to_string(),
                cc_major: 8,
                cc_minor: 6,
                heap: sample_heap(),
                mismatch_reason: None,
            }),
            Response::hello_ack(HelloAckFrame {
                accepted: false,
                build_id: "0000000000000000".to_string(),
                protocol_version: PROTOCOL_VERSION,
                device_name: "NVIDIA RTX A6000".to_string(),
                cc_major: 8,
                cc_minor: 6,
                heap: sample_heap(),
                mismatch_reason: Some("build id differs".to_string()),
            }),
            Response::Diag(DiagFrame {
                json: r#"{"kind":"diagnostic","code":"E0201"}"#.to_string(),
                severity: DiagSeverity::Error,
                code: "E0201".to_string(),
            }),
            Response::Progress(ProgressFrame {
                stage: "typeck".to_string(),
                ms: 12.345,
                items: 420,
                rounds: Some(3),
                fallbacks: Some(1),
            }),
            Response::stats(StatsFrame {
                build_id: "3f2a9c0d17e4b852".to_string(),
                device_name: "NVIDIA RTX A6000".to_string(),
                cc_major: 8,
                cc_minor: 6,
                heap: sample_heap(),
                sessions: 2,
                idle_secs: 12,
                idle_exit_secs: 1800,
                idle_exit_spec: "30m".to_string(),
                socket_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock".to_string(),
                log_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.log".to_string(),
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
            Response::Error(ErrorFrame {
                exit_code: 3,
                code: None,
                report: "panic: Bounds at src/main.stv:10:5".to_string(),
                is_panic: true,
            }),
        ];

        for resp in &responses {
            let encoded = resp.encode().unwrap();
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
    fn decodes_cbor_panic_sink_fail_frame() {
        let mut frame = PANIC_SINK_CBOR_PREFIX.to_vec();
        let report = "panic: OutOfMemory at stage1/src/lex.stv:42:9";
        frame.push(0x78); // text string with 1-byte length
        frame.push(report.len() as u8);
        frame.extend_from_slice(report.as_bytes());

        let decoded = Response::decode(&frame).unwrap();
        assert_eq!(
            decoded,
            Response::Error(ErrorFrame {
                exit_code: 3,
                code: None,
                report: report.to_string(),
                is_panic: true,
            })
        );

        let mut with_trailing = frame.clone();
        with_trailing.push(0x00);
        assert_eq!(Response::decode(&with_trailing), Err(ProtoError::TrailingBytes { remaining: 1 }));
    }

    #[test]
    fn rejects_trailing_bytes_truncation_and_corrupt_headers() {
        let valid = Request::Status.encode().unwrap();
        for n in 0..valid.len() {
            assert_eq!(Request::decode(&valid[..n]), Err(ProtoError::UnexpectedEof), "slice len {n}");
        }

        let mut with_trailing = valid.clone();
        with_trailing.extend_from_slice(&[0xDE, 0xAD]);
        assert_eq!(Request::decode(&with_trailing), Err(ProtoError::TrailingBytes { remaining: 2 }));

        let mut bad_magic = valid.clone();
        bad_magic[0] = b'X';
        assert_eq!(Request::decode(&bad_magic), Err(ProtoError::BadMagic(*b"XTV1")));

        let mut bad_ver = valid.clone();
        bad_ver[4..6].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(Request::decode(&bad_ver), Err(ProtoError::UnsupportedVersion(2)));

        assert_eq!(Response::decode(&valid), Err(ProtoError::BadDirection { expected: 2, got: 1 }));

        let mut bad_flags = valid.clone();
        bad_flags[8] = 0x01;
        assert_eq!(Request::decode(&bad_flags), Err(ProtoError::NonZeroFlags(0x01)));

        let mut bad_tag = valid;
        bad_tag[7] = 99;
        assert_eq!(Request::decode(&bad_tag), Err(ProtoError::UnknownTag(99)));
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
        truncated_payload.extend_from_slice(&[1, 2, 3, 4]);
        assert_eq!(read_frame_or_eof(&mut Cursor::new(truncated_payload)), Err(ProtoError::UnexpectedEof));

        assert_eq!(write_frame(&mut Vec::new(), &[]), Err(ProtoError::EmptyFrame));

        // Forged file count in a tiny Check payload must fail immediately without allocating.
        let mut forged = Vec::from(FRAME_MAGIC);
        forged.extend_from_slice(&PROTOCOL_VERSION.to_le_bytes());
        forged.push(FrameDirection::Request as u8);
        forged.push(Request::TAG_CHECK);
        forged.push(0);
        forged.extend_from_slice(&1u32.to_le_bytes()); // root len = 1
        forged.push(b'.');
        // Minimal BuildOptions bytes:
        forged.extend_from_slice(&[0, 1, 0, 0, 0, 0]);
        forged.extend_from_slice(&0u32.to_le_bytes()); // dumps
        forged.push(0); // dump_dir None
        forged.extend_from_slice(&0u32.to_le_bytes()); // features len = 0
        forged.push(0); // out_path None
        forged.push(0); // test_panic_at None
        forged.push(0); // test_lex_sparse_slots None
        forged.extend_from_slice(&1000u32.to_le_bytes()); // forged files count
        assert_eq!(Request::decode(&forged), Err(ProtoError::UnexpectedEof));
    }

    #[test]
    fn rejects_invalid_utf8_dump_bits_and_non_finite_floats() {
        // Invalid UTF-8 in Evict.root
        let mut raw = Vec::from(FRAME_MAGIC);
        raw.extend_from_slice(&PROTOCOL_VERSION.to_le_bytes());
        raw.push(FrameDirection::Request as u8);
        raw.push(Request::TAG_EVICT);
        raw.push(0);
        raw.extend_from_slice(&2u32.to_le_bytes());
        raw.extend_from_slice(&[0xFF, 0xFE]);
        assert_eq!(Request::decode(&raw), Err(ProtoError::InvalidUtf8));

        // Unknown dump stage bit
        assert_eq!(DumpFlags::from_bits(1 << 20), Err(ProtoError::InvalidValue("dump flags")));
        assert_eq!(DumpFlags::from_csv("tokens,bogus"), Err(ProtoError::InvalidValue("dump stage")));
        assert_eq!(DumpFlags::from_csv("stats,tokens").unwrap().to_names(), vec!["tokens", "stats"]);

        // Non-finite or negative f64
        let bad_progress = Response::Progress(ProgressFrame {
            stage: "lex".to_string(),
            ms: f64::NAN,
            items: 1,
            rounds: None,
            fallbacks: None,
        });
        assert_eq!(bad_progress.encode(), Err(ProtoError::InvalidValue("non-negative finite f64")));

        let neg_progress = Response::Progress(ProgressFrame {
            stage: "lex".to_string(),
            ms: -0.5,
            items: 1,
            rounds: None,
            fallbacks: None,
        });
        assert_eq!(neg_progress.encode(), Err(ProtoError::InvalidValue("non-negative finite f64")));
    }

    #[test]
    fn compiler_mode_and_target_kind_conversions() {
        for (s, m) in [("auto", CompilerMode::Auto), ("cpu", CompilerMode::Cpu), ("gpu", CompilerMode::Gpu)]
        {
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
