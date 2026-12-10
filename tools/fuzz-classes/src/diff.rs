//! Differential oracle support: runs `stage1` alongside `stage0`, parses `--diagnostics json`
//! stderr and documented exit-2 refusals, and compares verdicts and native run outputs.

use std::collections::BTreeSet;
use std::io::Read;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Refusal stages documented by `stage1` (`stage1/src/fmt_cmd.stv`).
pub const REFUSAL_STAGES: &[&str] = &[
    "resolve",
    "sigs",
    "typeck",
    "recursion",
    "inherited",
    "callgraph",
    "borrowck",
    "mir",
    "effects",
    "lower",
    "codegen",
    "link",
];

const REFUSAL_HEAD: &str = "stage1: `";
const REFUSAL_MID: &str = "` is not implemented yet for this program: ";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage1Refusal {
    pub stage: String,
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedStderr {
    pub error_codes: Vec<String>,
    pub refusal: Option<Stage1Refusal>,
    pub other_lines: Vec<String>,
    pub json_errors: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stage0Verdict {
    Accepted,
    Rejected { codes: Vec<String> },
    Unsupported,
    Failed,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage1Build {
    pub exit: i32,
    pub signaled: bool,
    pub stderr: String,
    pub parsed: ParsedStderr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerdictDiff {
    AgreedAccepted,
    AgreedRejected { codes: Vec<String> },
    Refused { stage: String, reason: String },
    StrictRefusal { stage: String, reason: String },
    Mismatch { detail: String },
    Ice { detail: String },
    Stage0Skipped,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunOutcome {
    pub exit: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CmdOutput {
    pub exit: i32,
    pub signaled: bool,
    pub timed_out: bool,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

pub fn normalize_codes<'a>(codes: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    let set: BTreeSet<String> = codes.into_iter().map(str::to_string).collect();
    set.into_iter().collect()
}

pub fn is_diag_code(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() == 5 && b[0] == b'E' && b[1..].iter().all(u8::is_ascii_digit)
}

/// Parses a `stage1: \`<stage>\` is not implemented yet for this program: <reason>` line.
pub fn parse_refusal_line(line: &str) -> Option<Stage1Refusal> {
    let line = line.trim_end_matches(['\r', '\n']);
    let rest = line.strip_prefix(REFUSAL_HEAD)?;
    let (stage, reason) = rest.split_once(REFUSAL_MID)?;
    if !REFUSAL_STAGES.contains(&stage) {
        return None;
    }
    Some(Stage1Refusal { stage: stage.to_string(), reason: reason.to_string() })
}

#[derive(Debug, Default)]
struct DiagJsonFields {
    kind: Option<String>,
    code: Option<String>,
    severity: Option<String>,
}

struct JsonCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonCursor<'a> {
    fn new(s: &'a str) -> Self {
        Self { bytes: s.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\r' | b'\n') {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, ch: u8) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(b) if b == ch => {
                self.pos += 1;
                Ok(())
            }
            Some(b) => Err(format!("expected '{}' got '{}'", ch as char, b as char)),
            None => Err(format!("expected '{}' got EOF", ch as char)),
        }
    }

    fn read_hex4(&mut self) -> Result<u16, String> {
        if self.pos + 4 > self.bytes.len() {
            return Err("truncated \\uXXXX escape".to_string());
        }
        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
            .map_err(|_| "invalid utf-8 in \\u escape".to_string())?;
        self.pos += 4;
        u16::from_str_radix(hex, 16).map_err(|_| format!("invalid hex escape \\u{hex}"))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bytes.get(self.pos).ok_or_else(|| "truncated escape".to_string())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = self.read_hex4()?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if self.bytes.get(self.pos..self.pos + 2) != Some(b"\\u") {
                                return Err("unpaired high surrogate".to_string());
                            }
                            self.pos += 2;
                            let low = self.read_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return Err("invalid low surrogate".to_string());
                            }
                            let hi = u32::from(code) - 0xD800;
                            let lo = u32::from(low) - 0xDC00;
                            let cp = 0x10000 + ((hi << 10) | lo);
                            let ch = char::from_u32(cp).ok_or_else(|| "invalid codepoint".to_string())?;
                            out.push(ch);
                        } else if (0xDC00..=0xDFFF).contains(&code) {
                            return Err("unpaired low surrogate".to_string());
                        } else {
                            let ch = char::from_u32(u32::from(code))
                                .ok_or_else(|| "invalid codepoint".to_string())?;
                            out.push(ch);
                        }
                    }
                    other => return Err(format!("invalid escape \\{}", other as char)),
                }
            } else if b < 0x20 {
                return Err("unescaped control character in JSON string".to_string());
            } else {
                let s = std::str::from_utf8(&self.bytes[self.pos..])
                    .map_err(|_| "invalid utf-8 in JSON string".to_string())?;
                let ch = s.chars().next().ok_or_else(|| "unexpected EOF".to_string())?;
                out.push(ch);
                self.pos += ch.len_utf8();
            }
        }
        Err("unterminated JSON string".to_string())
    }

    fn skip_number(&mut self) -> Result<(), String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos += 1;
                }
            }
            _ => return Err("invalid JSON number".to_string()),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err("invalid JSON fraction".to_string());
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                return Err("invalid JSON exponent".to_string());
            }
            while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
            }
        }
        if self.pos == start {
            return Err("empty JSON number".to_string());
        }
        Ok(())
    }

    fn skip_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err("invalid JSON literal".to_string())
        }
    }

    fn skip_value(&mut self) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => {
                let _ = self.parse_string()?;
                Ok(())
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    let _ = self.parse_string()?;
                    self.expect(b':')?;
                    self.skip_value()?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err("expected ',' or '}' in JSON object".to_string()),
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_value()?;
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err("expected ',' or ']' in JSON array".to_string()),
                    }
                }
            }
            Some(b't') => self.skip_literal(b"true"),
            Some(b'f') => self.skip_literal(b"false"),
            Some(b'n') => self.skip_literal(b"null"),
            Some(b'-' | b'0'..=b'9') => self.skip_number(),
            Some(b) => Err(format!("unexpected JSON token '{}'", b as char)),
            None => Err("unexpected EOF in JSON value".to_string()),
        }
    }

    fn parse_top_object(&mut self) -> Result<DiagJsonFields, String> {
        self.expect(b'{')?;
        self.skip_ws();
        let mut fields = DiagJsonFields::default();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            self.skip_ws();
            if self.pos != self.bytes.len() {
                return Err("trailing characters after JSON object".to_string());
            }
            return Ok(fields);
        }
        loop {
            let key = self.parse_string()?;
            self.expect(b':')?;
            self.skip_ws();
            match key.as_str() {
                "kind" | "code" | "severity" if self.peek() == Some(b'"') => {
                    let val = self.parse_string()?;
                    match key.as_str() {
                        "kind" => fields.kind = Some(val),
                        "code" => fields.code = Some(val),
                        "severity" => fields.severity = Some(val),
                        _ => {}
                    }
                }
                _ => self.skip_value()?,
            }
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    break;
                }
                _ => return Err("expected ',' or '}' in JSON object".to_string()),
            }
        }
        self.skip_ws();
        if self.pos != self.bytes.len() {
            return Err("trailing characters after JSON object".to_string());
        }
        Ok(fields)
    }
}

fn parse_diag_json_line(line: &str) -> Result<DiagJsonFields, String> {
    JsonCursor::new(line).parse_top_object()
}

/// Parses `--diagnostics json` stderr output into error codes, refusal, and non-JSON lines.
pub fn parse_stage1_stderr(stderr: &str) -> ParsedStderr {
    let lines: Vec<&str> =
        stderr.lines().map(|l| l.trim_end_matches('\r')).filter(|l| !l.is_empty()).collect();
    let refusal = lines.last().and_then(|last| parse_refusal_line(last));
    let body_len = if refusal.is_some() { lines.len().saturating_sub(1) } else { lines.len() };
    let mut codes = BTreeSet::new();
    let mut other_lines = Vec::new();
    let mut json_errors = Vec::new();
    for &line in &lines[..body_len] {
        if line.starts_with('{') {
            match parse_diag_json_line(line) {
                Ok(obj) => match obj.kind.as_deref() {
                    Some("diagnostic") => {
                        let Some(sev) = obj.severity.as_deref() else {
                            json_errors.push(format!("missing severity: {line}"));
                            continue;
                        };
                        let Some(code) = obj.code.as_deref() else {
                            json_errors.push(format!("missing code: {line}"));
                            continue;
                        };
                        if !is_diag_code(code) {
                            json_errors.push(format!("invalid code {code:?}: {line}"));
                            continue;
                        }
                        if sev == "error" {
                            codes.insert(code.to_string());
                        }
                    }
                    Some(_) => {}
                    None => json_errors.push(format!("missing kind: {line}")),
                },
                Err(e) => json_errors.push(format!("{e}: {line}")),
            }
        } else {
            other_lines.push(line.to_string());
        }
    }
    ParsedStderr { error_codes: codes.into_iter().collect(), refusal, other_lines, json_errors }
}

pub fn tail_lines(text: &str, max_lines: usize) -> String {
    let tail: Vec<&str> = text.lines().rev().take(max_lines).collect();
    tail.into_iter().rev().collect::<Vec<_>>().join("\n")
}

/// Compares `stage0` and `stage1` build verdicts and emitted `EXXXX` error codes.
pub fn compare_verdicts(s0: &Stage0Verdict, s1: &Stage1Build, strict_refusals: bool) -> VerdictDiff {
    if s1.signaled || s1.exit == 3 {
        return VerdictDiff::Ice {
            detail: format!("stage1 exited {} (ICE/signal)\n{}", s1.exit, tail_lines(&s1.stderr, 12)),
        };
    }
    if !s1.parsed.json_errors.is_empty() {
        return VerdictDiff::Ice {
            detail: format!("stage1 emitted invalid diagnostic JSON: {}", s1.parsed.json_errors[0]),
        };
    }
    if s1.exit == 2 {
        if let Some(refusal) = &s1.parsed.refusal {
            let unexpected: Vec<&str> = match s0 {
                Stage0Verdict::Accepted => s1.parsed.error_codes.iter().map(String::as_str).collect(),
                Stage0Verdict::Rejected { codes } => {
                    s1.parsed.error_codes.iter().filter(|c| !codes.contains(c)).map(String::as_str).collect()
                }
                Stage0Verdict::Unsupported | Stage0Verdict::Failed => Vec::new(),
            };
            if !unexpected.is_empty() {
                return VerdictDiff::Mismatch {
                    detail: format!(
                        "stage1 emitted unexpected error code(s) {:?} before refusing at `{}`: {}",
                        unexpected, refusal.stage, refusal.reason
                    ),
                };
            }
            if strict_refusals {
                return VerdictDiff::StrictRefusal {
                    stage: refusal.stage.clone(),
                    reason: refusal.reason.clone(),
                };
            }
            return VerdictDiff::Refused { stage: refusal.stage.clone(), reason: refusal.reason.clone() };
        }
        let note = if s1.parsed.other_lines.is_empty() {
            tail_lines(&s1.stderr, 12)
        } else {
            s1.parsed.other_lines.join("\n")
        };
        return VerdictDiff::Mismatch {
            detail: format!("stage1 exited 2 without documented refusal\n{note}"),
        };
    }
    match s0 {
        Stage0Verdict::Accepted => {
            if s1.exit == 0 && s1.parsed.error_codes.is_empty() {
                VerdictDiff::AgreedAccepted
            } else {
                VerdictDiff::Mismatch {
                    detail: format!(
                        "stage0 accepted, stage1 exited {} with codes {:?}\n{}",
                        s1.exit,
                        s1.parsed.error_codes,
                        tail_lines(&s1.stderr, 12)
                    ),
                }
            }
        }
        Stage0Verdict::Rejected { codes } => {
            let s0_norm = normalize_codes(codes.iter().map(String::as_str));
            if s1.exit == 1 && s1.parsed.error_codes == s0_norm && !s1.parsed.error_codes.is_empty() {
                VerdictDiff::AgreedRejected { codes: s0_norm }
            } else if s1.exit == 0 {
                VerdictDiff::Mismatch {
                    detail: format!("stage0 rejected with {:?}, stage1 accepted (exit 0)", s0_norm),
                }
            } else {
                VerdictDiff::Mismatch {
                    detail: format!(
                        "stage0 rejected with {:?}, stage1 exited {} with codes {:?}\n{}",
                        s0_norm,
                        s1.exit,
                        s1.parsed.error_codes,
                        tail_lines(&s1.stderr, 12)
                    ),
                }
            }
        }
        Stage0Verdict::Unsupported | Stage0Verdict::Failed => VerdictDiff::Stage0Skipped,
    }
}

pub fn format_run_outcome(r: &RunOutcome) -> String {
    format!(
        "exit {} stdout {:?} stderr {:?}",
        r.exit,
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    )
}

/// Compares `stage0` and `stage1` native run outcomes (`exit` and `stdout`).
pub fn compare_run_outputs(leg: &str, s0: &RunOutcome, s1: &RunOutcome) -> Result<(), String> {
    if s0.exit == s1.exit && s0.stdout == s1.stdout {
        return Ok(());
    }
    Err(format!("{leg}: stage0 ({}) / stage1 ({})", format_run_outcome(s0), format_run_outcome(s1)))
}

pub fn encode_oneline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            _ => out.push(ch),
        }
    }
    out
}

pub fn decode_oneline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn read_pipe(pipe: Option<impl Read>) -> Vec<u8> {
    let Some(mut pipe) = pipe else {
        return Vec::new();
    };
    let mut buf = Vec::new();
    let _ = pipe.read_to_end(&mut buf);
    buf
}

fn exit_code_of(status: std::process::ExitStatus) -> (i32, bool) {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            return (128 + sig, true);
        }
    }
    (status.code().unwrap_or(1), false)
}

/// Tracks remaining time across a multi-step `stage1` differential run.
#[derive(Clone, Copy, Debug)]
pub struct StepBudget {
    end: Option<Instant>,
    per_step: Duration,
    total: Duration,
}

impl StepBudget {
    pub fn new(per_step: Duration, steps: u32) -> Self {
        let total = per_step.saturating_mul(steps);
        Self { end: Instant::now().checked_add(total), per_step, total }
    }

    pub fn total(&self) -> Duration {
        self.total
    }

    pub fn next_step(&self) -> Option<Duration> {
        let Some(end) = self.end else {
            return Some(self.per_step);
        };
        let rem = end.saturating_duration_since(Instant::now());
        if rem.is_zero() { None } else { Some(self.per_step.min(rem)) }
    }
}

/// Computes the parent `--exec` child timeout from the per-step `--timeout` budget.
/// Reserves one budget for `stage0`, one per `stage1` build/run leg (2 for debug, 4 with
/// `--release`), and a small grace margin so a child-side `stage1` timeout fires and reports
/// `s1-ice` or `s1-output` before the parent kills `--exec` as `hang`.
pub fn parent_exec_timeout(per_step: Duration, has_stage1: bool, release: bool) -> Duration {
    if !has_stage1 {
        return per_step;
    }
    let s1_steps = if release { 4 } else { 2 };
    let grace = (per_step / 4).clamp(Duration::from_secs(2), Duration::from_secs(15));
    per_step.saturating_mul(1 + s1_steps).saturating_add(grace)
}

/// Runs `cmd` with piped stdio, draining both streams to prevent deadlocks and killing on `timeout`.
pub fn run_cmd_with_timeout(cmd: &mut Command, timeout: Duration) -> std::io::Result<CmdOutput> {
    let mut child = cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let t0 = Instant::now();
    std::thread::scope(|s| {
        let out_t = s.spawn(move || read_pipe(stdout_pipe));
        let err_t = s.spawn(move || read_pipe(stderr_pipe));
        let mut timed_out = false;
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) if t0.elapsed() >= timeout => {
                    timed_out = true;
                    let _ = child.kill();
                    break child.wait()?;
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(5)),
                Err(e) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(e);
                }
            }
        };
        let stdout = out_t.join().unwrap_or_default();
        let stderr = err_t.join().unwrap_or_default();
        let (exit, signaled) = exit_code_of(status);
        Ok(CmdOutput { exit, signaled, timed_out, stdout, stderr })
    })
}

/// Runs `stage1 build` on `file` and parses its `--diagnostics json` output.
pub fn run_stage1_build(
    stage1: &Path,
    repo: &Path,
    file: &Path,
    out_bin: &Path,
    target: &str,
    release: bool,
    timeout: Duration,
) -> Result<Stage1Build, String> {
    if timeout.is_zero() {
        return Err("stage1 timed out after 0 s".to_string());
    }
    let mut cmd = Command::new(stage1);
    cmd.arg("build")
        .arg(file)
        .arg("--target")
        .arg(target)
        .arg("-o")
        .arg(out_bin)
        .arg("--diagnostics")
        .arg("json");
    if release {
        cmd.arg("--release");
    }
    if std::env::var_os("STAVE_STD_DIR").is_none_or(|v| v.is_empty()) {
        cmd.env("STAVE_STD_DIR", repo);
    }
    let out =
        run_cmd_with_timeout(&mut cmd, timeout).map_err(|e| format!("spawn {}: {e}", stage1.display()))?;
    if out.timed_out {
        return Err(format!("stage1 timed out after {} s", timeout.as_secs()));
    }
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let parsed = parse_stage1_stderr(&stderr);
    Ok(Stage1Build { exit: out.exit, signaled: out.signaled, stderr, parsed })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diag_line(code: &str, severity: &str, extra: &str) -> String {
        format!(
            r#"{{"kind":"diagnostic","code":"{code}","severity":"{severity}","message":"msg","case":""{extra}}}"#
        )
    }

    #[test]
    fn parses_json_diagnostics_and_filters_to_errors() {
        let stderr = [
            diag_line("E0501", "error", ""),
            diag_line("E0201", "warning", ""),
            diag_line("E0413", "error", r#","related":[{"span":{"file":"a.stv","line":1,"col":1,"len":1,"offset":0},"label":"{\"code\":\"E9999\",\"severity\":\"error\"}"}],"fix":{"description":"fix \"quote\" \\ here\nnext","applicability":"placeholder","edits":[]}"#),
            diag_line("E0501", "error", ""),
            r#"{"kind":"timings","stages":[{"stage":"lex","ms":1.2,"items":10}]}"#.to_string(),
        ]
        .join("\n");
        let parsed = parse_stage1_stderr(&stderr);
        assert_eq!(parsed.error_codes, vec!["E0413", "E0501"]);
        assert!(parsed.refusal.is_none());
        assert!(parsed.other_lines.is_empty());
        assert!(parsed.json_errors.is_empty(), "{:?}", parsed.json_errors);
    }

    #[test]
    fn parses_unicode_escapes_and_surrogates_in_json() {
        let line = r#"{"kind":"diagnostic","code":"E0001","severity":"error","message":"bad \u001b \uD83D\uDE00","case":""}"#;
        let parsed = parse_stage1_stderr(line);
        assert_eq!(parsed.error_codes, vec!["E0001"]);
        assert!(parsed.json_errors.is_empty(), "{:?}", parsed.json_errors);
    }

    #[test]
    fn records_malformed_json_lines() {
        let stderr = "{\"kind\":\"diagnostic\",\"code\":\"bad\"}\n{\"broken\":\n";
        let parsed = parse_stage1_stderr(stderr);
        assert_eq!(parsed.json_errors.len(), 2, "{:?}", parsed.json_errors);
    }

    #[test]
    fn detects_documented_refusal_stages_on_last_line_only() {
        for stage in REFUSAL_STAGES {
            let line = format!("stage1: `{stage}` is not implemented yet for this program: reason here");
            assert_eq!(
                parse_refusal_line(&line),
                Some(Stage1Refusal { stage: (*stage).to_string(), reason: "reason here".to_string() })
            );
        }
        assert!(parse_refusal_line("stage1: `mono` is not implemented yet for this program: x").is_none());
        assert!(parse_refusal_line("stage1: `` is not implemented yet for this program: x").is_none());
        assert!(parse_refusal_line("stave: `lower` is not implemented yet for this program: x").is_none());

        let trailing_other =
            "stage1: `mir` is not implemented yet for this program: a\nstage1: other message\n";
        let parsed = parse_stage1_stderr(trailing_other);
        assert!(parsed.refusal.is_none());
        assert_eq!(parsed.other_lines.len(), 2);

        let diags_then_refusal = format!(
            "{}\nstage1: `inherited` is not implemented yet for this program: call check\r\n",
            diag_line("E0501", "error", "")
        );
        let parsed = parse_stage1_stderr(&diags_then_refusal);
        assert_eq!(parsed.error_codes, vec!["E0501"]);
        assert_eq!(
            parsed.refusal,
            Some(Stage1Refusal { stage: "inherited".to_string(), reason: "call check".to_string() })
        );
        assert!(parsed.other_lines.is_empty());
    }

    #[test]
    fn compares_verdicts_across_accept_reject_refusal_and_ice() {
        let s1_ok =
            Stage1Build { exit: 0, signaled: false, stderr: String::new(), parsed: parse_stage1_stderr("") };
        assert_eq!(compare_verdicts(&Stage0Verdict::Accepted, &s1_ok, false), VerdictDiff::AgreedAccepted);

        let rej_s0 = Stage0Verdict::Rejected { codes: vec!["E0413".into(), "E0501".into()] };
        assert!(matches!(compare_verdicts(&rej_s0, &s1_ok, false), VerdictDiff::Mismatch { .. }));

        let s1_rej_same = {
            let err = format!("{}\n{}\n", diag_line("E0501", "error", ""), diag_line("E0413", "error", ""));
            Stage1Build { exit: 1, signaled: false, parsed: parse_stage1_stderr(&err), stderr: err }
        };
        assert_eq!(
            compare_verdicts(&rej_s0, &s1_rej_same, false),
            VerdictDiff::AgreedRejected { codes: vec!["E0413".into(), "E0501".into()] }
        );
        let acc_vs_rej = compare_verdicts(&Stage0Verdict::Accepted, &s1_rej_same, false);
        assert!(matches!(acc_vs_rej, VerdictDiff::Mismatch { .. }));

        let s1_rej_diff = {
            let err = diag_line("E0502", "error", "");
            Stage1Build { exit: 1, signaled: false, parsed: parse_stage1_stderr(&err), stderr: err }
        };
        assert!(matches!(compare_verdicts(&rej_s0, &s1_rej_diff, false), VerdictDiff::Mismatch { .. }));

        let s1_refused = {
            let err = "stage1: `typeck` is not implemented yet for this program: body error\n".to_string();
            Stage1Build { exit: 2, signaled: false, parsed: parse_stage1_stderr(&err), stderr: err }
        };
        assert_eq!(
            compare_verdicts(&Stage0Verdict::Accepted, &s1_refused, false),
            VerdictDiff::Refused { stage: "typeck".into(), reason: "body error".into() }
        );
        assert_eq!(
            compare_verdicts(&Stage0Verdict::Accepted, &s1_refused, true),
            VerdictDiff::StrictRefusal { stage: "typeck".into(), reason: "body error".into() }
        );

        let s1_refused_after_matching_err = {
            let err = format!(
                "{}\nstage1: `lower` is not implemented yet for this program: unlowered\n",
                diag_line("E0501", "error", "")
            );
            Stage1Build { exit: 2, signaled: false, parsed: parse_stage1_stderr(&err), stderr: err }
        };
        assert!(matches!(
            compare_verdicts(&rej_s0, &s1_refused_after_matching_err, false),
            VerdictDiff::Refused { .. }
        ));
        assert!(matches!(
            compare_verdicts(&Stage0Verdict::Accepted, &s1_refused_after_matching_err, false),
            VerdictDiff::Mismatch { .. }
        ));

        let s1_bad_exit2 = Stage1Build {
            exit: 2,
            signaled: false,
            stderr: "stage1: unknown flag\n".into(),
            parsed: parse_stage1_stderr("stage1: unknown flag\n"),
        };
        let bad_exit2 = compare_verdicts(&Stage0Verdict::Accepted, &s1_bad_exit2, false);
        assert!(matches!(bad_exit2, VerdictDiff::Mismatch { .. }));

        let s1_ice = Stage1Build {
            exit: 3,
            signaled: false,
            stderr: "stage1: internal compiler error: panic\n".into(),
            parsed: parse_stage1_stderr("stage1: internal compiler error: panic\n"),
        };
        let acc_vs_ice = compare_verdicts(&Stage0Verdict::Accepted, &s1_ice, false);
        assert!(matches!(acc_vs_ice, VerdictDiff::Ice { .. }));
        assert!(matches!(
            compare_verdicts(&Stage0Verdict::Unsupported, &s1_ice, false),
            VerdictDiff::Ice { .. }
        ));
        assert_eq!(compare_verdicts(&Stage0Verdict::Unsupported, &s1_ok, false), VerdictDiff::Stage0Skipped);
    }

    #[test]
    fn compares_run_outputs_on_exit_and_stdout() {
        let a = RunOutcome { exit: 0, stdout: b"hello\n".to_vec(), stderr: Vec::new() };
        let b = RunOutcome { exit: 0, stdout: b"hello\n".to_vec(), stderr: b"ignored".to_vec() };
        assert_eq!(compare_run_outputs("debug", &a, &b), Ok(()));

        let diff_exit = RunOutcome { exit: 1, stdout: b"hello\n".to_vec(), stderr: Vec::new() };
        let err = compare_run_outputs("debug", &a, &diff_exit).unwrap_err();
        assert!(err.contains("debug: stage0 (exit 0") && err.contains("stage1 (exit 1"), "{err}");

        let diff_out = RunOutcome { exit: 0, stdout: b"world\n".to_vec(), stderr: Vec::new() };
        let err = compare_run_outputs("release", &a, &diff_out).unwrap_err();
        assert!(err.contains("release:") && err.contains("hello") && err.contains("world"), "{err}");
    }

    #[test]
    fn roundtrips_oneline_encoding() {
        for s in ["", "plain", "line1\nline2\r\nback\\slash", "a\\nb"] {
            assert_eq!(decode_oneline(&encode_oneline(s)), s);
        }
    }

    #[test]
    fn step_budget_and_parent_exec_timeout_scale_with_legs() {
        assert_eq!(parent_exec_timeout(Duration::from_secs(60), false, true), Duration::from_secs(60));
        let dbg = parent_exec_timeout(Duration::from_secs(60), true, false);
        let rel = parent_exec_timeout(Duration::from_secs(60), true, true);
        assert!(dbg > Duration::from_secs(180), "debug exec timeout: {dbg:?}");
        assert!(rel > Duration::from_secs(300), "release exec timeout: {rel:?}");

        let zero = StepBudget::new(Duration::ZERO, 2);
        assert_eq!(zero.next_step(), None);

        let b = StepBudget::new(Duration::from_secs(10), 2);
        assert_eq!(b.total(), Duration::from_secs(20));
        assert!(b.next_step().is_some_and(|d| d <= Duration::from_secs(10)));

        let err = run_stage1_build(
            Path::new("nonexistent-stage1"),
            Path::new("."),
            Path::new("a.stv"),
            Path::new("a.bin"),
            "x86_64-linux",
            false,
            Duration::ZERO,
        )
        .unwrap_err();
        assert!(err.contains("timed out"), "{err}");
    }
}
