//! Minimal Stave lexer and table-driven LL(1) PDA over the language grammar (`ll1gen`). Shared
//! by the gen-corpus and touch-fn tests.

#![allow(dead_code)]

use ll1gen::{Config, Sym, Tables};
use std::path::Path;
use std::sync::OnceLock;

struct Pda {
    tables: Tables,
    split_first: Vec<i16>,
    split_rest: Vec<i16>,
    ident: u16,
    int_lit: u16,
    float_lit: u16,
    str_lit: u16,
    char_lit: u16,
    fmt_lit: u16,
    eof: u16,
}

fn tables() -> &'static Pda {
    static PDA: OnceLock<Pda> = OnceLock::new();
    PDA.get_or_init(|| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("contracts/grammar.ebnf").is_file())
            .expect("repository root with contracts/grammar.ebnf");
        let src = std::fs::read_to_string(root.join("contracts/grammar.ebnf")).expect("read grammar");
        let t = ll1gen::build_tables(&src, &Config::contract()).expect("build language tables");
        let mut split_first = vec![-1i16; t.nterm()];
        let mut split_rest = vec![-1i16; t.nterm()];
        for &(tok, first, rest) in &t.split {
            split_first[tok as usize] = first as i16;
            split_rest[tok as usize] = rest as i16;
        }
        let id = |name: &str| t.term_id(name).unwrap_or_else(|| panic!("no terminal {name:?}"));
        Pda {
            ident: id("Ident"),
            int_lit: id("IntLit"),
            float_lit: id("FloatLit"),
            str_lit: id("StrLit"),
            char_lit: id("CharLit"),
            fmt_lit: id("FmtLit"),
            eof: id("EOF"),
            split_first,
            split_rest,
            tables: t,
        }
    })
}

fn term(text: &str) -> u16 {
    tables().tables.term_id(text).unwrap_or_else(|| panic!("no terminal {text:?}"))
}

pub fn is_idstart(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b >= 0x80
}

pub fn is_idcont(b: u8) -> bool {
    is_idstart(b) || b.is_ascii_digit()
}

/// Minimal Stave lexer producing terminal ids over the language grammar tables.
pub fn lex(src: &str) -> Result<Vec<u16>, String> {
    let pda = tables();
    let b = src.as_bytes();
    let n = b.len();
    let at = |j: usize| b.get(j).copied().unwrap_or(0);
    let mut ops: Vec<(&str, u16)> = pda
        .tables
        .terms
        .iter()
        .enumerate()
        .filter(|&(i, t)| !pda.tables.term_is_class[i] && !t.bytes().all(is_idcont))
        .map(|(i, t)| (t.as_str(), i as u16))
        .collect();
    ops.sort_by_key(|&(t, _)| std::cmp::Reverse(t.len()));
    let mut out: Vec<u16> = Vec::new();
    let mut i = 0;
    let skip_quoted = |mut j: usize, q: u8| -> Result<usize, String> {
        while j < n && b[j] != q && b[j] != b'\n' {
            j += if b[j] == b'\\' { 2 } else { 1 };
        }
        if j < n && b[j] == q { Ok(j + 1) } else { Err(format!("unterminated literal at {j}")) }
    };
    let dot = term(".");
    while i < n {
        let c = b[i];
        let prev_dot = out.last() == Some(&dot);
        if c.is_ascii_whitespace() {
            i += 1;
        } else if c == b'/' && at(i + 1) == b'/' {
            while i < n && b[i] != b'\n' {
                i += 1;
            }
        } else if c == b'f' && at(i + 1) == b'"' {
            i = skip_quoted(i + 2, b'"')?;
            out.push(pda.fmt_lit);
        } else if is_idstart(c) {
            let s = i;
            while i < n && is_idcont(b[i]) {
                i += 1;
            }
            let word = &src[s..i];
            if word == "as" && matches!(at(i), b'%' | b'|' | b'?' | b'~') {
                out.push(term(&src[s..i + 1]));
                i += 1;
            } else if let Some(k) = pda.tables.term_id(word) {
                out.push(if pda.tables.term_is_class[k as usize] { pda.ident } else { k });
            } else {
                out.push(pda.ident);
            }
        } else if c.is_ascii_digit() {
            let mut float = false;
            if prev_dot {
                while at(i).is_ascii_digit() {
                    i += 1;
                }
            } else if c == b'0' && matches!(at(i + 1), b'x' | b'b' | b'o') {
                i += 2;
                while is_idcont(at(i)) {
                    i += 1;
                }
            } else {
                while at(i).is_ascii_digit() || at(i) == b'_' {
                    i += 1;
                }
                if at(i) == b'.' && at(i + 1).is_ascii_digit() {
                    float = true;
                    i += 1;
                    while at(i).is_ascii_digit() || at(i) == b'_' {
                        i += 1;
                    }
                }
                if matches!(at(i), b'e' | b'E') {
                    let d = if matches!(at(i + 1), b'+' | b'-') { 2 } else { 1 };
                    if at(i + d).is_ascii_digit() {
                        float = true;
                        i += d;
                        while at(i).is_ascii_digit() || at(i) == b'_' {
                            i += 1;
                        }
                    }
                }
                while i < n && is_idcont(b[i]) {
                    i += 1;
                }
            }
            out.push(if float { pda.float_lit } else { pda.int_lit });
        } else if c == b'"' {
            i = skip_quoted(i + 1, b'"')?;
            out.push(pda.str_lit);
        } else if c == b'\'' {
            i = skip_quoted(i + 1, b'\'')?;
            out.push(pda.char_lit);
        } else if let Some(&(t, id)) = ops.iter().find(|(t, _)| b[i..].starts_with(t.as_bytes())) {
            out.push(id);
            i += t.len();
        } else {
            return Err(format!("unexpected byte {c:#x} at {i}"));
        }
    }
    Ok(out)
}

/// Table-driven PDA over the generated tables (split actions included).
pub fn parse(src: &str) -> Result<(), String> {
    let pda = tables();
    let mut toks = lex(src)?;
    toks.push(pda.eof);
    let mut stack = vec![Sym::N(0)];
    let mut i = 0;
    let name = |t: u16| pda.tables.terms[t as usize].as_str();
    while let Some(top) = stack.pop() {
        let tok = *toks.get(i).ok_or("input ended before the stack")?;
        let first = pda.split_first[tok as usize];
        match top {
            Sym::T(expected) => {
                if expected == tok {
                    i += 1;
                } else if first >= 0 && expected == first as u16 {
                    toks[i] = pda.split_rest[tok as usize] as u16;
                } else {
                    return Err(format!("token {i}: expected {:?}, got {:?}", name(expected), name(tok)));
                }
            }
            Sym::N(nt) => {
                let mut p = pda.tables.action(nt, tok);
                if p < 0 && first >= 0 {
                    p = pda.tables.action(nt, first as u16);
                }
                if p < 0 {
                    return Err(format!(
                        "token {i}: {} cannot start with {:?}",
                        pda.tables.nts[nt as usize].name,
                        name(tok)
                    ));
                }
                stack.extend(pda.tables.prods[p as usize].rhs.iter().rev().copied());
            }
        }
    }
    if i != toks.len() {
        return Err(format!("trailing tokens at {i}"));
    }
    Ok(())
}

/// Error position as `line: text` for a failed parse (re-lexes line by line).
pub fn locate(src: &str, err: &str) -> String {
    let tok: usize = err
        .strip_prefix("token ")
        .and_then(|r| r.split(':').next())
        .and_then(|n| n.parse().ok())
        .unwrap_or(0);
    let mut count = 0;
    for (ln, line) in src.lines().enumerate() {
        let n = lex(line).map(|t| t.len()).unwrap_or(0);
        if count + n > tok {
            return format!("line {}: {line}", ln + 1);
        }
        count += n;
    }
    String::from("?")
}
