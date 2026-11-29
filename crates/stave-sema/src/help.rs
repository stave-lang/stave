//! What the advisory `help` line of a body diagnostic shows (`help` in diagnostics.toml): the
//! declaration of the fn or method whose signature decides the type in question. It is advice:
//! no check reads it.

use stave_syntax::{NodeKind, Term};

use crate::Program;
use crate::ids::DeclId;
use crate::typeck::Ck;
use crate::types::{Interner, TypeKind};

/// The values of the `callee` and `signature` holes.
pub(crate) struct Signature {
    callee: String,
    signature: String,
}

impl Signature {
    pub(crate) fn holes(&self) -> [(&str, &str); 2] {
        [("callee", self.callee.as_str()), ("signature", self.signature.as_str())]
    }
}

impl Ck<'_> {
    /// Records the declared callee of the call whose `(` is at `paren`.
    pub(crate) fn called(&mut self, paren: u32, callee: DeclId) {
        self.call_results.insert(self.icx.close(paren), callee);
    }

    /// The declared fn or method of the call whose closing `)` is at `close`.
    pub(crate) fn call_ending_at(&self, close: u32) -> Option<DeclId> {
        self.call_results.get(&close).copied()
    }

    /// The declared fn or method whose call is the whole of expression `n`, parentheses and
    /// `unsafe(..)` around it aside.
    pub(crate) fn call_of_expr(&self, n: u32) -> Option<DeclId> {
        let icx = &self.icx;
        let mut n = n;
        loop {
            let a = icx.a(n);
            n = match icx.kind(n)? {
                NodeKind::Postfix => return self.call_ending_at(icx.end_tok(n)),
                // `(e)`, not the tuple `(e,)`
                NodeKind::Primary
                    if icx.is(a, Term::LParen) && !icx.is(icx.close(a).saturating_sub(1), Term::Comma) =>
                {
                    icx.only_child(n)?
                }
                NodeKind::Unary if icx.is(a, Term::KwUnsafe) => icx.last_child(n)?,
                _ => return None,
            };
        }
    }

    /// The `help` holes naming fn or method `callee` and its declaration.
    pub(crate) fn signature_help(&self, callee: Option<DeclId>) -> Option<Signature> {
        let d = callee?;
        let signature = signature_text(self.prog, d)?;
        let decl = self.prog.decl(d)?;
        let name = self.prog.strings.get(decl.name);
        // an impl has no name: its method is named after the self type
        let callee = match self.sigs.impl_def(decl.parent).map(|i| self.tys.kind(i.self_ty)) {
            Some(TypeKind::Adt { def, .. }) => format!("{}.{name}", self.prog.decl_path(*def)),
            Some(_) => name.to_string(),
            None => self.prog.decl_path(d),
        };
        Some(Signature { callee, signature })
    }
}

/// A declaration is cut (and ends in ` ..`) past this many bytes: any number of diagnostics may
/// show the same one.
const MAX_SIGNATURE: usize = 400;

/// The signature of fn or method `d` as written, on one line: the tokens of its syntax up to the
/// body or the closing `;` (a `dispatch fn`: up to the `{` of its arms). Line breaks and comments
/// between two tokens read as one space, none after an opening or before a closing bracket.
fn signature_text(prog: &Program, d: DeclId) -> Option<String> {
    let decl = prog.decl(d)?;
    let file = prog.file(prog.item(decl.item)?.file)?;
    let ast = prog.item_ast(decl.item);
    let first = ast.get(decl.node)?.a as usize;
    let body = ast.child(decl.node, NodeKind::Block).and_then(|b| ast.get(b)).map(|b| b.a as usize);
    let arms = ast.kind(decl.node) == Some(NodeKind::DispatchDecl);
    let tokens = &file.parsed.tokens;
    let mut out = String::new();
    let mut depth = 0usize;
    let mut end = 0usize;
    for i in first..body.unwrap_or(tokens.len()) {
        let Some(t) = tokens.get(i) else { break };
        let is = |term: Term| t.kind == term as u8;
        // a `;` inside brackets is an array type's
        if depth == 0 && (is(Term::Semi) || arms && is(Term::LBrace)) {
            break;
        }
        if out.len() >= MAX_SIGNATURE {
            out.push_str(" ..");
            break;
        }
        if is(Term::LParen) || is(Term::LBracket) || is(Term::LBrace) || is(Term::DotLBrace) {
            depth += 1;
        } else if is(Term::RParen) || is(Term::RBracket) || is(Term::RBrace) {
            depth = depth.saturating_sub(1);
        }
        let text = std::str::from_utf8(stave_syntax::token_text(&file.bytes, tokens, i)).ok()?;
        let start = t.start as usize;
        if !out.is_empty() && start > end && !out.ends_with(['(', '[']) && !matches!(text, ")" | "]" | ",") {
            out.push(' ');
        }
        out.push_str(text);
        end = start + text.len();
    }
    (!out.is_empty()).then_some(out)
}
