//! `dispatch fn` arms:
//! - E0708: an arm feature name no target owns ([`arm_names`], with the signatures);
//! - E0705: an arm target that is not a fn with a body (case `dispatch`: a `dispatch fn`; name
//!   its arms instead), or whose type is not the dispatch's signature with needs = the
//!   dispatch's needs plus the arm's features (the `_` arm: plus nothing);
//! - E0706 case `extra-needs`: a `_` target needing a feature neither the dispatch nor the target baseline has;
//! - E0718: an arm never picked, because its features (implied ones counted) include those of
//!   an earlier arm, which every CPU that has them picks first. Checked on every target, dropped
//!   arms included, so the program is valid or not independent of the arch.
//!
//! A dispatch missing its final `_` arm does not parse. Arms whose features (with the
//! dispatch's) the target's arch does not own are dropped from the build unchecked, and so is a
//! dispatch that needs such features itself.
//!
//! [`plan`] gives the arm chain lowering builds a dispatch body from (crate::lower_stmt).

use stave_diag::{Diagnostic, Span};
use stave_syntax::NodeKind;
use stave_target::FeatureSet;

use crate::Program;
use crate::decls::{DeclFlags, DeclKind};
use crate::diag::mk;
use crate::ids::DeclId;
use crate::itemcx::{Brackets, ItemCx};
use crate::mono::InstKey;
use crate::resolve::Res;
use crate::sigs::{FnSig, NameCx, Sigs};
use crate::typeck::Typeck;
use crate::types::{self, Interner, TypeKind, TypeTable};

/// One arm of a dispatch: its features (closed; `None` for `_`), its target's `Name` node, its
/// node, and whether a feature name is unknown (E0708).
struct Arm {
    features: Option<FeatureSet>,
    name: u32,
    node: u32,
    unknown: bool,
}

/// E0708 for every feature name of a dispatch arm that no target owns. A fact of the written
/// signature, like the names in `needs`: reported with the signatures, so also past the type
/// budget, where [`check_dispatches`] does not run.
pub(crate) fn arm_names(prog: &Program, brackets: &[Brackets]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for d in &prog.decls {
        if d.kind != DeclKind::Fn || !d.flags.has(DeclFlags::DISPATCH) || d.node == u32::MAX {
            continue;
        }
        let Some(icx) = brackets.get(d.item.idx()).and_then(|b| ItemCx::new(prog, d.item, b)) else {
            continue;
        };
        for c in icx.kids_vec(d.node) {
            if icx.kind(c) != Some(NodeKind::DispArm) {
                continue;
            }
            for x in icx.kids_vec(c) {
                if icx.kind(x) != Some(NodeKind::Feature) {
                    continue;
                }
                let t = icx.a(x);
                let s = icx.tok_str(t);
                if FeatureSet::of_name(s).is_none() {
                    out.extend(mk("E0708", None, &[("name", s)], icx.tok_span(t), &[]));
                }
            }
        }
    }
    out
}

pub(crate) fn check_dispatches(
    prog: &Program,
    sigs: &Sigs,
    tys: &mut TypeTable,
    brackets: &[Brackets],
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let arch = prog.target.arch();
    for (k, d) in prog.decls.iter().enumerate() {
        if d.kind != DeclKind::Fn || !d.flags.has(DeclFlags::DISPATCH) || d.node == u32::MAX {
            continue;
        }
        let Some(sig) = sigs.fn_sig(DeclId(k as u32)) else { continue };
        let Some(icx) = brackets.get(d.item.idx()).and_then(|b| ItemCx::new(prog, d.item, b)) else {
            continue;
        };
        let arms = arms_of(&icx, d.node);
        let own = FeatureSet::from_bits(sig.features).unwrap_or_default();
        shadowed(&icx, own, &arms, &mut out);
        if !own.is_owned_by(arch) {
            continue;
        }
        for arm in &arms {
            let want = match arm.features {
                Some(f) => own.union(f),
                None => own,
            };
            if !want.is_owned_by(arch) {
                continue;
            }
            check_arm(prog, sigs, tys, &icx, sig, d.name_span, arm, want, &mut out);
        }
    }
    out
}

/// The arms of dispatch node `n` in order (the `_` arm last), each marked if a feature name is
/// unknown ([`arm_names`] reports it).
fn arms_of(icx: &ItemCx<'_>, n: u32) -> Vec<Arm> {
    let mut arms = Vec::new();
    for c in icx.kids_vec(n) {
        match icx.kind(c) {
            Some(NodeKind::DispArm) => {
                let mut fs = FeatureSet::EMPTY;
                let mut name = None;
                let mut unknown = false;
                for x in icx.kids_vec(c) {
                    match icx.kind(x) {
                        Some(NodeKind::Feature) => {
                            let t = icx.a(x);
                            let s = icx.tok_str(t);
                            match FeatureSet::of_name(s) {
                                Some(f) => fs = fs.union(f),
                                None => unknown = true,
                            }
                        }
                        Some(NodeKind::Name) => name = Some(x),
                        _ => {}
                    }
                }
                if let Some(name) = name {
                    arms.push(Arm { features: Some(fs), name, node: c, unknown });
                }
            }
            Some(NodeKind::Name) => arms.push(Arm { features: None, name: c, node: c, unknown: false }),
            _ => {}
        }
    }
    arms
}

/// E0718 for each feature arm whose features (with the dispatch's `own`) include an earlier
/// arm's.
fn shadowed(icx: &ItemCx<'_>, own: FeatureSet, arms: &[Arm], out: &mut Vec<Diagnostic>) {
    let sets: Vec<Option<FeatureSet>> =
        arms.iter().map(|a| if a.unknown { None } else { a.features.map(|f| own.union(f)) }).collect();
    for (j, s) in sets.iter().enumerate() {
        let Some(s) = s else { continue };
        let earlier = sets[..j].iter().position(|e| e.is_some_and(|e| e.is_subset(*s)));
        if let Some(i) = earlier {
            let roles = [("earlier", icx.node_span(arms[i].node))];
            out.extend(mk("E0718", None, &[], icx.node_span(arms[j].node), &roles));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_arm(
    prog: &Program,
    sigs: &Sigs,
    tys: &mut TypeTable,
    icx: &ItemCx<'_>,
    disp: &FnSig,
    disp_span: Span,
    arm: &Arm,
    want: FeatureSet,
    out: &mut Vec<Diagnostic>,
) {
    let at = icx.node_span(arm.name);
    let roles = [("dispatch", disp_span)];
    let expected = fn_type_text(prog, tys, disp, want.bits());
    // An arm target is a fn with a body: the arm chain calls that code. Every other name is
    // rejected here, so [`plan`] finds a resolved chain for every dispatch that checks.
    let t = match icx.uses(arm.name).last().map(|u| u.res) {
        Some(Res::Decl(t)) => t,
        // E0101 / E0103 are reported
        Some(Res::Unresolved) => return,
        _ => {
            let found = icx.node_text(arm.name);
            out.extend(mk("E0705", None, &[("expected", &expected), ("found", found)], at, &roles));
            return;
        }
    };
    let target = prog.decl(t);
    if target.is_some_and(|x| x.kind == DeclKind::Fn && x.flags.has(DeclFlags::DISPATCH)) {
        let found = prog.decl_path(t);
        out.extend(mk("E0705", Some("dispatch"), &[("target", &found)], at, &roles));
        return;
    }
    // A call of the dispatch runs the arm without naming it, as a call through a fn value does:
    // a fn that may not be named as a value is no arm target, but where the dispatch's own
    // signature keeps what the value would lose (its parameter clauses: `same_shape` below).
    if let Some(sig) = sigs.fn_sig(t)
        && let Some(r) =
            crate::fnvalue::refusals(prog, sigs, t, sig).into_iter().find(|r| !r.kept_by_dispatch())
    {
        let path = crate::lower::fn_path(prog, sigs, t);
        out.extend(r.diag(&path, at));
        return;
    }
    // A rule the compiler keys on a callee's path (the capture checks of `thread.par_for`) sees
    // a call of the dispatch, never its arm: no fn it knows by path is an arm target, also one
    // no such rule names, so a rule added for one cannot be skipped through a dispatch.
    if prog.known.of(t).is_some() {
        let found = crate::lower::fn_path(prog, sigs, t);
        out.extend(mk("E0705", Some("known"), &[("target", &found)], at, &roles));
        return;
    }
    let Some(ts) = target.filter(|x| x.has_body()).and_then(|_| sigs.fn_sig(t)) else {
        let found = match sigs.fn_sig(t) {
            Some(s) => fn_type_text(prog, tys, s, s.features),
            None => prog.decl_path(t),
        };
        out.extend(mk("E0705", None, &[("expected", &expected), ("found", &found)], at, &roles));
        return;
    };
    let same_shape = ts.generics.is_empty()
        && ts.params == disp.params
        && ts.ret == disp.ret
        && ts.origins == disp.origins
        && ts.param_origins == disp.param_origins
        && ts.is_unsafe == disp.is_unsafe
        && !ts.variadic;
    let have = FeatureSet::from_bits(ts.features).unwrap_or_default();
    match arm.features {
        Some(_) if same_shape && have == want => {}
        None if same_shape => {
            let allowed = want.union(prog.target.baseline());
            if !have.is_subset(allowed) {
                let extra = types::feature_names(have.bits() & !allowed.bits());
                let f = extra.first().copied().unwrap_or("?");
                out.extend(mk("E0706", Some("extra-needs"), &[("feature", f)], at, &roles[..0]));
            }
        }
        _ => {
            let found = fn_type_text(prog, tys, ts, ts.features);
            out.extend(mk("E0705", None, &[("expected", &expected), ("found", &found)], at, &roles));
        }
    }
}

/// The bit of the runtime feature word that no feature uses: set by `runtime.cpu.init` when
/// dispatch tracing is on (contracts/intrinsics.md "CPU feature detection").
pub(crate) const TRACE_BIT: u64 = 1 << 63;

/// How a reachable `dispatch fn` is lowered on the build target.
///
/// The live arms are those whose features (with the dispatch's own) the target's arch owns. With
/// K = target baseline ∪ the dispatch's needs, the first live arm whose features are ⊆ K always
/// matches when reached: it ends the chain (`last`), and the arms below it are not lowered. The
/// `_` arm has no features, so a chain always ends.
#[derive(Clone, Debug)]
pub(crate) struct Plan {
    /// Arms tested at run time, top-down: (feature mask, target). The mask is the arm's closed
    /// feature set, so `(word & mask) == mask` is a complete test of the closed feature word.
    pub tests: Vec<(u64, InstKey)>,
    pub last: InstKey,
}

impl Plan {
    /// The first live arm: its features and target.
    pub fn first(&self) -> (u64, &InstKey) {
        match self.tests.first() {
            Some((m, k)) => (*m, k),
            None => (0, &self.last),
        }
    }
}

/// The [`Plan`] of dispatch `d` (`None`: `d` is not a dispatch with a resolved `_` arm and live arm
/// targets with checked, non-generic bodies; the type checker rules that out).
pub(crate) fn plan(prog: &Program, tc: &Typeck, icx: &ItemCx<'_>, d: DeclId) -> Option<Plan> {
    let decl = prog.decl(d)?;
    if decl.kind != DeclKind::Fn || !decl.flags.has(DeclFlags::DISPATCH) || decl.node == u32::MAX {
        return None;
    }
    let own = FeatureSet::from_bits(tc.sigs.fn_sig(d)?.features)?;
    let arch = prog.target.arch();
    let known = prog.target.baseline().union(own);
    let mut tests = Vec::new();
    for arm in arms_of(icx, decl.node) {
        let fs = arm.features.unwrap_or(FeatureSet::EMPTY);
        if !own.union(fs).is_owned_by(arch) {
            continue;
        }
        let Res::Decl(t) = icx.uses(arm.name).last()?.res else { return None };
        let ok = prog.decl(t).is_some_and(|x| x.has_body())
            && tc.body(t).is_some_and(|b| !b.has_error)
            && tc.sigs.fn_sig(t).is_some_and(|s| s.generics.is_empty());
        if !ok {
            return None;
        }
        let k = InstKey { decl: t, args: Vec::new() };
        if fs.is_subset(known) {
            return Some(Plan { tests, last: k });
        }
        tests.push((fs.bits(), k));
    }
    None
}

/// The arm targets of dispatch `d` that the build target's arch owns (with the dispatch's own
/// features), top-down, `_` last. Arms below one the target baseline covers are kept: which of
/// them lowering prunes depends on the baseline, the arms that exist do not.
pub(crate) fn arm_targets(prog: &Program, sigs: &Sigs, icx: &ItemCx<'_>, d: DeclId) -> Vec<DeclId> {
    let Some(decl) = prog.decl(d) else { return Vec::new() };
    if !decl.flags.has(DeclFlags::DISPATCH) || decl.node == u32::MAX {
        return Vec::new();
    }
    let Some(own) = sigs.fn_sig(d).and_then(|s| FeatureSet::from_bits(s.features)) else {
        return Vec::new();
    };
    let arch = prog.target.arch();
    let mut out = Vec::new();
    for arm in arms_of(icx, decl.node) {
        if !own.union(arm.features.unwrap_or(FeatureSet::EMPTY)).is_owned_by(arch) {
            continue;
        }
        if let Some(u) = icx.uses(arm.name).last()
            && let Res::Decl(t) = u.res
            && !out.contains(&t)
        {
            out.push(t);
        }
    }
    out
}

/// The text of the fn type of `sig` with features `features`.
fn fn_type_text(prog: &Program, tys: &mut TypeTable, sig: &FnSig, features: u64) -> String {
    let t = tys.intern(TypeKind::Fn {
        params: sig.params.clone().into_boxed_slice(),
        ret: sig.ret,
        features,
        deny: crate::effects::Effects::fn_type_deny(sig.deny),
    });
    types::display(&*tys, &NameCx { prog, generics: &sig.generics }, t)
}
