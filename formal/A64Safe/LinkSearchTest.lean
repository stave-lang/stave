import Lean.Elab.Frontend
import A64Safe.OutRow
import A64Safe.LinkSearch
import A64Safe.OutHit
import A64Run.KnowTable

set_option autoImplicit false

namespace A64Safe.LinkSearchTest

open Lean Elab Command A64Safe.OutRow A64Safe.LinkSearch

private def checkLean (env : Environment) (name : String) (leanText : String) : IO (Option String) := do
  if (leanText.splitOn s!"theorem {name}.leaves ").length != 2 then
    return some s!"missing theorem {name}.leaves"
  let body := "\n".intercalate ((leanText.splitOn "\n").filter fun l => !l.startsWith "import ")
  let (_, log) ← Lean.Elab.process ("set_option linter.unusedVariables false\nset_option maxRecDepth 100000\nopen A64 A64Run\n" ++ body) env {}
  let bad := log.toList.filter (·.severity == .error)
  if bad.isEmpty then return none
  return some (String.join (← bad.mapM (·.toString)))

elab "search_leaves_ok " kind:str line:str : command => do
  let some r := reqOf line.getString | throwError "bad request"
  let r' := { r with callees := [], strangers := r.callees ++ r.strangers }
  let some h := searchLink r' [r'] true | throwError "expected witness hit"
  if h.kind != kind.getString then
    throwError s!"expected kind {kind.getString}, got {h.kind} ({h.detail})"
  if let some why ← checkLean (← getEnv) r.name h.lean then
    throwError why

elab "search_leaves_linked " kind:str calleeLine:str callerLine:str : command => do
  let some rc := reqOf calleeLine.getString | throwError "bad callee request"
  let some r := reqOf callerLine.getString | throwError "bad caller request"
  let r' := { r with callees := [], strangers := r.callees ++ r.strangers }
  let some h := searchLink r' [rc, r'] true | throwError "expected linked witness hit"
  if h.kind != kind.getString then
    throwError s!"expected kind {kind.getString}, got {h.kind} ({h.detail})"
  if let some why ← checkLean (← getEnv) r.name h.lean then
    throwError why

private def searchHit? (line : String) (extraForms : List (Nat × ArgForm) := []) : Option Hit :=
  (reqOf line).bind fun r =>
    let r' := { r with callees := [], strangers := r.callees ++ r.strangers, forms := extraForms }
    searchLink r' [r'] true

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

-- Basic out-of-bounds read/write caught and kernel-verified.
search_leaves_ok "outside" "fn ls_oob w 2 p4@1 w 0 b8615800 d65f03c0"

-- Arithmetic traps caught and kernel-verified via arith_run.
search_leaves_ok "div0" "fn ls_div0 w 2 w w 0 1ac10800 d65f03c0"
search_leaves_ok "min_div" "fn ls_mindiv w 2 w w 0 34000061 1ac10c00 d65f03c0 52800000 d65f03c0"
search_leaves_ok "shift" "fn ls_shift w 2 w w 0 1ac12000 d65f03c0"

-- Multi-function linked witness across an unmodeled callee call.
search_leaves_linked "outside"
  "fn old_ls_leaf w 1 p4*2 0 b9400400 d65f03c0"
  "fn ls_caller w 1 p4*1 1 !ls_leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

-- Clean function produces no false witness.
#guard (searchHit? "fn ls_clean w 2 p4@1 w 0 34000061 b9400000 d65f03c0 2a1f03e0 d65f03c0").isNone

-- Unbounded pointer without length form is skipped safely.
#guard (searchHit? "fn ls_unbounded w 1 p4 0 b9400000 d65f03c0").isNone

-- Nullable pointer (.null (.lit 1)) passes a0 = null and hits deref fault.
#guard match searchHit? "fn ls_null_lit w 1 p4*1 0 b9400000 d65f03c0" [(0, .null (.lit 1))] with
  | some h => h.kind == "outside" && hasSub h.detail "a0 = null"
  | none => false

-- Nullable pointer with length arg (.null (.arg 1)): clean when guarded against null and len == 0.
#guard (searchHit? "fn ls_null_len_ok w 2 p4@1 w 0 b4000080 34000061 b9400000 d65f03c0 2a1f03e0 d65f03c0" [(0, .null (.arg 1))]).isNone

-- Cases pointer picks exact count per branch (safe when guarded, hits when short).
#guard (searchHit? "fn ls_cases_ok w 2 p4*1 w 0 34000061 b9400400 d65f03c0 b9400000 d65f03c0" [(0, .cases 1 [(0, 0, 1), (1, 4294967295, 2)])]).isNone
#guard match searchHit? "fn ls_cases_bad w 2 p4*1 w 0 34000061 b9400800 d65f03c0 b9400000 d65f03c0" [(0, .cases 1 [(0, 0, 1), (1, 4294967295, 2)])] with
  | some h => h.kind == "outside" && hasSub h.detail "a0 -> 8 bytes" && hasSub h.detail "a1 = 1"
  | none => false

-- End-pointer pair sets a1 = a0 + len (safe when checking a0 < a1, hits when dereferencing past a1).
#guard (searchHit? "fn ls_upto_ok w 2 p1*1 x 0 eb01001f 54000062 39400000 d65f03c0 52800000 d65f03c0" [(0, .upto 1)]).isNone
#guard (searchHit? "fn ls_upto_bad w 2 p1*1 x 0 39400000 d65f03c0" [(0, .upto 1)]).isSome

-- Zero-terminated text pointer is always valid and non-empty (safe when reading first byte).
#guard (searchHit? "fn ls_text_ok w 1 t1 0 39400000 d65f03c0").isNone

-- Stack overflow beyond 4096 bytes is safely rejected by isPlacedFault (not a false witness).
#guard (searchHit? "fn ls_big_stack w 0 0 d1400bff b90003ff 91400bff d65f03c0").isNone

-- Live function-pointer arguments are skipped safely (no synthetic code or KCFI header).
#guard (searchHit? "fn ls_live_fn w 2 f w 0 d63f0000 d65f03c0").isNone

elab "search_leaves_check " kind:str off:num sub:str line:str : command => do
  let some r := reqOf line.getString | throwError "bad request"
  let r' := { r with callees := [], strangers := r.callees ++ r.strangers }
  let some h := searchLink r' [r'] true | throwError "expected witness hit"
  if h.kind != kind.getString then
    throwError s!"expected kind {kind.getString}, got {h.kind} ({h.detail})"
  let gotOff := (h.pc - 0x10000#64).toNat
  if gotOff != off.getNat then
    throwError s!"expected pc offset {off.getNat}, got {gotOff} ({h.detail})"
  if !hasSub h.detail sub.getString then
    throwError s!"expected detail containing {sub.getString}, got {h.detail}"
  if let some why ← checkLean (← getEnv) r.name h.lean then
    throwError why

-- Detail string includes all arguments, faulting access, and non-empty buffer fill pattern.
#guard match searchHit? "fn ls_detail w 2 p4@1 w 0 b8615800 d65f03c0" with
  | some h => hasSub h.detail "a0 -> 0 bytes" && hasSub h.detail "a1 = 0" && hasSub h.detail "load of 4 bytes at a0 + 0"
  | none => false
#guard match searchHit? "fn ls_detail_fill w 2 p4*1 w 0 34000061 b9400800 d65f03c0 b9400000 d65f03c0" [(0, .cases 1 [(0, 0, 1), (1, 4294967295, 2)])] with
  | some h => hasSub h.detail "load of 4 bytes at a0 + 8" && hasSub h.detail "(fill "
  | none => false

-- Buffer-loaded i32 INT_MIN / -1 caught via targeted arith pass, guarded twin stays clean.
search_leaves_ok "min_div"
  "fn ls_mdbuf1_bad w 3 p4@1 w w 0 34000122 52800008 6b01011f 540000c2 b8687809 1ac20d29 b8287809 11000508 17fffffa 52800000 d65f03c0"
#guard (searchHit? "fn ls_mdbuf1_ok w 3 p4@1 w w 0 34000162 3100045f 54000120 52800008 6b01011f 540000c2 b8687809 1ac20d29 b8287809 11000508 17fffffa 52800000 d65f03c0").isNone

-- Buffer-loaded shift count >= width caught in loop.
search_leaves_ok "shift"
  "fn ls_shbytes1_bad w 2 p1@1 w 0 52800008 52800009 6b01011f 540000c2 3868680a 5280002b 1aca216b 11000508 17fffffa 52800000 d65f03c0"

-- Nullable function pointer token &n:0 parsing.
#guard (reqOf "fn ls_nfn_tok w 2 x w 0 d63f0000 d65f03c0 &n:0").any fun r => r.nullFnArgs == [0]

-- Boolean argument token &b:0 parsing.
#guard (reqOf "fn ls_bool_tok w 2 w w 0 d65f03c0 &b:0").any fun r => r.boolArgs == [0]

-- Trap instructions (brk #0) report kind "brk" rather than "outside".
#guard match searchHit? "fn ls_brk w 0 0 d4200000" with
  | some h => h.kind == "brk"
  | none => false

-- Nullable function pointer witnesses: plain (blr at +0x10), checked (ldur at +0x0), clean twins.
search_leaves_check "null" 0x10 "a0 = null"
  "fn ls_nfcall1_bad_plain w 2 x w 0 a9bf7bfd 910003fd aa0003e8 d503201f d63f0100 a8c17bfd d65f03c0 &n:0"
search_leaves_check "outside" 0x0 "a0 = null"
  "fn ls_nfcall1_bad_checked w 2 x w 0 b85f8009 d63f0000 d65f03c0 &n:0"
#guard (searchHit? "fn ls_nfcall1_ok_plain w 2 x w 0 b4000040 d63f0000 52800000 d65f03c0 &n:0").isNone
#guard (searchHit? "fn ls_nfcall1_ok_checked w 2 x w 0 b4000060 b85f8009 d63f0000 52800000 d65f03c0 &n:0").isNone

-- Linked caller->callee inherits callee threshold constant (cmp w0, #42) via allCodeHints.
search_leaves_linked "outside"
  "fn old_ls_hint_leaf w 2 w p4*1 0 7100a81f 54000041 b9406420 d65f03c0"
  "fn ls_hint_caller w 2 w p4*1 1 !ls_hint_leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

-- Linked caller->callee with unlifted >256-byte frame uses estStackDepth instead of 256.
#guard (reqOf "fn old_ls_bigframe_leaf w 1 p4*1 0 d10803ff b90043ff b5000040 d4000001 b9400800 910803ff d65f03c0").any fun r => estStackDepth r.code == 1024
search_leaves_linked "outside"
  "fn old_ls_bigframe_leaf w 1 p4*1 0 d10803ff b90043ff b5000040 d4000001 b9400800 910803ff d65f03c0"
  "fn ls_bigframe_caller w 1 p4*1 1 !ls_bigframe_leaf a9bf7bfd 910003fd @0 a8c17bfd d65f03c0"

-- Unknown relocation tokens (!other:...) are rejected (not hex-parsed into machine code) both directly and when linked as a callee.
#guard match reqOf "fn ls_odd w 1 w 0 !other:__pthread_keys d65f03c0" with
  | some r => !r.odd.isEmpty && !roGlobsOk r && r.code.head? == some (.word 0#32)
  | none => false
#guard (searchHit? "fn ls_odd w 1 w 0 !other:__pthread_keys d65f03c0").isNone
#guard match reqOf "fn old_ls_odd w 1 w 0 !other:__pthread_keys f8606841 d65f03c0",
             reqOf "fn ls_odd_thunk w 1 w 0 1 !ls_odd a9bf7bfd 910003fd @0 a8c17bfd d65f03c0" with
  | some rc, some r =>
    let r' := { r with callees := [], strangers := r.callees ++ r.strangers }
    (searchLink r' [rc, r'] true).isNone
  | _, _ => false

-- Unmodeled system register reads (mrs _, tpidr_el0) are rejected by roGlobsOk and searchLink.
#guard match reqOf "fn ls_tls w 1 x 0 d53bd041 f9400020 d65f03c0" with
  | some r => !roGlobsOk r && (searchLink r [r] true).isNone
  | none => false

-- seen.deep (loading a pointer from unmodeled buffer memory and dereferencing it) stays unknown instead of calling searchLink.
#guard match reqOf "fn ls_deep w 1 p1*16 0 f9400008 b9400100 d65f03c0" with
  | some r =>
    match A64Run.OutPlan.planO (askOf r []) with
    | .ok l =>
      let (v, _) := study1 r l
      hasSub v.row "\toutside\tunknown\t" && hasSub v.row "loads a pointer from memory and accesses through it" && !hasSub v.row ".leaves"
    | .error _ => false
  | none => false

end A64Safe.LinkSearchTest
