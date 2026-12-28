import X64Leaf.Cut
import X64Leaf.Pair
import X64Leaf.Close
import X64Leaf.Lane

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv CheckConfig IrSymOutcome runIrInsts checkLeafBodyOps)

def eachOk {α : Type} (f : α → Except Refusal Unit) : List α → Except Refusal Unit
  | [] => .ok ()
  | x :: xs =>
    match f x with
    | .ok () => eachOk f xs
    | .error e => .error e

theorem eachOk_ok {α : Type} {f : α → Except Refusal Unit} {xs : List α} (h : eachOk f xs = .ok ()) :
    ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    unfold eachOk at h
    cases hy : f y with
    | error e => rw [hy] at h; cases h
    | ok u =>
      rw [hy] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact ih h x hx

def checkRun (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (fr : Frame) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat))
    (blk : Ir.Bid) (irOuts : List IrSymOutcome) (ao : Outcome) : Except Refusal Unit :=
  if ao.state.steps = 0 then .error (.block blk "steps" "no instruction")
  else eachOk (checkMatchPair rr M f fr cuts ci blk ao) irOuts

def later (cuts : List CutSpec) (cs : CutSpec) : List CutSpec :=
  cuts.filter (fun c => c.pc == cs.pc && decide (cs.blk < c.blk))

def stay (st : BlockStart) (cs : CutSpec) : Outcome := { cond := st.ss.path, state := st.ss, end_ := .atCut cs }

def orElse (x : Except Refusal Unit) (p : Bool) (y : Except Refusal Unit) : Except Refusal Unit :=
  match x with
  | .ok () => .ok ()
  | .error e =>
    if p then
      match y with
      | .ok () => .ok ()
      | .error _ => .error e
    else .error e

theorem orElse_ok {x y : Except Refusal Unit} {p : Bool} (h : orElse x p y = .ok ()) : x = .ok () ∨ y = .ok () := by
  unfold orElse at h
  split at h
  · exact .inl rfl
  · split at h
    · split at h
      · exact .inr rfl
      · cases h
    · cases h

def checkCode (rr : X64.Reg) (cfg : CheckConfig) (M : Ir.Module) (f : Ir.FnId) (c : Code) (tenv : TrapEnv) (fr : Frame)
    (cuts : List CutSpec) (cs : CutSpec) (st : BlockStart) (irOuts : List IrSymOutcome) : Except Refusal Unit :=
  match runX64Paths c tenv fr cuts cs.blk cfg.maxBlockSteps st.ss true with
  | .error e => .error e
  | .ok outs => eachOk (checkRun rr M f fr cuts st.ci cs.blk irOuts) outs

def checkBlock (rr : X64.Reg) (cfg : CheckConfig) (M : Ir.Module) (f : Ir.FnId) (c : Code) (tenv : TrapEnv)
    (fr : Frame) (cuts : List CutSpec) (blocks : Array Ir.Block) (cs : CutSpec) : Except Refusal Unit :=
  match blocks[cs.blk]? with
  | none => .error (.block cs.blk "block" "no such block")
  | some b =>
    match startBlock M fr cs with
    | .error e => .error e
    | .ok st =>
      match runIrInsts M f cs.blk blocks st.nn b.insts.toList 0 st.env .tt [] [] 0 with
      | .error e => .error (.ir e)
      | .ok irOuts =>
        orElse (checkCode rr cfg M f c tenv fr cuts cs st irOuts) (!(later cuts cs).isEmpty)
          (eachOk (checkMatchPair rr M f fr (later cuts cs) st.ci cs.blk (stay st cs)) irOuts)

def checkClosedAtX64 (rr : X64.Reg) (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  match resolveCuts M c hint tenv f with
  | .error e => .error e
  | .ok (fr, cuts) =>
    match M.body? f with
    | none => .error (.ir (.missingBody f))
    | some blocks =>
      match checkLeafBodyOps M blocks with
      | .error e => .error (.ir e)
      | .ok () => eachOk (checkBlock rr cfg M f c tenv fr cuts blocks) cuts

def checkClosedX64 (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  checkClosedAtX64 X64.Reg.rax cfg M c hint tenv f

def checkHead (M : Ir.Module) (f : Ir.FnId) (spots : Nat) : Except Refusal Unit :=
  match M.head? f, M.block? f 0 with
  | some h, some b =>
    if !(!h.variadic && !h.altstack && h.hasBody) then .error (.fn "abi" "variadic, own stack or no body")
    else if !decide (b.params.map Prod.snd = h.params) then .error (.fn "abi" "parameters of the first block")
    else if !(Ir.slotLays M.tab.types b).isEmpty then .error (.fn "abi" "stack slots")
    else if !decide (h.params.length ≤ argRegs.length + spots) then .error (.fn "abi" "arguments on the stack")
    else if !h.params.all (A64Leaf.isScalarTy M.tab.types) then .error (.fn "abi" "a parameter that is not scalar")
    else if !(h.ret.toList.all (A64Leaf.isScalarTy M.tab.types)) then .error (.fn "abi" "a result that is not scalar")
    else .ok ()
  | _, _ => .error (.ir (.missingFn f))

structure Shape (M : Ir.Module) (f : Ir.FnId) (spots : Nat) (h : Ir.Head) (b : Ir.Block) : Prop where
  head : M.head? f = some h
  block : M.block? f 0 = some b
  variadic : h.variadic = false
  altstack : h.altstack = false
  hasBody : h.hasBody = true
  params : b.params.map Prod.snd = h.params
  slots : Ir.slotLays M.tab.types b = []
  few : h.params.length ≤ argRegs.length + spots
  scalar : ∀ t ∈ h.params, A64Leaf.isScalarTy M.tab.types t = true
  scalarRet : ∀ t, h.ret = some t → A64Leaf.isScalarTy M.tab.types t = true

theorem unless_ok {α : Type} {p : Bool} {e : Refusal} {k : Except Refusal α} {v : α}
    (h : (if !p then Except.error e else k) = .ok v) : p = true ∧ k = .ok v := by
  cases p
  · cases h
  · exact ⟨rfl, h⟩

theorem head_shape {M : Ir.Module} {f : Ir.FnId} {spots : Nat} (H : checkHead M f spots = .ok ()) : ∃ h b, Shape M f spots h b := by
  unfold checkHead at H
  split at H
  · rename_i h b hh hb
    obtain ⟨h1, H⟩ := unless_ok H
    obtain ⟨h2, H⟩ := unless_ok H
    obtain ⟨h3, H⟩ := unless_ok H
    obtain ⟨h4, H⟩ := unless_ok H
    obtain ⟨h5, H⟩ := unless_ok H
    obtain ⟨h6, _⟩ := unless_ok H
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact ⟨h, b, hh, hb, h1.1.1, h1.1.2, h1.2, of_decide_eq_true h2, List.isEmpty_iff.mp h3, of_decide_eq_true h4,
      List.all_eq_true.mp h5, fun t ht => List.all_eq_true.mp h6 t (by rw [ht]; exact List.mem_singleton_self t)⟩
  · cases H

theorem Shape.entry {M : Ir.Module} {f : Ir.FnId} {L : Layout} {h : Ir.Head} {b : Ir.Block} (S : Shape M f L.frame.holes.length h b)
    {args : List Ir.Val} {a0 : X64.State} (hc : h.params.length = args.length)
    (ha : ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64), h.params[k]? = some t → args[k]? = some v →
      L.argWord a0 h.params.length k = some w → A64Leaf.ValRep M.tab.types t v w) : EntryHead M f L args a0 h b :=
  ⟨S.head, S.block, S.variadic, S.altstack, S.hasBody, S.params, S.slots, hc, S.few, S.scalar, S.scalarRet, ha⟩

def checkLeafX64 (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  if !hint.frame.holes.isEmpty then .error (.fn "slots" "slots of the program without their function")
  else match checkHead M f hint.frame.holes.length with
  | .error e => .error e
  | .ok () =>
    match closeFn M f with
    | .error e => .error e
    | .ok M' =>
      match checkClosedX64 cfg M' c hint tenv f with
      | .ok () => .ok ()
      | .error e => if Lane.any cfg M' c hint tenv f then .ok () else .error e

def Refusal.inBlock : Refusal → Bool
  | .block .. | .code .. => true
  | _ => false

def checkBoth (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  match checkLeafX64 cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e => orElse (.error e) e.inBlock (checkLeafX64 cfg M c { hint with facts := true } tenv f)

theorem both_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkBoth cfg M c hint tenv f = .ok ()) :
    ∃ hint' : A64Leaf.FnHint, frameOfHint hint' = frameOfHint hint ∧ checkLeafX64 cfg M c hint' tenv f = .ok () := by
  unfold checkBoth at h
  split at h
  · rename_i hk; exact ⟨hint, rfl, hk⟩
  · rcases orElse_ok h with h | h
    · cases h
    · exact ⟨{ hint with facts := true }, rfl, h⟩

theorem accepted_parts {cfg : CheckConfig} {M : Ir.Module} {f : Ir.FnId} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} (h : checkLeafX64 cfg M c hint tenv f = .ok ()) :
    (∃ hd b, Shape M f hint.frame.holes.length hd b) ∧ ∃ M', closeFn M f = .ok M' ∧ checkClosedX64 cfg M' c hint tenv f = .ok () := by
  unfold checkLeafX64 at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i hs
    split at h
    · cases h
    · rename_i M' hM
      split at h
      · rename_i hk; exact ⟨head_shape hs, M', hM, hk⟩
      · rw [Lane.any_off] at h; cases h

theorem accepted_clean {cfg : CheckConfig} {M : Ir.Module} {f : Ir.FnId} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} (h : checkLeafX64 cfg M c hint tenv f = .ok ()) : hint.frame.holes = [] := by
  unfold checkLeafX64 at h
  split at h
  · cases h
  · rename_i hk
    exact List.isEmpty_iff.mp (by simpa using hk)

end X64Leaf
