import Model

open Checked Model

namespace Calls

def swapInst (n : Nat) (bs₀ : List Block) (cs qs : List Nat) (b j : Nat) (I : Inst) : Inst :=
  let I₁ := if delSite bs₀ cs b j then nopOf I else I
  if delSite bs₀ qs b j then toUnchecked n I₁ else I₁

def swapBlock (n : Nat) (bs₀ : List Block) (cs js qs : List Nat) (b : Nat) (B : Block) : Block :=
  let B₁ := retBlock js b (delBlock bs₀ cs b B)
  { B₁ with insts := B₁.insts.mapIdx (fun j I => if delSite bs₀ qs b j then toUnchecked n I else I) }

section
variable {n : Nat} {P : Prog} {cs js qs : List Nat}

theorem rewrite_get {b : Nat} : (rewrite n P cs js qs)[b]? = (P.bs[b]?).map (swapBlock n P.bs cs js qs b) := by
  unfold rewrite sendCalls
  rw [List.getElem?_mapIdx, ret_get, del_get]
  cases P.bs[b]? <;> rfl

theorem swapBlock_params {bs₀ : List Block} {b : Nat} {B : Block} : (swapBlock n bs₀ cs js qs b B).params = B.params := by
  show (retBlock js b (delBlock bs₀ cs b B)).params = _
  rw [retBlock_params]; rfl

theorem swapBlock_insts {bs₀ : List Block} {b j : Nat} {B : Block} :
    (swapBlock n bs₀ cs js qs b B).insts[j]? = (B.insts[j]?).map (swapInst n bs₀ cs qs b j) := by
  show ((retBlock js b (delBlock bs₀ cs b B)).insts.mapIdx _)[j]? = _
  rw [List.getElem?_mapIdx, retBlock_insts]
  show Option.map _ ((B.insts.mapIdx _)[j]?) = _
  rw [List.getElem?_mapIdx]
  cases B.insts[j]? <;> rfl

theorem swapBlock_length {bs₀ : List Block} {b : Nat} {B : Block} :
    (swapBlock n bs₀ cs js qs b B).insts.length = B.insts.length := by
  show ((retBlock js b (delBlock bs₀ cs b B)).insts.mapIdx _).length = _
  rw [List.length_mapIdx, retBlock_insts]
  exact List.length_mapIdx

theorem swapBlock_term {bs₀ : List Block} {b : Nat} {B : Block} :
    (swapBlock n bs₀ cs js qs b B).term = B.term ∨
    (b ∈ js ∧ ∃ c t ta f fa, B.term = .cbr c t ta f fa ∧ (swapBlock n bs₀ cs js qs b B).term = .br t ta) := by
  show (retBlock js b (delBlock bs₀ cs b B)).term = _ ∨ _
  exact retBlock_term (B := delBlock bs₀ cs b B)

theorem toUnchecked_res (I : Inst) : (toUnchecked n I).res = I.res := by
  unfold toUnchecked; split <;> rfl

theorem toUnchecked_op (I : Inst) : (toUnchecked n I).op = I.op := by
  unfold toUnchecked; split <;> rfl

theorem toUnchecked_ty (I : Inst) : (toUnchecked n I).ty = I.ty := by
  unfold toUnchecked; split <;> rfl

theorem toUnchecked_other {I : Inst} (h : I.op ≠ .call) : toUnchecked n I = I := by
  unfold toUnchecked
  split
  · rename_i h1 _; exact absurd h1 h
  · rfl

theorem toUnchecked_call {I : Inst} {g : Nat} {rest : List Opnd} (h1 : I.op = .call) (h2 : I.args = .func g :: rest) :
    toUnchecked n I = { I with args := .func (n + g) :: rest } := by
  unfold toUnchecked; rw [h1, h2]

theorem toUnchecked_nop (I : Inst) : toUnchecked n (nopOf I) = nopOf I :=
  toUnchecked_other (by simp [nopOf])

theorem swapInst_res {bs₀ : List Block} {b j : Nat} (I : Inst) : (swapInst n bs₀ cs qs b j I).res = I.res := by
  unfold swapInst
  by_cases h1 : delSite bs₀ cs b j = true <;> by_cases h2 : delSite bs₀ qs b j = true <;>
    simp [h1, h2, toUnchecked_res, nopOf]

end

section
variable {M : Module} {fn : Fn} {bs : List Block}

def copyOf (M : Module) (fs : List Fn) (fn : Fn) (body : Option (List Block)) (bs' : List Block) : Prog :=
  ⟨{ M with fns := fs }, { fn with body := body }, bs'⟩

variable {fs : List Fn} {body : Option (List Block)} {bs' : List Block}

theorem copy_evalO {σ : Env} {o : Opnd} : evalO { fn with body := body } σ o = evalO fn σ o := rfl

theorem copy_evalArgs {σ : Env} {os : List Opnd} : evalArgs { fn with body := body } σ os = evalArgs fn σ os := rfl

theorem copy_condVal {σ : Env} {c : Opnd} : condVal { fn with body := body } σ c = condVal fn σ c := rfl

theorem copy_evalRet {σ : Env} {o : Option Opnd} : evalRet { fn with body := body } σ o = evalRet fn σ o := by
  cases o <;> rfl

theorem copy_valOk {t : Nat} {x : Val} : ValOk { M with fns := fs } t x ↔ ValOk M t x := Iff.rfl

theorem copy_bindOk {r : Nat} {x : Val} : BindOk (copyOf M fs fn body bs') r x ↔ BindOk ⟨M, fn, bs⟩ r x := Iff.rfl

theorem copy_paramsOk {ps : List Nat} {xs : List Val} :
    ParamsOk (copyOf M fs fn body bs') ps xs ↔ ParamsOk ⟨M, fn, bs⟩ ps xs := Iff.rfl

theorem copy_frozen {p : Nat} {x : Val} : Frozen (copyOf M fs fn body bs') p x ↔ Frozen ⟨M, fn, bs⟩ p x := Iff.rfl

theorem copy_resInt {I : Inst} : resInt { M with fns := fs } { fn with body := body } I = resInt M fn I := rfl

theorem copy_jumpArg {σ : Env} {p : Nat} {o : Opnd} :
    jumpArg { M with fns := fs } { fn with body := body } σ p o = jumpArg M fn σ p o := rfl

theorem copy_jumpArgs {σ : Env} : ∀ {ps : List Nat} {os : List Opnd},
    jumpArgs { M with fns := fs } { fn with body := body } σ ps os = jumpArgs M fn σ ps os
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, o :: os => by
    simp only [jumpArgs]
    rw [copy_jumpArg, copy_jumpArgs (ps := ps) (os := os)]

theorem copy_instSem {I : Inst} {xs : List Val} (h : I.op ≠ .call) :
    instSem { M with fns := fs } { fn with body := body } I xs = instSem M fn I xs := by
  have e1 := copy_resInt (M := M) (fn := fn) (fs := fs) (body := body) (I := I)
  have e2 : resBool { M with fns := fs } { fn with body := body } I = resBool M fn I := rfl
  unfold instSem
  rw [e1, e2]
  split <;> first
    | rfl
    | (rename_i e _; exact absurd e h)
    | (rename_i e; exact absurd e h)

theorem instSem_call_fn {g : Nat} {I : Inst} {ys : List Val} (h : I.op = .call) :
    instSem M fn I (.fn g :: ys) = match M.fns[g]? with
      | some gf => if gf.known.contractFailed then .trap .contract else .call g ys
      | none => .any := by
  obtain ⟨op, args, res, ty⟩ := I
  cases h; rfl

theorem instSem_call_other {I : Inst} {xs : List Val} (h : I.op = .call) (hx : ∀ g ys, xs ≠ .fn g :: ys) :
    instSem M fn I xs = .any := by
  obtain ⟨op, args, res, ty⟩ := I
  cases h
  rcases xs with _ | ⟨x, ys⟩
  · rfl
  · cases x <;> first | rfl | exact absurd rfl (hx _ _)

theorem instSem_call_inv {I : Inst} {xs : List Val} {g : Nat} {ys : List Val} (h : instSem M fn I xs = .call g ys) :
    I.op = .call ∧ xs = .fn g :: ys ∧ ∃ gf, M.fns[g]? = some gf ∧ gf.known.contractFailed = false := by
  by_cases hop : I.op = .call
  · refine ⟨hop, ?_⟩
    by_cases hx : ∃ g ys, xs = .fn g :: ys
    · obtain ⟨g', ys', rfl⟩ := hx
      rw [instSem_call_fn hop] at h
      cases hg : M.fns[g']? with
      | none => rw [hg] at h; cases h
      | some gf =>
        rw [hg] at h
        simp only at h
        cases hc : gf.known.contractFailed with
        | true => rw [hc] at h; cases h
        | false => rw [hc] at h; cases h; exact ⟨rfl, gf, hg, hc⟩
    · rw [instSem_call_other hop (fun g ys e => hx ⟨g, ys, e⟩)] at h; cases h
  · exfalso
    unfold instSem at h
    obtain ⟨op, args, res, ty⟩ := I
    simp only at h hop
    split at h <;> first
      | exact hop rfl
      | (repeat' split at h) <;> cases h

theorem instSem_other {n : Nat} {I : Inst} {xs : List Val} (h : I.op = .other n) : instSem M fn I xs = .any := by
  obtain ⟨op, args, res, ty⟩ := I
  cases h; rfl

end

end Calls
