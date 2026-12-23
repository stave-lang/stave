import Model.Machine

namespace Model

open Checked

structure FnPlan where
  checks : List Nat := []
  jumps : List Nat := []
  calls : List Nat := []
  entryChecks : List Nat := []
  entryJumps : List Nat := []
  entryCalls : List Nat := []
deriving DecidableEq, Repr

abbrev Plan := Nat → FnPlan

structure Pact where
  pre : List Val → Prop := fun _ => True
  post : List Val → Option Val → Prop := fun _ _ => True

def toUnchecked (n : Nat) (I : Inst) : Inst :=
  match I.op, I.args with
  | .call, .func g :: rest => { I with args := .func (n + g) :: rest }
  | _, _ => I

def sendCalls (n : Nat) (bs₀ : List Block) (Q : List Nat) (bs : List Block) : List Block :=
  bs.mapIdx (fun b B => { B with insts := B.insts.mapIdx (fun j I => if delSite bs₀ Q b j then toUnchecked n I else I) })

def rewrite (n : Nat) (P : Prog) (checks jumps calls : List Nat) : List Block :=
  sendCalls n P.bs calls (retargetP (deleteP P checks) jumps).bs

def checkedCopy (M : Module) (p : FnPlan) (fn : Fn) : Fn :=
  { fn with body := fn.body.map (fun bs => rewrite M.fns.length ⟨M, fn, bs⟩ p.checks p.jumps p.calls) }

def uncheckedCopy (M : Module) (p : FnPlan) (fn : Fn) : Fn :=
  { fn with body := fn.body.map (fun bs =>
      rewrite M.fns.length ⟨M, fn, bs⟩ (p.checks ++ p.entryChecks) (p.jumps ++ p.entryJumps) (p.calls ++ p.entryCalls)) }

def apply (M : Module) (pl : Plan) : Module :=
  { M with fns := M.fns.mapIdx (fun g fn => checkedCopy M (pl g) fn) ++
      M.fns.mapIdx (fun g fn => uncheckedCopy M (pl g) fn) }

def Keeps (X : Nat → Pact) : CallRel := fun g ys v => (X g).post (ys.map seen) (v.map seen)

def CallsMeet (M : Module) (X : Nat → Pact) (P : Prog) (σ₀ : Env) (Q : List Nat) : Prop :=
  ∀ q ∈ Q, ∀ b j I σ, (flat P.bs)[q]? = some (b, j, I) → XReach P (Keeps X) σ₀ (.run b j σ) →
    ∃ g rest, I.op = .call ∧ I.args = .func g :: rest ∧ (progAt M g).isSome ∧
      ∀ ys, evalArgs P.fn σ rest = some ys → (X g).pre (ys.map seen)

structure FnOk (M : Module) (X : Nat → Pact) (p : FnPlan) (g : Nat) (P : Prog) : Prop where
  checks : ∀ args σ₀, Init P args σ₀ → ∀ q ∈ p.checks, Quiet P (Keeps X) σ₀ q
  jumps : ∀ args σ₀, Init P args σ₀ → Taken P (Keeps X) σ₀ p.jumps
  calls : ∀ args σ₀, Init P args σ₀ → CallsMeet M X P σ₀ p.calls
  entryChecks : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) →
    ∀ q ∈ p.entryChecks, Quiet P (Keeps X) σ₀ q
  entryJumps : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) → Taken P (Keeps X) σ₀ p.entryJumps
  entryCalls : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) → CallsMeet M X P σ₀ p.entryCalls
  post : ∀ args σ₀ v, Init P args σ₀ → XReach P (Keeps X) σ₀ (.ret v) → (X g).post (args.map seen) (v.map seen)

def PlanOk (M : Module) (X : Nat → Pact) (pl : Plan) : Prop :=
  ∀ g P, progAt M g = some P → FnOk M X (pl g) g P

def ForeignKeeps (M : Module) (X : Nat → Pact) (F : Foreign) : Prop :=
  ∀ g ys v, progAt M g = none → F g ys (.ret v) → (X g).post (ys.map seen) (v.map seen)

def SameFrame (n : Nat) (f f' : Frame) : Prop :=
  f.fn < n ∧ (f'.fn = f.fn ∨ f'.fn = n + f.fn) ∧ f'.blk = f.blk ∧ f'.ix = f.ix ∧ f'.env = f.env

def SameStack (n : Nat) : List Frame → List Frame → Prop
  | [], [] => True
  | f :: fs, f' :: fs' => SameFrame n f f' ∧ SameStack n fs fs'
  | _, _ => False

def SameConf (n : Nat) : Conf → Conf → Prop
  | .run f fs, .run f' fs' => SameFrame n f f' ∧ SameStack n fs fs'
  | .ret v fs, .ret v' fs' => v = v' ∧ SameStack n fs fs'
  | .trap k, .trap k' => k = k'
  | _, _ => False

end Model
