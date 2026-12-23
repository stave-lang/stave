import Checked.Retarget

namespace Model

open Checked
open StaveCore (Trap)

def seen : Val → Val
  | .int z => .int z
  | .bool b => .bool b
  | .slice n => .slice n
  | .fn g => .fn g
  | _ => .other

theorem seen_seen (x : Val) : seen (seen x) = seen x := by cases x <;> rfl

structure Frame where
  fn : Nat
  blk : Nat
  ix : Nat
  env : Env

inductive Answer where
  | ret (v : Option Val)
  | trap (k : Trap)

abbrev Foreign := Nat → List Val → Answer → Prop

structure Event where
  fn : Nat
  args : List Val
  answer : Answer

inductive Conf where
  | run (f : Frame) (below : List Frame)
  | ret (v : Option Val) (below : List Frame)
  | trap (k : Trap)

def progAt (M : Module) (g : Nat) : Option Prog :=
  (M.fns[g]?).bind (fun fn => fn.body.map (fun bs => ⟨M, fn, bs⟩))

def CallAt (P : Prog) (f : Frame) (g : Nat) (ys : List Val) : Prop :=
  ∃ B I xs, P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧ evalArgs P.fn f.env I.args = some xs ∧
    instSem P.M P.fn I xs = .call g ys

def Enter (M : Module) (g : Nat) (ys : List Val) (f : Frame) : Prop :=
  ∃ P args, progAt M g = some P ∧ args.map seen = ys.map seen ∧ Init P args f.env ∧
    f.fn = g ∧ f.blk = 0 ∧ f.ix = 0

def Resume (P : Prog) (f : Frame) (v : Option Val) (f' : Frame) : Prop :=
  ∃ B I, P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧
    match I.res with
    | none => f' = { f with ix := f.ix + 1 }
    | some r => ∃ x, v = some x ∧ BindOk P r (seen x) ∧ f' = { f with ix := f.ix + 1, env := upd f.env r (some (seen x)) }

def put (g : Nat) (below : List Frame) : St → Conf
  | .run b i σ => .run ⟨g, b, i, σ⟩ below
  | .ret v => .ret v below
  | .trap k => .trap k

def ADD_WRAP : Nat := 27
def ADDR_ELEM : Nat := 28
def DIV : Nat := 81
def MUL : Nat := 137
def MUL_WRAP : Nat := 140
def SUB_WRAP : Nat := 203

def wrap (t : Bool × Nat) (z : Int) : Int := W128.loZ t.1 t.2 + (z - W128.loZ t.1 t.2) % 2 ^ t.2

def product (t : Bool × Nat) (x y : Int) : Except Trap Int := if inR t (x * y) then .ok (x * y) else .error .overflow

def quotient (t : Bool × Nat) (x y : Int) : Except Trap Int :=
  if y = 0 then .error .divByZero else if inR t (x.tdiv y) then .ok (x.tdiv y) else .error .overflow

def wordOp (n : Nat) (t : Bool × Nat) (x y : Int) : Option (Except Trap Int) :=
  if n = MUL then some (product t x y)
  else if n = ADD_WRAP then some (.ok (wrap t (x + y)))
  else if n = SUB_WRAP then some (.ok (wrap t (x - y)))
  else if n = MUL_WRAP then some (.ok (wrap t (x * y)))
  else if n = DIV then some (quotient t x y)
  else none

def landed (b i : Nat) (σ : Env) (r : Nat) : Except Trap Int → St
  | .ok z => .run b (i + 1) (upd σ r (some (.int z)))
  | .error k => .trap k

def Exact (P : Prog) (s s' : St) : Prop :=
  ∀ b i σ B I n x y t r d, s = .run b i σ → P.bs[b]? = some B → B.insts[i]? = some I → I.op = .other n →
    evalArgs P.fn σ I.args = some [.int x, .int y] → resInt P.M P.fn I = some t → I.res = some r →
    wordOp n t x y = some d → s' = landed b i σ r d

def XStep (P : Prog) (C : CallRel) (s s' : St) : Prop := Step P C s s' ∧ Exact P s s'

inductive XReach (P : Prog) (C : CallRel) (σ₀ : Env) : St → Prop
  | init : XReach P C σ₀ (.run 0 0 σ₀)
  | step {s s'} : XReach P C σ₀ s → XStep P C s s' → XReach P C σ₀ s'

theorem XReach.reach {P : Prog} {C : CallRel} {σ₀ : Env} {s : St} (h : XReach P C σ₀ s) : Reach P C σ₀ s := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih hs.1

def Quiet (P : Prog) (C : CallRel) (σ₀ : Env) (q : Nat) : Prop :=
  ∀ b j I σ xs, (flat P.bs)[q]? = some (b, j, I) → XReach P C σ₀ (.run b j σ) →
    evalArgs P.fn σ I.args = some xs → instSem P.M P.fn I xs = .unit

theorem Quiet.of_neverFires {P : Prog} {C : CallRel} {σ₀ : Env} {q : Nat} (h : NeverFires P C σ₀ q) : Quiet P C σ₀ q :=
  fun b j I σ xs hq hr hx => h b j I σ xs hq hr.reach hx

def Taken (P : Prog) (C : CallRel) (σ₀ : Env) (J : List Nat) : Prop :=
  ∀ p ∈ J, ∀ σ c t ta f fa, XReach P C σ₀ (.run p (blockAt P.bs p).insts.length σ) →
    (blockAt P.bs p).term = .cbr c t ta f fa → condVal P.fn σ c = some true

theorem Taken.of_jumpsTrue {P : Prog} {C : CallRel} {σ₀ : Env} {J : List Nat} (h : JumpsTrue P C σ₀ J) :
    Taken P C σ₀ J := fun p hp σ c t ta f fa hr ht => h p hp σ c t ta f fa hr.reach ht

def noCall : CallRel := fun _ _ _ => False

inductive Move (M : Module) (F : Foreign) : Conf → Option Event → Conf → Prop
  | inner {P f below s} : progAt M f.fn = some P → (∀ g ys, ¬ CallAt P f g ys) →
      XStep P noCall (.run f.blk f.ix f.env) s → Move M F (.run f below) none (put f.fn below s)
  | enter {P f below g ys f'} : progAt M f.fn = some P → CallAt P f g ys → Enter M g ys f' →
      Move M F (.run f below) none (.run f' (f :: below))
  | foreign {P f below g ys v f'} : progAt M f.fn = some P → CallAt P f g ys → progAt M g = none →
      F g ys (.ret v) → Resume P f v f' → Move M F (.run f below) (some ⟨g, ys, .ret v⟩) (.run f' below)
  | foreignTrap {P f below g ys k} : progAt M f.fn = some P → CallAt P f g ys → progAt M g = none →
      F g ys (.trap k) → Move M F (.run f below) (some ⟨g, ys, .trap k⟩) (.trap k)
  | back {P f below v f'} : progAt M f.fn = some P → Resume P f v f' →
      Move M F (.ret v (f :: below)) none (.run f' below)

def Named (n : Nat) (x : Val) : Prop := ∀ g, x = .fn g → g < n

def NamedConf (n : Nat) : Conf → Prop
  | .run f _ => ∀ v x, f.env v = some x → Named n x
  | .ret v _ => ∀ x, v = some x → Named n x
  | .trap _ => True

def MStep (n : Nat) (M : Module) (F : Foreign) (c : Conf) (e : Option Event) (c' : Conf) : Prop :=
  Move M F c e c' ∧ NamedConf n c'

inductive MReach (n : Nat) (M : Module) (F : Foreign) (c₀ : Conf) : List Event → Conf → Prop
  | init : MReach n M F c₀ [] c₀
  | step {tr c e c'} : MReach n M F c₀ tr c → MStep n M F c e c' → MReach n M F c₀ (tr ++ e.toList) c'

def Forever (n : Nat) (M : Module) (F : Foreign) (c₀ : Conf) : Prop :=
  ∃ s : Nat → Conf, s 0 = c₀ ∧ ∀ i, ∃ e, MStep n M F (s i) e (s (i + 1))

def Closed (M : Module) : Prop :=
  ∀ (g : Nat) (P : Prog) (b : Nat) (B : Block) (I : Inst) (h : Nat) (rest : List Opnd),
    progAt M g = some P → P.bs[b]? = some B → I ∈ B.insts → I.args = .func h :: rest → h < M.fns.length

theorem evalArgs_get {fn : Fn} {σ : Env} : ∀ {os : List Opnd} {xs : List Val} {i : Nat} {o : Opnd},
    evalArgs fn σ os = some xs → os[i]? = some o → ∃ x, xs[i]? = some x ∧ evalO fn σ o = some x
  | [], _, _, _, _, h => by simp at h
  | a :: os, xs, i, o, h, ho => by
    obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons h
    cases i with
    | zero => simp at ho; subst ho; exact ⟨x, rfl, h1⟩
    | succ i =>
      rw [List.getElem?_cons_succ] at ho
      obtain ⟨y, h3, h4⟩ := evalArgs_get h2 ho
      exact ⟨y, by rw [List.getElem?_cons_succ]; exact h3, h4⟩

theorem seen_int {x : Val} {z : Int} (h : seen x = .int z) : x = .int z := by cases x <;> first | exact h | cases h

end Model
