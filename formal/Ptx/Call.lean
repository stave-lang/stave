import Ptx.StepFacts

namespace Ptx

def Func.param? (f : Func) (name : String) : Option ParamDecl :=
  f.body.toList.findSome? fun s => match s with
    | .param d => if d.name = name then some d else none
    | _ => none

def ParamDecl.same (a b : ParamDecl) : Bool := a.ty == b.ty && a.len == b.len && a.align == b.align

def passArgs (s : State) : List String → List ParamDecl → Option (List (String × Mem))
  | [], [] => some []
  | a :: as, p :: ps => do
    let d ← s.fn.param? a
    let m ← s.param a
    let r ← passArgs s as ps
    if d.same p then pure ((p.name, m) :: r) else none
  | _, _ => none

def retOk (s : State) : Option String → List ParamDecl → Bool
  | none, [] => true
  | some n, [d] => (s.fn.param? n).any (·.same d)
  | _, _ => false

def lookup {α : Type} (l : List (String × α)) (n : String) : Option α :=
  (l.find? fun p => p.1 == n).map (·.2)

abbrev Layout := State → Func → (String → Option (BitVec 64)) × BitVec 64

def VarDecl.starts (v : VarDecl) : Nat := v.align.getD v.ty.bytes

def inBlock (a : BitVec 64) (n : Nat) (x : BitVec 64) : Bool :=
  decide (a.toNat ≤ x.toNat) && decide (x.toNat < a.toNat + n)

def openBlock (m : Mem) (a : BitVec 64) (n : Nat) : Mem :=
  { mapped := fun x => m.mapped x || inBlock a n x
    byte := fun x => if inBlock a n x then none else m.byte x }

def closeBlock (m : Mem) (a : BitVec 64) (n : Nat) : Mem :=
  { mapped := fun x => m.mapped x && !inBlock a n x
    byte := fun x => if inBlock a n x then none else m.byte x }

def free (m : Mem) (a : BitVec 64) (n : Nat) : Bool :=
  (List.range n).all fun k => !m.mapped (a + BitVec.ofNat 64 k)

def openVars (loc : String → Option (BitVec 64)) : Mem → List VarDecl → Option Mem
  | m, [] => some m
  | m, v :: vs =>
    if v.space = .loc then
      match loc v.name with
      | none => none
      | some a =>
        if a.toNat % v.starts = 0 ∧ a.toNat + v.bytes < 2 ^ 64 ∧ free m a v.bytes = true then
          openVars loc (openBlock m a v.bytes) vs
        else none
    else openVars loc m vs

def closeVars (loc : String → Option (BitVec 64)) (m : Mem) (vs : List VarDecl) : Mem :=
  vs.foldr (fun v m => if v.space = .loc then match loc v.name with
    | some a => closeBlock m a v.bytes
    | none => m else m) m

def frame (f : Func) (params : List (String × Mem)) (loc : (String → Option (BitVec 64)) × BitVec 64) : Frame :=
  { fn := f
    param := lookup (params ++ f.head.rets.map fun d => (d.name, Mem.fresh d.bytes))
    locals := loc.1
    top := loc.2 }

def enter (L : Layout) (s : State) (f : Func) (as : List String) (r : Option String) : Out :=
  if f.head.kind = .func ∧ retOk s r f.head.rets = true then
    match passArgs s as f.head.params with
    | none => .stuck (.undefined "call: arguments and parameters differ")
    | some ps => match openVars (L s f).1 s.loc f.vars with
      | none => .stuck (.undefined "call: no place on the stack")
      | some m => .next { s with toFrame := frame f ps (L s f), callers := s.toFrame :: s.callers, loc := m }
  else .stuck (.undefined "call: the function differs from the call")

def resume (s : State) (c : Frame) (cs : List Frame) : State :=
  { s with toFrame := { c with pc := c.pc + 1 }, callers := cs, loc := closeVars s.locals s.loc s.fn.vars }

def leave (s : State) : Out :=
  match s.callers with
  | [] => .ret s
  | c :: cs => match c.fn.fetch c.pc with
    | some (.instr _ (.call none _ _)) =>
      if s.fn.head.rets.isEmpty then .next (resume s c cs) else .stuck (.form "ret")
    | some (.instr _ (.call (some n) _ _)) => match s.fn.head.rets with
      | [d] => match s.param d.name with
        | some m => .next (resume s { c with param := fun q => if q = n then some m else c.param q } cs)
        | none => .stuck (.noSym d.name)
      | _ => .stuck (.form "ret")
    | _ => .stuck (.form "ret")

def returning (s : State) : Bool :=
  match s.fetch with
  | some (.instr none .ret) => true
  | some (.instr (some g) .ret) => g.typed && (s.pred g.p).any (· != g.neg)
  | _ => false

def deep (L : Layout) (e : Env) (s : State) : Out :=
  if returning s then leave s
  else match step e s with
    | .ask (.call f as r) t => match e.mod.func? f with
      | some f => enter L t f as r
      | none => .stuck (.noFunc f)
    | .ask (.callAt a as r) t => match e.func a with
      | some f => enter L t f as r
      | none => .stuck (.undefined "call: no function at the address")
    | o => o

def launch (L : Layout) (f : Func) (params : String → Option Mem) (sreg : SReg → Option (BitVec 64)) (glob shr : Mem) :
    Option State :=
  let s : State := { fn := f, param := params, loc := Mem.empty, sreg := sreg, glob := glob, shr := shr }
  (openVars (L s f).1 Mem.empty f.vars).map fun m => { s with locals := (L s f).1, top := (L s f).2, loc := m }

def stack (top : Nat) : List VarDecl → List (String × BitVec 64) × Nat
  | [] => ([], top)
  | v :: vs =>
    if v.space = .loc then
      let a := (top + v.starts - 1) / v.starts * v.starts
      let r := stack (a + v.bytes) vs
      ((v.name, BitVec.ofNat 64 a) :: r.1, r.2)
    else stack top vs

def stackUp : Layout := fun s f =>
  let r := stack s.top.toNat f.vars
  (lookup r.1, BitVec.ofNat 64 r.2)

inductive Walk (f : State → Out) : State → State → Prop where
  | refl (s : State) : Walk f s s
  | cons {s t u : State} : f s = .next t → Walk f t u → Walk f s u

def Stops (f : State → Out) (s : State) (o : Out) : Prop := ∃ t, Walk f s t ∧ f t = o ∧ ∀ u, o ≠ .next u

theorem stops_one {f : State → Out} {s : State} {o p : Out} (h : Stops f s o) (k : Stops f s p) : o = p := by
  obtain ⟨t, ht, ho, hn⟩ := h
  obtain ⟨u, hu, hp, hm⟩ := k
  induction ht with
  | refl s =>
    cases hu with
    | refl => exact ho.symm.trans hp
    | cons h1 _ => exact absurd (ho.symm.trans h1) (hn _)
  | cons h1 h2 ih =>
    cases hu with
    | refl => exact absurd (hp.symm.trans h1) (hm _)
    | cons h3 h4 =>
      cases h1.symm.trans h3
      exact ih ho h4

theorem deep_one {L : Layout} {e : Env} {s : State} {o p : Out} : Stops (deep L e) s o → Stops (deep L e) s p → o = p :=
  stops_one

theorem deep_step {L : Layout} {e : Env} {s : State} (hr : returning s = false)
    (hc : ∀ f as r t, step e s ≠ .ask (.call f as r) t) (hi : ∀ a as r t, step e s ≠ .ask (.callAt a as r) t) :
    deep L e s = step e s := by
  unfold deep
  rw [ite_eq_right (by rw [hr]; exact Bool.false_ne_true)]
  split
  · rename_i h; exact absurd h (hc _ _ _ _)
  · rename_i h; exact absurd h (hi _ _ _ _)
  · rfl

theorem enter_keeps {L : Layout} {s t : State} {f : Func} {as : List String} {r : Option String}
    (h : enter L s f as r = .next t) :
    t.callers = s.toFrame :: s.callers ∧ t.fn = f ∧ t.pc = 0 ∧ (∀ q, t.reg q = none) ∧ t.toCommon = s.toCommon
      ∧ t.sreg = s.sreg ∧ openVars t.locals s.loc f.vars = some t.loc := by
  unfold enter at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm
        cases h
        exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, hm⟩
  · cases h

theorem leave_keeps {s t : State} {c : Frame} {cs : List Frame} (hc : s.callers = c :: cs) (h : leave s = .next t) :
    t.fn = c.fn ∧ t.pc = c.pc + 1 ∧ t.regs = c.regs ∧ t.locals = c.locals ∧ t.top = c.top ∧ t.callers = cs
      ∧ t.toCommon = s.toCommon ∧ t.sreg = s.sreg ∧ t.loc = closeVars s.locals s.loc s.fn.vars := by
  unfold leave at h
  rw [hc] at h
  simp only at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem inBlock_index {a x : BitVec 64} {n : Nat} (h : inBlock a n x = true) :
    ∃ k, k < n ∧ x = a + BitVec.ofNat 64 k := by
  simp only [inBlock, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨x.toNat - a.toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
  have hx := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.toNat - a.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem free_out {m : Mem} {a : BitVec 64} {n : Nat} (h : free m a n = true) {x : BitVec 64} (hx : inBlock a n x = true) :
    m.mapped x = false := by
  obtain ⟨k, hk, rfl⟩ := inBlock_index hx
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa using this

theorem openVars_grows {loc : String → Option (BitVec 64)} {vs : List VarDecl} : ∀ {m n : Mem},
    openVars loc m vs = some n → ∀ x, m.mapped x = true → n.mapped x = true ∧ n.byte x = m.byte x := by
  induction vs with
  | nil => intro m n h x hx; cases h; exact ⟨hx, rfl⟩
  | cons v vs ih =>
    intro m n h x hx
    unfold openVars at h
    split at h
    · split at h
      · cases h
      · rename_i a _
        split at h
        · rename_i hc
          have hb : inBlock a v.bytes x = false := by
            cases hb : inBlock a v.bytes x with
            | false => rfl
            | true => rw [free_out hc.2.2 hb] at hx; cases hx
          obtain ⟨h1, h2⟩ := ih h x (by simp [openBlock, hx])
          exact ⟨h1, by rw [h2]; simp [openBlock, hb]⟩
        · cases h
    · exact ih h x hx

theorem close_open {loc : String → Option (BitVec 64)} {vs : List VarDecl} : ∀ {m n u : Mem},
    openVars loc m vs = some n → u.mapped = n.mapped → (closeVars loc u vs).mapped = m.mapped ∧
      ∀ x, m.mapped x = true → (closeVars loc u vs).byte x = u.byte x := by
  induction vs with
  | nil => intro m n u h hu; cases h; exact ⟨hu, fun _ _ => rfl⟩
  | cons v vs ih =>
    intro m n u h hu
    unfold openVars at h
    split at h
    · rename_i hs
      split at h
      · cases h
      · rename_i a ha
        split at h
        · rename_i hc
          obtain ⟨h1, h2⟩ := ih h hu
          have e : closeVars loc u (v :: vs) = closeBlock (closeVars loc u vs) a v.bytes := by
            simp only [closeVars, List.foldr_cons, hs, ha, ite_true]
          rw [e]
          refine ⟨funext fun x => ?_, fun x hx => ?_⟩
          · simp only [closeBlock, h1, openBlock]
            cases hb : inBlock a v.bytes x with
            | false => simp
            | true => simp [free_out hc.2.2 hb]
          · have hb : inBlock a v.bytes x = false := by
              cases hb : inBlock a v.bytes x with
              | false => rfl
              | true => rw [free_out hc.2.2 hb] at hx; cases hx
            simp only [closeBlock, hb]
            exact h2 x (by simp [openBlock, hx])
        · cases h
    · rename_i hs
      have e : closeVars loc u (v :: vs) = closeVars loc u vs := by
        simp only [closeVars, List.foldr_cons, hs, ite_false]
      rw [e]
      exact ih h hu

theorem call_returns {L : Layout} {s t u v : State} {f : Func} {as : List String} {r : Option String}
    (h : enter L s f as r = .next t) (hv : leave u = .next v)
    (hu : u.callers = t.callers) (hf : u.fn = t.fn) (hl : u.locals = t.locals) (hm : u.loc.mapped = t.loc.mapped) :
    v.regs = s.regs ∧ v.fn = s.fn ∧ v.pc = s.pc + 1 ∧ v.locals = s.locals ∧ v.top = s.top ∧ v.callers = s.callers
      ∧ v.toCommon = u.toCommon ∧ v.loc.mapped = s.loc.mapped
      ∧ ∀ x, s.loc.mapped x = true → v.loc.byte x = u.loc.byte x := by
  obtain ⟨h1, h2, _, _, _, _, h7⟩ := enter_keeps h
  rw [← hu] at h1
  obtain ⟨a, b, c, d, e, g, k, _, l⟩ := leave_keeps h1 hv
  rw [← hl] at h7
  obtain ⟨o1, o2⟩ := close_open h7 hm
  rw [hl, hf, h2, ← hl] at l
  exact ⟨c, a, b, d, e, g, k, by rw [l, o1], fun x hx => by rw [l]; exact o2 x hx⟩

def calls (L : Layout) (e : Env) (s t : State) : Prop :=
  ∃ f as r, enter L s f as r = .next t ∧ deep L e s = .next t

inductive Body (L : Layout) (e : Env) : State → State → Prop where
  | refl (s : State) : Body L e s s
  | own {s t u : State} : step e s = .next t → deep L e s = .next t → Body L e t u → Body L e s u
  | call {s t u v w : State} : calls L e s t → Body L e t u → returning u = true → leave u = .next v →
      Body L e v w → Body L e s w

theorem body_kept {L : Layout} {e : Env} {s u : State} (h : Body L e s u) :
    u.callers = s.callers ∧ u.fn = s.fn ∧ u.locals = s.locals ∧ u.top = s.top ∧ u.loc.mapped = s.loc.mapped := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | own h _ _ ih =>
    obtain ⟨a, b, c, d, _, l, _, _⟩ := step_kept h
    obtain ⟨a', b', c', d', l'⟩ := ih
    exact ⟨a'.trans a, b'.trans b, c'.trans c, d'.trans d, l'.trans l⟩
  | call hc _ _ hv _ ih1 ih2 =>
    obtain ⟨f, as, r, he, _⟩ := hc
    obtain ⟨_, b, _, d, t, g, _, m, _⟩ := call_returns he hv ih1.1 ih1.2.1 ih1.2.2.1 ih1.2.2.2.2
    obtain ⟨a', b', c', d', l'⟩ := ih2
    exact ⟨a'.trans g, b'.trans b, c'.trans d, d'.trans t, l'.trans m⟩

theorem body_walk {L : Layout} {e : Env} {s u : State} (h : Body L e s u) : Walk (deep L e) s u := by
  have join : ∀ {a b c : State}, Walk (deep L e) a b → Walk (deep L e) b c → Walk (deep L e) a c := by
    intro a b c h k
    induction h with
    | refl => exact k
    | cons h1 _ ih => exact .cons h1 (ih k)
  induction h with
  | refl => exact .refl _
  | own _ h _ ih => exact .cons h ih
  | call hc _ hr hv _ ih1 ih2 =>
    obtain ⟨_, _, _, _, hd⟩ := hc
    exact .cons hd (join ih1 (.cons (by unfold deep; rw [ite_eq_left hr]; exact hv) ih2))

theorem whole_call {L : Layout} {e : Env} {s t u v : State} {f : Func} {as : List String} {r : Option String}
    (h : enter L s f as r = .next t) (hb : Body L e t u) (hv : leave u = .next v) :
    v.regs = s.regs ∧ v.fn = s.fn ∧ v.pc = s.pc + 1 ∧ v.locals = s.locals ∧ v.callers = s.callers
      ∧ v.loc.mapped = s.loc.mapped := by
  obtain ⟨a, b, c, d, l⟩ := body_kept hb
  obtain ⟨r1, r2, r3, r4, _, r6, _, r8, _⟩ := call_returns h hv a b c l
  exact ⟨r1, r2, r3, r4, r6, r8⟩

end Ptx
