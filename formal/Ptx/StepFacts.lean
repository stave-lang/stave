import Ptx.Step

namespace Ptx

inductive Steps (e : Env) : State → State → Prop where
  | refl (s : State) : Steps e s s
  | cons {s t u : State} : step e s = .next t → Steps e t u → Steps e s u

def Ends (e : Env) (s : State) (o : Out) : Prop :=
  ∃ t, Steps e s t ∧ step e t = o ∧ ∀ u, o ≠ .next u

theorem step_one {e : Env} {s : State} {o p : Out} (h : step e s = o) (k : step e s = p) : o = p := h ▸ k

theorem ends_one {e : Env} {s : State} {o p : Out} (h : Ends e s o) (k : Ends e s p) : o = p := by
  obtain ⟨t, ht, ho, hn⟩ := h
  obtain ⟨u, hu, hp, hm⟩ := k
  induction ht with
  | refl s =>
    cases hu with
    | refl => exact step_one ho hp
    | cons h1 _ => exact absurd (step_one ho h1) (hn _)
  | cons h1 h2 ih =>
    cases hu with
    | refl => exact absurd (step_one hp h1) (hm _)
    | cons h3 h4 =>
      have := step_one h1 h3
      cases this
      exact ih ho h4

def Instr.stores : Instr → Bool
  | .st _ sp _ _ _ => sp != .param
  | _ => false

theorem advance_common (s : State) : s.advance.toCommon = s.toCommon := rfl

theorem setRegs_common (s : State) (ds : List Reg) (vs : List (BitVec 64)) :
    (setRegs s ds vs).toCommon = s.toCommon := by
  induction ds generalizing s vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (s.setReg d v) vs

theorem setRegs_keeps (s : State) (ds : List Reg) (vs : List (BitVec 64)) :
    (setRegs s ds vs).fn = s.fn ∧ (setRegs s ds vs).pc = s.pc ∧ (setRegs s ds vs).callers = s.callers := by
  induction ds generalizing s vs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons v vs => exact ih (s.setReg d v) vs

def Quiet (s : State) (o : Out) : Prop := ∀ t, o = .next t → t.toCommon = s.toCommon

theorem quiet_stuck (s : State) (w : Why) : Quiet s (.stuck w) := by intro t h; cases h
theorem quiet_ask (s u : State) (q : Ask) : Quiet s (.ask q u) := by intro t h; cases h

theorem quiet_with {e : Env} {s : State} {t : Ty} {a : Opnd} {k : BitVec 64 → Out} (h : ∀ v, Quiet s (k v)) :
    Quiet s (withOpnd e s t a k) := by
  unfold withOpnd
  split
  · exact h _
  · exact quiet_stuck _ _

theorem quiet_pred {s : State} {p : Reg} {k : Bool → Out} (h : ∀ v, Quiet s (k v)) : Quiet s (withPred s p k) := by
  unfold withPred
  split
  · exact h _
  · exact quiet_stuck _ _

theorem quiet_set (s : State) (d : Reg) (v : BitVec 64) : Quiet s (s.set d v) := by
  intro t h; cases h; rfl

theorem quiet_put (s : State) (d : Reg) (w : Why) (v : Option (BitVec 64)) : Quiet s (s.put d w v) := by
  cases v with
  | none => exact quiet_stuck _ _
  | some v => exact quiet_set _ _ _

theorem quiet_ld (e : Env) (s : State) (sp : Space) (t : Ty) (ds : List Reg) (a : Addr) :
    Quiet s (execLd e s sp t ds a) := by
  unfold execLd
  split
  · exact quiet_stuck _ _
  · split
    · exact quiet_stuck _ _
    · split
      · exact quiet_stuck _ _
      · intro t h; cases h; exact setRegs_common _ _ _

theorem quiet_st (e : Env) (s : State) (t : Ty) (a : Addr) (vs : List Opnd) :
    Quiet s (execSt e s .param t a vs) := by
  unfold execSt
  split
  · exact quiet_stuck _ _
  · split
    · exact quiet_stuck _ _
    · rename_i p hp
      split
      · exact quiet_stuck _ _
      · split
        · exact quiet_stuck _ _
        · split
          · exact quiet_stuck _ _
          · rename_i s' hw
            intro t h
            cases h
            have hs : ∃ n a, p = .param n a := by
              unfold place at hp
              split at hp
              · cases hp
              · split at hp
                · split at hp
                  · cases hp; exact ⟨_, _, rfl⟩
                  · cases hp
                · cases hp
                · rename_i h1 h2
                  cases hb : a.base with
                  | reg r => exact absurd hb (h2 r rfl)
                  | sym n => exact absurd hb (h1 n rfl)
            obtain ⟨n, a, rfl⟩ := hs
            cases hw
            rfl

theorem quiet_run (e : Env) (s : State) (i : Instr) (h : i.stores = false) : Quiet s (run e s i) := by
  cases i with
  | mov t d a =>
    cases a with
    | sreg r =>
      simp only [run]
      split
      · exact quiet_ask _ _ _
      · exact quiet_with fun _ => quiet_set _ _ _
    | reg r => exact quiet_with fun _ => quiet_set _ _ _
    | imm i => exact quiet_with fun _ => quiet_set _ _ _
    | sym n => exact quiet_with fun _ => quiet_set _ _ _
  | pack d lo hi => exact quiet_with fun _ => quiet_with fun _ => quiet_set _ _ _
  | unpack lo hi a => exact quiet_with fun _ => by intro t h; cases h; rfl
  | un op t d a => exact quiet_with fun _ => quiet_put _ _ _ _
  | bin op t d a b => exact quiet_with fun _ => quiet_with fun _ => quiet_put _ _ _ _
  | tern op t d a b c => exact quiet_with fun _ => quiet_with fun _ => quiet_with fun _ => quiet_put _ _ _ _
  | cvt r dt st d a => exact quiet_with fun _ => quiet_put _ _ _ _
  | setp c t p a b =>
    refine quiet_with fun _ => quiet_with fun _ => ?_
    split
    · intro t h; cases h; rfl
    · exact quiet_stuck _ _
  | selp t d a b p => exact quiet_pred fun _ => quiet_with fun _ => quiet_set _ _ _
  | ld o sp t ds a => exact quiet_ld _ _ _ _ _ _
  | st o sp t a vs =>
    cases sp <;> first | exact quiet_st _ _ _ _ _ | exact nomatch (show true = false from h)
  | cvta sp d a => exact quiet_with fun _ => quiet_put _ _ _ _
  | cvtaTo sp d a => exact quiet_with fun _ => quiet_put _ _ _ _
  | isspacep sp p a => exact quiet_with fun _ => by intro t h; cases h; rfl
  | bra l =>
    simp only [run]
    split
    · intro t h; cases h; rfl
    · exact quiet_stuck _ _
  | exit => intro t h; cases h
  | ret => simp only [run]; split <;> intro t h <;> cases h
  | call r f as =>
    cases f with
    | direct f => exact quiet_ask _ _ _
    | indirect f p => exact quiet_with fun _ => quiet_ask _ _ _
  | barSync i n =>
    cases n with
    | none => exact quiet_with fun _ => quiet_ask _ _ _
    | some n => exact quiet_with fun _ => quiet_with fun _ => quiet_ask _ _ _
  | barWarpSync m => exact quiet_with fun _ => quiet_ask _ _ _
  | fence o => exact quiet_ask _ _ _
  | atom o sp op t d a b c =>
    simp only [run]
    split
    · exact quiet_stuck _ _
    · refine quiet_with fun _ => ?_
      split
      · exact quiet_ask _ _ _
      · exact quiet_with fun _ => quiet_ask _ _ _
  | shflIdx d a l c m => exact quiet_with fun _ => quiet_with fun _ => quiet_with fun _ => quiet_with fun _ => quiet_ask _ _ _
  | voteBallot d p m => exact quiet_pred fun _ => quiet_with fun _ => quiet_ask _ _ _
  | matchAny d a m => exact quiet_with fun _ => quiet_with fun _ => quiet_ask _ _ _
  | activemask d => exact quiet_ask _ _ _
  | nanosleep a => exact quiet_with fun _ => quiet_ask _ _ _
  | stacksave d => exact quiet_ask _ _ _
  | other t => exact quiet_stuck _ _

def Stmt.stores : Stmt → Bool
  | .instr _ i => i.stores
  | _ => false

theorem step_common {e : Env} {s t : State} (h : step e s = .next t) (hs : ∀ x, s.fetch = some x → x.stores = false) :
    t.toCommon = s.toCommon := by
  have q : Quiet s (step e s) := by
    unfold step
    split
    · exact quiet_stuck _ _
    · rename_i i hf
      unfold exec
      split
      · exact quiet_run _ _ _ (hs _ hf)
      · exact quiet_stuck _ _
    · rename_i g i hf
      split
      · refine quiet_pred fun b => ?_
        split
        · unfold exec
          split
          · exact quiet_run _ _ _ (hs _ hf)
          · exact quiet_stuck _ _
        · intro t h; cases h; rfl
      · exact quiet_stuck _ _
    · intro t h; cases h; rfl
    · intro t h; cases h; rfl
  exact q t h

theorem setRegs_kept (s : State) (ds : List Reg) (vs : List (BitVec 64)) :
    (setRegs s ds vs).callers = s.callers ∧ (setRegs s ds vs).fn = s.fn ∧ (setRegs s ds vs).locals = s.locals
      ∧ (setRegs s ds vs).top = s.top ∧ (setRegs s ds vs).sreg = s.sreg ∧ (setRegs s ds vs).loc.mapped = s.loc.mapped
      ∧ (setRegs s ds vs).glob.mapped = s.glob.mapped ∧ (setRegs s ds vs).shr.mapped = s.shr.mapped := by
  induction ds generalizing s vs with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons d ds ih =>
    cases vs with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons v vs => exact ih (s.setReg d v) vs

def Kept (s : State) (o : Out) : Prop := ∀ t, o = .next t →
  t.callers = s.callers ∧ t.fn = s.fn ∧ t.locals = s.locals ∧ t.top = s.top ∧ t.sreg = s.sreg
    ∧ t.loc.mapped = s.loc.mapped ∧ t.glob.mapped = s.glob.mapped ∧ t.shr.mapped = s.shr.mapped

theorem kept_stuck (s : State) (w : Why) : Kept s (.stuck w) := by intro t h; cases h
theorem kept_ask (s u : State) (q : Ask) : Kept s (.ask q u) := by intro t h; cases h

theorem kept_with {e : Env} {s : State} {t : Ty} {a : Opnd} {k : BitVec 64 → Out} (h : ∀ v, Kept s (k v)) :
    Kept s (withOpnd e s t a k) := by
  unfold withOpnd
  split
  · exact h _
  · exact kept_stuck _ _

theorem kept_pred {s : State} {p : Reg} {k : Bool → Out} (h : ∀ v, Kept s (k v)) : Kept s (withPred s p k) := by
  unfold withPred
  split
  · exact h _
  · exact kept_stuck _ _

theorem kept_set (s : State) (d : Reg) (v : BitVec 64) : Kept s (s.set d v) := by
  intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem kept_put (s : State) (d : Reg) (w : Why) (v : Option (BitVec 64)) : Kept s (s.put d w v) := by
  cases v with
  | none => exact kept_stuck _ _
  | some v => exact kept_set _ _ _

theorem kept_ld (e : Env) (s : State) (sp : Space) (t : Ty) (ds : List Reg) (a : Addr) :
    Kept s (execLd e s sp t ds a) := by
  unfold execLd
  split
  · exact kept_stuck _ _
  · split
    · exact kept_stuck _ _
    · split
      · exact kept_stuck _ _
      · intro t h; cases h; exact setRegs_kept _ _ _

theorem stores_mapped {t : Ty} {vs : List (BitVec 64)} : ∀ {m n : Mem} {a : BitVec 64},
    stores m t a vs = some n → n.mapped = m.mapped := by
  induction vs with
  | nil => intro m n a h; cases h; rfl
  | cons v vs ih =>
    intro m n a h
    simp only [stores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m2, h2, h3⟩ := h
    exact (ih h3).trans (Mem.mapped_store h2)

theorem kept_st (e : Env) (s : State) (sp : Space) (t : Ty) (a : Addr) (vs : List Opnd) :
    Kept s (execSt e s sp t a vs) := by
  unfold execSt
  split
  · exact kept_stuck _ _
  · split
    · exact kept_stuck _ _
    · rename_i p hp
      split
      · exact kept_stuck _ _
      · rename_i m hm
        split
        · exact kept_stuck _ _
        · rename_i m' hs
          split
          · exact kept_stuck _ _
          · rename_i s' hw
            intro t h
            cases h
            have hk := stores_mapped hs
            cases p with
            | param n a => cases hw; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | space sp a =>
              cases sp <;> cases hw <;> cases hm <;> first
                | exact ⟨rfl, rfl, rfl, rfl, rfl, hk, rfl, rfl⟩
                | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hk, rfl⟩
                | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk⟩

theorem kept_run (e : Env) (s : State) (i : Instr) : Kept s (run e s i) := by
  cases i with
  | mov t d a =>
    cases a with
    | sreg r =>
      simp only [run]
      split
      · exact kept_ask _ _ _
      · exact kept_with fun _ => kept_set _ _ _
    | reg r => exact kept_with fun _ => kept_set _ _ _
    | imm i => exact kept_with fun _ => kept_set _ _ _
    | sym n => exact kept_with fun _ => kept_set _ _ _
  | pack d lo hi => exact kept_with fun _ => kept_with fun _ => kept_set _ _ _
  | unpack lo hi a => exact kept_with fun _ => by intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | un op t d a => exact kept_with fun _ => kept_put _ _ _ _
  | bin op t d a b => exact kept_with fun _ => kept_with fun _ => kept_put _ _ _ _
  | tern op t d a b c => exact kept_with fun _ => kept_with fun _ => kept_with fun _ => kept_put _ _ _ _
  | cvt r dt st d a => exact kept_with fun _ => kept_put _ _ _ _
  | setp c t p a b =>
    refine kept_with fun _ => kept_with fun _ => ?_
    split
    · intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact kept_stuck _ _
  | selp t d a b p => exact kept_pred fun _ => kept_with fun _ => kept_set _ _ _
  | ld o sp t ds a => exact kept_ld _ _ _ _ _ _
  | st o sp t a vs => exact kept_st _ _ _ _ _ _
  | cvta sp d a => exact kept_with fun _ => kept_put _ _ _ _
  | cvtaTo sp d a => exact kept_with fun _ => kept_put _ _ _ _
  | isspacep sp p a => exact kept_with fun _ => by intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bra l =>
    simp only [run]
    split
    · intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact kept_stuck _ _
  | exit => intro t h; cases h
  | ret => simp only [run]; split <;> intro t h <;> cases h
  | call r f as =>
    cases f with
    | direct f => exact kept_ask _ _ _
    | indirect f p => exact kept_with fun _ => kept_ask _ _ _
  | barSync i n =>
    cases n with
    | none => exact kept_with fun _ => kept_ask _ _ _
    | some n => exact kept_with fun _ => kept_with fun _ => kept_ask _ _ _
  | barWarpSync m => exact kept_with fun _ => kept_ask _ _ _
  | fence o => exact kept_ask _ _ _
  | atom o sp op t d a b c =>
    simp only [run]
    split
    · exact kept_stuck _ _
    · refine kept_with fun _ => ?_
      split
      · exact kept_ask _ _ _
      · exact kept_with fun _ => kept_ask _ _ _
  | shflIdx d a l c m => exact kept_with fun _ => kept_with fun _ => kept_with fun _ => kept_with fun _ => kept_ask _ _ _
  | voteBallot d p m => exact kept_pred fun _ => kept_with fun _ => kept_ask _ _ _
  | matchAny d a m => exact kept_with fun _ => kept_with fun _ => kept_ask _ _ _
  | activemask d => exact kept_ask _ _ _
  | nanosleep a => exact kept_with fun _ => kept_ask _ _ _
  | stacksave d => exact kept_ask _ _ _
  | other t => exact kept_stuck _ _

theorem step_kept {e : Env} {s t : State} (h : step e s = .next t) :
    t.callers = s.callers ∧ t.fn = s.fn ∧ t.locals = s.locals ∧ t.top = s.top ∧ t.sreg = s.sreg
      ∧ t.loc.mapped = s.loc.mapped ∧ t.glob.mapped = s.glob.mapped ∧ t.shr.mapped = s.shr.mapped := by
  have q : Kept s (step e s) := by
    unfold step
    split
    · exact kept_stuck _ _
    · unfold exec
      split
      · exact kept_run _ _ _
      · exact kept_stuck _ _
    · split
      · refine kept_pred fun b => ?_
        split
        · unfold exec
          split
          · exact kept_run _ _ _
          · exact kept_stuck _ _
        · intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact kept_stuck _ _
    · intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro t h; cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact q t h

end Ptx
