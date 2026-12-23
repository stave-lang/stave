import Model

open Checked Model
open StaveCore (Trap)

namespace Linear

inductive Level where
  | plain
  | full
deriving DecidableEq, Repr

def Products (P : Prog) (s s' : St) : Prop :=
  ∀ b i σ B I x y t r, s = .run b i σ → P.bs[b]? = some B → B.insts[i]? = some I → I.op = .other MUL →
    evalArgs P.fn σ I.args = some [.int x, .int y] → resInt P.M P.fn I = some t → I.res = some r →
    s' = if inR t (x * y) then .run b (i + 1) (upd σ r (some (.int (x * y)))) else .trap .overflow

theorem Exact.products {P : Prog} {s s' : St} (h : Exact P s s') : Products P s s' := by
  intro b i σ B I x y t r e hB hI hop hx ht hr
  have := h b i σ B I MUL x y t r _ e hB hI hop hx ht hr rfl
  rw [this]
  unfold product
  split <;> rfl

def LStep (m : Level) (P : Prog) (C : CallRel) (s s' : St) : Prop :=
  (Step P C s s' ∧ Products P s s') ∧ (m = .full → Exact P s s')

inductive LReach (m : Level) (P : Prog) (C : CallRel) (σ₀ : Env) : St → Prop
  | init : LReach m P C σ₀ (.run 0 0 σ₀)
  | step {s s'} : LReach m P C σ₀ s → LStep m P C s s' → LReach m P C σ₀ s'

section
variable {m : Level} {P : Prog} {C : CallRel} {σ₀ : Env}

theorem lstep_of {s s' : St} (h : XStep P C s s') : LStep m P C s s' := ⟨⟨h.1, Exact.products h.2⟩, fun _ => h.2⟩

theorem lreach_of {s : St} (h : XReach P C σ₀ s) : LReach m P C σ₀ s := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih (lstep_of hs)

theorem full_iff {s : St} : LReach .full P C σ₀ s ↔ XReach P C σ₀ s := by
  refine ⟨fun h => ?_, lreach_of⟩
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih ⟨hs.1.1, hs.2 rfl⟩

theorem lreach_plain {s : St} (h : LReach m P C σ₀ s) : LReach .plain P C σ₀ s := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih ⟨hs.1, fun e => by cases e⟩

end

theorem wrap_in {t : Bool × Nat} (ht : t.2 = 8 ∨ t.2 = 16 ∨ t.2 = 32 ∨ t.2 = 64) (z : Int) : inR t (wrap t z) := by
  obtain ⟨s, w⟩ := t
  simp only at ht
  unfold wrap inR W128.loZ W128.hiZ
  rcases ht with rfl | rfl | rfl | rfl <;> cases s <;> simp <;> omega

theorem wrap_fits {t : Bool × Nat} (ht : t.2 = 8 ∨ t.2 = 16 ∨ t.2 = 32 ∨ t.2 = 64) {z : Int} (h : inR t z) : wrap t z = z := by
  obtain ⟨s, w⟩ := t
  simp only at ht
  unfold inR W128.loZ W128.hiZ at h
  unfold wrap W128.loZ
  rcases ht with rfl | rfl | rfl | rfl <;> cases s <;> simp at h ⊢ <;> omega

theorem quotient_floor {t : Bool × Nat} {x y : Int} (hx : 0 ≤ x) (hy : 0 < y) (h : inR t x) (hl : W128.loZ t.1 t.2 ≤ 0) :
    quotient t x y = .ok (x / y) := by
  have e : x.tdiv y = x / y := Int.tdiv_eq_ediv_of_nonneg hx
  have h1 : 0 ≤ x / y := Int.ediv_nonneg hx (Int.le_of_lt hy)
  have h2 : x / y ≤ x := Int.ediv_le_self _ hx
  unfold quotient
  rw [iteF (by omega), e, iteT ⟨by omega, Int.le_trans h2 h.2⟩]

theorem other_any {M : Module} {fn : Fn} {I : Inst} {n : Nat} {xs : List Val} (h : I.op = .other n) :
    instSem M fn I xs = .any := by
  unfold instSem
  rw [h]

theorem tyInt_width {M : Module} {u : Nat} {t : Bool × Nat} (h : tyInt M u = some t) :
    t.2 = 8 ∨ t.2 = 16 ∨ t.2 = 32 ∨ t.2 = 64 := by
  unfold tyInt at h
  split at h
  · split at h
    · cases h; exact W128.intWidth_cases _
    · cases h
  · cases h

theorem resInt_width {M : Module} {fn : Fn} {I : Inst} {t : Bool × Nat} (h : resInt M fn I = some t) :
    t.2 = 8 ∨ t.2 = 16 ∨ t.2 = 32 ∨ t.2 = 64 := by
  obtain ⟨u, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact tyInt_width h

theorem bind_int {P : Prog} {I : Inst} {r : Nat} {t : Bool × Nat} {z : Int} (h : resInt P.M P.fn I = some t)
    (hr : I.res = some r) (hz : inR t z) : BindOk P r (.int z) := by
  unfold resInt resTy at h
  rw [hr] at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨u, hu, ?_⟩
  unfold tyInt at h
  unfold ValOk
  split at h
  · rename_i q hq
    split at h
    · rename_i htag
      cases h
      rw [hq]
      simp only
      rw [iteT htag]
      exact ⟨z, rfl, hz⟩
    · cases h
  · cases h

theorem word_steps {P : Prog} {C : CallRel} {b i n r : Nat} {σ : Env} {B : Block} {I : Inst} {x y : Int} {t : Bool × Nat}
    {d : Except Trap Int} (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I) (hop : I.op = .other n)
    (hx : evalArgs P.fn σ I.args = some [.int x, .int y]) (ht : resInt P.M P.fn I = some t) (hr : I.res = some r)
    (hd : wordOp n t x y = some d) : XStep P C (.run b i σ) (landed b i σ r d) := by
  refine ⟨.inst hB hI hx ?_, ?_⟩
  · cases d with
    | error k => exact .anyTrap (other_any hop)
    | ok z =>
      refine .anyVal (other_any hop) hr (bind_int ht hr ?_)
      have hw := resInt_width ht
      unfold wordOp at hd
      repeat' split at hd
      all_goals first
        | (cases hd; exact wrap_in hw _)
        | (cases hd; done)
        | (simp only [Option.some.injEq] at hd
           unfold product at hd
           split at hd
           all_goals first
             | (cases hd; done)
             | (cases hd; assumption))
        | (simp only [Option.some.injEq] at hd
           unfold quotient at hd
           repeat' split at hd
           all_goals first
             | (cases hd; done)
             | (cases hd; assumption))
  · intro b' i' σ' B' I' n' x' y' t' r' d' e hB' hI' hop' hx' ht' hr' hd'
    cases e
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    rw [hop] at hop'; cases hop'
    rw [hx] at hx'; cases hx'
    rw [ht] at ht'; cases ht'
    rw [hr] at hr'; cases hr'
    rw [hd] at hd'; cases hd'
    rfl

def QuietAt (m : Level) (P : Prog) (C : CallRel) (σ₀ : Env) (q : Nat) : Prop :=
  ∀ b j I σ xs, (flat P.bs)[q]? = some (b, j, I) → LReach m P C σ₀ (.run b j σ) →
    evalArgs P.fn σ I.args = some xs → instSem P.M P.fn I xs = .unit

def TakenAt (m : Level) (P : Prog) (C : CallRel) (σ₀ : Env) (holds : Bool) (J : List Nat) : Prop :=
  ∀ p ∈ J, ∀ σ c t ta f fa, LReach m P C σ₀ (.run p (blockAt P.bs p).insts.length σ) →
    (blockAt P.bs p).term = .cbr c t ta f fa → condVal P.fn σ c = some holds

def CallsMeetAt (m : Level) (M : Module) (X : Nat → Pact) (P : Prog) (σ₀ : Env) (Q : List Nat) : Prop :=
  ∀ q ∈ Q, ∀ b j I σ, (flat P.bs)[q]? = some (b, j, I) → LReach m P (Keeps X) σ₀ (.run b j σ) →
    ∃ g rest, I.op = .call ∧ I.args = .func g :: rest ∧ (progAt M g).isSome ∧
      ∀ ys, evalArgs P.fn σ rest = some ys → (X g).pre (ys.map seen)

structure FnOkAt (m : Level) (M : Module) (X : Nat → Pact) (p : FnPlan) (g : Nat) (P : Prog) : Prop where
  checks : ∀ args σ₀, Init P args σ₀ → ∀ q ∈ p.checks, QuietAt m P (Keeps X) σ₀ q
  jumps : ∀ args σ₀, Init P args σ₀ → TakenAt m P (Keeps X) σ₀ true p.jumps
  calls : ∀ args σ₀, Init P args σ₀ → CallsMeetAt m M X P σ₀ p.calls
  entryChecks : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) →
    ∀ q ∈ p.entryChecks, QuietAt m P (Keeps X) σ₀ q
  entryJumps : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) → TakenAt m P (Keeps X) σ₀ true p.entryJumps
  entryCalls : ∀ args σ₀, Init P args σ₀ → (X g).pre (args.map seen) → CallsMeetAt m M X P σ₀ p.entryCalls
  post : ∀ args σ₀ v, Init P args σ₀ → LReach m P (Keeps X) σ₀ (.ret v) → (X g).post (args.map seen) (v.map seen)

theorem fnOk_of {m : Level} {M : Module} {X : Nat → Pact} {p : FnPlan} {g : Nat} {P : Prog} (h : FnOkAt m M X p g P) :
    FnOk M X p g P where
  checks := fun a s i q hq b j I σ xs h1 h2 => h.checks a s i q hq b j I σ xs h1 (lreach_of h2)
  jumps := fun a s i p hp σ c t ta f fa h1 => h.jumps a s i p hp σ c t ta f fa (lreach_of h1)
  calls := fun a s i q hq b j I σ h1 h2 => h.calls a s i q hq b j I σ h1 (lreach_of h2)
  entryChecks := fun a s i e q hq b j I σ xs h1 h2 => h.entryChecks a s i e q hq b j I σ xs h1 (lreach_of h2)
  entryJumps := fun a s i e p hp σ c t ta f fa h1 => h.entryJumps a s i e p hp σ c t ta f fa (lreach_of h1)
  entryCalls := fun a s i e q hq b j I σ h1 h2 => h.entryCalls a s i e q hq b j I σ h1 (lreach_of h2)
  post := fun a s v i h1 => h.post a s v i (lreach_of h1)

theorem fnOk_full {M : Module} {X : Nat → Pact} {p : FnPlan} {g : Nat} {P : Prog} (h : FnOk M X p g P) :
    FnOkAt .full M X p g P where
  checks := fun a s i q hq b j I σ xs h1 h2 => h.checks a s i q hq b j I σ xs h1 (full_iff.mp h2)
  jumps := fun a s i p hp σ c t ta f fa h1 => h.jumps a s i p hp σ c t ta f fa (full_iff.mp h1)
  calls := fun a s i q hq b j I σ h1 h2 => h.calls a s i q hq b j I σ h1 (full_iff.mp h2)
  entryChecks := fun a s i e q hq b j I σ xs h1 h2 => h.entryChecks a s i e q hq b j I σ xs h1 (full_iff.mp h2)
  entryJumps := fun a s i e p hp σ c t ta f fa h1 => h.entryJumps a s i e p hp σ c t ta f fa (full_iff.mp h1)
  entryCalls := fun a s i e q hq b j I σ h1 h2 => h.entryCalls a s i e q hq b j I σ h1 (full_iff.mp h2)
  post := fun a s v i h1 => h.post a s v i (full_iff.mp h1)

def both (p q : FnPlan) : FnPlan where
  checks := p.checks ++ q.checks
  jumps := p.jumps ++ q.jumps
  calls := p.calls ++ q.calls
  entryChecks := p.entryChecks ++ q.entryChecks
  entryJumps := p.entryJumps ++ q.entryJumps
  entryCalls := p.entryCalls ++ q.entryCalls

theorem plans_add {m : Level} {M : Module} {X : Nat → Pact} {p q : FnPlan} {g : Nat} {P : Prog}
    (h : FnOkAt m M X p g P) (k : FnOkAt m M X q g P) : FnOkAt m M X (both p q) g P where
  checks := fun a s i n hn => (List.mem_append.mp hn).elim (h.checks a s i n) (k.checks a s i n)
  jumps := fun a s i n hn => (List.mem_append.mp hn).elim (h.jumps a s i n) (k.jumps a s i n)
  calls := fun a s i n hn => (List.mem_append.mp hn).elim (h.calls a s i n) (k.calls a s i n)
  entryChecks := fun a s i r n hn => (List.mem_append.mp hn).elim (h.entryChecks a s i r n) (k.entryChecks a s i r n)
  entryJumps := fun a s i r n hn => (List.mem_append.mp hn).elim (h.entryJumps a s i r n) (k.entryJumps a s i r n)
  entryCalls := fun a s i r n hn => (List.mem_append.mp hn).elim (h.entryCalls a s i r n) (k.entryCalls a s i r n)
  post := h.post

end Linear
