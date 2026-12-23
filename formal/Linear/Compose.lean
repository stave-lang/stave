import Linear.Run

open Checked Model

namespace Linear

def Cert.pact (P : Prog) (c : Cert) : Pact :=
  { pre := fun args => ∀ r ∈ c.pre, r.Holds (paramNode args (blockAt P.bs 0).params) }

def Cert.inside (c : Cert) : FnPlan := { entryChecks := c.checks.map (·.inst), entryJumps := c.jumps.map (·.1) }

def Cert.always (c : Cert) : FnPlan := { checks := c.checks.map (·.inst), jumps := c.jumps.map (·.1) }

def Cert.insideAll (c : Cert) : FnPlan := { c.inside with entryCalls := c.calls }

def Cert.alwaysAll (c : Cert) : FnPlan := { c.always with calls := c.calls }

theorem seen_len (x : Val) : lenOf (seen x) = lenOf x := by cases x <;> rfl

theorem paramNode_entry {P : Prog} {args : List Val} {σ₀ : Env} (h₀ : Init P args σ₀)
    (hu : ∀ i j p : Nat, (blockAt P.bs 0).params[i]? = some p → (blockAt P.bs 0).params[j]? = some p → i = j) {n : Node}
    (hk : n.k = ND_VAL ∨ n.k = ND_LEN) :
    paramNode (args.map seen) (blockAt P.bs 0).params n = nodeInt σ₀ n := by
  obtain ⟨B0, hB0, hp, _, rfl⟩ := h₀
  rw [blockAt_of hB0] at *
  unfold paramNode
  split
  · rename_i hi
    have : bindAll B0.params args (fun _ => none) n.a = none := bindAll_notin (List.idxOf?_eq_none_iff.mp hi)
    rcases hk with hk | hk <;> simp [nodeInt, hk, this, ND_VAL, ND_LEN]
  · rename_i i hi
    have hi := idxOf_some hi
    have hil : i < args.length := by
      rw [← hp.1]
      rcases Nat.lt_or_ge i B0.params.length with h | h
      · exact h
      · simp [List.getElem?_eq_none h] at hi
    have hx := List.getElem?_eq_getElem hil
    have hb : bindAll B0.params args (fun _ => none) n.a = some args[i] :=
      bindAll_at hi hx (fun j hj => hu j i _ hj hi)
    simp only [List.getElem?_map, hx, Option.map_some]
    rcases hk with hk | hk
    · simp only [nodeInt, hk, hb, ↓reduceIte]
      cases args[i] <;> rfl
    · simp only [nodeInt, hk, hb, ND_LEN, ND_VAL, seen_len]
      simp

theorem first_params_once {m : Level} {P : Prog} {S : Promises} {c : Cert} (ha : Accepted m P S c) (i j p : Nat)
    (hi : (blockAt P.bs 0).params[i]? = some p) (hj : (blockAt P.bs 0).params[j]? = some p) : i = j := by
  cases hB : P.bs[0]? with
  | none => simp [blockAt, hB] at hi
  | some B =>
    rw [blockAt_of hB] at hi hj
    have h := ha.param 0 B i p hB hi
    rw [ha.param 0 B j p hB hj] at h
    cases h; rfl

theorem first_params_nodup {m : Level} {P : Prog} {S : Promises} {c : Cert} (h : (acceptAt m P S c).val = true) :
    (blockAt P.bs 0).params.Nodup := by
  rw [List.nodup_iff_eq_of_getElem_eq]
  intro i j hi hj e
  exact first_params_once (accepted h) i j _ (List.getElem?_eq_getElem hi) (e ▸ List.getElem?_eq_getElem hj)

theorem pre_rows {m : Level} {P : Prog} {S : Promises} {c : Cert} {args : List Val} {σ₀ : Env} (ha : Accepted m P S c)
    (h₀ : Init P args σ₀) :
    (∀ r ∈ c.pre, r.Holds (paramNode (args.map seen) (blockAt P.bs 0).params)) ↔ RowsHold σ₀ c.pre := by
  have key : ∀ r ∈ c.pre, Lin.eval (paramNode (args.map seen) (blockAt P.bs 0).params) r.terms =
      Lin.eval (nodeInt σ₀) r.terms := by
    intro r hr
    apply eval_congr
    intro t ht
    cases hk : c.blocks[0]? with
    | none => simp [Cert.pre, hk] at hr
    | some k =>
      simp only [Cert.pre, hk, Option.map_some, Option.getD_some] at hr
      exact paramNode_entry h₀ (first_params_once ha) ((ha.rows 0 k hk r hr).2 t ht).1
  constructor
  · intro h r hr
    have := h r hr
    unfold Row.Holds at *
    rw [← key r hr]; exact this
  · intro h r hr
    have := h r hr
    unfold Row.Holds at *
    rw [key r hr]; exact this

set_option linter.unusedVariables false in
theorem accept_fnOk {M : Module} {X : Nat → Pact} {g : Nat} {P : Prog} {c : Cert}
    (h : (accept P c).val = true) (hP : progAt M g = some P) (hd : (blockAt P.bs 0).params.Nodup)
    (hX : X g = c.pact P) : FnOk M X c.inside g P where
  checks := fun _ _ _ q hq => by simp [Cert.inside] at hq
  jumps := fun _ _ _ p hp => by simp [Cert.inside] at hp
  calls := fun _ _ _ q hq => by simp [Cert.inside] at hq
  entryChecks := fun args σ₀ h₀ hpre q hq => by
    rw [hX] at hpre
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact checks_quiet h h₀ ((pre_rows (accepted h) h₀).mp hpre) k hk
  entryJumps := fun args σ₀ h₀ hpre => by
    rw [hX] at hpre
    exact jumps_taken h h₀ ((pre_rows (accepted h) h₀).mp hpre)
  entryCalls := fun _ _ _ _ q hq => by simp [Cert.inside] at hq
  post := fun _ _ _ _ _ => by rw [hX]; trivial

set_option linter.unusedVariables false in
theorem accept_fnOk_always {M : Module} {X : Nat → Pact} {g : Nat} {P : Prog} {c : Cert}
    (h : (accept P c).val = true) (hn : c.pre = []) (hP : progAt M g = some P)
    (hX : ∀ a v, (X g).post a v) : FnOk M X c.always g P where
  checks := fun args σ₀ h₀ q hq => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    exact checks_quiet h h₀ (by rw [hn]; intro r hr; cases hr) k hk
  jumps := fun args σ₀ h₀ => jumps_taken h h₀ (by rw [hn]; intro r hr; cases hr)
  calls := fun _ _ _ q hq => by simp [Cert.always] at hq
  entryChecks := fun _ _ _ _ q hq => by simp [Cert.always] at hq
  entryJumps := fun _ _ _ _ p hp => by simp [Cert.always] at hp
  entryCalls := fun _ _ _ _ q hq => by simp [Cert.always] at hq
  post := fun _ _ _ _ _ => hX _ _

end Linear
