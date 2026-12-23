import Linear.Rows

open Checked Model

namespace Linear

theorem and_val {a b : Timed Bool} : (Timed.and a b).val = true ↔ a.val = true ∧ b.val = true := by
  simp [Timed.and]

theorem of_val {b : Bool} {n : Nat} : (Timed.of b n).val = b := rfl

theorem each_val {α : Type} {l : List α} {f : α → Timed Bool} :
    (Timed.each l f).val = true ↔ ∀ a ∈ l, (f a).val = true := by
  simp [Timed.each]

theorem zip_left {α β : Type} {l : List α} {m : List β} (hl : l.length = m.length) {a : α} (ha : a ∈ l) :
    ∃ b ∈ m, (a, b) ∈ l.zip m := by
  induction l generalizing m with
  | nil => cases ha
  | cons x l ih =>
    cases m with
    | nil => cases hl
    | cons y m =>
      rcases List.mem_cons.mp ha with rfl | h
      · exact ⟨y, by simp, by simp⟩
      · obtain ⟨b, hb, h⟩ := ih (by simpa using hl) h
        exact ⟨b, by simp [hb], by simp [h]⟩

theorem mem_flatFrom {bs : List Block} {k b j : Nat} {B : Block} {I : Inst} (hB : bs[b]? = some B)
    (hI : B.insts[j]? = some I) : (k + b, j, I) ∈ flatFrom k bs := by
  induction bs generalizing k b with
  | nil => simp at hB
  | cons C bs ih =>
    simp only [flatFrom, List.mem_append, List.mem_map]
    cases b with
    | zero =>
      simp at hB; subst hB
      exact .inl ⟨(I, j), List.mem_zipIdx_iff_getElem?.mpr hI, rfl⟩
    | succ b =>
      have := ih (k := k + 1) (b := b) (by simpa using hB)
      rw [show k + 1 + b = k + (b + 1) by omega] at this
      exact .inr this

theorem mem_flat {bs : List Block} {b j : Nat} {B : Block} {I : Inst} (hB : bs[b]? = some B)
    (hI : B.insts[j]? = some I) : (b, j, I) ∈ flat bs := by
  have := mem_flatFrom (k := 0) hB hI
  simpa [flat] using this

theorem mem_paramSites {bs : List Block} {b k p : Nat} {B : Block} (hB : bs[b]? = some B)
    (hp : B.params[k]? = some p) : (b, k, p) ∈ paramSites bs := by
  simp only [paramSites, List.mem_flatMap, List.mem_map]
  exact ⟨(B, b), List.mem_zipIdx_iff_getElem?.mpr hB, (p, k), List.mem_zipIdx_iff_getElem?.mpr hp, rfl⟩

theorem mem_edgesOf {bs : List Block} {b : Nat} {B : Block} {e : Edge} (hB : bs[b]? = some B)
    (he : e ∈ termEdges b B.term) : e ∈ edgesOf bs := by
  simp only [edgesOf, List.mem_flatMap]
  exact ⟨(B, b), List.mem_zipIdx_iff_getElem?.mpr hB, he⟩

theorem mem_retsOf {bs : List Block} {b : Nat} {B : Block} {o : Option Opnd} (hB : bs[b]? = some B)
    (he : B.term = .ret o) : (b, o) ∈ retsOf bs := by
  simp only [retsOf, List.mem_flatMap]
  refine ⟨(B, b), List.mem_zipIdx_iff_getElem?.mpr hB, ?_⟩
  simp [he]

section
variable {c : Cert}

theorem upOf_spec {b d : Nat} (h : upOf c b = some d) : d < b ∧ ∃ k, c.blocks[b]? = some k ∧ k.up = some d := by
  unfold upOf at h
  split at h
  · rename_i e he
    split at h
    · rename_i hlt
      cases h
      obtain ⟨k, hk, hu⟩ := Option.bind_eq_some_iff.mp he
      exact ⟨hlt, k, hk, hu⟩
    · cases h
  · cases h

theorem chainFrom_enough (c : Cert) (b fuel : Nat) (hf : b ≤ fuel) : chainFrom c fuel b = chainFrom c b b := by
  induction b using Nat.strongRecOn generalizing fuel with
  | ind b ih =>
    cases fuel with
    | zero => rw [Nat.le_zero.mp hf]
    | succ fuel =>
      cases b with
      | zero =>
        have : upOf c 0 = none := by
          cases hu : upOf c 0 with
          | none => rfl
          | some d => have := (upOf_spec hu).1; omega
        simp [chainFrom, this]
      | succ b =>
        simp only [chainFrom]
        cases hu : upOf c (b + 1) with
        | none => rfl
        | some d =>
          have := (upOf_spec hu).1
          simp only
          rw [ih d (by omega) fuel (by omega), ih d (by omega) b (by omega)]

theorem chain_eq (c : Cert) (b : Nat) :
    c.chain b = b :: (match upOf c b with | some d => c.chain d | none => []) := by
  unfold Cert.chain
  rw [← chainFrom_enough c b (b + 1) (by omega)]
  simp only [chainFrom]
  cases hu : upOf c b with
  | none => rfl
  | some d =>
    have := (upOf_spec hu).1
    simp only
    rw [chainFrom_enough c d b (by omega)]

theorem chain_tail (c : Cert) (b : Nat) :
    (c.chain b).tail = match upOf c b with | some d => c.chain d | none => [] := by rw [chain_eq]; rfl

theorem chain_self (c : Cert) (b : Nat) : b ∈ c.chain b := by rw [chain_eq]; simp

theorem chain_le {x b : Nat} (h : x ∈ c.chain b) : x ≤ b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rw [chain_eq] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · split at h
      · rename_i d hd
        have := (upOf_spec hd).1
        have := ih d this h
        omega
      · cases h

theorem tail_lt {x b : Nat} (h : x ∈ (c.chain b).tail) : x < b := by
  rw [chain_tail] at h
  split at h
  · rename_i d hd
    have := (upOf_spec hd).1
    have := chain_le h
    omega
  · cases h

theorem chain_cases {x b : Nat} (h : x ∈ c.chain b) : x = b ∨ x ∈ (c.chain b).tail := by
  rw [chain_tail]; rw [chain_eq] at h; exact List.mem_cons.mp h

theorem chain_trans {d b : Nat} (h : d ∈ c.chain b) : ∀ x ∈ c.chain d, x ∈ c.chain b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rcases chain_cases h with rfl | h
    · exact fun _ hx => hx
    · intro x hx
      apply List.mem_of_mem_tail
      rw [chain_tail] at h ⊢
      split at h
      · rename_i e he
        exact ih e (upOf_spec he).1 h x hx
      · cases h

end

theorem viewsOf_some {m : Level} {P : Prog} {S : Promises} {c : Cert} {b : Nat} {V : View} (h : (viewsOf m P S c)[b]? = some V) :
    ∃ B k, P.bs[b]? = some B ∧ c.blocks[b]? = some k ∧ V = viewOf m P S c b B k := by
  simp only [viewsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨B, k⟩, i⟩, ⟨⟨B', k'⟩, h1, h2⟩, rfl⟩ := h
  cases h2
  obtain ⟨hB, hk⟩ := List.getElem?_zip_eq_some.mp h1
  exact ⟨B, k, hB, hk, by simp⟩

theorem viewsOf_get {m : Level} {P : Prog} {S : Promises} {c : Cert} {b : Nat} {B : Block} {k : BlockCert} (hB : P.bs[b]? = some B)
    (hk : c.blocks[b]? = some k) : (viewsOf m P S c)[b]? = some (viewOf m P S c b B k) := by
  have h1 : (P.bs.zip c.blocks)[b]? = some (B, k) := List.getElem?_zip_eq_some.mpr ⟨hB, hk⟩
  simp [viewsOf, List.getElem?_map, List.getElem?_zipIdx, h1]

structure Accepted (m : Level) (P : Prog) (S : Promises) (c : Cert) : Prop where
  len : P.bs.length = c.blocks.length
  inst : ∀ b B j I r, P.bs[b]? = some B → B.insts[j]? = some I → I.res = some r → (indexOf P.bs).inst r = some (b, j)
  kept : ∀ b B j I v, P.bs[b]? = some B → B.insts[j]? = some I → I.args.length ≤ WIDTH → Opnd.val v ∈ I.args →
    (indexOf P.bs).kept b j v = true
  param : ∀ b B k p, P.bs[b]? = some B → B.params[k]? = some p → (indexOf P.bs).param p = some (b, k)
  rows : ∀ b k, c.blocks[b]? = some k → ∀ r ∈ k.inv, r.terms.length ≤ WIDTH ∧
    ∀ t ∈ r.terms, (t.2.k = ND_VAL ∨ t.2.k = ND_LEN) ∧ (indexOf P.bs).kept b 0 t.2.a = true
  products : ∀ b k, c.blocks[b]? = some k → ∀ p ∈ k.products, b ≠ 0 ∧ (indexOf P.bs).kept b 0 p.res = true ∧
    (indexOf P.bs).kept b 0 p.left = true ∧ (indexOf P.bs).kept b 0 p.right = true
  nest : ∀ b k d, c.blocks[b]? = some k → k.up = some d → d < b ∧ closedAt P (indexOf P.bs) c d = true
  steps : ∀ (b : Nat) V, (viewsOf m P S c)[b]? = some V → ∀ s ∈ V.proved, (stepOk m P S V s).val = true
  edges : ∀ b B e, P.bs[b]? = some B → e ∈ termEdges b B.term →
    ∃ k, (edgeOk P (indexOf P.bs) (viewsOf m P S c) e k).val = true
  checks : ∀ k ∈ c.checks, (checkOk P (flat P.bs) (viewsOf m P S c) k).val = true
  jumps : ∀ k ∈ c.jumps, (branchOk P (indexOf P.bs) (viewsOf m P S c) true k).val = true
  never : ∀ k ∈ c.never, (branchOk P (indexOf P.bs) (viewsOf m P S c) false k).val = true
  fits : ∀ k ∈ c.fits, (fitOk P (flat P.bs) (viewsOf m P S c) k).val = true
  calls : ∀ q ∈ c.calls, (callOk P (flat P.bs) (viewsOf m P S c) q).val = true
  post : (postOk P (indexOf P.bs) (edgesOf P.bs) (viewsOf m P S c) c).val = true

theorem rowOk_val {names : Nat → Bool} {r : Row} (h : (rowOk names r).val = true) :
    r.terms.length ≤ WIDTH ∧ ∀ t ∈ r.terms, (t.2.k = ND_VAL ∨ t.2.k = ND_LEN) ∧ names t.2.a = true := by
  simp only [rowOk, and_val, of_val, each_val, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h

theorem accepted {m : Level} {P : Prog} {S : Promises} {c : Cert} (h : (acceptAt m P S c).val = true) : Accepted m P S c := by
  simp only [acceptAt, and_val, of_val, each_val, decide_eq_true_eq] at h
  obtain ⟨hlen, hidx, hnest, hblk, hsteps, helen, hedge, hchk, hjmp, hnev, hfit, hcall, hpost⟩ := h
  simp only [indexOk, and_val, of_val, each_val, decide_eq_true_eq, Bool.and_eq_true] at hidx
  obtain ⟨hflat, hpar⟩ := hidx
  have hview : ∀ (b : Nat) k, c.blocks[b]? = some k → ∃ B, (blockOk (indexOf P.bs) b (viewOf m P S c b B k)).val = true := by
    intro b k hk
    have hb : b < P.bs.length := by
      rw [hlen]
      rcases Nat.lt_or_ge b c.blocks.length with hl | hl
      · exact hl
      · simp [List.getElem?_eq_none hl] at hk
    have hv := viewsOf_get (m := m) (P := P) (S := S) (List.getElem?_eq_getElem hb) hk
    exact ⟨_, hblk (viewOf m P S c b P.bs[b] k, b) (List.mem_zipIdx_iff_getElem?.mpr hv)⟩
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hchk, hjmp, hnev, hfit, hcall, hpost⟩
  · intro b B j I r hB hI hr
    have := (hflat _ (mem_flat hB hI)).1
    simpa [hr] using this
  · intro b B j I v hB hI hl hv
    have := (hflat _ (mem_flat hB hI)).2
    simp only [operandsKept, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at this
    rcases this with h | h
    · omega
    · exact h _ hv
  · intro b B k p hB hp
    exact hpar _ (mem_paramSites hB hp)
  · intro b k hk r hr
    obtain ⟨B, h⟩ := hview b k hk
    simp only [blockOk, and_val, each_val] at h
    exact rowOk_val (h.1 r hr)
  · intro b k hk p hp
    obtain ⟨B, h⟩ := hview b k hk
    simp only [blockOk, and_val, each_val, of_val, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    exact h.2 p hp
  · intro b k d hk hu
    have := hnest (k, b) (List.mem_zipIdx_iff_getElem?.mpr hk)
    simp only [nestOk, hu, of_val, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b V hV s hs
    exact hsteps V (List.mem_of_getElem? hV) s hs
  · intro b B e hB he
    obtain ⟨k, _, hk⟩ := zip_left helen (mem_edgesOf hB he)
    exact ⟨k, hedge _ hk⟩

structure Local (m : Level) (P : Prog) (C : CallRel) (c : Cert) (d n : Nat) (σ : Env) : Prop where
  inv : ∀ k, c.blocks[d]? = some k → RowsHold σ k.inv
  products : ∀ k, c.blocks[d]? = some k → ∀ p ∈ k.products, p.Holds σ
  after : ∀ B j I, P.bs[d]? = some B → j < n → B.insts[j]? = some I → I.args.length ≤ WIDTH → After m P C I σ

structure Good (m : Level) (P : Prog) (C : CallRel) (c : Cert) (b i : Nat) (σ : Env) : Prop where
  typed : Typed P σ
  here : Local m P C c b i σ
  above : ∀ d ∈ (c.chain b).tail, ∀ n, Local m P C c d n σ

theorem take_pairs {α β : Type} {f : α → List β} (hf : ∀ a, (f a).length = 2) (l : List α) (j : Nat) :
    (l.flatMap f).take (2 * j) = (l.take j).flatMap f := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.take_succ_cons]
      rw [List.take_append, hf a, show 2 * (j + 1) - 2 = 2 * j by omega, ih,
        List.take_of_length_le (by rw [hf a]; omega)]

theorem mem_above {α : Type} {P : Prog} {c : Cert} {f : Block → BlockCert → List α} {b : Nat} {x : α}
    (h : x ∈ fromAbove P c f b) : ∃ d ∈ (c.chain b).tail, ∃ B k, P.bs[d]? = some B ∧ c.blocks[d]? = some k ∧ x ∈ f B k := by
  simp only [fromAbove, List.mem_flatMap, List.mem_reverse] at h
  obtain ⟨d, hd, hx⟩ := h
  unfold atBlock at hx
  split at hx
  · rename_i B k hB hk; exact ⟨d, hd, B, k, hB, hk, hx⟩
  · cases hx

theorem before_eq {m : Level} {P : Prog} {S : Promises} {c : Cert} {b : Nat} {B : Block} {k : BlockCert} (j : Nat) :
    (viewOf m P S c b B k).before j = fromAbove P c (ownRows m P S) b ++ (k.inv ++ k.typed.flatMap (rangeRows P) ++
      (B.insts.zipIdx.take j).flatMap (fun p => instRows m P S (k.shown p.2) p.1)) := by
  have hl : (k.inv ++ k.typed.flatMap (rangeRows P)).length = k.inv.length + 2 * k.typed.length := by
    simp only [List.length_append, List.length_flatMap]
    have : (k.typed.map (fun a => (rangeRows P a).length)) = k.typed.map (fun _ => 2) :=
      List.map_congr_left (fun a _ => exactlyTwo_length _)
    rw [this, List.map_const', List.sum_replicate_nat]; omega
  have e1 : ∀ a b c : Nat, a + b + c - a = b + c := by intro a b c; omega
  have e2 : ∀ a c : Nat, a + c - a = c := by intro a c; omega
  simp only [View.before, viewOf, ownRows]
  rw [← hl, List.take_append, List.take_of_length_le (by omega), e1, List.take_append, List.take_of_length_le (by omega), e2,
    take_pairs (f := fun p : Inst × Nat => instRows m P S (k.shown p.2) p.1) (fun a => exactlyTwo_length _)]

theorem own_before {m : Level} {P : Prog} {S : Promises} {c : Cert} {b : Nat} {B : Block} {k : BlockCert} {r : Row}
    (h : r ∈ ownRows m P S B k) : r ∈ (viewOf m P S c b B k).before B.insts.length := by
  rw [before_eq, List.take_of_length_le (by simp)]
  exact List.mem_append.mpr (.inr h)

theorem proveAll_sound {facts goals : List Row} {proofs : List (List Use)} {ρ : Node → Int}
    (h : (proveAll facts goals proofs).val = true) (hf : ∀ r ∈ facts, r.Holds ρ) : ∀ r ∈ goals, r.Holds ρ := by
  simp only [proveAll, and_val, of_val, each_val, decide_eq_true_eq] at h
  intro r hr
  obtain ⟨us, _, hz⟩ := zip_left h.1 hr
  exact prove_sound (h.2 _ hz) hf

theorem proveThrough_sound {facts rows : List Row} {f : Node → Option Affine} {proofs : List (List Use)}
    {ρ ρ' : Node → Int} (h : (proveThrough facts f rows proofs).val = true) (hf : ∀ r ∈ facts, r.Holds ρ)
    (hn : ∀ r ∈ rows, ∀ t ∈ r.terms, ∀ b, f t.2 = some b → b.eval ρ = ρ' t.2) : ∀ r ∈ rows, r.Holds ρ' := by
  simp only [proveThrough, and_val, of_val, each_val, decide_eq_true_eq] at h
  intro r hr
  obtain ⟨us, _, hz⟩ := zip_left h.1 hr
  have := h.2 _ hz
  simp only at this
  split at this
  · rename_i g hg
    simp only [and_val] at this
    split at hg
    · exact (through_holds (hn r hr) hg).mp (prove_sound this.2 hf)
    · cases hg
  · cases this

theorem stepOk_sound {m : Level} {P : Prog} {S : Promises} {V : View} {s : StepCert} {I : Inst} {σ : Env}
    (h : (stepOk m P S V s).val = true) (hI : V.block.insts[s.place]? = some I) (hT : Typed P σ)
    (hf : ∀ r ∈ V.before s.place, r.Holds (nodeInt σ)) : Shown m P S I σ := by
  unfold stepOk at h
  rw [hI] at h
  simp only at h
  split at h
  · rename_i hop
    refine ⟨fun g args ys _ hargs hys => ?_, fun e r he _ => ?_⟩
    · rw [hargs] at h
      simp only [and_val] at h
      exact proveThrough_sound h.2 hf (fun _ _ _ _ _ hn => onArgs_eval hT hys hn)
    · unfold wrapped at he
      split at he
      · split at he
        · simp [hop] at he
        · cases he
      · cases he
  · rename_i hop
    refine ⟨fun g args ys hc => absurd hc hop, fun e r he hr => ?_⟩
    rw [he, hr] at h
    simp only [Option.bind_some] at h
    split at h
    · rename_i e' t he' ht
      cases he'
      simp only [and_val] at h
      have hg := proveAll_sound h.2 hf
      simp only [fitGoals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, atMost_holds,
        eval_number] at hg
      exact ⟨t, ht, by omega, by omega⟩
    · cases h

theorem closed_spec {P : Prog} {ix : Index} {c : Cert} {d : Nat} {B : Block} {k : BlockCert} (h : closedAt P ix c d = true)
    (hB : P.bs[d]? = some B) (hk : c.blocks[d]? = some k) :
    (∀ r ∈ k.inv, ∀ t ∈ r.terms, ix.inside (c.chain d) t.2.a = true) ∧
    (∀ p ∈ k.products, ix.inside (c.chain d) p.res = true ∧ ix.inside (c.chain d) p.left = true ∧
      ix.inside (c.chain d) p.right = true) ∧
    (∀ (j : Nat) I, B.insts[j]? = some I → I.args.length ≤ WIDTH → (∀ v, Opnd.val v ∈ I.args → ix.inside (c.chain d) v = true) ∧
      ∀ r, I.res = some r → ix.inside (c.chain d) r = true) := by
  simp only [closedAt, hB, hk, closed, Bool.and_eq_true, List.all_eq_true, and_assoc, Bool.or_eq_true, decide_eq_true_eq,
    Option.all_eq_true] at h
  refine ⟨h.1, h.2.1, fun j I hI hl => ?_⟩
  rcases h.2.2 I (List.mem_of_getElem? hI) with h | h
  · omega
  · exact ⟨fun v hv => h.1 _ hv, h.2⟩

theorem inside_spec {ix : Index} {chain : List Nat} {v : Nat} (h : ix.inside chain v = true) :
    (∀ b i, ix.inst v = some (b, i) → b ∈ chain) ∧ (∀ b i, ix.param v = some (b, i) → b ∈ chain) := by
  simp only [Index.inside, Bool.and_eq_true, Option.all_eq_true, List.contains_iff_mem] at h
  exact ⟨fun b i e => h.1 _ e, fun b i e => h.2 _ e⟩

section
variable {m : Level} {P : Prog} {S : Promises} {C : CallRel} {c : Cert} {b i : Nat} {σ : Env} {V : View}

theorem tail_closed (ha : Accepted m P S c) {b d : Nat} (h : d ∈ (c.chain b).tail) : closedAt P (indexOf P.bs) c d = true := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    rw [chain_tail] at h
    split at h
    · rename_i e he
      obtain ⟨hlt, k, hk, hu⟩ := upOf_spec he
      rcases chain_cases h with rfl | h
      · exact (ha.nest b k d hk hu).2
      · exact ih e hlt h
    · cases h

theorem Good.at (hg : Good m P C c b i σ) {d n : Nat} (hd : d ∈ c.chain b) (hn : d = b → n ≤ i) : Local m P C c d n σ := by
  rcases chain_cases hd with e | h
  · have := hn e
    subst e
    exact ⟨hg.here.inv, hg.here.products, fun B j I hB hj hI hl => hg.here.after B j I hB (by omega) hI hl⟩
  · exact hg.above d h n

theorem Good.facts_at (hC : Promised S C) (ha : Accepted m P S c) (hg : Good m P C c b i σ) (d : Nat) (hd : d ∈ c.chain b)
    {B : Block} {k : BlockCert} (hB : P.bs[d]? = some B) (hk : c.blocks[d]? = some k) (j : Nat) (hj : d = b → j ≤ i) :
    ∀ r ∈ (viewOf m P S c d B k).before j, r.Holds (nodeInt σ) := by
  induction d using Nat.strongRecOn generalizing B k j with
  | ind d ihd =>
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro r hr
      rw [before_eq] at hr
      simp only [List.mem_append, List.mem_flatMap] at hr
      rcases hr with hr | (hr | ⟨n, _, hr⟩) | ⟨⟨I, q⟩, hI, hr⟩
      · obtain ⟨e, he, B', k', hB', hk', hr⟩ := mem_above hr
        have h1 := tail_lt he
        have h2 := chain_le hd
        exact ihd e h1 (chain_trans hd e (List.mem_of_mem_tail he)) hB' hk' B'.insts.length (by omega) r (own_before hr)
      · exact (hg.at (n := 0) hd (by omega)).inv k hk r hr
      · exact rangeRows_hold hg.typed n r hr
      · obtain ⟨w, hw⟩ := List.mem_iff_getElem?.mp hI
        have hwj : w < j := by
          rcases Nat.lt_or_ge w j with h | h
          · exact h
          · rw [List.getElem?_take] at hw; simp [Nat.not_lt.mpr h] at hw
        rw [List.getElem?_take_of_lt hwj, List.getElem?_zipIdx] at hw
        obtain ⟨I', hI', e⟩ := Option.map_eq_some_iff.mp hw
        simp only [Prod.mk.injEq, Nat.zero_add] at e
        obtain ⟨rfl, rfl⟩ := e
        refine instRows_hold hC hg.typed (fun hl => (hg.at (n := j) hd hj).after B w I' hB hwj hI' hl) (fun hs => ?_) r hr
        obtain ⟨s, hmem, e⟩ := List.any_eq_true.mp hs
        have e := of_decide_eq_true e
        subst e
        exact stepOk_sound (ha.steps d _ (viewsOf_get hB hk) s hmem) hI' hg.typed (ihj s.place hwj (by omega))

theorem Good.facts (hC : Promised S C) (ha : Accepted m P S c) (hg : Good m P C c b i σ) (hV : (viewsOf m P S c)[b]? = some V)
    {j : Nat} (hj : j ≤ i) : ∀ r ∈ V.before j, r.Holds (nodeInt σ) := by
  obtain ⟨B, k, hB, hk, rfl⟩ := viewsOf_some hV
  exact hg.facts_at hC ha b (chain_self c b) hB hk j (fun _ => hj)

theorem own_product (hT : Typed P σ) {d n ref : Nat} {B : Block} {k : BlockCert} (hB : P.bs[d]? = some B)
    (hk : c.blocks[d]? = some k) (hl : Local m P C c d n σ) (hr : ref < k.products.length + n) {p : Product}
    (hp : (ownProducts P B k)[ref]? = some (some p)) : p.Holds σ := by
  unfold ownProducts at hp
  rcases Nat.lt_or_ge ref k.products.length with h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h] at hp
    cases hp
    exact hl.products k hk _ (List.getElem_mem h)
  · rw [List.getElem?_append_right (by simpa using h), List.getElem?_map, List.length_map] at hp
    cases hI : B.insts[ref - k.products.length]? with
    | none => rw [hI] at hp; cases hp
    | some I =>
      rw [hI] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      exact productOf_holds hT (fun hw => hl.after B _ I hB (by omega) hI hw) hp

theorem Good.product (hg : Good m P C c b i σ) (hV : (viewsOf m P S c)[b]? = some V) {j : Nat} (hj : j ≤ i) {ref : Nat}
    {p : Product} (hp : V.product j ref = some p) : p.Holds σ := by
  obtain ⟨B, k, hB, hk, rfl⟩ := viewsOf_some hV
  unfold View.product at hp
  split at hp
  · rename_i hlt
    simp only [viewOf] at hp hlt
    cases hq : (fromAbove P c (ownProducts P) b ++ ownProducts P B k)[ref]? with
    | none => rw [hq] at hp; cases hp
    | some o =>
      rw [hq] at hp
      simp only [Option.join_some] at hp
      subst hp
      rcases Nat.lt_or_ge ref (fromAbove P c (ownProducts P) b).length with h | h
      · rw [List.getElem?_append_left h] at hq
        obtain ⟨d, hd, B', k', hB', hk', hx⟩ := mem_above (List.mem_of_getElem? hq)
        obtain ⟨w, hw⟩ := List.mem_iff_getElem?.mp hx
        exact own_product hg.typed hB' hk' (hg.above d hd (w + 1)) (by omega) hw
      · rw [List.getElem?_append_right h] at hq
        exact own_product hg.typed hB hk (hg.at (n := j) (chain_self c b) (fun _ => hj)) (by omega) hq
  · cases hp

theorem commonFactor_spec {p q : Product} {a d w : Nat} (hp : p.Holds σ) (hq : q.Holds σ)
    (h : commonFactor p q = some (a, d, w)) :
    nodeInt σ (nodeVal p.res) = nodeInt σ (nodeVal a) * nodeInt σ (nodeVal w) ∧
      nodeInt σ (nodeVal q.res) = nodeInt σ (nodeVal d) * nodeInt σ (nodeVal w) := by
  unfold Product.Holds at hp hq
  unfold commonFactor at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i e; cases h; rw [hp, hq]; rw [e]; exact ⟨by first | rfl | exact Int.mul_comm _ _, by first | rfl | exact Int.mul_comm _ _⟩)

theorem scalingOf_sound {j : Nat} {s : ProductStep} {r : Scaling} (hg : Good m P C c b i σ) (hV : (viewsOf m P S c)[b]? = some V)
    (hj : j ≤ i) (h : scalingOf P V j s = some r) (hl : r.lower.Holds (nodeInt σ)) : r.upper.Holds (nodeInt σ) := by
  simp only [scalingOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨p, hp, q, hq, ⟨a, d, w⟩, hc, factor, hf, rfl⟩ := h
  obtain ⟨e1, e2⟩ := commonFactor_spec (hg.product hV hj hp) (hg.product hV hj hq) hc
  have hw : factor.eval (nodeInt σ) = nodeInt σ (nodeVal w) ∧ 0 ≤ nodeInt σ (nodeVal w) := by
    unfold natOpnd at hf
    split at hf
    · rename_i lo hi hr
      split at hf
      · simp only [rangeOf, Option.map_eq_some_iff, Prod.mk.injEq] at hr
        obtain ⟨t, ht, rfl, rfl⟩ := hr
        simp only [intOpnd, ht, Option.map_some, Option.some.injEq] at hf
        subst hf
        have := (intType_range hg.typed ht).1
        exact ⟨eval_one _ _, by omega⟩
      · cases hf
    · cases hf
  rw [atMost_holds, eval_plus, eval_one, eval_number, eval_one, Int.add_zero] at hl
  simp only at hl
  rw [atMost_holds, eval_plus, eval_one, eval_scale, eval_one, hw.1, e1, e2]
  have := Int.mul_le_mul_of_nonneg_right hl hw.2
  rw [Int.add_mul] at this
  omega

theorem before_all {B : Block} (hV : (viewsOf m P S c)[b]? = some V) (hB : P.bs[b]? = some B) :
    V.before B.insts.length = V.facts ∧ V.block = B := by
  obtain ⟨B', k, hB', hk, rfl⟩ := viewsOf_some hV
  rw [hB] at hB'; cases hB'
  rw [before_eq, List.take_of_length_le (by simp)]
  exact ⟨rfl, rfl⟩

theorem rowsWhen_iff {I : Inst} {holds : Bool} {rows : List Row} (hT : Typed P σ) (h : After m P C I σ)
    (hr : rowsWhen P I holds = some rows) :
    ∃ β, (∀ v, I.res = some v → σ v = some (.bool β)) ∧ (β = holds ↔ ∀ r ∈ rows, r.Holds (nodeInt σ)) := by
  unfold rowsWhen at hr
  split at hr
  · rename_i x y hargs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨a, ha, d, hd, hr⟩ := hr
    obtain ⟨xs, hx⟩ := h.args
    rw [hargs] at hx
    obtain ⟨u, w, rfl, hu, hw⟩ := evalArgs_two hx
    have eu := intOpnd_val hT ha hu
    have ew := intOpnd_val hT hd hw
    subst eu ew
    rw [← hargs] at hx
    have key : ∀ β, instSem P.M P.fn I [.int (a.eval (nodeInt σ)), .int (d.eval (nodeInt σ))] = .val (.bool β) →
        ∀ v, I.res = some v → σ v = some (.bool β) := by
      intro β hs v hv
      obtain ⟨r, hr, h'⟩ := h.value hx hs
      rw [hv] at hr; cases hr; exact h'
    split at hr <;> first
      | (cases hr; done)
      | (rename_i hop
         cases hr
         refine ⟨_, key _ (by simp only [instSem, hop]; rfl), ?_⟩
         first
           | (rw [equal_hold]; simp <;> omega)
           | (simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, atMost_holds]
              simp <;> omega))
  · cases hr

theorem compareOf_spec {ix : Index} {B : Block} (hafter : ∀ (j : Nat) I, B.insts[j]? = some I → I.args.length ≤ WIDTH → After m P C I σ)
    {fuel : Nat} {o : Opnd} {holds : Bool} {I : Inst} {holds' : Bool}
    (h : compareOf ix b B.insts fuel o holds = some (I, holds')) :
    ∃ (j : Nat) (v : Nat), B.insts[j]? = some I ∧ I.res = some v ∧ ∀ β, σ v = some (.bool β) →
      ∃ β', condVal P.fn σ o = some β' ∧ (β' = holds ↔ β = holds') := by
  induction fuel generalizing o holds with
  | zero => unfold compareOf at h; cases o <;> cases h
  | succ fuel ih =>
    cases o with
    | val v =>
      unfold compareOf at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨d, j⟩, _, I', hI', h⟩ := h
      simp only at h hI'
      split at h
      · rename_i hv
        split at h
        · rename_i hop
          split at h
          · rename_i x hargs
            obtain ⟨j', v', h1, h2, h3⟩ := ih h
            refine ⟨j', v', h1, h2, fun β hβ => ?_⟩
            obtain ⟨β', h4, h5⟩ := h3 β hβ
            have ha := hafter j I' hI' (by simp [hargs, WIDTH])
            cases x with
            | val w =>
              have hw : σ w = some (.bool β') := condVal_val h4
              have hx : evalArgs P.fn σ I'.args = some [.bool β'] := by
                rw [hargs]; simp [evalArgs, evalO, hw]
              obtain ⟨r, hr, hσ⟩ := ha.value hx (by simp [instSem, hop]; rfl)
              rw [hv.2] at hr; cases hr
              refine ⟨!β', by simp [condVal, hσ], ?_⟩
              rw [← h5]
              cases β' <;> cases holds <;> simp
            | const => unfold compareOf at h; cases fuel <;> cases h
            | str => unfold compareOf at h; cases fuel <;> cases h
            | func => unfold compareOf at h; cases fuel <;> cases h
            | type => unfold compareOf at h; cases fuel <;> cases h
          · cases h
        · cases h
          refine ⟨j, v, hI', hv.2, fun β hβ => ⟨β, by simp [condVal, hβ], Iff.rfl⟩⟩
      · cases h
    | const => unfold compareOf at h; cases h
    | str => unfold compareOf at h; cases h
    | func => unfold compareOf at h; cases h
    | type => unfold compareOf at h; cases h

theorem condRows_iff {ix : Index} {B : Block} {o : Opnd} {holds : Bool} {rows : List Row} (hT : Typed P σ)
    (hafter : ∀ (j : Nat) I, B.insts[j]? = some I → I.args.length ≤ WIDTH → After m P C I σ) (hV : V.block = B)
    (h : condRows P ix b V o holds = some rows) :
    ∃ β, condVal P.fn σ o = some β ∧ (β = holds ↔ ∀ r ∈ rows, r.Holds (nodeInt σ)) := by
  simp only [condRows, Option.bind_eq_some_iff] at h
  obtain ⟨⟨I, holds'⟩, h1, h2⟩ := h
  simp only at h2
  rw [hV] at h1
  have hl : I.args.length ≤ WIDTH := by
    unfold rowsWhen at h2; split at h2
    · rename_i e; simp [e, WIDTH]
    · cases h2
  obtain ⟨j, v, hI, hv, h3⟩ := compareOf_spec hafter h1
  obtain ⟨β, h4, h5⟩ := rowsWhen_iff hT (hafter j I hI hl) h2
  obtain ⟨β', h6, h7⟩ := h3 β (h4 v hv)
  exact ⟨β', h6, h7.trans h5⟩

end

end Linear
