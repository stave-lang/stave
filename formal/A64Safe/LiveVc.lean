import A64Safe.ConstVc
import A64Safe.OutVcOk
import A64Safe.TabBody
import A64Safe.TlsEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Live := List (BitVec 64 × BitVec 64)

def Live.bufs (γ : Live) : Bufs := γ.map fun e => (e.1, e.2.toNat)

def OneOf (a : BitVec 64) : Live → Prop
  | [] => a = 0#64
  | e :: t => a = e.1 ∨ OneOf a t

def ZapP (a : BitVec 64) : Live → (Live → Prop) → Prop
  | [], k => k []
  | e :: t, k => ∀ p q : BitVec 64, (e.1 = a → p = 0#64 ∧ q = 0#64) → (¬ e.1 = a → p = e.1 ∧ q = e.2) → ZapP a t fun r => k ((p, q) :: r)

def FreesP (D : Deal) (vs : List Got) (γ : Live) (k : Live → Prop) : Prop :=
  match D.frees with
  | none => k γ
  | some i => match argAt vs i with
    | .val (.x a) => OneOf a γ ∧ ZapP a γ k
    | _ => False

def FarP (v : BitVec 64) (n : Nat) : Bufs → Prop
  | [] => True
  | b :: t => (0 < n → 0 < b.2 → b.2 ≤ (v - b.1).toNat ∧ n ≤ (b.1 - v).toNat) ∧ FarP v n t

def Live.put (γ : Live) (at_ : Option Nat) (e : BitVec 64 × BitVec 64) : Live :=
  match at_ with
  | some i => γ.set i e
  | none => γ

def NewP (B : Bufs) (D : Deal) (vs : List Got) (js : List (Nat × Nat)) (at_ : Option Nat) (γ : Live) (v : BitVec 64) (k : Live → Prop) : Prop :=
  match D.back with
  | .fresh s => ∀ w : BitVec 64, (v = 0#64 → w = 0#64) →
      (¬ v = 0#64 → w.toNat = sizeN vs js s ∧ v.toNat + w.toNat < 2 ^ 64 ∧ FarP v w.toNat (B ++ γ.bufs)) → k (γ.put at_ (v, w))
  | _ => k γ

def moves (D : Deal) : Bool :=
  match D.frees, D.back with
  | some _, .fresh _ => true
  | _, _ => false

structure Fix where
  tabs : Bufs := []
  words : Fields := []

def Fix.all (T : Fix) : Bufs := T.tabs ++ T.words.map fun e => (e.1, 8)

def OffTabs (n : Nat) (a : BitVec 64) : Bufs → Prop
  | [] => True
  | p :: t => (p.2 ≤ (a - p.1).toNat ∧ n ≤ (p.1 - a).toNat) ∧ OffTabs n a t

def StoreTabP (T : Fix) (n : Nat) (a : BitVec 64) (k : Prop) : Prop :=
  match T.all with
  | [] => k
  | p :: t => OffTabs n a (p :: t) ∧ k

def TabKeepP (vs : List Got) (js : List (Nat × Nat)) (T : Fix) (l : List Span) : Prop :=
  match T.all with
  | [] => True
  | _ :: _ => go l
where
  go : List Span → Prop
    | [] => True
    | p :: t => (match p.wr with
      | true => AskP vs js p fun a n => OffTabs n a T.all
      | false => True) ∧ go t

def DealL (B : Bufs) (Z : Zeros) (T : Fix) (at_ : Option Nat) (D : Deal) (vs : List Got) (γ : Live) (k : Live → BitVec 64 → BitVec 64 → Prop) : Prop :=
  CellsP (B ++ γ.bufs) T.words vs vs D.cells fun vs => match fitD D vs && !moves D with
  | false => False
  | true => StrsP Z vs D.strs [] fun js =>
      ReadP (B ++ γ.bufs) vs js D.spans ∧ ClearP vs js D.spans D.apart ∧ TidyP D vs js [] Z ∧ TabKeepP vs js T D.spans ∧
      FreesP D vs γ fun γ' => match D.gone with
        | true => True
        | false => ∀ v d : BitVec 64, BackP vs js v (NewP B D vs js at_ γ' v fun γ'' => k γ'' v d) D.back

def MovesL (B : Bufs) (Z : Zeros) (T : Fix) (S : List (Nat × Nat)) (K : Live → Nat → Env → Prop) (l : List Move) (γ : Live) (n : Nat) (ρ : Env) : Prop :=
  match l with
  | [] => K γ n ρ
  | .bind w r :: t => ∀ v : BitVec w.bits, RhsP ρ w v (MovesL B Z T S K t γ (n + 1) (ρ.set n (Val.mk w v))) r
  | .load _ l a :: t => InBufs l.mw.bytes (a.ev ρ .x) (B ++ γ.bufs) ∧
      ∀ v : BitVec l.wd.bits, LoadFieldP T.words l (a.ev ρ .x) v (LoadTabP T.tabs l (a.ev ρ .x) v (FitsP l v.toNat (LoadZeroP Z l (a.ev ρ .x) v (MovesL B Z T S K t γ (n + 1) (ρ.set n (Val.mk l.wd v))))))
  | .store _ mw a _ _ :: t => InBufs mw.bytes (a.ev ρ .x) (B ++ γ.bufs) ∧ StoreTabP T mw.bytes (a.ev ρ .x) (StoreZeroP Z mw.bytes (a.ev ρ .x) (MovesL B Z T S K t γ n ρ))
  | .ask _ _ :: t =>
    match Z with
    | [] => ∀ v d : BitVec 64, MovesL B [] T S K t γ (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d))
    | _ => False
  | .deal pc _ D _ as :: t => DealL B Z T (S.lookup pc) D (as.map (Given.ev ρ)) γ fun γ' v d => MovesL B Z T S K t γ' (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d))
  | .live _ a :: t => ¬ a.ev ρ .x = 0#64 ∧ MovesL B Z T S K t γ n ρ
  | .fop w _ _ :: t => ∀ v : BitVec w.bits, MovesL B Z T S K t γ (n + 1) (ρ.set n (Val.mk w v))
  | .free :: t => ∀ v : BitVec 64, MovesL B Z T S K t γ (n + 1) (ρ.set n (.x v))

def BlkL (B : Bufs) (Z : Zeros) (T : Fix) (S : List (Nat × Nat)) (I : Live → Nat → List Val → Prop) (b : Blk) (γ : Live) (as : List Val) : Prop :=
  MovesL B Z T S (fun γ n ρ => BodyT (B ++ γ.bufs) (I γ) T.tabs b.body n ρ T.words Z) b.moves γ as.length (envOf as)

def LiveOk (B : Bufs) : Live → Prop
  | [] => True
  | e :: t => (e.1.toNat + e.2.toNat < 2 ^ 64 ∧ FarP e.1 e.2.toNat (B ++ Live.bufs t)) ∧ LiveOk B t

def HeapHold (W : Bufs) (M : Mem) (hp : HeapB) : Prop :=
  (∀ e, e ∈ hp → (∀ x : BitVec 64, (x - e.1).toNat < e.2 → (M x).isSome = true) ∧
    ∀ b, b ∈ W → ∀ x : BitVec 64, (x - b.1).toNat < b.2 → ¬ (x - e.1).toNat < e.2) ∧
  ∀ e, e ∈ hp → ∀ f, f ∈ hp → e.1 = f.1 ∨ ∀ x : BitVec 64, (x - e.1).toNat < e.2 → ¬ (x - f.1).toNat < f.2

def LiveIn (γ : Live) (hp : HeapB) : Prop :=
  ∀ e, e ∈ γ → (e.1 = 0#64 ∨ ∃ m, (e.1, m) ∈ hp) ∧ (e.2 = 0#64 ∨ ∃ m, (e.1, m) ∈ hp ∧ e.2.toNat ≤ m)

def Tables (T : Fix) (R : Mem) : Prop :=
  (∀ p, p ∈ T.all → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → (R x).isSome = true) ∧ FieldsHold T.words R ∧
    ∀ p, p ∈ T.tabs → ∀ a v : BitVec 64, (a - p.1).toNat + 8 ≤ p.2 → (a - p.1).toNat % 8 = 0 → dwordAt R a = some v → ¬ v = 0#64

def Holds1 (T : Fix) (R M : Mem) : Prop := ∀ p, p ∈ T.all → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → M x = R x

def Still (T : Fix) (R : Mem) (ans : List Answer) : Prop :=
  ∀ a, a ∈ ans → ∀ p, p ∈ T.all → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → ∀ b, R x = some b → a.m x = b

variable {M z : Mem} {vs : List Got} {js : List (Nat × Nat)} {D : Deal} {B W : Bufs} {T : Fix} {R : Mem} {Z : Zeros} {γ : Live} {hp : HeapB}

theorem covers_live (hc : Covers B M) (hw : HeapHold W M hp) (hl : LiveIn γ hp) : Covers (B ++ γ.bufs) M := by
  intro b hb x hx
  rcases List.mem_append.1 hb with hb | hb
  · exact hc b hb x hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    dsimp only at hx
    rcases (hl e he).2 with h | ⟨m, h1, h2⟩
    · rw [h] at hx
      exact absurd hx (Nat.not_lt_zero _)
    · exact (hw.1 _ h1).1 x (Nat.lt_of_lt_of_le hx h2)

theorem covers_left {C : Bufs} (h : Covers (B ++ C) M) : Covers B M := fun b hb => h b (List.mem_append_left _ hb)

theorem heap_same {M' : Mem} (h : ∀ x, (M x).isSome = true → (M' x).isSome = true) (hw : HeapHold W M hp) : HeapHold W M' hp :=
  ⟨fun e he => ⟨fun x hx => h x ((hw.1 e he).1 x hx), (hw.1 e he).2⟩, hw.2⟩

theorem oneOf_mem {a : BitVec 64} : ∀ {γ : Live}, OneOf a γ → a = 0#64 ∨ ∃ e, e ∈ γ ∧ a = e.1
  | [], h => .inl h
  | e :: t, h => by
    rcases h with h | h
    · exact .inr ⟨e, List.mem_cons_self, h⟩
    · rcases oneOf_mem h with h | ⟨f, h1, h2⟩
      · exact .inl h
      · exact .inr ⟨f, List.mem_cons_of_mem _ h1, h2⟩

def zap (a : BitVec 64) (γ : Live) : Live := γ.map fun e => if e.1 = a then (0#64, 0#64) else e

theorem zap_use {a : BitVec 64} : ∀ {γ : Live} {k : Live → Prop}, ZapP a γ k → k (zap a γ)
  | [], _, h => h
  | e :: t, k, h => by
    have h1 := h (if e.1 = a then (0#64, 0#64) else e).1 (if e.1 = a then (0#64, 0#64) else e).2
      (fun he => by rw [ite_eq_left he]; exact ⟨rfl, rfl⟩) (fun he => by rw [ite_eq_right he]; exact ⟨rfl, rfl⟩)
    exact zap_use (k := fun r => k ((if e.1 = a then (0#64, 0#64) else e) :: r)) h1

theorem farP_iff {v : BitVec 64} {n : Nat} : ∀ {W : Bufs}, FarP v n W ↔ ∀ b, b ∈ W → 0 < n → 0 < b.2 → b.2 ≤ (v - b.1).toNat ∧ n ≤ (b.1 - v).toNat
  | [] => ⟨fun _ b hb => (by cases hb), fun _ => True.intro⟩
  | c :: t => ⟨fun h b hb => (List.mem_cons.1 hb).elim (fun hb => hb ▸ h.1) (farP_iff.1 h.2 b),
      fun h => ⟨h c List.mem_cons_self, farP_iff.2 fun b hb => h b (List.mem_cons_of_mem _ hb)⟩⟩

theorem good_set {v w : BitVec 64} : ∀ {γ : Live} {i : Nat}, LiveOk B γ → v.toNat + w.toNat < 2 ^ 64 → FarP v w.toNat (B ++ γ.bufs) → LiveOk B (γ.set i (v, w))
  | [], _, _, _, _ => True.intro
  | e :: t, 0, h, hw, hf => ⟨⟨hw, farP_iff.2 fun b hb => farP_iff.1 hf b ((List.mem_append.1 hb).elim (fun h => List.mem_append_left _ h)
      fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩, h.2⟩
  | e :: t, i + 1, h, hw, hf => by
    refine ⟨⟨h.1.1, farP_iff.2 fun b hb => ?_⟩, good_set h.2 hw (farP_iff.2 fun b hb => farP_iff.1 hf b ((List.mem_append.1 hb).elim
      (fun h => List.mem_append_left _ h) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)))⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact farP_iff.1 h.1.2 b (List.mem_append_left _ hb)
    · obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hb
      rcases List.mem_or_eq_of_mem_set hf' with hf' | rfl
      · exact farP_iff.1 h.1.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨f, hf', rfl⟩))
      · intro h1 h2
        have h3 := farP_iff.1 hf (e.1, e.2.toNat) (List.mem_append_right _ List.mem_cons_self) h2 h1
        exact ⟨h3.2, h3.1⟩

theorem good_zap {a : BitVec 64} : ∀ {γ : Live}, LiveOk B γ → LiveOk B (zap a γ)
  | [], _ => True.intro
  | e :: t, h => by
    refine ⟨?_, good_zap h.2⟩
    dsimp only
    split
    · exact ⟨by decide, farP_iff.2 fun b _ h1 => absurd h1 (Nat.lt_irrefl _)⟩
    · refine ⟨h.1.1, farP_iff.2 fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact farP_iff.1 h.1.2 b (List.mem_append_left _ hb)
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hb
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        by_cases h0 : g.1 = a
        · rw [ite_eq_left h0]
          exact fun _ h2 => absurd h2 (Nat.lt_irrefl _)
        · rw [ite_eq_right h0]
          exact farP_iff.1 h.1.2 _ (List.mem_append_right _ (List.mem_map.2 ⟨g, hg, rfl⟩))

theorem good_put {i : Option Nat} {v w : BitVec 64} (h : LiveOk B γ) (hw : v.toNat + w.toNat < 2 ^ 64) (hf : FarP v w.toNat (B ++ γ.bufs)) : LiveOk B (γ.put i (v, w)) := by
  unfold Live.put
  split
  · exact good_set h hw hf
  · exact h

theorem good_nil : ∀ {n : Nat}, LiveOk B (List.replicate n (0#64, 0#64))
  | 0 => True.intro
  | _ + 1 => ⟨⟨by decide, farP_iff.2 fun _ _ h1 => absurd h1 (Nat.lt_irrefl _)⟩, good_nil⟩

theorem blockOf_mem {p : BitVec 64} {n : Nat} (h : blockOf hp p = some n) : (p, n) ∈ hp := by
  unfold blockOf at h
  cases hf : hp.find? fun b => b.1 == p with
  | none => rw [hf] at h; cases h
  | some b =>
    rw [hf] at h
    have h1 := List.mem_of_find?_eq_some hf
    have h2 := List.find?_some hf
    have h3 : b.1 = p := beq_iff_eq.1 h2
    cases h
    rw [← h3]
    exact h1

theorem blockOf_some {p : BitVec 64} {n : Nat} (h : (p, n) ∈ hp) : (blockOf hp p).isSome = true := by
  unfold blockOf
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(p, n), h, beq_iff_eq.2 rfl⟩

theorem far_of {v : BitVec 64} {n : Nat} (hn : ∀ x : BitVec 64, (x - v).toNat < n → M x = none) : ∀ {W : Bufs}, Covers W M → FarP v n W
  | [], _ => True.intro
  | b :: t, hc => by
    refine ⟨fun h1 h2 => ⟨Nat.le_of_not_lt fun h => ?_, Nat.le_of_not_lt fun h => ?_⟩, far_of hn fun c hb => hc c (List.mem_cons_of_mem _ hb)⟩
    · have h3 := hc b List.mem_cons_self v h
      rw [hn v (by rw [BitVec.sub_self]; exact h1)] at h3
      cases h3
    · have h3 := hc b List.mem_cons_self b.1 (by rw [BitVec.sub_self]; exact h2)
      rw [hn b.1 h] at h3
      cases h3

theorem lend_keep_dom {a : Answer} {x : BitVec 64} (hf : inBlock (D.freed hp vs a.r) x = false) (hx : (M x).isSome = true) : (D.lend M z hp vs a x).isSome = true := by
  unfold Deal.lend
  split
  · rfl
  · rw [hf]
    simpa only [Bool.false_eq_true, ite_false, Option.isSome_map] using hx

theorem said_fresh {s : Size} {r : BitVec 64} (hb : D.back = .fresh s) (hs : D.back.said M z vs r = true) (h0 : ¬ r = 0#64) :
    r.toNat + s.ev M z vs 0 < 2 ^ 64 ∧ ∀ x : BitVec 64, (x - r).toNat < s.ev M z vs 0 → M x = none := by
  rw [hb] at hs
  unfold Back.said at hs
  dsimp only at hs
  rw [Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with hs | hs
  · exact absurd (beq_iff_eq.1 hs) h0
  · refine ⟨Nat.le_of_ble_eq_true hs.1, fun x hx => ?_⟩
    have h1 := (noneIn_iff _ _).1 hs.2 _ hx
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show r + (x - r) = x by bv_omega] at h1

theorem freed_of {i : Nat} {a r : BitVec 64} (hf : D.frees = some i) (ha : argAt vs i = .val (.x a)) (hm : moves D = false) :
    D.freed hp vs r = if a = 0#64 then none else (blockOf hp a).map fun n => (a, n) := by
  unfold Deal.freed moves at *
  rw [hf] at hm ⊢
  dsimp only
  rw [ha]
  cases hb : D.back with
  | fresh s => rw [hb] at hm; cases hm
  | _ =>
    dsimp only
    by_cases h0 : a = 0#64
    · rw [ite_eq_left h0, ite_eq_left (beq_iff_eq.2 h0)]
    · rw [ite_eq_right h0, ite_eq_right fun h => h0 (beq_iff_eq.1 h)]

theorem freed_none {r : BitVec 64} (hf : D.frees = none) : D.freed hp vs r = none := by
  unfold Deal.freed
  rw [hf]

structure Goes (D : Deal) (vs : List Got) (hp : HeapB) (γ γ' : Live) : Prop where
  ok : D.freesOk hp vs = true
  freed : ∀ r b, D.freed hp vs r = some b → b ∈ hp
  same : ∀ r r', D.freed hp vs r = D.freed hp vs r'
  live : ∀ e, e ∈ γ' → e = (0#64, 0#64) ∨ (e ∈ γ ∧ ∀ r b, D.freed hp vs r = some b → ¬ e.1 = b.1)

theorem frees_use {k : Live → Prop} (hl : LiveIn γ hp) (hm : moves D = false) (h : FreesP D vs γ k) : ∃ γ', k γ' ∧ (LiveOk B γ → LiveOk B γ') ∧ Goes D vs hp γ γ' := by
  unfold FreesP at h
  split at h
  · rename_i hf
    refine ⟨γ, h, id, by unfold Deal.freesOk; rw [hf], fun r b hb => ?_, fun r r' => ?_, fun e he => .inr ⟨he, fun r b hb => ?_⟩⟩
    · rw [freed_none hf] at hb; cases hb
    · rw [freed_none hf, freed_none hf]
    · rw [freed_none hf] at hb; cases hb
  · rename_i i hf
    split at h
    · rename_i a ha
      refine ⟨zap a γ, zap_use h.2, good_zap, ?_, fun r b hb => ?_, fun r r' => ?_, fun e he => ?_⟩
      · unfold Deal.freesOk
        rw [hf]
        dsimp only
        rw [ha]
        dsimp only
        rw [Bool.or_eq_true]
        rcases oneOf_mem h.1 with h0 | ⟨e, he, h1⟩
        · exact .inl (beq_iff_eq.2 h0)
        · rcases (hl e he).1 with h2 | ⟨m, h2⟩
          · exact .inl (beq_iff_eq.2 (h1.trans h2))
          · rw [← h1] at h2
            exact .inr (blockOf_some h2)
      · rw [freed_of hf ha hm] at hb
        split at hb
        · cases hb
        · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.1 hb
          rw [← h2]
          exact blockOf_mem h1
      · rw [freed_of hf ha hm, freed_of hf ha hm]
      · obtain ⟨f, h1, h2⟩ := List.mem_map.1 he
        by_cases hfa : f.1 = a
        · rw [ite_eq_left hfa] at h2
          exact .inl h2.symm
        · rw [ite_eq_right hfa] at h2
          subst h2
          refine .inr ⟨h1, fun r b hb => ?_⟩
          rw [freed_of hf ha hm] at hb
          split at hb
          · cases hb
          · obtain ⟨n, _, h2⟩ := Option.map_eq_some_iff.1 hb
            rw [← h2]
            exact hfa
    · cases h

theorem freed_off {r : BitVec 64} {γ' : Live} (hw : HeapHold W M hp) (hg : Goes D vs hp γ γ') {b : BitVec 64 × Nat} (hb : b ∈ W) {x : BitVec 64} (hx : (x - b.1).toNat < b.2) :
    inBlock (D.freed hp vs r) x = false := by
  cases hf : D.freed hp vs r with
  | none => rfl
  | some c =>
    have h1 := (hw.1 c (hg.freed r c hf)).2 b hb x hx
    unfold inBlock
    exact Bool.eq_false_iff.2 fun h => h1 (Nat.le_of_ble_eq_true h)

theorem lend_same_at {a : Answer} (hs : D.back.said M z vs a.r = true) (ht : D.tidy = true) {x : BitVec 64} {b : BitVec 8}
    (hf : inBlock (D.freed hp vs a.r) x = false) (hx : M x = some b) (hn : (D.writes M z vs a.r).any (lentHit x) = false) : D.lend M z hp vs a x = some b := by
  unfold Deal.lend
  have h1 : inBlock (D.given M z vs a.r) x = false := by
    rw [← Bool.not_eq_true]
    intro h
    unfold Deal.given at h
    split at h
    · rename_i s hb
      split at h
      · cases h
      · rename_i h0
        have h2 := (said_fresh hb hs fun h => h0 (beq_iff_eq.2 h)).2 x (Nat.le_of_ble_eq_true h)
        rw [h2] at hx
        cases hx
    · cases h
  rw [h1, hf, hx, ht, hn]
  rfl

theorem lend_zeros {a : Answer} {γ' : Live} (hk : Knows M z vs js D) (hs : D.back.said M z vs a.r = true) (h : TidyP D vs js [] Z) (hZ : ZerosHold Z M)
    (hw : HeapHold W M hp) (hWZ : ∀ p, p ∈ Z → p ∈ W) (hg : Goes D vs hp γ γ') : ZerosHold Z (D.lend M z hp vs a) := by
  cases Z with
  | nil => exact fun p hp => (by cases hp)
  | cons q Z =>
    unfold TidyP at h
    dsimp only at h
    split at h
    · rename_i ht
      intro p hpZ
      refine ⟨(hZ p hpZ).1, fun x hx => lend_keep_dom (freed_off hw hg (hWZ p hpZ) hx) ((hZ p hpZ).2.1 x hx), fun h0 => ?_⟩
      have h1 := (hZ p hpZ).2.2 h0
      have hlt : (p.1 + BitVec.ofNat 64 (p.2 - 1) - p.1).toNat < p.2 := by
        have := (hZ p hpZ).1
        bv_omega
      refine lend_same_at hs ht (freed_off hw hg (hWZ p hpZ) hlt) h1 (Bool.eq_false_iff.2 fun hc => ?_)
      obtain ⟨a', n, _, h2, h3⟩ := keep_out hk D.spans (fun _ h => h) h hc
      have h4 := offZ_at h2 p hpZ h0
      omega
    · cases h

theorem kept_mem {r : BitVec 64} {e : BitVec 64 × Nat} (h : e ∈ (match D.freed hp vs r with | some (p, _) => hp.filter fun (b : BitVec 64 × Nat) => b.1 != p | none => hp)) :
    e ∈ hp ∧ ∀ b, D.freed hp vs r = some b → ¬ e.1 = b.1 := by
  split at h
  · rename_i p n hf
    have h1 := List.mem_filter.1 h
    refine ⟨h1.1, fun b hb => ?_⟩
    rw [hf] at hb
    cases hb
    exact fun hh => by
      have h2 := h1.2
      rw [hh] at h2
      simp at h2
  · rename_i hf
    exact ⟨h, fun b hb => by rw [hf] at hb; cases hb⟩

theorem mem_kept {r : BitVec 64} {e : BitVec 64 × Nat} (h : e ∈ hp) (hn : ∀ b, D.freed hp vs r = some b → ¬ e.1 = b.1) :
    e ∈ (match D.freed hp vs r with | some (p, _) => hp.filter fun (b : BitVec 64 × Nat) => b.1 != p | none => hp) := by
  split
  · rename_i p n hf
    exact List.mem_filter.2 ⟨h, bne_iff_ne.2 (hn _ hf)⟩
  · exact h

theorem lend_heap {a : Answer} {γ' : Live} (hs : D.back.said M z vs a.r = true) (hw : HeapHold W M hp) (hcW : Covers W M) (hg : Goes D vs hp γ γ') :
    HeapHold W (D.lend M z hp vs a) (D.heap M z hp vs a) := by
  have old {e : BitVec 64 × Nat} (he : e ∈ hp) (hn : ∀ b, D.freed hp vs a.r = some b → ¬ e.1 = b.1) (x : BitVec 64) (hx : (x - e.1).toNat < e.2) :
      (D.lend M z hp vs a x).isSome = true := by
    refine lend_keep_dom ?_ ((hw.1 e he).1 x hx)
    cases hf : D.freed hp vs a.r with
    | none => rfl
    | some c =>
      rcases hw.2 e he c (hg.freed _ c hf) with h1 | h1
      · exact absurd h1 (hn c hf)
      · exact Bool.eq_false_iff.2 fun h => h1 x hx (Nat.le_of_ble_eq_true h)
  unfold Deal.heap
  dsimp only
  cases hv : D.given M z vs a.r with
  | none =>
    dsimp only
    refine ⟨fun e he => ?_, fun e he f hf => hw.2 e (kept_mem he).1 f (kept_mem hf).1⟩
    exact ⟨old (kept_mem he).1 (kept_mem he).2, (hw.1 e (kept_mem he).1).2⟩
  | some b =>
    dsimp only
    have hb : ∀ x : BitVec 64, (x - b.1).toNat < b.2 → M x = none := by
      unfold Deal.given at hv
      split at hv
      · rename_i s hback
        split at hv
        · cases hv
        · rename_i h0
          cases hv
          exact (said_fresh hback hs fun h => h0 (beq_iff_eq.2 h)).2
      · cases hv
    have no {x : BitVec 64} (hx : (x - b.1).toNat < b.2) (h : (M x).isSome = true) : False := by
      rw [hb x hx] at h
      cases h
    refine ⟨fun e he => ?_, fun e he f hf => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨fun x hx => ?_, fun c hc x hx h => no h (hcW c hc x hx)⟩
        unfold Deal.lend
        rw [hv, ite_eq_left (show inBlock (some e) x = true from Nat.ble_eq_true_of_le hx)]
        rfl
      · exact ⟨old (kept_mem he).1 (kept_mem he).2, (hw.1 e (kept_mem he).1).2⟩
    · rcases List.mem_cons.1 he with rfl | he' <;> rcases List.mem_cons.1 hf with rfl | hf'
      · exact .inl rfl
      · have h1 := (kept_mem hf').1
        exact .inr fun x hx h => no hx ((hw.1 f h1).1 x h)
      · have h1 := (kept_mem he').1
        exact .inr fun x hx h => no h ((hw.1 e h1).1 x hx)
      · exact hw.2 e (kept_mem he').1 f (kept_mem hf').1

theorem live_kept {a : Answer} {γ' : Live} (hl : LiveIn γ hp) (hg : Goes D vs hp γ γ') : LiveIn γ' (D.heap M z hp vs a) := by
  have grow {e : BitVec 64 × Nat} (h : e ∈ hp) (hn : ∀ b, D.freed hp vs a.r = some b → ¬ e.1 = b.1) : e ∈ D.heap M z hp vs a := by
    unfold Deal.heap
    dsimp only
    split
    · exact List.mem_cons_of_mem _ (mem_kept h hn)
    · exact mem_kept h hn
  intro e he
  rcases hg.live e he with rfl | ⟨h1, h2⟩
  · exact ⟨.inl rfl, .inl rfl⟩
  · refine ⟨(hl e h1).1.imp id fun ⟨m, h3⟩ => ⟨m, grow h3 (h2 a.r)⟩, (hl e h1).2.imp id fun ⟨m, h3, h4⟩ => ⟨m, grow h3 (h2 a.r), h4⟩⟩

theorem live_put {i : Option Nat} {e : BitVec 64 × BitVec 64} (hl : LiveIn γ hp) (he : LiveIn [e] hp) : LiveIn (γ.put i e) hp := by
  unfold Live.put
  split
  · intro f hf
    rcases List.mem_or_eq_of_mem_set hf with h | h
    · exact hl f h
    · rw [h]; exact he e List.mem_cons_self
  · exact hl

theorem lend_tabs {a : Answer} {γ' : Live} (hs : D.back.said M z vs a.r = true) (hT : Tables T R) (h1 : Holds1 T R M) (hw : HeapHold W M hp)
    (hWT : ∀ p, p ∈ T.all → p ∈ W) (hg : Goes D vs hp γ γ') (ha : ∀ p, p ∈ T.all → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → ∀ b, R x = some b → a.m x = b) :
    Holds1 T R (D.lend M z hp vs a) := by
  intro p hp x hx
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hT.1 p hp x hx)
  have hM : M x = some b := (h1 p hp x hx).trans hb
  have hm := ha p hp x hx b hb
  unfold Deal.lend
  split
  · rw [hb, hm]
  · rw [freed_off hw hg (hWT p hp) hx, hM, hb]
    simp only [Bool.false_eq_true, ite_false, Option.map_some, hm, ite_self]

theorem offTabs_at {a : BitVec 64} {n : Nat} : ∀ {T : Bufs}, OffTabs n a T → ∀ p, p ∈ T → p.2 ≤ (a - p.1).toNat ∧ n ≤ (p.1 - a).toNat
  | [], _, p, hp => by cases hp
  | q :: t, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact offTabs_at h.2 p hp

theorem storeTab_use {n : Nat} {a v : BitVec 64} {k : Prop} (h1 : Holds1 T R M) (h : StoreTabP T n a k) : k ∧ Holds1 T R (wr M a n v) := by
  unfold StoreTabP at h
  split at h
  · rename_i h0
    exact ⟨h, fun p hp => (by rw [h0] at hp; cases hp)⟩
  · rename_i q t h0
    refine ⟨h.2, fun p hp x hx => ?_⟩
    have h2 := offTabs_at h.1 p (h0 ▸ hp)
    rw [← h1 p hp x hx]
    unfold wr
    rw [ite_eq_right]
    intro hh
    bv_omega

theorem tabNe_of {C : Bufs} {a v : BitVec 64} (hT : ∀ p, p ∈ C → ∀ a v : BitVec 64, (a - p.1).toNat + 8 ≤ p.2 → (a - p.1).toNat % 8 = 0 → dwordAt R a = some v → ¬ v = 0#64)
    (h1 : ∀ p, p ∈ C → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → M x = R x) (hv : dwordAt M a = some v) : TabNe a v C := by
  induction C with
  | nil => trivial
  | cons p t ih =>
    refine ⟨fun h2 h3 => hT p List.mem_cons_self a v h2 h3 ?_, ih (fun q hq => hT q (List.mem_cons_of_mem _ hq)) fun q hq => h1 q (List.mem_cons_of_mem _ hq)⟩
    rw [← hv]
    refine (dword_eq fun x hx => h1 p List.mem_cons_self x ?_).symm
    bv_omega

theorem words_hold (hT : Tables T R) (h1 : Holds1 T R M) : FieldsHold T.words M := by
  intro e he
  rw [← hT.2.1 e he]
  refine dword_eq fun x hx => h1 (e.1, 8) (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)) x ?_
  exact hx

theorem loadTab_use {l : Pull} {a : BitVec 64} {w : Width} {v : BitVec w.bits} {k : Prop} (hT : Tables T R) (h1 : Holds1 T R M)
    (hv : (l.raw { State.empty with mem := M } a).map (of64 w) = some v) (h : LoadTabP T.tabs l a v k) : k := by
  have h2 := hT.2.2
  have h3 : ∀ p, p ∈ T.tabs → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → M x = R x := fun p hp => h1 p (List.mem_append_left _ hp)
  generalize T.tabs = C at h h2 h3
  unfold LoadTabP at h
  cases C with
  | nil => exact h
  | cons f fs =>
    cases l with
    | mk mw sg wd =>
      cases mw <;> cases sg <;> cases wd <;> cases w <;> try exact h
      refine h (tabNe_of h2 h3 ?_)
      simp only [Pull.raw, Bool.false_eq_true, ite_false, readMem, of64, Option.map_eq_some_iff] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      exact hv'

theorem deal_live {ρ : Env} {n pc g up : Nat} {as : List Given} {ans : List Answer} {at_ : Option Nat}
    {k : Live → BitVec 64 → BitVec 64 → Prop} (hc : Covers B M) (hZ : ZerosHold Z M) (hT : Tables T R) (hT1 : Holds1 T R M) (hst : Still T R ans)
    (hw : HeapHold (B ++ Z ++ T.all) M hp) (hl : LiveIn γ hp) (hgd : LiveOk B γ) (h : DealL B Z T at_ D (as.map (Given.ev ρ)) γ k) :
    (∃ e, (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true) ∨
      ∃ v d M' u z' hp' γ', (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n + 2, (ρ.set n (.x v)).set (n + 1) (.x d), M', u, z', hp'⟩ ∧
        k γ' v d ∧ LiveOk B γ' ∧ Covers B M' ∧ ZerosHold Z M' ∧ Holds1 T R M' ∧ Still T R u ∧ HeapHold (B ++ Z ++ T.all) M' hp' ∧ LiveIn γ' hp' := by
  generalize hvs : as.map (Given.ev ρ) = vs0 at h
  have hcW : Covers (B ++ Z ++ T.all) M := fun b hb => (List.mem_append.1 hb).elim
    (fun hb => (List.mem_append.1 hb).elim (hc b) fun hb => (hZ b hb).2.1) fun hb x hx => by rw [hT1 b hb x hx]; exact hT.1 b hb x hx
  unfold DealL at h
  obtain ⟨vs, hall, h⟩ := all_use (z := z) (covers_live hc hw hl) (words_hold hT hT1) h
  split at h
  · cases h
  · rename_i hfit
    rw [Bool.and_eq_true, Bool.not_eq_true'] at hfit
    obtain ⟨hfit, hmv⟩ := hfit
    cases hown : D.ownOk M z vs with
    | false => exact .inl ⟨.inner, by simp only [Move.run, hvs, hall, hown, Bool.false_eq_true, ite_false], rfl⟩
    | true =>
      have hstr : ∀ i, i ∈ D.strs → ownStr z vs i = true := by
        unfold Deal.ownOk at hown
        simp only [Bool.and_eq_true] at hown
        exact List.all_eq_true.1 hown.1.2
      obtain ⟨js, h1, h2, h3⟩ := strs_use hZ D.strs [] hstr (fun i hi => by cases hi) h
      have hk : Knows M z vs js D := ⟨h2, fun r hr => h3 r (.inl hr), hfit⟩
      obtain ⟨h4, h5, h7, _, h8⟩ := h1
      obtain ⟨γ', h8, hgd', hg⟩ := frees_use (B := B) hl hmv h8
      replace hgd := hgd' hgd
      have hlent := lentOk_by (covers_live hc hw hl) hk h4 h5 hp hg.ok
      cases hgo : D.gone with
      | true => exact .inl ⟨.gone pc, by simp only [Move.run, hvs, hall, hown, hlent, hgo, ite_true], rfl⟩
      | false =>
        rw [hgo] at h8
        dsimp only at h8
        cases ans with
        | nil => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hlent, hgo, Bool.false_eq_true, ite_true, ite_false], rfl⟩
        | cons a u =>
          cases hs : D.back.said M z vs a.r with
          | false => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hlent, hgo, hs, Bool.false_eq_true, ite_true, ite_false], rfl⟩
          | true =>
            have h9 := back_use hk (h8 a.r a.d) hs
            have hcov : Covers B (D.lend M z hp vs a) := fun b hb x hx =>
              lend_keep_dom (freed_off hw hg (List.mem_append_left _ (List.mem_append_left _ hb)) hx) (hc b hb x hx)
            have hzs := lend_zeros hk hs h7 hZ hw (fun p hp => List.mem_append_left _ (List.mem_append_right _ hp)) hg
            have htb : Holds1 T R (D.lend M z hp vs a) := lend_tabs hs hT hT1 hw (fun p hp => List.mem_append_right _ hp) hg (hst a List.mem_cons_self)
            have hsu : Still T R u := fun b hb => hst b (List.mem_cons_of_mem _ hb)
            have hhp := lend_heap (z := z) hs hw hcW hg
            have hli := live_kept (M := M) (z := z) (a := a) hl hg
            have run : (Move.deal pc g D up as).run ⟨n, ρ, M, a :: u, z, hp⟩ =
                .ok ⟨n + 2, (ρ.set n (.x a.r)).set (n + 1) (.x a.d), D.lend M z hp vs a, u, D.own M z vs up a, D.heap M z hp vs a⟩ := by
              simp only [Move.run, hvs, hall, hown, hlent, hgo, hs, Bool.false_eq_true, ite_true, ite_false]
            unfold NewP at h9
            cases hb : D.back with
            | fresh s =>
              rw [hb] at h9
              dsimp only at h9
              have hsz : s.ev M z vs 0 = sizeN vs js s := by
                have h10 := hk.fit
                simp only [fitD, Bool.and_eq_true] at h10
                rw [hb] at h10
                refine (sizeN_ok hk.str (fun r hr => hk.all r (mem_once _ _ (List.mem_append_left _ ?_))) h10.1).2
                rw [hb]
                exact hr
              have hfr0 := fun r => freed_none (hp := hp) (vs := vs) (r := r) (show D.frees = none by
                unfold moves at hmv
                rw [hb] at hmv
                cases hf : D.frees with
                | none => rfl
                | some i => rw [hf] at hmv; cases hmv)
              by_cases h0 : a.r = 0#64
              · refine .inr ⟨a.r, a.d, _, u, _, _, _, run, h9 0#64 (fun _ => rfl) (fun h => absurd h0 h),
                  good_put hgd (by rw [h0]; decide) (farP_iff.2 fun _ _ h1 => absurd h1 (Nat.lt_irrefl _)), hcov, hzs, htb, hsu, hhp, live_put hli ?_⟩
                intro e he
                rw [List.mem_singleton.1 he]
                exact ⟨.inl h0, .inl rfl⟩
              · obtain ⟨h10, h11⟩ := said_fresh hb hs h0
                have hw64 : (BitVec.ofNat 64 (s.ev M z vs 0)).toNat = s.ev M z vs 0 := by
                  rw [BitVec.toNat_ofNat]
                  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h10)
                have hcl : Covers (B ++ γ'.bufs) M := by
                  refine covers_live hc hw fun e he => ?_
                  rcases hg.live e he with rfl | ⟨h12, _⟩
                  · exact ⟨.inl rfl, .inl rfl⟩
                  · exact hl e h12
                refine .inr ⟨a.r, a.d, _, u, _, _, _, run, h9 (BitVec.ofNat 64 (s.ev M z vs 0)) (fun h => absurd h h0)
                  (fun _ => ⟨by rw [hw64, hsz], by rw [hw64]; exact h10, far_of (M := M) (by rw [hw64]; exact h11) hcl⟩),
                  good_put hgd (by rw [hw64]; exact h10) (far_of (M := M) (by rw [hw64]; exact h11) hcl), hcov, hzs, htb, hsu, hhp, live_put hli ?_⟩
                intro e he
                rw [List.mem_singleton.1 he]
                have hin : (a.r, s.ev M z vs 0) ∈ D.heap M z hp vs a := by
                  unfold Deal.heap Deal.given
                  rw [hb]
                  dsimp only
                  rw [ite_eq_right fun h => h0 (beq_iff_eq.1 h)]
                  exact List.mem_cons_self
                exact ⟨.inr ⟨_, hin⟩, .inr ⟨_, hin, Nat.le_of_eq hw64⟩⟩
            | _ =>
              rw [hb] at h9
              exact .inr ⟨a.r, a.d, _, u, _, _, γ', run, h9, hgd, hcov, hzs, htb, hsu, hhp, hli⟩

theorem moves_ok_live {S : List (Nat × Nat)} {K : Live → Nat → Env → Prop} (hT : Tables T R) (l : List Move) :
    ∀ {γ : Live} {Z : Zeros} {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB},
    Covers B M → ZerosHold Z M → Holds1 T R M → Still T R ans → HeapHold (B ++ Z ++ T.all) M hp → LiveIn γ hp → LiveOk B γ → MovesL B Z T S K l γ n ρ →
    (∃ q γ', runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K γ' q.n q.ρ ∧ Covers B q.M ∧ ZerosHold Z q.M ∧ Holds1 T R q.M ∧ Still T R q.ans ∧
      HeapHold (B ++ Z ++ T.all) q.M q.hp ∧ LiveIn γ' q.hp ∧ LiveOk B γ') ∨
      ∃ e, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true := by
  induction l with
  | nil => exact fun hc hZ h1 hs hw hl hgd h => .inl ⟨_, _, rfl, h, hc, hZ, h1, hs, hw, hl, hgd⟩
  | cons s t ih =>
    intro γ Z n ρ M ans z hp hc hZ hT1 hst hw hl hgd h
    have hca := covers_live hc hw hl
    cases s with
    | bind w r => exact ih hc hZ hT1 hst hw hl hgd (rhs_use (h (r.ev ρ w)))
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hca l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3']
      exact ih hc hZ hT1 hst hw hl hgd (loadZero_use hZ h3 (fits_use (loadTab_use hT hT1 h3 (loadField_use (words_hold hT hT1) h3 (h2 v))) h4))
    | store pc mw a w v =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h2, hT1'⟩ := storeTab_use (v := zx w (v.ev ρ w)) hT1 h2
      obtain ⟨h2', hZ'⟩ := storeZero_use (v := zx w (v.ev ρ w)) hZ (within_ok hca h1) h2
      obtain ⟨M', h3, h4⟩ := within_push hca h1 (zx w (v.ev ρ w))
      have hM' : M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) := by
        unfold push at h3
        split at h3
        · exact (Option.some.inj h3).symm
        · cases h3
      rw [hM'] at h3 h4
      simp only [runs, Move.run, h3]
      exact ih (covers_left h4) hZ' hT1' hst (heap_same (fun x hx => by rw [wr_isSome (within_ok hca h1)]; exact hx) hw) hl hgd h2'
    | ask pc g =>
      unfold MovesL at h
      split at h
      · cases ans with
        | nil => exact .inr ⟨.asked, rfl, rfl⟩
        | cons a u =>
          refine ih (covers_on hc a) (fun p hp => nomatch hp) (fun p hp x hx => ?_) (fun b hb => hst b (List.mem_cons_of_mem _ hb))
            (heap_same (fun x hx => by unfold Answer.on; rw [Option.isSome_map]; exact hx) hw) hl hgd (h a.r a.d)
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hT.1 p hp x hx)
          show (M x).map (fun _ => a.m x) = R x
          rw [hT1 p hp x hx, hb, Option.map_some, hst a List.mem_cons_self p hp x hx b hb]
      · exact False.elim h
    | deal pc g D up as =>
      rcases deal_live (pc := pc) (g := g) (up := up) (ans := ans) (z := z) (n := n) hc hZ hT hT1 hst hw hl hgd h with
        ⟨e, h1, h2⟩ | ⟨v, d, M', u, z', hp', γ', h1, h2, hgd', h3, h4, h5, h6, h7, h8⟩
      · exact .inr ⟨e, by rw [runs, h1], h2⟩
      · rw [runs, h1]
        exact ih h3 h4 h5 h6 h7 h8 hgd' h2
    | live pc a =>
      rw [runs, show (Move.live pc a).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n, ρ, M, ans, z, hp⟩ from ite_eq_right fun hh => h.1 (beq_iff_eq.1 hh)]
      exact ih hc hZ hT1 hst hw hl hgd h.2
    | fop w g as => exact ih hc hZ hT1 hst hw hl hgd (h _)
    | free =>
      cases ans with
      | nil => exact .inr ⟨.asked, rfl, rfl⟩
      | cons a u => exact ih hc hZ hT1 (fun b hb => hst b (List.mem_cons_of_mem _ hb)) hw hl hgd (h a.r)

theorem stays_in_live {rw : Width} {S : List (Nat × Nat)} {I : Live → Nat → List Val → Prop} {C : Calls} {bs : List Blk} (hT : Tables T R)
    (hb : ∀ γ h as, LiveOk B γ → I γ h as → BlkL B Z T S I (blockAt bs h) γ as) (k : Nat) :
    ∀ {γ : Live} {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I γ h as → Covers B M → ZerosHold Z M → Holds1 T R M → Still T R ans → HeapHold (B ++ Z ++ T.all) M hp → LiveIn γ hp → LiveOk B γ →
    ∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ h => by cases h
  | succ k ih =>
    intro γ h as m M ans hp hi hc hZ hT1 hst hw hl hgd pc he
    unfold outer at he
    rcases moves_ok_live (B := B) (Z := Z) (ans := ans) (z := m) (hp := hp) hT _ hc hZ hT1 hst hw hl hgd (hb γ h as hgd hi) with
      ⟨q, γ', h1, h2, h3, h7, h11, h12, h9, h10, hgd'⟩ | ⟨e, h1, h8⟩
    · rw [h1] at he
      dsimp only at he
      rcases body_ok_tab (rw := rw) (C := C) (m := q.z) (covers_live h3 h9 h10) (words_hold hT h11) h7 (loadTab_use hT h11) _ h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he
      · rw [h5] at he
        exact ih h6 h3 h7 h11 h12 h9 h10 hgd' pc he
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he
      cases h8

def Kept (T : Fix) (s : State) : Prop :=
  ∀ i t, runN i s = some t → ∀ p, p ∈ T.all → ∀ x : BitVec 64, (x - p.1).toNat < p.2 → t.mem x = s.mem x

theorem trace_mem {u : Fn} {base : BitVec 64} : ∀ {l : List Answer} {s v : State}, Trace u base s l v →
    ∀ a, a ∈ l → ∃ i t, runN i s = some t ∧ ∀ x b, t.mem x = some b → a.m x = b
  | [], _, _, _, _, ha => by cases ha
  | b :: l, s, v, h, a, ha => by
    obtain ⟨i, t, h1, h2, h3⟩ : ∃ i t, runN i s = some t ∧ (∀ x c, t.mem x = some c → b.m x = c) ∧ Trace u base t l v := by
      rcases h with ⟨i, t, _, h1, _, h2, h3⟩ | ⟨i, t, h1, h2, h3⟩
      · exact ⟨i, t, h1, h2.2.2.1, h3⟩
      · exact ⟨i, t, h1, h2.2.1, h3⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨i, t, h1, h2⟩
    · obtain ⟨j, w, h4, h5⟩ := trace_mem h3 a ha
      exact ⟨i + j, w, by rw [runN_of h1]; exact h4, h5⟩

theorem still_of {u : Fn} {base : BitVec 64} {s : State} {ans : List Answer} (hT : Tables T M) (hm : ∀ a b, M a = some b → s.mem a = some b)
    (hk : Kept T s) (h : Heard u base s ans) : Still T M ans := by
  obtain ⟨v, h⟩ := h
  intro a ha p hp x hx b hb
  obtain ⟨i, t, h1, h2⟩ := trace_mem h a ha
  exact h2 x b ((hk i t h1 p hp x hx).trans (hm x b hb))

theorem no_tables : Tables {} M := ⟨fun p hp => (by cases hp), no_fields, fun p hp => (by cases hp)⟩

theorem kept_nil {s : State} : Kept {} s := fun _ _ _ p hp => (by cases hp)

theorem heap_nil : HeapHold W M [] := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem live_nil {n : Nat} : LiveIn (List.replicate n (0#64, 0#64)) [] := fun e he => by
  rw [(List.mem_replicate.1 he).2]
  exact ⟨.inl rfl, .inl rfl⟩

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {S : List (Nat × Nat)} {I : Live → Nat → List Val → Prop}
  {s : State} {as : List Val}

theorem fine_live (n : Nat) (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ γ h as, LiveOk B γ → I γ h as → BlkL B Z T S I (blockAt bs h) γ as) (h0 : I (List.replicate n (0#64, 0#64)) 0 as) (hB : Covers B M) (hZ : ZerosHold Z M)
    (hT : Tables T M) (hR : Kept T s) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in_live hT hb k h0 hB hZ (fun _ _ _ _ => rfl) (still_of hT hM.mapped hR ha) heap_nil live_nil good_nil, h⟩

theorem fine_live_g (n : Nat) {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ γ h as, LiveOk B γ → I γ h as → BlkL B Z T S I (blockAt bs h) γ as) (h0 : I (List.replicate n (0#64, 0#64)) 0 (as ++ gs.map Val.x)) (hB : Covers B M)
    (hZ : ZerosHold Z M) (hT : Tables T M) (hR : Kept T s) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in_live hT hb k h0 hB hZ (fun _ _ _ _ => rfl) (still_of hT hM.mapped hR ha) heap_nil live_nil good_nil, h⟩

end

theorem tab_no {A C D : Prop} (h : (A → C → D) ∧ True) (ha : A) (hc : C) : D := h.1 ha hc

theorem tab_yes {A C D E : Prop} (h : (A → C → D) ∧ E) (ha : A) (hc : C) : D := h.1 ha hc

end A64Safe

macro "out_tab" : tactic => `(tactic| first
  | (refine A64Safe.tab_yes ‹(_ → _ % 8 = 0 → ¬ _ = 0#64) ∧ _› ?_ ?_ ‹_› <;> out_core)
  | (refine A64Safe.tab_yes (‹(_ → _ % 8 = 0 → ¬ _ = 0#64) ∧ _›).2 ?_ ?_ ‹_› <;> out_core)
  | (refine A64Safe.tab_yes (‹(_ → _ % 8 = 0 → ¬ _ = 0#64) ∧ _›).2.2 ?_ ?_ ‹_› <;> out_core))

macro "out_live" : tactic => `(tactic| (
  repeat' (first | exact True.intro | apply And.intro | out_word | intro _)
  all_goals (first
    | assumption
    | bv_omega
    | out_tab
    | ((try simp only [A64Safe.ApartFields, List.mem_cons, List.not_mem_nil, or_false] at *)
       out_or))))

#print axioms A64Safe.fine_live
#print axioms A64Safe.fine_live_g
#print axioms A64Safe.fine_deal_g
#print axioms A64Safe.fine_zeros_g
