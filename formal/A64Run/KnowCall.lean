import A64Run.KnowRule
import A64Run.OutRule

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def argsSeen (s : State) : Nat → List Width → List Got
  | _, [] => []
  | i, w :: ws => .val (Val.mk w (of64 w (gpr s i))) :: argsSeen s (i + 1) ws

def Deal.seen (D : Deal) (s : State) : List Got := (D.all s.mem noMem (argsSeen s 0 D.args)).getD (argsSeen s 0 D.args)

def Deal.hits (D : Deal) (s : State) (a : BitVec 64) : Bool := (D.writes s.mem noMem (D.seen s) 0#64).any (lentHit a)

def Span.reach (M z : Mem) (vs : List Got) (p : Span) (x : BitVec 64) : Bool :=
  p.asks M z vs && match argAt vs p.at_ with
    | .val (.x a) => Nat.blt (x - (a + p.from_ M z vs)).toNat (p.len M z vs)
    | _ => false

def Deal.touch (D : Deal) (s : State) (a : BitVec 64) : Bool := D.spans.any fun p => p.reach s.mem noMem (D.seen s) a

def inAny (hp : HeapB) (a : BitVec 64) : Bool := hp.any fun b => inBlock (some b) a

def Deal.next (D : Deal) (M z : Mem) (hp : HeapB) (vs : List Got) (r : BitVec 64) : HeapB :=
  let kept := match D.freed hp vs r with | some (p, _) => hp.filter fun b => b.1 != p | none => hp
  match D.given M z vs r with | some b => b :: kept | none => kept

structure Shelf where
  own : Mem → HeapB → Prop := fun _ hp => hp = []
  lasting : BitVec 64 → Prop := fun _ => False
  frame : BitVec 64 → Prop := fun _ => False
  calm : Bool := true

def Shelf.has (K : Shelf) (hp : HeapB) (a : BitVec 64) : Prop := K.lasting a ∨ inAny hp a = true

def Shelf.stays (K : Shelf) (a : BitVec 64) : Prop := K.calm = true ∨ K.frame a ∨ K.lasting a

structure Shelf.Laws (K : Shelf) : Prop where
  keep : ∀ m m' hp, K.own m hp → (∀ a, K.frame a ∨ K.has hp a ∨ m' a = m a) → (∀ a, (m a).isSome = true → (m' a).isSome = true) → K.own m' hp
  mapped : ∀ m hp a, K.own m hp → inAny hp a = true → (m a).isSome = true
  starts : ∀ m hp, K.own m hp → (hp.map (·.1)).Nodup

structure Comes (D : Deal) (img : Mem) (room : Nat) (K : Shelf) (hp : HeapB) (s t : State) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ D.held → gpr t r = gpr s r
  fregs : ∀ r, r ∈ D.held → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  frame : ∀ a, (a - s.sp).toNat < room → (s.mem a).isSome = true → D.hits s a = false → t.mem a = s.mem a
  code : ∀ a b, img a = some b → s.mem a = some b → t.mem a = some b
  mapped : ∀ a, K.stays a → (s.mem a).isSome = true → (t.mem a).isSome = true
  tidy : D.tidy = true → ∀ a, K.has hp a → (s.mem a).isSome = true → D.hits s a = false → t.mem a = s.mem a
  back : D.back.fits s.mem noMem (D.seen s) (gpr t 0) = true
  fresh : ∀ a, inBlock (D.given s.mem noMem (D.seen s) (gpr t 0)) a = true → (t.mem a).isSome = true ∧ ¬ K.has hp a ∧ ¬ K.frame a ∧ img a = none
  own : K.own t.mem (D.next s.mem noMem hp (D.seen s) (gpr t 0))

structure Ready (img : Mem) (depth : Nat) (V P : BitVec 64 → Prop) (D : Deal) (s0 t : State) : Prop where
  sp : ∃ k, k ≤ depth ∧ k % 16 = 0 ∧ t.sp = s0.sp - BitVec.ofNat 64 k ∧ ∀ a, D.touch t a = true → V a ∨ (a - t.sp).toNat < k
  code : ∀ a b, img a = some b → t.mem a = some b
  mapped : ∀ a, P a → (s0.mem a).isSome = true → (t.mem a).isSome = true

def Deal.none_ : Deal := {}

theorem none_hits (s : State) (a : BitVec 64) : Deal.none_.hits s a = false := rfl

def Meant (D : Deal) (hp : HeapB) (s : State) : Bool :=
  (D.all s.mem noMem (argsSeen s 0 D.args)).isSome && D.needOk s.mem noMem (D.seen s) && D.apartOk s.mem noMem (D.seen s) && D.freesOk hp (D.seen s)

def Firsts (s : State) (k : Nat) : Prop := ∀ j, j < k → ∀ v, runN j s = some v → v.pc = gpr s 30 → v.sp = s.sp → False

def Back.hands : Back → Bool
  | .fresh _ => true
  | .any | .same _ | .is _ _ | .upTo _ _ | .between _ _ _ | .signed _ _ | .inside _ _ | .into _ _ => false

theorem given_hands {D : Deal} {M z : Mem} {vs : List Got} {r a : BitVec 64} (h : inBlock (D.given M z vs r) a = true) : D.back.hands = true := by
  unfold Deal.given at h
  split at h
  · rename_i s hs
    rw [hs]
    rfl
  · cases h

def Obeys (img : Mem) (entry : BitVec 64) (room : Nat) (s0 : State) (K : Shelf := {}) (D : Deal := .none_) : Prop :=
  D.gone = false → ∀ i s hp, runN i s0 = some s → s.pc = entry → K.own s.mem hp → Ready img room (K.has hp) K.stays D s0 s → Meant D hp s = true →
    ∃ k t, runN k s = some t ∧ (D.back.hands = true → Firsts s k) ∧ Comes D img (s0.sp - s.sp).toNat K hp s t

def Returns1 (img : Mem) (at_ : BitVec 64) (room : Nat) (s0 : State) (K : Shelf) (D : Deal) : Prop :=
  D.gone = false → ∀ i s s1 hp, runN i s0 = some s → s.pc = at_ → runN 1 s = some s1 → K.own s1.mem hp → Ready img room (K.has hp) K.stays D s0 s1 → Meant D hp s1 = true →
    ∃ k t, runN k s1 = some t ∧ (D.back.hands = true → Firsts s1 k) ∧ Comes D img (s0.sp - s1.sp).toNat K hp s1 t

theorem argsSeen_eq {s s1 : State} (h : ∀ r, r ≠ 30 → gpr s1 r = gpr s r) : ∀ (ws : List Width) (i : Nat), i + ws.length ≤ 8 → argsSeen s1 i ws = argsSeen s i ws := by
  intro ws
  induction ws with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    intro i hi
    have hi : i + (ws.length + 1) ≤ 8 := hi
    show _ :: _ = _ :: _
    rw [h i (by omega), ih (i + 1) (by omega)]

theorem seen_at (s : State) : ∀ (ws : List Width) (i j : Nat), argAt (argsSeen s i ws) j =
    match ws[j]? with
    | some w => .val (Val.mk w (of64 w (gpr s (i + j))))
    | none => .val (.w 0#32) := by
  intro ws
  induction ws with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    intro i j
    cases j with
    | zero => rfl
    | succ j =>
      have := ih (i + 1) j
      rw [show i + 1 + j = i + (j + 1) by omega] at this
      exact this

theorem own_off (b : BitVec 64) (k lo : Nat) (x : BitVec 64) (hk : k < 2 ^ 64) (hl : lo < 2 ^ 64) :
    b + BitVec.ofNat 64 lo + (BitVec.ofNat 64 ((2 ^ 64 + k - lo) % 2 ^ 64) + x) = b + BitVec.ofNat 64 k + x := by
  rw [← BitVec.add_assoc]
  congr 1
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

section

variable {img : Mem} {u : Fn} {s0 : State} {mj M : Mem}

theorem giveE_ok {ρ : Env} {st : St} {s : State} (hc : Core u ρ s0 st s) (hb : u.lo < 2 ^ 64) {i : Nat} (hi : i < 30)
    {w : Width} {g : Given}
    (h : giveE u.zone st i w = some g) :
    GotAt u.size (bot u s0 + BitVec.ofNat 64 u.lo) (g.ev ρ) (.val (Val.mk w (of64 w (gpr s i)))) := by
  have plain (w : Width) (g : Given) (h : (rdE st (BitVec.ofNat 5 i) w).map (.val w) = some g) :
      GotAt u.size (bot u s0 + BitVec.ofNat 64 u.lo) (g.ev ρ) (.val (Val.mk w (of64 w (gpr s i)))) := by
    rw [Option.map_eq_some_iff] at h
    obtain ⟨e, h, rfl⟩ := h
    have h1 := rdE_ok hc.regs h
    rw [readGpr_eq] at h1
    have h2 := congrArg (of64 w) h1
    rw [of64_zx, of64_zx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
    rw [h2]
    exact .val _
  cases w with
  | w => exact plain _ _ h
  | x =>
    have hr := (hc.regs i (by omega)).1
    unfold giveE at h
    dsimp only at h
    split at h
    · rename_i k hg
      split at h
      rotate_left
      · cases h
      rename_i hk
      have hk := hk.1
      cases h
      rw [hg] at hr
      have h1 : gpr s i = bot u s0 + BitVec.ofNat 64 k := hr
      show GotAt _ _ (.own _ (BitVec.ofNat 64 _)) (.val (.x (gpr s i)))
      have h2 := own_off (bot u s0) k u.lo 0#64 hk hb
      rw [BitVec.add_zero, BitVec.add_zero] at h2
      rw [h1, ← h2]
      exact .own _
    · rename_i k sh e hg
      split at h
      rotate_left
      · cases h
      rename_i hk
      have hk := hk.1
      cases h
      rw [hg] at hr
      obtain ⟨y, hy⟩ : ∃ y : BitVec 64, y = ev64 ρ e := ⟨_, rfl⟩
      have h1 : gpr s i = bot u s0 + BitVec.ofNat 64 k + y <<< sh := by rw [hy]; exact hr
      have h2 : (Given.own u.zone.size (.bin .add (.lit ((2 ^ 64 + k - u.zone.lo) % 2 ^ 64)) (.shi .lsl e sh))).ev ρ =
          .own u.size (BitVec.ofNat 64 ((2 ^ 64 + k - u.lo) % 2 ^ 64) + y <<< sh) := by rw [hy]; rfl
      rw [h2]
      show GotAt _ _ _ (.val (.x (gpr s i)))
      rw [h1, ← own_off (bot u s0) k u.lo (y <<< sh) hk hb]
      exact .own _
    · exact plain _ _ h

theorem giveAll_ok {ρ : Env} {st : St} {s : State} (hc : Core u ρ s0 st s) (hb : u.lo < 2 ^ 64) :
    ∀ (ws : List Width) (i : Nat) (as : List Given), i + ws.length ≤ 8 → giveAll u.zone st i ws = some as →
      ∀ j, GotAt u.size (bot u s0 + BitVec.ofNat 64 u.lo) (argAt (as.map (Given.ev ρ)) j) (argAt (argsSeen s i ws) j) := by
  intro ws
  induction ws with
  | nil =>
    intro i as _ h j
    cases h
    exact .val _
  | cons w ws ih =>
    intro i as hi h j
    have hi : i + (ws.length + 1) ≤ 8 := hi
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, h1, gs, h2, rfl⟩ := h
    cases j with
    | zero => exact giveE_ok hc hb (by omega) h1
    | succ j => exact ih (i + 1) gs (by omega) h2 j

theorem ld32_in {M m : Mem} {d : BitVec 64} (h : ∀ x v, M x = some v → m (d + x) = some v) {a : BitVec 64} {v : BitVec 32}
    (hv : ld32 M a = some v) : ld32 m (d + a) = some v := by
  unfold ld32 State.readU32 at hv ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hv ⊢
  obtain ⟨b0, h0, b1, h1, b2, h2, b3, h3, h4⟩ := hv
  refine ⟨b0, h _ _ h0, b1, ?_, b2, ?_, b3, ?_, h4⟩
  · rw [BitVec.add_assoc]; exact h _ _ h1
  · rw [BitVec.add_assoc]; exact h _ _ h2
  · rw [BitVec.add_assoc]; exact h _ _ h3

theorem ld64_in {M m : Mem} {d : BitVec 64} (h : ∀ x v, M x = some v → m (d + x) = some v) {a : BitVec 64} {v : BitVec 64}
    (hv : ld64 M a = some v) : ld64 m (d + a) = some v := by
  unfold ld64 State.readU64 at hv ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hv ⊢
  obtain ⟨lo, h1, hi, h2, h3⟩ := hv
  exact ⟨lo, ld32_in h h1, hi, by rw [BitVec.add_assoc]; exact ld32_in h h2, h3⟩

theorem cell_in {n : Nat} {M z m : Mem} {b : BitVec 64} {vs vs' : List Got} (hw : Within n M z m b)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) {c : Nat × Nat × Width} {g : Got} (h : cellAt M z vs c = some g) :
    cellAt m noMem vs' c = some g ∧ ∃ v, g = .val v := by
  obtain ⟨i, off, w⟩ := c
  unfold cellAt at h ⊢
  dsimp only at h ⊢
  have h5 := hv i
  generalize argAt vs i = g1 at h5 h
  generalize argAt vs' i = g2 at h5
  have load {M' : Mem} {d a : BitVec 64} (hs : ∀ x v, M' x = some v → m (d + x) = some v) {v : Val} (h : ldCell M' a w = some v) :
      ldCell m (d + a) w = some v := by
    cases w with
    | w =>
      simp only [ldCell, Option.map_eq_some_iff] at h ⊢
      obtain ⟨x, h1, h2⟩ := h
      exact ⟨x, ld32_in hs h1, h2⟩
    | x =>
      simp only [ldCell, Option.map_eq_some_iff] at h ⊢
      obtain ⟨x, h1, h2⟩ := h
      exact ⟨x, ld64_in hs h1, h2⟩
  cases h5 with
  | val v =>
    cases v with
    | w v => cases h
    | x a =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨v, h1, rfl⟩ := h
      have := load (d := 0#64) (fun x v h => by rw [BitVec.zero_add]; exact hw.lent x v h) h1
      rw [BitVec.zero_add] at this
      dsimp only
      rw [this]
      exact ⟨rfl, _, rfl⟩
  | own o =>
    rw [Option.map_eq_some_iff] at h
    obtain ⟨v, h1, rfl⟩ := h
    have := load hw.own h1
    dsimp only
    rw [BitVec.add_assoc, this]
    exact ⟨rfl, _, rfl⟩

theorem cells_in {n : Nat} {M z m : Mem} {b : BitVec 64} {vs vs' : List Got} (hw : Within n M z m b)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) : ∀ (cs : List (Nat × Nat × Width)) (gs : List Got), cellsAt M z vs cs = some gs →
    cellsAt m noMem vs' cs = some gs ∧ ∀ g, g ∈ gs → ∃ v, g = .val v := by
  intro cs
  induction cs with
  | nil => intro gs h; cases h; exact ⟨rfl, fun g h => by cases h⟩
  | cons c t ih =>
    intro gs h
    simp only [cellsAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨g, h1, gs', h2, rfl⟩ := h
    obtain ⟨k1, k2⟩ := cell_in hw hv h1
    obtain ⟨k3, k4⟩ := ih gs' h2
    refine ⟨⟨g, k1, gs', k3, rfl⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact k2
    · exact k4 x hx

theorem got_append {n : Nat} {b : BitVec 64} {vs vs' gs : List Got} (hl : vs.length = vs'.length)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (hg : ∀ g, g ∈ gs → ∃ v, g = .val v) (i : Nat) :
    GotAt n b (argAt (vs ++ gs) i) (argAt (vs' ++ gs) i) := by
  unfold argAt at hv ⊢
  simp only [List.getD_eq_getElem?_getD] at hv ⊢
  rcases Nat.lt_or_ge i vs.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left (by omega)]
    exact hv i
  · rw [List.getElem?_append_right h, List.getElem?_append_right (by omega), hl]
    cases hx : gs[i - vs'.length]? with
    | none => exact .val _
    | some g =>
      obtain ⟨v, rfl⟩ := hg g (List.mem_of_getElem? hx)
      exact .val v

theorem argsSeen_len (s : State) : ∀ (ws : List Width) (i : Nat), (argsSeen s i ws).length = ws.length := by
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih => exact fun i => congrArg (· + 1) (ih (i + 1))

theorem giveAll_len {z : Zone} {st : St} : ∀ (ws : List Width) (i : Nat) (as : List Given), giveAll z st i ws = some as → as.length = ws.length := by
  intro ws
  induction ws with
  | nil => intro i as h; cases h; rfl
  | cons w ws ih =>
    intro i as h
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, _, gs, h2, rfl⟩ := h
    exact congrArg (· + 1) (ih (i + 1) gs h2)

theorem all_in {D : Deal} {n : Nat} {M z : Mem} {s : State} {b : BitVec 64} {as vs : List Got} (hw : Within n M z s.mem b)
    (hl : as.length = D.args.length) (hv : ∀ i, GotAt n b (argAt as i) (argAt (argsSeen s 0 D.args) i)) (h : D.all M z as = some vs) :
    (D.all s.mem noMem (argsSeen s 0 D.args)).isSome = true ∧ ∀ i, GotAt n b (argAt vs i) (argAt (D.seen s) i) := by
  unfold Deal.all at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨gs, h1, rfl⟩ := h
  obtain ⟨k1, k2⟩ := cells_in hw hv _ _ h1
  have h3 : D.all s.mem noMem (argsSeen s 0 D.args) = some (argsSeen s 0 D.args ++ gs) := by
    unfold Deal.all
    rw [k1]
    rfl
  unfold Deal.seen
  rw [h3]
  exact ⟨rfl, got_append (by rw [hl, argsSeen_len]) hv k2⟩

theorem reach_in {D : Deal} {n : Nat} {M z m : Mem} {b : BitVec 64} {vs vs' : List Got} (hw : Within n M z m b)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true) (ho : D.ownOk M z vs = true) {x : BitVec 64}
    (hx : (D.spans.any fun p => p.reach m noMem vs' x) = true) : (M x).isSome = true ∨ ∃ o : BitVec 64, x = b + o ∧ o.toNat < n := by
  unfold Deal.needOk at h
  unfold Deal.ownOk at ho
  simp only [Bool.and_eq_true, List.all_eq_true] at h ho
  rw [List.any_eq_true] at hx
  obtain ⟨p, hp, hx⟩ := hx
  obtain ⟨h1, h2⟩ := h.2 p hp
  have h3 := ho.1.1 p hp
  obtain ⟨g1, g2, g3, g4⟩ := span_in hw hv h1
  unfold Span.reach at hx
  rw [Bool.and_eq_true] at hx
  have g5 := len_in hw hv h1 (g4 hx.1) h2 h3
  unfold Span.lentOk at h2
  unfold Span.ownOk at h3
  rw [g4 hx.1] at h2 h3
  simp only [Bool.not_true, Bool.false_or] at h2 h3
  have h4 := hx.2
  rw [g5, g3] at h4
  have h5 := hv p.at_
  generalize argAt vs p.at_ = g at h5 h2 h3
  generalize argAt vs' p.at_ = g' at h5 h4
  cases h5 with
  | val v =>
    cases v with
    | w v => cases h4
    | x a =>
      dsimp only at h2 h4
      rw [Bool.and_eq_true] at h2
      exact .inl (allIn_at h2.2 (Nat.le_of_ble_eq_true h4))
  | own o =>
    dsimp only at h3 h4
    simp only [Bool.and_eq_true] at h3
    refine .inr ⟨x - b, by rw [BitVec.add_comm, BitVec.sub_add_cancel], ?_⟩
    have h6 := Nat.le_of_ble_eq_true h3.1.2
    have h7 : (x - (b + o + p.from_ M z vs)).toNat < p.len M z vs := Nat.le_of_ble_eq_true h4
    rw [show x - (b + o + p.from_ M z vs) = x - b - (o + p.from_ M z vs) by
      simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]] at h7
    have h8 := congrArg BitVec.toNat (add_of_sub (x - b) (o + p.from_ M z vs))
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h8
    have := Nat.mod_le ((o + p.from_ M z vs).toNat + (x - b - (o + p.from_ M z vs)).toNat % 2 ^ 64) (2 ^ 64)
    have := Nat.mod_le (x - b - (o + p.from_ M z vs)).toNat (2 ^ 64)
    omega

def Sees (V : BitVec 64 → Prop) (M : Mem) : Prop := ∀ a, (M a).isSome = true → V a

theorem one_start {b c : BitVec 64 × Nat} : ∀ {hp : HeapB}, (hp.map (·.1)).Nodup → b ∈ hp → c ∈ hp → b.1 = c.1 → b = c := by
  intro hp
  induction hp with
  | nil => intro _ hb; cases hb
  | cons d t ih =>
    intro hn hb hc he
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hb with h1 | h1
    · rcases List.mem_cons.1 hc with h2 | h2
      · rw [h1, h2]
      · exact absurd (List.mem_map.2 ⟨c, h2, by rw [← he, h1]⟩) hn.1
    · rcases List.mem_cons.1 hc with h2 | h2
      · exact absurd (List.mem_map.2 ⟨b, h1, by rw [he, h2]⟩) hn.1
      · exact ih hn.2 h1 h2 he

theorem blockOf_mem {hp : HeapB} {p : BitVec 64} {n : Nat} (h : blockOf hp p = some n) : (p, n) ∈ hp := by
  unfold blockOf at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨q, k⟩, h1, h2⟩ := h
  have h3 := List.find?_some h1
  have h4 := List.mem_of_find?_eq_some h1
  have h3 : q = p := by simpa using h3
  subst h3
  cases h2
  exact h4

theorem freed_mem {D : Deal} {hp : HeapB} {vs : List Got} {r p : BitVec 64} {n : Nat} (h : D.freed hp vs r = some (p, n)) : (p, n) ∈ hp := by
  unfold Deal.freed at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨k, h1, h2⟩ := h
        cases h2
        exact blockOf_mem h1
    · split at h
      · cases h
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨k, h1, h2⟩ := h
        cases h2
        exact blockOf_mem h1
    · cases h

theorem heap_next (D : Deal) (M z : Mem) (hp : HeapB) (vs : List Got) (a : Answer) : D.heap M z hp vs a = D.next M z hp vs a.r := rfl

theorem has_lend {K : Shelf} {hp : HeapB} {M : Mem} (h : Sees (K.has hp) M) (hn : (hp.map (·.1)).Nodup) (D : Deal) (m : Mem) (vs : List Got) (a : Answer) :
    Sees (K.has (D.next M m hp vs a.r)) (D.lend M m hp vs a) := by
  intro x hx
  unfold Deal.lend at hx
  unfold Deal.next
  generalize D.given M m vs a.r = g at hx ⊢
  by_cases h1 : inBlock g x = true
  · cases g with
    | none => cases h1
    | some b => exact .inr (List.any_eq_true.2 ⟨b, List.mem_cons_self, h1⟩)
  · rw [ite_eq_right h1] at hx
    split at hx
    · cases hx
    · rename_i h2
      rw [Option.isSome_map] at hx
      rcases h x hx with h4 | h4
      · exact .inl h4
      · obtain ⟨b, hb, hbx⟩ := List.any_eq_true.1 h4
        have h5 : b ∈ (match D.freed hp vs a.r with | some (p, _) => hp.filter (fun (b : BitVec 64 × Nat) => b.1 != p) | none => hp : HeapB) := by
          cases hf : D.freed hp vs a.r with
          | none => exact hb
          | some q =>
            obtain ⟨p, n⟩ := q
            refine List.mem_filter.2 ⟨hb, bne_iff_ne.2 fun he => h2 ?_⟩
            rw [hf, ← one_start hn hb (freed_mem hf) he]
            exact hbx
        right
        cases g with
        | none => exact List.any_eq_true.2 ⟨b, h5, hbx⟩
        | some c => exact List.any_eq_true.2 ⟨b, List.mem_cons_of_mem _ h5, hbx⟩

theorem frees_in {n : Nat} {b : BitVec 64} {vs vs' : List Got} (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) {D : Deal} {hp : HeapB}
    (h : D.freesOk hp vs = true) (r : BitVec 64) : D.freesOk hp vs' = true ∧ D.freed hp vs' r = D.freed hp vs r := by
  unfold Deal.freesOk at h ⊢
  unfold Deal.freed
  cases hf : D.frees with
  | none => exact ⟨rfl, rfl⟩
  | some i =>
    rw [hf] at h
    dsimp only at h ⊢
    have h1 := hv i
    generalize argAt vs i = g at h1 h ⊢
    generalize argAt vs' i = g' at h1 ⊢
    cases h1 with
    | val v => exact ⟨h, rfl⟩
    | own o => cases h

structure View (K : Shelf) (hp : HeapB) (sS : State) (M mj : Mem) : Prop where
  sees : Sees (K.has hp) M
  kept : ∀ a, K.stays a → (sS.mem a).isSome = true → (mj a).isSome = true
  own : K.own mj hp

structure Pace (K : Shelf) (sS : State) (W : BitVec 64 → Prop) (free : Loose) (M mj : Mem) (hp : HeapB) (M' mj' : Mem) (hp' : HeapB) : Prop where
  dom : free.h = false → ∀ a, (M' a).isSome = (M a).isSome
  rest : free.f = false → free.h = false → ∀ a, M a = none → mj' a = mj a
  mapped : ∀ a, K.stays a → (mj a).isSome = true → (mj' a).isSome = true
  grow : ∀ a, (M' a).isSome = true → (M a).isSome = true ∨ W a
  next : View K hp sS M mj → View K hp' sS M' mj'

theorem Pace.trans {K : Shelf} {sS : State} {W W' : BitVec 64 → Prop} {free : Loose} {M mj M' mj' M'' mj'' : Mem} {hp hp' hp'' : HeapB}
    (h : Pace K sS W free M mj hp M' mj' hp') (h' : Pace K sS W' free M' mj' hp' M'' mj'' hp'') (hw : ∀ a, W a → W' a) :
    Pace K sS W' free M mj hp M'' mj'' hp'' := by
  refine ⟨fun hh a => (h'.dom hh a).trans (h.dom hh a), fun hf hh a ha => ?_, fun a p ha => h'.mapped a p (h.mapped a p ha), fun a ha => ?_, fun v => h'.next (h.next v)⟩
  · rw [h'.rest hf hh a, h.rest hf hh a ha]
    have := h.dom hh a
    rw [ha] at this
    exact Option.isSome_eq_false_iff.1 this |> Option.isNone_iff_eq_none.1
  · rcases h'.grow a ha with h1 | h1
    · exact (h.grow a h1).imp id (hw a)
    · exact .inr h1

theorem Pace.up {K : Shelf} {sS : State} {W W' : BitVec 64 → Prop} {free : Loose} {M mj M' mj' : Mem} {hp hp' : HeapB}
    (h : Pace K sS W free M mj hp M' mj' hp') (hw : ∀ a, W a → W' a) : Pace K sS W' free M mj hp M' mj' hp' :=
  ⟨h.dom, h.rest, h.mapped, fun a ha => (h.grow a ha).imp id (hw a), h.next⟩

theorem Pace.weak {K : Shelf} {sS : State} {W : BitVec 64 → Prop} {free free' : Loose} {M mj M' mj' : Mem} {hp hp' : HeapB}
    (h : Pace K sS W free M mj hp M' mj' hp') (hf : free.f = true → free'.f = true) (hh : free.h = true → free'.h = true) :
    Pace K sS W free' M mj hp M' mj' hp' := by
  have hh' : free'.h = false → free.h = false := fun h1 => Bool.eq_false_iff.2 fun h2 => by rw [hh h2] at h1; cases h1
  have hf' : free'.f = false → free.f = false := fun h1 => Bool.eq_false_iff.2 fun h2 => by rw [hf h2] at h1; cases h1
  exact ⟨fun h1 => h.dom (hh' h1), fun h1 h2 => h.rest (hf' h1) (hh' h2), h.mapped, h.grow, h.next⟩

theorem Same.pace {K : Shelf} (hK : K.Laws) {sS : State} {W : BitVec 64 → Prop} (free : Loose) {M mj M' mj' : Mem} {hp : HeapB}
    (h : Same W ⟨false, false⟩ M mj M' mj') : Pace K sS W free M mj hp M' mj' hp :=
  ⟨fun _ => h.dom rfl, fun _ _ => h.rest rfl rfl, fun a _ => h.mapped a, h.grow, fun v =>
    ⟨fun a ha => v.sees a (by rwa [← h.dom rfl a]), fun a p ha => h.mapped a (v.kept a p ha), hK.keep _ _ _ v.own (fun a => by
      cases hM : M a with
      | none => exact .inr (.inr (h.rest rfl rfl a hM))
      | some b => exact .inr (.inl (v.sees a (by rw [hM]; rfl)))) h.mapped⟩⟩

theorem Pace.refl {K : Shelf} {sS : State} {W : BitVec 64 → Prop} (free : Loose) (M mj : Mem) (hp : HeapB) : Pace K sS W free M mj hp M mj hp :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ h => h, fun _ h => .inl h, id⟩

theorem within_of (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) {ρ : Env} {st : St} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) : Within u.size M m s.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo) := by
  refine ⟨lent_reads hl hr, fun o v h => (hr.zone o v h).2, fun o ho => ?_⟩
  have hc := hr.core ρ (Agree.refl _ _)
  refine hc.mapped _ (hw.stack _ ?_)
  have h1 := hw.zoneLe
  have h2 := hw.depthLt
  show (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o - bot u (onMem s0 mj)).toNat < _
  rw [BitVec.add_assoc, sub_self_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem dealSt_inv {room : Nat} {st st' : St} {D : Deal} {as : List Given} (h : dealSt u.zone room st D = some (st', as)) :
    st.sp % 16 = 0 ∧ u.sig.depth ≤ st.sp + room ∧ (u.size = 0 ∨ st.sp ≤ u.lo) ∧ D.args.length ≤ 8 ∧ giveAll u.zone st 0 D.args = some as ∧
      st' = { n := st.n + 1, regs := putR (havoc D.held st.regs) 0 (dealRV st D as), fl := .junk, sp := st.sp, cells := st.cells.filter fun c => decide (st.sp ≤ c.off) } := by
  unfold dealSt at h
  split at h
  · rename_i hc
    rw [Option.map_eq_some_iff] at h
    obtain ⟨as', h1, h2⟩ := h
    cases h2
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h1, rfl⟩
  · cases h

structure Enters (s s1 : State) : Prop where
  mem : s1.mem = s.mem
  sp : s1.sp = s.sp
  regs : ∀ r, r ≠ 30 → gpr s1 r = gpr s r
  low : ∀ r, low64 s1 r = low64 s r

theorem deal_seen (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) {ρ : Env} {st : St} {m : Mem} {s s1 : State}
    {D : Deal} {as : List Given} {vs : List Got} (hr : Rel u (onMem s0 mj) ρ st m s) (hg : Enters s s1) (h8 : D.args.length ≤ 8)
    (ha : giveAll u.zone st 0 D.args = some as) (hall : D.all M m (as.map (Given.ev ρ)) = some vs) :
    (D.all s1.mem noMem (argsSeen s1 0 D.args)).isSome = true ∧
      ∀ i, GotAt u.size (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo) (argAt vs i) (argAt (D.seen s1) i) := by
  have hlo : u.lo < 2 ^ 64 := by have := hw.zoneLe; have := hw.depthLt; omega
  have h1 := giveAll_ok (hr.core ρ (Agree.refl _ _)) hlo D.args 0 as (by omega) ha
  rw [← argsSeen_eq hg.regs D.args 0 (by omega)] at h1
  refine all_in (by rw [hg.mem]; exact within_of hw hl hr) ?_ h1 hall
  rw [List.length_map, giveAll_len _ _ _ ha]

theorem deal_pre (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) {V P : BitVec 64 → Prop} (hV : Sees V M)
    {ρ : Env} {st : St} {m : Mem} {s s1 : State} {D : Deal} {as : List Given} {vs : List Got} {hp : HeapB} {room : Nat}
    (hr : Rel u (onMem s0 mj) ρ st m s) (hg : Enters s s1) (h8 : D.args.length ≤ 8) (h16 : st.sp % 16 = 0) (hroom : u.sig.depth ≤ st.sp + room)
    (hz : u.size = 0 ∨ st.sp ≤ u.lo) (ha : giveAll u.zone st 0 D.args = some as) (hall : D.all M m (as.map (Given.ev ρ)) = some vs)
    (hlent : D.lentOk M m hp vs = true) (hown : D.ownOk M m vs = true) (hap : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a) (hmap : ∀ a, P a → (s0.mem a).isSome = true → (mj a).isSome = true) :
    Meant D hp s1 = true ∧ Ready img room V P D s0 s1 := by
  obtain ⟨h1, h2⟩ := deal_seen hw hl hr hg h8 ha hall
  have hwi : Within u.size M m s1.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo) := by rw [hg.mem]; exact within_of hw hl hr
  have hc := hr.core ρ (Agree.refl _ _)
  have hneed : D.needOk M m vs = true := by
    unfold Deal.lentOk at hlent
    simp only [Bool.and_eq_true] at hlent
    exact hlent.1.1
  have hfree : D.freesOk hp vs = true := by
    unfold Deal.lentOk at hlent
    simp only [Bool.and_eq_true] at hlent
    exact hlent.1.2
  have hapart : D.apartOk M m vs = true := by
    unfold Deal.lentOk at hlent
    simp only [Bool.and_eq_true] at hlent
    exact hlent.2
  have hdl := hw.depthLt
  have hda := hw.depthAl
  have hzl := hw.zoneLe
  have hle := hc.spLe
  have hsp : s1.sp = s0.sp - BitVec.ofNat 64 u.sig.depth + BitVec.ofNat 64 st.sp := hg.sp.trans hc.sp
  have hoff : ∀ o : BitVec 64, o.toNat < u.size → M (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) = none := by
    intro o ho
    cases hM : M (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) with
    | none => rfl
    | some v =>
      refine absurd ?_ (hl.off _ (by rw [hM]; rfl)).1
      show (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o - bot u (onMem s0 mj)).toNat < _
      rw [BitVec.add_assoc, sub_self_add, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨by unfold Meant; rw [h1, need_in hwi h2 hneed hown, apart_in hwi (by omega) hoff h2 hneed hown hapart, (frees_in h2 hfree 0#64).1]; rfl, ⟨u.sig.depth - st.sp, by omega, by omega, ?_, fun x hx => ?_⟩, fun a b h => ?_, fun a p h => ?_⟩
  · rw [hsp]
    apply BitVec.eq_of_toNat_eq
    have := s0.sp.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rcases reach_in hwi h2 hneed hown hx with h3 | ⟨o, rfl, h3⟩
    · exact .inl (hV _ h3)
    · right
      have h4 : bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o - s1.sp = BitVec.ofNat 64 u.lo + o - BitVec.ofNat 64 st.sp := by
        rw [show s1.sp = bot u (onMem s0 mj) + BitVec.ofNat 64 st.sp from hsp]
        generalize bot u (onMem s0 mj) = c
        apply BitVec.eq_of_toNat_eq
        have := c.isLt
        have := o.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [h4]
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  · rw [hg.mem, hc.out a (hap a b h)]
    exact hl.code a b h
  · rw [hg.mem]
    exact hc.mapped a (hmap a p h)

theorem zone_stack (hw : World u (onMem s0 mj)) {o : BitVec 64} (ho : o.toNat < u.size) :
    InStack s0.sp u.sig.depth (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) := by
  have h1 := hw.zoneLe
  have h2 := hw.depthLt
  show (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o - bot u (onMem s0 mj)).toNat < _
  rw [BitVec.add_assoc, sub_self_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem got_own {n : Nat} {b : BitVec 64} {vs vs' : List Got} (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (i m : Nat) (o : BitVec 64)
    (h : argAt vs i = .own m o) : m = n := by
  have := hv i
  rw [h] at this
  generalize argAt vs' i = g at this
  cases this
  rfl

theorem giveAll_own {z : Zone} {st : St} {n : Nat} {e : E} : ∀ (ws : List Width) (j : Nat) (as : List Given), giveAll z st j ws = some as →
    ∀ i : Nat, as[i]? = some (Given.own n e) → ws[i]? = some Width.x := by
  intro ws
  induction ws with
  | nil => intro j as h i hi; cases h; cases hi
  | cons w ws ih =>
    intro j as h i hi
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨g, h1, gs, h2, rfl⟩ := h
    cases i with
    | succ i => exact ih _ _ h2 i hi
    | zero =>
      cases hi
      cases w with
      | x => rfl
      | w =>
        simp only [giveE, Option.map_eq_some_iff] at h1
        obtain ⟨_, _, h⟩ := h1
        cases h

theorem seen_arg (D : Deal) (s : State) {i : Nat} (hi : i < D.args.length) : argAt (D.seen s) i = argAt (argsSeen s 0 D.args) i := by
  unfold Deal.seen Deal.all
  cases cellsAt s.mem noMem (argsSeen s 0 D.args) D.cells with
  | none => rfl
  | some gs =>
    show argAt (argsSeen s 0 D.args ++ gs) i = _
    unfold argAt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [argsSeen_len]; exact hi)]

def Said (a : Answer) (t : State) : Prop :=
  a.r = gpr t 0 ∧ a.d = low64 t 0 ∧ (∀ x b, t.mem x = some b → a.m x = b) ∧ ∀ x b, t.mem (t.sp + x) = some b → a.z x = b

def heard (t : State) : Answer := ⟨gpr t 0, low64 t 0, fun x => (t.mem x).getD 0, fun x => (t.mem (t.sp + x)).getD 0⟩

theorem heard_said (t : State) : Said (heard t) t :=
  ⟨rfl, rfl, fun x b h => by show (t.mem x).getD 0 = b; rw [h]; rfl, fun x b h => by show (t.mem (t.sp + x)).getD 0 = b; rw [h]; rfl⟩

theorem dealRV_ok {ρ' : Env} {st : St} {s s1 t : State} {D : Deal} {as : List Given} (hc : Core u ρ' (onMem s0 mj) st s)
    (hp : noPage st = true) (hg : Enters s s1) (h8 : D.args.length ≤ 8) (ha : giveAll u.zone st 0 D.args = some as) (hn : ρ' st.n = .x (gpr t 0))
    (hs : D.back.fits s1.mem noMem (D.seen s1) (gpr t 0) = true) {img mj' : Mem} (hsy : Spots img s0.pc st)
    (h1' : ∀ a b, img a = some b → mj a = some b) (h2' : ∀ a b, img a = some b → mj' a = some b) :
    RVok ρ' (onMem s0 mj') (bot u (onMem s0 mj')) (dealRV st D as) (gpr t 0) (fun _ => 0#64) := by
  have plain : RVok ρ' (onMem s0 mj') (bot u (onMem s0 mj')) (.full (.var .x st.n)) (gpr t 0) (fun _ => 0#64) := res_ok (w := .x) (r := gpr t 0) rfl hn
  unfold dealRV
  cases hb : D.back with
  | same i =>
    dsimp only
    split
    · rename_i ho
      cases hi : as[i]? with
      | none => rw [hi] at ho; cases ho
      | some g =>
        cases g with
        | val w e => rw [hi] at ho; cases ho
        | own k e =>
          have h1 := giveAll_own _ _ _ ha i hi
          have hlt : i < D.args.length := by
            rcases Nat.lt_or_ge i D.args.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at h1; cases h1
          have h2 := seen_arg D s1 hlt
          rw [seen_at, h1, Nat.zero_add] at h2
          rw [hb] at hs
          unfold Back.fits Back.said at hs
          dsimp only at hs
          rw [h2] at hs
          have hs : (gpr t 0 == gpr s1 i) = true := hs
          rw [beq_iff_eq.1 hs, hg.regs i (by omega)]
          exact rv_on h1' h2' (getR_plain hp i) (hsy.1 i) (hc.regs i (by omega)).1
    · exact plain
  | _ => exact plain

theorem own_none {D : Deal} {M z : Mem} {vs : List Got} {up : Nat} {a : Answer} {x : BitVec 64}
    (h : (D.writes M z vs a.r).any (ownHit x) = false) : D.own M z vs up a x = z x := by
  unfold Deal.own
  cases hf : (D.writes M z vs a.r).find? (ownHit x) with
  | none => rfl
  | some w =>
    have h1 := List.find?_some hf
    rw [List.any_eq_true.2 ⟨w, List.mem_of_find?_eq_some hf, h1⟩] at h
    cases h

theorem own_some {D : Deal} {M z : Mem} {vs : List Got} {up : Nat} {a : Answer} {x : BitVec 64} {b : BitVec 8}
    (h : (D.writes M z vs a.r).any (ownHit x) = true) (hb : D.own M z vs up a x = some b) :
    b = a.z (x + BitVec.ofNat 64 up) ∧ ∃ w, w ∈ D.writes M z vs a.r ∧ ownHit x w = true := by
  unfold Deal.own at hb
  cases hf : (D.writes M z vs a.r).find? (ownHit x) with
  | none =>
    rw [List.any_eq_true] at h
    obtain ⟨w, h1, h2⟩ := h
    exact absurd h2 (List.find?_eq_none.1 hf w h1)
  | some w =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    refine ⟨?_, w, h2, h1⟩
    obtain ⟨g, k, f⟩ := w
    cases g with
    | val v => cases h1
    | own n o =>
      rw [hf] at hb
      dsimp only at hb
      split at hb
      · cases hb; rfl
      · rw [Option.map_eq_some_iff] at hb
        obtain ⟨_, _, h⟩ := hb
        exact h.symm

theorem lend_plain {D : Deal} (hh : D.heapy = false) (M z : Mem) (hp : HeapB) (vs : List Got) (r : BitVec 64) :
    D.given M z vs r = none ∧ D.freed hp vs r = none := by
  unfold Deal.heapy at hh
  rw [Bool.or_eq_false_iff] at hh
  constructor
  · unfold Deal.given
    split
    · rename_i h; rw [h] at hh; cases hh.2
    · rfl
  · unfold Deal.freed
    split
    · rfl
    · rename_i h; rw [h] at hh; cases hh.1

theorem room_of (hw : World u (onMem s0 mj)) {ρ : Env} {st : St} {m : Mem} {s s1 : State} (hr : Rel u (onMem s0 mj) ρ st m s) (hg : Enters s s1) :
    u.sig.depth ≤ st.sp + (s0.sp - s1.sp).toNat := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have h1 := hw.depthLt
  have h2 := hcore.spLe
  have h3 : s1.sp = s0.sp - BitVec.ofNat 64 u.sig.depth + BitVec.ofNat 64 st.sp := hg.sp.trans hcore.sp
  rw [h3]
  bv_omega

theorem deal_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) {K : Shelf} (hK : K.Laws) (hF : ∀ a, InStack s0.sp u.sig.depth a → K.frame a)
    {W : BitVec 64 → Prop} {ρ : Env} {st st' : St} {m : Mem} {s s1 t : State} {D : Deal} {as : List Given} {vs : List Got} {hp : HeapB} (hvw : View K hp s0 M mj) {room room' : Nat}
    (hr : Rel u (onMem s0 mj) ρ st m s) (hpg : noPage st = true) (hsy : Spots img s0.pc st) (hst : dealSt u.zone room st D = some (st', as)) (hg : Enters s s1)
    (hroom' : u.sig.depth ≤ st.sp + room') (hc : Comes D img room' K hp s1 t) (hall : D.all M m (as.map (Given.ev ρ)) = some vs)
    (hlent : D.lentOk M m hp vs = true) (hown : D.ownOk M m vs = true)
    (hadd : ∀ a, inBlock (D.given s1.mem noMem (D.seen s1) (gpr t 0)) a = true → W a) :
    D.back.said M m vs (heard t).r = true ∧ st'.n = st.n + 1 ∧ ∃ mj',
      Rel u (onMem s0 mj') (ρ.set st.n (.x (heard t).r)) st' (D.own M m vs (u.lo - st.sp) (heard t)) t ∧
      Lent img s0.sp u.sig.depth (D.lend M m hp vs (heard t)) mj' ∧ Pace K s0 W ⟨true, D.heapy⟩ M mj hp (D.lend M m hp vs (heard t)) mj' (D.heap M m hp vs (heard t)) := by
  have hV := hvw.sees
  obtain ⟨h16, _, hzone, h8, hga, rfl⟩ := dealSt_inv hst
  obtain ⟨_, hv⟩ := deal_seen hw hl hr hg h8 hga hall
  have hwi : Within u.size M m s1.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo) := by rw [hg.mem]; exact within_of hw hl hr
  have hneed : D.needOk M m vs = true := by
    unfold Deal.lentOk at hlent
    simp only [Bool.and_eq_true] at hlent
    exact hlent.1.1
  have hdl := hw.depthLt
  have hzl := hw.zoneLe
  have hcore := hr.core ρ (Agree.refl _ _)
  have hsp := hg.sp
  have hmem := hg.mem
  have hspe : s1.sp = bot u (onMem s0 mj) + BitVec.ofNat 64 st.sp := by rw [hsp]; exact hcore.sp
  have hoff (x : BitVec 64) (hx : (M x).isSome = true) : ¬ InStack s0.sp u.sig.depth x := (hl.off x hx).1
  have hit_lent (x : BitVec 64) (hx : (M x).isSome = true) (h : D.hits s1 x = true) : (D.writes M m vs (heard t).r).any (lentHit x) = true := by
    rcases write_in (r := (heard t).r) hwi hv hneed h with h1 | ⟨o, rfl, h1⟩
    · exact h1
    · rw [List.any_eq_true] at h1
      obtain ⟨w, h2, h3⟩ := h1
      exact absurd (zone_stack hw (ownHit_in hown (got_own hv) h2 h3)) (hoff _ hx)
  have hit_zone (o : BitVec 64) (ho : o.toNat < u.size) (h : D.hits s1 (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) = true) :
      (D.writes M m vs (heard t).r).any (ownHit o) = true := by
    rcases write_in (r := (heard t).r) hwi hv hneed h with h1 | ⟨o', h0, h1⟩
    · exact absurd (zone_stack hw ho) (hoff _ (lentHit_in hneed h1))
    · have : o = o' := by
        have := congrArg (· - (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo)) h0
        simpa [sub_self_add] using this
      rw [this]
      exact h1
  have hit_cell (k : Nat) (hk : k < u.sig.depth) (ha : k < u.lo ∨ u.lo + u.size ≤ k) : D.hits s1 (bot u (onMem s0 mj) + BitVec.ofNat 64 k) = false := by
    rw [← Bool.not_eq_true]
    intro h
    rcases write_in (r := (heard t).r) hwi hv hneed h with h1 | ⟨o, h0, h1⟩
    · refine hoff _ (lentHit_in hneed h1) ?_
      show (bot u (onMem s0 mj) + BitVec.ofNat 64 k - bot u (onMem s0 mj)).toNat < _
      rw [sub_self_add, BitVec.toNat_ofNat]
      omega
    · rw [List.any_eq_true] at h1
      obtain ⟨w, h2, h3⟩ := h1
      have h4 := ownHit_in hown (got_own hv) h2 h3
      have h5 := congrArg (fun x => (x - bot u (onMem s0 mj)).toNat) h0
      rw [BitVec.add_assoc, sub_self_add, sub_self_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h5
      omega
  have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < u.sig.depth) (h3 : D.hits s1 (bot u (onMem s0 mj) + BitVec.ofNat 64 i) = false) :
      t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) = s.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) := by
    have h4 := hw.depthLt
    rw [hc.frame _ ?_ ?_ h3, hmem]
    rotate_left
    · rw [hmem]
      exact hcore.mapped _ (hw.stack _ (by
        show (bot u (onMem s0 mj) + BitVec.ofNat 64 i - bot u (onMem s0 mj)).toNat < _
        rw [sub_self_add, BitVec.toNat_ofNat]
        omega))
    rw [hspe, show i = st.sp + (i - st.sp) by omega, ← add_off, sub_self_add, BitVec.toNat_ofNat]
    omega
  have hout (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s1.mem x = some b := by
    rw [hmem]; exact lent_reads hl hr x b hx
  have hgive : D.given s1.mem noMem (D.seen s1) (gpr t 0) = D.given M m vs (heard t).r := given_in hwi hv hneed _
  have hblock (x : BitVec 64) (hx : inBlock (D.given M m vs (heard t).r) x = true) :
      (t.mem x).isSome = true ∧ ¬ K.has hp x ∧ ¬ InStack s0.sp u.sig.depth x ∧ img x = none := by
    obtain ⟨g1, g2, g3, g4⟩ := hc.fresh x (by rw [hgive]; exact hx)
    exact ⟨g1, g2, fun h => g3 (hF x h), g4⟩
  have hfree : D.freesOk hp vs = true := by
    unfold Deal.lentOk at hlent
    simp only [Bool.and_eq_true] at hlent
    exact hlent.1.2
  have hnext : D.next s1.mem noMem hp (D.seen s1) (gpr t 0) = D.next M m hp vs (heard t).r := by
    unfold Deal.next
    rw [hgive, (frees_in hv hfree _).2]
    rfl
  have hown' : K.own t.mem (D.next M m hp vs (heard t).r) := hnext ▸ hc.own
  have hsees := has_lend hV (hK.starts _ _ hvw.own) D m vs (heard t)
  have hlive (x : BitVec 64) (hx : (D.lend M m hp vs (heard t) x).isSome = true) (h1 : (s1.mem x).isSome = true) : (t.mem x).isSome = true := by
    rcases hsees x hx with h2 | h2
    · exact hc.mapped x (.inr (.inr h2)) h1
    · exact hK.mapped _ _ x hown' h2
  have hsaid := back_ok_ev hwi hv hneed hc.back fun x hx => by
    cases hM : M x with
    | none => rfl
    | some b => exact absurd (hV x (by rw [hM]; rfl)) (hblock x hx).2.1
  have hstk (x : BitVec 64) (hx : InStack s0.sp u.sig.depth x) : (s1.mem x).isSome = true := by
    rw [hmem]; exact hcore.mapped x (hw.stack x hx)
  have hz : ∀ x : BitVec 64, (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth ↔ InStack s0.sp u.sig.depth x := fun _ => Iff.rfl
  have hkept (x : BitVec 64) (b : BitVec 8) (hb : img x = some b) :
      (fun x => if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) x = some b := by
    show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
    have h1 := hl.code x b hb
    split
    · exact h1
    · rename_i h2
      refine hc.code x b hb ?_
      rw [hmem, hcore.out x (fun h => h2 h)]
      exact h1
  refine ⟨hsaid, rfl, fun x => if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x,
    ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩, ⟨fun x b hb => ?_, fun x b hb => ?_, fun x hx => ?_⟩,
    ⟨fun hh x => ?_, fun h => (by cases h), fun x p hx => ?_, fun x hx => ?_, fun _ => ⟨hsees, fun x p hx => ?_, hK.keep _ _ _ hown' (fun x => ?_) fun x hx => ?_⟩⟩⟩
  · obtain ⟨hag, hn⟩ := Agree.set hρ
    have hc' := hr.core ρ' hag
    refine ⟨fun r' hr' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc D.held st.regs) 0 (dealRV st D as) r' b (by decide) hh).1).elim⟩, fun _ _ hx => (by cases hx),
      fun r' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc D.held st.regs) 0 (dealRV st D as) (vkey r') b (by decide) hh).1).elim⟩, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · show RVok _ _ _ (getR (putR (havoc D.held st.regs) 0 (dealRV st D as)) r') _
      rw [getR_put _ _ _ _ (by omega)]
      by_cases h0 : r' = 0
      · subst h0
        rw [ite_eq_left ⟨rfl, by decide⟩]
        exact dealRV_ok hc' hpg hg h8 hga hn hc.back hsy hl.code hkept
      · rw [ite_eq_right (fun c => h0 c.1)]
        unfold havoc
        rw [getR_map _ _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
        split
        · rename_i hkeep
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
          rw [hc.regs r' hkeep.2, hg.regs r' hkeep.1]
          exact rv_on hl.code hkept (getR_plain hpg r') (hsy.1 r') (hc'.regs r' hr').1
        · trivial
    · obtain ⟨h9, h10, h11⟩ := havoc_held (getR_held (havoc D.held st.regs) 0 (dealRV st D as) r' (by decide) hh).1
      rw [hc.regs r' h10, hg.regs r' h11]
      exact (hc'.regs r' hr').2.1 h9
    · show VOk _ _ (getR (putR (havoc D.held st.regs) 0 (dealRV st D as)) (vkey r')) _
      rw [getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right (by unfold vkey; omega)]
      unfold havoc
      have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
      have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
        List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
      rw [getR_map _ _ _ _ hm, ite_eq_right (by omega)]
      split
      · rename_i hkeep
        rw [List.contains_iff_mem] at hkeep
        have h7 := hc.fregs _ hkeep h64.1 h64.2
        rw [hg.low, low64_key, low64_key] at h7
        exact v_on (lowOf_ok h7 (hc'.vec r').1)
      · trivial
    · obtain ⟨h9, h10, _⟩ := havoc_held (getR_held (havoc D.held st.regs) 0 (dealRV st D as) (vkey r') (by decide) hh).1
      have h7 := hc.fregs _ h10 (by unfold vkey; omega) (by unfold vkey; omega)
      rw [hg.low, low64_key, low64_key] at h7
      exact h7.trans ((hc'.vec r').2.1 h9)
    · rw [hc.sp]; exact hspe
    · have hd : d ∈ st.cells.filter fun c => decide (st.sp ≤ c.off) := hd
      rw [List.mem_filter, decide_eq_true_eq] at hd
      obtain ⟨⟨x, h4, h5⟩, h6, h7⟩ := hc'.cells d hd.1
      refine ⟨⟨x, rv_on hl.code hkept (cell_plain hpg hd.1) (hsy.2 d hd.1) h4, fun i hi => ?_⟩, h6, h7⟩
      have := hhigh (d.off + i) (by omega) (by omega) (hit_cell _ (by omega) ?_)
      · exact this.trans (h5 i hi)
      · unfold apart at h7
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h7
        omega
    · exact (ite_eq_right (fun h => ha h)).symm
    · by_cases hi : (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth
      · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
        rw [ite_eq_left hi] at ha
        exact hc.mapped a (.inr (.inl (hF a hi))) (by rw [hmem]; exact hcore.mapped a ha)
      · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
        rwa [ite_eq_right hi] at ha
  · have hzs (ho : o.toNat < u.size) : bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o = bot u (onMem s0 mj) + BitVec.ofNat 64 (u.lo + o.toNat) := by
      have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [← add_off, ← h6]
    show _ ∧ t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) = _
    cases hh : (D.writes M m vs (heard t).r).any (ownHit o) with
    | false =>
      rw [own_none hh] at ho
      obtain ⟨h4, h5⟩ := hr.zone o b ho
      refine ⟨h4, ?_⟩
      rw [← h5]
      have h9 := hit_zone o h4
      rw [hh] at h9
      rw [hzs h4] at h9 ⊢
      exact hhigh _ (by omega) (by omega) (Bool.eq_false_iff.2 fun h => (by cases h9 h))
    | true =>
      obtain ⟨rfl, w, h1, h2⟩ := own_some hh ho
      have h4 := ownHit_in hown (got_own hv) h1 h2
      refine ⟨h4, ?_⟩
      have h5 := hc.mapped _ (.inr (.inl (hF _ (zone_stack hw h4)))) (hstk _ (zone_stack hw h4))
      obtain ⟨y, h6⟩ := Option.isSome_iff_exists.1 h5
      rw [h6]
      refine congrArg some ((heard_said t).2.2.2 _ _ ?_).symm
      rw [← h6, hc.sp, hspe]
      congr 1
      rw [BitVec.add_assoc, BitVec.add_assoc]
      congr 1
      rw [BitVec.add_comm o, ← BitVec.add_assoc, ← BitVec.ofNat_add, show st.sp + (u.lo - st.sp) = u.lo by omega]
  · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
    have hsm : (D.lend M m hp vs (heard t) x).isSome = true := by rw [hb]; rfl
    unfold Deal.lend at hb
    split at hb
    · rename_i hin
      cases hb
      obtain ⟨h3, _, h2, _⟩ := hblock x hin
      obtain ⟨y, h4⟩ := Option.isSome_iff_exists.1 h3
      rw [ite_eq_right (show ¬ (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth from h2), h4, (heard_said t).2.2.1 x y h4]
    · split at hb
      · cases hb
      · rw [Option.map_eq_some_iff] at hb
        obtain ⟨y, h1, h2⟩ := hb
        have h3 := hoff x (by rw [h1]; rfl)
        rw [ite_eq_right (show ¬ (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth from h3)]
        split at h2
        · rename_i hkeep
          subst h2
          rw [Bool.and_eq_true, Bool.not_eq_true'] at hkeep
          rw [hc.tidy hkeep.1 x (hV x (by rw [h1]; rfl)) (by rw [hout x y h1]; rfl) (Bool.eq_false_iff.2 fun h => by
            have := hit_lent x (by rw [h1]; rfl) h
            rw [hkeep.2] at this
            cases this)]
          exact hout x y h1
        · obtain ⟨z, h4⟩ := Option.isSome_iff_exists.1 (hlive x hsm (by rw [hout x y h1]; rfl))
          rw [h4, ← h2, (heard_said t).2.2.1 x z h4]
  · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
    have h1 := hl.code x b hb
    split
    · exact h1
    · rename_i h2
      refine hc.code x b hb ?_
      rw [hmem, hcore.out x (fun h => h2 h)]
      exact h1
  · unfold Deal.lend at hx
    split at hx
    · rename_i hin
      exact (hblock x hin).2.2
    · split at hx
      · cases hx
      · refine hl.off x ?_
        rwa [Option.isSome_map] at hx
  · obtain ⟨k1, k2⟩ := lend_plain hh M m hp vs (heard t).r
    unfold Deal.lend
    rw [k1, k2]
    simp only [inBlock, Bool.false_eq_true, ite_false, Option.isSome_map]
  · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
    split
    · exact hx
    · refine hc.mapped x p ?_
      rw [hmem]
      exact hcore.mapped x hx
  · unfold Deal.lend at hx
    split at hx
    · rename_i hin
      exact .inr (hadd x (by rw [hgive]; exact hin))
    · split at hx
      · cases hx
      · left
        rwa [Option.isSome_map] at hx
  · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
    have h1 := hvw.kept x p hx
    split
    · exact h1
    · refine hc.mapped x p ?_
      rw [hmem]
      exact hcore.mapped x h1
  · by_cases hi : (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth
    · exact .inl (hF x hi)
    · exact .inr (.inr (ite_eq_right hi))
  · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
    split
    · rename_i hi
      exact hw.stack x hi
    · exact hx

end

end A64Run
