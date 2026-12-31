import A64Safe.Stride

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Region

open A64 A64Run A64Safe.Lent

def sameF (n : Nat) (e : Nat × Nat) : Fact := ⟨.x, ⟨0, [(e.1, 2 ^ 64 - 2 ^ (64 - e.2)), (n + e.1, 2 ^ (64 - e.2))]⟩, 0, 0⟩

def upF (n : Nat) (f : Fact) : Fact := ⟨f.w, ⟨f.l.c, f.l.l.map fun q => (n + q.1, q.2)⟩, f.lo, f.hi⟩

def pre (ws : List Width) (rs : List Rng) (fs : List Fact) (es : List (Nat × Nat)) : Ask := ⟨rs ++ rs, Lent.twin ws ++ fs ++ es.map (sameF ws.length) ++ fs.map (upF ws.length)⟩

def ok (p : Lent.Plan) (z : List Nat) (bs : List Blk) (c : Cfg) (a : Ask) : Bool :=
  c.sk.isEmpty && c.cut == 0 && p.B.all (fun b => ebelow p.ws.length b.1 && ebelow p.ws.length b.2) &&
    decide (c.ps[0]? = some (p.ws ++ p.ws)) && passes c (Stride.quests p z bs c) a

variable {args : List Val} {c : Cfg}

theorem stays {p : Lent.Plan} {z : List Nat} {bs : List Blk} {a : Ask} (hc : ok p z bs c a = true) (hz : Stride.Even z p.B args) (hw : p.ws = args.map Val.wd) :
    ∀ h xs, Lent.Holds c args h xs → BlkP (Lent.bufs p.B args) (Lent.Holds c args) (blockAt bs h) xs := by
  have hlen : p.ws.length = args.length := by rw [hw, List.length_map]
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h4⟩, _⟩, h6⟩ := hc
  have hs : c.sk = [] := List.isEmpty_iff.1 h1
  rw [hlen] at h4
  rintro h xs ⟨ws, I, e1, e2, e3⟩
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at e1; cases e1
  simp only [passes, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h6
  have h7 := h6.1.2 h hh
  unfold headOk at h7
  rw [e1, e2] at h7
  simp only [Bool.and_eq_true] at h7
  have hlive : Stride.dead I = false := by
    cases hd : Stride.dead I with
    | false => rfl
    | true =>
      unfold Stride.dead at hd
      rw [List.any_eq_true] at hd
      obtain ⟨f, hf, hr⟩ := hd
      have h8 := (e3.2 _ fun _ _ => rfl).fs f hf
      have h9 := Nat.le_trans h8.1 h8.2
      have hr := of_decide_eq_true hr
      omega
  have hbody : A64Safe.body (Stride.quests p z bs c) h = Stride.quest p z (blockAt bs h) ws.length := by
    unfold A64Safe.body Stride.quests
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
    show (if ((c.invs[h]?).map Stride.dead).getD false then _ else Stride.quest p z (blockAt bs h) (c.ps.getD h []).length) = _
    rw [e2]
    show (if Stride.dead I then _ else _) = _
    rw [hlive, List.getD_eq_getElem?_getD, e1]; rfl
  have hcut : split c (A64Safe.body (Stride.quests p z bs c) h) = A64Safe.body (Stride.quests p z bs c) h := by
    unfold split
    rw [beq_iff_eq] at h2
    simp [h2]
  rw [hcut, hbody] at h7
  have hl : ws.length = xs.length + args.length := by
    rw [← e3.1, List.length_map, List.length_append, Nat.add_comm]
  rw [hl] at h7
  have hg := e3.2
  rw [List.length_append, Nat.add_comm] at hg
  exact Stride.moves_ok hs hz hw h4 _ _ _ _ _ _ _ (Lent.Lift.start args xs) h7.2 hg

theorem stays_of {p : Lent.Plan} {z : List Nat} {bs : List Blk} {a : Ask} {X : Bufs} (hc : ok p z bs c a = true) (hz : Stride.Even z p.B args) (hw : p.ws = args.map Val.wd) (hb : Lent.bufs p.B args = X) :
    ∀ h xs, Lent.Holds c args h xs → BlkP X (Lent.Holds c args) (blockAt bs h) xs := by
  subst hb
  exact stays hc hz hw

theorem starts {p : Lent.Plan} {z : List Nat} {bs : List Blk} {a : Ask} (hc : ok p z bs c a = true) (hw : p.ws = args.map Val.wd) (hi : meets (args ++ args) a = true) :
    Lent.Holds c args 0 args := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, h5⟩, h6⟩ := hc
  exact first_ok h6 (by rw [h5, List.map_append, hw]) hi

def σ (as : List Val) : Nat → BitVec 64 := fun i => (envOf as i).at64

theorem env_left (as xs : List Val) {i : Nat} (h : i < as.length) : σ (as ++ xs) i = σ as i := by
  unfold σ envOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem env_right (as xs : List Val) (i : Nat) : σ (as ++ xs) (as.length + i) = σ xs i := by
  unfold σ envOf
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem held_iff (as : List Val) (fs : List Fact) : held as fs = true ↔ ∀ f ∈ fs, f.on (σ as) := by
  unfold held
  rw [List.all_eq_true]
  refine forall_congr' fun f => forall_congr' fun _ => ?_
  show (decide _ && decide _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact Iff.rfl

def low (n : Nat) (f : Fact) : Bool := f.l.l.all fun q => decide (q.1 < n)

theorem vals_left (as xs : List Val) : ∀ l : List (Nat × Nat), l.all (fun q => decide (q.1 < as.length)) = true → vals (σ (as ++ xs)) l = vals (σ as) l
  | [], _ => rfl
  | (i, k) :: t, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [vals, env_left as xs h.1, vals_left as xs t h.2]

theorem on_left {as xs : List Val} {f : Fact} (hl : low as.length f = true) (h : f.on (σ as)) : f.on (σ (as ++ xs)) := by
  unfold Fact.on Lin.val at h ⊢
  rw [vals_left as xs f.l.l hl]
  exact h

theorem vals_right (as xs : List Val) : ∀ l : List (Nat × Nat), vals (σ (as ++ xs)) (l.map fun q => (as.length + q.1, q.2)) = vals (σ xs) l
  | [] => rfl
  | (i, k) :: t => by simp only [List.map_cons, vals, env_right as xs, vals_right as xs t]

theorem on_right {as xs : List Val} {f : Fact} (h : f.on (σ xs)) : (upF as.length f).on (σ (as ++ xs)) := by
  unfold Fact.on Lin.val at h ⊢
  unfold upF
  rw [vals_right as xs f.l.l]
  exact h

theorem twins (as : List Val) (ws : List Width) (hw : ws.length = as.length) : ∀ f ∈ Lent.twin ws, f.on (σ (as ++ as)) := by
  intro f hf
  unfold Lent.twin at hf
  rw [List.mem_map] at hf
  obtain ⟨⟨w, i⟩, hm, rfl⟩ := hf
  have hi : i < as.length := by
    have := List.mem_zipIdx hm
    omega
  have e : nat .x ((⟨0, [(i, 1), (ws.length + i, minus1)]⟩ : Lin).val (σ (as ++ as))) = 0 := by
    rw [hw]
    simp only [Lin.val, vals, env_left as as hi, env_right, minus1_mul]
    simp only [nat, of64, BitVec.ofNat_eq_ofNat, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add]
    rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
    rfl
  exact ⟨Nat.zero_le _, Nat.le_of_eq e⟩

theorem scaled {u v m x : Nat} (hp : u * v = 2 ^ 64) (hle : u ≤ 2 ^ 64) : u * (x + v * m) + (2 ^ 64 - u) * x = 2 ^ 64 * (x + m) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, hp, Nat.sub_mul, Nat.mul_add]
  have := Nat.mul_le_mul_right x hle
  omega

theorem sames (as : List Val) (e : Nat × Nat) (hj : e.1 < as.length) (hk : e.2 ≤ 64) : (sameF as.length e).on (σ (as ++ as)) := by
  obtain ⟨j, k⟩ := e
  have e : (Lin.val (σ (as ++ as)) ⟨0, [(j, 2 ^ 64 - 2 ^ (64 - k)), (as.length + j, 2 ^ (64 - k))]⟩).toNat = 0 := by
    have hp : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    have hle : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    show (BitVec.ofNat 64 0 + (BitVec.ofNat 64 (2 ^ 64 - 2 ^ (64 - k)) * σ (as ++ as) j + (BitVec.ofNat 64 (2 ^ (64 - k)) * σ (as ++ as) (as.length + j) + 0#64))).toNat = 0
    rw [env_left as as hj, env_right, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod, Nat.add_comm, show 2 ^ (64 - k) * (σ as j).toNat = 2 ^ (64 - k) * ((σ as j).toNat + 2 ^ k * 0) from by rw [Nat.mul_zero, Nat.add_zero],
      scaled hp hle]
    exact Nat.mul_mod_right _ _
  exact ⟨Nat.zero_le _, Nat.le_of_eq e⟩

theorem enters {ws : List Width} {rs : List Rng} {fs : List Fact} {es : List (Nat × Nat)} (hes : es.all (fun e => decide (e.1 < args.length) && decide (e.2 ≤ 64)) = true) (hw : ws.length = args.length) (hr : rs.length = args.length) (hl : fs.all (low args.length) = true)
    (hi : inside args rs = true) (hf : held args fs = true) : meets (args ++ args) (pre ws rs fs es) = true := by
  unfold meets pre
  rw [Bool.and_eq_true]
  refine ⟨Lent.inside_append hr.symm hi hi, (held_iff _ _).2 fun f hm => ?_⟩
  rcases List.mem_append.1 hm with h | h
  rotate_left
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    rw [hw]
    exact on_right ((held_iff _ _).1 hf g hg)
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact twins args ws hw f h
    · exact on_left (List.all_eq_true.1 hl f h) ((held_iff _ _).1 hf f h)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
    have := List.all_eq_true.1 hes e he
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    rw [hw]
    exact sames args e this.1 this.2

theorem meets_all {rs : List Rng} {fs : List Fact} (hi : inside args rs = true) (hf : held args fs = true) : meets args ⟨rs, fs⟩ = true := by
  unfold meets
  rw [hi, hf]
  rfl

theorem held_cons {f : Fact} {fs : List Fact} (h : f.on (σ args)) (t : held args fs = true) : held args (f :: fs) = true :=
  (held_iff _ _).2 fun g hg => by
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h
    · exact (held_iff _ _).1 t g hg

def half : Nat := 2 ^ 63 - 1

def gapF (i j : Nat) : Fact := ⟨.x, ⟨0, [(j, 1), (i, minus1)]⟩, 0, half⟩

def stepF (i j k : Nat) : Fact := ⟨.x, ⟨0, [(j, 2 ^ (64 - k)), (i, 2 ^ 64 - 2 ^ (64 - k))]⟩, 0, 0⟩

theorem gap {i j : Nat} {s : Sub} (h : (s i).toNat ≤ (s j).toNat) (hl : (s j).toNat - (s i).toNat < 2 ^ 63) : (gapF i j).on s := by
  have e : Lin.val s ⟨0, [(j, 1), (i, minus1)]⟩ = s j - s i := by
    simp only [Lin.val, vals, minus1_mul, BitVec.ofNat_eq_ofNat, BitVec.one_mul, BitVec.add_zero, BitVec.zero_add]
    exact (BitVec.sub_eq_add_neg _ _).symm
  refine ⟨Nat.zero_le _, ?_⟩
  show (Lin.val s ⟨0, [(j, 1), (i, minus1)]⟩).toNat ≤ half
  rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 h)]
  unfold half
  omega

theorem step {i j k : Nat} {s : Sub} (hk : k ≤ 64) (h : (s i).toNat ≤ (s j).toNat) (hd : ((s j).toNat - (s i).toNat) % 2 ^ k = 0) : (stepF i j k).on s := by
  have e : (Lin.val s ⟨0, [(j, 2 ^ (64 - k)), (i, 2 ^ 64 - 2 ^ (64 - k))]⟩).toNat = 0 := by
    have hp : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel hk]
    have hle : 2 ^ (64 - k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hd
    have ha : (s j).toNat = (s i).toNat + 2 ^ k * m := by omega
    show (BitVec.ofNat 64 0 + (BitVec.ofNat 64 (2 ^ (64 - k)) * s j + (BitVec.ofNat 64 (2 ^ 64 - 2 ^ (64 - k)) * s i + 0#64))).toNat = 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_mul_mod, Nat.mod_mul_mod, ← Nat.add_mod, ha, scaled hp hle]
    exact Nat.mul_mod_right _ _
  exact ⟨Nat.zero_le _, Nat.le_of_eq e⟩

def brimF (i j k : Nat) : Fact := ⟨.x, (((Lin.atom j).sub (.atom i)).sub (.atom k)).norm .x, 0, half⟩

def pastF (i j k : Nat) : Fact := ⟨.x, ((Lin.atom k).sub ((Lin.atom j).sub (.atom i))).norm .x, 1, half⟩

def runF (i j : Nat) : Fact := ⟨.x, ((Lin.atom j).sub (.atom i)).norm .x, 0, half⟩

theorem run {i j : Nat} {s : Sub} (h : (s i).toNat ≤ (s j).toNat) (hl : (s j).toNat - (s i).toNat < 2 ^ 63) : (runF i j).on s := by
  have e : nat .x ((runF i j).l.val s) = (s j - s i).toNat := by
    unfold runF
    rw [nat_norm, Lin.val_sub, Lin.val_atom, Lin.val_atom]
    rfl
  refine ⟨Nat.zero_le _, ?_⟩
  show nat .x ((runF i j).l.val s) ≤ half
  rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 h)]
  unfold half
  omega

theorem brim {i j k n : Nat} {s : Sub} (hn : (s k).toNat = n) (h : (s i).toNat ≤ (s j).toNat) (hl : (s j).toNat - (s i).toNat < 2 ^ 63) (hk : 1 * n ≤ (s j).toNat - (s i).toNat) : (brimF i j k).on s := by
  have h1 : (s j - s i).toNat = (s j).toNat - (s i).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 h)
  have h2 : (s j - s i - s k).toNat = (s j).toNat - (s i).toNat - n := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h1, hn]; omega)), h1, hn]
  have e : nat .x ((brimF i j k).l.val s) = (s j - s i - s k).toNat := by
    unfold brimF
    rw [nat_norm, Lin.val_sub, Lin.val_sub, Lin.val_atom, Lin.val_atom, Lin.val_atom]
    rfl
  refine ⟨Nat.zero_le _, ?_⟩
  show nat .x ((brimF i j k).l.val s) ≤ half
  rw [e, h2]
  unfold half
  omega

theorem past {i j k n : Nat} {s : Sub} (hn : (s k).toNat = n) (h : (s i).toNat ≤ (s j).toNat) (hk : ¬ 1 * n ≤ (s j).toNat - (s i).toNat) (hj : n < 2 ^ 63) : (pastF i j k).on s := by
  have h1 : (s j - s i).toNat = (s j).toNat - (s i).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 h)
  have h2 : (s k - (s j - s i)).toNat = n - ((s j).toNat - (s i).toNat) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h1, hn]; omega)), h1, hn]
  have e : nat .x ((pastF i j k).l.val s) = (s k - (s j - s i)).toNat := by
    unfold pastF
    rw [nat_norm, Lin.val_sub, Lin.val_sub, Lin.val_atom, Lin.val_atom, Lin.val_atom]
    rfl
  constructor
  · show 1 ≤ nat .x ((pastF i j k).l.val s)
    rw [e, h2]
    omega
  · show nat .x ((pastF i j k).l.val s) ≤ half
    rw [e, h2]
    unfold half
    omega

theorem low_w (a : BitVec 32) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide))

theorem shorter {a : BitVec 64} {m n : Nat} {t : Bufs} {M : Mem} (h : m ≤ n) (hc : Covers ((a, n) :: t) M) : Covers ((a, m) :: t) M := fun b hb x hx => by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact hc _ (List.mem_cons_self ..) x (Nat.lt_of_lt_of_le hx h)
  · exact hc b (List.mem_cons_of_mem _ hb) x hx

theorem under {b : BitVec 64 × Nat} {t u : Bufs} {M : Mem} (h : Covers t M → Covers u M) (hc : Covers (b :: t) M) : Covers (b :: u) M := fun c hb x hx => by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact hc _ (List.mem_cons_self ..) x hx
  · exact h (fun d hd => hc d (List.mem_cons_of_mem _ hd)) c hb x hx

theorem len_gap {a b : BitVec 64} (h : a.toNat ≤ b.toNat) : (b - a).toNat = b.toNat - a.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 h)

end A64Safe.Region
