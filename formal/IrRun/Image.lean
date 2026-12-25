import Ir
set_option autoImplicit false

namespace Ir

structure Piece where
  base : Word
  kind : Kind
  data : List UInt8

def blit (b : Bytes) (a : Nat) : List UInt8 → Bytes
  | [] => b
  | x :: xs => blit (if x = 0 then b else b.insert a x) (a + 1) xs

def putAll (b : Bytes) (a : Nat) : List UInt8 → Bytes
  | [] => b
  | x :: xs => putAll (b.insert a x) (a + 1) xs

def Piece.lay (p : Piece) (m : Mem) : Mem :=
  if p.data = [] then m
  else if p.data.length ≤ 4096 then ⟨putAll m.bytes p.base.toNat p.data, ⟨p.base, p.data.length, p.kind⟩ :: m.live, m.thread⟩
  else ⟨blit (m.bytes.clear ⟨p.base.toNat, (p.base.toNat + p.data.length)⟩) p.base.toNat p.data, ⟨p.base, p.data.length, p.kind⟩ :: m.live, m.thread⟩

def image : List Piece → Mem
  | [] => ⟨∅, [], 0⟩
  | p :: ps => p.lay (image ps)

def ordered : Nat → List Piece → Bool
  | _, [] => true
  | lo, p :: ps => if p.data = [] then ordered lo ps
      else decide (lo ≤ p.base.toNat) && decide ((p.base.toNat + p.data.length) ≤ 2 ^ 64) && ordered (p.base.toNat + p.data.length) ps

theorem blit_get (l : List UInt8) : ∀ (b : Bytes) (a x : Nat), (∀ y, a ≤ y → y < a + l.length → b[y]? = some 0) →
    (blit b a l)[x]? = if a ≤ x ∧ x < a + l.length then l[x - a]? else b[x]? := by
  induction l with
  | nil => intro b a x _; rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl
  | cons v l ih =>
    intro b a x h
    simp only [List.length_cons] at h ⊢
    have hB : ∀ y, (if v = 0 then b else b.insert a v)[y]? = if a = y then some v else b[y]? := by
      intro y
      by_cases hv : v = 0
      · simp only [hv, ite_true]
        split
        · rename_i he; exact h y (by omega) (by omega)
        · rfl
      · simp only [hv, ite_false, Bytes.getElem?_insert]
    rw [blit, ih _ _ x (fun y h1 h2 => by rw [hB, ite_eq_right (by omega)]; exact h y (by omega) (by omega)), hB]
    by_cases hx : a = x
    · subst hx
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
      rfl
    · by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + l.length
      · obtain ⟨k, rfl⟩ : ∃ k, x = a + 1 + k := ⟨x - (a + 1), by omega⟩
        rw [ite_eq_left h1, ite_eq_left (by omega), show a + 1 + k - (a + 1) = k by omega,
          show a + 1 + k - a = k + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right h1, ite_eq_right hx, ite_eq_right (by omega)]

theorem putAll_get (l : List UInt8) : ∀ (b : Bytes) (a x : Nat),
    (putAll b a l)[x]? = if a ≤ x ∧ x < a + l.length then l[x - a]? else b[x]? := by
  induction l with
  | nil => intro b a x; rw [ite_eq_right (by simp only [List.length_nil]; omega)]; rfl
  | cons v l ih =>
    intro b a x
    simp only [List.length_cons]
    rw [putAll, ih, Bytes.getElem?_insert]
    by_cases hx : a = x
    · subst hx
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
      rfl
    · by_cases h1 : a + 1 ≤ x ∧ x < a + 1 + l.length
      · rw [ite_eq_left h1, ite_eq_left (by omega), show x - a = (x - (a + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right h1, ite_eq_right hx, ite_eq_right (by omega)]

theorem Piece.lay_byte (p : Piece) (m : Mem) (x : Word) : (p.lay m).byte x =
    if p.base.toNat ≤ x.toNat ∧ x.toNat < (p.base.toNat + p.data.length) then p.data[x.toNat - p.base.toNat]? else m.byte x := by
  unfold Piece.lay
  by_cases h : p.data = []
  · rw [ite_eq_left h, ite_eq_right (by simp only [h, List.length_nil]; omega)]
  · rw [ite_eq_right h]
    by_cases hs : p.data.length ≤ 4096
    · rw [ite_eq_left hs]
      exact putAll_get _ _ _ _
    rw [ite_eq_right hs]
    simp only [Mem.byte]
    rw [blit_get]
    · by_cases h : p.base.toNat ≤ x.toNat ∧ x.toNat < p.base.toNat + p.data.length
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Bytes.getElem?_clear, ite_eq_right (by rw [Span.has_iff]; exact h)]
    · intro y h1 h2
      rw [Bytes.getElem?_clear, ite_eq_left ((Span.has_iff _ _).mpr ⟨h1, h2⟩)]

structure Laid (lo : Nat) (ps : List Piece) (m : Mem) : Prop where
  ok : m.Ok
  low : ∀ r ∈ m.live, lo ≤ r.base.toNat
  live : ∀ p ∈ ps, p.data ≠ [] → (⟨p.base, p.data.length, p.kind⟩ : Region) ∈ m.live
  byte : ∀ p ∈ ps, ∀ (k : Nat) (b : UInt8), p.data[k]? = some b → m.byte (p.base + BitVec.ofNat 64 k) = some b

theorem image_laid : ∀ (ps : List Piece) (lo : Nat), ordered lo ps = true → Laid lo ps (image ps)
  | [], lo, _ => ⟨⟨.nil, by simp [image], fun a b h => by simp [image, Mem.byte] at h⟩, by simp [image], by simp, by simp⟩
  | p :: ps, lo, h => by
    unfold ordered at h
    split at h
    · rename_i hp
      have ih := image_laid ps lo h
      have he : image (p :: ps) = image ps := by simp [image, Piece.lay, hp]
      rw [he]
      refine ⟨ih.ok, ih.low, fun q hq hd => ?_, fun q hq k b hb => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact absurd hp hd
        · exact ih.live q hq hd
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [hp] at hb; simp at hb
        · exact ih.byte q hq k b hb
    · rename_i hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have ih := image_laid ps (p.base.toNat + p.data.length) h3
      have hn : 0 < p.data.length := List.length_pos_iff.mpr hp
      have hl : (image (p :: ps)).live = ⟨p.base, p.data.length, p.kind⟩ :: (image ps).live := by
        simp only [image, Piece.lay, hp, ite_false]
        split <;> rfl
      have hb : ∀ x, (image (p :: ps)).byte x = _ := fun x => Piece.lay_byte p (image ps) x
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hl]
        refine List.pairwise_cons.mpr ⟨fun r hr => ?_, ih.ok.apart⟩
        have := ih.low r hr
        simp only [Region.apart, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨fun he => ?_, by omega⟩
        have : p.base.toNat = r.base.toNat := congrArg BitVec.toNat he
        omega
      · rw [hl]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h2
        · exact ih.ok.fits r hr
      · intro a b hab
        rw [hb] at hab
        rw [hl]
        split at hab
        · rename_i hr
          refine ⟨_, List.mem_cons_self, ?_⟩
          simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
          omega
        · obtain ⟨r, hr, hq⟩ := ih.ok.tidy a b hab
          exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩
      · rw [hl]
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h1
        · have := ih.low r hr; omega
      · rw [hl]
        intro q hq hd
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.live q hq hd)
      · intro q hq k b hk
        have hlt : k < q.data.length := (List.getElem?_eq_some_iff.mp hk).1
        rcases List.mem_cons.mp hq with rfl | hq
        · have ht : (q.base + BitVec.ofNat 64 k).toNat = q.base.toNat + k := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hb, ite_eq_left (by omega), ht, Nat.add_sub_cancel_left]
          exact hk
        · have hne : q.data ≠ [] := by intro h; rw [h] at hlt; simp at hlt
          have h4 := ih.live q hq hne
          have h5 := ih.low _ h4
          have h6 := ih.ok.fits _ h4
          simp only at h5 h6
          have ht : (q.base + BitVec.ofNat 64 k).toNat = q.base.toNat + k := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hb, ite_eq_right (by omega)]
          exact ih.byte q hq k b hk

theorem Laid.holds {lo : Nat} {ps : List Piece} {m : Mem} (h : Laid lo ps m) {p : Piece} (hp : p ∈ ps) :
    m.Holds p.base p.data := by
  refine ⟨?_, h.byte p hp⟩
  unfold Mem.reach
  split
  · rfl
  · rename_i hn
    rw [ite_eq_left]
    refine List.any_eq_true.mpr ⟨_, h.live p hp (fun he => hn (by simp [he])), ?_⟩
    simp [Region.has]

end Ir
