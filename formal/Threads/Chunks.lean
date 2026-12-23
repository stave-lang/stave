import Model

namespace Threads

section Chunks

def chunkOf (n w : Nat) : Nat := max 1 (n / (w * 16))

def chunks (n ch : Nat) : Nat := (n - 1) / ch + 1

def chunkLo (lo ch c : Nat) : Nat := lo + c * ch

def chunkHi (lo hi ch c : Nat) : Nat := if hi - chunkLo lo ch c < ch then hi else chunkLo lo ch c + ch

theorem chunkLo_lt {lo hi ch c : Nat} (h : lo < hi) (hc : 0 < ch) (hn : c < chunks (hi - lo) ch) : chunkLo lo ch c < hi := by
  unfold chunks at hn
  have h1 : c ≤ (hi - lo - 1) / ch := by omega
  have h2 := (Nat.le_div_iff_mul_le hc).mp h1
  unfold chunkLo
  omega

theorem chunkHi_le {lo hi ch c : Nat} (h : lo < hi) (hc : 0 < ch) (hn : c < chunks (hi - lo) ch) : chunkHi lo hi ch c ≤ hi := by
  have := chunkLo_lt h hc hn
  unfold chunkHi
  split <;> omega

theorem chunkLo_lt_hi {lo hi ch c : Nat} (h : lo < hi) (hc : 0 < ch) (hn : c < chunks (hi - lo) ch) :
    chunkLo lo ch c < chunkHi lo hi ch c := by
  have := chunkLo_lt h hc hn
  unfold chunkHi
  split <;> omega

theorem chunkLo_succ {lo ch c : Nat} : chunkLo lo ch (c + 1) = chunkLo lo ch c + ch := by
  unfold chunkLo
  rw [Nat.succ_mul]
  omega

theorem chunkLo_mono {lo ch c d : Nat} (h : c ≤ d) : chunkLo lo ch c ≤ chunkLo lo ch d := by
  unfold chunkLo
  have := Nat.mul_le_mul_right ch h
  omega

theorem chunkHi_succ {lo hi ch c : Nat} : chunkHi lo hi ch c ≤ chunkLo lo ch (c + 1) := by
  rw [chunkLo_succ]
  unfold chunkHi
  split <;> omega

theorem chunkLo_past {lo hi ch : Nat} (hc : 0 < ch) : hi ≤ chunkLo lo ch (chunks (hi - lo) ch) := by
  unfold chunkLo chunks
  have := Nat.lt_div_mul_add (a := hi - lo - 1) hc
  rw [Nat.succ_mul]
  omega

theorem chunks_cover {lo hi ch : Nat} (h : lo < hi) (hc : 0 < ch) (i : Nat) :
    (lo ≤ i ∧ i < hi) ↔ ∃ c, c < chunks (hi - lo) ch ∧ chunkLo lo ch c ≤ i ∧ i < chunkHi lo hi ch c := by
  constructor
  · rintro ⟨h1, h2⟩
    have hle : chunkLo lo ch ((i - lo) / ch) ≤ i := by
      have := Nat.div_mul_le_self (i - lo) ch
      unfold chunkLo; omega
    have hlt : i < chunkLo lo ch ((i - lo) / ch) + ch := by
      have := Nat.lt_div_mul_add (a := i - lo) hc
      unfold chunkLo; omega
    refine ⟨(i - lo) / ch, ?_, hle, ?_⟩
    · unfold chunks
      have : (i - lo) / ch ≤ (hi - lo - 1) / ch := Nat.div_le_div_right (by omega)
      omega
    · unfold chunkHi
      split <;> omega
  · rintro ⟨c, h1, h2, h3⟩
    have h4 := chunkHi_le h hc h1
    have h5 : lo ≤ chunkLo lo ch c := Nat.le_add_right _ _
    omega

set_option linter.unusedVariables false in
theorem chunks_apart {lo hi ch c d : Nat} (h : lo < hi) (hc : 0 < ch) (hcd : c < d) (hd : d < chunks (hi - lo) ch) :
    chunkHi lo hi ch c ≤ chunkLo lo ch d := Nat.le_trans chunkHi_succ (chunkLo_mono hcd)

theorem chunkOf_pos {n w : Nat} : 0 < chunkOf n w := by unfold chunkOf; omega

theorem chunks_small {n w : Nat} (hw : 0 < w) : chunks n (chunkOf n w) ≤ 32 * w := by
  unfold chunks chunkOf
  have hp : 0 < w * 16 := by omega
  have h1 := Nat.lt_div_mul_add (a := n) hp
  generalize n / (w * 16) = q at h1 ⊢
  have hm : 0 < max 1 q := by omega
  suffices (n - 1) / max 1 q < 32 * w by omega
  rw [Nat.div_lt_iff_lt_mul hm]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp at h1 ⊢; omega
  · rw [show max 1 q = q by omega]
    have h2 : 16 * w ≤ q * (w * 16) := by
      rw [Nat.mul_comm 16 w]; exact Nat.le_mul_of_pos_left _ hq
    have h3 : 32 * w * q = q * (w * 16) + q * (w * 16) := by
      rw [Nat.mul_comm (32 * w) q, ← Nat.mul_add]; congr 1; omega
    omega

structure Counter where
  value : Nat
  stopped : List Bool
  taken : List (Nat × Nat)

inductive Claim (total : Nat) : Counter → Counter → Prop
  | some {s : Counter} {i} : s.stopped[i]? = some false → s.value < total →
      Claim total s ⟨s.value + 1, s.stopped, (i, s.value) :: s.taken⟩
  | none {s : Counter} {i} : s.stopped[i]? = some false → ¬ s.value < total →
      Claim total s ⟨s.value + 1, s.stopped.set i true, s.taken⟩

inductive Claims (total : Nat) : Counter → Counter → Prop
  | refl {s} : Claims total s s
  | step {s t u} : Claims total s t → Claim total t u → Claims total s u

def Counter.start (workers : Nat) : Counter := ⟨0, List.replicate workers false, []⟩

theorem range_reverse_step {v : Nat} : (List.range (v + 1)).reverse = v :: (List.range v).reverse := by
  rw [List.range_succ, List.reverse_append]; rfl

theorem claims_inv {total workers : Nat} {s : Counter} (h : Claims total (.start workers) s) :
    s.taken.map (·.2) = (List.range (min s.value total)).reverse ∧ s.value ≤ total + s.stopped.count true ∧
      s.stopped.length = workers ∧ (0 < s.stopped.count true → total ≤ s.value) := by
  induction h with
  | refl => simp [Counter.start, List.count_replicate]
  | step _ hc ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    cases hc with
    | some hi hv =>
      refine ⟨?_, ?_, h3, fun g => ?_⟩
      · simp only [List.map_cons, h1]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), range_reverse_step]
      · show _ + 1 ≤ _; omega
      · have := h4 g; omega
    | none hi hv =>
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      have hg := (List.getElem?_eq_some_iff.mp hi).2
      have hcount := List.count_set (l := (_ : Counter).stopped) (a := true) (b := true) hlt
      rw [hg] at hcount
      simp at hcount
      refine ⟨?_, ?_, by simp [h3], fun _ => ?_⟩
      · simp only [h1]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      · simp only [hcount]; omega
      · show _ ≤ _ + 1; omega

theorem claimed_once {total workers : Nat} {s : Counter} (h : Claims total (.start workers) s) :
    (s.taken.map (·.2)).Nodup ∧ ∀ c ∈ s.taken.map (·.2), c < total := by
  rw [(claims_inv h).1]
  refine ⟨List.pairwise_reverse.mpr (List.nodup_range.imp Ne.symm), fun c hc => ?_⟩
  rw [List.mem_reverse, List.mem_range] at hc
  omega

theorem claimed_all {total workers : Nat} {s : Counter} (h : Claims total (.start workers) s) (hw : 0 < workers)
    (hs : ∀ b ∈ s.stopped, b = true) : (s.taken.map (·.2)).Perm (List.range total) := by
  obtain ⟨h1, _, h3, h4⟩ := claims_inv h
  have hc : s.stopped.count true = s.stopped.length := List.count_eq_length.mpr (fun b hb => (hs b hb).symm)
  rw [h1, Nat.min_eq_right (h4 (by omega))]
  exact List.reverse_perm _

theorem counter_small {total workers : Nat} {s : Counter} (h : Claims total (.start workers) s) :
    s.value ≤ total + workers := by
  obtain ⟨_, h2, h3, _⟩ := claims_inv h
  have := List.count_le_length (a := true) (l := s.stopped)
  omega

theorem claim_ready {total : Nat} {s : Counter} {i : Nat} (h : s.stopped[i]? = some false) : ∃ s', Claim total s s' := by
  by_cases hv : s.value < total
  · exact ⟨_, .some h hv⟩
  · exact ⟨_, .none h hv⟩

theorem par_for_counter_fits {lo hi workers : Nat} {s : Counter} (hw : 0 < workers)
    (hs : Claims (chunks (hi - lo) (chunkOf (hi - lo) workers)) (.start workers) s) : s.value ≤ 33 * workers := by
  have h1 := counter_small hs
  have h2 := chunks_small (n := hi - lo) hw
  omega

end Chunks

end Threads
