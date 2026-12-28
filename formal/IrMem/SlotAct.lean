import IrMem.Goals
set_option autoImplicit false

namespace Ir.Opt.Slot

def inside (T : Types) (s : Nat) (us : List Ty) (os : List Nat) : Bool := (us.zip os).all fun p => decide (p.2 + (T.lay p.1).size ≤ s)

def snugAt (T : Types) (t : Ty) : Bool :=
  let s := (T.lay t).size
  match T.key t with
  | .int _ w => decide (w.bits / 8 ≤ s)
  | .bool => decide (1 ≤ s)
  | .char => decide (4 ≤ s)
  | .ref _ u | .ptr _ u => decide ((if T.wide u then 16 else 8) ≤ s)
  | .fn _ _ _ => decide (16 ≤ s)
  | .float w => decide (w.bytes ≤ s)
  | .vec _ _ | .mask _ _ => true
  | .array u k => decide (k * (T.lay u).size ≤ s)
  | .tuple us => inside T s us ((T.lay t).offs.headD [])
  | .adt _ _ => match T.shape t with
    | .struct us => inside T s us ((T.lay t).offs.headD [])
    | .enum vs => decide (4 ≤ s) && (vs.zip (T.lay t).offs).all fun p => inside T s p.1 p.2
  | .str | .slice _ _ => true

def snug (T : Types) : Bool := (List.range T.keys.size).all (snugAt T)

theorem snug_all {T : Types} (h : snug T = true) (t : Ty) : snugAt T t = true := by
  by_cases k : t < T.keys.size
  · exact List.all_eq_true.mp h t (List.mem_range.mpr k)
  · have e : T.key t = .tuple [] := by
      unfold Types.key
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt k)]
      rfl
    unfold snugAt
    rw [e]
    rfl

theorem at_congr {r s : Raw} {o k : Nat} (h : ∀ i < k, r (o + i) = s (o + i)) : r.at o k = s.at o k :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem word_congr {r s : Raw} {o : Nat} (h : ∀ i < 8, r (o + i) = s (o + i)) : r.word o = s.word o := by
  unfold Raw.word
  rw [Raw.nat_congr h]

theorem inside_map {T : Types} {n s : Nat} {us : List Ty} {os : List Nat} {r r' : Raw} {o : Nat} (h : inside T s us os = true)
    (ih : ∀ (t : Ty) (o : Nat), (∀ i < (T.lay t).size, r (o + i) = r' (o + i)) → T.decode n t r o = T.decode n t r' o)
    (e : ∀ i < s, r (o + i) = r' (o + i)) :
    ((us.zip os).map fun p => T.decode n p.1 r (o + p.2)) = (us.zip os).map fun p => T.decode n p.1 r' (o + p.2) := by
  refine List.map_congr_left fun p hp => ih _ _ fun i hi => ?_
  have := of_decide_eq_true (List.all_eq_true.mp h p hp)
  rw [Nat.add_assoc]
  exact e _ (by omega)

theorem decode_congr {T : Types} (S : ∀ t, snugAt T t = true) : ∀ (n : Nat) (t : Ty) (r r' : Raw) (o : Nat),
    (∀ i < (T.lay t).size, r (o + i) = r' (o + i)) → T.decode n t r o = T.decode n t r' o := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro t r r' o e
    have s := S t
    unfold snugAt at s
    unfold Types.decode
    dsimp only at s
    cases hk : T.key t <;> simp only [hk] at s ⊢
    case int b w => rw [Raw.nat_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true s))]
    case float w => rw [at_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true s))]
    case bool => rw [show r o = r' o from e 0 (of_decide_eq_true s)]
    case char => rw [Raw.nat_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true s))]
    case ref b u | ptr b u =>
      cases hw : T.wide u <;> simp only [hw, Bool.false_eq_true, ite_false, ite_true] at s ⊢ <;> have s := of_decide_eq_true s
      · rw [word_congr (r := r) (s := r') fun i hi => e i (by omega)]
      · rw [word_congr (r := r) (s := r') fun i hi => e i (by omega), word_congr (r := r) (s := r') (o := o + 8) fun i hi => by rw [Nat.add_assoc]; exact e (8 + i) (by omega)]
    case fn =>
      have s := of_decide_eq_true s
      rw [word_congr (r := r) (s := r') fun i hi => e i (by omega), word_congr (r := r) (s := r') (o := o + 8) fun i hi => by rw [Nat.add_assoc]; exact e (8 + i) (by omega)]
    case vec => rw [at_congr e]
    case mask => rw [at_congr e]
    case array u k =>
      have s := of_decide_eq_true s
      congr 1
      refine List.map_congr_left fun j hj => ih _ _ _ _ fun i hi => ?_
      have : j * (T.lay u).size + (T.lay u).size ≤ k * (T.lay u).size := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (List.mem_range.mp hj)
      rw [Nat.add_assoc]
      exact e _ (by omega)
    case tuple us => rw [inside_map s (fun t o => ih t r r' o) e]
    case adt =>
      cases hsh : T.shape t <;> simp only [hsh] at s ⊢
      · rw [inside_map s (fun t o => ih t r r' o) e]
      · rename_i vs
        rw [Bool.and_eq_true] at s
        have s1 := of_decide_eq_true s.1
        have ek : r.nat o 4 = r'.nat o 4 := Raw.nat_congr fun i hi => e i (by omega)
        rw [ek]
        generalize r'.nat o 4 = k
        have : inside T (T.lay t).size (vs.getD k []) ((T.lay t).offs.getD k []) = true := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          cases h1 : vs[k]? with
          | none => rfl
          | some us =>
            cases h2 : (T.lay t).offs[k]? with
            | none => simp [inside]
            | some os =>
              refine List.all_eq_true.mp s.2 (us, os) (List.mem_of_getElem? (i := k) ?_)
              rw [List.getElem?_zip_eq_some]
              exact ⟨h1, h2⟩
        rw [inside_map this (fun t o => ih t r r' o) e]

theorem narrow {T : Types} (S : ∀ t, snugAt T t = true) (t : Ty) : Narrow T t := fun r s h =>
  decode_congr S _ t r s 0 fun i hi => by rw [Nat.zero_add]; exact h i hi

def Hit (ps : List Region) (x : Word) : Prop := ∃ p ∈ ps, p.has x 1 = true

structure Off (ps : List Region) (n n1 n2 : Mem) : Prop where
  bytes : ∀ x, ¬ Hit ps x → n1.byte x = n2.byte x
  kept : ∀ x, Hit ps x → n2.byte x = n.byte x
  bare : ∀ x, Hit ps x → n1.byte x = none
  live1 : n1.live = (n.close ps).live
  live2 : n2.live = n.live
  thread : n1.thread = n2.thread

theorem Off.refl (ps : List Region) (n : Mem) : Off ps n (n.close ps) n :=
  ⟨fun x h => by rw [Mem.close_byte]; exact ite_eq_right h, fun _ _ => rfl, fun x h => by rw [Mem.close_byte]; exact ite_eq_left h, rfl, rfl, rfl⟩

theorem Off.less {ps : List Region} {n n1 n2 m : Mem} (o : Off ps n n1 n2) (h : n1.Less m) : (n2.close ps).Less m := by
  refine ⟨fun x b e => ?_, fun r hr => h.2.1 r ?_, o.thread.symm.trans h.2.2⟩
  · rw [Mem.close_byte] at e
    split at e
    · cases e
    · rename_i no; exact h.1 x b ((o.bytes x no).trans e)
  · rw [o.live1, Mem.close_live]
    rw [Mem.close_live, o.live2] at hr
    exact hr

theorem Off.reach {ps : List Region} {n n1 n2 : Mem} (o : Off ps n n1 n2) {a : Word} {k : Nat} {w : Bool} (h : n1.reach a k w = none) :
    n2.reach a k w = none :=
  Mem.reach_less (n := ⟨n2.bytes, n1.live, n2.thread⟩) (m := n2) ⟨fun _ _ h => h, fun r hr => by
    rw [o.live2]; exact (Mem.close_live.mp (o.live1 ▸ hr)).1, rfl⟩ h

theorem miss {ps : List Region} {n : Mem} (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) {l : Mem} (hl : ∀ r ∈ l.live, r ∈ n.live ∧ r ∉ ps) {a : Word}
    {k : Nat} {w : Bool} (h : l.reach a k w = none) {i : Nat} (hi : i < k) : ¬ Hit ps (a + BitVec.ofNat 64 i) := by
  rintro ⟨p, h1, h2⟩
  obtain ⟨r, h3, h4⟩ := Mem.reach_region h (by omega)
  obtain ⟨h5, h6⟩ := hl r h3
  have h7 := Region.has_part (hn.fits r h5) h4 hi
  rcases live_apart hn h5 (hp p h1) (fun e => h6 (e ▸ h1)) with e | e
  · rw [Region.apart_has e h7] at h2; cases h2
  · rw [Region.apart_has e h2] at h7; cases h7

theorem Off.miss {ps : List Region} {n n1 n2 : Mem} (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (o : Off ps n n1 n2) {a : Word} {k : Nat} {w : Bool}
    (h : n1.reach a k w = none) {i : Nat} (hi : i < k) : ¬ Hit ps (a + BitVec.ofNat 64 i) :=
  Slot.miss hn hp (fun r hr => Mem.close_live.mp (o.live1 ▸ hr)) h hi

theorem Off.poke {ps : List Region} {n n1 n2 : Mem} (o : Off ps n n1 n2) {a : Word} (h : ¬ Hit ps a) (c : Option UInt8) :
    Off ps n (n1.poke a c) (n2.poke a c) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by rw [Mem.poke_live]; exact o.live1, by rw [Mem.poke_live]; exact o.live2,
    by rw [Mem.poke_thread, Mem.poke_thread]; exact o.thread⟩
  · rw [Mem.poke_byte, Mem.poke_byte, o.bytes x hx]
  · rw [Mem.poke_byte, ite_eq_right fun e : a = x => h (e ▸ hx)]; exact o.kept x hx
  · rw [Mem.poke_byte, ite_eq_right fun e : a = x => h (e ▸ hx)]; exact o.bare x hx

theorem next_add (a : Word) (i : Nat) : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : Word).toNat = 1 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
  omega

theorem Off.write {ps : List Region} {n : Mem} : ∀ (cs : Cells) {n1 n2 : Mem} (_ : Off ps n n1 n2) (a : Word),
    (∀ i < cs.length, ¬ Hit ps (a + BitVec.ofNat 64 i)) → Off ps n (n1.write a cs) (n2.write a cs)
  | [], _, _, o, _, _ => o
  | c :: cs, _, _, o, a, h => Off.write cs (o.poke (by simpa using h 0 (by simp)) c) (a + 1) fun i hi => by
      rw [next_add]; exact h (i + 1) (by simpa using hi)

inductive Beside (ps : List Region) (n : Mem) : Act → Act → Prop
  | val {v n1 n2} : Off ps n n1 n2 → Beside ps n (.val v n1) (.val v n2)
  | wrong (w a) : Beside ps n (.wrong w) a
  | same (a) : (∀ v m, a ≠ .val v m) → Beside ps n a a

section
variable {ps : List Region} {n n1 n2 : Mem} {T : Types}

theorem loadAt_beside (S : ∀ t, snugAt T t = true) (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (o : Off ps n n1 n2) (fill : Raw) (a : Word) (t : Ty) :
    Beside ps n (loadAt T n1 fill a t) (loadAt T n2 fill a t) := by
  unfold loadAt
  cases hr : n1.reach a (T.lay t).size false with
  | some w => exact .wrong _ _
  | none =>
    rw [o.reach hr]
    dsimp only
    rw [narrow S t (n1.raw a fill) (n2.raw a fill) fun i hi => by unfold Mem.raw; rw [o.bytes _ (o.miss hn hp hr hi)]]
    exact .val o

theorem storeAt_beside (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (o : Off ps n n1 n2) (a : Word) (t : Ty) (v : Val) :
    Beside ps n (storeAt T n1 a t v) (storeAt T n2 a t v) := by
  unfold storeAt
  cases hr : n1.reach a (T.lay t).size true with
  | some w => exact .wrong _ _
  | none =>
    rw [o.reach hr]
    exact .val (o.write _ _ fun i hi => o.miss hn hp hr (by rwa [store_length] at hi))

theorem loadLanes_beside (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (o : Off ps n n1 n2) (fill : Raw) (w : Nat) : ∀ (l : List (Option Word)) (k : Nat),
    (∃ e, loadLanes n1 fill w k l = .error e) ∨ loadLanes n1 fill w k l = loadLanes n2 fill w k l
  | [], _ => .inr rfl
  | none :: l, k => by
    rcases loadLanes_beside hn hp o fill w l (k + 1) with ⟨e, h⟩ | h
    · exact .inl ⟨e, by simp only [loadLanes, h]; rfl⟩
    · exact .inr (by simp only [loadLanes, h])
  | some a :: l, k => by
    cases hr : n1.reach a w false with
    | some e => exact .inl ⟨e, by simp only [loadLanes, hr]⟩
    | none =>
      rcases loadLanes_beside hn hp o fill w l (k + 1) with ⟨e, h⟩ | h
      · exact .inl ⟨e, by simp only [loadLanes, hr, h]; rfl⟩
      · refine .inr ?_
        simp only [loadLanes, hr, o.reach hr, h]
        rw [at_congr (r := n1.raw a fun i => fill (k * w + i)) (s := n2.raw a fun i => fill (k * w + i)) (o := 0) (k := w) fun i hi => by
          rw [Nat.zero_add]; unfold Mem.raw; rw [o.bytes _ (o.miss hn hp hr hi)]]

theorem storeLanes_beside (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (w : Nat) : ∀ (l : List (Option Word × List UInt8)) {n1 n2 : Mem},
    Off ps n n1 n2 → (∃ e, storeLanes n1 w l = .error e) ∨
      ∃ m1 m2, storeLanes n1 w l = .ok m1 ∧ storeLanes n2 w l = .ok m2 ∧ Off ps n m1 m2
  | [], n1, n2, o => .inr ⟨n1, n2, rfl, rfl, o⟩
  | (none, _) :: l, _, _, o => by simpa only [storeLanes] using storeLanes_beside hn hp w l o
  | (some a, bs) :: l, n1, n2, o => by
    cases hr : n1.reach a w true with
    | some e => exact .inl ⟨e, by simp only [storeLanes, hr]⟩
    | none =>
      simp only [storeLanes, hr, o.reach hr]
      exact storeLanes_beside hn hp w l (o.write _ _ fun i hi => o.miss hn hp hr (by rwa [fit_length] at hi))

theorem lanes_beside (F : Fixed) (op : Op) (t : Ty) (ks : List Key) (as : List Val) (o : Off ps n n1 n2) :
    Beside ps n (F.lanes T op t ks as n1) (F.lanes T op t ks as n2) := by
  unfold Fixed.lanes
  dsimp only
  generalize (if op.mayTrap = true then F.trap op (T.key t :: ks.map Key.plain) as else none) = q
  cases q with
  | none => exact .val o
  | some k => exact .same _ fun _ _ e => by cases e

theorem Beside.ite {p : Prop} [Decidable p] {a b c d : Act} (h : Beside ps n a c) (k : Beside ps n b d) :
    Beside ps n (if p then a else b) (if p then c else d) := by split <;> assumption

theorem act_beside (F : Fixed) (B : Tables) (S : ∀ t, snugAt B.types t = true) (hn : n.Ok) (hp : ∀ p ∈ ps, p ∈ n.live) (fill : Raw) (op : Op)
    (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) :
    Beside ps n (act F B (n.close ps) fill op ty tys as) (act F B n fill op ty tys as) := by
  have o := Off.refl ps n
  unfold act
  dsimp only
  split
  · exact lanes_beside _ _ _ _ _ o
  · rename_i hg
    clear hg
    cases op
    case load => exact loadAt_beside S hn hp o _ _ _
    case store => exact storeAt_beside hn hp o _ _ _
    case storeStream => exact storeAt_beside hn hp o _ _ _
    case threadBlock => exact .ite (loadAt_beside S hn hp o _ _ _) (.val o)
    case setThreadBlock => exact .val ⟨o.bytes, o.kept, o.bare, o.live1, o.live2, rfl⟩
    case vecMem v =>
      dsimp only
      unfold vecMem
      cases vecPlan B.types v ty tys as with
      | none => exact .same _ fun _ _ e => by cases e
      | some p =>
        refine .ite ?_ ?_
        · unfold runLoad
          rcases loadLanes_beside hn hp o fill p.lane p.at_ 0 with ⟨e, h⟩ | h
          · rw [h]; exact .wrong _ _
          · rw [h]
            cases loadLanes n fill p.lane 0 p.at_ with
            | ok bs => exact .val o
            | error e => exact .wrong _ _
        · unfold runStore
          rcases storeLanes_beside hn hp p.lane (p.at_.zipIdx.map fun x => (x.1, (as.getD 2 (.int 0)).lane p.lane x.2)) o with ⟨e, h⟩ | ⟨m1, m2, h1, h2, h3⟩
          · rw [h]; exact .wrong _ _
          · rw [h1, h2]; exact .val h3
    case copyBytes =>
      dsimp only
      cases h1 : (n.close ps).reach (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat false with
      | some w => exact .wrong _ _
      | none =>
        cases h2 : (n.close ps).reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
        | some w => exact .wrong _ _
        | none =>
          rw [o.reach h1, o.reach h2]
          refine .ite (.wrong _ _) (.val ?_)
          rw [show (n.close ps).cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat = n.cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat
            from List.map_congr_left fun i hi => o.bytes _ (o.miss hn hp h1 (List.mem_range.mp hi))]
          exact o.write _ _ fun i hi => o.miss hn hp h2 (by simpa [Mem.cells] using hi)
    case fillBytes =>
      dsimp only
      cases h1 : (n.close ps).reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
      | some w => exact .wrong _ _
      | none =>
        rw [o.reach h1]
        exact .val (o.write _ _ fun i hi => o.miss hn hp h1 (by simpa using hi))
    all_goals
      dsimp only
      repeat' split
      all_goals first | exact .val o | exact .wrong _ _ | exact .same _ fun _ _ e => by cases e

end

structure Shy (ps : List Region) (a : Region) (n m : Mem) : Prop where
  less : (n.close ps).Less m
  live : ∀ p ∈ ps, p ∈ n.live
  room : Room 0 a m
  out : a ∉ n.live

theorem Shy.aside {ps : List Region} {a : Region} {n m : Mem} (h : Shy ps a n m) (hn : n.Ok) (hm : m.Ok) : (n.close ps).Less (m.close [a]) := by
  refine ⟨fun x b e => ?_, fun r hr => ?_, h.less.2.2⟩
  · obtain ⟨r, h1, h2⟩ := (Mem.close_ok hn ps).tidy x b e
    have h3 := h.less.2.1 r h1
    rw [Mem.close_byte, ite_eq_right]
    · exact h.less.1 x b e
    · rintro ⟨q, h4, h5⟩
      cases List.mem_singleton.mp h4
      rcases live_apart hm h3 h.room.live (fun e => h.out (e ▸ (Mem.close_live.mp h1).1)) with k | k
      · rw [Region.apart_has k h2] at h5; cases h5
      · rw [Region.apart_has k h5] at h2; cases h2
  · refine Mem.close_live.mpr ⟨h.less.2.1 r hr, fun e => h.out ?_⟩
    cases List.mem_singleton.mp e
    exact (Mem.close_live.mp hr).1

inductive Together (ps : List Region) (a : Region) (n m : Mem) (x y : Act) : Prop
  | val {v n' m'} : x = .val v n' → y = .val v m' → Shy ps a n' m' → n'.live = n.live → m'.live = m.live → Together ps a n m x y
  | same : x = y → (∀ v m', y ≠ .val v m') → (∀ w, y ≠ .wrong w) → Together ps a n m x y

theorem act_together (F : Fixed) (B : Tables) (S : ∀ t, snugAt B.types t = true) {ps : List Region} {a : Region} {n m : Mem} (h : Shy ps a n m)
    (hn : n.Ok) (hm : m.Ok) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val)
    (own : ∀ fill w, act F B (n.close ps) fill op ty tys as = .wrong w → ∃ fill' v, act F B n fill' op ty tys as = .wrong v) :
    (∃ fill' v, act F B n fill' op ty tys as = .wrong v) ∨
      ∃ fill', Together ps a n m (act F B n fill' op ty tys as) (act F B m fill op ty tys as) := by
  have r1 := act_beside (ps := [a]) F B S hm (fun p hp => by cases List.mem_singleton.mp hp; exact h.room.live) fill op ty tys as
  obtain ⟨fill', l⟩ := act_less F B (h.aside hn hm) fill op ty tys as
  have r2 := act_beside F B S hn h.live fill' op ty tys as
  have own := own fill'
  refine Classical.or_iff_not_imp_left.mpr fun no => ⟨fill', ?_⟩
  replace own := fun w e => no (own w e)
  have live := fun v m' => act_live (v := v) (m' := m') F B n fill' op ty tys as
  have live' := fun v m' => act_live (v := v) (m' := m') F B m fill op ty tys as
  generalize act F B (n.close ps) fill' op ty tys as = x1 at *
  generalize act F B n fill' op ty tys as = x2 at *
  generalize act F B (m.close [a]) fill op ty tys as = y1 at *
  generalize act F B m fill op ty tys as = y2 at *
  cases l with
  | wrong w => exact (own w rfl).elim
  | val l =>
    cases r2 with
    | same _ h => exact absurd rfl (h _ _)
    | val o2 =>
      cases r1 with
      | same _ h => exact absurd rfl (h _ _)
      | val o1 =>
        have l1 := live _ _ rfl
        have l2 := live' _ _ rfl
        refine .val rfl rfl ⟨?_, fun p hp => l1 ▸ h.live p hp, ⟨l2 ▸ h.room.live, h.room.heap, h.room.size, h.room.paged, fun x hx => ?_⟩, l1 ▸ h.out⟩ l1 l2
        · refine o2.less ⟨fun x b e => ?_, fun r hr => ?_, l.2.2.trans o1.thread⟩
          · have k := l.1 x b e
            by_cases hit : Hit [a] x
            · rw [o1.bare x hit] at k; cases k
            · exact (o1.bytes x hit).symm.trans k
          · rw [o1.live2]; exact (Mem.close_live.mp (o1.live1 ▸ l.2.1 r hr)).1
        · rw [o1.kept x ⟨a, by simp, hx⟩]; exact h.room.empty x hx
  | same _ hne =>
    cases r2 with
    | wrong w => exact (own w rfl).elim
    | val o => exact absurd rfl (hne _ _)
    | same _ h2 =>
      cases r1 with
      | wrong w => exact (own w rfl).elim
      | val o => exact absurd rfl (hne _ _)
      | same _ h1 => exact .same rfl h1 own

theorem Shy.hide {ps : List Region} {a : Region} {n m : Mem} (h : Shy ps a n m) {x : Word} {cs : Cells}
    (k : ∀ i < cs.length, Hit ps (x + BitVec.ofNat 64 i)) : Shy ps a (n.write x cs) m := by
  refine ⟨⟨fun y b e => ?_, fun r hr => h.less.2.1 r ?_, ?_⟩, fun p hp => by rw [Mem.write_live]; exact h.live p hp, h.room, by rw [Mem.write_live]; exact h.out⟩
  · rw [Mem.close_byte] at e
    split at e
    · cases e
    · rename_i no
      refine h.less.1 y b ?_
      rw [Mem.close_byte, ite_eq_right no]
      rw [write_byte cs n x y fun j hj z => no (z ▸ k j hj)] at e
      exact e
  · rw [Mem.close_live, Mem.write_live] at hr
    exact Mem.close_live.mpr hr
  · have : ∀ (cs : Cells) (n : Mem) (x : Word), (n.write x cs).thread = n.thread := by
      intro cs
      induction cs with
      | nil => intro _ _; rfl
      | cons c cs ih => intro n x; exact (ih _ _).trans (Mem.poke_thread _ _ _)
    exact (this cs n x).trans h.less.2.2

end Ir.Opt.Slot
