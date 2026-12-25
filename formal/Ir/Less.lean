import Ir.Run
set_option autoImplicit false

namespace Ir

theorem Mem.reach_less {n m : Mem} (h : n.Less m) {a : Word} {k : Nat} {w : Bool} (hn : n.reach a k w = none) :
    m.reach a k w = none := by
  unfold Mem.reach at hn ⊢
  split
  · rfl
  · rename_i hk
    rw [ite_eq_right hk] at hn
    split at hn
    · rename_i hr
      obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hr
      rw [ite_eq_left (List.any_eq_true.mpr ⟨r, h.2.1 r hr, hp⟩)]
    · split at hn <;> cases hn

theorem Mem.poke_byte (m : Mem) (a x : Word) (c : Option UInt8) :
    (m.poke a c).byte x = if a = x then c else m.byte x := by
  cases c <;> simp only [Mem.poke, Mem.byte, Bytes.getElem?_insert, Bytes.getElem?_erase, BitVec.toNat_inj]

theorem Mem.poke_live (m : Mem) (a : Word) (c : Option UInt8) : (m.poke a c).live = m.live := by cases c <;> rfl
theorem Mem.poke_thread (m : Mem) (a : Word) (c : Option UInt8) : (m.poke a c).thread = m.thread := by cases c <;> rfl

theorem Mem.poke_less {n m : Mem} (h : n.Less m) (a : Word) {c d : Option UInt8} (hc : ∀ b, c = some b → d = some b) :
    (n.poke a c).Less (m.poke a d) := by
  refine ⟨fun x b hx => ?_, by simpa only [Mem.poke_live] using h.2.1, by simpa only [Mem.poke_thread] using h.2.2⟩
  rw [Mem.poke_byte] at hx ⊢
  split at hx
  · rename_i he; rw [ite_eq_left he]; exact hc b hx
  · rename_i he; rw [ite_eq_right he]; exact h.1 x b hx

theorem Mem.write_less {n m : Mem} (h : n.Less m) (a : Word) (cs : Cells) : (n.write a cs).Less (m.write a cs) := by
  induction cs generalizing n m a with
  | nil => exact h
  | cons c cs ih => exact ih (Mem.poke_less h a fun _ h => h) (a + 1)

theorem Mem.copy_less {n m : Mem} (h : n.Less m) (a : Word) (l : List Nat) (f : Nat → Word) :
    (n.write a (l.map fun i => n.byte (f i))).Less (m.write a (l.map fun i => m.byte (f i))) := by
  suffices ∀ n' m' : Mem, n'.Less m' →
      (n'.write a (l.map fun i => n.byte (f i))).Less (m'.write a (l.map fun i => m.byte (f i))) from this n m h
  induction l generalizing a with
  | nil => exact fun _ _ h => h
  | cons i l ih => exact fun n' m' h' => ih (a + 1) _ _ (Mem.poke_less h' a (h.1 (f i)))

theorem Mem.raw_less {n m : Mem} (h : n.Less m) (a : Word) (fill : Raw) : n.raw a (m.raw a fill) = m.raw a fill := by
  funext i
  simp only [Mem.raw]
  cases hb : n.byte (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => rw [h.1 _ _ hb]; rfl

inductive Act.Less : Act → Act → Prop
  | val {v n m} : n.Less m → Act.Less (.val v n) (.val v m)
  | wrong (w a) : Act.Less (.wrong w) a
  | same (a) : (∀ v m, a ≠ .val v m) → Act.Less a a

def laneFill (m : Mem) (fill : Raw) (w k0 : Nat) (ps : List (Option Word)) : Raw := fun j =>
  match (ps[j / w - k0]?).join with
  | some a => if k0 ≤ j / w then (m.byte (a + BitVec.ofNat 64 (j % w))).getD (fill j) else fill j
  | none => fill j

theorem loadLanes_congr (m : Mem) (w : Nat) (ps : List (Option Word)) (f g : Raw) (k : Nat)
    (h : ∀ i a, ps[i]? = some (some a) → ∀ j < w, (m.byte (a + BitVec.ofNat 64 j)).getD (f ((k + i) * w + j)) =
      (m.byte (a + BitVec.ofNat 64 j)).getD (g ((k + i) * w + j))) :
    loadLanes m f w k ps = loadLanes m g w k ps := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (k + 1) fun i a hi j hj => by
      have := h (i + 1) a (by simpa using hi) j hj
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    cases p with
    | none => simp only [loadLanes, ih']
    | some a =>
      simp only [loadLanes, ih']
      have : (m.raw a fun i => f (k * w + i)).at 0 w = (m.raw a fun i => g (k * w + i)).at 0 w := by
        apply List.map_congr_left
        intro i hi
        simpa [Mem.raw] using h 0 a rfl i (List.mem_range.mp hi)
      rw [this]

theorem loadLanes_less {n m : Mem} (h : n.Less m) (w : Nat) (ps : List (Option Word)) (f : Raw) (k : Nat) :
    (∃ e, loadLanes n (fun j => f j) w k ps = .error e) ∨
    (∀ g : Raw, (∀ i a, ps[i]? = some (some a) → ∀ j < w, g ((k + i) * w + j) = (m.byte (a + BitVec.ofNat 64 j)).getD (f ((k + i) * w + j))) →
      loadLanes n g w k ps = loadLanes m f w k ps) := by
  induction ps generalizing k with
  | nil => exact .inr fun _ _ => rfl
  | cons p ps ih =>
    have shift : ∀ g : Raw, (∀ i a, (p :: ps)[i]? = some (some a) → ∀ j < w, g ((k + i) * w + j) =
        (m.byte (a + BitVec.ofNat 64 j)).getD (f ((k + i) * w + j))) →
        ∀ i a, ps[i]? = some (some a) → ∀ j < w, g ((k + 1 + i) * w + j) =
        (m.byte (a + BitVec.ofNat 64 j)).getD (f ((k + 1 + i) * w + j)) := fun g hg i a hi j hj => by
      have := hg (i + 1) a (by simpa using hi) j hj
      rwa [show k + (i + 1) = k + 1 + i by omega] at this
    cases p with
    | none =>
      rcases ih (k + 1) with ⟨e, he⟩ | hi
      · exact .inl ⟨e, by simp only [loadLanes, he]; rfl⟩
      · exact .inr fun g hg => by simp only [loadLanes, hi g (shift g hg)]
    | some a =>
      cases hr : n.reach a w false with
      | some e => exact .inl ⟨e, by simp only [loadLanes, hr]⟩
      | none =>
        rcases ih (k + 1) with ⟨e, he⟩ | hi
        · exact .inl ⟨e, by simp only [loadLanes, hr, he]; rfl⟩
        · refine .inr fun g hg => ?_
          simp only [loadLanes, hr, Mem.reach_less h hr, hi g (shift g hg)]
          have : (n.raw a fun i => g (k * w + i)).at 0 w = (m.raw a fun i => f (k * w + i)).at 0 w := by
            apply List.map_congr_left
            intro i hi
            have hg' := hg 0 a rfl i (List.mem_range.mp hi)
            simp only [Nat.add_zero] at hg'
            simp only [Mem.raw, Nat.zero_add, hg']
            cases hb : n.byte (a + BitVec.ofNat 64 i) with
            | none => rfl
            | some b => rw [h.1 _ _ hb]; rfl
          rw [this]

theorem storeLanes_less {n m : Mem} (h : n.Less m) (w : Nat) (ps : List (Option Word × List UInt8)) :
    (∃ e, storeLanes n w ps = .error e) ∨ ∃ n' m', storeLanes n w ps = .ok n' ∧ storeLanes m w ps = .ok m' ∧ n'.Less m' := by
  induction ps generalizing n m with
  | nil => exact .inr ⟨n, m, rfl, rfl, h⟩
  | cons p ps ih =>
    obtain ⟨a, bs⟩ := p
    cases a with
    | none => simpa only [storeLanes] using ih h
    | some a =>
      cases hr : n.reach a w true with
      | some e => exact .inl ⟨e, by simp only [storeLanes, hr]⟩
      | none =>
        simp only [storeLanes, hr, Mem.reach_less h hr]
        exact ih (Mem.write_less h a _)

theorem loadAt_less (T : Types) {n m : Mem} (h : n.Less m) (fill : Raw) (a : Word) (t : Ty) :
    (loadAt T n (m.raw a fill) a t).Less (loadAt T m fill a t) := by
  unfold loadAt
  cases hr : n.reach a (T.lay t).size false with
  | some w => exact .wrong _ _
  | none => rw [Mem.reach_less h hr, Mem.raw_less h]; exact .val h

theorem storeAt_less (T : Types) {n m : Mem} (h : n.Less m) (a : Word) (t : Ty) (v : Val) :
    (storeAt T n a t v).Less (storeAt T m a t v) := by
  unfold storeAt
  cases hr : n.reach a (T.lay t).size true with
  | some w => exact .wrong _ _
  | none => rw [Mem.reach_less h hr]; exact .val (Mem.write_less h _ _)

theorem Act.Less.ite {p : Prop} [Decidable p] {a b c d : Act} (h : a.Less c) (k : b.Less d) :
    Act.Less (if p then a else b) (if p then c else d) := by split <;> assumption

theorem lanes_less (F : Fixed) (T : Types) (op : Op) (t : Ty) (ks : List Key) (as : List Val) {n m : Mem} (h : n.Less m) :
    (F.lanes T op t ks as n).Less (F.lanes T op t ks as m) := by
  unfold Fixed.lanes
  dsimp only
  generalize (if op.mayTrap = true then F.trap op (T.key t :: ks.map Key.plain) as else none) = o
  cases o with
  | none => exact .val h
  | some k => exact .same _ fun _ _ e => by cases e

def lanePlace (w : Nat) (ps : List (Option Word)) (m : Mem) (f : Raw) : Raw := fun j =>
  match ps[j / w]? with
  | some (some a) => (m.byte (a + BitVec.ofNat 64 (j % w))).getD (f j)
  | _ => f j

theorem lanePlace_ok (w : Nat) (ps : List (Option Word)) (m : Mem) (f : Raw) (i : Nat) (a : Word)
    (hi : ps[i]? = some (some a)) (j : Nat) (hj : j < w) :
    lanePlace w ps m f ((0 + i) * w + j) = (m.byte (a + BitVec.ofNat 64 j)).getD (f ((0 + i) * w + j)) := by
  have h1 : ((0 + i) * w + j) / w = i := by
    rw [Nat.zero_add, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have h2 : ((0 + i) * w + j) % w = j := by
    rw [Nat.zero_add, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [lanePlace, h1, h2, hi]

theorem runLoad_less (T : Types) {n m : Mem} (h : n.Less m) (fill : Raw) (p : Plan) :
    (runLoad T n (lanePlace p.lane p.at_ m fill) p).Less (runLoad T m fill p) := by
  rcases loadLanes_less h p.lane p.at_ fill 0 with ⟨e, he⟩ | hi
  · have hc : ∀ g : Raw, ∃ e, loadLanes n g p.lane 0 p.at_ = .error e := by
      intro g
      revert he
      generalize 0 = k
      induction p.at_ generalizing k e with
      | nil => intro he; cases he
      | cons q qs ih =>
        cases q with
        | none =>
          intro he
          simp only [loadLanes] at he ⊢
          cases hq : loadLanes n (fun j => fill j) p.lane (k + 1) qs with
          | ok _ => rw [hq] at he; cases he
          | error e' => obtain ⟨e'', h''⟩ := ih e' (k + 1) hq; rw [h'']; exact ⟨e'', rfl⟩
        | some a =>
          intro he
          simp only [loadLanes] at he ⊢
          cases hr : n.reach a p.lane false with
          | some x => exact ⟨x, rfl⟩
          | none =>
            rw [hr] at he
            cases hq : loadLanes n (fun j => fill j) p.lane (k + 1) qs with
            | ok _ => rw [hq] at he; cases he
            | error e' => obtain ⟨e'', h''⟩ := ih e' (k + 1) hq; simp only [h'']; exact ⟨e'', rfl⟩
    obtain ⟨e', he'⟩ := hc (lanePlace p.lane p.at_ m fill)
    unfold runLoad; rw [he']; exact .wrong _ _
  · unfold runLoad
    rw [hi _ (lanePlace_ok p.lane p.at_ m fill)]
    cases loadLanes m fill p.lane 0 p.at_ with
    | ok bs => exact .val h
    | error e => exact .wrong _ _

theorem runStore_less {n m : Mem} (h : n.Less m) (p : Plan) (v : Val) : (runStore n p v).Less (runStore m p v) := by
  unfold runStore
  rcases storeLanes_less h p.lane (p.at_.zipIdx.map fun x => (x.1, v.lane p.lane x.2)) with ⟨e, he⟩ | ⟨n', m', h1, h2, h3⟩
  · rw [he]; exact .wrong _ _
  · rw [h1, h2]; exact .val h3

theorem Act.Less.ok {n m : Mem} (h : n.Less m) (v : Option Val) : Act.Less (.val v n) (.val v m) := .val h

theorem act_less (F : Fixed) (B : Tables) {n m : Mem} (h : n.Less m) (fill : Raw) (op : Op) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Val) :
    ∃ fill', (act F B n fill' op ty tys as).Less (act F B m fill op ty tys as) := by
  have trap : ∀ k, Act.Less (.trap k) (.trap k) := fun k => .same _ fun _ _ e => by cases e
  have call : ∀ f as s, Act.Less (.call f as s) (.call f as s) := fun f as s => .same _ fun _ _ e => by cases e
  have ask : ∀ o as, Act.Less (.ask o as) (.ask o as) := fun o as => .same _ fun _ _ e => by cases e
  by_cases hl : op = .load
  · subst hl
    refine ⟨m.raw (as.getD 0 (.int 0)).word fill, ?_⟩
    unfold act
    dsimp only
    split
    · exact lanes_less _ _ _ _ _ _ h
    · exact loadAt_less _ h _ _ _
  by_cases ht : op = .threadBlock
  · subst ht
    refine ⟨m.raw m.thread fill, ?_⟩
    unfold act
    dsimp only
    split
    · exact lanes_less _ _ _ _ _ _ h
    · split
      · rw [h.2.2]; exact loadAt_less _ h _ _ _
      · rw [h.2.2]; exact .val h
  by_cases hv : ∃ o, op = .vecMem o
  · obtain ⟨o, rfl⟩ := hv
    refine ⟨match vecPlan B.types o ty tys as with | some p => lanePlace p.lane p.at_ m fill | none => fill, ?_⟩
    unfold act
    dsimp only
    split
    · exact lanes_less _ _ _ _ _ _ h
    · unfold vecMem
      cases vecPlan B.types o ty tys as with
      | none => exact trap _
      | some p =>
        dsimp only
        split
        · exact runLoad_less _ h _ _
        · exact runStore_less h _ _
  · refine ⟨fill, ?_⟩
    unfold act
    dsimp only
    split
    · exact lanes_less _ _ _ _ _ _ h
    · rename_i hg
      clear hg
      cases op
      case load => exact absurd rfl hl
      case vecMem o => exact absurd ⟨o, rfl⟩ hv
      case store => exact storeAt_less _ h _ _ _
      case storeStream => exact storeAt_less _ h _ _ _
      case threadBlock => exact absurd rfl ht
      case setThreadBlock => exact .val ⟨h.1, h.2.1, rfl⟩
      case copyBytes =>
        dsimp only
        cases h1 : n.reach (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat false with
        | some w => exact .wrong _ _
        | none =>
          cases h2 : n.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
          | some w => exact .wrong _ _
          | none =>
            rw [Mem.reach_less h h1, Mem.reach_less h h2]
            exact Act.Less.ite (.wrong _ _) (.val (Mem.copy_less h _ _ _))
      case fillBytes =>
        dsimp only
        cases h1 : n.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
        | some w => exact .wrong _ _
        | none => rw [Mem.reach_less h h1]; exact .val (Mem.write_less h _ _)
      all_goals
        dsimp only
        repeat' split
        all_goals first | exact .val h | exact trap _ | exact call _ _ _ | exact ask _ _ | exact .wrong _ _

theorem Mem.write_live (m : Mem) (a : Word) (cs : Cells) : (m.write a cs).live = m.live := by
  induction cs generalizing m a with
  | nil => rfl
  | cons c cs ih => exact (ih _ _).trans (Mem.poke_live m a c)

theorem storeLanes_live (w : Nat) (ps : List (Option Word × List UInt8)) (m m' : Mem) (h : storeLanes m w ps = .ok m') :
    m'.live = m.live := by
  induction ps generalizing m with
  | nil => cases h; rfl
  | cons p ps ih =>
    obtain ⟨a, bs⟩ := p
    cases a with
    | none => exact ih m h
    | some a =>
      simp only [storeLanes] at h
      split at h
      · cases h
      · exact (ih _ h).trans (Mem.write_live _ _ _)

theorem loadAt_val {T : Types} {m m' : Mem} {fill : Raw} {a : Word} {t : Ty} {v : Option Val}
    (h : loadAt T m fill a t = .val v m') : m' = m := by
  unfold loadAt at h; split at h <;> cases h; rfl

theorem act_live (F : Fixed) (B : Tables) (m : Mem) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty))
    (as : List Val) {v : Option Val} {m' : Mem} (h : act F B m fill op ty tys as = .val v m') : m'.live = m.live := by
  have key : ∀ {a : Act}, (∀ v m', a = .val v m' → m'.live = m.live) → ∀ {v m'}, a = .val v m' → m'.live = m.live :=
    fun f => f _ _
  unfold act at h
  dsimp only at h
  split at h
  · unfold Fixed.lanes at h
    dsimp only at h
    split at h <;> cases h
    rfl
  · cases op
    case load => rw [loadAt_val h]
    case threadBlock =>
      dsimp only at h
      split at h
      · rw [loadAt_val h]
      · cases h; rfl
    case store => unfold storeAt at h; dsimp only at h; split at h <;> cases h; exact Mem.write_live _ _ _
    case storeStream => unfold storeAt at h; dsimp only at h; split at h <;> cases h; exact Mem.write_live _ _ _
    case vecMem o =>
      unfold vecMem at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · unfold runLoad at h; split at h <;> cases h; rfl
        · unfold runStore at h
          split at h
          · rename_i hs; cases h; exact storeLanes_live _ _ _ _ hs
          · cases h
    all_goals
      dsimp only at h
      repeat' split at h
      all_goals first | cases h; rfl | cases h; exact Mem.write_live _ _ _ | cases h

theorem Region.has_part {r : Region} {a : Word} {k i : Nat} (hr : r.base.toNat + r.size ≤ 2 ^ 64)
    (h : r.has a k = true) (hi : i < k) : r.has (a + BitVec.ofNat 64 i) 1 = true := by
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  omega

theorem Mem.poke_ok {m : Mem} (h : m.Ok) {a : Word} (ha : ∃ r ∈ m.live, r.has a 1 = true) (c : Option UInt8) :
    (m.poke a c).Ok where
  apart := by rw [Mem.poke_live]; exact h.apart
  fits := by rw [Mem.poke_live]; exact h.fits
  tidy x b hx := by
    rw [Mem.poke_live]
    rw [Mem.poke_byte] at hx
    split at hx
    · rename_i he; subst he; exact ha
    · exact h.tidy x b hx

theorem Mem.write_ok (cs : Cells) : ∀ {m : Mem} (_ : m.Ok) (a : Word),
    (∀ i < cs.length, ∃ r ∈ m.live, r.has (a + BitVec.ofNat 64 i) 1 = true) → (m.write a cs).Ok := by
  induction cs with
  | nil => exact fun h _ _ => h
  | cons c cs ih =>
    intro m h a ha
    refine ih (Mem.poke_ok h (by simpa using ha 0 (by simp)) c) (a + 1) fun i hi => ?_
    rw [Mem.poke_live]
    have := ha (i + 1) (by simpa using hi)
    rwa [show a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
      apply BitVec.eq_of_toNat_eq
      have h1 : (1 : Word).toNat = 1 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h1]
      omega]

theorem Mem.reach_region {m : Mem} {a : Word} {k : Nat} {w : Bool} (h : m.reach a k w = none) (hk : k ≠ 0) :
    ∃ r ∈ m.live, r.has a k = true := by
  unfold Mem.reach at h
  rw [ite_eq_right hk] at h
  split at h
  · rename_i hr
    obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hr
    exact ⟨r, hr, (Bool.and_eq_true _ _ ▸ hp).1⟩
  · split at h <;> cases h

theorem Mem.reach_write {m : Mem} (h : m.Ok) {a : Word} {k : Nat} (hr : m.reach a k true = none) {cs : Cells}
    (hc : cs.length ≤ k) : (m.write a cs).Ok := by
  refine Mem.write_ok cs h a fun i hi => ?_
  obtain ⟨r, hr, hp⟩ := Mem.reach_region hr (by omega)
  exact ⟨r, hr, Region.has_part (h.fits r hr) hp (by omega)⟩

theorem fit_length (n : Nat) (c : Cells) : (fit n c).length = n := by
  simp only [fit, List.length_take, List.length_append, List.length_replicate]
  omega

theorem store_length (T : Types) (t : Ty) (v : Val) : (T.store t v).length = (T.lay t).size := by
  simp only [Types.store, Types.depth, Types.encode, fit_length]

theorem storeAt_ok (T : Types) {m m' : Mem} (h : m.Ok) {a : Word} {t : Ty} {v : Val} {r : Option Val}
    (hs : storeAt T m a t v = .val r m') : m'.Ok := by
  unfold storeAt at hs
  split at hs
  · cases hs
  · rename_i hr; cases hs; exact Mem.reach_write h hr (Nat.le_of_eq (store_length T t v))

theorem storeLanes_ok (w : Nat) (ps : List (Option Word × List UInt8)) {m m' : Mem} (hm : m.Ok)
    (h : storeLanes m w ps = .ok m') : m'.Ok := by
  induction ps generalizing m with
  | nil => cases h; exact hm
  | cons p ps ih =>
    obtain ⟨a, bs⟩ := p
    cases a with
    | none => exact ih hm h
    | some a =>
      simp only [storeLanes] at h
      split at h
      · cases h
      · rename_i hr; exact ih (Mem.reach_write hm hr (Nat.le_of_eq (fit_length _ _))) h

theorem act_ok (F : Fixed) (B : Tables) {m : Mem} (hm : m.Ok) (fill : Raw) (op : Op) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Val) {v : Option Val} {m' : Mem}
    (h : act F B m fill op ty tys as = .val v m') : m'.Ok := by
  unfold act at h
  dsimp only at h
  split at h
  · unfold Fixed.lanes at h
    dsimp only at h
    split at h <;> cases h
    exact hm
  · cases op
    case threadBlock =>
      dsimp only at h
      split at h
      · rw [loadAt_val h]; exact hm
      · cases h; exact hm
    case load => unfold loadAt at h; dsimp only at h; split at h <;> cases h; exact hm
    case store => exact storeAt_ok _ hm h
    case storeStream => exact storeAt_ok _ hm h
    case setThreadBlock => cases h; exact ⟨hm.apart, hm.fits, hm.tidy⟩
    case vecMem o =>
      unfold vecMem at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · unfold runLoad at h; split at h <;> cases h; exact hm
        · unfold runStore at h
          split at h
          · rename_i hs; cases h; exact storeLanes_ok _ _ hm hs
          · cases h
    case copyBytes =>
      dsimp only at h
      split at h
      · rename_i h1 h2
        split at h
        · cases h
        · cases h; exact Mem.reach_write hm h2 (by simp [Mem.cells])
      all_goals cases h
    case fillBytes =>
      dsimp only at h
      split at h
      · rename_i h1; cases h; exact Mem.reach_write hm h1 (by simp)
      · cases h
    all_goals
      dsimp only at h
      repeat' split at h
      all_goals first | cases h; exact hm | cases h

def Types.keysOf (T : Types) (tys : List (Option Ty)) : List Key :=
  tys.map fun u => match u with | some u => T.key u | none => .int true .w64

theorem Key.plain_opaque (k : Key) : k.plain.opaque = k.opaque := by cases k <;> rfl

theorem any_plain (ks : List Key) : (ks.map Key.plain).any Key.opaque = ks.any Key.opaque := by
  simp only [List.any_map, Function.comp_def, Key.plain_opaque]

theorem first_plain (ks : List Key) : ((ks.map Key.plain).getD 0 .bool).opaque = (ks.getD 0 .bool).opaque := by
  cases ks with
  | nil => rfl
  | cons k ks => exact k.plain_opaque

theorem Types.param_plain (T : Types) (op : Op) (t : Ty) {ks js : List Key} (h : ks.map Key.plain = js.map Key.plain) :
    T.param op t ks = T.param op t js := by
  unfold Types.param
  rw [← any_plain ks, ← any_plain js, ← first_plain ks, ← first_plain js, h]

theorem act_plain (F : Fixed) (B : Tables) (m : Mem) (fill : Raw) (op : Op) (ty : Option Ty) (tys uys : List (Option Ty))
    (as : List Val) (h : (B.types.keysOf tys).map Key.plain = (B.types.keysOf uys).map Key.plain)
    (hp : B.types.param op (ty.getD 0) (B.types.keysOf tys) = true) :
    act F B m fill op ty tys as = act F B m fill op ty uys as := by
  have hq := (B.types.param_plain op (ty.getD 0) h).symm.trans hp
  show (if B.types.param op (ty.getD 0) (B.types.keysOf tys) = true then
      F.lanes B.types op (ty.getD 0) (B.types.keysOf tys) as m else _) =
    if B.types.param op (ty.getD 0) (B.types.keysOf uys) = true then
      F.lanes B.types op (ty.getD 0) (B.types.keysOf uys) as m else _
  rw [ite_eq_left hp, ite_eq_left hq]
  unfold Fixed.lanes
  rw [h]

end Ir
