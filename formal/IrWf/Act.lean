import IrWf.Action
set_option autoImplicit false

namespace Ir.Wf

variable {F : Fixed} {B : Tables} {r : Array Nat} {args : List Opnd} {tys : List (Option Ty)} {as : List Val}

theorem act_param {m : Mem} {fill : Raw} {op : Op} {ty : Option Ty} (h : B.types.param op (ty.getD 0) (B.types.keysOf tys) = true) :
    act F B m fill op ty tys as = F.lanes B.types op (ty.getD 0) (B.types.keysOf tys) as m := by
  show (if B.types.param op (ty.getD 0) (B.types.keysOf tys) = true then _ else _) = _
  rw [ite_eq_left h]
  rfl

theorem lanes_fair (S : Sane B.types r) {op : Op} {t : Ty} (h : solid r t = true) (ks : List Key) (m : Mem) :
    Fair B.types (some t) (F.lanes B.types op t ks as m) := by
  unfold Fixed.lanes
  dsimp only
  split
  · trivial
  · exact fair_ok (load_ok S h _)

theorem arity_len (G : Given B.types r args tys as) {op : Op} {n : Nat} (h : (arity op).all (· == args.length) = true)
    (hn : arity op = some n) : tys.length = n := by
  rw [hn] at h
  have : n = args.length := eq_of_beq h
  rw [this, G.size, G.len]

theorem act_value (S : Sane B.types r) (G : Given B.types r args tys as) {m : Mem} {fill : Raw} {op : Op} {t : Ty}
    (ht : solid r t = true) (hp : B.types.param op t (B.types.keysOf tys) = false)
    (ha : (arity op).all (· == args.length) = true) (h : value B.types op t tys args = .ok ()) (ho : op ≠ .slot) :
    Fair B.types (some t) (act F B m fill op (some t) tys as) := by
  have hn := fun n => arity_len (n := n) G ha
  cases op
  case arith o =>
    simp only [value, need_ok, Bool.and_eq_true] at h
    have hl : 0 < tys.length := by
      cases o <;> (first | have := hn 1 rfl | have := hn 2 rfl) <;> omega
    show Fair B.types (some t) (if B.types.param (.arith o) t (B.types.keysOf tys) = true then _ else _)
    rw [hp, ite_eq_right (by decide)]
    dsimp only [Option.getD_some]
    split
    · rename_i z hr
      exact fair_ok (val_ok h.1 (Arith.run_fits (Key.it_pos _) (int_fits h.1 (G.ok 0 t (getD_all h.2 hl))) hr))
    · trivial
  case total o =>
    have hl : 0 < tys.length := by
      cases o <;> (first | have := hn 1 rfl | have := hn 2 rfl) <;> omega
    show Fair B.types (some t) (if B.types.param (.total o) t (B.types.keysOf tys) = true then _ else _)
    rw [hp, ite_eq_right (by decide)]
    exact fair_ok (total_ok S G ht hl h)
  case cast c =>
    show Fair B.types (some t) (if B.types.param (.cast c) t (B.types.keysOf tys) = true then _ else _)
    rw [hp, ite_eq_right (by decide)]
    exact fair_ok (cast_ok S ht (fun u hu => G.ok 0 u hu) (need_ok.mp h))
  case select =>
    show Fair B.types (some t) (if B.types.param .select t (B.types.keysOf tys) = true then _ else _)
    rw [hp, ite_eq_right (by decide)]
    simp only [value, need_ok] at h
    have h := eq_of_beq h
    have g : ∀ k, k < 2 → tys.getD (k + 1) none = some t := by
      intro k hk
      have : (tys.drop 1)[k]? = some (some t) := by
        rw [h]
        match k with
        | 0 => rfl
        | 1 => rfl
      rw [List.getElem?_drop, Nat.add_comm] at this
      exact getD_get this
    refine fair_ok ?_
    split
    · exact G.ok 1 t (g 0 (by omega))
    · exact G.ok 2 t (g 1 (by omega))
  case flt | lane => cases hp
  case make =>
    show Fair B.types (some t) (.val (some (.agg as)) m)
    simp only [value] at h
    split at h
    · rename_i u n hk
      simp only [need_ok, Bool.and_eq_true] at h
      refine fair_ok ((ok_array S ht hk).mpr ⟨as, rfl, by rw [G.len]; exact eq_of_beq h.1, fun w hw => ?_⟩)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have := G.ok i u (getD_all h.2 (by rw [← G.len]; exact hi))
      rwa [getD_get (List.getElem?_eq_getElem hi)] at this
    · simp only [need_ok, Bool.and_eq_true] at h
      exact fair_ok ((ok_record S ht h.1).mpr ⟨as, rfl, G.each (eq_of_beq h.2)⟩)
  case get =>
    simp only [value, need_ok, Bool.and_eq_true] at h
    exact get_fair S G h.2
  case set =>
    simp only [value, need_ok, Bool.and_eq_true] at h
    exact set_fair S G ht (eq_of_beq h.1.1) h.1.2 (eq_of_beq h.2)
  case enumMake v =>
    simp only [value, need_ok] at h
    split at h
    · rename_i us hv
      obtain ⟨h1, h2⟩ := variant_sums hv
      refine fair_ok ((ok_sum S ht h1).mpr ⟨v, as, rfl, ?_, ?_⟩)
      · have := count_lt S ht h1
        have := (List.getElem?_eq_some_iff.mp h2).1
        omega
      · rw [getD_get h2]; exact G.each (eq_of_beq h)
    · cases h
  case enumTag =>
    simp only [value, need_ok, Bool.and_eq_true] at h
    obtain ⟨u, _, h1, h2, h3⟩ := G.head h.2
    obtain ⟨k, vs, hv, hk, _⟩ := (ok_sum S h2 h1).mp h3
    show Fair B.types (some t) (.val (some (.int (as.getD 0 (.int 0)).toInt)) m)
    rw [hv]
    refine fair_ok ?_
    unfold Types.ok Types.depth Types.has
    rw [eq_of_beq h.1]
    show IT.fits ⟨false, 32⟩ (k : Int) = true
    rw [IT.fits_iff]
    simp [IT.lo, IT.hi]
    omega
  case enumGet v f =>
    simp only [value, need_ok] at h
    obtain ⟨u, _, h1, h2, h3⟩ := G.head h
    split at h1
    · rename_i us hv
      obtain ⟨h4, h5⟩ := variant_sums hv
      obtain ⟨k, vs, hx, _, hf⟩ := (ok_sum S h2 h4).mp h3
      show Fair B.types (some t) (match as.getD 0 (.int 0) with
        | .enm k vs => if k = v then match vs[f]? with
            | some x => .val (some x) m
            | none => .wrong .stuck
          else .val (some (B.types.load t (F.other (as.getD 0 (.int 0)) v f))) m
        | _ => .wrong .stuck)
      rw [hx]
      dsimp only
      split
      · rename_i hk
        subst hk
        rw [getD_get h5] at hf
        have hu := eq_of_beq h1
        have hl : f < vs.length := by rw [← hf.1]; exact (List.getElem?_eq_some_iff.mp hu).1
        rw [List.getElem?_eq_getElem hl]
        exact fair_ok (hf.2 f t _ hu (List.getElem?_eq_getElem hl))
      · exact fair_ok (load_ok S ht _)
    · cases h1
  case slot => exact absurd rfl ho
  case load => exact fair_load S ht _ _ _
  case addrField | addrEnumField | addrElem | slicePtr | staticAddr => exact fair_ok (addr_ok (need_ok.mp h) _)
  case sliceMake => exact fair_ok (fat_ok (need_ok.mp h) _ _)
  case sliceLen =>
    simp only [value, need_ok, Bool.and_eq_true] at h
    obtain ⟨u, _, h1, _, h3⟩ := G.head h.2
    obtain ⟨a, n, hv⟩ := ok_fat h1 h3
    show Fair B.types (some t) (match as.getD 0 (.int 0) with | .fat _ n => .val (some (.int n.toNat)) m | _ => .wrong .stuck)
    rw [hv]
    exact fair_ok (word_nat h.1 n)
  case fnMake f => exact fair_ok (code_ok (need_ok.mp h) _ _)
  case call f => exact fun e => by cases e
  case callInd =>
    simp only [value, need_ok] at h
    have : ∃ a b, as.getD 0 (.int 0) = .code a b := by
      unfold callee at h
      split at h
      · exact G.fn _ _ rfl
      · obtain ⟨u, _, h1, _, h3⟩ := G.head h; exact ok_code h1 h3
    obtain ⟨a, b, hv⟩ := this
    show Fair B.types (some t) (match as.getD 0 (.int 0) with
      | .code f e => match F.fnAt f with | some g => .call g (as.drop 1 ++ [.addr e]) false | none => .wrong .badFn
      | _ => .wrong .stuck)
    rw [hv]
    dsimp only
    split
    · exact fun e => by cases e
    · exact fun e => by cases e
  case callOnStack =>
    show Fair B.types (some t) (if _ then match B.main with | some f => .call f [] true | none => .wrong .badFn
      else match F.fnAt (as.getD 0 (.int 0)).word with | some f => .call f [as.getD 1 (.int 0)] false | none => .wrong .badFn)
    split
    · split
      · exact fun _ u e => by cases e; exact need_ok.mp h
      · exact fun e => by cases e
    · split
      · exact fun e => by cases e
      · exact fun e => by cases e
  case table k => exact fair_ok (word_or_thin (need_ok.mp h) _)
  case axis a =>
    show Fair B.types (some t) (.val (some ((B.types.key t).val (F.axis a).toNat)) m)
    exact fair_ok (half_ok (eq_of_beq (need_ok.mp h)) _)
  case threadBlock =>
    show Fair B.types (some t) (if B.selfThread = true then loadAt B.types m fill m.thread t else _)
    split
    · exact fair_load S ht _ _ _
    · exact fair_ok (word_or_thin (need_ok.mp h) _)
  case vecMem o =>
    show Fair B.types (some t) (vecMem B.types m fill o (some t) tys as)
    have hl := need_ok.mp h
    unfold vecMem
    split
    · trivial
    · rename_i p hp
      rw [ite_eq_left hl]
      unfold runLoad
      split
      · rw [plan_ty hp hl]; exact fair_ok (load_ok S ht _)
      · rename_i e he; exact fun h => loadLanes_ne _ _ _ _ _ (h ▸ he)
  case sys => trivial
  all_goals cases h

theorem act_effect (G : Given B.types r args tys as) {m : Mem} {fill : Raw} {op : Op}
    (h : effect B.types op tys args = .ok ()) : Fair B.types none (act F B m fill op none tys as) := by
  have quiet : ∀ {v : Option Val} {n : Mem}, Fair B.types none (.val v n) := fun _ e => by cases e
  have store : ∀ {a t v}, Fair B.types none (storeAt B.types m a t v) := by
    intro a t v
    unfold storeAt
    split
    · rename_i w hw; exact fun e => reach_ne _ _ _ _ (e ▸ hw)
    · exact quiet
  cases op
  case store | storeStream => exact store
  case checkBounds =>
    show Fair B.types none (if (as.getD 0 (.int 0)).toInt < (as.getD 1 (.int 0)).toInt then .val none m else .trap .bounds)
    split
    · exact quiet
    · trivial
  case panic => trivial
  case call => exact fun e => by cases e
  case callInd =>
    have h := need_ok.mp h
    have : ∃ a b, as.getD 0 (.int 0) = .code a b := by
      unfold callee at h
      split at h
      · exact G.fn _ _ rfl
      · obtain ⟨u, _, h1, _, h3⟩ := G.head h; exact ok_code h1 h3
    obtain ⟨a, b, hv⟩ := this
    show Fair B.types none (match as.getD 0 (.int 0) with
      | .code f e => match F.fnAt f with | some g => .call g (as.drop 1 ++ [.addr e]) false | none => .wrong .badFn
      | _ => .wrong .stuck)
    rw [hv]
    dsimp only
    split
    · exact fun e => by cases e
    · exact fun e => by cases e
  case cpuInit =>
    show Fair B.types none (match B.init with | some f => .call f [] false | none => .val none m)
    split
    · exact fun e => by cases e
    · exact quiet
  case callOnStack =>
    show Fair B.types none (if _ then match B.main with | some f => .call f [] true | none => .wrong .badFn
      else match F.fnAt (as.getD 0 (.int 0)).word with | some f => .call f [as.getD 1 (.int 0)] false | none => .wrong .badFn)
    split
    · split
      · exact fun _ u e => by cases e
      · exact fun e => by cases e
    · split
      · exact fun e => by cases e
      · exact fun e => by cases e
  case setThreadBlock => exact quiet
  case copyBytes =>
    show Fair B.types none (match m.reach (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat false,
        m.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
      | none, none => if overlap (as.getD 0 (.int 0)).word (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat then
          .wrong .overlap else .val none (m.write (as.getD 0 (.int 0)).word (m.cells (as.getD 1 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat))
      | some w, _ | _, some w => .wrong w)
    split
    · split
      · exact fun e => by cases e
      · exact quiet
    · rename_i hw; exact fun e => reach_ne _ _ _ _ (e ▸ hw)
    · rename_i hw _; exact fun e => reach_ne _ _ _ _ (e ▸ hw)
  case fillBytes =>
    show Fair B.types none (match m.reach (as.getD 0 (.int 0)).word (as.getD 2 (.int 0)).toInt.toNat true with
      | none => .val none (m.write (as.getD 0 (.int 0)).word
          (List.replicate (as.getD 2 (.int 0)).toInt.toNat (some (UInt8.ofNat (as.getD 1 (.int 0)).toInt.toNat))))
      | some w => .wrong w)
    split
    · exact quiet
    · rename_i w hw; exact fun e => reach_ne _ _ _ _ (e ▸ hw)
  case vecMem o =>
    have h := need_ok.mp h
    show Fair B.types none (vecMem B.types m fill o none tys as)
    unfold vecMem
    split
    · trivial
    · rw [ite_eq_right (by simpa using h)]
      unfold runStore
      split
      · exact quiet
      · rename_i e he; exact fun h => storeLanes_ne _ _ _ (h ▸ he)
  case fenceStream => exact quiet
  case prefetch => exact quiet
  case sys => trivial
  all_goals cases h

end Ir.Wf
