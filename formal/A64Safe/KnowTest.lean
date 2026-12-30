import A64Safe.LiveVc
import A64Run.KnowTable
import A64Run.KnowMeet
import A64Run.KnowPrint
import A64Safe.KeepTest

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace A64Safe.KnowTest

open A64 A64Run A64Safe

variable {K : Live → BitVec 64 → BitVec 64 → Prop}

def far (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) (h : ¬ (a - b).toNat + n ≤ m) : ¬ InBufs n a [(b, m)] := by
  rintro (h1 | h1)
  · exact h h1
  · exact h1

theorem memset_too_long : ¬ DealL [(0x1000#64, 4)] [] {} none Known.memset [.val (.x 0x1000#64), .val (.w 0#32), .val (.x 8#64)] [] K :=
  fun h => far _ _ _ _ (by decide) (h.1.1 (by decide))

theorem memcpy_past_source :
    ¬ DealL [(0x1000#64, 8), (0x2000#64, 4)] [] {} none Known.memcpy [.val (.x 0x1000#64), .val (.x 0x2000#64), .val (.x 8#64)] [] K := by
  intro h
  rcases h.1.2.1 (by decide) with h1 | h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact h1

theorem strncpy_past_source :
    ¬ DealL [(0x1000#64, 8), (0x2000#64, 4)] [] {} none Known.strncpy [.val (.x 0x1000#64), .val (.x 0x2000#64), .val (.x 8#64)] [] K := by
  intro h
  rcases (h 8 (by decide) True.intro).1.2.1 (by decide) with h1 | h1 | h1
  · exact absurd h1 (by decide)
  · exact absurd h1 (by decide)
  · exact h1

theorem strncpy_short_text (hK : ∀ γ v d, K γ v d) :
    DealL [(0x1000#64, 8), (0x2000#64, 4)] [(0x2000#64, 4)] {} none Known.strncpy [.val (.x 0x1000#64), .val (.x 0x2000#64), .val (.x 8#64)] [] K := by
  intro j h0 hj
  have hj : j ≤ 4 := by
    have := hj.1 (by decide)
    simpa using this
  have h8 : Nat.min 8 j = j := Nat.min_eq_right (by omega)
  refine ⟨⟨fun _ => .inl ?_, fun _ => .inr (.inl ?_), True.intro⟩, ⟨fun _ _ => ⟨?_, ?_⟩, True.intro⟩, ⟨fun _ => ⟨True.intro, fun _ => ?_, True.intro⟩, True.intro, True.intro⟩, True.intro, fun v d _ => hK _ _ _⟩
  · show (0x1000#64 - 0x1000#64).toNat + 8 ≤ 8
    decide
  · show (0x2000#64 - 0x2000#64).toNat + Nat.min 8 j ≤ 4
    rw [h8]
    simpa using hj
  · show Nat.min 8 j ≤ (0x1000#64 - 0x2000#64).toNat
    rw [h8]
    have : (0x1000#64 - 0x2000#64).toNat = 2 ^ 64 - 0x1000 := by decide
    omega
  · show 8 ≤ (0x2000#64 - 0x1000#64).toNat
    decide
  · show 8 ≤ (0x2000#64 + BitVec.ofNat 64 (4 - 1) - 0x1000#64).toNat
    decide

theorem memcpy_overlaps :
    ¬ DealL [(0x1000#64, 64)] [] {} none Known.memcpy [.val (.x 0x1000#64), .val (.x 0x1004#64), .val (.x 8#64)] [] K :=
  fun h => absurd (h.2.1.1 (by decide) (by decide)) (by decide)

theorem malloc_without_test {Q : Live → BitVec 64 → BitVec 64 → Prop} (hq : ∀ γ v d, Q γ v d → InBufs 4 v (([] : Bufs) ++ γ.bufs)) :
    ¬ DealL [] [] {} (some 0) Known.malloc [.val (.x 16#64)] [(0#64, 0#64)] Q := by
  intro h
  have h1 := hq _ _ _ (h.2.2.2.2 0#64 0#64 0#64 (fun _ => rfl) (fun h => absurd rfl h))
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem malloc_past_end {Q : Live → BitVec 64 → BitVec 64 → Prop} (hq : ∀ γ v d, Q γ v d → ¬ v = 0#64 → InBufs 4 (v + 16#64) (([] : Bufs) ++ γ.bufs)) :
    ¬ DealL [] [] {} (some 0) Known.malloc [.val (.x 16#64)] [(0#64, 0#64)] Q := by
  intro h
  have h1 := hq _ _ _ (h.2.2.2.2 0x1000#64 0#64 16#64 (fun h => absurd h (by decide)) (fun _ => ⟨by decide, by decide, fun _ h => absurd h (by decide), True.intro⟩)) (by decide)
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem use_after_free {Q : Live → BitVec 64 → BitVec 64 → Prop} (hq : ∀ γ v d, Q γ v d → InBufs 4 0x1000#64 (([] : Bufs) ++ γ.bufs)) :
    ¬ DealL [] [] {} none Known.free [.val (.x 0x1000#64)] [(0x1000#64, 16#64)] Q := by
  intro h
  have h1 := hq _ _ _ (h.2.2.2.2.2 0#64 0#64 (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) 0#64 0#64)
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem double_free {Q : Live → BitVec 64 → BitVec 64 → Prop}
    (hq : ∀ γ v d, Q γ v d → DealL [] [] {} none Known.free [.val (.x 0x1000#64)] γ K) :
    ¬ DealL [] [] {} none Known.free [.val (.x 0x1000#64)] [(0x1000#64, 16#64)] Q := by
  intro h
  have h1 := hq _ _ _ (h.2.2.2.2.2 0#64 0#64 (fun _ => ⟨rfl, rfl⟩) (fun h => absurd rfl h) 0#64 0#64)
  rcases h1.2.2.2.2.1 with h1 | h1 <;> exact absurd (show (0x1000#64 : BitVec 64) = 0#64 from h1) (by decide)

theorem free_of_lent : ¬ DealL [(0x1000#64, 16)] [] {} none Known.free [.val (.x 0x1000#64)] [] K :=
  fun h => absurd (show (0x1000#64 : BitVec 64) = 0#64 from h.2.2.2.2.1) (by decide : ¬ (0x1000#64 : BitVec 64) = 0#64)

theorem stack_check_reached : ¬ DealL [] [] {} none Known.stack_chk_fail [.val (.w 0#32)] [] K := fun h => h.1.1

theorem table_store {k : Prop} : ¬ StoreTabP ⟨[(0x1000#64, 16)], []⟩ 8 0x1008#64 k := fun h => absurd h.1.1 (by decide)

theorem table_slot (h : ∀ v : BitVec 64, LoadTabP [(0x1000#64, 16)] ⟨.x, false, .x⟩ 0x1010#64 (w := .x) v (¬ v = 0#64)) : False :=
  h 0#64 ⟨fun h => absurd h (by decide), True.intro⟩ rfl

theorem table_half (h : ∀ v : BitVec 64, LoadTabP [(0x1000#64, 16)] ⟨.x, false, .x⟩ 0x1004#64 (w := .x) v (¬ v = 0#64)) : False :=
  h 0#64 ⟨fun _ h => absurd h (by decide), True.intro⟩ rfl

def guarded : Fix := ⟨[], [(0x1000#64, 0x2000#64), (0x2000#64, 7#64)]⟩

def twice (a b : BitVec 64) : List Move := [.load 0 ⟨.x, false, .x⟩ (.lit a.toNat), .load 1 ⟨.x, false, .x⟩ (.lit b.toNat)]

theorem guard_same : MovesL guarded.all [] guarded [] (fun _ _ ρ => ρ 0 = ρ 1) (twice 0x2000#64 0x2000#64) [] 0 (envOf []) :=
  ⟨.inr (.inl (by decide)), fun v h _ => ⟨.inr (.inl (show (0x2000#64 - 0x2000#64 : BitVec 64).toNat + 8 ≤ 8 by decide)), fun w h1 _ => by
    have h2 : v = 7#64 := h.2.1 rfl
    have h3 : w = 7#64 := h1.2.1 rfl
    rw [h2, h3]
    rfl⟩⟩

theorem guard_other_word (h : ∀ v : BitVec 64, LoadFieldP guarded.words ⟨.x, false, .x⟩ 0x2008#64 (w := .x) v (v = 7#64)) : False :=
  absurd (h 0#64 ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), True.intro⟩) (by decide)

theorem guard_half (h : ∀ v : BitVec 32, LoadFieldP guarded.words ⟨.w, false, .w⟩ 0x2000#64 (w := .w) v (v = 7#32)) : False :=
  absurd (show (0#32 : BitVec 32) = 7#32 from h 0#32) (by decide)

theorem guard_store {k : Prop} : ¬ StoreTabP guarded 1 0x2007#64 k := fun h => absurd h.1.2.1.1 (by decide)

theorem guard_place_store {k : Prop} : ¬ StoreTabP guarded 8 0x0ffc#64 k := fun h => absurd h.1.1.2 (by decide)

theorem guard_memset : ¬ DealL [(0x1ff0#64, 24)] [] guarded none Known.memset [.val (.x 0x1ff0#64), .val (.w 0#32), .val (.x 24#64)] [] K :=
  fun h => absurd (h.2.2.2.1.1 (by decide)).2.1.2 (by decide)

theorem two_blocks_same : ¬ LiveOk [] [(0x1000#64, 16#64), (0x1008#64, 16#64)] := fun h => absurd (h.1.2.1 (by decide) (by decide)) (by decide)

theorem block_from_what_is_held {img : Mem} {room : Nat} {K : Shelf} {hp : HeapB} {s t : State} (h : Comes Known.malloc img room K hp s t)
    (hb : inBlock (Known.malloc.given s.mem noMem (Known.malloc.seen s) (gpr t 0)) (gpr t 0) = true) : ¬ K.has hp (gpr t 0) ∧ ¬ K.frame (gpr t 0) ∧ img (gpr t 0) = none :=
  (h.fresh _ hb).2

theorem living_block_is_not_given {img : Mem} {room : Nat} {K : Shelf} {hp : HeapB} {s t : State} {x : BitVec 64} (h : Comes Known.malloc img room K hp s t)
    (hx : inAny hp x = true) : inBlock (Known.malloc.given s.mem noMem (Known.malloc.seen s) (gpr t 0)) x = false :=
  Bool.eq_false_iff.2 fun hb => (h.fresh _ hb).2.1 (.inr hx)

theorem freed_block_is_open (M : Mem) (r : BitVec 64) : Known.free.next M noMem [(0x1000#64, 16)] [.val (.x 0x1000#64)] r = [] := rfl

theorem second_free_is_not_meant (M : Mem) (r : BitVec 64) :
    Known.free.freesOk (Known.free.next M noMem [(0x1000#64, 16)] [.val (.x 0x1000#64)] r) [.val (.x 0x1000#64)] = false := rfl

theorem free_inside_is_not_meant : Known.free.freesOk [(0x1000#64, 16)] [.val (.x 0x1008#64)] = false := rfl

theorem free_of_null_is_meant (hp : HeapB) : Known.free.freesOk hp [.val (.x 0#64)] = true := rfl

theorem meant_needs_a_living_block {hp : HeapB} {s : State} (h : Meant Known.free hp s = true) : Known.free.freesOk hp (Known.free.seen s) = true :=
  (Bool.and_eq_true_iff.1 h).2

theorem second_return_is_not_the_first {s v : State} {j k : Nat} (h : Firsts s k) (hj : runN j s = some v) (hp : v.pc = gpr s 30) (hs : v.sp = s.sp) : k ≤ j :=
  Nat.le_of_not_lt fun hk => h j hk v hj hp hs

theorem lent_memory_is_held {u : Fn} {base : BitVec 64} {s0 s : State} {M : Mem} {a : BitVec 64} (h : (M a).isSome = true) : Held u base s0 M s a := .inl h

def met (spec : String) : Bool := (Deal.parse "f" spec).isSome

#guard Known.table.all Deal.can
#guard met "a=w;ret=is.w.a0;tidy"
#guard !met "a=x;ret=is.w.a0;tidy"
#guard !met "a=w;ret=is.w.4294967296;tidy"
#guard !met "a=ww;ret=is.w.add.a0.a1;tidy"
#guard met "a=ww;ret=is.x.mul.a0.a1;tidy"
#guard !met "a=xx;ret=is.x.mul.a0.a1;tidy"
#guard met "a=x;ret=into.0.4;tidy"
#guard !met "a=xx;ret=into.0.a1;tidy"
#guard !met "a=w;ret=is.w.a0;keep=0;tidy"
#guard met "a=w;ret=is.w.a0;keep=1;tidy"

#guard met "a=w;ret=between.w.1.10;tidy"
#guard met "a=x;ret=between.w.2.add.2147483647.mul.2147483648.min.1.t0;tidy"
#guard met "a=w;ret=between.w.4.4;tidy"
#guard !met "a=w;ret=between.w.5.4;tidy"
#guard !met "a=w;ret=between.w.a0.10;tidy"
#guard !met "a=w;ret=between.w.4294967296.4294967297;tidy"
#guard !met "a=w;ret=between.w.1;tidy"
#guard !met "a=w;ret=between.w.1.2.3;tidy"

def numbers (l : List Nat) : List Got := l.map fun n => .val (.x (BitVec.ofNat 64 n))

def shown (f : String) (l : List Nat) : Option String := (printed noMem noMem 100 f.toList (numbers l)).map String.ofList

#guard shown "%u;%d;%i" [0, 4294967295, 7] == some "0;-1;7"
#guard shown "%hhu;%hhd;%hu;%lu" [511, 255, 65537, 2 ^ 64 - 1] == some "255;-1;1;18446744073709551615"
#guard shown "%5u|%-5u|%05d|%+d|% d" [42, 42, 4294967254, 42, 42] == some "   42|42   |-0042|+42| 42"
#guard shown "%.3u|%6.3d|%.0u|%.0u|%05.1u" [7, 4294967289, 0, 1, 3] == some "007|  -007||1|    3"
#guard shown "%x|%X|%#x|%#x|%#06x|%o|%#o|%#o" [255, 255, 255, 0, 255, 8, 8, 0] == some "ff|FF|0xff|0|0x00ff|10|010|0"
#guard shown "%c%%%3c" [97, 98] == some "a%  b"
#guard shown "%f" [1] == none
#guard shown "%*u" [3, 1] == none
#guard shown "%s" [1] == none
#guard shown "%u" [] == none

def held (l : List Nat) : Mem := fun a => if a.toNat < 4096 then none else (l[a.toNat - 4096]?).map (BitVec.ofNat 8)

#guard (printed (held [104, 105, 0]) noMem 100 "<%s|%.1s|%4s>".toList (numbers [4096, 4096, 4096])).map String.ofList == some "<hi|h|  hi>"
#guard (printed (held [104, 105]) noMem 100 "%s".toList (numbers [4096])).isNone
#guard (printed (held [104, 105]) noMem 100 "%.2s".toList (numbers [4096])).map String.ofList == some "hi"

theorem no_answer_fits {M z : Mem} {vs : List Got} (r : BitVec 64) : ¬ Back.fits M z vs r (.is .w (.lit (2 ^ 32))) = true := fun h => by
  have h1 : (of64 .w r).toNat = 2 ^ 32 := beq_iff_eq.1 h
  have h2 := (of64 .w r).isLt
  rw [h1] at h2
  exact absurd h2 (by decide)

end A64Safe.KnowTest

#print axioms A64Safe.KnowTest.double_free
#print axioms A64Run.calls_kept_g
#print axioms A64Run.can_met
#print axioms A64Safe.fine_deal
#print axioms A64Safe.fine_deal_g
#print axioms A64Safe.fine_zeros
#print axioms A64Safe.fine_zeros_g
#print axioms A64Safe.fine_live
#print axioms A64Safe.fine_live_g
