import A64Safe.LiveVc
import A64Run.KnowTable
import A64Safe.OutHit
import A64Safe.Lent

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace WholeTest

open A64 A64Run

def stop.fn : OFn where
  js := [0, 1]
  room := 16
  u := {
    code := [.word 0xa9bf7bfd#32, .word 0x910003fd#32, .word 0x34000060#32, .word 0xa8c17bfd#32, .word 0xd65f03c0#32,
    .call 0]
    sig := ⟨[.w], .w, 16, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 16, []⟩⟩,
      ⟨5, [], ⟨0, [(0, .junk), (29, .junk)], .junk, 0, [⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
    callees := []
    data := []
    deals := [(0, A64Run.Known.abort)] }

def stop.blocks : List Blk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 0) (.lit 0))
      (.jump 1 [])
      (.ret (.var .w 0))⟩,
   ⟨[
      .deal 5 0 A64Run.Known.abort 0 []],
    .ret (.lit 0)⟩]

theorem stop.checked : stop.fn.check stop.blocks = true := by kernel_rfl

theorem stop.whole : stop.blocks.all A64Safe.plainB = true := by kernel_rfl

def stop.bufs (a0 : BitVec 32) : A64Safe.Bufs := []

def stop.inv (a0 : BitVec 32) : Nat → List Val → Prop
  | 0, [.w y0] => y0 = a0 ∧ True
  | 1, [] => True
  | _, _ => False

theorem stop.vc0 {a0 : BitVec 32} {y0 : BitVec 32} (h : y0 = a0 ∧ True) :
  (((y0) = (0#32) → True) ∧
  (¬ ((y0) = (0#32)) → True)) := by
  obtain ⟨h0, _⟩ := h
  out_vc

theorem stop.vc1 {a0 : BitVec 32} (h : True) :
  ((True) ∧ (True) ∧ True ∧ (True) ∧
  (True)) := by
  obtain ⟨_⟩ := h
  out_vc

theorem stop.stays (a0 : BitVec 32) : ∀ h as, stop.inv a0 h as → A64Safe.BlkP (stop.bufs a0) (stop.inv a0) (blockAt stop.blocks h) as := by
  intro h as hi
  unfold stop.inv at hi
  split at hi
  · rename_i y0
    kernel_exact stop.vc0 (a0 := a0) (y0 := y0) hi
  · kernel_exact stop.vc1 (a0 := a0) hi
  · exact hi.elim

theorem stop.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base stop.fn.u.code callee data) (hd : Holds img stop.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32)
    (ha : ArgsAt s [.w a0] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) (hs : Strange img base callee stop.fn M s) (k : Nat) :
    ∃ ans, Heard stop.fn.u base s ans ∧ A64Safe.Fine stop.fn stop.blocks s [.w a0] M k ans := by
  kernel_exact A64Safe.fine_ask stop.checked (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (stop.stays a0) (show a0 = a0 ∧ True from ⟨rfl, True.intro⟩) hB hs k

def stop.marked : List A64Safe.SBlk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 0) (.lit 0))
      (.jump 1 [])
      (.ret (.var .w 0))⟩,
   ⟨[
      .move (.deal 5 0 A64Run.Known.abort 0 [])],
    .ret (.lit 0)⟩]

def stop.areas : A64Safe.Asm := ⟨[], [], []⟩

def stop.care : A64Safe.Cfg :=
  ⟨[18446744073709551615, 4294967295], [], true, [[.w], []],
  [⟨[(0, 4294967295)], [], 0, [(.x, ⟨1, []⟩)], []⟩,
   ⟨[], [], 0, [(.x, ⟨0, []⟩)], []⟩],
  [], 0, [], []⟩

theorem stop.certified : A64Safe.All.certOf stop.fn stop.marked stop.areas stop.care ⟨[(0, 4294967295)], []⟩ = true := by kernel_rfl

theorem stop.settled (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base stop.fn.u.code callee data) (hd : Holds img stop.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32)
    (ha : ArgsAt s [.w a0] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) (hs : Strange img base callee stop.fn M s) :
    ∃ ans, Heard stop.fn.u base s ans ∧ A64Safe.SafeOr stop.fn stop.marked s [.w a0] M ans ∧ A64Safe.All.KeptOr stop.fn stop.marked stop.areas [.w a0] M ans := by
  have hi : A64Safe.meets [.w a0] ⟨[(0, 4294967295)], []⟩ = true := A64Safe.All.meets_of (A64Safe.All.in_w (by have := a0.isLt; omega) rfl)
  exact A64Safe.All.whole_ask_or stop.certified (by kernel_rfl) rfl hi fun k => stop.outside img base callee data hl hd s hp a0 ha M hM hB hs k

theorem stop.ends {s : State} {a0 : BitVec 32} {M : Mem} {ans : List Answer} (h : A64Safe.SafeOr stop.fn stop.marked s [.w a0] M ans) :
    (∃ j t r, runN j s = some t ∧ ResAt t stop.fn.u.sig.ret r stop.fn.u.sig.fret) ∨ ∃ pc, Leaves stop.fn.u s.pc s pc := by
  obtain ⟨_, k, ⟨r, M', _, j, t, h1, h2, _⟩ | ⟨pc, _, h1⟩⟩ := h
  · exact .inl ⟨j, t, r, h1, h2⟩
  · exact .inr ⟨pc, h1⟩

theorem only_a_last_call_leaves {u : A64Run.Fn} {s : State} {base : BitVec 64} {pc : Nat} (h : ∀ g, (u.dealOf g).gone = false) : ¬ Leaves u base s pc := by
  rintro ⟨_, _, _, g, _, _, _, _, hg, _⟩
  rw [h g] at hg
  cases hg

#print axioms stop.settled

def byte.fn : OFn where
  js := [0]
  room := 16
  u := {
    code := [.word 0xd10043ff#32, .word 0x12000821#32, .word 0x910023e8#32, .word 0xf90007ff#32, .word 0x38214900#32,
    .word 0x38614900#32, .word 0x910043ff#32, .word 0xd65f03c0#32]
    sig := ⟨[.w, .w], .w, 16, [2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 16
    heads := [
      ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 16, []⟩⟩]
    callees := []
    data := [] }

def byte.blocks : List Blk :=
  [⟨[],
    .bind .w (.val (.bin .and (.var .w 1) (.lit 7))) <|
    .store .x 16 (.lit 8) (.lit 0) <|
    .storeN false 16 (.bin .add (.lit 8) (.var .w 2)) (.var .w 0) <|
    .loadN false (.bin .add (.lit 8) (.var .w 2)) <|
    .ret (.var .w 3)⟩]

theorem byte.checked : byte.fn.check byte.blocks = true := by kernel_rfl

def byte.bufs (a0 : BitVec 32) (a1 : BitVec 32) : A64Safe.Bufs := []

def byte.lent : A64Safe.Lent.Plan := ⟨[.w, .w], [], [], 0⟩

def byte.keeps : A64Safe.Cfg :=
  ⟨[], [], false, [[.w, .w, .w, .w]],
  [⟨[(0, 4294967295), (0, 4294967295), (0, 4294967295), (0, 4294967295)], [⟨.x, ⟨0, [(0, 1), (2, 18446744073709551615)]⟩, 0, 0⟩, ⟨.x, ⟨0, [(1, 1), (3, 18446744073709551615)]⟩, 0, 0⟩], 0, [], []⟩],
  [], 0, [], []⟩

theorem byte.lends : A64Safe.Lent.ok byte.lent byte.blocks byte.keeps [(0, 4294967295), (0, 4294967295)] = true := by kernel_rfl

def byte.inv (a0 : BitVec 32) (a1 : BitVec 32) : Nat → List Val → Prop := A64Safe.Lent.Holds byte.keeps [.w a0, .w a1]

theorem byte.lengths (a0 : BitVec 32) (a1 : BitVec 32) : A64Safe.Lent.bufs byte.lent.B [.w a0, .w a1] = byte.bufs a0 a1 := rfl

theorem byte.stays (a0 : BitVec 32) (a1 : BitVec 32) : ∀ h as, byte.inv a0 a1 h as → A64Safe.BlkP (byte.bufs a0 a1) (byte.inv a0 a1) (blockAt byte.blocks h) as :=
  A64Safe.Lent.stays_of byte.lends rfl (byte.lengths a0 a1)

theorem byte.starts (a0 : BitVec 32) (a1 : BitVec 32) : byte.inv a0 a1 0 [.w a0, .w a1] :=
  A64Safe.Lent.starts byte.lends rfl (A64Safe.All.in_w (by have := a0.isLt; omega) (A64Safe.All.in_w (by have := a1.isLt; omega) rfl))

theorem byte.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base byte.fn.u.code callee data) (hd : Holds img byte.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32) (a1 : BitVec 32)
    (ha : ArgsAt s [.w a0, .w a1] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) (k : Nat) :
    A64Safe.Fine byte.fn byte.blocks s [.w a0, .w a1] M k [] := by
  kernel_exact A64Safe.fine_plain byte.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (byte.stays a0 a1) (byte.starts a0 a1) hB k

def byte.marked : List A64Safe.SBlk :=
  [⟨[],
    .bind .w (.val (.bin .and (.var .w 1) (.lit 7))) <|
    .store 3 .x 16 (.lit 8) (.lit 0) <|
    .storeN 4 false 16 (.bin .add (.lit 8) (.var .w 2)) (.var .w 0) <|
    .loadN 5 false 16 (.bin .add (.lit 8) (.var .w 2)) <|
    .ret (.var .w 3)⟩]

def byte.areas : A64Safe.Asm := ⟨[], [], []⟩

def byte.care : A64Safe.Cfg :=
  ⟨[18446744073709551615, 4294967295, 7], [], true, [[.w, .w]],
  [⟨[(0, 4294967295), (0, 4294967295)], [], 0, [(.x, ⟨0, []⟩)], []⟩],
  [], 0, [], []⟩

theorem byte.certified : A64Safe.All.certOf byte.fn byte.marked byte.areas byte.care ⟨[(0, 4294967295), (0, 4294967295)], []⟩ = true := by kernel_rfl

theorem byte.settled (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base byte.fn.u.code callee data) (hd : Holds img byte.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32) (a1 : BitVec 32)
    (ha : ArgsAt s [.w a0, .w a1] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) :
    A64Safe.Safe byte.fn byte.marked s [.w a0, .w a1] M [] ∧ A64Safe.All.Kept byte.fn byte.marked byte.areas [.w a0, .w a1] M [] := by
  have hi : A64Safe.meets [.w a0, .w a1] ⟨[(0, 4294967295), (0, 4294967295)], []⟩ = true := A64Safe.All.meets_of (A64Safe.All.in_w (by have := a0.isLt; omega) (A64Safe.All.in_w (by have := a1.isLt; omega) rfl))
  exact A64Safe.All.whole_plain byte.certified (by kernel_rfl) rfl hi fun k => byte.outside img base callee data hl hd s hp a0 a1 ha M hM hB k

#print axioms byte.settled

def copy.fn : OFn where
  js := [0, 1]
  room := 16
  u := {
    code := [.word 0xa9bf7bfd#32, .word 0x910003fd#32, .word 0xd2800102#32, .call 0, .word 0x52800000#32,
    .word 0xa8c17bfd#32, .word 0xd65f03c0#32]
    sig := ⟨[.x, .x], .w, 16, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (1, .full (.var .x 1))], .junk, 16, []⟩⟩,
      ⟨3, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.lit 8)), (29, .junk)], .junk, 0, [⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
    callees := []
    data := []
    deals := [(0, A64Run.Known.memcpy)] }

def copy.blocks : List Blk :=
  [⟨[],
    .jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1))]⟩,
   ⟨[
      .deal 3 0 A64Run.Known.memcpy 0 [(.val .x (.var .x 0)), (.val .x (.var .x 1)), (.val .x (.lit 8))]],
    .ret (.lit 0)⟩]

theorem copy.checked : copy.fn.check copy.blocks = true := by kernel_rfl

theorem copy.whole : copy.blocks.all A64Safe.plainB = true := by kernel_rfl

def copy.bufs (a0 : BitVec 64) (a1 : BitVec 64) : A64Safe.Bufs := [(a0, 8), (a1, 8)]

def copy.inv (a0 : BitVec 64) (a1 : BitVec 64) : Nat → List Val → Prop
  | 0, [.x y0, .x y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | 1, [.x x0, .x x1] => (x0 - a0).toNat = 0 ∧ (x1 - a1).toNat = 0 ∧ True
  | _, _ => False

theorem copy.vc0 {a0 : BitVec 64} {a1 : BitVec 64} (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) {y0 : BitVec 64} {y1 : BitVec 64} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  ((y0) - a0).toNat = 0 ∧ ((y1) - a1).toNat = 0 ∧ True := by
  obtain ⟨h0, h1, _⟩ := h
  out_vc

theorem copy.vc1 {a0 : BitVec 64} {a1 : BitVec 64} (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) {x0 : BitVec 64} {x1 : BitVec 64} (h : (x0 - a0).toNat = 0 ∧ (x1 - a1).toNat = 0 ∧ True) :
  (((0 < (8#64).toNat → (((x0) - a0).toNat + (8#64).toNat ≤ 8 ∨ (((x0) - a1).toNat + (8#64).toNat ≤ 8 ∨ False))) ∧ (0 < (8#64).toNat → (((x1) - a0).toNat + (8#64).toNat ≤ 8 ∨ (((x1) - a1).toNat + (8#64).toNat ≤ 8 ∨ False))) ∧ True) ∧ ((0 < (8#64).toNat → (0 < (8#64).toNat → ((8#64).toNat ≤ ((x0) - (x1)).toNat ∧ (8#64).toNat ≤ ((x1) - (x0)).toNat))) ∧ True) ∧ True ∧ (True) ∧
  (∀ v2 v3 : BitVec 64, v2 = (x0) → True)) := by
  obtain ⟨h0, h1, _⟩ := h
  out_same h0
  out_same h1
  out_vc

theorem copy.stays (a0 : BitVec 64) (a1 : BitVec 64) (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) : ∀ h as, copy.inv a0 a1 h as → A64Safe.BlkP (copy.bufs a0 a1) (copy.inv a0 a1) (blockAt copy.blocks h) as := by
  intro h as hi
  unfold copy.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact copy.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hb1 hap0_1 hi
  · rename_i x0 x1
    kernel_exact copy.vc1 (a0 := a0) (a1 := a1) (x0 := x0) (x1 := x1) hb0 hb1 hap0_1 hi
  · exact hi.elim

theorem copy.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base copy.fn.u.code callee data) (hd : Holds img copy.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 64) (a1 : BitVec 64)
    (ha : ArgsAt s [.x a0, .x a1] []) (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([(a0, 8), (a1, 8)] : A64Safe.Bufs) M) (hs : Strange img base callee copy.fn M s) (k : Nat) :
    ∃ ans, Heard copy.fn.u base s ans ∧ A64Safe.Fine copy.fn copy.blocks s [.x a0, .x a1] M k ans := by
  kernel_exact A64Safe.fine_ask copy.checked (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (copy.stays a0 a1 hb0 hb1 hap0_1) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) hB hs k

def copy.marked : List A64Safe.SBlk :=
  [⟨[],
    .jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1))]⟩,
   ⟨[
      .move (.deal 3 0 A64Run.Known.memcpy 0 [(.val .x (.var .x 0)), (.val .x (.var .x 1)), (.val .x (.lit 8))])],
    .ret (.lit 0)⟩]

def copy.areas : A64Safe.Asm := ⟨[], [], []⟩

def copy.care : A64Safe.Cfg :=
  ⟨[18446744073709551615, 4294967295], [], true, [[.x, .x], [.x, .x]],
  [⟨[(0, 18446744073709551607), (0, 18446744073709551607)], [], 0, [(.x, ⟨1, []⟩)], []⟩,
   ⟨[(0, 18446744073709551607), (0, 18446744073709551607)], [], 0, [(.x, ⟨0, []⟩)], []⟩],
  [], 0, [], []⟩

theorem copy.certified : A64Safe.All.certOf copy.fn copy.marked copy.areas copy.care ⟨[(0, 18446744073709551607), (0, 18446744073709551607)], []⟩ = true := by kernel_rfl

theorem copy.settled (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base copy.fn.u.code callee data) (hd : Holds img copy.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 64) (a1 : BitVec 64)
    (ha : ArgsAt s [.x a0, .x a1] []) (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([(a0, 8), (a1, 8)] : A64Safe.Bufs) M) (hs : Strange img base callee copy.fn M s) :
    ∃ ans, Heard copy.fn.u base s ans ∧ A64Safe.Safe copy.fn copy.marked s [.x a0, .x a1] M ans ∧ A64Safe.All.Kept copy.fn copy.marked copy.areas [.x a0, .x a1] M ans := by
  have hi : A64Safe.meets [.x a0, .x a1] ⟨[(0, 18446744073709551607), (0, 18446744073709551607)], []⟩ = true := A64Safe.All.meets_of (A64Safe.All.in_x (by have := a0.isLt; omega) (A64Safe.All.in_x (by have := a1.isLt; omega) rfl))
  exact A64Safe.All.whole_ask copy.certified (by kernel_rfl) rfl hi fun k => copy.outside img base callee data hl hd s hp a0 a1 ha hb0 hb1 hap0_1 M hM hB hs k

#print axioms copy.settled

end WholeTest
