import A64Safe.SumKept
import A64Run.KnowTable

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace A64Safe.SumTest

open A64 A64Run A64Safe

def modn.fn : OFn where
  js := [0, 0]
  room := 0
  u := {
    code := [.word 0xaa0003e8#32, .word 0x2a1f03e0#32, .word 0x34000142#32, .word 0x34000121#32, .word 0x2a1f03e0#32,
    .word 0x2a0103e9#32, .word 0xb840450a#32, .word 0xf1000529#32, .word 0x1ac2094b#32, .word 0x1b02a96a#32,
    .word 0xb000140#32, .word 0x54ffff61#32, .word 0xd65f03c0#32]
    sig := ⟨[.x, .w, .w], .w, 0, [3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .w, .w], ⟨3, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .low (.var .w 2))], .junk, 0, []⟩⟩,
      ⟨6, [.w, .w, .x, .x], ⟨4, [(0, .full (.var .w 0)), (1, .junk), (2, .low (.var .w 1)), (8, .full (.var .x 2)), (9, .full (.var .x 3)), (10, .junk), (11, .junk)], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def modn.marked : List A64Safe.SBlk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.ite (.cmp .eq .w (.var .w 1) (.lit 0))
         (.ret (.lit 0))
         (.jump 1 [(.w, (.lit 0)), (.w, (.var .w 2)), (.x, (.var .x 0)), (.x, (.var .w 1))]))⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 4))) <|
    .callP 6 .w (outBase + 4) [(.x, (.var .x 2)), (.x, (.lit 6))] <|
    .bind .x (.val (.bin .sub (.var .x 3) (.lit 1))) <|
    .note 8 (.div .w (.var .w 1)) <|
    .bind .w (.val (.bin .udiv (.var .w 5) (.var .w 1))) <|
    .bind .w (.val (.bin .sub (.var .w 5) (.bin .mul (.var .w 7) (.var .w 1)))) <|
    .bind .w (.val (.bin .add (.var .w 8) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 3) (.lit 1))
      (.jump 1 [(.w, (.var .w 9)), (.w, (.var .w 1)), (.x, (.var .x 4)), (.x, (.var .x 6))])
      (.ret (.var .w 9))⟩]

theorem modn.agrees : modn.fn.checkG (modn.marked.map A64Safe.SBlk.strip) = true := by kernel_rfl

theorem modn.marks : A64Safe.marksOk modn.fn modn.marked = true := by kernel_rfl

def modn.bufs (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : A64Safe.Bufs := [(a0, 4 * a1.toNat)]

def modn.inv (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : Nat → List Val → Prop
  | 0, [.x y0, .w y1, .w y2] => y0 = a0 ∧ y1 = a1 ∧ y2 = a2 ∧ True
  | 1, [.w x0, .w x2, .x x8, .x x9] => x2.toNat = a2.toNat ∧ 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ 1 ≤ a1.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True
  | _, _ => False

def modn.spans (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : Nat → List Val → A64Safe.Spans
  | _, _ => []

def modn.rank (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : Nat → List Val → List Nat
  | 0, [.x y0, .w y1, .w y2] => [1, 0]
  | 1, [.w x0, .w x2, .x x8, .x x9] => [0, (x9.toNat)]
  | _, _ => []

def modn.plan (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) : A64Safe.Plan := ⟨2, modn.inv a0 a1 a2, modn.spans a0 a1 a2, modn.rank a0 a1 a2⟩

theorem modn.vc0 {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} {y2 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ y2 = a2 ∧ True) :
  (1 < 1208925819614629174706176 ∧ 0 < 1208925819614629174706176 ∧ True) ∧
  ((((y2) = (0#32) → True) ∧
  (¬ ((y2) = (0#32)) → (((y1) = (0#32) → True) ∧
  (¬ ((y1) = (0#32)) → ((y2).toNat = a2.toNat ∧ 4 * a1.toNat = ((y0) - a0).toNat + 4 * (y1.setWidth 64).toNat ∧ 1 ≤ a1.toNat ∧ ((y0) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) ∧ (True) ∧ (0 < 1 ∨ (0 = 1 ∧ (((y1.setWidth 64).toNat) < 0 ∨ (((y1.setWidth 64).toNat) = 0 ∧ False))))))))) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  sum_vc

theorem modn.vc1 {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {x0 : BitVec 32} {x2 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 64} (h : x2.toNat = a2.toNat ∧ 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ 1 ≤ a1.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) :
  (0 < 1208925819614629174706176 ∧ (x9.toNat) < 1208925819614629174706176 ∧ True) ∧
  (∀ v4 : BitVec 64, v4 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v5 : BitVec 32, v5.toNat < 4294967296 →
  ∀ v6 : BitVec 64, v6 = (x9 - 1#64) →
  (¬ (x2).toNat = 0) ∧ (∀ v7 : BitVec 32, v7 = (v5 / x2) →
  ∀ v8 : BitVec 32, v8 = (v5 - (v7 * x2)) →
  ∀ v9 : BitVec 32, v9 = (v8 + x0) →
  ((¬ (x9) = (1#64) → ((x2).toNat = a2.toNat ∧ 4 * a1.toNat = ((v4) - a0).toNat + 4 * (v6).toNat ∧ 1 ≤ a1.toNat ∧ ((v4) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) ∧ (True) ∧ (0 < 0 ∨ (0 = 0 ∧ (((v6).toNat) < (x9.toNat) ∨ (((v6).toNat) = (x9.toNat) ∧ False))))) ∧
  (¬ (¬ (x9) = (1#64)) → True))))) := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := h
  first
  |
    sum_ptr x8 a0
    sum_vc
  |
    out_off x8 a0
    sum_vo

theorem modn.holds (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) : ∀ h as, (modn.plan a0 a1 a2).I h as → A64Safe.SBlkP (modn.bufs a0 a1 a2) (modn.plan a0 a1 a2) (A64Safe.sblkAt modn.marked h) h as := by
  intro h as hi
  replace hi : modn.inv a0 a1 a2 h as := hi
  unfold modn.inv at hi
  split at hi
  · rename_i y0 y1 y2
    kernel_exact modn.vc0 (a0 := a0) (a1 := a1) (a2 := a2) (y0 := y0) (y1 := y1) (y2 := y2) hb0 hi
  · rename_i x0 x2 x8 x9
    kernel_exact modn.vc1 (a0 := a0) (a1 := a1) (a2 := a2) (x0 := x0) (x2 := x2) (x8 := x8) (x9 := x9) hb0 hi
  · exact hi.elim

theorem modn.safe (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base modn.fn.u.code callee data) (hd : A64Run.Holds img modn.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1, .w a2] []) (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) (M : Mem) (hM : Lends img 0 s M)
    (hB : A64Safe.Covers ([(a0, 4 * a1.toNat)] : A64Safe.Bufs) M) :
    A64Safe.Safe modn.fn modn.marked s ([.x a0, .w a1, .w a2]) M [] := by
  kernel_exact A64Safe.safe_plain (gs := []) (P := modn.plan a0 a1 a2) (F := []) modn.agrees modn.marks (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd, A64Safe.gmap_none rfl rfl⟩ hp rfl ha hM (modn.holds a0 a1 a2 hb0) (show a0 = a0 ∧ a1 = a1 ∧ a2 = a2 ∧ True from ⟨rfl, ⟨rfl, ⟨rfl, True.intro⟩⟩⟩) rfl hB (fun _ hp => nomatch hp)

def modn.silent : List A64Safe.SBlk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.ite (.cmp .eq .w (.var .w 1) (.lit 0))
         (.ret (.lit 0))
         (.jump 1 [(.w, (.lit 0)), (.w, (.var .w 2)), (.x, (.var .x 0)), (.x, (.var .w 1))]))⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 4))) <|
    .callP 6 .w (outBase + 4) [(.x, (.var .x 2)), (.x, (.lit 6))] <|
    .bind .x (.val (.bin .sub (.var .x 3) (.lit 1))) <|
    .bind .w (.val (.bin .udiv (.var .w 5) (.var .w 1))) <|
    .bind .w (.val (.bin .sub (.var .w 5) (.bin .mul (.var .w 7) (.var .w 1)))) <|
    .bind .w (.val (.bin .add (.var .w 8) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 3) (.lit 1))
      (.jump 1 [(.w, (.var .w 9)), (.w, (.var .w 1)), (.x, (.var .x 4)), (.x, (.var .x 6))])
      (.ret (.var .w 9))⟩]

theorem modn.silent_agrees : modn.fn.checkG (modn.silent.map A64Safe.SBlk.strip) = true := by kernel_rfl

theorem modn.silent_refused : A64Safe.marksOk modn.fn modn.silent = false := by kernel_rfl

def modn.other : List A64Safe.SBlk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 2) (.lit 0))
      (.ret (.lit 0))
      (.ite (.cmp .eq .w (.var .w 1) (.lit 0))
         (.ret (.lit 0))
         (.jump 1 [(.w, (.lit 0)), (.w, (.var .w 2)), (.x, (.var .x 0)), (.x, (.var .w 1))]))⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 2) (.lit 4))) <|
    .callP 6 .w (outBase + 4) [(.x, (.var .x 2)), (.x, (.lit 6))] <|
    .bind .x (.val (.bin .sub (.var .x 3) (.lit 1))) <|
    .note 8 (.div .w (.var .w 5)) <|
    .bind .w (.val (.bin .udiv (.var .w 5) (.var .w 1))) <|
    .bind .w (.val (.bin .sub (.var .w 5) (.bin .mul (.var .w 7) (.var .w 1)))) <|
    .bind .w (.val (.bin .add (.var .w 8) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 3) (.lit 1))
      (.jump 1 [(.w, (.var .w 9)), (.w, (.var .w 1)), (.x, (.var .x 4)), (.x, (.var .x 6))])
      (.ret (.var .w 9))⟩]

theorem modn.other_refused : A64Safe.marksOk modn.fn modn.other = false := by kernel_rfl

example {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {x0 : BitVec 32} {x2 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 64} (h : x2.toNat = a2.toNat ∧ 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ 1 ≤ a1.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) (out :
  (0 < 1208925819614629174706176 ∧ (x9.toNat) < 1208925819614629174706176 ∧ True) ∧
  (∀ v4 : BitVec 64, v4 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v5 : BitVec 32, v5.toNat < 4294967296 →
  ∀ v6 : BitVec 64, v6 = (x9 - 1#64) →
  (¬ (x2).toNat = 0) ∧ (∀ v7 : BitVec 32, v7 = (v5 / x2) →
  ∀ v8 : BitVec 32, v8 = (v5 - (v7 * x2)) →
  ∀ v9 : BitVec 32, v9 = (v8 + x0) →
  ((¬ (x9) = (1#64) → ((x2).toNat = a2.toNat ∧ 4 * a1.toNat = ((v4) - a0).toNat + 4 * (v6).toNat ∧ 1 ≤ a1.toNat ∧ ((v4) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) ∧ (True) ∧ (0 < 0 ∨ (0 = 0 ∧ (((v6).toNat) < (x9.toNat) ∨ (((v6).toNat) = (x9.toNat) ∧ False))))) ∧
  (¬ (¬ (x9) = (1#64)) → True)))))) :
  (0 < 1208925819614629174706176 ∧ (x9.toNat) < 1208925819614629174706176 ∧ True) ∧
  (∀ v4 : BitVec 64, v4 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v5 : BitVec 32, v5.toNat < 4294967296 →
  ∀ v6 : BitVec 64, v6 = (x9 - 1#64) →
  (¬ (x2).toNat = 0) ∧ (∀ v7 : BitVec 32, v7 = (v5 / x2) →
  ∀ v8 : BitVec 32, v8 = (v5 - (v7 * x2)) →
  ∀ v9 : BitVec 32, v9 = (v8 + x0) →
  ((¬ (x9) = (1#64) → ((x2).toNat = a2.toNat ∧ 4 * a1.toNat = ((v4) - a0).toNat + 4 * (v6).toNat ∧ 1 ≤ a1.toNat ∧ ((v4) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) ∧ (True) ∧ (0 < 0 ∨ (0 = 0 ∧ (((v6).toNat) < (x9.toNat) ∨ (((v6).toNat) = (x9.toNat) ∧ False))))) ∧
  (¬ (¬ (x9) = (1#64)) → True))))) := by
  obtain ⟨h0, h1, h2, h3, _⟩ := h
  sum_ptr x8 a0
  fail_if_success (clear out; sum_vc; done)
  exact out

example {a0 : BitVec 64} {a1 : BitVec 32} {a2 : BitVec 32} (hb0 : a0.toNat + 4 * a1.toNat < 2 ^ 64) {x0 : BitVec 32} {x2 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 64} (h : x2.toNat = a2.toNat ∧ 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ 1 ≤ a1.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) (out :
  (0 < 1208925819614629174706176 ∧ (x9.toNat) < 1208925819614629174706176 ∧ True) ∧
  (∀ v4 : BitVec 64, v4 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v5 : BitVec 32, v5.toNat < 4294967296 →
  ∀ v6 : BitVec 64, v6 = (x9 - 1#64) →
  (¬ (x2).toNat = 0) ∧ (∀ v7 : BitVec 32, v7 = (v5 / x2) →
  ∀ v8 : BitVec 32, v8 = (v5 - (v7 * x2)) →
  ∀ v9 : BitVec 32, v9 = (v8 + x0) →
  ((¬ (x9) = (1#64) → ((x2).toNat = a2.toNat ∧ 4 * a1.toNat = ((v4) - a0).toNat + 4 * (v6).toNat ∧ 1 ≤ a1.toNat ∧ ((v4) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) ∧ (True) ∧ (0 < 0 ∨ (0 = 0 ∧ (((x9).toNat) < (x9.toNat) ∨ (((x9).toNat) = (x9.toNat) ∧ False))))) ∧
  (¬ (¬ (x9) = (1#64)) → True)))))) :
  (0 < 1208925819614629174706176 ∧ (x9.toNat) < 1208925819614629174706176 ∧ True) ∧
  (∀ v4 : BitVec 64, v4 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ 4 * a1.toNat ∨ False) ∧ (∀ v5 : BitVec 32, v5.toNat < 4294967296 →
  ∀ v6 : BitVec 64, v6 = (x9 - 1#64) →
  (¬ (x2).toNat = 0) ∧ (∀ v7 : BitVec 32, v7 = (v5 / x2) →
  ∀ v8 : BitVec 32, v8 = (v5 - (v7 * x2)) →
  ∀ v9 : BitVec 32, v9 = (v8 + x0) →
  ((¬ (x9) = (1#64) → ((x2).toNat = a2.toNat ∧ 4 * a1.toNat = ((v4) - a0).toNat + 4 * (v6).toNat ∧ 1 ≤ a1.toNat ∧ ((v4) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ 1 ≤ a2.toNat ∧ True) ∧ (True) ∧ (0 < 0 ∨ (0 = 0 ∧ (((x9).toNat) < (x9.toNat) ∨ (((x9).toNat) = (x9.toNat) ∧ False))))) ∧
  (¬ (¬ (x9) = (1#64)) → True))))) := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := h
  sum_ptr x8 a0
  fail_if_success (clear out; sum_vc; done)
  exact out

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

def byte.marked : List A64Safe.SBlk :=
  [⟨[],
    .bind .w (.val (.bin .and (.var .w 1) (.lit 7))) <|
    .store 3 .x 16 (.lit 8) (.lit 0) <|
    .storeN 4 false 16 (.bin .add (.lit 8) (.var .w 2)) (.var .w 0) <|
    .loadN 5 false 16 (.bin .add (.lit 8) (.var .w 2)) <|
    .ret (.var .w 3)⟩]

theorem byte.agrees : byte.fn.checkG (byte.marked.map A64Safe.SBlk.strip) = true := by kernel_rfl

theorem byte.marks : A64Safe.marksOk byte.fn byte.marked = true := by kernel_rfl

def byte.bufs (a0 : BitVec 32) (a1 : BitVec 32) : A64Safe.Bufs := []

def byte.inv (a0 : BitVec 32) (a1 : BitVec 32) : Nat → List Val → Prop
  | 0, [.w y0, .w y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | _, _ => False

def byte.spans (a0 : BitVec 32) (a1 : BitVec 32) : Nat → List Val → A64Safe.Spans
  | _, _ => []

def byte.rank (a0 : BitVec 32) (a1 : BitVec 32) : Nat → List Val → List Nat
  | 0, [.w y0, .w y1] => []
  | _, _ => []

def byte.plan (a0 : BitVec 32) (a1 : BitVec 32) : A64Safe.Plan := ⟨0, byte.inv a0 a1, byte.spans a0 a1, byte.rank a0 a1⟩

theorem byte.vc0 {a0 : BitVec 32} {a1 : BitVec 32} {y0 : BitVec 32} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (True) ∧
  (∀ v2 : BitVec 32, v2 = (y1 &&& 7#32) →
  (8#64).toNat + 8 ≤ 16 ∧
  ((8#64 + v2.setWidth 64).toNat + 1 ≤ 16 ∧
  ((8#64 + v2.setWidth 64).toNat + 1 ≤ 18446744073709551616 ∧ (∀ x : Nat, (8#64 + v2.setWidth 64).toNat ≤ x → x < (8#64 + v2.setWidth 64).toNat + 1 → (((8#64 + v2.setWidth 64).toNat ≤ x ∧ x < (8#64 + v2.setWidth 64).toNat + 1) ∨ (((8#64).toNat ≤ x ∧ x < (8#64).toNat + 8) ∨ False))) ∧
  (∀ v3 : BitVec 32, v3.toNat < 256 → True)))) := by
  obtain ⟨h0, h1, _⟩ := h
  first
  |
    sum_vc
  |
    sum_vo

theorem byte.holds (a0 : BitVec 32) (a1 : BitVec 32) : ∀ h as, (byte.plan a0 a1).I h as → A64Safe.SBlkP (byte.bufs a0 a1) (byte.plan a0 a1) (A64Safe.sblkAt byte.marked h) h as := by
  intro h as hi
  replace hi : byte.inv a0 a1 h as := hi
  unfold byte.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact byte.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hi
  · exact hi.elim

theorem byte.safe (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base byte.fn.u.code callee data) (hd : A64Run.Holds img byte.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32) (a1 : BitVec 32)
    (ha : ArgsAt s [.w a0, .w a1] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) :
    A64Safe.Safe byte.fn byte.marked s ([.w a0, .w a1]) M [] := by
  kernel_exact A64Safe.safe_plain (gs := []) (P := byte.plan a0 a1) (F := []) byte.agrees byte.marks (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd, A64Safe.gmap_none rfl rfl⟩ hp rfl ha hM (byte.holds a0 a1) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) rfl hB (fun _ hp => nomatch hp)

def byte.areas : A64Safe.Asm := ⟨[(4, (8, 16)), (5, (8, 16))], [], []⟩

theorem byte.kept0 {a0 : BitVec 32} {a1 : BitVec 32} {y0 : BitVec 32} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (True) ∧
  (∀ v2 : BitVec 32, v2 = (y1 &&& 7#32) →
  (8#64).toNat + 8 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 16) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 16) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 18446744073709551616 ∧ (∀ x : Nat, (8#64 + v2.setWidth 64).toNat ≤ x → x < (8#64 + v2.setWidth 64).toNat + 1 → ((((8#64 + v2.setWidth 64).toNat ≤ x ∧ x < (8#64 + v2.setWidth 64).toNat + 1) ∨ (((8#64).toNat ≤ x ∧ x < (8#64).toNat + 8) ∨ False)))) ∧
  (∀ v3 : BitVec 32, v3.toNat < 256 → True)))))) := by
  obtain ⟨h0, h1, _⟩ := h
  sum_vc

theorem byte.kept_all (a0 : BitVec 32) (a1 : BitVec 32) : ∀ h as, (byte.plan a0 a1).I h as →
    A64Safe.SBlkP (byte.bufs a0 a1) (byte.plan a0 a1) (A64Safe.sblkAt (byte.marked.map (A64Safe.All.fenced byte.areas)) h) h as := by
  intro h as hi
  replace hi : byte.inv a0 a1 h as := hi
  unfold byte.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact byte.kept0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hi
  · exact hi.elim

theorem byte.kept (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base byte.fn.u.code callee data) (hd : A64Run.Holds img byte.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32) (a1 : BitVec 32)
    (ha : ArgsAt s [.w a0, .w a1] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) :
    A64Safe.Safe byte.fn byte.marked s ([.w a0, .w a1]) M [] ∧ A64Safe.All.Kept byte.fn byte.marked byte.areas ([.w a0, .w a1]) M [] := by
  kernel_exact A64Safe.All.kept_plain (a := byte.areas) (gs := []) (P := byte.plan a0 a1) (F := []) byte.agrees byte.marks (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd, A64Safe.gmap_none rfl rfl⟩ hp rfl ha hM (byte.kept_all a0 a1) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) rfl hB (fun _ hp => nomatch hp)

example {a0 : BitVec 32} {a1 : BitVec 32} {y0 : BitVec 32} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) (out :
  (True) ∧
  (∀ v2 : BitVec 32, v2 = (y1 &&& 7#32) →
  (8#64).toNat + 8 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 12) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 12) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 18446744073709551616 ∧ (∀ x : Nat, (8#64 + v2.setWidth 64).toNat ≤ x → x < (8#64 + v2.setWidth 64).toNat + 1 → ((((8#64 + v2.setWidth 64).toNat ≤ x ∧ x < (8#64 + v2.setWidth 64).toNat + 1) ∨ (((8#64).toNat ≤ x ∧ x < (8#64).toNat + 8) ∨ False)))) ∧
  (∀ v3 : BitVec 32, v3.toNat < 256 → True))))))) :
  (True) ∧
  (∀ v2 : BitVec 32, v2 = (y1 &&& 7#32) →
  (8#64).toNat + 8 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 12) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 16 ∧
  ((8 ≤ (8#64 + v2.setWidth 64).toNat ∧ (8#64 + v2.setWidth 64).toNat < 12) ∧ ((8#64 + v2.setWidth 64).toNat + 1 ≤ 18446744073709551616 ∧ (∀ x : Nat, (8#64 + v2.setWidth 64).toNat ≤ x → x < (8#64 + v2.setWidth 64).toNat + 1 → ((((8#64 + v2.setWidth 64).toNat ≤ x ∧ x < (8#64 + v2.setWidth 64).toNat + 1) ∨ (((8#64).toNat ≤ x ∧ x < (8#64).toNat + 8) ∨ False)))) ∧
  (∀ v3 : BitVec 32, v3.toNat < 256 → True)))))) := by
  obtain ⟨h0, h1, _⟩ := h
  fail_if_success (clear out; sum_vc; done)
  exact out

theorem byte.leaves : ¬ QP [] ⟨0, fun _ _ => True, fun _ _ => [], fun _ _ => []⟩ [] [] (A64Safe.All.fenceQ ⟨[(4, (8, 12))], [], []⟩ (.storeN 4 false 16 (.bin .add (.lit 8) (.var .w 0)) (.lit 0) (.ret (.lit 0)))) 1 (envOf [.w 4#32]) [] [] :=
  fun h => absurd h.1.2 (by decide)

theorem byte.stays : QP [] ⟨0, fun _ _ => True, fun _ _ => [], fun _ _ => []⟩ [] [] (A64Safe.All.fenceQ ⟨[(4, (8, 12))], [], []⟩ (.storeN 4 false 16 (.bin .add (.lit 8) (.var .w 0)) (.lit 0) (.ret (.lit 0)))) 1 (envOf [.w 3#32]) [] [] :=
  ⟨⟨by decide, by decide⟩, by decide, trivial⟩

theorem trap.here (B : Bufs) (P : A64Safe.Plan) (now : List Nat) (C : List Cell) (pc : Nat) (k : Q) (n : Nat) (ρ : Env) (F : Fields) (W : Spans) :
    QP B P now C (.callP pc .x outBase [(.w, .lit 0), (.x, .lit pc)] k) n ρ F W = False := by kernel_rfl

theorem trap.shut {y0 : BitVec 32} : ∀ v1 : BitVec 32, v1 = (y0 &&& 31#32) → ((31 < v1.toNat → False) ∧ (¬ 31 < v1.toNat → v1.toNat < 32)) := by
  sum_vc

example {y0 : BitVec 32} (out : ∀ v1 : BitVec 32, v1 = (y0 &&& 63#32) → ((31 < v1.toNat → False) ∧ (¬ 31 < v1.toNat → v1.toNat < 32))) :
    ∀ v1 : BitVec 32, v1 = (y0 &&& 63#32) → ((31 < v1.toNat → False) ∧ (¬ 31 < v1.toNat → v1.toNat < 32)) := by
  fail_if_success (clear out; sum_vc; done)
  exact out

theorem turn.falls {x0 : BitVec 32} : ∀ v1 : BitVec 32, v1 = (A64Run.sdiv x0 10#32) → (¬ v1 = 0#32 →
    (0 < 0 ∨ (0 = 0 ∧ ((min (v1.toNat) (4294967296 - (v1.toNat))) < (min (x0.toNat) (4294967296 - (x0.toNat))) ∨ False)))) := by
  sum_vc

example {x0 : BitVec 32} (out : ∀ v1 : BitVec 32, v1 = (A64Run.sdiv x0 10#32) → ∀ v2 : BitVec 32, (9 < x0.toNat → v2 = v1) → (¬ 9 < x0.toNat → v2 = x0) → (¬ v2 = 0#32 →
    (0 < 0 ∨ (0 = 0 ∧ ((min (v2.toNat) (4294967296 - (v2.toNat))) < (min (x0.toNat) (4294967296 - (x0.toNat))) ∨ False))))) :
    ∀ v1 : BitVec 32, v1 = (A64Run.sdiv x0 10#32) → ∀ v2 : BitVec 32, (9 < x0.toNat → v2 = v1) → (¬ 9 < x0.toNat → v2 = x0) → (¬ v2 = 0#32 →
    (0 < 0 ∨ (0 = 0 ∧ ((min (v2.toNat) (4294967296 - (v2.toNat))) < (min (x0.toNat) (4294967296 - (x0.toNat))) ∨ False)))) := by
  fail_if_success (clear out; sum_vc; done)
  exact out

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

def copy.marked : List A64Safe.SBlk :=
  [⟨[],
    .jump 1 [(.x, (.var .x 0)), (.x, (.var .x 1))]⟩,
   ⟨[
      .move (.deal 3 0 A64Run.Known.memcpy 0 [(.val .x (.var .x 0)), (.val .x (.var .x 1)), (.val .x (.lit 8))])],
    .ret (.lit 0)⟩]

theorem copy.agrees : copy.fn.checkG (copy.marked.map A64Safe.SBlk.strip) = true := by kernel_rfl

theorem copy.marks : A64Safe.marksOk copy.fn copy.marked = true := by kernel_rfl

def copy.bufs (a0 : BitVec 64) (a1 : BitVec 64) : A64Safe.Bufs := [(a0, 8), (a1, 8)]

def copy.inv (a0 : BitVec 64) (a1 : BitVec 64) : Nat → List Val → Prop
  | 0, [.x y0, .x y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | 1, [.x x0, .x x1] => (x0 - a0).toNat = 0 ∧ (x1 - a1).toNat = 0 ∧ True
  | _, _ => False

def copy.spans (a0 : BitVec 64) (a1 : BitVec 64) : Nat → List Val → A64Safe.Spans
  | _, _ => []

def copy.rank (a0 : BitVec 64) (a1 : BitVec 64) : Nat → List Val → List Nat
  | 0, [.x y0, .x y1] => [1]
  | 1, [.x x0, .x x1] => [0]
  | _, _ => []

def copy.plan (a0 : BitVec 64) (a1 : BitVec 64) : A64Safe.Plan := ⟨1, copy.inv a0 a1, copy.spans a0 a1, copy.rank a0 a1⟩

theorem copy.vc0 {a0 : BitVec 64} {a1 : BitVec 64} (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) {y0 : BitVec 64} {y1 : BitVec 64} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (1 < 1208925819614629174706176 ∧ True) ∧
  ((((y0) - a0).toNat = 0 ∧ ((y1) - a1).toNat = 0 ∧ True) ∧ (True) ∧ (0 < 1 ∨ (0 = 1 ∧ False))) := by
  obtain ⟨h0, h1, _⟩ := h
  first
  |
    sum_vc
  |
    sum_vo

theorem copy.vc1 {a0 : BitVec 64} {a1 : BitVec 64} (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) {x0 : BitVec 64} {x1 : BitVec 64} (h : (x0 - a0).toNat = 0 ∧ (x1 - a1).toNat = 0 ∧ True) :
  (0 < 1208925819614629174706176 ∧ True) ∧
  ((((0 < (8#64).toNat → (((x0) - a0).toNat + (8#64).toNat ≤ 8 ∨ (((x0) - a1).toNat + (8#64).toNat ≤ 8 ∨ False))) ∧ (0 < (8#64).toNat → (((x1) - a0).toNat + (8#64).toNat ≤ 8 ∨ (((x1) - a1).toNat + (8#64).toNat ≤ 8 ∨ False))) ∧ True) ∧ ((0 < (8#64).toNat → (0 < (8#64).toNat → ((8#64).toNat ≤ ((x0) - (x1)).toNat ∧ (8#64).toNat ≤ ((x1) - (x0)).toNat))) ∧ True) ∧ True ∧ (True) ∧
  (∀ v2 v3 : BitVec 64, v2 = (x0) → True))) := by
  obtain ⟨h0, h1, _⟩ := h
  first
  |
    out_same h0
    out_same h1
    sum_vc
  |
    out_same h0
    out_same h1
    sum_vo

theorem copy.holds (a0 : BitVec 64) (a1 : BitVec 64) (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) : ∀ h as, (copy.plan a0 a1).I h as → A64Safe.SBlkP (copy.bufs a0 a1) (copy.plan a0 a1) (A64Safe.sblkAt copy.marked h) h as := by
  intro h as hi
  replace hi : copy.inv a0 a1 h as := hi
  unfold copy.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact copy.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hb1 hap0_1 hi
  · rename_i x0 x1
    kernel_exact copy.vc1 (a0 := a0) (a1 := a1) (x0 := x0) (x1 := x1) hb0 hb1 hap0_1 hi
  · exact hi.elim

theorem copy.safe (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base copy.fn.u.code callee data) (hd : A64Run.Holds img copy.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 64) (a1 : BitVec 64)
    (ha : ArgsAt s [.x a0, .x a1] []) (hb0 : a0.toNat + 8 < 2 ^ 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hap0_1 : 0 < 8 → 0 < 8 → 8 ≤ (a1 - a0).toNat ∧ 8 ≤ (a0 - a1).toNat) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([(a0, 8), (a1, 8)] : A64Safe.Bufs) M) (hs : Strange img base callee copy.fn M s) :
    ∃ ans, (dry (copy.marked.map A64Safe.SBlk.strip) = true → ans = []) ∧ Heard copy.fn.u base s ans ∧ A64Safe.Safe copy.fn copy.marked s ([.x a0, .x a1]) M ans := by
  kernel_exact A64Safe.safe_ask (gs := []) (P := copy.plan a0 a1) (F := []) copy.agrees copy.marks (by kernel_rfl) ⟨data, hl, hd, A64Safe.gmap_none rfl rfl⟩ hp rfl ha hM (copy.holds a0 a1 hb0 hb1 hap0_1) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) rfl hB (fun _ hp => nomatch hp) hs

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

def stop.marked : List A64Safe.SBlk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 0) (.lit 0))
      (.jump 1 [])
      (.ret (.var .w 0))⟩,
   ⟨[
      .move (.deal 5 0 A64Run.Known.abort 0 [])],
    .ret (.lit 0)⟩]

theorem stop.agrees : stop.fn.checkG (stop.marked.map A64Safe.SBlk.strip) = true := by kernel_rfl

theorem stop.marks : A64Safe.marksOk stop.fn stop.marked = true := by kernel_rfl

def stop.bufs (a0 : BitVec 32) : A64Safe.Bufs := []

def stop.inv (a0 : BitVec 32) : Nat → List Val → Prop
  | 0, [.w y0] => y0 = a0 ∧ True
  | 1, [] => True
  | _, _ => False

def stop.spans (a0 : BitVec 32) : Nat → List Val → A64Safe.Spans
  | _, _ => []

def stop.rank (a0 : BitVec 32) : Nat → List Val → List Nat
  | 0, [.w y0] => [1]
  | 1, [] => [0]
  | _, _ => []

def stop.plan (a0 : BitVec 32) : A64Safe.Plan := ⟨1, stop.inv a0, stop.spans a0, stop.rank a0⟩

theorem stop.vc0 {a0 : BitVec 32} {y0 : BitVec 32} (h : y0 = a0 ∧ True) :
  (1 < 1208925819614629174706176 ∧ True) ∧
  ((((y0) = (0#32) → (True) ∧ (True) ∧ (0 < 1 ∨ (0 = 1 ∧ False))) ∧
  (¬ ((y0) = (0#32)) → True))) := by
  obtain ⟨h0, _⟩ := h
  first
  |
    sum_vc
  |
    sum_vo

theorem stop.vc1 {a0 : BitVec 32} (h : True) :
  (0 < 1208925819614629174706176 ∧ True) ∧
  (((True) ∧ (True) ∧ True ∧ (True) ∧
  (True))) := by
  obtain ⟨_⟩ := h
  first
  |
    sum_vc
  |
    sum_vo

theorem stop.holds (a0 : BitVec 32) : ∀ h as, (stop.plan a0).I h as → A64Safe.SBlkP (stop.bufs a0) (stop.plan a0) (A64Safe.sblkAt stop.marked h) h as := by
  intro h as hi
  replace hi : stop.inv a0 h as := hi
  unfold stop.inv at hi
  split at hi
  · rename_i y0
    kernel_exact stop.vc0 (a0 := a0) (y0 := y0) hi
  · kernel_exact stop.vc1 (a0 := a0) hi
  · exact hi.elim

theorem stop.safe (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base stop.fn.u.code callee data) (hd : A64Run.Holds img stop.fn.u.data data) (s : State) (hp : Pre img base 16 s) (a0 : BitVec 32)
    (ha : ArgsAt s [.w a0] []) (M : Mem) (hM : Lends img 16 s M)
    (hB : A64Safe.Covers ([] : A64Safe.Bufs) M) (hs : Strange img base callee stop.fn M s) :
    ∃ ans, (dry (stop.marked.map A64Safe.SBlk.strip) = true → ans = []) ∧ Heard stop.fn.u base s ans ∧ A64Safe.SafeOr stop.fn stop.marked s ([.w a0]) M ans := by
  kernel_exact A64Safe.safe_or (gs := []) (P := stop.plan a0) (F := []) stop.agrees stop.marks (by kernel_rfl) ⟨data, hl, hd, A64Safe.gmap_none rfl rfl⟩ hp rfl ha hM (stop.holds a0) (show a0 = a0 ∧ True from ⟨rfl, True.intro⟩) rfl hB (fun _ hp => nomatch hp) hs

def flat : A64Safe.Plan := ⟨0, fun _ _ => True, fun _ _ => [], fun _ _ => []⟩

theorem byte.past : ¬ QP [] flat [] [] (.storeN 4 false 16 (.bin .add (.lit 8) (.var .w 0)) (.lit 0) (.ret (.lit 0))) 1 (envOf [.w 8#32]) [] [] :=
  fun h => absurd h.1 (by decide)

theorem byte.fits : QP [] flat [] [] (.storeN 4 false 16 (.bin .add (.lit 8) (.var .w 0)) (.lit 0) (.ret (.lit 0))) 1 (envOf [.w 7#32]) [] [] :=
  ⟨by decide, trivial⟩

theorem byte.half : ¬ QP [] flat [] [] (.loadN 5 true 16 (.lit 8) (.ret (.lit 0))) 0 (envOf []) [] [(8, 9)] := by
  intro h
  rcases h.2.1 9 (by decide) (by decide) with h | h
  · exact absurd h.2 (by decide)
  · exact h

theorem byte.wide (P : Nat → Prop) : QP [] ⟨0, fun _ as => P (as.map cellNum).sum, fun _ _ => [], fun _ _ => []⟩ [0] [] (.loadN 5 false 16 (.lit 8) (.jump 1 [(.w, .var .w 0)])) 0 (envOf []) [] [(8, 9)] →
    ∀ v : BitVec 32, v.toNat < 256 → P (v.toNat + 0) := fun h v hv => (h.2.2 v hv).1

theorem call.own (K : List Cell → Nat → Env → Prop) (ρ : Env) :
    BeatsP [(0#64, 8)] K [] [.move (.deal 3 0 A64Run.Known.memcpy 0 [.own 0 (.lit 0), .val .x (.lit 0), .val .x (.lit 8)])] 0 ρ = False := rfl

theorem call.gone (K : List Cell → Nat → Env → Prop) (ρ : Env) :
    BeatsP [] K [] [.move (.deal 3 0 { gone := true } 0 [])] 0 ρ ∧ backs [⟨[.move (.deal 3 0 { gone := true } 0 [])], .ret (.lit 0)⟩] = false :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, rfl⟩

theorem call.before (K : List Cell → Nat → Env → Prop) (ρ : Env) : ¬ BeatsP [] K [] [.note 2 (.div .w (.lit 0)), .move (.deal 3 0 { gone := true } 0 [])] 0 ρ :=
  fun h => h.1 rfl

theorem call.null (K : List Cell → Nat → Env → Prop) : ¬ BeatsP [] K [] [.move (.live 3 (.var .x 0))] 1 (envOf [.x 0#64]) := fun h => h.1 rfl

theorem call.any : ¬ BeatsP [] (fun _ _ ρ => (ρ 0).at64 = 0#64) [] [.move (.free (k := false))] 0 (envOf []) :=
  fun h => absurd (show (1#64 : BitVec 64) = 0#64 from h 1#64) (by decide)

def twice : List Beat := [.move (.load 1 ⟨.w, false, .w⟩ (.var .x 0)), .move (.load 2 ⟨.w, false, .w⟩ (.var .x 0))]

def stored : List Beat := [.move (.load 1 ⟨.w, false, .w⟩ (.var .x 0)), .move (.store 2 .w (.var .x 0) .w (.lit 7)), .move (.load 3 ⟨.w, false, .w⟩ (.var .x 0))]

def same (ρ : Env) : Prop := (ρ 1).wd = .w ∧ cellNum (ρ 1) = cellNum (ρ 2)

theorem twice.same (a0 : BitVec 64) (h : a0.toNat + 4 < 2 ^ 64) : BeatsP [(a0, 4)] (fun _ _ ρ => same ρ) [] twice 1 (envOf [.x a0]) := by
  show ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ v : BitVec 32, v.toNat < 4294967296 →
    ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ w : BitVec 32, w.toNat < 4294967296 → (a0 = a0 → v.toNat = w.toNat) → (Width.w = Width.w ∧ v.toNat = w.toNat)))
  refine ⟨.inl (by bv_omega), fun v _ => ⟨.inl (by bv_omega), fun w _ e => ⟨rfl, e rfl⟩⟩⟩

example (a0 : BitVec 64) (k : ∀ v w : BitVec 32, v.toNat = w.toNat) : True := by
  fail_if_success
    have : BeatsP [(a0, 4)] (fun _ _ ρ => same ρ) [] stored 1 (envOf [.x a0]) = (((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ v : BitVec 32, v.toNat < 4294967296 →
      ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ w : BitVec 32, w.toNat < 4294967296 → (a0 = a0 → v.toNat = w.toNat) → (Width.w = Width.w ∧ v.toNat = w.toNat)))) := rfl
  exact trivial

example (a0 : BitVec 64) : BeatsP [(a0, 4)] (fun _ _ ρ => same ρ) [] stored 1 (envOf [.x a0]) = (((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ v : BitVec 32, v.toNat < 4294967296 →
    ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ ((a0 - a0).toNat + 4 ≤ 4 ∨ False) ∧ (∀ w : BitVec 32, w.toNat < 4294967296 → (Width.w = Width.w ∧ v.toNat = w.toNat)))) := rfl

theorem fits.place : (Cell.mk .w ⟨.w, false, .w⟩ (.var .x 0) 0 0).fits .w ⟨.w, false, .w⟩ (.var .x 1) = false := by kernel_rfl

theorem fits.size : (Cell.mk .w ⟨.w, false, .w⟩ (.var .x 0) 0 0).fits .w ⟨.h, false, .w⟩ (.var .x 0) = false := by kernel_rfl

theorem fits.sign : (Cell.mk .w ⟨.h, false, .w⟩ (.var .x 0) 0 0).fits .w ⟨.h, true, .w⟩ (.var .x 0) = false := by kernel_rfl

end A64Safe.SumTest

#print axioms A64Safe.SumTest.modn.safe
#print axioms A64Safe.SumTest.twice.same
#print axioms A64Safe.SumTest.byte.safe
#print axioms A64Safe.SumTest.byte.kept
#print axioms A64Safe.SumTest.copy.safe
#print axioms A64Safe.SumTest.stop.safe
