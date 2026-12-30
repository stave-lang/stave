import A64Safe.ConstVc
import A64Safe.OutRow

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.ConstTest

def table : List (BitVec 8) := [0, 3, 5, 7]
def wrong : List (BitVec 8) := [0, 3, 5, 8]

def sig : Sig := ⟨[.w, .x], .w, 0, calleeSaved, false, [], false⟩

def fn : OFn where
  js := [0, 2]
  room := 0
  globs := [4]
  gmap := [(0, 0, 0)]
  u := {
    code := [.word 0x71000c1f#32, .word 0x540000c8#32, .page 2 0, .addLo 2 2 0, .word 0x38604842#32, .word 0x38624820#32, .word 0xd65f03c0#32,
      .word 0x52800000#32, .word 0xd65f03c0#32]
    sig := sig
    lo := 0
    size := 0
    heads := [⟨0, [.w, .x], entrySt sig⟩, ⟨2, [.x, .w, .x], ⟨3, [(0, .low (.var .w 1)), (1, .full (.var .x 2))], .junk, 0, []⟩⟩]
    callees := [] }

def blocks : List Blk :=
  [⟨[],
    .ite (.cmp .ult .w (.lit 3) (.var .w 0))
      (.ret (.lit 0))
      (.jump 1 [(.x, (.var .x 2)), (.w, (.var .w 0)), (.x, (.var .x 1))])⟩,
   ⟨[],
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 0) (.var .w 1))), (.x, (.lit 4))] <|
    .callP .w (outBase + 0) [(.x, (.bin .add (.var .x 2) (.var .w 3))), (.x, (.lit 5))] <|
    .ret (.var .w 4)⟩]

theorem checked : fn.checkG blocks = true := by kernel_rfl

def bufs (a1 g0 : BitVec 64) : Bufs := [(a1, 8), (g0, 4)]

def consts (bs : List (BitVec 8)) (g0 : BitVec 64) : Consts := [(g0, bs)]

def inv (a0 : BitVec 32) (a1 g0 : BitVec 64) : Nat → List Val → Prop
  | 0, [.w y0, .x y1, .x yg0] => y0 = a0 ∧ y1 = a1 ∧ yg0 = g0 ∧ True
  | 1, [.x pg0, .w x0, .x x1] => (pg0 - g0).toNat = 0 ∧ x0.toNat ≤ 3 ∧ (x1 - a1).toNat = 0 ∧ True
  | _, _ => False

theorem vc0 {a0 : BitVec 32} {a1 g0 : BitVec 64} {y0 : BitVec 32} {y1 yg0 : BitVec 64} (h : y0 = a0 ∧ y1 = a1 ∧ yg0 = g0 ∧ True) :
    (((3#32).toNat < y0.toNat → True) ∧
    (¬ ((3#32).toNat < y0.toNat) → (yg0 - g0).toNat = 0 ∧ y0.toNat ≤ 3 ∧ (y1 - a1).toNat = 0 ∧ True)) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  out_vc

theorem vc1 {a1 g0 : BitVec 64} (hb1 : a1.toNat + 8 < 2 ^ 64) (hg0 : g0.toNat + 4 < 2 ^ 64) {pg0 : BitVec 64} {x0 : BitVec 32} {x1 : BitVec 64}
    (h : (pg0 - g0).toNat = 0 ∧ x0.toNat ≤ 3 ∧ (x1 - a1).toNat = 0 ∧ True) :
    (((pg0 + x0.setWidth 64) - a1).toNat + 1 ≤ 8 ∨ ((pg0 + x0.setWidth 64) - g0).toNat + 1 ≤ 4 ∨ False) ∧ (∀ v3 : BitVec 32, v3.toNat < 256 →
      ((((pg0 + x0.setWidth 64) - g0).toNat + 1 ≤ 4 → ((pg0 + x0.setWidth 64) - g0).toNat % 1 = 0 → 0 ≤ v3.toNat ∧ v3.toNat ≤ 7) ∧ True) →
    (((x1 + v3.setWidth 64) - a1).toNat + 1 ≤ 8 ∨ ((x1 + v3.setWidth 64) - g0).toNat + 1 ≤ 4 ∨ False) ∧ (∀ v4 : BitVec 32, v4.toNat < 256 →
      ((((x1 + v3.setWidth 64) - g0).toNat + 1 ≤ 4 → ((x1 + v3.setWidth 64) - g0).toNat % 1 = 0 → 0 ≤ v4.toNat ∧ v4.toNat ≤ 7) ∧ True) →
    True)) := by
  obtain ⟨h0, h1, h2, _⟩ := h
  out_same h0
  out_same h2
  out_vc

theorem stays (a0 : BitVec 32) (a1 g0 : BitVec 64) (hb1 : a1.toNat + 8 < 2 ^ 64) (hg0 : g0.toNat + 4 < 2 ^ 64) :
    ∀ h as, inv a0 a1 g0 h as → BlkC (bufs a1 g0) (consts table g0) (inv a0 a1 g0) (blockAt blocks h) as := by
  intro h as hi
  unfold inv at hi
  split at hi
  · rename_i y0 y1 yg0
    kernel_exact vc0 (a0 := a0) (a1 := a1) (g0 := g0) (y0 := y0) (y1 := y1) (yg0 := yg0) hi
  · rename_i pg0 x0 x1
    kernel_exact vc1 (a1 := a1) (g0 := g0) (pg0 := pg0) (x0 := x0) (x1 := x1) hb1 hg0 hi
  · exact hi.elim

theorem outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base fn.u.code callee data) (hd : A64Run.Holds img fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 32) (a1 g0 : BitVec 64)
    (ha : ArgsAt s [.w a0, .x a1] []) (hb1 : a1.toNat + 8 < 2 ^ 64) (hg0 : g0.toNat + 4 < 2 ^ 64) (hgmap : GMapOk fn [g0] data) (M : Mem) (hM : Lends img 0 s M)
    (hB : Covers (bufs a1 g0) M) (hD : ConstsHold (consts table g0) M) (k : Nat) : FineG fn blocks s [.w a0, .x a1] [g0] M k [] := by
  kernel_exact fine_const_g checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd, hgmap⟩ hp rfl ha hM (stays a0 a1 g0 hb1 hg0)
    (show a0 = a0 ∧ a1 = a1 ∧ g0 = g0 ∧ True from ⟨rfl, rfl, rfl, True.intro⟩) hB hD k

theorem wrong_top : constMost (entries wrong ⟨.b, false, .w⟩ .w) = 8 := by kernel_rfl

theorem wrong_no : ¬ ∀ (a1 g0 : BitVec 64) (x0 v3 : BitVec 32), x0.toNat ≤ 3 → ConstIn ⟨.b, false, .w⟩ (w := .w) (g0 + x0.setWidth 64) v3 (consts wrong g0) →
    InBufs 1 (a1 + v3.setWidth 64) [(a1, 8)] := by
  intro h
  have h1 := h 0#64 0#64 3#32 8#32 (by decide) ⟨fun _ _ => by rw [wrong_top]; exact ⟨by decide, by decide⟩, True.intro⟩
  rcases h1 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem without_no : ¬ ∀ (a1 : BitVec 64) (v3 : BitVec 32), v3.toNat < 256 → InBufs 1 (a1 + v3.setWidth 64) [(a1, 8)] := by
  intro h
  rcases h 0#64 200#32 (by decide) with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem store_no (g0 : BitVec 64) : ¬ OffConsts 1 g0 (consts table g0) := by
  intro h
  have h1 : 4 ≤ (g0 - g0).toNat := h.1.1
  rw [BitVec.sub_self] at h1
  exact absurd h1 (by decide)

theorem halves : entries [1, 2, 3, 4] ⟨.h, false, .w⟩ .w = [0x201, 0x403] := by kernel_rfl

def row (bytes : String) : List String :=
  ((OutRow.rowText s!"fn pick w 2 w p1*8 0 71000c1f 540000c8 %page:2:0 %addlo:2:2:0 38604842 38624820 d65f03c0 52800000 d65f03c0 *{bytes} @0:0:0").splitOn "\t").drop 1 |>.take 3

#guard (row "00030507").getD 2 "" != "input"
#guard row "00030508" == ["+0x14", "outside", "input"]

end A64Safe.ConstTest

#print axioms A64Safe.ConstTest.outside
