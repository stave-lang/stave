import A64Safe.NeedSig
import A64Safe.OutHit
import A64Safe.NeedRun

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

open A64 A64Run

def sum4.fn : OFn where
  js := [0, 0]
  room := 0
  u := {
    code := [.word 0x34000121#32, .word 0xaa0003e8#32, .word 0x2a1f03e0#32, .word 0x2a0103e9#32, .word 0xb840450a#32,
    .word 0xf1000529#32, .word 0xb000140#32, .word 0x54ffffa1#32, .word 0xd65f03c0#32, .word 0x2a1f03e0#32,
    .word 0xd65f03c0#32]
    sig := ⟨[.x, .w], .w, 0, [2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
    lo := 0
    size := 0
    heads := [
      ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
      ⟨4, [.w, .x, .x], ⟨3, [(0, .full (.var .w 0)), (1, .junk), (8, .full (.var .x 1)), (9, .full (.var .x 2)), (10, .junk)], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def sum4.blocks : List Blk :=
  [⟨[],
    .ite (.cmp .eq .w (.var .w 1) (.lit 0))
      (.ret (.lit 0))
      (.jump 1 [(.w, (.lit 0)), (.x, (.var .x 0)), (.x, (.var .w 1))])⟩,
   ⟨[],
    .bind .x (.val (.bin .add (.var .x 1) (.lit 4))) <|
    .callP .w (outBase + 4) [(.x, (.var .x 1)), (.x, (.lit 4))] <|
    .bind .x (.val (.bin .sub (.var .x 2) (.lit 1))) <|
    .bind .w (.val (.bin .add (.var .w 4) (.var .w 0))) <|
    .ite (.cmp .ne .x (.var .x 2) (.lit 1))
      (.jump 1 [(.w, (.var .w 6)), (.x, (.var .x 3)), (.x, (.var .x 5))])
      (.ret (.var .w 6))⟩]

theorem sum4.checked : sum4.fn.check sum4.blocks = true := by kernel_rfl

def sum4.contract : A64Safe.Need.Contract :=
  { name := "sum4"
    args := [.x, .w]
    parts := [{ base := .arg 0, rd := (.mul (.lit 4) (.arg 1)), wr := (.lit 0), off := (.lit 0), back := (.lit 0) }]
    apart := []
    cond := .tt
    ret := .any
    basis := .proved "sum4.need" }

def sum4.inv (a0 : BitVec 64) (a1 : BitVec 32) (M : Mem) : Nat → List Val → Prop
  | 0, [.x y0, .w y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | 1, [.w x0, .x x8, .x x9] => 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True
  | _, _ => False

theorem sum4.vc0 {a0 : BitVec 64} {a1 : BitVec 32} (hr0 : a0.toNat + (4 * a1.toNat) < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} {M : Mem} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
  (((y1) = (0#32) → True) ∧
  (¬ ((y1) = (0#32)) → 4 * a1.toNat = ((y0) - a0).toNat + 4 * (y1.setWidth 64).toNat ∧ ((y0) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True)) := by
  obtain ⟨h0, h1, _⟩ := h
  refine ⟨fun hi2 => ?_, fun hi2 => ?_⟩
  ·
    exact True.intro
  ·
    exact ⟨by nd_leaf, by nd_leaf, True.intro⟩

theorem sum4.vc1 {a0 : BitVec 64} {a1 : BitVec 32} (hr0 : a0.toNat + (4 * a1.toNat) < 2 ^ 64) {x0 : BitVec 32} {x8 : BitVec 64} {x9 : BitVec 64} {M : Mem} (h : 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat ∧ (x8 - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) :
  ∀ v3 : BitVec 64, v3 = (x8 + 4#64) →
  (((x8) - a0).toNat + 4 ≤ (4 * a1.toNat) ∨ False) ∧ (∀ v4 : BitVec 32, A64Safe.Need.Got (w := .w) M ⟨.w, false, .w⟩ (x8) v4 →
  ∀ v5 : BitVec 64, v5 = (x9 - 1#64) →
  ∀ v6 : BitVec 32, v6 = (v4 + x0) →
  ((¬ (x9) = (1#64) → 4 * a1.toNat = ((v3) - a0).toNat + 4 * (v5).toNat ∧ ((v3) - a0).toNat + 4 ≤ 4 * a1.toNat ∧ True) ∧
  (¬ (¬ (x9) = (1#64)) → True))) := by
  obtain ⟨h0, h1, _⟩ := h
  obtain ⟨o1, ho1⟩ := A64Safe.off_of x8 a0
  intro v3 hv3
  refine ⟨by exact (Or.inl (by nd_leaf)), ?_⟩
  intro v4 hg4
  have hf4 : v4.toNat < 4294967296 := A64Safe.Need.got_fits hg4 rfl
  intro v5 hv5
  intro v6 hv6
  refine ⟨fun hi2 => ?_, fun hi2 => ?_⟩
  ·
    exact ⟨by nd_leaf, by nd_leaf, True.intro⟩
  ·
    exact True.intro

theorem sum4.stays (a0 : BitVec 64) (a1 : BitVec 32) (hr0 : a0.toNat + (4 * a1.toNat) < 2 ^ 64) : ∀ h as M, sum4.inv a0 a1 M h as → A64Safe.Need.BlkN [(a0, (4 * a1.toNat))] [(a0, 0)] (fun h as M => sum4.inv a0 a1 M h as) (fun _ _ => True) .w (blockAt sum4.blocks h) as M := by
  intro h as M hi
  unfold sum4.inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact sum4.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) (M := M) hr0 hi
  · rename_i x0 x8 x9
    kernel_exact sum4.vc1 (a0 := a0) (a1 := a1) (x0 := x0) (x8 := x8) (x9 := x9) (M := M) hr0 hi
  · exact hi.elim

theorem sum4.model (a0 : BitVec 64) (a1 : BitVec 32) (M : Mem) (p0 : BitVec 64) (z0 : Nat)
    (hH : sum4.contract.HoldsAt ⟨[.x a0, .w a1], [p0], [z0], [], M⟩) (ans : List Answer) (k : Nat) :
    A64Safe.Need.Model sum4.contract sum4.fn sum4.blocks ⟨[.x a0, .w a1], [p0], [z0], [], M⟩ ans k := by
  have b0 : a0 = p0 := by kernel_exact (hH.1.1.1).symm
  subst b0
  have r0 := hH.1.1.2.1
  have t0 := hH.1.1.2.2.1
  have m0 := hH.1.1.2.2.2
  have hA := hH.2.1
  have hC := hH.2.2.1
  kernel_exact A64Safe.Need.model_of (c := sum4.contract) (o := sum4.fn) (bs := sum4.blocks) (x := ⟨[.x a0, .w a1], [a0], [z0], [], M⟩)
    (I := fun h' as' M' => sum4.inv a0 a1 M' h' as')
    (by kernel_exact sum4.stays a0 a1 (by kernel_exact (r0.1)))
    (show sum4.inv a0 a1 M 0 _ from ⟨rfl, rfl, True.intro⟩) (by kernel_exact hH) ans k

theorem sum4.need (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base sum4.fn.u.code callee data) (hd : Holds img sum4.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1] []) (M : Mem) (hM : Lends img 0 s M)
    (hN : sum4.contract.Holds [.x a0, .w a1] [] M) (k : Nat) :
    A64Safe.Fine sum4.fn sum4.blocks s [.x a0, .w a1] M k [] ∧ A64Safe.Need.Meets sum4.contract sum4.fn sum4.blocks [.x a0, .w a1] [] M k := by
  obtain ⟨p0, z0, hH⟩ := hN
  kernel_exact A64Safe.Need.need_plain (c := sum4.contract) (ps := [p0]) (zs := [z0])
    sum4.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM
    (sum4.model a0 a1 M p0 z0 (by kernel_exact hH)) (by kernel_exact hH) k

#print axioms sum4.need

theorem sum4.tight :
    outer sum4.fn.u.sig.ret noCalls sum4.blocks 16 0 [.x 0x700000c6f0#64, .w 8#32] noMem (A64Safe.Need.lent [(0x700000c6f0, [1, 1, 1, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1])]) [] = .error (.outside 4) := by kernel_rfl

#print axioms sum4.tight

def sum4.signed : A64Safe.Need.Contract := sum4.contract.wide [some (.mul (.lit 4) (.arg 1))]

theorem sum4.size (a0 : BitVec 64) (a1 : BitVec 32) :
    (0 = 0 ∧ 0 + (4 * a1.toNat) ≤ (4 * a1.toNat) ∧ 0 + 0 ≤ (4 * a1.toNat)) ∧ True :=
  ⟨⟨by nd_leaf, by nd_leaf, by nd_leaf⟩, True.intro⟩

theorem sum4.agrees (a0 : BitVec 64) (a1 : BitVec 32) (M : Mem) (p0 : BitVec 64) (z0 : Nat)
    (hH : sum4.signed.HoldsAt ⟨[.x a0, .w a1], [p0], [z0], [], M⟩) : sum4.contract.HoldsAt ⟨[.x a0, .w a1], [p0], [z0], [], M⟩ := by
  have b0 : a0 = p0 := by kernel_exact (hH.1.1.1).symm
  subst b0
  exact A64Safe.Need.holds_of_wide (c := sum4.contract) (sg := [some (.mul (.lit 4) (.arg 1))])
    (by kernel_exact sum4.size a0 a1) hH

theorem sum4.rooted (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base sum4.fn.u.code callee data) (hd : Holds img sum4.fn.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1] []) (M : Mem) (hM : Lends img 0 s M)
    (hN : sum4.signed.Holds [.x a0, .w a1] [] M) (k : Nat) :
    A64Safe.Fine sum4.fn sum4.blocks s [.x a0, .w a1] M k [] ∧ A64Safe.Need.Meets sum4.contract sum4.fn sum4.blocks [.x a0, .w a1] [] M k := by
  obtain ⟨p0, z0, hH⟩ := hN
  exact sum4.need img base callee data hl hd s hp a0 a1 ha M hM (Exists.intro p0 (Exists.intro z0 (sum4.agrees a0 a1 M p0 z0 (by kernel_exact hH)))) k

#print axioms sum4.rooted

theorem lent_covers (b : Nat) (l : List Nat) (n : Nat) (h : n ≤ l.length) :
    A64Safe.Covers [(BitVec.ofNat 64 b, n)] (A64Safe.Need.lent [(b, l)]) := by
  intro p hp y hy
  cases List.mem_singleton.mp hp
  have hi : (y - BitVec.ofNat 64 b).toNat < l.length := Nat.lt_of_lt_of_le hy h
  unfold A64Safe.Need.lent
  rw [List.getElem?_eq_getElem hi]
  rfl

def sum4.short : A64Safe.Need.Contract :=
  { sum4.contract with parts := [{ base := .arg 0, rd := .sub (.mul (.lit 4) (.arg 1)) (.lit 1) }] }

def sum4.bytes : List Nat := [1, 1, 1, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1]

theorem sum4.short_wrong : ∃ (as : List Val) (M : Mem), sum4.short.Holds as [] M ∧
    ∃ n pc, outer sum4.fn.u.sig.ret noCalls sum4.blocks n 0 as noMem M [] = .error (.outside pc) := by
  refine ⟨[.x 0x700000c6f0#64, .w 8#32], A64Safe.Need.lent [(0x700000c6f0, sum4.bytes)], ?_, 16, 4, sum4.tight⟩
  refine Exists.intro 0x700000c6f0#64 (Exists.intro 0 ⟨⟨⟨rfl, ⟨by decide, by decide⟩, True.intro, ?_, ?_⟩, True.intro⟩, True.intro, True.intro, fun _ => by decide, True.intro⟩)
  · exact lent_covers 0x700000c6f0 sum4.bytes _ (by decide)
  · exact lent_covers 0x700000c6f0 sum4.bytes _ (by decide)

#print axioms sum4.short_wrong

example {a0 x8 x9 : BitVec 64} {a1 : BitVec 32} (h0 : 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat)
    (h1 : (x8 - a0).toNat + 4 ≤ 4 * a1.toNat) : True := by
  fail_if_success (have : (x8 - a0).toNat + 4 ≤ 4 * a1.toNat - 1 := by nd_leaf)
  have : (x8 - a0).toNat + 4 ≤ 4 * a1.toNat := by nd_leaf
  trivial

example {a0 x8 x9 v3 v5 : BitVec 64} {a1 : BitVec 32} (hr0 : a0.toNat + (4 * a1.toNat) < 2 ^ 64) (h0 : 4 * a1.toNat = (x8 - a0).toNat + 4 * x9.toNat)
    (h1 : (x8 - a0).toNat + 4 ≤ 4 * a1.toNat) (h3 : v3 = x8 + 4#64) (h5 : v5 = x9 - 1#64) (hi : ¬ x9 = 1#64) : True := by
  obtain ⟨o1, ho1⟩ := A64Safe.off_of x8 a0
  fail_if_success (have : 4 * a1.toNat = (v3 - a0).toNat + 8 * v5.toNat := by nd_leaf)
  fail_if_success (have : (v3 - a0).toNat + 8 ≤ 4 * a1.toNat := by nd_leaf)
  have : 4 * a1.toNat = (v3 - a0).toNat + 4 * v5.toNat := by nd_leaf
  trivial

example (a1 a2 : BitVec 32) : True := by
  fail_if_success (have : 0 + (4 * a1.toNat) ≤ 4 * (a1.toNat - 1) := by nd_leaf)
  fail_if_success (have : 0 + (4 * a1.toNat) ≤ 4 * a2.toNat := by nd_leaf)
  trivial

theorem sum4.all_bytes :
    (match outer sum4.fn.u.sig.ret noCalls sum4.blocks 16 0 [.x 0x700000c6f0#64, .w 8#32] noMem (A64Safe.Need.lent [(0x700000c6f0, sum4.bytes ++ [0])]) [] with
      | .error _ => false
      | .ok _ => true) = true := by kernel_rfl

#print axioms sum4.all_bytes

example (v a : BitVec 32) (h : v = a &&& 7#32) : True := by
  fail_if_success (have := A64Safe.Need.and_mask 2 h (by decide))
  have := A64Safe.Need.and_mask 3 h (by decide)
  trivial

example (a0 p0 : BitVec 64) (a1 : BitVec 32) (z0 : Nat) (M : Mem)
    (hH : (sum4.contract.wide [some (.mul (.lit 4) (.sub (.arg 1) (.lit 1)))]).HoldsAt ⟨[.x a0, .w a1], [p0], [z0], [], M⟩) : True := by
  fail_if_success
    (have : sum4.contract.HoldsAt ⟨[.x a0, .w a1], [p0], [z0], [], M⟩ :=
      A64Safe.Need.holds_of_wide (c := sum4.contract) (sg := [some (.mul (.lit 4) (.sub (.arg 1) (.lit 1)))]) (by exact sum4.size a0 a1) hH)
  trivial

theorem sum4.no_null (M : Mem) (a1 : BitVec 32) (z0 : Nat) (h : a1 ≠ 0#32) : ¬ sum4.contract.HoldsAt ⟨[.x 0#64, .w a1], [0#64], [z0], [], M⟩ :=
  fun hH => A64Safe.Need.not_null hH (k := 0) (by decide) (fun g e => by cases e)
    (Or.inl (show 0 < 4 * a1.toNat by have : a1.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e); omega)) rfl

#print axioms sum4.no_null

example : sum4.contract.HoldsAt ⟨[.x 0#64, .w 0#32], [0#64], [0], [], noMem⟩ :=
  ⟨⟨⟨rfl, ⟨by decide, by decide⟩, True.intro, fun b hb y hy => by cases List.mem_singleton.mp hb; exact absurd hy (Nat.not_lt_zero _),
    fun b hb y hy => by cases List.mem_singleton.mp hb; exact absurd hy (Nat.not_lt_zero _)⟩, True.intro⟩, True.intro, True.intro,
    fun h => absurd h (by decide), True.intro⟩

example (a0 : BitVec 64) (a1 : BitVec 32) (e : Nat) (h0 : a0.toNat = 0 → e = 0) (h1 : ¬ a0.toNat = 0 → e = 4 * a1.toNat) : True := by
  fail_if_success (have : 0 + (4 * a1.toNat) ≤ e := by nd_leaf)
  have : ¬ a0.toNat = 0 → 0 + (4 * a1.toNat) ≤ e := fun h => by nd_leaf
  trivial

open A64Safe.Need in
#guard whosOf "f @ 0=l4\ng 0=l4\nh @a_ok,b.c 0=l4\ni @a_ok,*" = [("f", .by_ []), ("g", .lost), ("h", .by_ ["a_ok", "b.c"]), ("i", .taken)]

open A64Safe.Need in
#guard (signsOf "f @a_ok 0=l4").map (fun q => (q.1, q.2.length)) = [("f", 1)]

open A64Safe.Need in
def sum4.told : Answer1 := { verdict := "proved", thm := "sum4.rooted", roots := "agrees", need := "p0" }

open A64Safe.Need in
def sum4.fair (w : Who) : Bool := (safeRow "sum4" w sum4.told).splitOn "\tproved\t" |>.length |> (· == 2)

open A64Safe.Need in
#guard sum4.fair (.by_ []) && !sum4.fair .lost && !sum4.fair .taken && !sum4.fair (.by_ ["use"]) && !sum4.fair (Who.join (.by_ []) ["use"]) && !sum4.fair (Who.join .lost [])

open A64Safe.Need in
#guard ((safeRow "sum4" (.by_ []) sum4.told).splitOn "[assume need:sum4]").length = 2 && ((safeRow "sum4" .taken sum4.told).splitOn "[assume").length = 1 &&
  ((rowOf "sum4" .lost sum4.told).splitOn "agrees").length = 1

open A64Safe.Need in
#guard globText [{ base := .arg 0, rd := .lit 4 }, { base := .glob 0, rd := .lit 32, wr := .lit 32 }] = ["p1=g0: 32 bytes of the object that may be read and written"]

open A64Safe.OutRow A64Safe.Need in
#guard (reqOf "fn f w 0 0 d65f03c0 $16 #0:0:0 ^0:4:0:40:1").any (fun r => (globNote r).contains "globals:section globals]") && (reqOf "fn f w 0 0 d65f03c0").any (fun r => globNote r = "")

open A64Safe.Need in
#guard (signsOf "f 0=*,l4,a1 1?=c8.4 0~8 0^1").length = 1

open A64Safe.Need in
#guard (tmOf default 0 0 9 ["*", "l4", "a1"]).isSome && (tmOf default 0 0 9 ["*", "l4"]).isNone && (tmOf default 0 0 9 ["q1"]).isNone && (tmOf default 0 0 9 ["c8.4"]).isNone && (tmOf default 0 0 9 ["z"]).isNone

#print axioms A64Safe.Need.stays_need
#print axioms A64Safe.Need.model_of
#print axioms A64Safe.Need.need_plain
#print axioms A64Safe.Need.need_globs
#print axioms A64Safe.Need.not_null
#print axioms A64Safe.Need.real_low
#print axioms A64Safe.Need.holds_of_wide
