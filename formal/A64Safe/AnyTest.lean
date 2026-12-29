import A64Safe.OutEnd
import A64Safe.OutHit
import A64Safe.Main

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

open A64 A64Run

namespace A64Safe.AnyTest

def spared (l : List Nat) : List Nat :=
  ((List.range 31).filter fun r => 2 ≤ r && !l.contains r) ++ (List.range 8).map (72 + ·)

def one (code : List (BitVec 32)) (lost : List Nat) (n : Nat) : OFn where
  js := [n]
  room := 0
  u := {
    code := code.map .word
    sig := ⟨[.x, .w], .w, 0, spared lost, false, [], false⟩
    lo := 0
    size := 0
    heads := [⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
    callees := []
    data := [] }

def loads (i : Nat) (p : Nat) : Prog :=
  .callP .w (outBase + 4) [(.x, (.bin .add (.var .x 0) (.shi .lsl (.var .w i) 2))), (.x, (.lit p))] <|
  .ret (.var .w (i + 1))

def pick (mask : BitVec 32) : OFn :=
  one [0x1e220020#32, 0x1e254000#32, 0x1e390002#32, mask, 0xb8625800#32, 0xd65f03c0#32] [2] 4

def picked (m : Nat) (i : Nat) (l : List Move) : List Blk :=
  [⟨l ++ [.bind .w (.val (.bin .and (.var .x i) (.lit m)))], loads 3 4⟩]

def near : OFn := pick 0x12000842#32
def nearBlocks : List Blk := picked 7 2 [.free (k := false)]

theorem near.checked : near.check nearBlocks = true := by kernel_rfl

def bufs (a0 : BitVec 64) : Bufs := [(a0, 32)]

def inv (a0 : BitVec 64) (a1 : BitVec 32) : Nat → List Val → Prop
  | 0, [.x y0, .w y1] => y0 = a0 ∧ y1 = a1 ∧ True
  | _, _ => False

theorem near.vc0 {a0 : BitVec 64} {a1 : BitVec 32} (hb0 : a0.toNat + 32 < 2 ^ 64) {y0 : BitVec 64} {y1 : BitVec 32} (h : y0 = a0 ∧ y1 = a1 ∧ True) :
    ∀ v2 : BitVec 64, ∀ v3 : BitVec 32, v3 = (v2.setWidth 32 &&& 7#32) →
    (((y0 + (v3.setWidth 64 <<< 2)) - a0).toNat + 4 ≤ 32 ∨ False) ∧ (∀ v4 : BitVec 32, v4.toNat < 4294967296 → True) := by
  obtain ⟨h0, h1, _⟩ := h
  out_vc

theorem near.stays (a0 : BitVec 64) (a1 : BitVec 32) (hb0 : a0.toNat + 32 < 2 ^ 64) : ∀ h as, inv a0 a1 h as →
    BlkP (bufs a0) (inv a0 a1) (blockAt nearBlocks h) as := by
  intro h as hi
  unfold inv at hi
  split at hi
  · rename_i y0 y1
    kernel_exact near.vc0 (a0 := a0) (a1 := a1) (y0 := y0) (y1 := y1) hb0 hi
  · exact hi.elim

theorem near.outside (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (data : Nat → BitVec 64)
    (hl : Placed img base near.u.code callee data) (hd : A64Run.Holds img near.u.data data) (s : State) (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32)
    (ha : ArgsAt s [.x a0, .w a1] []) (hb0 : a0.toNat + 32 < 2 ^ 64) (M : Mem) (hM : Lends img 0 s M)
    (hB : Covers ([(a0, 32)] : Bufs) M) (k : Nat) :
    ∃ ans, Heard near.u base s ans ∧ Fine near nearBlocks s [.x a0, .w a1] M k ans := by
  kernel_exact fine_free near.checked (by kernel_rfl) (by kernel_rfl) ⟨data, hl, hd⟩ hp rfl ha hM (near.stays a0 a1 hb0) (show a0 = a0 ∧ a1 = a1 ∧ True from ⟨rfl, ⟨rfl, True.intro⟩⟩) hB k

#print axioms near.outside

theorem near.not_dry : dry nearBlocks = false := by kernel_rfl

theorem near.known_no : near.check (picked 7 1 [.free (k := false)]) = false := by kernel_rfl

theorem near.silent_no : near.check (picked 7 1 []) = false := by kernel_rfl

theorem near.twice_no : near.check (picked 7 2 [.free (k := false), .free (k := false)]) = false := by kernel_rfl

theorem near.kept_no : (one (near.u.code.filterMap fun | .word w => some w | _ => none) [] 4).check nearBlocks = false := by kernel_rfl

def far : OFn := pick 0x12000c42#32
def farBlocks : List Blk := picked 15 2 [.free (k := false)]

theorem far.checked : far.check farBlocks = true := by kernel_rfl

theorem far.narrow_no : far.check nearBlocks = false := by kernel_rfl

theorem far.no_vc (a0 : BitVec 64) (a1 : BitVec 32) : ¬ (∀ v2 : BitVec 64, ∀ v3 : BitVec 32, v3 = (v2.setWidth 32 &&& 15#32) →
    (((a0 + (v3.setWidth 64 <<< 2)) - a0).toNat + 4 ≤ 32 ∨ False)) := by
  intro h
  rcases h 15#64 15#32 (by decide) with h | h
  · bv_omega
  · exact h

def crc : OFn := one [0x1ac14821#32, 0x12000823#32, 0xb8635800#32, 0xd65f03c0#32] [3] 2

theorem crc.checked : crc.check (picked 7 2 [.free (k := false)] |>.map fun b => ⟨b.moves, loads 3 2⟩) = true := by kernel_rfl

theorem crc.stale_no : crc.check [⟨[], .bind .w (.val (.bin .and (.var .w 1) (.lit 7))) (loads 2 2)⟩] = false := by kernel_rfl

def guarded : List Blk :=
  [⟨[], .ite (.cmp .ule .w (.lit 8) (.var .w 1)) (.ret (.lit 0))
    (.callP .w (outBase + 4) [(.x, (.bin .add (.var .x 0) (.shi .lsl (.var .w 1) 2))), (.x, (.lit 3))] (.ret (.var .w 2)))⟩]

def compared (w : BitVec 32) (lost : List Nat) : OFn :=
  one [0x7100203f#32, w, 0x54000062#32, 0xb8615800#32, 0xd65f03c0#32, 0x52800000#32, 0xd65f03c0#32] lost 0

theorem compared.checked : (compared 0x1ac14823#32 [3]).check guarded = true := by kernel_rfl

theorem compared.vector_checked : (compared 0x4e21d400#32 []).check guarded = true := by kernel_rfl

theorem compared.flags_no : (compared 0x1e212000#32 []).check guarded = false := by kernel_rfl

theorem compared.flags_condition_no : (compared 0x1e210400#32 []).check guarded = false := by kernel_rfl

theorem compared.index_no : (compared 0x1ac14821#32 [3]).check guarded = false := by kernel_rfl

theorem compared.base_no : (compared 0x1ac14800#32 [3]).check guarded = false := by kernel_rfl

theorem compared.store_no : (compared 0x4c007800#32 []).check guarded = false := by kernel_rfl

theorem compared.trap_no : (compared 0xd4200000#32 []).check guarded = false := by kernel_rfl

theorem compared.call_no : (compared 0xd4000001#32 []).check guarded = false := by kernel_rfl

def silent : List (BitVec 32) := [0x4c007800#32, 0x3d800000#32, 0xbd000000#32, 0xd4000001#32, 0xd4200000#32, 0xd61f0000#32, 0xd63f0000#32, 0xd51b4400#32, 0xd53b4400#32,
  0xc85ffc00#32, 0xc800fc00#32, 0xd50b7420#32, 0x00000000#32, 0xffffffff#32]

theorem silent.no_effect : silent.all (fun w => (effOf w).isNone) = true := by kernel_rfl

def clang.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xa9017bfd#32, .word 0x910043fd#32, .word 0xa9007fff#32, .word 0x92400408#32, .word 0x910003e9#32,
    .word 0xb8285921#32, .word 0xb94003e0#32, .word 0xa9417bfd#32, .word 0x910083ff#32, .word 0xd65f03c0#32]

#guard (Plan.plan clang.code [.w, .w] .w []).toOption.map (fun l => (l.u.lo, l.u.size)) == some (0, 16)

def fits (code : List (BitVec 32)) (args : List Width) (ret : Width) : Bool := (Plan.plan (code.map .word) args ret []).toOption.isSome

#guard fits [0x1ac14823#32, 0x11000420#32, 0xd65f03c0#32] [.w, .w] .w
#guard !fits [0x1ac14820#32, 0xd65f03c0#32] [.w, .w] .w
#guard fits [0x7100203f#32, 0x4e21d400#32, 0x1a9f37e0#32, 0xd65f03c0#32] [.w, .w] .w
#guard !fits [0x7100203f#32, 0x1e212000#32, 0x1a9f37e0#32, 0xd65f03c0#32] [.w, .w] .w

def far_by (movi : BitVec 32) (u : Unsaid) : State :=
  A64Safe.poised 0x10000#64 0x7fff0000#64 0 [0x0#64, 0x6#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64, 0x0#64]
    [movi, 0x1e260002#32, 0xb8625800#32, 0xd65f03c0#32]
    [(0x0#64, [1#8, 0#8, 0#8, 0#8, 2#8, 0#8, 0#8, 0#8, 3#8, 0#8, 0#8, 0#8, 4#8, 0#8, 0#8, 0#8])] (unsaid := u)

theorem exact_index.leaves (u : Unsaid) : ∃ i t, i < 2000 ∧ runN i (far_by 0x4f000520#32 u) = some t ∧ t.pc = 0x10008#64 ∧ next1 t = none :=
  A64Safe.stops_run 2000 _ _ (by kernel_rfl)

theorem exact_index.near_reads (u : Unsaid) : (runN 3 (far_by 0x4f000460#32 u)).map (·.readGpr 0#5 .x) = some 4#64 := by kernel_rfl

def bytes (l : List Nat) : BitVec 128 := BitVec.ofNat 128 (l.foldr (fun b n => n % 256 + 256 * n) 0)

def tables : Nat → BitVec 128
  | 0 => bytes ((List.range 16).map (200 + ·))
  | 31 => bytes ((List.range 16).map (100 + ·))
  | 2 => bytes [0, 15, 16, 31, 32, 47, 48, 63, 64, 255, 1, 17, 33, 49, 3, 5]
  | _ => bytes (List.replicate 16 7)

theorem lookup.two : ((Wide.wide 0x4e0223e0#32).map (· tables)) = some (bytes [100, 115, 200, 215, 0, 0, 0, 0, 0, 0, 101, 201, 0, 0, 103, 105]) := by kernel_rfl

theorem lookup.keeps : ((Wide.wide 0x4e0233e0#32).map (· tables)) = some (bytes [100, 115, 200, 215, 204, 205, 206, 207, 208, 209, 101, 201, 212, 213, 103, 105]) := by kernel_rfl

def rows (request : String) : Option (List (String × String)) :=
  (Main.read [] (request.splitOn " ")).toOption.map fun i => (Main.study [] i 100).rows.map fun r => (r.kind, r.verdict)

def named (request : String) : Bool :=
  match Main.read [] (request.splitOn " ") with
  | .ok i => ((Main.rowsOf "f" (Main.study [] i 50) false).splitOn "[assume effects:table]").length > 1
  | .error _ => false

#guard wideNote [0x4e0223e0#32, 0xd65f03c0#32] == "; [assume isa:wide]" && tableNote [0x4e0223e0#32] == ""
#guard wideNote [0xd65f03c0#32, 0x1ac10800#32, 0xf9400000#32] == ""

#guard rows "div_after w 2 w w 0 1ac14823 1ac10800 d65f03c0" == some [("div0", "input")]
#guard rows "shift_after w 2 w w 0 1ac14823 1ac12000 d65f03c0" == some [("shift", "input")]
#guard rows "div_by_free w 2 w w 0 1ac14823 1ac30800 d65f03c0" == none
#guard rows "shift_by_free w 2 w w 0 1ac14823 1ac32000 d65f03c0" == none
#guard rows "shift_of_lanes w 1 w 0 6ea24420 d65f03c0" == some [("shift", "unknown")]
#guard rows "shift_of_a_double w 1 w 0 7ee24420 d65f03c0" == some [("shift", "unknown")]
#guard rows "sum_of_lanes w 1 w 0 4ea28420 d65f03c0" == some []
#guard named "table_only w 1 w 0 4ea2b420 d65f03c0"
#guard !named "wide w 1 w 0 6f08a420 d65f03c0"
#guard !named "known w 1 w 0 4ea28420 d65f03c0"

theorem no_trap_is_hidden : [0x1ac10800#32, 0x1ac10c00#32, 0x9ac10800#32, 0x9ac10c00#32, 0x1ac12000#32, 0x1ac12400#32, 0x9ac12800#32].all (fun w => (effOf w).isNone) = true := by
  kernel_rfl

#print axioms exact_index.leaves

end A64Safe.AnyTest
