import Leaf.CallCloseA64
import A64Leaf.WitnessMem

set_option autoImplicit false

namespace Leaf.DuoA

open Ir (World Module Mem Val FnId)
open A64Leaf (Code TrapEnv FnHint readReg ValRep)
open Leaf.A Leaf.CallA
open Leaf.X (Inside)

def types : Ir.Types where
  keys := #[.int false .w64, .bool]
  shapes := #[none, none]
  lays := #[⟨8, 8, []⟩, ⟨1, 1, []⟩]

def head (n : Nat) (path : String) : Ir.Head where
  name := { id := [n], unchecked := false }
  path := path
  gargs := []
  params := [0, 0]
  ret := some 0
  needs := []
  symbol := none
  library := none
  variadic := false
  known := false
  altstack := false
  unbuilt := false
  site := none
  hasBody := true

def inst (res : Ir.Vid) (op : Ir.Op) (ty : Ir.Ty) (args : List Ir.Opnd) : Ir.Inst :=
  { res := some res, op := op, ty := some ty, args := args, tys := [some 0, some 0], site := none }

def down : Ir.Fn where
  head := head 0 "main.down"
  claims := []
  body := some #[
    { params := [(0, 0), (1, 0)]
      insts := #[inst 2 (.total .eq) 1 [.val 0, .int 0 (some 0)]]
      term := .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩ },
    { params := [], insts := #[], term := .ret (some (.val 1)) },
    { params := []
      insts := #[inst 3 (.total .subWrap) 0 [.val 0, .int 1 (some 0)], inst 4 (.total .addWrap) 0 [.val 1, .val 0],
        inst 5 (.call 0) 0 [.val 3, .val 4], inst 6 (.total .xor) 0 [.val 5, .val 0]]
      term := .ret (some (.val 6)) }]

def twice : Ir.Fn where
  head := head 1 "main.twice"
  claims := []
  body := some #[
    { params := [(0, 0), (1, 0)]
      insts := #[inst 2 (.call 0) 0 [.val 0, .val 1], inst 3 (.call 0) 0 [.val 1, .val 2], inst 4 (.total .addWrap) 0 [.val 2, .val 3]]
      term := .ret (some (.val 4)) }]

def duo : Module where
  tab := {
    target := "aarch64-linux"
    release := true
    types := types
    decls := []
    strs := #[]
    sites := #[]
    statics := #[]
    main := none
    init := none
    cell := none
  }
  level := .opt
  fns := #[some down, some twice]

def bytesDown : List UInt8 := [
  0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x43, 0x00, 0xd1, 0xb3, 0x83, 0x1f, 0xf8,
  0xf3, 0x03, 0x00, 0xaa, 0xf2, 0x03, 0x01, 0xaa, 0x93, 0x01, 0x00, 0xb4, 0x69, 0x06, 0x00, 0xd1,
  0x4a, 0x02, 0x13, 0x8b, 0xe0, 0x03, 0x09, 0xaa, 0xe1, 0x03, 0x0a, 0xaa, 0xf5, 0xff, 0xff, 0x97,
  0x09, 0x00, 0x13, 0xca, 0xe0, 0x03, 0x09, 0xaa, 0xb3, 0x83, 0x5f, 0xf8, 0xbf, 0x03, 0x00, 0x91,
  0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6, 0xe0, 0x03, 0x12, 0xaa, 0xb3, 0x83, 0x5f, 0xf8,
  0xbf, 0x03, 0x00, 0x91, 0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6]

def pad : List UInt8 := [0, 0, 0, 0]

def bytesTwice : List UInt8 := [
  0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x83, 0x00, 0xd1, 0xe0, 0x03, 0x00, 0xf9,
  0xe1, 0x07, 0x00, 0xf9, 0xe0, 0x03, 0x40, 0xf9, 0xe1, 0x07, 0x40, 0xf9, 0xe1, 0xff, 0xff, 0x97,
  0xe0, 0x0b, 0x00, 0xf9, 0xe1, 0x03, 0x00, 0xaa, 0xe0, 0x07, 0x40, 0xf9, 0xdd, 0xff, 0xff, 0x97,
  0xe9, 0x0b, 0x40, 0xf9, 0x2a, 0x01, 0x00, 0x8b, 0xe0, 0x03, 0x0a, 0xaa, 0xbf, 0x03, 0x00, 0x91,
  0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6]

def code : Code where
  base := 0x401000#64
  bytes := ⟨(bytesDown ++ pad ++ bytesTwice).toArray⟩

def body : FnId → Code
  | 0 => { base := 0x401000#64, bytes := ⟨bytesDown.toArray⟩ }
  | _ => { base := 0x401060#64, bytes := ⟨bytesTwice.toArray⟩ }

def hint : FnId → FnHint
  | 0 => { FnHint.empty 0 with
      textHi := 92, size := 92, entryOff := 0x18, frameless := false, epilogues := [0x38, 0x4c]
      frame := ⟨32, 16, 0, []⟩
      saved := [⟨"x29", 0⟩, ⟨"x30", 8⟩, ⟨"x19", -8⟩]
      blocks := [.atPc 0 0x18, .atPc 1 0x48, .atPc 2 0x1c]
      locs := [⟨0, .regX 19, 0x18, 0x1c, false⟩, ⟨1, .regX 18, 0x18, 0x1c, false⟩, ⟨3, .regX 9, 0x20, 0x30, false⟩, ⟨4, .regX 10, 0x24, 0x30, false⟩,
        ⟨5, .regX 0, 0x30, 0x34, false⟩, ⟨6, .regX 9, 0x34, 0x48, false⟩] }
  | _ => { FnHint.empty 1 with
      textHi := 72, size := 72, entryOff := 0x14, frameless := false, epilogues := [0x3c]
      frame := ⟨48, 32, 0, []⟩
      saved := [⟨"x29", 0⟩, ⟨"x30", 8⟩]
      blocks := [.atPc 0 0x14]
      locs := [⟨0, .slotSp 0 8, 0x14, 0x48, false⟩, ⟨1, .slotSp 8 8, 0x14, 0x48, false⟩, ⟨2, .regX 0, 0x20, 0x30, false⟩, ⟨2, .regX 9, 0x34, 0x38, false⟩,
        ⟨2, .slotSp 16 8, 0x24, 0x48, false⟩, ⟨3, .regX 0, 0x30, 0x38, false⟩, ⟨4, .regX 10, 0x38, 0x48, false⟩] }

def who : FnId → Option Callee
  | 0 => some ⟨0x401000#64, 92, true⟩
  | _ => some ⟨0x401060#64, 72, true⟩

def info : FnId → Info
  | 0 => ⟨[0], 32, 32⟩
  | _ => ⟨[0], 48, 48⟩

theorem down_checked : checkCallsA64 {} duo (body 0) (hint 0) TrapEnv.bytesOnly who 0 = .ok (info 0) := by
  have h : (match checkCallsA64 {} duo (body 0) (hint 0) TrapEnv.bytesOnly who 0 with
    | .ok i => decide (i = info 0)
    | .error _ => false) = true := by decide +kernel
  revert h
  cases checkCallsA64 {} duo (body 0) (hint 0) TrapEnv.bytesOnly who 0 with
  | error e => exact fun h => nomatch h
  | ok i => exact fun h => congrArg _ (of_decide_eq_true h)

theorem twice_checked : checkCallsA64 {} duo (body 1) (hint 1) TrapEnv.bytesOnly who 1 = .ok (info 1) := by
  have h : (match checkCallsA64 {} duo (body 1) (hint 1) TrapEnv.bytesOnly who 1 with
    | .ok i => decide (i = info 1)
    | .error _ => false) = true := by decide +kernel
  revert h
  cases checkCallsA64 {} duo (body 1) (hint 1) TrapEnv.bytesOnly who 1 with
  | error e => exact fun h => nomatch h
  | ok i => exact fun h => congrArg _ (of_decide_eq_true h)

def prog (lo hi guard : Nat) : Prog A64.Reg where
  code := code
  body := body
  tenv := TrapEnv.bytesOnly
  lo := lo
  hi := hi
  guard := guard
  size := fun f => (info f).size
  own := fun f => (info f).own
  abi := fun _ => callAbi (head 0 "")
  loops := fun f => decide (f = 0)

theorem same_of {c d : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64)
    (h : ∀ i, i < c.size → c.readU8 (c.base + BitVec.ofNat 64 i) = d.readU8 (c.base + BitVec.ofNat 64 i)) :
    ∀ x, c.inBounds x 1 = true → c.readU8 x = d.readU8 x := by
  intro x hx
  have h1 := (Leaf.X.in_iff hf).mp hx
  have e : c.base + BitVec.ofNat 64 (x.toNat - c.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  have := h (x.toNat - c.base.toNat) (by omega)
  rwa [e] at this

theorem down_inside : Inside (body 0) code :=
  ⟨by decide +kernel, by decide +kernel, same_of (by decide +kernel) (by decide +kernel)⟩

theorem twice_inside : Inside (body 1) code :=
  ⟨by decide +kernel, by decide +kernel, same_of (by decide +kernel) (by decide +kernel)⟩

theorem fits_down (d : Callee) (hd : who 0 = some d) : (body 0).base = d.base ∧ (body 0).size = d.size ∧
    (d.push = true → (A64Leaf.Descend.follow code (body 0).base [A64Leaf.Descend.Asm.push]).isSome = true) := by
  cases hd
  exact ⟨rfl, by decide +kernel, fun _ => by decide +kernel⟩

theorem fits_twice (d : Callee) (hd : who 1 = some d) : (body 1).base = d.base ∧ (body 1).size = d.size ∧
    (d.push = true → (A64Leaf.Descend.follow code (body 1).base [A64Leaf.Descend.Asm.push]).isSome = true) := by
  cases hd
  exact ⟨rfl, by decide +kernel, fun _ => by decide +kernel⟩

theorem prog_ok {lo hi guard : Nat} (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo ∨ hi ≤ 0x401000) :
    (prog lo hi guard).Ok := by
  have hb : code.base.toNat = 0x401000 := by decide
  have hs : code.size = 168 := by decide +kernel
  refine ⟨?_, h3, h1, h2, ?_, fun _ h => nomatch h⟩
  · show code.base.toNat + code.size ≤ 2 ^ 64
    omega
  · show code.base.toNat + code.size + guard ≤ lo ∨ hi ≤ code.base.toNat
    omega

theorem duo_meets {W : World} {lo hi guard : Nat} (h1 : 8256 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64)
    (h4 : 0x402000 + guard ≤ lo ∨ hi ≤ 0x401000) : ∀ f ∈ ([0, 1] : List FnId), Meets (contract (prog lo hi guard) duo) W duo f := by
  refine set_meets (cfg := {}) (hint := hint) (who := who) (given := []) (prog_ok (by omega) h2 h3 h4) h1 (fun g hg => ?_) (fun _ h => nomatch h) fun f hf => ?_
  · have hg : g = 0 ∨ g = 1 := by simpa using hg
    rcases hg with rfl | rfl
    · exact ⟨fun h hh => by cases hh; rfl, fits_down⟩
    · exact ⟨fun h hh => by cases hh; rfl, fits_twice⟩
  · have hf : f = 0 ∨ f = 1 := by simpa using hf
    rcases hf with rfl | rfl
    · exact ⟨down_inside, by show (body 0).base.toNat % 4 = 0; decide +kernel, info 0, down_checked, rfl, rfl, fun _ => rfl, by decide⟩
    · exact ⟨twice_inside, by show (body 1).base.toNat % 4 = 0; decide +kernel, info 1, twice_checked, rfl, rfl,
        fun h => absurd h (by decide), by decide⟩

def stackMem (lo hi : Nat) : X64.MemFn := fun x =>
  if code.inBounds x 1 = true then code.readU8 x else if lo ≤ x.toNat ∧ x.toNat < hi then some 0#8 else none

def begin (lo hi : Nat) (fn : FnId) (s a b : BitVec 64) : A64.State where
  gprs i := if i.val = 0 then a else if i.val = 1 then b else 0#64
  sp := s
  pc := (body fn).base
  nzcv := A64.Nzcv.zero
  mem := stackMem lo hi
  sysregs _ := 0#64

theorem in_code (x : BitVec 64) : code.inBounds x 1 = true ↔ 0x401000 ≤ x.toNat ∧ x.toNat + 1 ≤ 0x401000 + 168 := by
  have h1 : code.base.toNat = 0x401000 := by decide +kernel
  have h2 : code.size = 168 := by decide +kernel
  rw [Leaf.X.in_iff (by omega), h1, h2]
  omega

theorem begin_enter {lo hi guard : Nat} {fn : FnId} (hf : fn = 0 ∨ fn = 1) (h1 : 8256 ≤ guard) (h2 : guard ≤ lo)
    (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) {a b : Int} (ha : (Ir.IT.mk false 64).fits a = true)
    (hb : (Ir.IT.mk false 64).fits b = true) {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo ≤ s.toNat) (hu : s.toNat ≤ hi) :
    Enter (prog lo hi guard) duo fn [.int a, .int b] Mem.empty (begin lo hi fn s (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) := by
  have hc : ∀ x : BitVec 64, lo ≤ x.toNat + guard → code.inBounds x 1 = false := by
    intro x hx
    refine Bool.eq_false_iff.mpr fun h => ?_
    have := (in_code x).mp h
    omega
  have hhead : ∃ h b, duo.head? fn = some h ∧ h.params = [0, 0] ∧ duo.block? fn 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
      b.params.map Prod.snd = h.params ∧ (body fn).inBounds 0#64 1 = false := by
    rcases hf with rfl | rfl
    · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
    · exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩
  have hu64 : A64Leaf.isScalarTy types 0 = true := by decide +kernel
  obtain ⟨h, b0, hh, hp, hb0, hb1, hv, hps, hlr⟩ := hhead
  refine ⟨?_, ⟨h, hh, by rw [hp]; rfl, fun i t v h5 h6 => ?_⟩, rfl, hs, Nat.le_trans hl (Nat.le_add_right _ _), hu, ?_,
    fun _ => hlr, ⟨(fun _ h => nomatch h), fun _ h => ?_⟩, Block.of (fun _ => rfl) fun t => absurd t (by decide +kernel)⟩
  · refine ⟨h, b0, hh, hb0, hb1, hv, hps, by rw [hp]; rfl, by rw [hp]; rfl, fun k t v p h5 h6 h7 => ?_⟩
    rw [hp] at h5
    match k with
    | 0 => cases h5; cases h6; cases h7; exact (held_scalar hu64).mpr ⟨_, rfl, ha, rfl⟩
    | 1 => cases h5; cases h6; cases h7; exact (held_scalar hu64).mpr ⟨_, rfl, hb, rfl⟩
    | k + 2 => cases h5
  · rw [hp] at h5
    match i with
    | 0 => cases h5; cases h6; exact ha
    | 1 => cases h5; cases h6; exact hb
    | i + 2 => cases h5
  · refine ⟨X64Leaf.Witness.empty_ok, fun i hi' => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun x h5 h6 => ?_, fun x h5 => ?_,
      (fun _ h => nomatch h), fun _ h => nomatch h⟩
    · have h7 : code.size = 168 := by decide +kernel
      have hi' : i < code.size := hi'
      have h8 : code.base.toNat = 0x401000 := by decide +kernel
      have h : code.inBounds (code.base + BitVec.ofNat 64 i) 1 = true := by
        rw [in_code, BitVec.toNat_add, BitVec.toNat_ofNat, h8]
        omega
      show stackMem lo hi (code.base + BitVec.ofNat 64 i) = code.readU8 (code.base + BitVec.ofNat 64 i)
      unfold stackMem
      rw [ite_eq_left h]
    · have h5 : lo ≤ x.toNat := h5
      have h6 : x.toNat < hi := h6
      show ∃ b, stackMem lo hi x = some b
      unfold stackMem
      rw [ite_eq_right (by rw [hc x (by omega)]; decide), ite_eq_left ⟨h5, h6⟩]
      exact ⟨_, rfl⟩
    · have h7 : lo ≤ x.toNat + guard := h5.1
      have h8 : x.toNat < lo := h5.2
      show stackMem lo hi x = none
      unfold stackMem
      rw [ite_eq_right (by rw [hc x h7]; decide), ite_eq_right (by omega)]
  · obtain ⟨_, h, _⟩ := h
    cases h

theorem duo_runs {W : World} {lo hi guard : Nat} {fn : FnId} (hf : fn = 0 ∨ fn = 1) (h1 : 8256 ≤ guard) (h2 : guard ≤ lo)
    (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) {a b : Int} (ha : (Ir.IT.mk false 64).fits a = true)
    (hb : (Ir.IT.mk false 64).fits b = true) {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo ≤ s.toNat) (hu : s.toNat ≤ hi) :
    ∃ c s0, Ir.start duo c fn [.int a, .int b] Mem.empty = some s0 ∧
      Done (contract (prog lo hi guard) duo) W duo fn [.int a, .int b] Mem.empty
        (begin lo hi fn s (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) s0 (begin lo hi fn s (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) :=
  duo_meets h1 h2 h3 (.inl h4) fn (by rcases hf with rfl | rfl <;> decide) _ _ _ _ (begin_enter hf h1 h2 h3 h4 ha hb hs hl hu) rfl

end Leaf.DuoA
