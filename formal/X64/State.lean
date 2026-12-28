import X64.Syntax

set_option autoImplicit false

namespace X64

abbrev MemFn := BitVec 64 → Option (BitVec 8)

structure Flags where
  cf : Option Bool
  pf : Option Bool
  af : Option Bool
  zf : Option Bool
  sf : Option Bool
  of : Option Bool
  deriving DecidableEq, Repr, Inhabited

def Flags.unknown : Flags := ⟨none, none, none, none, none, none⟩

def holds (c : Cond) (f : Flags) : Option Bool :=
  match c with
  | .o => f.of
  | .no => f.of.map (!·)
  | .b => f.cf
  | .ae => f.cf.map (!·)
  | .e => f.zf
  | .ne => f.zf.map (!·)
  | .be => do let c ← f.cf; let z ← f.zf; pure (c || z)
  | .a => do let c ← f.cf; let z ← f.zf; pure (!c && !z)
  | .s => f.sf
  | .ns => f.sf.map (!·)
  | .p => f.pf
  | .np => f.pf.map (!·)
  | .l => do let s ← f.sf; let o ← f.of; pure (s != o)
  | .ge => do let s ← f.sf; let o ← f.of; pure (s == o)
  | .le => do let z ← f.zf; let s ← f.sf; let o ← f.of; pure (z || s != o)
  | .g => do let z ← f.zf; let s ← f.sf; let o ← f.of; pure (!z && s == o)

structure State where
  gprs : Reg → BitVec 64
  xmm : XReg → BitVec 128
  rip : BitVec 64
  flags : Flags
  mem : MemFn
  junk : Nat → BitVec 64 := fun _ => 0#64
  fs : BitVec 64 := 0#64

inductive FaultKind where
  | ud2
  | int3
  | divide
  | unmapped (addr : BitVec 64)
  | misaligned (addr : BitVec 64)
  deriving DecidableEq, Repr

inductive Stop where
  | fault (k : FaultKind)
  | unmodeled
  deriving DecidableEq, Repr

abbrev Exec (α : Type) := Except Stop α

def trunc (wd : Width) (v : BitVec 64) : BitVec 64 :=
  match wd with
  | .b => (v.setWidth 8).setWidth 64
  | .w => (v.setWidth 16).setWidth 64
  | .d => (v.setWidth 32).setWidth 64
  | .q => v

def sext (wd : Width) (v : BitVec 64) : BitVec 64 :=
  match wd with
  | .b => (v.setWidth 8).signExtend 64
  | .w => (v.setWidth 16).signExtend 64
  | .d => (v.setWidth 32).signExtend 64
  | .q => v

def merge (wd : Width) (old v : BitVec 64) : BitVec 64 :=
  match wd with
  | .b => (old &&& 0xffff_ffff_ffff_ff00#64) ||| trunc .b v
  | .w => (old &&& 0xffff_ffff_ffff_0000#64) ||| trunc .w v
  | .d => trunc .d v
  | .q => v

def mergeHigh (old v : BitVec 64) : BitVec 64 :=
  (old &&& 0xffff_ffff_ffff_00ff#64) ||| (trunc .b v <<< 8)

def load16 (m : MemFn) (a : BitVec 64) : Option (BitVec 16) := do
  let b0 ← m a
  let b1 ← m (a + 1#64)
  pure ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16)

def load32 (m : MemFn) (a : BitVec 64) : Option (BitVec 32) := do
  let b0 ← m a
  let b1 ← m (a + 1#64)
  let b2 ← m (a + 2#64)
  let b3 ← m (a + 3#64)
  pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
        (b1.setWidth 32 <<< 8) ||| b0.setWidth 32)

def load64 (m : MemFn) (a : BitVec 64) : Option (BitVec 64) := do
  let lo ← load32 m a
  let hi ← load32 m (a + 4#64)
  pure ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64)

def load (m : MemFn) (wd : Width) (a : BitVec 64) : Option (BitVec 64) :=
  match wd with
  | .b => (m a).map (fun v => v.setWidth 64)
  | .w => (load16 m a).map (fun v => v.setWidth 64)
  | .d => (load32 m a).map (fun v => v.setWidth 64)
  | .q => load64 m a

def storeByte (m : MemFn) (a : BitVec 64) (b : BitVec 8) : MemFn :=
  fun x => if x = a then some b else m x

def storeRaw (m : MemFn) (wd : Width) (a v : BitVec 64) : MemFn :=
  match wd with
  | .b => storeByte m a (v.setWidth 8)
  | .w =>
    let x := v.setWidth 16
    storeByte (storeByte m a (x.setWidth 8)) (a + 1#64) ((x >>> 8).setWidth 8)
  | .d =>
    let x := v.setWidth 32
    let m0 := storeByte m a (x.setWidth 8)
    let m1 := storeByte m0 (a + 1#64) ((x >>> 8).setWidth 8)
    let m2 := storeByte m1 (a + 2#64) ((x >>> 16).setWidth 8)
    storeByte m2 (a + 3#64) ((x >>> 24).setWidth 8)
  | .q =>
    let lo := v.setWidth 32
    let hi := (v >>> 32).setWidth 32
    let m0 := storeByte m a (lo.setWidth 8)
    let m1 := storeByte m0 (a + 1#64) ((lo >>> 8).setWidth 8)
    let m2 := storeByte m1 (a + 2#64) ((lo >>> 16).setWidth 8)
    let m3 := storeByte m2 (a + 3#64) ((lo >>> 24).setWidth 8)
    let m4 := storeByte m3 (a + 4#64) (hi.setWidth 8)
    let m5 := storeByte m4 (a + 5#64) ((hi >>> 8).setWidth 8)
    let m6 := storeByte m5 (a + 6#64) ((hi >>> 16).setWidth 8)
    storeByte m6 (a + 7#64) ((hi >>> 24).setWidth 8)

def mapped (m : MemFn) (a : BitVec 64) (n : Nat) : Bool :=
  (List.range n).all (fun i => (m (a + BitVec.ofNat 64 i)).isSome)

def joinX (hi lo : BitVec 64) : BitVec 128 := (hi ++ lo : BitVec (64 + 64))

def lowX (v : BitVec 128) : BitVec 64 := v.setWidth 64

def highX (v : BitVec 128) : BitVec 64 := (v >>> 64).setWidth 64

namespace State

def setReg (s : State) (r : Reg) (v : BitVec 64) : State :=
  { s with gprs := fun i => if i = r then v else s.gprs i }

def readReg (s : State) (r : Reg) (wd : Width) : BitVec 64 := trunc wd (s.gprs r)

def writeReg (s : State) (r : Reg) (wd : Width) (v : BitVec 64) : State :=
  s.setReg r (merge wd (s.gprs r) v)

def highReg (r : Fin 4) : Reg := ⟨r.val, by omega⟩

def readHigh (s : State) (r : Fin 4) : BitVec 64 := trunc .b (s.gprs (highReg r) >>> 8)

def writeHigh (s : State) (r : Fin 4) (v : BitVec 64) : State :=
  s.setReg (highReg r) (mergeHigh (s.gprs (highReg r)) v)

def setX (s : State) (r : XReg) (v : BitVec 128) : State :=
  { s with xmm := fun i => if i = r then v else s.xmm i }

def readMem (s : State) (wd : Width) (a : BitVec 64) : Exec (BitVec 64) :=
  match load s.mem wd a with
  | some v => .ok v
  | none => .error (.fault (.unmapped a))

def writeMem (s : State) (wd : Width) (a v : BitVec 64) : Exec State :=
  if mapped s.mem a wd.bytes then .ok { s with mem := storeRaw s.mem wd a v }
  else .error (.fault (.unmapped a))

def ea (s : State) (next : BitVec 64) (a : Addr) : BitVec 64 :=
  let b := match a.base with
    | .none => 0#64
    | .reg r => s.gprs r
    | .rip => next
  let i := match a.index with
    | some (r, k) => s.gprs r <<< k.val
    | none => 0#64
  b + i + a.disp

def readOpd (s : State) (next : BitVec 64) (wd : Width) (o : Opd) : Exec (BitVec 64) :=
  match o with
  | .reg r => .ok (s.readReg r wd)
  | .high r => if wd = .b then .ok (s.readHigh r) else .error .unmodeled
  | .mem a => s.readMem wd (s.ea next a)
  | .imm v => .ok (trunc wd v)

def writeOpd (s : State) (next : BitVec 64) (wd : Width) (o : Opd) (v : BitVec 64) : Exec State :=
  match o with
  | .reg r => .ok (s.writeReg r wd v)
  | .high r => if wd = .b then .ok (s.writeHigh r v) else .error .unmodeled
  | .mem a => s.writeMem wd (s.ea next a) v
  | .imm _ => .error .unmodeled

def go (s : State) (next : BitVec 64) : State := { s with rip := next }

end State

inductive StepOut where
  | next (s : State)
  | fault (k : FaultKind) (s : State)
  | unmodeled (bytes : List (BitVec 8)) (s : State)

end X64
