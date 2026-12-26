import A64Leaf.Spec
import Ir.Run

set_option autoImplicit false

namespace A64Leaf

def u8ToBv (b : UInt8) : BitVec 8 := BitVec.ofNat 8 b.toNat

structure Span where
  base : BitVec 64
  size : Nat
  deriving DecidableEq, Repr

def Span.fits64 (s : Span) : Bool :=
  decide (s.base.toNat + s.size ≤ 2 ^ 64)

def Span.disjoint (a b : Span) : Bool :=
  a.size == 0 || b.size == 0 ||
  decide (a.base.toNat + a.size ≤ b.base.toNat) ||
  decide (b.base.toNat + b.size ≤ a.base.toNat)

def Span.contains (s : Span) (addr : BitVec 64) (n : Nat) : Bool :=
  decide (s.base.toNat ≤ addr.toNat) &&
  decide (addr.toNat + n ≤ s.base.toNat + s.size) &&
  decide (addr.toNat + n ≤ 2 ^ 64)

def regionSpan (r : Ir.Region) : Span := ⟨r.base, r.size⟩

inductive FrameMode where
  | frameless
  | leafFrame (locals : Nat)
  deriving DecidableEq, Repr

def FrameMode.locals : FrameMode → Nat
  | .frameless => 0
  | .leafFrame n => n

def FrameMode.totalSize : FrameMode → Nat
  | .frameless => 0
  | .leafFrame n => 16 + n

def FrameMode.bodySpDelta (fm : FrameMode) : Int :=
  -(fm.totalSize : Int)

structure Layout where
  codeSpan : Span
  frameSpan : Span
  guardSpan : Span
  entrySp : BitVec 64
  frameMode : FrameMode
  deriving DecidableEq, Repr

def Layout.savedFpAddr (L : Layout) : BitVec 64 :=
  L.frameSpan.base + BitVec.ofNat 64 L.frameMode.locals

def Layout.savedLrAddr (L : Layout) : BitVec 64 :=
  L.savedFpAddr + 8#64

def Layout.localsSpan (L : Layout) : Span :=
  ⟨L.frameSpan.base, L.frameMode.locals⟩

def Layout.Ok (L : Layout) (c : Code) : Prop :=
  L.codeSpan = ⟨c.base, c.size⟩ ∧
  L.codeSpan.base.toNat % 4 = 0 ∧
  L.codeSpan.fits64 = true ∧
  L.frameSpan.fits64 = true ∧
  L.guardSpan.fits64 = true ∧
  L.codeSpan.disjoint L.frameSpan = true ∧
  L.codeSpan.disjoint L.guardSpan = true ∧
  L.frameSpan.disjoint L.guardSpan = true ∧
  L.entrySp.toNat % 16 = 0 ∧
  L.frameSpan.size % 16 = 0 ∧
  match L.frameMode with
  | .frameless => L.frameSpan.size = 0
  | .leafFrame locals =>
      locals % 16 = 0 ∧
      locals ≤ 4096 ∧
      L.frameSpan.size = 16 + locals ∧
      L.frameSpan.base.toNat + 16 + locals = L.entrySp.toNat ∧
      16 + locals ≤ L.entrySp.toNat

def DisjointMem (L : Layout) (m : Ir.Mem) : Prop :=
  ∀ r ∈ m.live,
    (regionSpan r).disjoint L.frameSpan = true ∧
    (regionSpan r).disjoint L.guardSpan = true ∧
    (r.kind ≠ .text → (regionSpan r).disjoint L.codeSpan = true)

def CodeLoaded (c : Code) (a : A64.State) : Prop :=
  ∀ i : Nat, i < c.size →
    a.mem (c.base + BitVec.ofNat 64 i) = c.readU8 (c.base + BitVec.ofNat 64 i)

def CodeMatchesText (c : Code) (m : Ir.Mem) : Prop :=
  ∀ r ∈ m.live, r.kind = .text →
    ∀ i : Nat, i < r.size →
      let addr := r.base + BitVec.ofNat 64 i
      c.inBounds addr 1 = true →
      m.byte addr = (c.readU8 addr).map (fun b => UInt8.ofNat b.toNat)

def FrameMapped (L : Layout) (a : A64.State) : Prop :=
  ∀ i : Nat, i < L.frameSpan.size →
    ∃ b : BitVec 8, a.mem (L.frameSpan.base + BitVec.ofNat 64 i) = some b

def MemAgree (m : Ir.Mem) (a : A64.State) : Prop :=
  ∀ r ∈ m.live, ∀ i : Nat, i < r.size →
    let addr := r.base + BitVec.ofNat 64 i
    (∃ b : BitVec 8, a.mem addr = some b) ∧
    (∀ b : UInt8, m.byte addr = some b → a.mem addr = some (u8ToBv b))

def ValRep (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64) : Prop :=
  match T.key t, v with
  | .int s bw, .int z =>
      (Ir.IT.mk s bw.bits).fits z = true ∧ w = BitVec.ofInt 64 z
  | .bool, .bool b =>
      w = if b then 1#64 else 0#64
  | .char, .int z =>
      0 ≤ z ∧ z < 2 ^ 32 ∧ w = BitVec.ofInt 64 z
  | .ref _ u, .addr a =>
      T.wide u = false ∧ w = a
  | .ptr _ u, .addr a =>
      T.wide u = false ∧ w = a
  | _, _ => False

inductive RepMode where
  | canon
  | lowBits
  deriving DecidableEq, Repr

def ValRepAt (mode : RepMode) (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64) : Prop :=
  match mode with
  | .canon => ValRep T t v w
  | .lowBits =>
      match T.key t, v with
      | .int s bw, .int z =>
          (Ir.IT.mk s bw.bits).fits z = true ∧
          (w.toNat % 2 ^ bw.bits) = (Ir.IT.mk s bw.bits).rep z
      | .bool, .bool b =>
          w.getLsbD 0 = b ∧ (w.toNat % 2 ^ 32) = (if b then 1 else 0)
      | .char, .int z =>
          0 ≤ z ∧ z < 2 ^ 32 ∧ (w.toNat % 2 ^ 32) = z.toNat
      | .ref _ u, .addr a =>
          T.wide u = false ∧ w = a
      | .ptr _ u, .addr a =>
          T.wide u = false ∧ w = a
      | _, _ => False

def calleeSavedNoLr : List A64.Reg :=
  [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29].map (fun n => BitVec.ofNat 5 n)

def calleeSavedRegs : List A64.Reg :=
  calleeSavedNoLr ++ [A64.Reg.lr]

def readReg (a : A64.State) (r : A64.Reg) : BitVec 64 :=
  a.readGpr r .x

def readSlot (a : A64.State) (addr : BitVec 64) (size : Nat) : Option (BitVec 64) :=
  match size with
  | 1 => (a.readU8 addr).map (fun v => v.setWidth 64)
  | 2 => (a.readU16 addr).map (fun v => v.setWidth 64)
  | 4 => (a.readU32 addr).map (fun v => v.setWidth 64)
  | 8 => a.readU64 addr
  | _ => none

inductive CutPlace where
  | reg (r : A64.Reg)
  | slotSp (off : Nat) (size : Nat)
  | const (val : BitVec 64)
  deriving DecidableEq, Repr

structure CutBinding where
  vid : Ir.Vid
  ty : Ir.Ty
  place : CutPlace
  mode : RepMode
  deriving DecidableEq, Repr

structure CutSpec where
  blk : Ir.Bid
  pc : BitVec 64
  spDelta : Int
  bindings : List CutBinding
  deriving DecidableEq, Repr

def readPlace (a : A64.State) (p : CutPlace) : Option (BitVec 64) :=
  match p with
  | .reg r => if r.toNat < 31 then some (readReg a r) else none
  | .slotSp off size => readSlot a (a.sp + BitVec.ofNat 64 off) size
  | .const v => some v

def isNarrowSigned (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .int true .w8 | .int true .w16 | .int true .w32 => true
  | _ => false

def CutPlaceOk (T : Ir.Types) (L : Layout) (a : A64.State) (b : CutBinding) : Prop :=
  match b.place with
  | .reg r => r.toNat < 31
  | .slotSp off size =>
      (size = 1 ∨ size = 2 ∨ size = 4 ∨ size = 8) ∧
      L.localsSpan.contains (a.sp + BitVec.ofNat 64 off) size = true ∧
      (isNarrowSigned T b.ty = true → size < 8 → b.mode = .lowBits)
  | .const _ => True

def CalleeSavedOk (L : Layout) (a0 a : A64.State) : Prop :=
  ∀ r ∈ calleeSavedRegs,
    match L.frameMode with
    | .frameless => readReg a r = readReg a0 r
    | .leafFrame _ =>
        if r == A64.Reg.fp then
          a.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
          readReg a A64.Reg.fp = L.savedFpAddr
        else if r == A64.Reg.lr then
          a.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr)
        else
          readReg a r = readReg a0 r

def CalleeSavedTrapOk (L : Layout) (a0 a : A64.State) : Prop :=
  ∀ r ∈ calleeSavedNoLr,
    match L.frameMode with
    | .frameless => readReg a r = readReg a0 r
    | .leafFrame _ =>
        if r == A64.Reg.fp then
          a.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
          readReg a A64.Reg.fp = L.savedFpAddr
        else
          readReg a r = readReg a0 r

def CutRel (T : Ir.Types) (L : Layout) (c : Code) (f : Ir.FnId) (cs : CutSpec)
    (a0 : A64.State) (ir : Ir.State) (a : A64.State) : Prop :=
  match ir.frames with
  | [fr] =>
      fr.fn = f ∧
      fr.blk = cs.blk ∧
      fr.pos = 0 ∧
      fr.slots = [] ∧
      fr.dest = .none ∧
      a.pc = cs.pc ∧
      (L.entrySp.toNat : Int) + cs.spDelta = (a.sp.toNat : Int) ∧
      a.sp.toNat % 16 = 0 ∧
      L.Ok c ∧
      ir.mem.Ok ∧
      DisjointMem L ir.mem ∧
      CodeLoaded c a ∧
      CodeMatchesText c ir.mem ∧
      FrameMapped L a ∧
      MemAgree ir.mem a ∧
      CalleeSavedOk L a0 a ∧
      ∀ b ∈ cs.bindings,
        CutPlaceOk T L a b ∧
        ∃ (v : Ir.Val) (w : BitVec 64),
          fr.env[b.vid]? = some v ∧
          readPlace a b.place = some w ∧
          ValRepAt b.mode T b.ty v w
  | _ => False

def EntryRel (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) : Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block),
    M.head? f = some h ∧
    M.block? f 0 = some b0 ∧
    h.variadic = false ∧
    h.altstack = false ∧
    h.hasBody = true ∧
    b0.params.map Prod.snd = h.params ∧
    Ir.slotLays M.tab.types b0 = [] ∧
    h.params.length = args.length ∧
    h.params.length ≤ 8 ∧
    (∀ t ∈ h.params, isScalarTy M.tab.types t = true) ∧
    (∀ t, h.ret = some t → isScalarTy M.tab.types t = true) ∧
    c.inBounds (readReg a0 A64.Reg.lr) 1 = false ∧
    m0.Ok ∧
    L.Ok c ∧
    DisjointMem L m0 ∧
    CodeLoaded c a0 ∧
    CodeMatchesText c m0 ∧
    FrameMapped L a0 ∧
    MemAgree m0 a0 ∧
    a0.pc = c.base ∧
    a0.sp = L.entrySp ∧
    (∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val),
      h.params[k]? = some t →
      args[k]? = some v →
      ValRep M.tab.types t v (readReg a0 (BitVec.ofNat 5 k)))

def ExitRel (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (a0 : A64.State) (retVal : Option Ir.Val) (m' : Ir.Mem) (a' : A64.State) : Prop :=
  ∃ h : Ir.Head,
    M.head? f = some h ∧
    a'.pc = readReg a0 A64.Reg.lr ∧
    a'.sp = a0.sp ∧
    (∀ r ∈ calleeSavedRegs, readReg a' r = readReg a0 r) ∧
    m'.Ok ∧
    DisjointMem L m' ∧
    CodeLoaded c a' ∧
    CodeMatchesText c m' ∧
    FrameMapped L a' ∧
    MemAgree m' a' ∧
    match h.ret, retVal with
    | none, none => True
    | some t, some v => ValRep M.tab.types t v (readReg a' 0#5)
    | _, _ => False

def TrapRel (tenv : TrapEnv) (L : Layout) (c : Code) (a0 : A64.State)
    (k : Ir.TrapKind) (site : Option Nat) (m' : Ir.Mem) (aTerm : A64Term) : Prop :=
  m'.Ok ∧
  DisjointMem L m' ∧
  match aTerm with
  | .brk imm a' =>
      imm = BitVec.ofNat 16 (0x100 + trapKindCode k) ∧
      tenv.siteAt a'.pc = some (k, site) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .udf imm a' =>
      imm = 0#16 ∧
      tenv.siteAt a'.pc = some (k, site) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .callTrap handlerPc kBv siteBv a' =>
      tenv.handlerPc = some handlerPc ∧
      a'.pc = handlerPc ∧
      kBv = BitVec.ofNat 32 (trapKindCode k) ∧
      a'.readGpr 0#5 .w = kBv.setWidth 64 ∧
      a'.readGpr 1#5 .w = siteBv.setWidth 64 ∧
      (L.entrySp.toNat : Int) + L.frameMode.bodySpDelta = (a'.sp.toNat : Int) ∧
      CalleeSavedTrapOk L a0 a' ∧
      (∃ s : Nat, site = some s ∧ s < 2 ^ 32 ∧ siteBv = BitVec.ofNat 32 s) ∧
      CodeLoaded c a' ∧
      CodeMatchesText c m' ∧
      FrameMapped L a' ∧
      MemAgree m' a'
  | .ret _ => False

def FillAgreesAt (M : Ir.Module) (s : Ir.State) (a : A64.State) (fill : Ir.Raw) : Prop :=
  match s.frames with
  | fr :: _ =>
      match M.block? fr.fn fr.blk with
      | some b =>
          match b.insts[fr.pos]? with
          | some i =>
              if i.op == .load then
                let addr := (Ir.opnd {
                  fnAddr := fun _ => 0#64
                  fnAt := fun _ => none
                  strAddr := fun _ => 0#64
                  staticAddr := fun _ => 0#64
                  table := fun _ => 0#64
                  pure := fun _ _ _ => fun _ => 0
                  trap := fun _ _ _ => none
                  other := fun _ _ _ => fun _ => 0
                } M.tab fr.env (i.args.getD 0 (.int 0 none))).word
                let sz := (M.tab.types.lay (i.ty.getD 0)).size
                ∀ j : Nat, j < sz →
                  s.mem.byte (addr + BitVec.ofNat 64 j) = none →
                  ∃ bv : BitVec 8, a.mem (addr + BitVec.ofNat 64 j) = some bv ∧
                    fill j = UInt8.ofNat bv.toNat
              else True
          | none => True
      | none => True
  | [] => True

def AllLoadedBytesInit (M : Ir.Module) (s : Ir.State) : Prop :=
  match s.frames with
  | fr :: _ =>
      match M.block? fr.fn fr.blk with
      | some b =>
          match b.insts[fr.pos]? with
          | some i =>
              if i.op == .load then
                let addr := (Ir.opnd {
                  fnAddr := fun _ => 0#64
                  fnAt := fun _ => none
                  strAddr := fun _ => 0#64
                  staticAddr := fun _ => 0#64
                  table := fun _ => 0#64
                  pure := fun _ _ _ => fun _ => 0
                  trap := fun _ _ _ => none
                  other := fun _ _ _ => fun _ => 0
                } M.tab fr.env (i.args.getD 0 (.int 0 none))).word
                let sz := (M.tab.types.lay (i.ty.getD 0)).size
                ∀ j : Nat, j < sz →
                  (s.mem.byte (addr + BitVec.ofNat 64 j)).isSome = true
              else True
          | none => True
      | none => True
  | [] => True

def IrStepInit (W : Ir.World) (M : Ir.Module) (s s' : Ir.State) : Prop :=
  AllLoadedBytesInit M s ∧ ∃ c, Ir.step W.toFixed M c s = .next s'

inductive IrRunsInit (W : Ir.World) (M : Ir.Module) : Ir.State → Ir.State → Prop where
  | here (s : Ir.State) : IrRunsInit W M s s
  | more {s s' s'' : Ir.State} :
      IrStepInit W M s s' → IrRunsInit W M s' s'' → IrRunsInit W M s s''

def IrEndsInit (W : Ir.World) (M : Ir.Module) (s : Ir.State) (e : Ir.End) : Prop :=
  ∃ s' c, IrRunsInit W M s s' ∧ AllLoadedBytesInit M s' ∧ Ir.step W.toFixed M c s' = .fin e

end A64Leaf
