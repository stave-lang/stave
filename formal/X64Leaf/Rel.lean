import X64Leaf.Spec
import A64Leaf.Facts

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv Span regionSpan u8ToBv ValRep ValRepAt RepMode isScalarTy
  isNarrowSigned trapKindCode CodeMatchesText)

structure Layout where
  codeSpan : Span
  frameSpan : Span
  guardSpan : Span
  entrySp : BitVec 64
  frame : Frame
  thread : BitVec 64 := 0#64
  deriving DecidableEq, Repr

def Layout.at (L : Layout) (rel : Int) : BitVec 64 := L.entrySp + BitVec.ofInt 64 rel

structure Layout.Ok (L : Layout) (c : Code) : Prop where
  code : L.codeSpan = ⟨c.base, c.size, []⟩
  codeAlign : c.base.toNat % 16 = 0
  codeFits : L.codeSpan.fits64 = true
  frameFits : L.frameSpan.fits64 = true
  guardFits : L.guardSpan.fits64 = true
  codeFrame : L.codeSpan.disjoint L.frameSpan = true
  codeGuard : L.codeSpan.disjoint L.guardSpan = true
  frameGuard : L.frameSpan.disjoint L.guardSpan = true
  align : L.entrySp.toNat % 16 = 8
  frame : L.frame.ok = true
  size : L.frameSpan.size = L.frame.bytes
  holes : L.frameSpan.holes = L.frame.holes
  base : L.frameSpan.base.toNat + 24 + L.frame.locals = L.entrySp.toNat
  top : L.entrySp.toNat + 8 + L.frame.inn < 2 ^ 64

def DisjointMem (L : Layout) (m : Ir.Mem) : Prop :=
  ∀ r ∈ m.live,
    (regionSpan r).disjoint L.frameSpan = true ∧
    (regionSpan r).disjoint L.guardSpan = true ∧
    (r.kind ≠ .text → (regionSpan r).disjoint L.codeSpan = true)

def CodeLoaded (c : Code) (g : X64.MemFn) : Prop :=
  ∀ i : Nat, i < c.size → g (c.base + BitVec.ofNat 64 i) = c.readU8 (c.base + BitVec.ofNat 64 i)

def FrameMapped (L : Layout) (g : X64.MemFn) : Prop :=
  ∀ i : Nat, i < L.frameSpan.size → ∃ b : BitVec 8, g (L.frameSpan.base + BitVec.ofNat 64 i) = some b

def MemAgree (m : Ir.Mem) (g : X64.MemFn) : Prop :=
  ∀ r ∈ m.live, ∀ i : Nat, i < r.size →
    let addr := r.base + BitVec.ofNat 64 i
    (∃ b : BitVec 8, g addr = some b) ∧
    (∀ b : UInt8, m.byte addr = some b → g addr = some (u8ToBv b))

structure MemRel (L : Layout) (c : Code) (m : Ir.Mem) (g : X64.MemFn) : Prop where
  ok : m.Ok
  disjoint : DisjointMem L m
  code : CodeLoaded c g
  text : CodeMatchesText c m
  frame : FrameMapped L g
  agree : MemAgree m g
  thread : m.thread = L.thread

def retAddr (L : Layout) (a0 : X64.State) : BitVec 64 := (X64.load64 a0.mem L.entrySp).getD 0#64

structure SavedOk (L : Layout) (a0 a : X64.State) : Prop where
  ret : X64.load64 a.mem L.entrySp = some (retAddr L a0)
  rbpSlot : X64.load64 a.mem (L.at (-8)) = some (a0.gprs X64.Reg.rbp)
  rbp : a.gprs X64.Reg.rbp = L.at (-8)
  saved : ∀ p ∈ L.frame.saved, X64.load64 a.mem (L.at (Frame.slot p.2)) = some (a0.gprs p.1)
  kept : ∀ r ∈ savable, r ∉ L.frame.saved.map Prod.fst → a.gprs r = a0.gprs r

structure AtEntry (L : Layout) (a0 a : X64.State) : Prop where
  sp : a.gprs X64.Reg.rsp = L.entrySp
  ret : X64.load64 a.mem L.entrySp = some (retAddr L a0)
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r

structure AtBody (L : Layout) (a0 a : X64.State) : Prop where
  sp : a.gprs X64.Reg.rsp = L.at L.frame.bodySp
  saved : SavedOk L a0 a

inductive CutPlace where
  | reg (r : X64.Reg)
  | slot (below : Nat) (wd : X64.Width)
  | const (val : BitVec 64)
  | addr (rel : Int)
  | arg (off : Nat) (wd : X64.Width)
  deriving DecidableEq, Repr

def Frame.argHole (fr : Frame) (n k : Nat) : Option Nat :=
  A64Leaf.argHole (.leafFrame (16 + fr.locals) fr.holes) n k

def Frame.argPlace (fr : Frame) (n k : Nat) : Option CutPlace :=
  match fr.argHole n k with
  | some off => some (.addr (fr.low + (off : Int)))
  | none => argRegs[k]?.map .reg

def Layout.argWord (L : Layout) (a0 : X64.State) (n k : Nat) : Option (BitVec 64) :=
  match L.frame.argHole n k with
  | some off => some (L.at (L.frame.low + (off : Int)))
  | none => argRegs[k]?.map a0.gprs

theorem hole_none {fm : A64Leaf.FrameMode} {n k : Nat} (h : A64Leaf.argHole fm n k = none) (hk : k < n) : k < n - fm.holes.length := by
  unfold A64Leaf.argHole at h
  split at h
  · simp only [Option.map_eq_none_iff, List.getElem?_eq_none_iff] at h
    omega
  · omega

theorem argWord_some {L : Layout} {a0 : X64.State} {n k : Nat} (hk : k < n) (hn : n ≤ argRegs.length + L.frame.holes.length) :
    ∃ w, L.argWord a0 n k = some w := by
  unfold Layout.argWord
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    have hk' : k < argRegs.length := by
      have h : k < n - L.frame.holes.length := hole_none h hk
      omega
    exact ⟨_, by rw [List.getElem?_eq_getElem hk']; rfl⟩

theorem argWord_plain {L : Layout} (h : L.frame.holes = []) (a0 : X64.State) (n k : Nat) :
    L.argWord a0 n k = argRegs[k]?.map a0.gprs := by
  unfold Layout.argWord Frame.argHole
  rw [A64Leaf.argHole_plain (by rw [h]; rfl)]

theorem argPlace_plain {fr : Frame} (h : fr.holes = []) (n k : Nat) : fr.argPlace n k = argRegs[k]?.map .reg := by
  unfold Frame.argPlace Frame.argHole
  rw [A64Leaf.argHole_plain (by rw [h]; rfl)]

structure CutBinding where
  vid : Ir.Vid
  ty : Ir.Ty
  place : CutPlace
  mode : RepMode
  deriving DecidableEq, Repr

structure CutSpec where
  blk : Ir.Bid
  pc : BitVec 64
  bindings : List CutBinding
  facts : List A64Leaf.SymCond := []
  deriving DecidableEq, Repr

def readPlace (L : Layout) (a : X64.State) (p : CutPlace) : Option (BitVec 64) :=
  match p with
  | .reg r => some (a.gprs r)
  | .slot below wd => X64.load a.mem wd (L.at (Frame.slot below))
  | .const v => some v
  | .addr rel => some (L.at rel)
  | .arg off wd => X64.load a.mem wd (L.at (Frame.arg off))

def BindingHolds (T : Ir.Types) (L : Layout) (a : X64.State) (e : Ir.Env) (b : CutBinding) : Prop :=
  ∃ (v : Ir.Val) (x : BitVec 64), e[b.vid]? = some v ∧ readPlace L a b.place = some x ∧ ValRepAt b.mode T b.ty v x

structure CutRelX64 (T : Ir.Types) (L : Layout) (c : Code) (f : Ir.FnId) (cs : CutSpec)
    (a0 : X64.State) (ir : Ir.State) (a : X64.State) : Prop where
  layout : L.Ok c
  frame : ∃ e : Ir.Env, ir.frames = [⟨f, cs.blk, 0, e, [], .none⟩] ∧ ∀ b ∈ cs.bindings, BindingHolds T L a e b
  facts : ∀ fr ∈ ir.frames, A64Leaf.FactsHold cs.facts fr.env
  pc : a.rip = cs.pc
  mem : MemRel L c ir.mem a.mem
  entry : cs.blk = 0 → AtEntry L a0 a
  body : cs.blk ≠ 0 → AtBody L a0 a
  fs : a.fs = L.thread

structure EntryHead (M : Ir.Module) (f : Ir.FnId) (L : Layout) (args : List Ir.Val) (a0 : X64.State)
    (h : Ir.Head) (b0 : Ir.Block) : Prop where
  head : M.head? f = some h
  block : M.block? f 0 = some b0
  variadic : h.variadic = false
  altstack : h.altstack = false
  hasBody : h.hasBody = true
  params : b0.params.map Prod.snd = h.params
  slots : Ir.slotLays M.tab.types b0 = []
  count : h.params.length = args.length
  few : h.params.length ≤ argRegs.length + L.frame.holes.length
  scalar : ∀ t ∈ h.params, isScalarTy M.tab.types t = true
  scalarRet : ∀ t, h.ret = some t → isScalarTy M.tab.types t = true
  args : ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64),
    h.params[k]? = some t → args[k]? = some v → L.argWord a0 h.params.length k = some w → ValRep M.tab.types t v w

theorem entry_head {M : Ir.Module} {f : Ir.FnId} {L L' : Layout} {args : List Ir.Val} {a0 : X64.State} (h1 : L'.frame = L.frame)
    (h2 : L'.entrySp = L.entrySp) (H : ∃ h b0, EntryHead M f L args a0 h b0) : ∃ h b0, EntryHead M f L' args a0 h b0 := by
  obtain ⟨h, b, H⟩ := H
  refine ⟨h, b, H.head, H.block, H.variadic, H.altstack, H.hasBody, H.params, H.slots, H.count, by rw [h1]; exact H.few, H.scalar,
    H.scalarRet, fun k t v w ht hv hw => H.args k t v w ht hv ?_⟩
  rw [← hw]
  unfold Layout.argWord Layout.at
  rw [h1, h2]

structure EntryRelX64 (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State) : Prop where
  head : ∃ h b0, EntryHead M f L args a0 h b0
  layout : L.Ok c
  mem : MemRel L c m0 a0.mem
  pc : a0.rip = c.base
  sp : a0.gprs X64.Reg.rsp = L.entrySp
  retOut : c.inBounds (retAddr L a0) 1 = false
  fs : a0.fs = L.thread

structure ExitRelX64 (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (a0 : X64.State) (v : Option Ir.Val) (m : Ir.Mem) (a : X64.State) : Prop where
  pc : a.rip = retAddr L a0
  sp : a.gprs X64.Reg.rsp = a0.gprs X64.Reg.rsp + 8#64
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r
  mem : MemRel L c m a.mem
  value : ∃ h : Ir.Head, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => ValRep M.tab.types t v (a.gprs X64.Reg.rax)
    | _, _ => False
  fs : a.fs = L.thread

structure ExitAtX64 (rr : X64.Reg) (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code)
    (a0 : X64.State) (v : Option Ir.Val) (m : Ir.Mem) (a : X64.State) : Prop where
  pc : a.rip = retAddr L a0
  sp : a.gprs X64.Reg.rsp = a0.gprs X64.Reg.rsp + 8#64
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r
  mem : MemRel L c m a.mem
  value : ∃ h : Ir.Head, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => ValRep M.tab.types t v (a.gprs rr)
    | _, _ => False
  fs : a.fs = L.thread

theorem exitAt_rax {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {a0 : X64.State} {v : Option Ir.Val}
    {m : Ir.Mem} {a : X64.State} : ExitAtX64 X64.Reg.rax M f L c a0 v m a ↔ ExitRelX64 M f L c a0 v m a :=
  ⟨fun h => ⟨h.pc, h.sp, h.regs, h.mem, h.value, h.fs⟩, fun h => ⟨h.pc, h.sp, h.regs, h.mem, h.value, h.fs⟩⟩

def TrapAt (tenv : TrapEnv) (L : Layout) (a0 : X64.State) (k : Ir.TrapKind) (site : Option Nat) : Term → Prop
  | .ud2 a => tenv.siteAt a.rip = some (k, site)
  | .call a => tenv.handlerPc = some a.rip ∧
      a.gprs X64.Reg.rdi = BitVec.ofNat 64 (trapKindCode k) ∧
      (∃ n : Nat, site = some n ∧ n < 2 ^ 32 ∧ a.gprs X64.Reg.rsi = BitVec.ofNat 64 n) ∧
      a.gprs X64.Reg.rsp = L.at (L.frame.bodySp - 8) ∧
      SavedOk L a0 a

def Term.state : Term → X64.State
  | .ud2 s => s
  | .call s => s

structure TrapRelX64 (tenv : TrapEnv) (L : Layout) (c : Code) (a0 : X64.State)
    (k : Ir.TrapKind) (site : Option Nat) (m : Ir.Mem) (t : Term) : Prop where
  place : TrapAt tenv L a0 k site t
  mem : MemRel L c m t.state.mem
  fs : t.state.fs = L.thread

end X64Leaf
