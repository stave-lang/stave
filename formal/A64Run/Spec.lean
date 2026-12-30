import A64Run.Tls

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

abbrev Mem := BitVec 64 → Option (BitVec 8)

inductive Val where
  | w (v : BitVec 32)
  | x (v : BitVec 64)
  deriving DecidableEq, Repr

namespace Val

def wd : Val → Width
  | .w _ => .w
  | .x _ => .x

def at32 : Val → BitVec 32
  | .w v => v
  | .x v => v.setWidth 32

def at64 : Val → BitVec 64
  | .w v => v.setWidth 64
  | .x v => v

end Val

def step (s : State) : StepOut :=
  if !isAligned s.pc 4 then
    .fault .pcAlign s
  else
    match s.readU32 s.pc with
    | none => .fault (.memUnmapped s.pc) s
    | some w =>
      match decode w with
      | none => .unmodeled w s
      | some i => execInstr s w i

theorem step_eq {s : State} (h : ∀ w, s.readU32 s.pc = some w → decode w = none → decodeVec w = none ∧ decodeQuad w = none) :
    step s = A64.step s := by
  unfold step A64.step
  split
  · rfl
  · cases hr : s.readU32 s.pc with
    | none => simp only
    | some w =>
      cases hd : decode w with
      | none => simp only [hd, (h w hr hd).1, (h w hr hd).2]
      | some i => simp only [hd]

def next1 (s : State) : Option State :=
  match step s with
  | .next t => some t
  | .ask (.pac (.bti _)) t => some (advance t)
  | .ask (.pac .paciasp) t => some (advance t)
  | .ask (.pac .autiasp) t => some (advance t)
  | .ask (.barrier _) t => some (advance t)
  | .ask (.hint _) t => some (advance t)
  | .ask (.prefetch _ _) t => some (advance t)
  | .ask (.clrex _) t => some (advance t)
  | .ask (.atomic ..) t | .fault (.memAlign _) t => stepAtom t
  | .unmodeled w t => execY w t
  | _ => none

def runN : Nat → State → Option State
  | 0, s => some s
  | k + 1, s => (next1 s).bind (runN k)

theorem step_tp (s : State) : outTp (step s) = tpOf s := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact instr_tp _ _ _

theorem next1_tp {s t : State} (h : next1 s = some t) : tpOf t = tpOf s := by
  have h1 := step_tp s
  unfold next1 at h
  split at h <;> rename_i h2 <;> first | (rw [h2] at h1) | skip
  all_goals first
    | (cases h; done)
    | (cases h; exact h1)
    | (cases h; exact (tp_advance _).trans h1)
    | exact (stepAtom_tp h).trans h1
    | exact (execY_tp h).trans h1

theorem runN_tp {k : Nat} : ∀ {s t : State}, runN k s = some t → tpOf t = tpOf s := by
  induction k with
  | zero => intro s t h; cases h; rfl
  | succ k ih =>
    intro s t h
    unfold runN at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨s', h1, h2⟩ := h
    exact (ih h2).trans (next1_tp h1)

def wordAt (m : Mem) (a : BitVec 64) : Option (BitVec 32) :=
  State.readU32 { State.empty with mem := m } a

def gpr (s : State) (r : Nat) : BitVec 64 :=
  if h : r < 31 then s.gprs ⟨r, h⟩ else 0#64

def low64 (s : State) (r : Nat) : BitVec 64 := (vreg s (BitVec.ofNat 5 r)).setWidth 64

def keyReg (s : State) (k : Nat) : BitVec 64 := if k < 64 then gpr s k else low64 s (k - 64)

def dwordAt (m : Mem) (a : BitVec 64) : Option (BitVec 64) :=
  State.readU64 { State.empty with mem := m } a

inductive LoMem where
  | ldr (mw : MemWidth) (signed : Bool) (w : Width)
  | str (mw : MemWidth) (w : Width)
  | fldr
  | fstr
  deriving DecidableEq, Repr

inductive Slot where
  | word (w : BitVec 32)
  | call (k : Nat)
  | page (rd : Reg) (k : Nat)
  | loadD (rt rn : Reg) (k : Nat)
  | loadQ (rt rn : Reg) (k : Nat)
  | tail (k : Nat)
  | addLo (rd rn : Reg) (k : Nat)
  | adrAt (rd : Reg) (k : Nat)
  | memLo (op : LoMem) (rt rn : Reg) (k : Nat)
  | litAt (op : LoMem) (rt : Reg) (k : Nat)
  | tabLo (rd rn : Reg) (k : Nat) (mw : MemWidth) (rel : Bool) (ents : List Nat)
  | tls (hi : Bool) (rd rn : Reg) (k : Nat)
  | gotLo (rt rn : Reg) (g k : Nat)
  deriving DecidableEq, Repr

def pcOf (base : BitVec 64) (i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * i)

def pageOf (a : BitVec 64) : BitVec 64 := a &&& ~~~0xfff#64

def EntryAt (img : Mem) (mw : MemWidth) (a : BitVec 64) (v : BitVec 64) : Prop :=
  match mw with
  | .b => img a = some (v.setWidth 8) ∧ v.toNat < 2 ^ 8
  | .h => State.readU16 { State.empty with mem := img } a = some (v.setWidth 16) ∧ v.toNat < 2 ^ 16
  | .w => wordAt img a = some (v.setWidth 32) ∧ v.toNat < 2 ^ 32
  | .x => dwordAt img a = some v

def TableAt (img : Mem) (here at_ : BitVec 64) (mw : MemWidth) (rel : Bool) (ents : List Nat) : Prop :=
  ∀ i e, ents[i]? = some e →
    if rel then ∃ v : BitVec 32, wordAt img (at_ + BitVec.ofNat 64 (4 * i)) = some v ∧ at_ + v.signExtend 64 = here + BitVec.ofNat 64 e
    else EntryAt img mw (at_ + BitVec.ofNat 64 (mw.bytes * i)) (BitVec.ofNat 64 e)

def SlotAt (img : Mem) (callee data : Nat → BitVec 64) (a : BitVec 64) : Slot → Prop
  | .word w => wordAt img a = some w
  | .call k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.bl imm) ∧
      a + (imm.signExtend 64 <<< 2) = callee k
  | .page rd k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.adrp rd imm) ∧
      pageOf a + (imm.signExtend 64 <<< 12) = pageOf (data k)
  | .loadD rt rn k => ∃ w imm, wordAt img a = some w ∧ decode w = none ∧
      decodeDM w = some (.ldr rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< 3 = data k &&& 0xfff#64
  | .loadQ rt rn k => ∃ w, ∃ off : BitVec 64, wordAt img a = some w ∧ decode w = none ∧ decodeDM w = none ∧
      decodeV w = some (.ldq rt rn off) ∧ off = data k &&& 0xfff#64 ∧ data (k + 1) = data k + 8#64
  | .tail k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.b imm) ∧
      a + (imm.signExtend 64 <<< 2) = callee k
  | .addLo rd rn k => ∃ w, ∃ imm : BitVec 12, wordAt img a = some w ∧
      decode w = some (.addSubImm .add .x rd rn imm false) ∧ imm.setWidth 64 = data k &&& 0xfff#64
  | .adrAt rd k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.adr rd imm) ∧
      a + imm.signExtend 64 = data k
  | .memLo op rt rn k =>
    match op with
    | .ldr mw false wd => wd = mw.toWidth ∧ ∃ w imm, wordAt img a = some w ∧
        decode w = some (.ldr mw rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< mw.scale = data k &&& 0xfff#64
    | .ldr mw true wd => ∃ w imm, wordAt img a = some w ∧
        decode w = some (.ldrs mw wd rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< mw.scale = data k &&& 0xfff#64
    | .str mw wd => wd = mw.toWidth ∧ ∃ w imm, wordAt img a = some w ∧
        decode w = some (.str mw rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< mw.scale = data k &&& 0xfff#64
    | .fldr => ∃ w imm, wordAt img a = some w ∧ decode w = none ∧
        decodeDM w = some (.ldr rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< 3 = data k &&& 0xfff#64
    | .fstr => ∃ w imm, wordAt img a = some w ∧ decode w = none ∧
        decodeDM w = some (.str rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< 3 = data k &&& 0xfff#64
  | .litAt op rt k =>
    match op with
    | .ldr .w false .w => ∃ w imm, wordAt img a = some w ∧
        decode w = some (.ldrLit .w rt imm) ∧ a + (imm.signExtend 64 <<< 2) = data k
    | .ldr .x false .x => ∃ w imm, wordAt img a = some w ∧
        decode w = some (.ldrLit .x rt imm) ∧ a + (imm.signExtend 64 <<< 2) = data k
    | .ldr .w true .x => ∃ w imm, wordAt img a = some w ∧
        decode w = some (.ldrswLit rt imm) ∧ a + (imm.signExtend 64 <<< 2) = data k
    | _ => False
  | .tabLo rd rn k mw rel ents => (∃ w, ∃ imm : BitVec 12, wordAt img a = some w ∧
      decode w = some (.addSubImm .add .x rd rn imm false) ∧ imm.setWidth 64 = data k &&& 0xfff#64) ∧ TableAt img a (data k) mw rel ents
  | .tls hi rd rn _ => ∃ w imm, wordAt img a = some w ∧ decode w = some (.addSubImm .add .x rd rn imm hi)
  | .gotLo rt rn g k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.ldr .x rt (.unsignedOff rn imm)) ∧
      imm.setWidth 64 <<< 3 = data g &&& 0xfff#64 ∧ dwordAt img (data g) = some (data k)

def BlobAt (img : Mem) (bs : List (BitVec 8)) (base : BitVec 64) : Prop :=
  base.toNat + bs.length ≤ 2 ^ 64 ∧ ∀ j b, bs[j]? = some b → img (base + BitVec.ofNat 64 j) = some b

def readBlobU16 (bs : List (BitVec 8)) (off : Nat) : Option (BitVec 16) := do
  let b0 ← bs[off]?
  let b1 ← bs[off + 1]?
  pure ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16)

def readBlobU32 (bs : List (BitVec 8)) (off : Nat) : Option (BitVec 32) := do
  let b0 ← bs[off]?
  let b1 ← bs[off + 1]?
  let b2 ← bs[off + 2]?
  let b3 ← bs[off + 3]?
  pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b0.setWidth 32)

def readBlobU64 (bs : List (BitVec 8)) (off : Nat) : Option (BitVec 64) := do
  let lo ← readBlobU32 bs off
  let hi ← readBlobU32 bs (off + 4)
  pure ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64)

def readBlobRaw (bs : List (BitVec 8)) (mw : MemWidth) (signed : Bool) (w : Width) (off : Nat) : Option (BitVec 64) :=
  match signed, mw with
  | false, .b => bs[off]?.map (·.setWidth 64)
  | false, .h => (readBlobU16 bs off).map (·.setWidth 64)
  | false, .w => (readBlobU32 bs off).map (·.setWidth 64)
  | false, .x => readBlobU64 bs off
  | true, .b => bs[off]?.map fun v => State.maskWidth w (v.signExtend 64)
  | true, .h => (readBlobU16 bs off).map fun v => State.maskWidth w (v.signExtend 64)
  | true, .w => (readBlobU32 bs off).map fun v => State.maskWidth w (v.signExtend 64)
  | true, .x => readBlobU64 bs off

def readBlob (bs : List (BitVec 8)) (mw : MemWidth) (signed : Bool) (w : Width) (off : Nat) : Option (BitVec w.bits) :=
  (readBlobRaw bs mw signed w off).map fun v =>
    match w with
    | .w => v.setWidth 32
    | .x => v

def Placed (img : Mem) (base : BitVec 64) (code : List Slot) (callee : Nat → BitVec 64)
    (data : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  ∀ i sl, code[i]? = some sl → SlotAt img callee data (pcOf base i) sl

def Holds (img : Mem) (vals : List (BitVec 64)) (data : Nat → BitVec 64) : Prop :=
  ∀ k v, vals[k]? = some v → dwordAt img (data k) = some v

theorem holds_nil {img : Mem} {data : Nat → BitVec 64} : Holds img [] data :=
  fun _ _ h => by cases h

def roBase : Nat := 2 ^ 32

def roKind : MemWidth → Bool → Width → Nat
  | .b, false, _ => 0
  | .h, false, _ => 1
  | .w, false, _ => 2
  | .x, false, _ => 3
  | .b, true, .w => 4
  | .b, true, .x => 5
  | .h, true, .w => 6
  | .h, true, .x => 7
  | .w, true, .x => 8
  | .w, true, .w => 2
  | .x, true, .x => 3
  | .x, true, .w => 2

def roDecodeKind : Nat → Option (MemWidth × Bool × Width)
  | 0 => some (.b, false, .w)
  | 1 => some (.h, false, .w)
  | 2 => some (.w, false, .w)
  | 3 => some (.x, false, .x)
  | 4 => some (.b, true, .w)
  | 5 => some (.b, true, .x)
  | 6 => some (.h, true, .w)
  | 7 => some (.h, true, .x)
  | 8 => some (.w, true, .x)
  | _ => none

def roId (b : Nat) (mw : MemWidth) (signed : Bool) (w : Width) : Nat :=
  roBase + b * 16 + roKind mw signed w

def lookupRMap : List (Nat × Nat × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (k, b, off) :: t, q => if k = q then some (b, off) else lookupRMap t q

def RMapOk (blobs : List (List (BitVec 8))) (img : Mem) (rbase : Nat → BitVec 64)
    (rmap : List (Nat × Nat × Nat)) (data : Nat → BitVec 64) : Prop :=
  (∀ b bs, blobs[b]? = some bs → BlobAt img bs (rbase b)) ∧
  (∀ k b off, (k, b, off) ∈ rmap → data k = rbase b + BitVec.ofNat 64 off)

theorem rmapOk_nil {img : Mem} {rbase data : Nat → BitVec 64} : RMapOk [] img rbase [] data :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩

theorem lookupRMap_mem {rmap : List (Nat × Nat × Nat)} {k b off : Nat} (h : lookupRMap rmap k = some (b, off)) :
    (k, b, off) ∈ rmap := by
  induction rmap with
  | nil => cases h
  | cons p t ih =>
    obtain ⟨k', b', off'⟩ := p
    unfold lookupRMap at h
    split at h
    · rename_i heq
      cases h
      rw [heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

def bottom (sp : BitVec 64) (depth : Nat) : BitVec 64 :=
  sp - BitVec.ofNat 64 depth

def InStack (sp : BitVec 64) (depth : Nat) (a : BitVec 64) : Prop :=
  (a - bottom sp depth).toNat < depth

structure Pre (img : Mem) (entry : BitVec 64) (depth : Nat) (s : State) : Prop where
  pc : s.pc = entry
  pcAligned : entry.toNat % 4 = 0
  spAligned : s.sp.toNat % 16 = 0
  code : ∀ a b, img a = some b → s.mem a = some b
  apart : ∀ a b, img a = some b → ¬ InStack s.sp depth a
  stack : ∀ a, InStack s.sp depth a → (s.mem a).isSome

structure Post (depth : Nat) (keep : List Nat) (s t : State) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ keep → gpr t r = gpr s r
  fregs : ∀ r, r ∈ keep → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  mem : ∀ a, ¬ InStack s.sp depth a → t.mem a = s.mem a
  mapped : ∀ a, (s.mem a).isSome → (t.mem a).isSome

def ArgAt (s : State) (i : Nat) : Val → Prop
  | .w v => (keyReg s i).setWidth 32 = v
  | .x v => keyReg s i = v

def ArgsAt (s : State) (as : List Val) (locs : List Nat := []) : Prop :=
  ∀ i v, as[i]? = some v → ArgAt s (locs.getD i i) v

def ResAt (t : State) : (w : Width) → BitVec w.bits → (fret : Bool := false) → Prop
  | .w, r, false => (gpr t 0).setWidth 32 = r
  | .x, r, false => gpr t 0 = r
  | .w, r, true => (low64 t 0).setWidth 32 = r
  | .x, r, true => low64 t 0 = r

def Returns (depth : Nat) (keep : List Nat) (rw : Width) (s : State) (r : BitVec rw.bits)
    (fret : Bool := false) : Prop :=
  ∃ k t, runN k s = some t ∧ ResAt t rw r fret ∧ Post depth keep s t

def Forever (s : State) : Prop :=
  ∀ k, (runN k s).isSome = true

structure Sig where
  args : List Width
  ret : Width
  depth : Nat
  keep : List Nat
  exact : Bool
  locs : List Nat := []
  fret : Bool := false
  deriving DecidableEq, Repr

def Sig.key (g : Sig) (i : Nat) : Nat := g.locs.getD i i

def Meets (img : Mem) (entry : BitVec 64) (g : Sig) (den : List Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ s as, Pre img entry g.depth s → as.map Val.wd = g.args → ArgsAt s as g.locs →
    (∀ r, den as = some r → Returns g.depth g.keep g.ret s r g.fret) ∧
    (g.exact = true → den as = none → Forever s)

def calleeSaved : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

end A64Run
