import A64Leaf.Map
import A64Leaf.Rel
import A64.Quad

set_option autoImplicit false

namespace A64Leaf.Mac

open A64 (Reg Instr AddrMode PairAddrMode)

def baseOf : AddrMode → List Reg × List Reg
  | .unsignedOff b _ | .unscaledOff b _ => ([], [b])
  | .preIdx b _ | .postIdx b _ => ([b], [b])
  | .regOff b i _ _ => ([], [b, i])

def pairOf : PairAddrMode → List Reg × List Reg
  | .off b _ => ([], [b])
  | .preIdx b _ | .postIdx b _ => ([b], [b])

def load (to : List Reg) (at_ : List Reg × List Reg) : List Reg × List Reg := (to ++ at_.1, at_.2)

def store (what : List Reg) (at_ : List Reg × List Reg) : List Reg × List Reg := (at_.1, what ++ at_.2)

def regs : Instr → List Reg × List Reg
  | .movWide _ _ rd _ _ | .adr rd _ | .adrp rd _ | .ldrLit _ rd _ | .ldrswLit rd _ | .mrs rd _ => ([rd], [])
  | .addSubImm _ _ rd rn _ _ | .logicImm _ _ rd rn _ _ _ | .bitfield _ _ rd rn _ _ _ | .bitOp _ _ rd rn => ([rd], [rn])
  | .addSubReg _ _ rd rn rm _ _ | .addSubExt _ _ rd rn rm _ _ | .logicReg _ _ rd rn rm _ _ | .extr _ rd rn rm _ _ | .shiftReg _ _ rd rn rm
  | .smulh rd rn rm | .umulh rd rn rm | .udiv _ rd rn rm | .sdiv _ rd rn rm | .condSel _ _ rd rn rm _ => ([rd], [rn, rm])
  | .madd _ rd rn rm ra | .msub _ rd rn rm ra | .smaddl rd rn rm ra | .smsubl rd rn rm ra | .umaddl rd rn rm ra | .umsubl rd rn rm ra =>
    ([rd], [rn, rm, ra])
  | .condCmpReg _ _ rn rm _ _ => ([], [rn, rm])
  | .condCmpImm _ _ rn _ _ _ | .cbz _ rn _ | .cbnz _ rn _ | .tbz rn _ _ | .tbnz rn _ _ | .br rn | .blr rn | .ret rn | .msr _ rn
  | .cacheOp _ _ _ _ rn | .tlbOp _ _ _ rn => ([], [rn])
  | .ldr _ rt at_ | .ldrs _ _ rt at_ => load [rt] (baseOf at_)
  | .str _ rt at_ => store [rt] (baseOf at_)
  | .ldp _ rt1 rt2 at_ => load [rt1, rt2] (pairOf at_)
  | .stp _ rt1 rt2 at_ => store [rt1, rt2] (pairOf at_)
  | .prfm _ at_ => baseOf at_
  | .ldar _ rt rn | .ldaxr _ rt rn => ([rt], [rn])
  | .stlr _ rt rn => ([], [rt, rn])
  | .stlxr _ rs rt rn => ([rs], [rt, rn])
  | .lse _ _ _ rs rt rn => ([rt], [rs, rn])
  | .cas _ _ rs rt rn => ([rs], [rt, rn])
  | .pac (.xpaci rd) => ([rd], [rd])
  | .b _ | .bl _ | .bCond _ _ | .clrex _ | .barrier _ | .hint _ | .pac _ | .msrImm _ _ _ | .svc _ | .hvc _ | .smc _ | .brk _ | .eret
  | .udf _ => ([], [])

def vecRegs : A64.VecInstr → List Reg × List Reg
  | .fmovSW _ rn | .fmovDX _ rn => ([], [rn])
  | .fmovWS rd _ => ([rd], [])
  | .cnt8b _ _ | .addv8b _ _ => ([], [])

def quadRegs (q : A64.QuadInstr) : List Reg × List Reg := (if q.post then [q.base] else [], [q.base])

def wordRegs (w : BitVec 32) : List Reg × List Reg :=
  match A64.decode w with
  | some i => regs i
  | none => match A64.decodeVec w with
    | some v => vecRegs v
    | none => match A64.decodeQuad w with
      | some q => quadRegs q
      | none => ([], [])

def special : Instr → Option String
  | .svc _ => some "is svc: only libSystem talks to the kernel"
  | .mrs _ .tpidr_el0 | .msr .tpidr_el0 _ => some "names tpidr_el0: the kernel changes it"
  | _ => none

def fault (w : BitVec 32) : Option String :=
  if (wordRegs w).1.contains 18#5 || (wordRegs w).2.contains 18#5 then some "names x18: the kernel changes it"
  else if (wordRegs w).1.contains 28#5 then some "writes x28: the block of the thread is there"
  else (A64.decode w).bind special

def faults (c : Code) : List (BitVec 64 × String) :=
  (List.range (c.size / 4)).filterMap fun k =>
    ((c.readU32 (c.base + BitVec.ofNat 64 (4 * k))).bind fault).map fun s => (c.base + BitVec.ofNat 64 (4 * k), s)

def clean (c : Code) : Bool :=
  (List.range (c.size / 4)).all fun k => ((c.readU32 (c.base + BitVec.ofNat 64 (4 * k))).bind fault).isNone

structure Tame (w : BitVec 32) : Prop where
  x18 : 18#5 ∉ (wordRegs w).1 ∧ 18#5 ∉ (wordRegs w).2
  x28 : 28#5 ∉ (wordRegs w).1
  svc : ∀ n, A64.decode w ≠ some (.svc n)
  tpidr : (∀ r, A64.decode w ≠ some (.mrs r .tpidr_el0)) ∧ ∀ r, A64.decode w ≠ some (.msr .tpidr_el0 r)

theorem fault_none {w : BitVec 32} (h : fault w = none) : Tame w := by
  unfold fault at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  simp only [Bool.or_eq_true, not_or, List.contains_iff_mem] at h1 h2
  refine ⟨h1, h2, fun n e => ?_, fun r e => ?_, fun r e => ?_⟩ <;>
    (rw [e] at h; exact absurd (show some _ = none from h) (fun h => nomatch h))

theorem size_eq (c : Code) : c.size = c.bytes.size := rfl

theorem read_place {c : Code} {pc : BitVec 64} {w : BitVec 32} (hb : c.base.toNat % 4 = 0) (h : c.readU32 pc = some w) :
    ∃ k, k < c.size / 4 ∧ pc = c.base + BitVec.ofNat 64 (4 * k) := by
  unfold Code.readU32 at h
  split at h
  · cases h
  rename_i h1
  have h1 : pc.toNat % 4 = 0 := by simpa using h1
  have hin : ∀ x : BitVec 64, ∀ b, c.readU8 x = some b → c.base.toNat ≤ x.toNat ∧ x.toNat < c.base.toNat + c.size := by
    intro x b hx
    unfold Code.readU8 at hx
    split at hx
    · rename_i h2
      rw [size_eq]
      omega
    · cases hx
  cases h0 : c.readU8 pc with
  | none => simp [h0] at h
  | some b0 =>
    cases h3 : c.readU8 (pc + 3#64) with
    | none => simp [h3] at h
    | some b3 =>
      have h4 := hin _ _ h0
      have h5 := hin _ _ h3
      have h6 := pc.isLt
      have h7 : (pc + 3#64).toNat = pc.toNat + 3 := by
        rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl]
        omega
      refine ⟨(pc.toNat - c.base.toNat) / 4, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

theorem clean_word {c : Code} (hb : c.base.toNat % 4 = 0) (h : clean c = true) {pc : BitVec 64} {w : BitVec 32}
    (hw : c.readU32 pc = some w) : Tame w := by
  obtain ⟨k, hk, rfl⟩ := read_place hb hw
  have h1 : ((c.readU32 (c.base + BitVec.ofNat 64 (4 * k))).bind fault).isNone = true :=
    List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hw] at h1
  exact fault_none (Option.isNone_iff_eq_none.mp h1)

def fits (t : String) (c : Code) : Bool := isLeafTarget t && (!inX28 t || clean c)

def reason (t : String) (c : Code) : String :=
  match isLeafTarget t, faults c with
  | true, (pc, s) :: _ => s!"{t}: the instruction at 0x{String.ofList (Nat.toDigits 16 pc.toNat)} {s}"
  | _, _ => t

theorem fits_clean {t : String} {c : Code} (h : fits t c = true) (hx : inX28 t = true) : clean c = true := by
  unfold fits at h
  rw [hx] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

theorem fits_tame {t : String} {c : Code} (hb : c.base.toNat % 4 = 0) (h : fits t c = true) (hx : inX28 t = true) {pc : BitVec 64} {w : BitVec 32}
    (hw : c.readU32 pc = some w) : Tame w := clean_word hb (fits_clean h hx) hw

def guarded {α : Type} (M : Ir.Module) (c : Code) (k : Unit → Except Refusal α) : Except Refusal α :=
  if fits M.tab.target c then k () else .error (.badTarget (reason M.tab.target c))

theorem guarded_ok {α : Type} {M : Ir.Module} {c : Code} {k : Unit → Except Refusal α} {x : α} (h : guarded M c k = .ok x) :
    fits M.tab.target c = true ∧ k () = .ok x := by
  unfold guarded at h
  split at h
  · rename_i h1
    exact ⟨h1, h⟩
  · cases h

structure Stub where
  addr : BitVec 64
  name : String
  library : String
  deriving DecidableEq, Repr

def parseStubs (txt : String) : Except String (List Stub) :=
  let rec go (last : Nat) (acc : List Stub) : List String → Except String (List Stub)
    | [] => .ok acc.reverse
    | [""] => .ok acc.reverse
    | l :: ls => match l.splitOn " " with
      | "stub" :: a :: name :: lib :: more =>
        match parseHexBv64 a with
        | none => .error s!"bad address: {l}"
        | some bv =>
          if name.isEmpty then .error s!"a stub without a name: {l}"
          else if acc.any (·.name == name) then .error s!"two stubs of one name: {l}"
          else if bv.toNat ≤ last then .error s!"the stubs are not in the order of their addresses: {l}"
          else go bv.toNat (⟨bv, name, " ".intercalate (lib :: more)⟩ :: acc) ls
      | _ => .error s!"unknown line: {l}"
  match txt.splitOn "\n" with
  | "stave.stubs 1" :: ls => go 0 [] ls
  | _ => .error "the first line is not stave.stubs 1"

def cName (h : Ir.Head) : String := h.symbol.getD h.path

def otherLibrary (M : Ir.Module) (stubs : List Stub) : Option String :=
  (List.range M.fns.size).findSome? fun f => (M.head? f).bind fun h => if h.hasBody then none else
    (stubs.find? (·.name == cName h)).bind fun s => if h.library == some s.library then none
      else some s!"the stub of {s.name} is for {s.library}, the IR says {h.library.getD "no library"}"

def tableFault (M : Ir.Module) (text : Code) (stubs : List Stub) : Option String :=
  if inX28 M.tab.target then
    match stubs.find? fun s => text.inBounds s.addr 1 with
    | some s => some s!"the stub of {s.name} at 0x{String.ofList (Nat.toDigits 16 s.addr.toNat)} lies in the text"
    | none => otherLibrary M stubs
  else if stubs.isEmpty then none
  else some s!"{M.tab.target} has no stubs of C functions"

def cNames (M : Ir.Module) : List String :=
  (List.range M.fns.size).filterMap fun f => (M.head? f).bind fun h => if h.hasBody then none else some (cName h)

def cCallees (M : Ir.Module) (f : Ir.FnId) : List String :=
  match M.body? f with
  | none => []
  | some bs => (bs.toList.flatMap fun b => b.insts.toList.filterMap fun i => match i.op with
    | .call g => (M.head? g).bind fun h => if h.hasBody then none else some (cName h)
    | _ => none).eraseDups

def leads (pc : BitVec 64) : Instr → Option (BitVec 64)
  | .b i | .bl i => some (pc + (i.signExtend 64 <<< 2))
  | .bCond _ i | .cbz _ _ i | .cbnz _ _ i => some (pc + (i.signExtend 64 <<< 2))
  | .tbz _ _ i | .tbnz _ _ i => some (pc + (i.signExtend 64 <<< 2))
  | _ => none

def target? (c : Code) (pc : BitVec 64) : Option (BitVec 64) :=
  match c.decodeAt pc with
  | some (_, .bl i) => leads pc (.bl i)
  | some (_, .b i) => leads pc (.b i)
  | _ => none

def shown (x : BitVec 64) : String := "0x" ++ String.ofList (Nat.toDigits 16 x.toNat)

def literalWords (w : BitVec 32) : Nat :=
  let size := (w.extractLsb' 30 2).toNat
  if w &&& 0x3b00_0000#32 != 0x1800_0000#32 || size == 3 then 0
  else if w.getLsbD 26 then 1 <<< size
  else if size == 1 then 2 else 1

def literals (c : Code) : List (BitVec 64) :=
  (List.range (c.size / 4)).foldl (fun seen k =>
    let pc := c.base + BitVec.ofNat 64 (4 * k)
    match c.readU32 pc with
    | none => seen
    | some w =>
      if literalWords w == 0 || seen.contains pc then seen
      else (List.range (literalWords w)).map (fun j => pc + ((w.extractLsb' 5 19).signExtend 64 <<< 2) + BitVec.ofNat 64 (4 * j)) ++ seen) []

def exits (text c : Code) : List (BitVec 64 × BitVec 64) :=
  let out := (List.range (c.size / 4)).filterMap fun k =>
    let pc := c.base + BitVec.ofNat 64 (4 * k)
    ((c.decodeAt pc).bind fun d => leads pc d.2).bind fun to => if text.inBounds to 4 then none else some (pc, to)
  if out.isEmpty then [] else
    let data := literals c
    out.filter fun p => !data.contains p.1

def relocFault (text c : Code) (isFn isC : String → Bool) (stubs : List Stub) (r : RelocHint) : Option String :=
  if r.kind != "a64_branch26" then none
  else
    let pc := c.base + BitVec.ofNat 64 r.off
    match target? c pc with
    | none => some s!"no branch to {r.sym} at {shown pc}"
    | some to => match stubs.find? (·.addr == to) with
      | some s =>
        if isFn r.sym then some s!"the branch at {shown pc} leads to the stub of {s.name}, the map says the function {r.sym}"
        else if s.name != r.sym then some s!"the branch at {shown pc} leads to the stub of {s.name}, the map says {r.sym}"
        else none
      | none =>
        if !text.inBounds to 4 then some s!"the branch at {shown pc} to {r.sym} leads to {shown to}, where no function and no stub is"
        else if !isFn r.sym && isC r.sym then some s!"the branch at {shown pc} leads into the text to {shown to}, the map says the C function {r.sym}"
        else none

def stubFault (text c : Code) (isFn isC : String → Bool) (stubs : List Stub) (relocs : List RelocHint) : Option String :=
  match relocs.findSome? (relocFault text c isFn isC stubs) with
  | some e => some e
  | none => (exits text c).findSome? fun (pc, to) =>
    if relocs.any fun r => r.kind == "a64_branch26" && c.base + BitVec.ofNat 64 r.off == pc then none
    else some s!"the branch at {shown pc} leads out of the text to {shown to}, the map names no function for it"

def reaches (c : Code) (stubs : List Stub) (relocs : List RelocHint) : List String :=
  (relocs.filterMap fun r => if r.kind != "a64_branch26" then none else
    ((target? c (c.base + BitVec.ofNat 64 r.off)).bind fun to => stubs.find? (·.addr == to)).map (·.name)).eraseDups

def callFault (M : Ir.Module) (f : Ir.FnId) (c : Code) (stubs : List Stub) (relocs : List RelocHint) : Option String :=
  let code := reaches c stubs relocs
  let ir := cCallees M f
  match code.find? (!ir.contains ·), ir.find? (!code.contains ·) with
  | some n, _ => some s!"the code calls the C function {n}, the IR calls {if ir.isEmpty then "none" else ", ".intercalate ir}"
  | none, some n => some s!"the IR calls the C function {n}, the code has no branch to its stub"
  | none, none => none

def codeFault (M : Ir.Module) (f : Ir.FnId) (text c : Code) (isFn isC : String → Bool) (stubs : List Stub) (relocs : List RelocHint) : Option String :=
  (stubFault text c isFn isC stubs relocs).or (callFault M f c stubs relocs)

def Mute (L : Layout) (c : Code) : Prop := L.x28 ≠ none → ∀ pc w r, c.decodeAt pc ≠ some (w, .mrs r .tpidr_el0)

theorem Mute.at {L : Layout} {c : Code} (h : Mute L c) {pc : BitVec 64} {w : BitVec 32} {i : Instr} (hd : c.decodeAt pc = some (w, i)) :
    ∀ r, i = .mrs r .tpidr_el0 → L.x28 = none := by
  rintro r rfl
  exact Classical.byContradiction fun hn => h hn _ _ _ hd

theorem mute_of {t : String} {L : Layout} {c : Code} {a : A64.State} (hb : c.base.toNat % 4 = 0) (hf : fits t c = true) (hs : L.x28 = seatOf t a) :
    Mute L c := by
  intro hx pc w r hd
  cases h : inX28 t with
  | false =>
    rw [hs] at hx
    unfold seatOf at hx
    rw [h] at hx
    exact hx rfl
  | true =>
    unfold Code.decodeAt at hd
    cases hw : c.readU32 pc with
    | none => simp [hw] at hd
    | some v =>
      cases hi : A64.decode v with
      | none => simp [hw, hi] at hd
      | some i =>
        simp [hw, hi] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact (clean_word hb (fits_clean hf h) hw).tpidr.1 r hi

end A64Leaf.Mac
