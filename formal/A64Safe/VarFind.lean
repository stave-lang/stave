import A64Safe.VarWalk

set_option autoImplicit false

namespace A64Safe.Var

open A64 A64Run

structure Seen where
  hits : Array St := #[]
  low : Int := 0
  bad : Option Nat := none
  steps : Nat := 0
  used : Nat := 0

def words (A : St) (z : Int) (n : Nat) : Nat :=
  A.cells.foldl (fun k c => match c.v with | .old r => if z ≤ c.off ∧ c.off < z + n ∧ r < 8 then max k r else k | _ => k) 0

def asks : Instr → List Reg
  | .movWide _ _ rd _ _ => [rd]
  | .addSubImm _ _ _ rn _ _ | .logicImm _ _ _ rn _ _ _ => [rn]
  | .addSubReg _ _ _ rn rm _ _ | .addSubExt _ _ _ rn rm _ _ | .logicReg _ _ _ rn rm _ _ => [rn, rm]
  | .bitfield _ _ rd rn _ _ _ => [rd, rn]
  | .cbz _ r _ | .cbnz _ r _ | .tbz r _ _ | .tbnz r _ _ | .ret r => [r]
  | .b _ | .bCond _ _ | .pac _ => []
  | _ => (List.range 31).map (BitVec.ofNat 5)

def usedBy (A : St) (w : BitVec 32) : Nat :=
  let near (v : V) (n : Nat) : Nat := match isSp v with | some z => words A z n | none => 0
  match decode w with
  | some (.ldr mw _ m) => match addrV A mw m with | some (v, _) => near v mw.bytes | none => 0
  | some (.ldp wd _ _ m) => match pairV A wd m with | some (v, _) => near v (2 * bytesOf wd) | none => 0
  | some (.str ..) | some (.stp ..) => 0
  | some j => (asks j).foldl (fun k r => match rdV A r with | .old r => if r < 8 then max k r else k | _ => k) 0
  | none => 0

def roam (D : Nat) (code : Array (BitVec 32)) (H : Option Nat) (more : Bool) (cap : Nat) : Nat → List (Nat × St) → Seen → Seen
  | 0, _, r => { r with bad := some code.size }
  | _ + 1, [], r => r
  | f + 1, (i, A) :: todo, r =>
    let r := { r with low := min r.low A.sp, steps := r.steps + 1, used := max r.used (usedBy A (code[i]?.getD 0#32)) }
    match code[i]?.bind (wordV D code.size i A) with
    | none => roam D code H more cap f todo { r with bad := some (r.bad.getD i) }
    | some l =>
      let next := l.filterMap fun p => p.1.map fun j => (j, p.2.2)
      let (at_, off) := next.partition fun p => some p.1 == H
      let r := { r with hits := r.hits ++ (at_.map (·.2)).toArray }
      if r.hits.size ≥ cap then r else roam D code H more cap f ((if more then next else off) ++ todo) r

def merge (g : Int) : V → V → V
  | .old r, .old r' => if r = r' then .old r else .junk
  | .lin d _ b c z, .lin d' _ b' c' z' => if b = b' ∧ c = c' ∧ (z' - z) % g = 0 then .lin (d || d') ((z' - z) / g) b c z else .junk
  | _, _ => .junk

def mergeF (g : Int) : Fl → Fl → Fl
  | .nz n, .nz m => if n = m then .nz n else .no
  | .sub x y, .sub x' y' => match merge g x x', merge g y y' with
    | .junk, _ | _, .junk => .no
    | a, b => .sub a b
  | _, _ => .no

def guess (A B : St) : Option St :=
  let g := B.t - A.t
  if g ≤ 0 ∨ A.sp ≠ B.sp then none else
  some { x := (A.x.zip B.x).map fun p => merge g p.1 p.2, sp := A.sp, t := A.t, fl := mergeF g A.fl B.fl,
         cells := A.cells.filterMap fun c => (cellAt B c.off).map fun k => if k.h = c.h then { c with v := merge g c.v k.v } else { c with v := .junk } }

def fade (I B : St) : St :=
  let g := B.t - I.t
  let keep (x y : V) : V := if leqV g false y x then x else .junk
  { I with x := (I.x.zip B.x).map (fun p => keep p.1 p.2), cells := I.cells.filterMap (fun c => (cellAt B c.off).map fun k => if k.h == c.h then { c with v := keep c.v k.v } else { c with v := .junk }),
           fl := if leqF g false B.fl I.fl then I.fl else .no }

def fixed (D : Nat) (code : Array (BitVec 32)) (H : Nat) : Nat → St → Option St
  | 0, _ => none
  | n + 1, I =>
    let r := roam D code (some H) false 16 1500 [(H, I)] {}
    if r.bad.isSome then none else
    match r.hits.toList.find? fun B => !enters false B I with
    | none => some I
    | some B => if B.t ≤ I.t ∨ B.sp ≠ I.sp then none else fixed D code H n (fade I B)

def heads (code : Array (BitVec 32)) : List Nat :=
  ((List.range code.size).filterMap fun i =>
    let d := match decode code[i]! with
      | some (.b imm) => some (imm.signExtend 64 <<< 2)
      | some (.bCond _ imm) | some (.cbz _ _ imm) | some (.cbnz _ _ imm) => some (imm.signExtend 64 <<< 2)
      | some (.tbz _ _ imm) | some (.tbnz _ _ imm) => some (imm.signExtend 64 <<< 2)
      | _ => none
    (d.bind (targetI code.size i)).bind fun t => if t ≤ i then some t else none).eraseDups

structure Found where
  D : Nat
  J : Option (Nat × St)
  fuel : Nat
  free : Option Nat := none

def wide : Nat := 1048576

def holds (code : Array (BitVec 32)) (J : Option (Nat × St)) (z0 : Bool) : Nat → List (Nat × St) → Nat → Option Nat
  | 0, _, _ => none
  | _ + 1, [], n => some n
  | f + 1, (i, A) :: todo, n => match code[i]?.bind (wordV wide code.size i A) with
    | none => none
    | some l => holds code J z0 f ((l.filterMap fun p => p.1.bind fun j => match J with
        | some (H, I) => if j == H && enters z0 p.2.2 I then none else some (j, p.2.2)
        | none => some (j, p.2.2)) ++ todo) (n + 1)

def cost : Nat := 6000

def firm (code : Array (BitVec 32)) (J : Option (Nat × St)) : Option Nat := do
  let a ← holds code J true cost [(0, entry)] 0
  match J with
  | none => some a
  | some (H, I) => some (a + (← holds code J false cost [(H, I)] 0))

def find (code : Array (BitVec 32)) : Except String Found := do
  let r := roam wide code none true 1 cost [(0, entryF)] {}
  if r.bad.isNone then
    if checkF (-r.low).toNat code.toList (r.steps + 1) then return ⟨(-r.low).toNat, none, r.steps + 1, some r.used⟩
  let r := roam wide code none true 1 cost [(0, entry)] {}
  if r.bad.isNone then return ⟨(-r.low).toNat, none, r.steps + 1, none⟩
  let mut why := match r.bad with
    | some i => if i < code.size then s!"no rule for the instruction at +0x{String.ofList (Nat.toDigits 16 (4 * i))}" else "no relation found between the count and the word that is read"
    | none => ""
  for H in heads code do
    let r := roam wide code (some H) true 24 cost [(0, entry)] {}
    let l := r.hits.toList
    for (A, B) in l.zip (l.drop 1) do
      if let some I := (guess A B).bind (fixed wide code H 20) then
        if let some f := firm code (some (H, I)) then return ⟨(-r.low).toNat, some (H, I), f + 1, none⟩
  throw why

def V.text : V → String
  | .junk => ".junk"
  | .old r => s!".old {r}"
  | .lin d a b c z => s!".lin {d} ({a}) ({b}) ({c}) ({z})"

def nzText (n : Nzcv) : String := s!"⟨{n.n}, {n.z}, {n.c}, {n.v}⟩"

def Fl.text : Fl → String
  | .no => ".no"
  | .nz n => s!".nz {nzText n}"
  | .sub x y => s!".sub ({x.text}) ({y.text})"

def St.text (A : St) : String :=
  "{ x := [" ++ ", ".intercalate (A.x.map V.text) ++ s!"], sp := {A.sp}, t := {A.t}, cells := [" ++
    ", ".intercalate (A.cells.map fun c => s!"⟨{c.off}, {c.v.text}, {c.h}⟩") ++ s!"], fl := {A.fl.text} }"

def hexOf (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def paper (n : String) (code : Array (BitVec 32)) (r : Found) : String :=
  let inv := match r.J with | some (H, I) => s!"some ({H}, {I.text})" | none => "none"
  let free := r.free.isSome
  let hyp := s!"\{img : Mem} \{base : BitVec 64} \{s : State} (hP : Placed {r.D} s {n}.code img base) (hR : {if free then "Room" else "Ready"} {r.D} s) (hp : s.pc = pcOf base 0)"
  "import A64Safe.VarWalk\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nopen A64 A64Run A64Safe.Var\n\n" ++
  s!"def {n}.code : List (BitVec 32) :=\n  [" ++ ", ".intercalate (code.toList.map fun w => hexOf w.toNat ++ "#32") ++ "]\n\n" ++
  (if free then s!"theorem {n}.walk : checkF {r.D} {n}.code {r.fuel} = true := by kernel_rfl\n\n" else
    s!"def {n}.inv : Option (Nat × A64Safe.Var.St) :=\n  {inv}\n\n" ++ s!"theorem {n}.walk : checkV {r.D} {n}.code {n}.inv {r.fuel} = true := by kernel_rfl\n\n") ++
  s!"theorem {n}.outside {hyp} :\n    ∃ t, Runs {r.D} {if free then "(blank s)" else "s"} s (fun _ => False) t ∧ t.pc = gpr s 30 :=\n  {if free then "free" else "walk"}_inside {n}.walk hP hR hp\n\n" ++
  s!"theorem {n}.whole {hyp} :\n    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr {r.D} s a → t.mem a = s.mem a :=\n  {if free then "free" else "walk"}_whole {n}.walk hP hR hp\n\n" ++
  s!"#print axioms {n}.outside\n\n#print axioms {n}.whole\n"

def hasHint (code : Array (BitVec 32)) : Bool := code.any fun w => match decode w with | some (.pac _) => true | _ => false

def hexWord (t : String) : Option (BitVec 32) :=
  if t.isEmpty || t.length > 8 then none else
  (t.toList.foldlM (fun (n : Nat) (c : Char) => if c.isDigit then some (n * 16 + (c.toNat - 48)) else if 'a' ≤ c ∧ c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) 0).map (BitVec.ofNat 32)

def rows (l : String) : String × Option (String × String) :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "var" :: n :: words =>
    match words.mapM hexWord with
    | none => (s!"{n}\t\toutside\tunknown\t\tnot lifted: a call or an address in a function with a list of arguments\n", none)
    | some code =>
      let code := code.toArray
      match find code with
      | .error e => (s!"{n}\t\toutside\tunknown\t\t{e}\n", none)
      | .ok r =>
        let rest := s!"; {r.D} bytes of stack below the entry are mapped, and the code lies apart from them" ++ (if hasHint code then "; assumes a CPU without pointer authentication (hints)" else "")
        let (where_, given) := match r.free with
          | some k => ("the own frame", s!"; it takes at most the first {k} words of the list, all from registers, whatever a0 says" ++ rest ++ s!" [assume stack:{r.D}]")
          | none => ("the own frame or in a word that the caller passes", "; a0 is the count of the words that the caller passes after it, and the ones after the seventh lie on its stack at 8 bytes each, of which 4 are mapped" ++ rest ++ s!" [assume buffers stack:{r.D}]")
        (s!"{n}\t\toutside\topen\t{n}.outside\tevery access lies in {where_}, and no byte of the own frame is read before it is written, once Lean accepts the theorem{given}\n" ++
         s!"{n}\t\twhole\topen\t{n}.whole\tevery run comes back with the stack pointer and x19 to x29 of the caller and changes nothing outside the own frame, once Lean accepts the theorem{given}\n", some (n, paper n code r))
  | _ => (s!"bad request: {l}\n", none)

end A64Safe.Var
