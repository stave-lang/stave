import A64Safe.VarWalk

set_option autoImplicit false

namespace A64Safe.Var

open A64 A64Run

structure Seen where
  hits : Array St := #[]
  low : Int := 0
  bad : Option Nat := none
  late : Option Nat := none
  steps : Nat := 0
  used : Nat := 0

def wants (A : St) (w : BitVec 32) : List Nat :=
  let near (v : V) (n : Nat) : List Nat := match isSp v with
    | some z => A.cells.filterMap fun c => if z < c.off + 4 ∧ c.off < z + n then some c.n else none
    | none => []
  let read := match decode w with
    | some (.ldr mw _ m) => match addrV A mw m with | some (v, _) => near v mw.bytes | none => []
    | some (.ldp wd _ _ m) => match pairV A wd m with | some (v, _) => near v (2 * bytesOf wd) | none => []
    | _ => []
  read ++ (asksW w).filterMap fun p => if p.1 = 31 then none else some (if p.2 ≤ 4 ∨ need A.k p.1 = 0 then need A.k p.1 else 8)

def ruled (w : BitVec 32) : Bool :=
  match decode w with
  | some j => decide ((asks j).length < 31)
  | none => match decodeDM w, decodeV w with
    | none, some (.st ..) => true
    | _, _ => false

def tops (l : List Nat) : Nat := l.foldl (fun a n => if n ≤ 7 then max a n else a) 0

def roam (D : Nat) (code : Array (BitVec 32)) (H : Option Nat) (more : Bool) (cap : Nat) : Nat → List (Nat × St) → Seen → Seen
  | 0, _, r => { r with bad := some code.size }
  | _ + 1, [], r => r
  | f + 1, (i, A) :: todo, r =>
    let l := wants A (code[i]?.getD 0#32)
    let r := { r with low := min r.low A.sp, steps := r.steps + 1, used := max r.used (tops l) }
    match code[i]?.bind (wordV D code.size i A) with
    | none => roam D code H more cap f todo (if r.bad.isSome then r else { r with bad := some i, late := if ruled (code[i]?.getD 0#32) then l.find? fun n => decide (7 < n ∨ A.t < n) else none })
    | some l =>
      let next := l.filterMap fun p => p.1.map fun j => (j, p.2.2)
      let (at_, off) := next.partition fun p => some p.1 == H
      let r := { r with hits := r.hits ++ (at_.map (·.2)).toArray }
      if r.hits.size ≥ cap then r else roam D code H more cap f ((if more then next else off) ++ todo) r

def merge (g : Int) : V → V → V
  | .old r, .old r' => if r = r' then .old r else .junk
  | .lin d _ b c z, .lin d' _ b' c' z' => if b = b' ∧ c = c' ∧ (z' - z) % g = 0 then .lin (d || d') ((z' - z) / g) b c z else .junk
  | _, _ => .junk

def later (a b : Nat) : Nat := if leqN a b then b else if leqN b a then a else 8

def mergeF (g : Int) : Fl → Fl → Fl
  | .nz n, .nz m => if n = m then .nz n else .no
  | .sub x y, .sub x' y' => match merge g x x', merge g y y' with
    | .junk, _ | _, .junk => .no
    | a, b => .sub a b
  | _, _ => .no

def guess (A B : St) : Option St :=
  let g := B.t - A.t
  if g ≤ 0 ∨ A.sp ≠ B.sp then none else
  some { x := (A.x.zip B.x).map fun p => merge g p.1 p.2, k := (A.k.zip B.k).map fun p => later p.1 p.2, sp := A.sp, t := A.t, fl := mergeF g A.fl B.fl,
         cells := A.cells.filterMap fun c => (cellAt B c.off).map fun k => if k.h = c.h then { c with v := merge g c.v k.v, n := later c.n k.n } else { c with v := .junk, n := later c.n k.n } }

def fade (I B : St) : St :=
  let g := B.t - I.t
  let keep (x y : V) : V := if leqV g false y x then x else .junk
  { I with x := (I.x.zip B.x).map (fun p => keep p.1 p.2), cells := I.cells.filterMap (fun c => (cellAt B c.off).map fun k => if k.h == c.h then { c with v := keep c.v k.v, n := later c.n k.n } else { c with v := .junk, n := later c.n k.n }), k := (I.k.zip B.k).map (fun p => later p.1 p.2),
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

def late (r : Seen) : String :=
  let at_ := match r.bad with | some i => s!" at +0x{String.ofList (Nat.toDigits 16 (4 * i))}" | none => ""
  match r.late with
  | some n => if n ≤ 7 then s!"word {n} of the list is read{at_}, and nothing shows that the caller passes so many"
    else s!"bytes that neither the caller nor the function has set are read{at_}: the upper half of a word of the list, or a register that is no argument"
  | none => s!"no rule for the instruction{at_}"

def free (code : Array (BitVec 32)) (n : Nat) : Option Found :=
  let r := roam wide code none true 1 cost [(0, entryF n)] {}
  if r.bad.isNone && checkF (-r.low).toNat code.toList r.used (r.steps + 1) then some ⟨(-r.low).toNat, none, r.steps + 1, some r.used⟩ else none

def find (code : Array (BitVec 32)) : Except String Found := do
  if let some f := free code 0 then return f
  let r := roam wide code none true 1 cost [(0, entry)] {}
  if r.bad.isNone then return ⟨(-r.low).toNat, none, r.steps + 1, none⟩
  let mut why := match r.bad with
    | some i => if i < code.size then late r else "no relation found between the count and the word that is read"
    | none => ""
  for H in heads code do
    let r := roam wide code (some H) true 24 cost [(0, entry)] {}
    let l := r.hits.toList
    for (A, B) in l.zip (l.drop 1) do
      if let some I := (guess A B).bind (fixed wide code H 20) then
        if let some f := firm code (some (H, I)) then return ⟨(-r.low).toNat, some (H, I), f + 1, none⟩
  if let some f := free code 7 then return f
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
  "{ x := [" ++ ", ".intercalate (A.x.map V.text) ++ s!"], k := {A.k}, sp := {A.sp}, t := {A.t}, cells := [" ++
    ", ".intercalate (A.cells.map fun c => s!"⟨{c.off}, {c.v.text}, {c.h}, {c.n}⟩") ++ s!"], fl := {A.fl.text} }"

def hexOf (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def paper (n : String) (code : Array (BitVec 32)) (r : Found) : String :=
  let inv := match r.J with | some (H, I) => s!"some ({H}, {I.text})" | none => "none"
  let free := r.free.isSome
  let k := r.free.getD 0
  let hyp := s!"\{img : Mem} \{base : BitVec 64} \{s : State} (hP : Placed {r.D} s {n}.code img base) (hR : {if free then "Room" else "Ready"} {r.D} s) (hp : s.pc = pcOf base 0)"
  "import A64Safe.VarWalk\n\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\nopen A64 A64Run A64Safe.Var\n\n" ++
  s!"def {n}.code : List (BitVec 32) :=\n  [" ++ ", ".intercalate (code.toList.map fun w => hexOf w.toNat ++ "#32") ++ "]\n\n" ++
  (if free then s!"theorem {n}.walk : checkF {r.D} {n}.code {k} {r.fuel} = true := by kernel_rfl\n\n" else
    s!"def {n}.inv : Option (Nat × A64Safe.Var.St) :=\n  {inv}\n\n" ++ s!"theorem {n}.walk : checkV {r.D} {n}.code {n}.inv {r.fuel} = true := by kernel_rfl\n\n") ++
  s!"theorem {n}.outside {hyp} :\n    ∃ t, Runs {r.D} {if free then s!"(blank {k} s)" else "s"} s (fun _ => False) {if free then s!"(Passed ({k} = 0) {k})" else "(Passed True (countOf s))"} t ∧ t.pc = gpr s 30 :=\n  {if free then "free" else "walk"}_inside {n}.walk hP hR hp\n\n" ++
  s!"theorem {n}.whole {hyp} :\n    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr {r.D} s a → t.mem a = s.mem a :=\n  {if free then "free" else "walk"}_whole {n}.walk hP hR hp\n\n" ++
  s!"#print axioms {n}.outside\n\n#print axioms {n}.whole\n"

def hasHint (code : Array (BitVec 32)) : Bool := code.any fun w => match decode w with | some (.pac _) => true | _ => false

def hexWord (t : String) : Option (BitVec 32) :=
  if t.isEmpty || t.length > 8 then none else
  (t.toList.foldlM (fun (n : Nat) (c : Char) => if c.isDigit then some (n * 16 + (c.toNat - 48)) else if 'a' ≤ c ∧ c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) 0).map (BitVec.ofNat 32)

def plainName (n : String) : String := if n.startsWith "old_" then String.ofList (n.toList.drop 4) else n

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
          | some 0 => ("the own frame", s!"; it takes at most the first 0 words of the list, whatever a0 says" ++ rest ++ s!" [assume stack:{r.D}]")
          | some k => ("the own frame", s!"; it takes at most the first {k} words of the list, the lower 4 bytes of each, all from registers, and does not look at a0; that each caller passes {k} words is assumed" ++ rest ++
              s!" [assume words:{plainName n} stack:{r.D}]")
          | none => ("the own frame or in a word that the caller passes", "; a0 is the count of the words that the caller passes after it, 4 bytes each; the ones after the seventh lie on its stack at 8 bytes each, of which 4 are mapped" ++ rest ++
              s!" [assume buffers stack:{r.D}]")
        (s!"{n}\t\toutside\topen\t{n}.outside\tevery access lies in {where_}, and no register, no byte of the own frame and no word of the list is read that neither the caller passes nor the function has set, once Lean accepts the theorem{given}\n" ++
         s!"{n}\t\twhole\topen\t{n}.whole\tevery run comes back with the stack pointer and x19 to x29 of the caller and changes nothing outside the own frame, once Lean accepts the theorem{given}\n", some (n, paper n code r))
  | "varnot" :: n :: why => (s!"{n}\t\toutside\tunknown\t\t{" ".intercalate why}\n", none)
  | _ => (s!"bad request: {l}\n", none)

end A64Safe.Var
