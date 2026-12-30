import A64Safe.OutRow

set_option autoImplicit false

namespace A64Safe.Pass

open A64Safe.OutRow

def namesIn (row : String) : List String :=
  let has (t : String) : Bool := (row.splitOn t).length > 1
  ((row.splitOn "[assume ").drop 1).flatMap (fun t => ((t.splitOn "]").headD "").splitOn " " |>.filter (· ≠ "")) ++
    (if has "assumes a CPU without pointer authentication" then ["no_pac"] else []) ++
    (if has "valid pointer slots holding mapped buffers" then ["fields"] else []) ++
    (if has "is a whole section of" || has "no symbol gives the size of" then ["globals:section"] else [])

def namesOf (r : Req) (v : Verdict) : List String :=
  (namesIn v.row ++ (if r.globs.isEmpty then [] else ["globals"]) ++ roomNames v.lean).eraseDups

def lastIn (row : String) : String :=
  match row.splitOn " or stops in " with
  | _ :: t :: _ => s!" or stops in {(t.splitOn ", which does not return").headD ""}, which does not return"
  | _ => ""

def wholeNames (more : List String) : List String :=
  (more.filter fun s => (s.splitOn "\topen\t").length > 1).flatMap namesIn

def fillText (l : List String) : String :=
  String.join (l.map fun s => s!"; that the callee writes each byte of this argument before it reads one is {s}, a premise of the theorem")

def claim (name stack : String) (assumes : List String) (more : List String) (most : String := stack) (sure : List String := []) : List String :=
  let wholes := more.filter fun s => (s.splitOn "\twhole\t").length > 1
  let kept := wholes.flatMap namesIn
  let last := String.join (wholes.map lastIn).eraseDups
  let tail := s!"the code of each own function that is called stands at the target of the call; {stack} bytes of stack below the entry are mapped{fillText sure}; [assume {" ".intercalate ((["buffers", s!"stack:{most}", "top_byte"] ++ assumes ++ kept).eraseDups)}]"
  s!"{name}\t\toutside\topen\t{name}.own\tno access outside the buffers and every own function that it calls gets what its contract asks, once Lean accepts the theorem; {tail}" ::
  s!"{name}\t\twhole\topen\t{name}.own\tevery run ends{last}, no division by 0, no smallest number divided by -1, every shift amount below its width, accesses to the own frame area stay inside and read only what was written; for each own function that it calls the theorem CALLEE.settled of the same file says the same, once Lean accepts the theorem; {tail}" ::
  (more.filter fun s => (s.splitOn "\twhole\t").length == 1).map fun s => s.replace (name ++ ".settled") (name ++ ".own")

end A64Safe.Pass
