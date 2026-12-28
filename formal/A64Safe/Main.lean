import A64Safe
import A64Run.Emit
import A64Run.Why

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

open A64 (Width)
open A64Run A64Run.Emit A64Run.Print A64Safe

namespace A64Safe.Main

structure Item where
  d : Done
  callees : List String
  brks : List Nat
  never : Bool
  quiet : Bool
  calls : Calls
  args : List Width

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun n c => n.bind fun n =>
    if c.isDigit then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) (some 0)

def width? : String → Option Width
  | "w" => some .w
  | "x" => some .x
  | "d" => some .x
  | _ => none

def placesOf (l : List String) : List Nat :=
  if l.contains "d" then
    (l.foldl (fun (o, x, d) a => if a == "d" then (o ++ [d], x, d + 1) else (o ++ [x], x + 1, d)) (([] : List Nat), 0, 64)).1
  else []

def floatsIn : Prog → List (Width × Nat)
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k => floatsIn k
  | .ite _ a b => floatsIn a ++ floatsIn b
  | .callT w g _ k => (if fbase ≤ g then [(w, g - fbase)] else []) ++ floatsIn k

def floatRows (ps : List Prog) : List (String × String) :=
  let l := ps.flatMap floatsIn
  let toInt := [(Width.x, 10), (Width.x, 11), (Width.w, 0), (Width.w, 1)]
  (if l.contains (.x, 3) then [("fdiv", "a float division by zero gives an infinity or a NaN; it does not trap, in the old code and in Stave")] else []) ++
    (if l.any toInt.contains then [("to_int", "a float outside the range of the integer type gives the nearest limit of that type, a NaN gives 0; it does not trap, in the old code and in the printed as|")] else [])

def slot? (s : String) : Option Slot :=
  if let some d := dataSlot? s then some d
  else if s.startsWith "@" then ((s.drop 1).toString.toNat?).map .call
  else ((hexNat? s).filter (· < 2 ^ 32)).map fun n => .word (BitVec.ofNat 32 n)

def isBrk : Slot → Bool
  | .word w => match A64.decode w with
    | some (.brk _) => true
    | _ => false
  | _ => false

def hex (n : Nat) : String := "+0x" ++ String.ofList (Nat.toDigits 16 n)

def said : Why → String
  | .wild => "access outside the function's own frame area"
  | .raw => "read of bytes never written"
  | .callee => "callee gives no result"
  | .div0 => "divisor 0, ARM gives 0"
  | .minus => "smallest number / -1, ARM wraps"
  | .shift => "shift amount not below the width, ARM cuts it"
  | .cross => "index reaches the next local array"
  | .near => "index reaches a place that is also used with a constant offset"
  | .wrap => "wraps"

def tag : Why → String
  | .wild => "outside" | .raw => "unwritten" | .callee => "callee" | .div0 => "div0" | .minus => "min_div" | .shift => "shift"
  | .cross => "crosses" | .near => "beside" | .wrap => "wrap"

def whys : List Why := [.wild, .raw, .callee, .div0, .minus, .shift, .cross, .near, .wrap]

def whyOf (c : Nat) : Why := (whys.find? fun y => y.num == numOf c).getD .wrap

def codesQ : Q → List Nat
  | .bind _ _ k => codesQ k
  | .ite _ t f => codesQ t ++ codesQ f
  | .callT _ _ _ k => codesQ k
  | .callP pc _ _ _ k => code .callee pc :: codesQ k
  | .load pc _ _ _ k => code .wild pc :: code .raw pc :: codesQ k
  | .store pc _ _ _ _ k => code .wild pc :: codesQ k
  | .note pc c k => code c.why pc :: codesQ k
  | _ => []

def nears : Q → List (Nat × Nat × Nat)
  | .bind _ _ k => nears k
  | .ite _ t f => nears t ++ nears f
  | .callT _ _ _ k => nears k
  | .callP _ _ _ _ k => nears k
  | .load _ _ _ _ k => nears k
  | .store _ _ _ _ _ k => nears k
  | .note pc (.near _ lo hi) k => (pc, lo, hi) :: nears k
  | .note _ _ k => nears k
  | _ => []

def valText (vs : List Val) : String :=
  ", ".intercalate (vs.map fun v => match v with
    | .w v => toString v.toNat
    | .x v => toString v.toNat)

def valSrc (vs : List Val) : String :=
  ls (fun v => match v with
    | .w v => s!".w {v.toNat}#32"
    | .x v => s!".x {v.toNat}#64") vs

def leanName (n : String) : String :=
  "old_" ++ n.map fun c => if c == '.' then '_' else c

structure Row where
  addr : String
  kind : String
  verdict : String
  thm : String
  detail : String

def callsOf (cs : List Item) : Calls :=
  let arr := cs.toArray
  let runs (w : Width) (g : Nat) (as : List Val) : Option (BitVec w.bits) :=
    match arr[g]? with
    | none => none
    | some i =>
      let u := i.d.lifted.u
      (iter u i.d.lifted.bodies i.calls 4000 0 as noMem).map fun r => BitVec.ofNat w.bits r.toNat
  ⟨fun w g as => if fbase ≤ g then fopT w g as else (runs w g as).getD 0, runs⟩

def read (done : List (String × Item)) : List String → Except String Item
  | name :: ret :: argc :: rest => do
    let some n := argc.toNat? | .error "bad request"
    let some args := (rest.take n).mapM width? | .error "bad argument type"
    let locs := placesOf (rest.take n)
    let fret := ret == "d"
    let some ret := width? ret | .error "bad result type"
    if locs.any fun k => k = 8 ∨ k = 72 then .error "arguments on the stack"
    let rest := rest.drop n
    let some cc := (rest.headD "").toNat? | .error "bad request"
    let callees := (rest.drop 1).take cc
    let raw := rest.drop (1 + cc)
    let ds ← callees.mapM fun g => match done.lookup g with
      | some d => .ok d
      | none => .error s!"callee {g} is not lifted"
    let some code := (raw.filter (!isDatum ·)).mapM slot? | .error s!"not lifted: {oddsText raw}"
    let brks := code.zipIdx.filterMap fun (s, i) => if isBrk s then some i else none
    let slots := code.map fun s => if isBrk s then .word 0x14000000#32 else s
    match Plan.plan slots args ret (ds.map fun i => ⟨i.d.lifted.u.sig, i.d.total⟩) (locs := locs) (fret := fret) (data := dataOf raw) with
    | .error e => .error s!"not lifted: {e.text}"
    | .ok l => .ok ⟨⟨name, l, isTotal l⟩, callees, brks, false, true, callsOf ds, args⟩
  | _ => .error "bad request"

structure Result where
  item : Item
  rows : List Row
  cfg : Cfg
  ok : Bool
  hits : List Hunt.Hit

def thmOf (c : Nat) : String := s!"{tag (whyOf c)}_{String.ofList (Nat.toDigits 16 (4 * pcOf c))}"

def shown (i : Item) (c : Cfg) (h : Hunt.Hit) : Bool :=
  h.code < 2 ^ 40 && whyOf h.code != .wrap && c.sk.contains h.code && h.visits ≤ 30 && i.callees.isEmpty

def study (done : List (String × Item)) (i : Item) (tries : Nat) : Result := Id.run do
  let u := i.d.lifted.u
  let ps := i.d.lifted.bodies
  let ds := i.callees.filterMap fun c => done.lookup c
  let cs := ds.map fun d => if d.d.total || !d.never then none else some (d.d.lifted.u.sig.args, d.d.lifted.u.sig.ret)
  let f := Find.find u ps cs
  let ok := certified u ps f.cfg
  let qs := quests u ps
  let codes := (qs.flatMap codesQ).eraseDups
  let wraps := codes.filter fun c => whyOf c == .wrap
  let sites := codes.filter fun c => whyOf c != .wrap
  let left := if ok then f.left else sites
  let bh := u.heads.zipIdx.filterMap fun (h, k) => if i.brks.contains h.pc then some (k, h.pc) else none
  let ends := ok && f.cfg.term
  let clean := ends && left.all fun c => 3 ≤ numOf c
  let all_ := if clean then "strict" else "guarded"
  let end_ := if clean then "strict" else "ends"
  let ks := (ps.flatMap Find.lits).eraseDups.take 60
  let hard := !left.isEmpty || !ends
  let h := Hunt.hunt i.calls u ps ks bh (if hard then tries else 0) (if hard then 20000 else 300)
  let hit (c : Nat) := h.hits.find? (·.code == c)
  let mut rows : List Row := []
  for c in sites do
    let y := whyOf c
    let at_ := hex (4 * pcOf c)
    let listed (z : Why) := left.contains (code z (pcOf c))
    if y == .near && (listed .cross || listed .wild) then continue
    let r : Row := if !left.contains c then
        let more := match y with
          | .wild => s!", inside the {u.size} bytes of the own frame area"
          | .near => match (qs.flatMap nears).lookup (pcOf c) with
            | some (lo, hi) => s!", inside bytes {lo} to {hi - 1} of the frame area"
            | none => ""
          | _ => ""
        ⟨at_, tag y, "proved", all_, s!"for all inputs{more}"⟩
      else if y == .near then
        let (lo, hi) := ((qs.flatMap nears).lookup (pcOf c)).getD (0, 0)
        let text := s!"the index leaves bytes {lo} to {hi - 1} of the frame area; beside them the code uses a place with a constant offset: an element of the same array, or a neighbour"
        match hit c with
        | some x => ⟨at_, tag y, "unknown", if shown i f.cfg x then thmOf c else "", s!"{text}; arguments {valText x.as}"⟩
        | none => ⟨at_, tag y, "unknown", "", s!"no proof that this never happens, and no input found in {h.tried} tries: {text}"⟩
      else match hit c with
        | some x => ⟨at_, tag y, "input", if shown i f.cfg x then thmOf c else "", s!"{said y}; arguments {valText x.as}{if x.used then "" else "; the answer for these arguments is the same with another result there"}"⟩
        | none => ⟨at_, tag y, "unknown", "", s!"no proof, and no input found in {h.tried} tries"⟩
    rows := rows ++ [r]
  for b in i.brks do
    let r : Row := match bh.find? (·.2 == b) with
      | none => ⟨hex (4 * b), "brk", if ends then "proved" else "absent", if ends then end_ else "", "no path of the model leads to it"⟩
      | some _ => if ends then ⟨hex (4 * b), "brk", "proved", end_, "for all inputs, brk read as a jump to itself"⟩
        else match hit (Hunt.brkCode b) with
          | some x => ⟨hex (4 * b), "brk", "input", "", s!"the old code traps here; arguments {valText x.as}"⟩
          | none => ⟨hex (4 * b), "brk", "unknown", "", s!"no proof, and no input found in {h.tried} tries"⟩
    rows := rows ++ [r]
  for (c, d) in i.callees.zip ds do
    if !d.quiet then
      rows := rows ++ [⟨"", "callee", "unknown", "", s!"{c} has listed rows; whether a call from here reaches them is not decided"⟩]
  if !i.d.total then
    let r : Row :=
      if ends then ⟨"", "end", "proved", end_, if left.any (fun c => numOf c < 3) then "every run ends or stops at a listed access" else "every run ends"⟩
      else match h.round, h.long with
        | some (as, n), _ => ⟨"", "end", "input", "", s!"runs without end, the values that steer it are the same again within {n} rounds; arguments {valText as}"⟩
        | none, some as => ⟨"", "end", "unknown", "", s!"still running after 20000 rounds; arguments {valText as}"⟩
        | none, none => ⟨"", "end", "unknown", "", if bh.isEmpty then s!"no proof that it ends; {h.tried} inputs end" else "a run that reaches brk has no end in the model, see the row of brk"⟩
    rows := rows ++ [r]
  if ps.any fun p => !(starts p).isEmpty then
    rows := rows ++ [⟨"", "arrays", "hint", "", s!"array lengths are not in the binary: an index past an end that stays inside the {u.size} bytes of the own frame area shows only where a row crosses or beside lists it"⟩]
  for (k, text) in floatRows ps do
    rows := rows ++ [⟨"", k, "hint", "", text⟩]
  for c in wraps do
    if let some x := hit c then rows := rows ++ [⟨hex (4 * pcOf c), "wrap", "hint", "", s!"the result does not fit in the width, often wanted; arguments {valText x.as}"⟩]
  return ⟨{ i with never := clean, quiet := rows.all fun r => r.verdict == "proved" || r.verdict == "absent" || r.verdict == "hint" }, rows, f.cfg, ok, h.hits⟩

def wt : Width → String
  | .w => ".w"
  | .x => ".x"

def linSrc (l : Lin) : String := s!"⟨{l.c}, {ls (fun p => s!"({p.1}, {p.2})") l.l}⟩"

def rngSrc (r : Rng) : String := s!"({r.1}, {r.2})"

def invSrc (I : Inv) : String :=
  s!"⟨{ls rngSrc I.bs}, {ls (fun (f : Fact) => s!"⟨{wt f.w}, {linSrc f.l}, {f.lo}, {f.hi}⟩") I.fs}, {I.z}, {ls (fun (r : Width × Lin) => s!"({wt r.1}, {linSrc r.2})") I.rank}, {ls (fun (p : Nat × Lin) => s!"({p.1}, {linSrc p.2})") I.up}⟩"

def cfgSrc (c : Cfg) : String :=
  s!"⟨{ls toString c.M}, {ls toString c.sk}, {c.term}, {ls (fun p => ls wt p) c.ps},\n  [" ++ ",\n   ".intercalate (c.invs.map invSrc) ++
    s!"],\n  {ls (fun (o : Option (List Width × Width)) => match o with | none => "none" | some (l, w) => s!"some ({ls wt l}, {wt w})") c.cs}⟩"

def chunk (r : Result) (ds : List (String × Item)) (proved : Bool) : String := Id.run do
  let i := r.item
  let f := leanName i.d.name
  let u := i.d.lifted.u
  let ps := params (u.heads[0]!).params (i.d.lifted.names[0]!)
  let cs := i.callees.filterMap fun c => ds.lookup c
  let C := if cs.isEmpty then "noCalls" else if proved then s!"{f}.calls" else "noCalls"
  let all := if ps.isEmpty then "" else s!"∀{binders ps}, "
  let mut out := s!"section safe_{f}\n\n"
  if !proved then
    out := out ++ s!"def {f}.progs : List Prog := A64Safe.progsOf {f}.unit\n\n"
  if r.ok then
    out := out ++ s!"def {f}.care : A64Safe.Cfg :=\n  {cfgSrc r.cfg}\n\n"
    out := out ++ s!"theorem {f}.certified : A64Safe.certified {f}.unit {f}.progs {f}.care = true := by kernel_rfl\n\n"
    let hC := if r.cfg.cs.all Option.isNone then "A64Safe.calls_none rfl rfl" else
      let one (o : Option (List Width × Width) × Item) : String := match o.1 with
        | none => "trivial"
        | some _ => s!"{leanName o.2.d.name}.never_none"
      s!"A64Safe.calls_of (by kernel_exact {(r.cfg.cs.zip cs).foldr (fun p acc => s!"(And.intro {one p} {acc})") "trivial"})"
    out := out ++ s!"theorem {f}.calls_ok : A64Safe.CallsOk {f}.care {C} := {hC}\n\n"
    if i.never then
      out := out ++ s!"theorem {f}.strict : {all}A64Safe.Strict {f}.unit {f}.progs {C} {ls toString r.cfg.sk} {A64Run.Emit.vals ps} := by\n  kernel_exact A64Safe.strict_all {f}.certified {f}.calls_ok (by kernel_rfl)\n#print axioms {f}.strict\n\n"
      if proved && !i.d.total then
        let post := s!"Post {u.sig.depth} {ls toString u.sig.keep} s t"
        out := out ++ s!"theorem {f}.never_none : {all}∃ r, {app f ps} = some r := by\n  have h := fun as hw => A64Safe.total_of {f}.checked (by kernel_rfl) {f}.eqs {f}.certified {f}.calls_ok (by kernel_rfl) (by kernel_rfl) as hw\n{if ps.isEmpty then "" else s!"  intro{String.join (ps.map fun p => " " ++ p.1)}\n"}  kernel_exact h {A64Run.Emit.vals ps} rfl\n#print axioms {f}.never_none\n\n"
        out := out ++ s!"theorem {f}.returns (img : Mem) (base : BitVec 64) (hl : {f}.Loaded img base) (s : State)\n    (hp : Pre img base {u.sig.depth} s){binders ps}{argHyps u.sig ps} :\n    ∃ r k t, {app f ps} = some r ∧ runN k s = some t ∧ {resText u.sig.ret u.sig.fret} = r ∧ {post} := by\n  obtain ⟨r, h⟩ := {app (f ++ ".never_none") ps}\n  obtain ⟨k, t, h1, h2, h3⟩ := (correct_of ({f}.meets hl) {A64Run.Emit.vals ps} hp rfl {tup ps}).1 r (by kernel_exact h)\n  exact ⟨r, k, t, h, h1, h2, h3⟩\n#print axioms {f}.returns\n\n"
    else
      if r.cfg.term then
        out := out ++ s!"theorem {f}.ends : ∀ as, as.map Val.wd = paramsAt {f}.unit 0 → A64Safe.Ends {f}.unit {f}.progs {C} {f}.care.sk as :=\n  A64Safe.ends_all {f}.certified {f}.calls_ok (by kernel_rfl)\n#print axioms {f}.ends\n\n"
      out := out ++ s!"theorem {f}.guarded : ∀ as, as.map Val.wd = paramsAt {f}.unit 0 → A64Safe.Guarded {f}.unit {f}.progs {C} {f}.care.sk as :=\n  A64Safe.guarded_all {f}.certified {f}.calls_ok\n#print axioms {f}.guarded\n\n"
  for h in r.hits do
    if shown i r.cfg h then
      out := out ++ s!"theorem {f}.{thmOf h.code} : A64Safe.Shows {f}.unit {f}.progs noCalls {repr (whyOf h.code)} {pcOf h.code} {valSrc h.as} :=\n  A64Safe.shows_of {h.visits + 1} (by kernel_rfl)\n#print axioms {f}.{thmOf h.code}\n\n"
  return out ++ s!"end safe_{f}\n\n"
where
  tup (ps : List (String × Width)) : String := anon ps.length

def provable (i : Item) : Bool :=
  i.brks.isEmpty && i.args.length ≤ 8 && (i.d.total || (i.d.lifted.u.heads.drop 1).all fun h => !h.params.isEmpty)

end A64Safe.Main

open A64Safe.Main in
def main (argv : List String) : IO UInt32 := do
  let (req, rowsFile, leanFile, tries) ← match argv with
    | [a, b, c, e] => pure (a, b, c, e.toNat?.getD 3000)
    | _ => IO.eprintln "usage: a64safe REQUEST ROWS LEAN TRIES"; return 2
  let mut done : List (String × Item) := []
  let mut good : List String := []
  let mut out := "import A64Safe\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"
  let mut rows := "function\taddress\tkind\tverdict\ttheorem\tdetail\n"
  for l in (← IO.FS.lines req) do
    match (l.splitOn " ").filter (· ≠ "") with
    | "fn" :: rest =>
      let name := rest.headD "?"
      match read done rest with
      | .error e =>
        rows := rows ++ s!"{name}\t\tmodel\tunknown\t\t{e}\n"
        let cc := ((rest.drop (3 + (((rest.drop 2).headD "").toNat?.getD 0))).headD "").toNat?.getD 0
        let words := rest.drop (4 + (((rest.drop 2).headD "").toNat?.getD 0) + cc)
        for (s, k) in words.zipIdx do
          if ((slot? s).map isBrk).getD false then rows := rows ++ s!"{name}\t{hex (4 * k)}\tbrk\tunknown\t\tthe function is not lifted\n"
      | .ok i =>
        let r := study done i tries
        let proved := provable i && i.callees.all good.contains
        let r := if proved || !r.item.never then r else { r with item := { r.item with never := r.item.never && i.callees.isEmpty } }
        done := (name, { r.item with never := r.item.never && proved }) :: done
        if proved then good := name :: good
        let written := proved || i.callees.isEmpty
        if r.rows.all (·.verdict == "hint") then rows := rows ++ (if r.ok && written then s!"{name}\t\tnone\tproved\tstrict\tevery run ends, and no access, division or shift by a register in these words can fail; a wrap of + - * is at most a hint, and not every one is listed\n"
          else s!"{name}\t\tnone\tunknown\t\tno certificate\n")
        for x in r.rows.map fun x => if written || x.verdict != "proved" then x else { x with verdict := "unknown", detail := "the program finds a certificate, but a callee has no theorem" } do rows := rows ++ s!"{name}\t{x.addr}\t{x.kind}\t{x.verdict}\t{if written then x.thm else ""}\t{x.detail}\n"
        let cs := i.callees.filterMap fun c => (done.lookup c).map fun d => { d.d with name := leanName c }
        let f := leanName name
        out := out ++ (if proved then emitFn cs f i.d.lifted else if i.callees.isEmpty then unitSrc cs f i.d.lifted else "")
        if written then
          out := out ++ chunk r done proved
    | _ => pure ()
  IO.FS.writeFile rowsFile rows
  IO.FS.writeFile leanFile out
  return 0
