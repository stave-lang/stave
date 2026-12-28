import A64Stave.Corpus
import A64Stave.Typed

set_option autoImplicit false

open A64 (Width)
open A64Run A64Run.Plan A64Run.Emit A64Run.Print

namespace A64Stave.JoinMain

def leanName (n : String) : String := "old_" ++ Corpus.irName n

def rename (i : Corpus.Item) : Done := { i.d with name := leanName i.d.name }

def irPath (pkg n : String) : String := s!"Ir.Code.{pkg}.at.{Ir.Extract.identPath s!"ops.{Corpus.irName n}"}"

def irOpts (pkg : String) : Ir.Extract.Options := .pkg "Ir.Code" pkg [.checked]

def typed (pkg : String) (M : Ir.Module) (n : String) : Except String Unit :=
  match Ir.Extract.extractWith (irOpts pkg) M [s!"ops.{Corpus.irName n}"] with
  | .ok _ => .ok ()
  | .error w => .error s!"refused by the reader of the IR: {w}"

def irText (pkg : String) (M : Ir.Module) (ns : List String) : Except String String := do
  let t ← Ir.Extract.writeWith (irOpts pkg) (← Ir.Extract.extractWith (irOpts pkg) M (ns.map fun n => s!"ops.{Corpus.irName n}"))
  return "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")

def hyps (d : Done) (f : String) : String :=
  let ps := fnParams d
  s!"(W : Ir.World) \{img : Mem} \{base : BitVec 64} (hl : {f}.Loaded img base) \{s : State}\n    (hp : Pre img base {d.lifted.u.sig.depth} s){binders ps}{argHyps d.lifted.u.sig ps}"

def hypsF (pkg : String) (d : Done) (f : String) : String :=
  (hyps d f).replace "(W : Ir.World)" s!"(W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.{pkg}.tab.types W.toFixed)"

def joinedSrc (pkg n : String) (d : Done) (fl : Bool) : String :=
  let f := d.name
  let g := d.lifted.u.sig
  let hy := if fl then hypsF pkg d f else hyps d f
  let jo := if fl then "joined_F" else "joined_of"
  let by_ := if fl then "bytes_ir_F" else "bytes_ir_of"
  let ps := fnParams d
  let call := app f ps
  let post := s!"Post {g.depth} {ls toString g.keep} s t"
  let res := resText g.ret g.fret
  let qs := if fl then sigCls g else []
  let args := ls (fun (p : (String × Width) × Nat) => s!"A64Stave.{if qs.getD p.2 .bits == .dbl then "F64" else "U"} {p.1.1}") ps.zipIdx
  let old (r : String) := s!"∃ k t, runN k s = some t ∧ {res} = {r} ∧ {post}"
  let value (r : String) := if fl && resCls g == .dbl then s!"(∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 {paren r} y)" else s!"v = some (A64Stave.U {paren r})"
  let new (r : String) := s!"∀ m, Ir.Code.Spec W Ir.Code.{pkg} {irPath pkg n} {args} m\n      fun v n => {value r} ∧ n = m"
  let endless := s!"(∀ k, (runN k s).isSome = true) ∧\n    ∀ m, A64Stave.Endless W Ir.Code.{pkg} {irPath pkg n} {args} m"
  let use := s!"({f}.same W {if fl then "hf " else ""}hl) {vals ps} hp rfl {anon ps.length}"
  let total := isTotal d.lifted
  let joined := s!"theorem {f}.joined {hy} :\n" ++
    (if total then
      s!"    ({old call}) ∧\n    {new call} := by\n  kernel_exact (A64Stave.{jo} {use}).1 _ rfl\n\n"
    else if g.exact then
      s!"    (∀ r, {call} = some r → ({old "r"}) ∧\n    {new "r"}) ∧\n    ({call} = none → {endless}) := by\n  have h := A64Stave.{jo} {use}\n  kernel_exact And.intro h.1 (h.2 rfl)\n\n"
    else
      s!"    ∀ r, {call} = some r → ({old "r"}) ∧\n    {new "r"} := by\n  kernel_exact (A64Stave.{jo} {use}).1\n\n")
  let free :=
    if total then
      s!"theorem {f}.bytes_ir {hy} :\n    ∃ r, ({old "r"}) ∧\n    {new "r"} :=\n  ⟨_, {f}.joined W {if fl then "hf " else ""}hl hp{String.join (ps.map fun p => " " ++ p.1)}{String.join ((List.range ps.length).map fun i => s!" h{i}")}⟩\n\n"
    else if g.exact then
      s!"theorem {f}.bytes_ir {hy} :\n    (∃ r, ({old "r"}) ∧\n    {new "r"}) ∨\n    ({endless}) := by\n  kernel_exact A64Stave.{by_} {use} rfl\n\n"
    else ""
  joined ++ free
where
  paren (r : String) : String := if r.any (· == ' ') then s!"({r})" else r

structure Entry where
  name : String
  args : List Sty
  ret : Sty

def sty? : String → Option Sty
  | "i8" => some .i8
  | "i16" => some .i16
  | "i32" => some .i32
  | "i64" => some .i64
  | "u8" => some .u8
  | "u16" => some .u16
  | "u32" => some .u32
  | "u64" => some .u64
  | "f64" => some .f64
  | _ => none

def styName : Sty → String
  | .i8 => ".i8"
  | .i16 => ".i16"
  | .i32 => ".i32"
  | .i64 => ".i64"
  | .u8 => ".u8"
  | .u16 => ".u16"
  | .u32 => ".u32"
  | .u64 => ".u64"
  | .f64 => ".f64"

def coreText (t : Sty) (a : String) : String :=
  match t with
  | .i8 | .i16 => s!"({a}.signExtend 32)"
  | .u8 | .u16 => s!"({a}.setWidth 32)"
  | _ => a

def signText (t : Sty) (a : String) : String := s!"A64Stave.{if t.isF then "F64" else if t.signed then "I" else "U"} {a}"

def outText (t : Sty) (r : String) : String :=
  match t with
  | .i8 | .u8 => signText t s!"({r}.setWidth 8)"
  | .i16 | .u16 => signText t s!"({r}.setWidth 16)"
  | _ => signText t r

def entryLines (ls : List String) : List (String × Except String Entry) :=
  ls.filterMap fun l => match (l.splitOn " ").filter (· ≠ "") with
    | n :: name :: ret :: args => some (n, match sty? ret, args.mapM sty? with
      | some r, some as => .ok ⟨name, as, r⟩
      | _, _ => .error s!"no rule for the type {", ".intercalate ((args ++ [ret]).filter fun t => (sty? t).isNone).eraseDups}")
    | _ => none

def entryOk (M : Ir.Module) (fl : Bool) (n : String) (e : Entry) : Except String Unit :=
  match Corpus.idOf M s!"ops.{e.name}", Corpus.idOf M s!"ops.{Corpus.irName n}" with
  | some f, some g =>
    if (if fl then wrapK else wrapOk) M f g e.args e.ret then .ok ()
    else .error s!"{e.name} is not casts of its arguments, one call of {n} and a cast of the result"
  | _, _ => .error s!"no function {e.name} in the IR"

def entrySrc (pkg n : String) (d : Done) (fl : Bool) (e : Entry) : String :=
  let f := d.name
  let g := d.lifted.u.sig
  let as := e.args.zipIdx.map fun (t, i) => (t, s!"a{i}")
  let bs := String.join (as.map fun (t, a) => s!" ({a} : BitVec {t.size.bits})")
  let hs := String.join (as.zipIdx.map fun ((t, a), i) =>
    let k := g.key i
    let at_ := if k < 64 then s!"gpr s {k}" else s!"low64 s {k - 64}"
    let r := if t.wd == .w then s!"({at_}).setWidth 32" else at_
    s!" (h{i} : {r} = {coreText t a})")
  let call := f ++ String.join (as.map fun (t, a) => " " ++ coreText t a)
  let tys := ls styName e.args
  let vs := ls (fun (p : Sty × String) => s!"A64Stave.TArg.mk {styName p.1} {p.2}") as
  let args := ls (fun (p : Sty × String) => signText p.1 p.2) as
  let old (r : String) := s!"∃ k t, runN k s = some t ∧ {resText g.ret g.fret} = {r} ∧ Post {g.depth} {ls toString g.keep} s t"
  let at_ := s!"Ir.Code.{pkg} {irPath pkg e.name}"
  let value (r : String) := if e.ret.isF then s!"(∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 {r} y)" else s!"v = some ({outText e.ret r})"
  let new (r : String) := s!"∀ m, Ir.Code.Spec W {at_} {args} m\n      fun v n => {value r} ∧ n = m"
  let ok := s!"theorem {f}.typed_ok : A64Stave.{if fl then "wrapK" else "wrapOk"} {at_} {irPath pkg n} {tys} {styName e.ret} = true := by\n  kernel_exact (Eq.refl true)\n\n"
  let head := s!"theorem {f}.typed (W : Ir.World){if fl then s!" (hf : A64Stave.FloatsOk Ir.Code.{pkg}.tab.types W.toFixed)" else ""} \{img : Mem} \{base : BitVec 64} (hl : {f}.Loaded img base) \{s : State}\n    (hp : Pre img base {g.depth} s){bs}{hs} :\n    A64Stave.HasSig {at_} {tys} {styName e.ret} ∧\n"
  let same := if fl then s!"A64Stave.entry_F ({f}.same W hf hl)" else s!"A64Stave.entry_of ({f}.same W hl)"
  let use := s!"  have h := {same} {irPath pkg e.name} {styName e.ret} {vs} {f}.typed_ok rfl {if fl then "rfl rfl " else ""}hp rfl {anon as.length}\n"
  ok ++ head ++
    (if isTotal d.lifted then s!"    ({old s!"{call}"}) ∧\n    {new s!"({call})"} := by\n{use}  kernel_exact And.intro h.1 (h.2.1 _ rfl)\n\n"
    else if g.exact then
      s!"    (∀ r, {call} = some r → ({old "r"}) ∧\n    {new "r"}) ∧\n    ({call} = none → (∀ k, (runN k s).isSome = true) ∧\n    ∀ m, A64Stave.Endless W {at_} {args} m) := by\n{use}  kernel_exact And.intro h.1 (And.intro h.2.1 (h.2.2 rfl))\n\n"
    else s!"    ∀ r, {call} = some r → ({old "r"}) ∧\n    {new "r"} := by\n{use}  kernel_exact And.intro h.1 h.2.1\n\n") ++
    s!"#print axioms {f}.typed\n"

def axiomsSrc (d : Done) : String :=
  s!"#print axioms {d.name}.joined\n" ++ (if isTotal d.lifted || d.lifted.u.sig.exact then s!"#print axioms {d.name}.bytes_ir\n" else "")

def one (pkg : String) (fs : Corpus.Loosed) (all : List Corpus.Item) (es : List (String × Entry)) (i : Corpus.Item) : String :=
  let d := rename i
  let cs := i.callees.filterMap fun c => (all.find? (·.d.name == c)).map rename
  s!"section {d.name}\n\n" ++ emitFn cs d.name d.lifted ++
    s!"stave_check {d.name} {irPath pkg i.d.name}{String.join (i.callees.map fun c => s!" ({leanName c} {irPath pkg c})")}\n\n" ++
    joinedSrc pkg i.d.name d (fs.any (·.1 == i.d.name)) ++ axiomsSrc d ++
    String.join ((es.filter (·.1 == i.d.name)).map fun p => entrySrc pkg i.d.name d (fs.any (·.1 == i.d.name)) p.2) ++ s!"\nend {d.name}\n\n"

end A64Stave.JoinMain

open A64Stave A64Stave.JoinMain in
def main (argv : List String) : IO UInt32 := do
  let pkg :: irFile :: req :: more := argv | IO.eprintln "usage: a64join PACKAGE IRTEXT REQUEST [TYPES]"; return 2
  let wanted ← match more with
    | [] => pure []
    | [f] => pure (entryLines (← IO.FS.lines f).toList)
    | _ => IO.eprintln "usage: a64join PACKAGE IRTEXT REQUEST [TYPES]"; return 2
  let lines := (← IO.FS.lines req).toList
  let items := Corpus.liftAll lines
  let err ← IO.getStderr
  let .ok [(_, M)] := Ir.Read.numbered [← IO.FS.readBinFile irFile] | IO.eprintln "the IR text was not read as one module"; return 2
  let mut good : List Corpus.Item := []
  let mut bad := 0
  let mut fs : Corpus.Loosed := []
  for (n, r) in items do
    let old := fs
    let v : Except String (Corpus.Item × Corpus.Loosed) := do
      let i ← r.mapError fun w => s!"not lifted: {w}"
      if let some c := i.callees.find? fun c => good.all (·.d.name != c) then .error s!"refused callee {c}"
      if let some w := Corpus.early i then .error s!"refused {w}"
      match Corpus.verdict M "ops." i old with
      | .ok q =>
        if q.any (·.1 == i.d.name) && !M.tab.target.startsWith "aarch64" then
          throw s!"refused float operations: the theorem is only for IR made for aarch64, this IR was made for {M.tab.target}"
        typed pkg M i.d.name
        return (i, q)
      | .error w => .error s!"refused {w.text (i.d.lifted.u.heads.map (·.pc))}"
    match v with
    | .ok (i, q) => good := i :: good; fs := q; err.putStrLn s!"{n} accepted {leanName n}"
    | .error w => bad := bad + 1; err.putStrLn s!"{n} {w}"
  let all := good.reverse
  if all.isEmpty then return 1
  let mut entries : List (String × Entry) := []
  for (n, e) in wanted do
    if all.any (·.d.name == n) then
      let v : Except String Entry := do
        let e ← e
        entryOk M (fs.any (·.1 == n)) n e
        typed pkg M e.name
        return e
      match v with
      | .ok e => entries := entries ++ [(n, e)]; err.putStrLn s!"{n} typed {e.name}"
      | .error w => err.putStrLn s!"{n} untyped {w}"
  match irText pkg M (all.map (·.d.name) ++ entries.map (·.2.name)) with
  | .error w => IO.eprintln s!"the IR was not written: {w}"; return 2
  | .ok t => IO.print s!"import A64Stave\nimport IrCode.Text\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n{t}\n"
  IO.print "open A64 A64Run\nset_option linter.unusedVariables false\n\n"
  for i in all do IO.print (one pkg fs all entries i)
  return if bad == 0 then 0 else 1
