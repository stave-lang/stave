import StaveOwn.Semantics

namespace StaveOwn

open StaveCore (IntTy BinOp CmpOp UnOp CastK ArOp Mode nth?)

def intName : IntTy → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .isize => "isize"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .usize => "usize"

def Ty.text : Ty → String
  | .int t => intName t
  | .bool => "bool"
  | .unit => "()"
  | .adt d => s!"T{d}"
  | .opt t => s!"Option<{t.text}>"
  | .arr t n => s!"[{t.text}; {n}]"
  | .ref m t => (if m then "&mut " else "&") ++ t.text
  | .slice m t => (if m then "&mut " else "&") ++ s!"[{t.text}]"

def modeText : Mode → String
  | .chk => "" | .wrap => "%" | .sat => "|"

def binText : BinOp → String
  | .arith .add m => "+" ++ modeText m
  | .arith .sub m => "-" ++ modeText m
  | .arith .mul m => "*" ++ modeText m
  | .div => "/" | .rem => "%"
  | .band => "&" | .bor => "|" | .bxor => "^"
  | .shl => "<<" | .shr => ">>" | .shlw => "<<%"

def cmpText : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def unText : UnOp → String
  | .neg => "-" | .bnot => "~" | .lnot => "!"

def castText : CastK → String
  | .exact => "as" | .wrap => "as%" | .sat => "as|"

def commas (ss : List String) : String := ", ".intercalate ss

def isEnum (T : List TypeDecl) (d : TypeId) : Bool :=
  match nth? T d with
  | some td => td.isEnum
  | none => false

def fieldsText (ss : List String) : String :=
  commas (ss.zipIdx.map fun (s, i) => s!"f{i}: {s}")

def conText (T : List TypeDecl) (full : Bool) (h : Head) (k : Nat) (ss : List String) : String :=
  match h with
  | .opt t =>
    let base := if full then s!"Option::<{t.text}>" else "Option"
    if k = 0 then base ++ ".None" else s!"{base}.Some({commas ss})"
  | .user d =>
    if isEnum T d then
      if ss.isEmpty then s!"T{d}.V{k}" else s!"T{d}.V{k}({commas ss})"
    else if ss.isEmpty then "T" ++ toString d ++ ".{}"
    else "T" ++ toString d ++ ".{ " ++ fieldsText ss ++ " }"

mutual

def Pat.text (T : List TypeDecl) : Pat → String
  | .wild => "_"
  | .bind _ x => s!"x{x}"
  | .int z => toString z
  | .bool b => toString b
  | .con h k ps => conText T false h k (patTexts T ps)
termination_by structural q => q

def patTexts (T : List TypeDecl) : List Pat → List String
  | [] => []
  | q :: qs => q.text T :: patTexts T qs
termination_by structural qs => qs

end

mutual

def Expr.text (T : List TypeDecl) : Expr → String
  | .int t z => if z < 0 then s!"({z}{intName t})" else s!"{z}{intName t}"
  | .opaque t z => s!"({z}{intName t} + ((env.count() as% {intName t}) -% 1{intName t}))"
  | .bool b => toString b
  | .copy p => p.text T
  | .move x => s!"x{x}"
  | .ref m p => (if m then "&mut " else "&") ++ p.text T
  | .sub m p e1 e2 =>
    s!"{if m then "&mut " else "&"}{p.base T}[{e1.text T}..{e2.text T}]"
  | .len p => s!"{p.base T}.len()"
  | .un op e => s!"({unText op}{e.text T})"
  | .bin op e1 e2 => s!"({e1.text T} {binText op} {e2.text T})"
  | .cmp op e1 e2 => s!"({e1.text T} {cmpText op} {e2.text T})"
  | .land e1 e2 => s!"({e1.text T} && {e2.text T})"
  | .lor e1 e2 => s!"({e1.text T} || {e2.text T})"
  | .cast k e t => s!"({e.text T} {castText k} {intName t})"
  | .ifte c e1 e2 => s!"(if {c.text T} then {e1.text T} else {e2.text T})"
  | .con h k es => conText T true h k (exprTexts T es)
  | .arr es => s!"[{commas (exprTexts T es)}]"
  | .call f es => s!"f{f}({commas (exprTexts T es)})"
  | .replace r e => s!"mem.replace({r.text T}, {e.text T})"
  | .swap r1 r2 => s!"mem.swap({r1.text T}, {r2.text T})"
  | .drop e => s!"mem.drop({e.text T})"
termination_by structural e => e

def exprTexts (T : List TypeDecl) : List Expr → List String
  | [] => []
  | e :: es => e.text T :: exprTexts T es
termination_by structural es => es

def Place.text (T : List TypeDecl) : Place → String
  | .var x => s!"x{x}"
  | .tmp e => e.text T
  | .field p i => s!"{p.text T}.f{i}"
  | .index p e => s!"{p.base T}[{e.text T}]"
  | .deref p => s!"(*{p.text T})"
termination_by structural p => p

def Place.base (T : List TypeDecl) : Place → String
  | .var x => s!"x{x}"
  | .tmp e => e.text T
  | .field p i => s!"{p.text T}.f{i}"
  | .index p e => s!"{p.base T}[{e.text T}]"
  | .deref p => p.text T
termination_by structural p => p

end

def unwrap (s : String) : String :=
  ((s.drop 1).dropEnd 1).toString

def Expr.top (T : List TypeDecl) (e : Expr) : String :=
  match e with
  | .un _ _ | .bin _ _ _ | .cmp _ _ _ | .land _ _ | .lor _ _ | .cast _ _ _ | .ifte _ _ _ =>
    unwrap (e.text T)
  | _ => e.text T

def Place.top (T : List TypeDecl) : Place → String
  | .deref p => s!"*{p.text T}"
  | .tmp e => e.top T
  | p => p.text T

def Place.hole : Place → String
  | .var x => s!"x{x}"
  | .field p i => s!"{p.hole}.f{i}"
  | .deref p => p.hole
  | .tmp _ => "?"
  | .index _ _ => "?"

structure Out where
  lines : Array String := #[]

def Out.next (o : Out) : Nat := o.lines.size + 1

def Out.put (o : Out) (ind : Nat) (s : String) : Out :=
  ⟨o.lines.push (String.ofList (List.replicate (4 * ind) ' ') ++ s)⟩

def simple (ind : Nat) (s : String) (st : Stmt) (o : Out) : Stmt × Out :=
  (.at o.next st, o.put ind s)

def printText (tag : Nat) (ps : List Place) : String :=
  if ps.isEmpty then s!"io.print(\"p{tag}\\n\");"
  else
    let holes := ps.foldl (fun t p => t ++ " {" ++ p.hole ++ "}") ""
    s!"io.print(f\"p{tag}{holes}\\n\");"

mutual

def Stmt.emit (T : List TypeDecl) : Stmt → Nat → Out → Stmt × Out
  | .at _ st, ind, o => st.emit T ind o
  | .decl x m t none, ind, o =>
    simple ind s!"let {if m then "mut " else ""}x{x}: {t.text};" (.decl x m t none) o
  | .decl x m t (some e), ind, o =>
    simple ind s!"let {if m then "mut " else ""}x{x}: {t.text} = {e.top T};" (.decl x m t (some e)) o
  | .letP q p, ind, o => simple ind s!"let {q.text T} = {p.top T};" (.letP q p) o
  | .assign p e, ind, o => simple ind s!"{p.top T} = {e.top T};" (.assign p e) o
  | .opAssign op p e, ind, o =>
    simple ind s!"{p.top T} {binText op}= {e.top T};" (.opAssign op p e) o
  | .expr e, ind, o => simple ind s!"{e.text T};" (.expr e) o
  | .print tag ps, ind, o => simple ind (printText tag ps) (.print tag ps) o
  | .brk, ind, o => simple ind "break;" .brk o
  | .cont, ind, o => simple ind "continue;" .cont o
  | .ret none, ind, o => simple ind "return;" (.ret none) o
  | .ret (some e), ind, o => simple ind s!"return {e.top T};" (.ret (some e)) o
  | .ifte c a b, ind, o =>
    let l := o.next
    let (a', o) := emitL T a (ind + 1) (o.put ind ("if " ++ c.top T ++ " {"))
    if b.isEmpty then (.at l (.ifte c a' []), o.put ind "}")
    else
      let (b', o) := emitL T b (ind + 1) (o.put ind "} else {")
      (.at l (.ifte c a' b'), o.put ind "}")
  | .matchS p arms, ind, o =>
    let l := o.next
    let (arms', o) := emitArms T arms (ind + 1) (o.put ind ("match " ++ p.top T ++ " {"))
    (.at l (.matchS p arms'), o.put ind "}")
  | .whileS c body, ind, o =>
    let l := o.next
    let (body', o) := emitL T body (ind + 1) (o.put ind ("while " ++ c.top T ++ " {"))
    (.at l (.whileS c body'), o.put ind "}")
  | .loopS body, ind, o =>
    let l := o.next
    let (body', o) := emitL T body (ind + 1) (o.put ind "loop {")
    (.at l (.loopS body'), o.put ind "}")
  | .forRange x t lo hi incl body, ind, o =>
    let l := o.next
    let head := s!"for x{x} in {lo.text T}{if incl then "..=" else ".."}{hi.text T}"
    let (body', o) := emitL T body (ind + 1) (o.put ind (head ++ " {"))
    (.at l (.forRange x t lo hi incl body'), o.put ind "}")
  | .forArr q e body, ind, o =>
    let l := o.next
    let (body', o) := emitL T body (ind + 1) (o.put ind (s!"for {q.text T} in {e.top T}" ++ " {"))
    (.at l (.forArr q e body'), o.put ind "}")
  | .block ss, ind, o =>
    let l := o.next
    let (ss', o) := emitL T ss (ind + 1) (o.put ind "{")
    (.at l (.block ss'), o.put ind "}")
termination_by structural st => st

def emitL (T : List TypeDecl) : List Stmt → Nat → Out → List Stmt × Out
  | [], _, o => ([], o)
  | st :: ss, ind, o =>
    let (st', o) := st.emit T ind o
    let (ss', o) := emitL T ss ind o
    (st' :: ss', o)
termination_by structural ss => ss

def emitArms (T : List TypeDecl) :
    List (Pat × List Stmt) → Nat → Out → List (Pat × List Stmt) × Out
  | [], _, o => ([], o)
  | (q, ss) :: r, ind, o =>
    let (ss', o) := emitL T ss (ind + 1) (o.put ind (q.text T ++ " => {"))
    let (r', o) := emitArms T r ind (o.put ind "}")
    ((q, ss') :: r', o)
termination_by structural arms => arms

end

def ctorFields (τs : List Ty) : String :=
  commas (τs.zipIdx.map fun (t, i) => s!"f{i}: {t.text}")

def lead : List Ty → Option IntTy
  | .int t :: _ => some t
  | _ => none

def spoiled (t : IntTy) : String := s!"4000000000{intName t}"

def ints (τs : List Ty) : List (Nat × IntTy) :=
  τs.zipIdx.filterMap fun (t, i) => match t with
    | .int k => some (i, k)
    | _ => none

def dropArm (d k : Nat) (τs : List Ty) : String :=
  let names := τs.zipIdx.map fun (t, i) => if t matches .int _ then s!"a{i}" else "_"
  let pat := if τs.isEmpty then "" else s!"({commas names})"
  let shown := match lead τs with
    | some _ => "io.print(f\"drop " ++ s!"T{d}.{k}" ++ " {a0}\\n\");"
    | none => "io.print(\"drop " ++ s!"T{d}.{k}" ++ "\\n\");"
  let after := (ints τs).map fun (i, t) => s!" *a{i} = {spoiled t};"
  s!"T{d}.V{k}{pat} => " ++ "{ " ++ shown ++ String.join after ++ " }"

def dropText (d : Nat) (td : TypeDecl) : String :=
  let body :=
    if td.isEnum then
      let arms := td.ctors.zipIdx.map fun (τs, k) => dropArm d k τs
      "match self { " ++ " ".intercalate arms ++ " }"
    else
      let τs := td.ctors.headD []
      let shown := match lead τs with
        | some _ => "io.print(f\"drop " ++ s!"T{d}.0" ++ " {self.f0}\\n\");"
        | none => "io.print(\"drop " ++ s!"T{d}.0" ++ "\\n\");"
      shown ++ String.join ((ints τs).map fun (i, t) => s!" self.f{i} = {spoiled t};")
  s!"impl Drop for T{d} " ++ "{ fn drop(&mut self) { " ++ body ++ " } }"

def TypeDecl.put (d : Nat) (td : TypeDecl) (o : Out) : Out :=
  let head :=
    if td.isEnum then
      let vs := td.ctors.zipIdx.map fun (τs, k) =>
        if τs.isEmpty then s!"V{k}" else s!"V{k}({commas (τs.map Ty.text)})"
      s!"enum T{d} " ++ "{ " ++ commas vs ++ " }"
    else if (td.ctors.headD []).isEmpty then s!"struct T{d} " ++ "{}"
    else s!"struct T{d} " ++ "{ " ++ ctorFields (td.ctors.headD []) ++ " }"
  let o := o.put 0 head
  let o := if td.isCopy then o.put 0 (s!"impl Copy for T{d} " ++ "{}") else o
  if td.hasDrop then o.put 0 (dropText d td) else o

def Fn.emit (T : List TypeDecl) (name : String) (f : Fn) (o : Out) : Fn × Out :=
  let ps := commas (f.params.map fun (x, t) => s!"x{x}: {t.text}")
  let ret := if f.ret = .unit then "" else s!" -> {f.ret.text}"
  let (body, o) := emitL T f.body 1 ((o.put 0 "").put 0 (s!"fn {name}({ps}){ret}" ++ " {"))
  ({ f with body := body }, o.put 0 "}")

def header : Out := ⟨#["import std.env;", "import std.io;", "import std.mem;", ""]⟩

def Prog.emit (P : Prog) : Prog × String :=
  let o := P.types.zipIdx.foldl (fun o (td, d) => td.put d o) header
  let (fns, o) := P.fns.zipIdx.foldl (init := (([] : List Fn), o)) fun (fs, o) (f, i) =>
    let (f', o) := f.emit P.types (if i = P.main then "main" else s!"f{i}") o
    (f' :: fs, o)
  ({ P with fns := fns.reverse }, "\n".intercalate o.lines.toList ++ "\n")

def Outcome.text (o : Outcome) : String :=
  "\n".intercalate (o.lines.map Line.text ++ [o.fin.text]) ++ "\n"

end StaveOwn
