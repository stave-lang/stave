import A64Run.Lift

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave.Print

open A64 (Width ShiftKind)
open A64Run (E Bin Cnd Cmp Rhs Prog Fn Callee)

abbrev Out (α : Type) := Except String α

structure Src where
  name : String
  callees : List String
  u : Fn
  ps : List Prog

def keywords : List String :=
  ["fn", "let", "mut", "const", "static", "struct", "enum", "trait", "impl", "for", "in", "while", "loop", "if", "then",
    "else", "match", "return", "break", "continue", "pub", "import", "as", "from", "needs", "dispatch", "unsafe", "extern",
    "self", "Self", "true", "false", "tail", "masked", "scalar", "exact", "align", "copy", "type", "view", "scope", "spawn",
    "strict", "emulate", "test", "allocator", "kernel", "requires", "ensures", "rec", "without", "invariant", "decreases",
    "ghost", "pure", "spec", "forall", "exists", "derive", "async", "await", "yield", "effect", "result"]

def builtins : List String :=
  ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "isize", "usize", "f16", "bf16", "f32", "f64", "bool", "char",
    "str", "never", "main", "pc", "_"]

def isLocal (s : String) : Bool :=
  let ds (l : List Char) := !l.isEmpty && l.all Char.isDigit
  match s.toList with
  | c :: l =>
    ("vtzixjyw".toList.contains c && ds l) || (c == 's' && ds (l.filter (· != '_')) && l.contains '_') ||
      (c == 'h' && ds (l.filter (· != 'v')) && l.contains 'v')
  | [] => false

def okChar (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

def staveName (s : String) : Out String :=
  let r := s.map fun c => if c == '.' then '_' else c
  if r.isEmpty || !r.toList.all okChar || ((r.toList.head?.map Char.isDigit).getD true) then
    .error s!"name {s} is not a Stave name"
  else if keywords.contains r || builtins.contains r || isLocal r then .ok (r ++ "_")
  else .ok r

def uT : Width → String
  | .w => "u32"
  | .x => "u64"

def sT : Width → String
  | .w => "i32"
  | .x => "i64"

def two (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def lit (w : Width) (n : Nat) : String := s!"{n % 2 ^ w.bits}{uT w}"
def asS (w : Width) (s : String) : String := s!"({s} as% {sT w})"
def asU (w : Width) (s : String) : String := s!"({s} as% {uT w})"

def conv (k w : Width) (s : String) : String :=
  match k, w with
  | .w, .x => s!"({s} as u64)"
  | .x, .w => s!"({s} as% u32)"
  | _, _ => s

structure Var where
  w : Width
  zeros : Nat

structure Cx where
  pre : String
  rw : Width
  names : List String
  callees : List Callee
  heads : List (List Width)
  entry : Bool
  size : Nat

abbrev Vars := Array Var

def litOf : E → Width → Option Nat
  | .lit n, w => some (n % 2 ^ w.bits)
  | .low a, .w => litOf a .w
  | .sx a, .w => litOf a .w
  | _, _ => none

def litZeros (n : Nat) : Nat := if n % 4 == 0 then 2 else if n % 2 == 0 then 1 else 0

def zeros (vs : Vars) : E → Nat
  | .lit n => litZeros n
  | .var _ i => (vs[i]?.map (·.zeros)).getD 0
  | .bin .and a b => max (zeros vs a) (zeros vs b)
  | .bin .add a b => min (zeros vs a) (zeros vs b)
  | .bin .sub a b => min (zeros vs a) (zeros vs b)
  | .bin .or a b => min (zeros vs a) (zeros vs b)
  | .bin .xor a b => min (zeros vs a) (zeros vs b)
  | .shi .lsl a k => min 2 (zeros vs a + k)
  | .low a => zeros vs a
  | _ => 0

def rhsZeros (vs : Vars) : Rhs → Nat
  | .val e => zeros vs e
  | .sel _ a b => min (zeros vs a) (zeros vs b)

def divU (w : Width) (x y : String) : Option Nat → Out String
  | some 0 => .ok (lit w 0)
  | some n => .ok s!"({x} / {lit w n})"
  | none =>
    let z := s!"({y} == {lit w 0})"
    .ok s!"{z}.select({lit w 0}, {x} / {z}.select({lit w 1}, {y}))"

def divS (w : Width) (x y : String) : Option Nat → Out String
  | some n =>
    if n == 0 then .ok (lit w 0)
    else if n == 2 ^ w.bits - 1 then .ok s!"({lit w 0} -% {x})"
    else if n < 2 ^ (w.bits - 1) then .ok (asU w s!"({asS w x} / {n}{sT w})")
    else .ok (asU w s!"({asS w x} / (-{2 ^ w.bits - n}{sT w}))")
  | none =>
    let z := s!"({y} == {lit w 0})"
    let n := s!"({y} == {lit w (2 ^ w.bits - 1)})"
    .ok s!"{z}.select({lit w 0}, {n}.select({lit w 0} -% {x}, ({asS w x} / ({z} | {n}).select(1{sT w}, {asS w y})) as% {uT w}))"

def pBin (w : Width) (x y : String) (d : Option Nat) : Bin → Out String
  | .add => .ok s!"({x} +% {y})"
  | .sub => .ok s!"({x} -% {y})"
  | .mul => .ok s!"({x} *% {y})"
  | .and => .ok s!"({x} & {y})"
  | .or => .ok s!"({x} | {y})"
  | .xor => .ok s!"({x} ^ {y})"
  | .shl => .ok s!"({x} <<% {y})"
  | .shr => .ok s!"({x} >>% {y})"
  | .sar => .ok (asU w s!"({asS w x} >>% {asS w y})")
  | .udiv => divU w x y d
  | .sdiv => divS w x y d

def pShi (w : Width) (x : String) (k : Nat) (o : ShiftKind) : Out String :=
  if k ≥ w.bits then .error s!"shift of {w.bits} bits by {k}"
  else match o with
  | .lsl => .ok s!"({x} <<% {k}{uT w})"
  | .lsr => .ok s!"({x} >>% {k}{uT w})"
  | .asr => .ok (asU w s!"({asS w x} >>% {k}{sT w})")
  | .ror =>
    if k == 0 then .error "rotate by 0"
    else .ok s!"(({x} >>% {k}{uT w}) | ({x} <<% {w.bits - k}{uT w}))"

def pV (c : Cx) (vs : Vars) (k : Width) (i : Nat) : Out String :=
  match vs[i]? with
  | some v => if v.w == k then .ok s!"{c.pre}v{i}" else .error s!"variable {i} is read at the wrong width"
  | none => .error s!"variable {i} is not defined"

def pE (c : Cx) (vs : Vars) : E → Width → Out String
  | .lit n, w => .ok (lit w n)
  | .var k i, w => do return conv k w (← pV c vs k i)
  | .bin o a b, w => do pBin w (← pE c vs a w) (← pE c vs b w) (litOf b w) o
  | .shi o a k, w => do pShi w (← pE c vs a w) k o
  | .not a, w => do return s!"(~{← pE c vs a w})"
  | .low a, w => do return conv .w w (← pE c vs a .w)
  | .sx a, .w => pE c vs a .w
  | .sx a, .x => do return s!"(({asS .w (← pE c vs a .w)} as i64) as% u64)"
  | .mulh false a b, w => do return conv .x w s!"{← pE c vs a .x}.mul_hi({← pE c vs b .x})"
  | .mulh true a b, w => do
    return conv .x w s!"({asS .x (← pE c vs a .x)}.mul_hi({asS .x (← pE c vs b .x)}) as% u64)"

def pCmp (w : Width) (x y : String) : Cmp → String
  | .eq => s!"({x} == {y})"
  | .ne => s!"({x} != {y})"
  | .ult => s!"({x} < {y})"
  | .ule => s!"({x} <= {y})"
  | .slt => s!"({asS w x} < {asS w y})"
  | .sle => s!"({asS w x} <= {asS w y})"

def pC (c : Cx) (vs : Vars) : Cnd → Out String
  | .tt => .ok "true"
  | .ff => .ok "false"
  | .cmp o w a b => do return pCmp w (← pE c vs a w) (← pE c vs b w) o
  | .bit w a k => do
    if k ≥ w.bits then .error s!"bit {k} of {w.bits}"
    return s!"((({← pE c vs a w} >>% {k}{uT w}) & {lit w 1}) != {lit w 0})"
  | .carry w a b => do
    let x ← pE c vs a w
    return s!"(({x} +% {← pE c vs b w}) < {x})"
  | .addOv w a b => do
    let x ← pE c vs a w
    let y ← pE c vs b w
    let r := s!"({x} +% {y})"
    return s!"({asS w s!"(({x} ^ {r}) & ({y} ^ {r}))"} < 0{sT w})"
  | .subOv w a b => do
    let x ← pE c vs a w
    let y ← pE c vs b w
    let r := s!"({x} -% {y})"
    return s!"({asS w s!"(({x} ^ {y}) & ({x} ^ {r}))"} < 0{sT w})"
  | .not a => do return s!"(!{← pC c vs a})"
  | .and a b => do return s!"({← pC c vs a} & {← pC c vs b})"
  | .or a b => do return s!"({← pC c vs a} | {← pC c vs b})"

def pR (c : Cx) (vs : Vars) (w : Width) : Rhs → Out String
  | .val e => pE c vs e w
  | .sel q a b => do return s!"{← pC c vs q}.select({← pE c vs a w}, {← pE c vs b w})"

def pArgs (c : Cx) (vs : Vars) : List (Width × E) → List Width → Out (List String)
  | [], [] => .ok []
  | (w, e) :: as, v :: ws => do
    if w != v then .error "an argument has the wrong width"
    return (← pE c vs e w) :: (← pArgs c vs as ws)
  | _, _ => .error "wrong number of arguments"

def pJump (c : Cx) (ind : String) (vs : Vars) (h : Nat) (as : List (Width × E)) (out : Array String) : Out (Array String) := do
  if h == 0 then .error "jump to the entry"
  let some ws := c.heads[h]? | .error s!"jump to head {h}, which does not exist"
  let xs ← pArgs c vs as ws
  let js := (xs.zip ws).zipIdx
  let out := js.foldl (fun o ((x, w), j) => o.push s!"{ind}let t{two j}: {uT w} = {x};") out
  let out := js.foldl (fun o (_, j) => o.push s!"{ind}s{h}_{two j} = t{two j};") out
  let out := if c.heads.length > 2 then out.push s!"{ind}pc = {h}u32;" else out
  return if c.entry then out else out.push s!"{ind}continue;"

def z (k : Nat) : String := s!"z{two k}"

def pick (i : String) : Nat → Nat → String
  | 0, _ => ""
  | 1, k => z k
  | n + 1, k => s!"({i} == {k}u64).select({z k}, {pick i n (k + 1)})"

def pair (a b : String) : String := s!"(({a} as u64) | (({b} as u64) <<% 32u64))"

inductive Place where
  | at (k : Nat)
  | dyn (e : E)

def place (c : Cx) (vs : Vars) (w : Width) (off : E) : Out Place :=
  let n := w.bits / 8
  match off with
  | .lit o =>
    if o % 4 != 0 then .error s!"stack offset {o} is not a multiple of 4"
    else if o + n > c.size then .error s!"stack offset {o} is outside the frame of {c.size} bytes"
    else .ok (.at (o / 4))
  | e =>
    if c.size < n then .error s!"the frame of {c.size} bytes is too small"
    else if zeros vs e < 2 then .error "a computed stack offset is not shown to be a multiple of 4"
    else .ok (.dyn e)

def pLoad (c : Cx) (ind : String) (t : Nat) (vs : Vars) (w : Width) (off : E) (out : Array String) : Out (Array String) := do
  let cells := c.size / 4
  let to := s!"{ind}let {c.pre}v{vs.size}: {uT w} = "
  match ← place c vs w off, w with
  | .at k, .w => return out.push s!"{to}{z k};"
  | .at k, .x => return out.push s!"{to}{pair (z k) (z (k + 1))};"
  | .dyn e, .w => return (out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x} >>% 2u64);").push s!"{to}{pick s!"i{t}" cells 0};"
  | .dyn e, .x =>
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x} >>% 2u64);"
    let out := out.push s!"{ind}let j{t}: u64 = (i{t} +% 1u64);"
    return out.push s!"{to}{pair (pick s!"i{t}" cells 0) (pick s!"j{t}" cells 0)};"

def pStore (c : Cx) (ind : String) (t : Nat) (vs : Vars) (w : Width) (off v : E) (out : Array String) : Out (Array String) := do
  let cells := List.range (c.size / 4)
  let x ← pE c vs v w
  match ← place c vs w off, w with
  | .at k, .w => return out.push s!"{ind}{z k} = {x};"
  | .at k, .x =>
    let out := out.push s!"{ind}let x{t}: u64 = {x};"
    let out := out.push s!"{ind}{z k} = (x{t} as% u32);"
    return out.push s!"{ind}{z (k + 1)} = ((x{t} >>% 32u64) as% u32);"
  | .dyn e, .w =>
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x} >>% 2u64);"
    let out := out.push s!"{ind}let x{t}: u32 = {x};"
    return cells.foldl (fun o k => o.push s!"{ind}{z k} = (i{t} == {k}u64).select(x{t}, {z k});") out
  | .dyn e, .x =>
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x} >>% 2u64);"
    let out := out.push s!"{ind}let j{t}: u64 = (i{t} +% 1u64);"
    let out := out.push s!"{ind}let x{t}: u64 = {x};"
    let out := out.push s!"{ind}let y{t}: u32 = (x{t} as% u32);"
    let out := out.push s!"{ind}let w{t}: u32 = ((x{t} >>% 32u64) as% u32);"
    return cells.foldl (fun o k =>
      o.push s!"{ind}{z k} = (i{t} == {k}u64).select(y{t}, (j{t} == {k}u64).select(w{t}, {z k}));") out

def pCall (c : Cx) (ind : String) (vs : Vars) (total : Bool) (w : Width) (g : Nat) (as : List (Width × E))
    (out : Array String) : Out (Array String) := do
  if g ≥ A64Run.fbase then .error "float operations have no Stave text yet"
  let some q := c.callees[g]? | .error s!"callee {g} does not exist"
  let some f := c.names[g]? | .error s!"callee {g} has no name"
  if q.sig.ret != w then .error s!"the result of {f} has the wrong width"
  if q.total != total then .error s!"the call of {f} is of the wrong kind"
  return out.push s!"{ind}let {c.pre}v{vs.size}: {uT w} = {f}({", ".intercalate (← pArgs c vs as q.sig.args)});"

def pP (c : Cx) (ind : String) (t : Nat) (vs : Vars) (p : Prog) (out : Array String) : Out (Array String) :=
  match p with
  | .ret e => do return out.push s!"{ind}return {← pE c vs e c.rw};"
  | .bind w r k => do
    pP c ind (t + 1) (vs.push ⟨w, rhsZeros vs r⟩) k (out.push s!"{ind}let {c.pre}v{vs.size}: {uT w} = {← pR c vs w r};")
  | .ite q a b => do
    let out := out.push (s!"{ind}if {← pC c vs q} " ++ "{")
    let out ← pP c (ind ++ "    ") (t + 1) vs a out
    let out ← pP c (ind ++ "    ") (t + 1) vs b (out.push (ind ++ "} else {"))
    return out.push (ind ++ "}")
  | .jump h as => pJump c ind vs h as out
  | .callT w g as k => do pP c ind (t + 1) (vs.push ⟨w, 0⟩) k (← pCall c ind vs true w g as out)
  | .callP w g as k => do pP c ind (t + 1) (vs.push ⟨w, 0⟩) k (← pCall c ind vs false w g as out)
  | .load w off k => do pP c ind (t + 1) (vs.push ⟨w, 0⟩) k (← pLoad c ind t vs w off out)
  | .store w size off v k => do
    if size != c.size then .error "a store names another frame size"
    pP c ind (t + 1) vs k (← pStore c ind t vs w off v out)

def params (ws : List Width) : Vars := (ws.map fun w => ⟨w, 0⟩).toArray

def pHead (c : Cx) (ind : String) (h : Nat) (ws : List Width) (p : Prog) (out : Array String) : Out (Array String) :=
  let c := { c with pre := s!"h{h}", entry := false }
  pP c ind 0 (params ws) p
    (ws.zipIdx.foldl (fun o (w, j) => o.push s!"{ind}let h{h}v{j}: {uT w} = s{h}_{two j};") out)

def pChain (c : Cx) (ind : String) : List ((List Width × Prog) × Nat) → Array String → Out (Array String)
  | [], out => .ok out
  | [((ws, p), h)], out => pHead c ind h ws p out
  | ((ws, p), h) :: hs, out => do
    let out ← pHead c (ind ++ "    ") h ws p (out.push (s!"{ind}if pc == {h}u32 " ++ "{"))
    let out ← pChain c (ind ++ "    ") hs (out.push (ind ++ "} else {"))
    return out.push (ind ++ "}")

inductive Abi where
  | c
  | stave
  deriving DecidableEq

def Abi.head : Abi → String
  | .c => "pub extern \"C\" fn"
  | .stave => "pub fn"

def reserved (n : String) : Bool := n == "_start" || n.startsWith "__stave"

def function (s : Src) (abi : Abi := .stave) : Out String := do
  let heads := s.u.heads.map (·.params)
  let args := s.u.sig.args
  let size := s.u.size
  let name ← staveName s.name
  if abi == .c && reserved name then .error s!"name {s.name} is reserved by the compiler, extern \"C\" cannot have it"
  let names ← s.callees.mapM staveName
  if names.length != s.u.callees.length then .error "wrong number of callee names"
  if names.contains name then .error "recursion"
  if heads.length != s.ps.length then .error "heads and bodies differ in number"
  if heads.head? != some args then .error "the entry does not take the arguments of the function"
  if size % 4 != 0 || size > 256 then .error s!"frame of {size} bytes"
  let c : Cx := ⟨"", s.u.sig.ret, names, s.u.callees, heads, true, size⟩
  let some (entry, loops) := (match (heads.zip s.ps).zipIdx with | [] => none | e :: l => some (e, l)) | .error "no entry"
  let ps := ", ".intercalate (args.zipIdx.map fun (w, i) => s!"v{i}: {uT w}")
  let out := #[s!"{abi.head} {name}({ps}) -> {uT s.u.sig.ret} " ++ "{"]
  let out := (List.range (size / 4)).foldl (fun o k => o.push s!"    let mut {z k}: u32 = 0u32;") out
  let out := loops.foldl (fun o ((ws, _), h) =>
    ws.zipIdx.foldl (fun o (w, j) => o.push s!"    let mut s{h}_{two j}: {uT w} = {lit w 0};") o) out
  let out := if heads.length > 2 then out.push "    let mut pc: u32 = 0u32;" else out
  let out ← pP c "    " 0 (params args) entry.1.2 out
  let out ← if loops.isEmpty then pure out
    else do
      let out ← pChain c "        " loops (out.push "    loop {")
      pure (out.push "    }")
  return "\n".intercalate (out.push "}").toList ++ "\n"

def package (l : List Src) (abi : Abi := .stave) : Out String := do
  let mut seen : List String := []
  let mut out := ""
  for s in l do
    let name ← staveName s.name
    if seen.contains name then .error s!"{s.name}: the name {name} is used twice"
    for g in s.callees do
      if !seen.contains (← staveName g) then .error s!"{s.name}: callee {g} is not printed before it"
    match function s abi with
    | .ok t => out := if out.isEmpty then t else out ++ "\n" ++ t
    | .error e => .error s!"{s.name}: {e}"
    seen := name :: seen
  return out

end A64Stave.Print
