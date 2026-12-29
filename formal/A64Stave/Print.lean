import A64Run.Lift
import A64Stave.PrintMark
import A64Stave.FloatText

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
  loose : List (List Bool) := []

def openBits : String := "the result depends on the bits of a NaN, which Stave leaves open"

def offset8 : String := "a computed stack offset is not shown to be a multiple of 8"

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

structure Vars where
  a : Array Var
  k : Array Cls
  o : Array Bool

def Vars.size (vs : Vars) : Nat := vs.a.size
def Vars.push (vs : Vars) (v : Var) (c : Cls) (o : Bool := false) : Vars := ⟨vs.a.push v, vs.k.push c, vs.o.push (o && c == .dbl)⟩

def cT : Width → Cls → String
  | .x, .dbl => "f64"
  | w, _ => uT w

structure Cx where
  pre : String
  rw : Width
  names : List String
  callees : List Callee
  heads : List (List (Width × Cls))
  entry : Bool
  size : Nat
  kinds : Kinds
  marks : Marks
  loose : List (List Bool)
  zs : List (List Nat) := []

def litOf : E → Width → Option Nat
  | .lit n, w => some (n % 2 ^ w.bits)
  | .low a, .w => litOf a .w
  | .sx a, .w => litOf a .w
  | _, _ => none

def litZeros (n : Nat) : Nat := if n % 8 == 0 then 3 else if n % 4 == 0 then 2 else if n % 2 == 0 then 1 else 0

def zeros (vs : Vars) : E → Nat
  | .lit n => litZeros n
  | .var _ i => (vs.a[i]?.map (·.zeros)).getD 0
  | .bin .and a b => max (zeros vs a) (zeros vs b)
  | .bin .add a b => min (zeros vs a) (zeros vs b)
  | .bin .sub a b => min (zeros vs a) (zeros vs b)
  | .bin .or a b => min (zeros vs a) (zeros vs b)
  | .bin .xor a b => min (zeros vs a) (zeros vs b)
  | .shi .lsl a k => min 3 (zeros vs a + k)
  | .low a => zeros vs a
  | _ => 0

def rhsZeros (vs : Vars) : Rhs → Nat
  | .val e => zeros vs e
  | .sel _ a b => min (zeros vs a) (zeros vs b)

def zFlow (vs : Vars) : Prog → List (Nat × List Nat)
  | .bind w r k => zFlow (vs.push ⟨w, rhsZeros vs r⟩ .bits) k
  | .ite _ a b => zFlow vs a ++ zFlow vs b
  | .callT w _ _ k => zFlow (vs.push ⟨w, 0⟩ .bits) k
  | .callP w _ _ k => zFlow (vs.push ⟨w, 0⟩ .bits) k
  | .load w _ k => zFlow (vs.push ⟨w, 0⟩ .bits) k
  | .store _ _ _ _ k => zFlow vs k
  | .loadN _ _ k => zFlow (vs.push ⟨.w, 0⟩ .bits) k
  | .storeN _ _ _ _ k => zFlow vs k
  | .jump h as => [(h, as.map fun a => zeros vs a.2)]
  | .ret _ => []

def zStart (ws : List Width) (zs : List Nat) : Vars :=
  ws.zipIdx.foldl (fun vs (w, i) => vs.push ⟨w, zs.getD i 0⟩ .bits) ⟨#[], #[], #[]⟩

def zStep (ws : List (List Width)) (ps : List Prog) (zs : List (List Nat)) : List (List Nat) :=
  let js := (ps.zip (ws.zip zs)).flatMap fun (p, w, z) => zFlow (zStart w z) p
  zs.zipIdx.map fun (z, h) => js.foldl (fun z (j, l) => if j == h then z.zipWith min l else z) z

def zLoop (ws : List (List Width)) (ps : List Prog) : Nat → List (List Nat) → List (List Nat)
  | 0, zs => zs.map (·.map fun _ => 0)
  | n + 1, zs => let ys := zStep ws ps zs; if ys == zs then zs else zLoop ws ps n ys

def headZeros (ws : List (List Width)) (ps : List Prog) : List (List Nat) :=
  zLoop ws ps (3 * (ws.map List.length).sum + 2) (ws.zipIdx.map fun (l, h) => l.map fun _ => if h == 0 then 0 else 3)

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
  | .ror => .error "no Stave form for rotate right"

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
  match vs.a[i]? with
  | some v => if v.w == k then .ok s!"{c.pre}v{i}" else .error s!"variable {i} is read at the wrong width"
  | none => .error s!"variable {i} is not defined"

def turn (w : Width) (has want : Cls) (opn : Bool) (s : String) : Out String :=
  match w, has, want with
  | .x, .dbl, .bits => if opn then .error openBits else .ok (toBitsText s)
  | .x, .bits, .dbl => .ok (ofBitsText s)
  | _, _, _ => .ok s

def isD (vs : Vars) (w : Width) (e : E) : Bool := w == .x && kE vs.k e == some .dbl

def pE (c : Cx) (vs : Vars) : E → Width → Cls → Out String
  | .lit n, .x, .dbl => .ok (lit64 n)
  | .lit n, w, _ => .ok (lit w n)
  | .var .w i, w, q => do turn w .bits q false (conv .w w (← pV c vs .w i))
  | .var .x i, .x, q => do turn .x (vs.k.getD i .bits) q (oE vs.o (.var .x i)) (← pV c vs .x i)
  | .var .x i, .w, _ => do return conv .x .w (← turn .x (vs.k.getD i .bits) .bits (oE vs.o (.var .x i)) (← pV c vs .x i))
  | .bin o a b, w, q => do
    if isD vs w (.bin o a b) then
      let x ← pE c vs a .x .dbl
      turn .x .dbl q (oE vs.o a) (if o = .xor then s!"(-{x})" else s!"{x}.abs()")
    else turn w .bits q false (← pBin w (← pE c vs a w .bits) (← pE c vs b w .bits) (litOf b w) o)
  | .shi o a k, w, q => do turn w .bits q false (← pShi w (← pE c vs a w .bits) k o)
  | .not a, w, q => do turn w .bits q false s!"(~{← pE c vs a w .bits})"
  | .low a, w, q => do turn w .bits q false (conv .w w (← pE c vs a .w .bits))
  | .sx a, .w, _ => pE c vs a .w .bits
  | .sx a, .x, q => do turn .x .bits q false s!"(({asS .w (← pE c vs a .w .bits)} as i64) as% u64)"
  | .mulh false a b, w, q => do turn w .bits q false (conv .x w s!"{← pE c vs a .x .bits}.mul_hi({← pE c vs b .x .bits})")
  | .mulh true a b, w, q => do
    turn w .bits q false (conv .x w s!"({asS .x (← pE c vs a .x .bits)}.mul_hi({asS .x (← pE c vs b .x .bits)}) as% u64)")
  | .bit _ _, _, _ => .error "no Stave form for bit operation"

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
  | .cmp o w a b => do return pCmp w (← pE c vs a w .bits) (← pE c vs b w .bits) o
  | .bit w a k => do
    if k ≥ w.bits then .error s!"bit {k} of {w.bits}"
    return s!"((({← pE c vs a w .bits} >>% {k}{uT w}) & {lit w 1}) != {lit w 0})"
  | .carry w a b => do
    let x ← pE c vs a w .bits
    return s!"(({x} +% {← pE c vs b w .bits}) < {x})"
  | .addOv w a b => do
    let x ← pE c vs a w .bits
    let y ← pE c vs b w .bits
    let r := s!"({x} +% {y})"
    return s!"({asS w s!"(({x} ^ {r}) & ({y} ^ {r}))"} < 0{sT w})"
  | .subOv w a b => do
    let x ← pE c vs a w .bits
    let y ← pE c vs b w .bits
    let r := s!"({x} -% {y})"
    return s!"({asS w s!"(({x} ^ {y}) & ({x} ^ {r}))"} < 0{sT w})"
  | .not a => do return s!"(!{← pC c vs a})"
  | .and a b => do return s!"({← pC c vs a} & {← pC c vs b})"
  | .or a b => do return s!"({← pC c vs a} | {← pC c vs b})"

def pR (c : Cx) (vs : Vars) (w : Width) (q : Cls) : Rhs → Out String
  | .val e => pE c vs e w q
  | .sel t a b => do return s!"{← pC c vs t}.select({← pE c vs a w q}, {← pE c vs b w q})"

def pArgs (c : Cx) (vs : Vars) : List (Width × E) → List (Width × Cls) → Out (List String)
  | [], [] => .ok []
  | (w, e) :: as, (v, q) :: ws => do
    if w != v then .error "an argument has the wrong width"
    return (← pE c vs e w q) :: (← pArgs c vs as ws)
  | _, _ => .error "wrong number of arguments"

def pJump (c : Cx) (ind : String) (vs : Vars) (h : Nat) (as : List (Width × E)) (out : Array String) : Out (Array String) := do
  if h == 0 then .error "jump to the entry"
  let some ws := c.heads[h]? | .error s!"jump to head {h}, which does not exist"
  let xs ← pArgs c vs as ws
  let js := (xs.zip ws).zipIdx
  let out := js.foldl (fun o ((x, w, q), j) => o.push s!"{ind}let t{two j}: {cT w q} = {x};") out
  let out := js.foldl (fun o (_, j) => o.push s!"{ind}s{h}_{two j} = t{two j};") out
  let out := if c.heads.length > 2 then out.push s!"{ind}pc = {h}u32;" else out
  return if c.entry then out else out.push s!"{ind}continue;"

def z (k : Nat) : String := s!"z{two k}"

def pick (i : String) (step : Nat := 1) : Nat → Nat → String
  | 0, _ => ""
  | 1, k => z (k * step)
  | n + 1, k => s!"({i} == {k}u64).select({z (k * step)}, {pick i step n (k + 1)})"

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
  let to := s!"{ind}let {c.pre}v{vs.size}: {cT w (c.kinds.at w off)} = "
  match ← place c vs w off, w with
  | .at k, .w => return out.push s!"{to}{z k};"
  | .at k, .x => return out.push s!"{to}{if c.kinds.at w off == .dbl then z k else pair (z k) (z (k + 1))};"
  | .dyn e, .w => return (out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 2u64);").push s!"{to}{pick s!"i{t}" 1 cells 0};"
  | .dyn e, .x =>
    if c.kinds.at w off == .dbl then
      if zeros vs e < 3 then .error offset8
      let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 3u64);"
      return out.push s!"{to}{pick s!"i{t}" 2 (c.size / 8) 0};"
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 2u64);"
    let out := out.push s!"{ind}let j{t}: u64 = (i{t} +% 1u64);"
    return out.push s!"{to}{pair (pick s!"i{t}" 1 cells 0) (pick s!"j{t}" 1 cells 0)};"

def pStore (c : Cx) (ind : String) (t : Nat) (vs : Vars) (w : Width) (off v : E) (out : Array String) : Out (Array String) := do
  let cells := List.range (c.size / 4)
  let q := c.kinds.at w off
  let x ← pE c vs v w q
  match ← place c vs w off, w with
  | .at k, .w => return out.push s!"{ind}{z k} = {x};"
  | .at k, .x =>
    if q == .dbl then return out.push s!"{ind}{z k} = {x};"
    let out := out.push s!"{ind}let x{t}: u64 = {x};"
    let out := out.push s!"{ind}{z k} = (x{t} as% u32);"
    return out.push s!"{ind}{z (k + 1)} = ((x{t} >>% 32u64) as% u32);"
  | .dyn e, .w =>
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 2u64);"
    let out := out.push s!"{ind}let x{t}: u32 = {x};"
    return cells.foldl (fun o k => o.push s!"{ind}{z k} = (i{t} == {k}u64).select(x{t}, {z k});") out
  | .dyn e, .x =>
    if q == .dbl then
      if zeros vs e < 3 then .error offset8
      let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 3u64);"
      let out := out.push s!"{ind}let x{t}: f64 = {x};"
      return (List.range (c.size / 8)).foldl (fun o k => o.push s!"{ind}{z (2 * k)} = (i{t} == {k}u64).select(x{t}, {z (2 * k)});") out
    let out := out.push s!"{ind}let i{t}: u64 = ({← pE c vs e .x .bits} >>% 2u64);"
    let out := out.push s!"{ind}let j{t}: u64 = (i{t} +% 1u64);"
    let out := out.push s!"{ind}let x{t}: u64 = {x};"
    let out := out.push s!"{ind}let y{t}: u32 = (x{t} as% u32);"
    let out := out.push s!"{ind}let w{t}: u32 = ((x{t} >>% 32u64) as% u32);"
    return cells.foldl (fun o k =>
      o.push s!"{ind}{z k} = (i{t} == {k}u64).select(y{t}, (j{t} == {k}u64).select(w{t}, {z k}));") out

def fopArgs (w : Width) (g : Nat) : List (Width × Cls) :=
  (argCls w g).map fun q => (if w == .x && (g == 6 || g == 7) then .w else .x, q)

def pFop : Width → Nat → List String → Out String
  | .x, 0, [a, b] => .ok s!"({a} + {b})"
  | .x, 1, [a, b] => .ok s!"({a} - {b})"
  | .x, 2, [a, b] => .ok s!"({a} * {b})"
  | .x, 3, [a, b] => .ok s!"({a} / {b})"
  | .x, 4, [a, b] => .ok s!"(-({a} * {b}))"
  | .x, 5, [a, n, m] => .ok s!"{n}.fma({m}, {a})"
  | .x, 6, [n] => .ok s!"(({n} as% i32) as f64)"
  | .x, 7, [n] => .ok s!"({n} as f64)"
  | .x, 8, [n] => .ok s!"(({n} as% i64) as~ f64)"
  | .x, 9, [n] => .ok s!"({n} as~ f64)"
  | .x, 10, [v] => .ok s!"(({v} as| i64) as% u64)"
  | .x, 11, [v] => .ok s!"({v} as| u64)"
  | .w, 0, [v] => .ok s!"(({v} as| i32) as% u32)"
  | .w, 1, [v] => .ok s!"({v} as| u32)"
  | .w, 2, [a, b] => .ok s!"({a} < {b}).select(0u32, ({a} == {b}).select(1u32, ({a} > {b}).select(2u32, 3u32)))"
  | _, g, _ => .error s!"float operation {g} has no Stave text"

def argsOf (g : A64Run.Sig) : List (Width × Cls) := g.args.zip (sigCls g)

def strict (vs : Vars) : List (Width × E) → List (Width × Cls) → List Bool → Bool
  | (_, e) :: as, (w, q) :: ws, l => (q == .dbl && isD vs w e && oE vs.o e && !l.headD false) || strict vs as ws l.tail
  | _, _, _ => false

def pCall (c : Cx) (ind : String) (vs : Vars) (total : Bool) (w : Width) (g : Nat) (as : List (Width × E))
    (out : Array String) : Out (Array String × Cls) := do
  let to := s!"{ind}let {c.pre}v{vs.size}: "
  if g ≥ A64Run.fbase then
    let g := g - A64Run.fbase
    let x ← pFop w g (← pArgs c vs as (fopArgs w g))
    return (out.push s!"{to}{cT w (retCls w g)} = {x};", retCls w g)
  let some q := c.callees[g]? | .error s!"callee {g} does not exist"
  let some f := c.names[g]? | .error s!"callee {g} has no name"
  if q.sig.ret != w then .error s!"the result of {f} has the wrong width"
  if q.total != total then .error s!"the call of {f} is of the wrong kind"
  let xs ← pArgs c vs as (argsOf q.sig)
  if strict vs as (argsOf q.sig) (c.loose.getD g []) then .error s!"{openBits}: {f} reads the bits of an argument"
  return (out.push s!"{to}{cT w (resCls q.sig)} = {f}({", ".intercalate xs});", resCls q.sig)

def pP (c : Cx) (ret : Cls) (ind : String) (t : Nat) (vs : Vars) (p : Prog) (out : Array String) : Out (Array String) :=
  match p with
  | .ret e => do return out.push s!"{ind}return {← pE c vs e c.rw ret};"
  | .bind w r k => do
    let q := kBind vs.k w r
    pP c ret ind (t + 1) (vs.push ⟨w, rhsZeros vs r⟩ q (oR vs.o r)) k
      (out.push s!"{ind}let {c.pre}v{vs.size}: {cT w q} = {← pR c vs w q r};")
  | .ite q a b => do
    let out := out.push (s!"{ind}if {← pC c vs q} " ++ "{")
    let out ← pP c ret (ind ++ "    ") (t + 1) vs a out
    let out ← pP c ret (ind ++ "    ") (t + 1) vs b (out.push (ind ++ "} else {"))
    return out.push (ind ++ "}")
  | .jump h as => pJump c ind vs h as out
  | .callT w g as k => do
    let (out, q) ← pCall c ind vs true w g as out
    pP c ret ind (t + 1) (vs.push ⟨w, 0⟩ q (oCall w g)) k out
  | .callP w g as k => do
    let (out, q) ← pCall c ind vs false w g as out
    pP c ret ind (t + 1) (vs.push ⟨w, 0⟩ q (oCall w g)) k out
  | .load w off k => do
    pP c ret ind (t + 1) (vs.push ⟨w, 0⟩ (c.kinds.at w off) (c.marks.at c.kinds w off)) k (← pLoad c ind t vs w off out)
  | .store w size off v k => do
    if size != c.size then .error "a store names another frame size"
    pP c ret ind (t + 1) vs k (← pStore c ind t vs w off v out)
  | .loadN _ _ _ => .error "a load of a byte or halfword of the stack area"
  | .storeN _ _ _ _ _ => .error "a store of a byte or halfword of the stack area"

def params (ws : List (Width × Cls)) (os : List Bool) (zs : List Nat := []) : Vars :=
  ws.zipIdx.foldl (fun vs ((w, q), i) => vs.push ⟨w, zs.getD i 0⟩ q (os.getD i false)) ⟨#[], #[], #[]⟩

def pHead (c : Cx) (ret : Cls) (ind : String) (h : Nat) (ws : List (Width × Cls)) (p : Prog) (out : Array String) : Out (Array String) :=
  let c := { c with pre := s!"h{h}", entry := false }
  pP c ret ind 0 (params ws (c.marks.heads.getD h []) (c.zs.getD h [])) p
    (ws.zipIdx.foldl (fun o ((w, q), j) => o.push s!"{ind}let h{h}v{j}: {cT w q} = s{h}_{two j};") out)

def pChain (c : Cx) (ret : Cls) (ind : String) : List ((List (Width × Cls) × Prog) × Nat) → Array String → Out (Array String)
  | [], out => .ok out
  | [((ws, p), h)], out => pHead c ret ind h ws p out
  | ((ws, p), h) :: hs, out => do
    let out ← pHead c ret (ind ++ "    ") h ws p (out.push (s!"{ind}if pc == {h}u32 " ++ "{"))
    let out ← pChain c ret (ind ++ "    ") hs (out.push (ind ++ "} else {"))
    return out.push (ind ++ "}")

inductive Abi where
  | c
  | stave
  deriving DecidableEq

def Abi.head : Abi → String
  | .c => "pub extern \"C\" fn"
  | .stave => "pub fn"

def reserved (n : String) : Bool := n == "_start" || n.startsWith "__stave"

def zeroOf : Width → Cls → String
  | .x, .dbl => "0.0f64"
  | w, _ => lit w 0

def functionAt (s : Src) (abi : Abi) (kinds : Kinds) (loose : List Bool) : Out String := do
  let heads := (s.u.heads.zip kinds.heads).map fun (h, k) => h.params.zip k
  let args := argsOf s.u.sig
  let ret := resCls s.u.sig
  let size := s.u.size
  let name ← staveName s.name
  if abi == .c && reserved name then .error s!"name {s.name} is reserved by the compiler, extern \"C\" cannot have it"
  let names ← s.callees.mapM staveName
  if names.length != s.u.callees.length then .error "wrong number of callee names"
  if names.contains name then .error "recursion"
  if heads.length != s.ps.length then .error "heads and bodies differ in number"
  if heads.head? != some args then .error "the entry does not take the arguments of the function"
  if size % 4 != 0 || size > 256 then .error s!"frame of {size} bytes"
  let c : Cx := ⟨"", s.u.sig.ret, names, s.u.callees, heads, true, size, kinds, marksOf s.u.callees kinds s.ps loose, s.loose,
    headZeros (s.u.heads.map (·.params)) s.ps⟩
  let some (entry, loops) := (match (heads.zip s.ps).zipIdx with | [] => none | e :: l => some (e, l)) | .error "no entry"
  let ps := ", ".intercalate (args.zipIdx.map fun ((w, q), i) => s!"v{i}: {cT w q}")
  let out := #[s!"{abi.head} {name}({ps}) -> {cT s.u.sig.ret ret} " ++ "{"]
  let out := (List.range (size / 4)).foldl (fun o k =>
    if kinds.wide.contains (4 * k) then o.push s!"    let mut {z k}: f64 = 0.0f64;"
    else if k > 0 && kinds.wide.contains (4 * (k - 1)) then o
    else o.push s!"    let mut {z k}: u32 = 0u32;") out
  let out := loops.foldl (fun o ((ws, _), h) =>
    ws.zipIdx.foldl (fun o ((w, q), j) => o.push s!"    let mut s{h}_{two j}: {cT w q} = {zeroOf w q};") o) out
  let out := if heads.length > 2 then out.push "    let mut pc: u32 = 0u32;" else out
  let out ← pP c ret "    " 0 (params args (c.marks.heads.headD [])) entry.1.2 out
  let out ← if loops.isEmpty then pure out
    else do
      let out ← pChain c ret "        " loops (out.push "    loop {")
      pure (out.push "    }")
  return "\n".intercalate (out.push "}").toList ++ "\n"

def functionWith (s : Src) (abi : Abi := .stave) : Out (String × List Bool) :=
  let area := areaOf s.u.size s.ps
  let kinds a := kindsOf s.u.sig s.u.callees (s.u.heads.map (·.params)) s.ps a
  let plain := kinds ⟨[], false⟩
  let wide := kinds area
  let all := (sigCls s.u.sig).map (· == .dbl)
  let tight := all.map fun _ => false
  let grow (k : Kinds) := all.zipIdx.foldl (fun l (d, i) => if d && (functionAt s abi k (l.set i true)).toOption.isSome then l.set i true else l) tight
  let part (k : Kinds) := do
    discard <| functionAt s abi k tight
    let l := grow k
    return (← functionAt s abi k l, l)
  let full (k : Kinds) := do return (← functionAt s abi k all, all)
  match full plain with
  | .ok r => .ok r
  | .error e =>
    if !e.startsWith openBits then .error e
    else if wide.dbl.isEmpty then part plain
    else [full wide, part plain].foldr (fun a b => if a.isOk then a else b) (part wide)

def function (s : Src) (abi : Abi := .stave) : Out String := (functionWith s abi).map (·.1)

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
