import StaveCore.Syntax

/-!
# Stave Core: tokens and the printer

Tokens are abstract: each one renders to a fixed piece of Stave text, and `render` adds only
whitespace. Operators carry their AST operator, so a printed operator determines it.

Printing rules, each needed for the parser to recover the AST:
- every compound operand is parenthesized: `(a + b)`, `(a < b)`, `(e as% T)`,
  `(if c then a else b)`;
- a negative literal is one token, rendered `(-128i8)`, distinct from negation `-(e)`;
- a place `v[i]..[j]` prints without parentheses, any other indexed or measured operand
  gets them: `(e)[i]`, `(e).len()`;
- `let` always writes its type, a statement `if` always has an `else` block, a unit fn has no
  `-> R`.
-/

namespace StaveCore

inductive Tok where
  | kFn | kRec | kLet | kMut | kIf | kThen | kElse | kWhile | kLoop | kBreak | kContinue
  | kReturn | kRequires | kTrue | kFalse
  | lparen | rparen | lbrack | rbrack | lbrace | rbrace
  | comma | semi | colon | arrow | assign | under | andand | oror
  /-- `.len()`. -/
  | dotLen
  /-- An integer literal with its suffix. A negative one renders as `(-128i8)`: the compiler
  folds the minus into the literal, and the parentheses keep it an operand. -/
  | lit (z : Int) (t : IntTy)
  /-- An unsuffixed count: an array length or a repeat count. -/
  | num (n : Nat)
  /-- Variable `x`, rendered `v{x}`. -/
  | var (x : VarId)
  /-- Fn `f`, rendered `f{f}`; fn `0` renders as `main`. -/
  | fname (f : FnId)
  | ity (t : IntTy)
  | tyBool
  | un (o : UnOp)
  | bin (o : BinOp)
  | cmp (o : CmpOp)
  | cast (k : CastK)
  deriving DecidableEq, Repr

def printTy : Ty → List Tok
  | .int t => [.ity t]
  | .bool => [.tyBool]
  | .unit => [.lparen, .rparen]
  | .arr τ n => .lbrack :: printTy τ ++ [.semi, .num n, .rbrack]

/-- A place: a variable indexed zero or more times. A place base is printed bare, so the
parser keeps extending it while `[` follows. -/
def isChain : Expr → Bool
  | .var _ => true
  | .index a _ => isChain a
  | _ => false

mutual
def printExpr : Expr → List Tok
  | .lit t z => [.lit z t]
  | .blit b => [if b then .kTrue else .kFalse]
  | .var x => [.var x]
  | .un o e => .un o :: .lparen :: printExpr e ++ [.rparen]
  | .bin o a b => .lparen :: printExpr a ++ .bin o :: printExpr b ++ [.rparen]
  | .cmp o a b => .lparen :: printExpr a ++ .cmp o :: printExpr b ++ [.rparen]
  | .land a b => .lparen :: printExpr a ++ .andand :: printExpr b ++ [.rparen]
  | .lor a b => .lparen :: printExpr a ++ .oror :: printExpr b ++ [.rparen]
  | .cast k e t => .lparen :: printExpr e ++ [.cast k, .ity t, .rparen]
  | .ifte c a b =>
    .lparen :: .kIf :: printExpr c ++ .kThen :: printExpr a ++ .kElse :: printExpr b ++
      [.rparen]
  | .call f es => .fname f :: .lparen :: printList true es ++ [.rparen]
  | .arrLit es => .lbrack :: printList true es ++ [.rbrack]
  | .arrRep e n => .lbrack :: printExpr e ++ [.semi, .num n, .rbrack]
  | .index a i =>
    (if isChain a then printExpr a else .lparen :: printExpr a ++ [.rparen]) ++
      .lbrack :: printExpr i ++ [.rbrack]
  | .len a =>
    (if isChain a then printExpr a else .lparen :: printExpr a ++ [.rparen]) ++ [.dotLen]

/-- Comma-separated; `first` says no comma precedes the first element. -/
def printList (first : Bool) : List Expr → List Tok
  | [] => []
  | e :: es => (if first then [] else [.comma]) ++ printExpr e ++ printList false es
end

/-- `x[i1]..[ik]`, the expression that names the place. -/
def mkIdx (x : VarId) (idx : List Expr) : Expr := idx.foldl Expr.index (.var x)

mutual
def printStmt : Stmt → List Tok
  | .letS x m τ e =>
    .kLet :: (if m then [.kMut] else []) ++ .var x :: .colon :: printTy τ ++ .assign ::
      printExpr e ++ [.semi]
  | .assign x idx e => printExpr (mkIdx x idx) ++ .assign :: printExpr e ++ [.semi]
  | .expr e => printExpr e ++ [.semi]
  | .discard e => .kLet :: .under :: .assign :: printExpr e ++ [.semi]
  | .ifte c a b =>
    .kIf :: printExpr c ++ .lbrace :: printStmts a ++ .rbrace :: .kElse :: .lbrace ::
      printStmts b ++ [.rbrace]
  | .whileS c b => .kWhile :: printExpr c ++ .lbrace :: printStmts b ++ [.rbrace]
  | .loopS b => .kLoop :: .lbrace :: printStmts b ++ [.rbrace]
  | .brk => [.kBreak, .semi]
  | .cont => [.kContinue, .semi]
  | .ret none => [.kReturn, .semi]
  | .ret (some e) => .kReturn :: printExpr e ++ [.semi]
  | .block ss => .lbrace :: printStmts ss ++ [.rbrace]

def printStmts : List Stmt → List Tok
  | [] => []
  | s :: ss => printStmt s ++ printStmts ss
end

def printParams (first : Bool) : List (VarId × Ty) → List Tok
  | [] => []
  | (x, τ) :: ps =>
    (if first then [] else [.comma]) ++ .var x :: .colon :: printTy τ ++ printParams false ps

/-- A unit fn writes no `-> R`. -/
def printRet : Ty → List Tok
  | .unit => []
  | τ => .arrow :: printTy τ

def printReqs : List Expr → List Tok
  | [] => []
  | c :: cs => .kRequires :: .lparen :: printExpr c ++ .rparen :: printReqs cs

def printFn (fd : Fn) : List Tok :=
  (if fd.isRec then [.kRec] else []) ++ .kFn :: .fname fd.name :: .lparen ::
    printParams true fd.params ++ .rparen :: printRet fd.ret ++ printReqs fd.req ++
    .lbrace :: printStmts fd.body ++ [.rbrace]

def printFns : List Fn → List Tok
  | [] => []
  | fd :: fs => printFn fd ++ printFns fs

/-- Exchanges fn numbers `0` and `m`. -/
def swapMain (m : FnId) : Tok → Tok
  | .fname f => .fname (if f = m then 0 else if f = 0 then m else f)
  | t => t

/-- Fn `P.main` prints as `main`: fn `0` renders as `main`, so a program whose main fn has
another number has that number exchanged with `0`. -/
def printProg (P : Prog) : List Tok :=
  if P.main = 0 then printFns P.fns else (printFns P.fns).map (swapMain P.main)

def headIs (c : Tok) : List Tok → Bool
  | t :: _ => decide (t = c)
  | [] => false

/-! ## Rendering to text -/

def IntTy.text : IntTy → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .isize => "isize"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .usize => "usize"

def BinOp.text : BinOp → String
  | .arith .add .chk => "+" | .arith .add .wrap => "+%" | .arith .add .sat => "+|"
  | .arith .sub .chk => "-" | .arith .sub .wrap => "-%" | .arith .sub .sat => "-|"
  | .arith .mul .chk => "*" | .arith .mul .wrap => "*%" | .arith .mul .sat => "*|"
  | .div => "/" | .rem => "%" | .band => "&" | .bor => "|" | .bxor => "^"
  | .shl => "<<" | .shr => ">>" | .shlw => "<<%"

def CmpOp.text : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Tok.text : Tok → String
  | .kFn => "fn" | .kRec => "rec" | .kLet => "let" | .kMut => "mut" | .kIf => "if"
  | .kThen => "then" | .kElse => "else" | .kWhile => "while" | .kLoop => "loop"
  | .kBreak => "break" | .kContinue => "continue" | .kReturn => "return"
  | .kRequires => "requires" | .kTrue => "true" | .kFalse => "false"
  | .lparen => "(" | .rparen => ")" | .lbrack => "[" | .rbrack => "]"
  | .lbrace => "{" | .rbrace => "}" | .comma => "," | .semi => ";" | .colon => ":"
  | .arrow => "->" | .assign => "=" | .under => "_" | .andand => "&&" | .oror => "||"
  | .dotLen => ".len()"
  | .lit z t =>
    if z < 0 then "(-" ++ toString z.natAbs ++ t.text ++ ")" else toString z.toNat ++ t.text
  | .num n => toString n
  | .var x => "v" ++ toString x
  | .fname f => if f = 0 then "main" else "f" ++ toString f
  | .ity t => t.text
  | .tyBool => "bool"
  | .un .neg => "-" | .un .bnot => "~" | .un .lnot => "!"
  | .bin o => o.text
  | .cmp o => o.text
  | .cast .exact => "as" | .cast .wrap => "as%" | .cast .sat => "as|"

def noSpaceAfter : Tok → Bool
  | .lparen | .lbrack | .un _ => true
  | _ => false

def noSpaceBefore : Tok → Bool
  | .rparen | .rbrack | .comma | .semi | .colon | .dotLen => true
  | _ => false

/-- Calls, `requires(..)` and postfix indexing are written without a space. -/
def tight : Tok → Tok → Bool
  | .fname _, .lparen | .kRequires, .lparen => true
  | .var _, .lbrack | .rparen, .lbrack | .rbrack, .lbrack => true
  | _, _ => false

structure RenderState where
  out : String := ""
  indent : Nat := 0
  /-- Open `(` and `[`: a `;` inside them (`[e; n]`, `[T; n]`) ends no statement. -/
  depth : Nat := 0
  bol : Bool := true
  prev : Option Tok := none

def indentText (n : Nat) : String := String.ofList (List.replicate (4 * n) ' ')

def renderStep (s : RenderState) (t : Tok) (next : List Tok) : RenderState :=
  match t with
  | .lbrace =>
    let sep := if s.bol then indentText s.indent else " "
    -- An empty block is written `{}`.
    let opens := if headIs .rbrace next then "{" else "{\n"
    { s with out := s.out ++ sep ++ opens, indent := s.indent + 1,
             bol := !headIs .rbrace next, prev := some t }
  | .rbrace =>
    let i := s.indent - 1
    let head :=
      if s.prev == some .lbrace then s.out ++ "}"
      else s.out ++ (if s.bol then "" else "\n") ++ indentText i ++ "}"
    match next with
    | .kElse :: _ => { s with out := head, indent := i, bol := false, prev := some t }
    | [] => { s with out := head ++ "\n", indent := i, bol := true, prev := some t }
    | _ :: _ =>
      { s with out := head ++ (if i = 0 then "\n\n" else "\n"), indent := i, bol := true,
               prev := some t }
  | .semi =>
    if s.depth = 0 then
      { s with out := s.out ++ ";\n", bol := true, prev := some t }
    else
      { s with out := s.out ++ ";", bol := false, prev := some t }
  | _ =>
    let sep :=
      if s.bol then indentText s.indent
      else match s.prev with
        | some p => if noSpaceAfter p || noSpaceBefore t || tight p t then "" else " "
        | none => ""
    let depth :=
      match t with
      | .lparen | .lbrack => s.depth + 1
      | .rparen | .rbrack => s.depth - 1
      | _ => s.depth
    { s with out := s.out ++ sep ++ t.text, depth := depth, bol := false, prev := some t }

def renderGo : List Tok → RenderState → String
  | [], s => s.out
  | t :: ts, s => renderGo ts (renderStep s t ts)

/-- Stave source text of a token list. Trusted: only tested against the compiler. -/
def render (ts : List Tok) : String := renderGo ts {}

end StaveCore
