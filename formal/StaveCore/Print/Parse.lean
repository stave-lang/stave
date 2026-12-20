import StaveCore.Print.Tok

/-!
# Stave Core: a parser of printed tokens

Every parser takes fuel and returns what it parsed with the remaining tokens. The fuel bounds
the recursion depth; the token count of the input is always enough.
-/

namespace StaveCore

/-- What follows an operand: `[` and `.len()` extend it. -/
inductive Post where
  | stop | idx | len

def postK : List Tok → Post
  | .lbrack :: _ => .idx
  | .dotLen :: _ => .len
  | _ => .stop

mutual
def parseE : Nat → List Tok → Option (Expr × List Tok)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, t :: ts =>
    match t with
    | .lit z ty => some (.lit ty z, ts)
    | .kTrue => some (.blit true, ts)
    | .kFalse => some (.blit false, ts)
    | .var x => parseChain n (.var x) ts
    | .un o =>
      match ts with
      | .lparen :: r =>
        match parseE n r with
        | some (e, .rparen :: r) => some (.un o e, r)
        | _ => none
      | _ => none
    | .kIf =>
      match parseE n ts with
      | some (c, .kThen :: r) =>
        match parseE n r with
        | some (a, .kElse :: r) =>
          match parseE n r with
          | some (b, r) => some (.ifte c a b, r)
          | none => none
        | _ => none
      | _ => none
    | .fname f =>
      match ts with
      | .lparen :: r =>
        if headIs .rparen r then some (.call f [], r.drop 1) else
        match parseE n r with
        | some (e, r) =>
          match parseRest n .rparen r with
          | some (es, r) => some (.call f (e :: es), r)
          | none => none
        | none => none
      | _ => none
    | .lbrack =>
      if headIs .rbrack ts then some (.arrLit [], ts.drop 1) else
      match parseE n ts with
      | some (e, .semi :: .num k :: .rbrack :: r) => some (.arrRep e k, r)
      | some (e, r) =>
        match parseRest n .rbrack r with
        | some (es, r) => some (.arrLit (e :: es), r)
        | none => none
      | none => none
    | .lparen =>
      match parseE n ts with
      | some (a, .bin o :: r) =>
        match parseE n r with
        | some (b, .rparen :: r) => some (.bin o a b, r)
        | _ => none
      | some (a, .cmp o :: r) =>
        match parseE n r with
        | some (b, .rparen :: r) => some (.cmp o a b, r)
        | _ => none
      | some (a, .andand :: r) =>
        match parseE n r with
        | some (b, .rparen :: r) => some (.land a b, r)
        | _ => none
      | some (a, .oror :: r) =>
        match parseE n r with
        | some (b, .rparen :: r) => some (.lor a b, r)
        | _ => none
      | some (a, .cast k :: .ity ty :: .rparen :: r) => some (.cast k a ty, r)
      | some (a, .rparen :: r) =>
        match postK r with
        | .stop => some (a, r)
        | .len => some (.len a, r.drop 1)
        | .idx =>
          match parseE n (r.drop 1) with
          | some (i, .rbrack :: r) => some (.index a i, r)
          | _ => none
      | _ => none
    | _ => none

/-- Extends the place `acc` by the `[i]`s that follow, then by an optional `.len()`. -/
def parseChain : Nat → Expr → List Tok → Option (Expr × List Tok)
  | 0, acc, ts =>
    match postK ts with
    | .stop => some (acc, ts)
    | .len => some (.len acc, ts.drop 1)
    | .idx => none
  | m + 1, acc, ts =>
    match postK ts with
    | .stop => some (acc, ts)
    | .len => some (.len acc, ts.drop 1)
    | .idx =>
      match parseE m (ts.drop 1) with
      | some (i, .rbrack :: r) => parseChain m (.index acc i) r
      | _ => none

/-- `, e2, .., en` up to and including the closing token `c`. -/
def parseRest : Nat → Tok → List Tok → Option (List Expr × List Tok)
  | 0, _, _ => none
  | n + 1, c, ts =>
    if headIs c ts then some ([], ts.drop 1) else
    match ts with
    | .comma :: r =>
      match parseE n r with
      | some (e, r) =>
        match parseRest n c r with
        | some (es, r) => some (e :: es, r)
        | none => none
      | none => none
    | _ => none
end

/-- The place an assignment target names. -/
def toPlace : Expr → Option (VarId × List Expr)
  | .var x => some (x, [])
  | .index a i =>
    match toPlace a with
    | some (x, is) => some (x, is ++ [i])
    | none => none
  | _ => none

def parseTy : Nat → List Tok → Option (Ty × List Tok)
  | 0, _ => none
  | _ + 1, .ity t :: r => some (.int t, r)
  | _ + 1, .tyBool :: r => some (.bool, r)
  | _ + 1, .lparen :: .rparen :: r => some (.unit, r)
  | n + 1, .lbrack :: r =>
    match parseTy n r with
    | some (τ, .semi :: .num k :: .rbrack :: r) => some (.arr τ k, r)
    | _ => none
  | _ + 1, _ => none

/-- The tokens that start a statement other than an expression or an assignment. -/
def stmtKw : Tok → Bool
  | .kLet | .kIf | .kWhile | .kLoop | .kBreak | .kContinue | .kReturn | .lbrace => true
  | _ => false

def kwHead : List Tok → Bool
  | t :: _ => stmtKw t
  | [] => false

def endsBlock : List Tok → Bool
  | [] => true
  | t :: _ => decide (t = .rbrace)

def parseLet (n : Nat) (x : VarId) (m : Bool) (ts : List Tok) : Option (Stmt × List Tok) :=
  match parseTy n ts with
  | some (τ, .assign :: r) =>
    match parseE n r with
    | some (e, .semi :: r) => some (.letS x m τ e, r)
    | _ => none
  | _ => none

/-- `e;` or `p = e;`: both start with an expression. -/
def parseSimple (n : Nat) (ts : List Tok) : Option (Stmt × List Tok) :=
  match parseE n ts with
  | some (e, .semi :: r) => some (.expr e, r)
  | some (e, .assign :: r) =>
    match toPlace e with
    | some (x, idx) =>
      match parseE n r with
      | some (v, .semi :: r) => some (.assign x idx v, r)
      | _ => none
    | none => none
  | _ => none

mutual
def parseS : Nat → List Tok → Option (Stmt × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    if kwHead ts then
      match ts with
      | .kLet :: .under :: .assign :: r =>
        match parseE n r with
        | some (e, .semi :: r) => some (.discard e, r)
        | _ => none
      | .kLet :: .kMut :: .var x :: .colon :: r => parseLet n x true r
      | .kLet :: .var x :: .colon :: r => parseLet n x false r
      | .kIf :: r =>
        match parseE n r with
        | some (c, .lbrace :: r) =>
          match parseSS n r with
          | some (a, .rbrace :: .kElse :: .lbrace :: r) =>
            match parseSS n r with
            | some (b, .rbrace :: r) => some (.ifte c a b, r)
            | _ => none
          | _ => none
        | _ => none
      | .kWhile :: r =>
        match parseE n r with
        | some (c, .lbrace :: r) =>
          match parseSS n r with
          | some (b, .rbrace :: r) => some (.whileS c b, r)
          | _ => none
        | _ => none
      | .kLoop :: .lbrace :: r =>
        match parseSS n r with
        | some (b, .rbrace :: r) => some (.loopS b, r)
        | _ => none
      | .kBreak :: .semi :: r => some (.brk, r)
      | .kContinue :: .semi :: r => some (.cont, r)
      | .kReturn :: r =>
        if headIs .semi r then some (.ret none, r.drop 1) else
        match parseE n r with
        | some (e, .semi :: r) => some (.ret (some e), r)
        | _ => none
      | .lbrace :: r =>
        match parseSS n r with
        | some (b, .rbrace :: r) => some (.block b, r)
        | _ => none
      | _ => none
    else parseSimple n ts

/-- Statements up to a `}` or the end of the input; neither is consumed. -/
def parseSS : Nat → List Tok → Option (List Stmt × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    if endsBlock ts then some ([], ts) else
    match parseS n ts with
    | some (s, r) =>
      match parseSS n r with
      | some (ss, r) => some (s :: ss, r)
      | none => none
    | none => none
end

/-- Parameters up to the closing `)`, which is not consumed. -/
def parseParams : Nat → Bool → List Tok → Option (List (VarId × Ty) × List Tok)
  | 0, _, _ => none
  | n + 1, true, .var x :: .colon :: r =>
    match parseTy n r with
    | some (τ, r) =>
      match parseParams n false r with
      | some (ps, r) => some ((x, τ) :: ps, r)
      | none => none
    | none => none
  | n + 1, false, .comma :: .var x :: .colon :: r =>
    match parseTy n r with
    | some (τ, r) =>
      match parseParams n false r with
      | some (ps, r) => some ((x, τ) :: ps, r)
      | none => none
    | none => none
  | _ + 1, _, ts => if headIs .rparen ts then some ([], ts) else none

def parseRet (n : Nat) (ts : List Tok) : Option (Ty × List Tok) :=
  if headIs .arrow ts then parseTy n (ts.drop 1) else some (.unit, ts)

def parseReqs : Nat → List Tok → Option (List Expr × List Tok)
  | 0, _ => none
  | n + 1, .kRequires :: .lparen :: r =>
    match parseE n r with
    | some (c, .rparen :: r) =>
      match parseReqs n r with
      | some (cs, r) => some (c :: cs, r)
      | none => none
    | _ => none
  | _ + 1, ts => some ([], ts)

def parseFnAfter (n : Nat) (isRec : Bool) (f : FnId) (ts : List Tok) :
    Option (Fn × List Tok) :=
  match parseParams n true ts with
  | some (ps, .rparen :: r) =>
    match parseRet n r with
    | some (ρ, r) =>
      match parseReqs n r with
      | some (cs, .lbrace :: r) =>
        match parseSS n r with
        | some (body, .rbrace :: r) =>
          some ({ name := f, isRec := isRec, params := ps, ret := ρ, req := cs,
                  body := body }, r)
        | _ => none
      | _ => none
    | none => none
  | _ => none

def parseFn (n : Nat) : List Tok → Option (Fn × List Tok)
  | .kRec :: .kFn :: .fname f :: .lparen :: r => parseFnAfter n true f r
  | .kFn :: .fname f :: .lparen :: r => parseFnAfter n false f r
  | _ => none

def parseFns : Nat → List Tok → Option (List Fn × List Tok)
  | 0, _ => none
  | n + 1, ts =>
    if ts.isEmpty then some ([], ts) else
    match parseFn n ts with
    | some (fd, r) =>
      match parseFns n r with
      | some (fs, r) => some (fd :: fs, r)
      | none => none
    | none => none

def parseExpr (ts : List Tok) : Option Expr :=
  match parseE ts.length ts with
  | some (e, []) => some e
  | _ => none

def parseStmts (ts : List Tok) : Option (List Stmt) :=
  match parseSS (ts.length + 1) ts with
  | some (ss, []) => some ss
  | _ => none

/-- The text names the main fn `main`, which is fn `0`. -/
def parseProg (ts : List Tok) : Option Prog :=
  match parseFns (ts.length + 1) ts with
  | some (fs, []) => some { fns := fs, main := 0 }
  | _ => none

end StaveCore
