import StaveCore.Print.Tok
import Oracle.Trace

/-!
# Source lines of trap sites

The line a `Site` has in `render (printProg P)`: the token index of the site's first token,
found by walking the printer's layout, then the line the renderer puts that token on. Each
simple statement, and the header of an `if`, `while` or fn, renders on one line (value `if`s
are written inline), so the line of the first token is the line of every operation of it.

`siteTok` is checked against the printer: the tokens at the index it returns must be those of
the statement it names (`siteLine` gives `none` otherwise).
-/

namespace Oracle

open StaveCore

/-- The token index of the statement at forward path `p` in `ss`, which starts at token
`off`, with that statement. -/
def locate : List Stmt → Nat → List Nat → Option (Nat × Stmt)
  | _, _, [] => none
  | ss, off, i :: rest =>
    match ss[i]? with
    | none => none
    | some s =>
      let at_ := off + (printStmts (ss.take i)).length
      match rest with
      | [] => some (at_, s)
      | b :: rest' =>
        match s, b with
        | .ifte c a _, 0 => locate a (at_ + 2 + (printExpr c).length) rest'
        | .ifte c a e, 1 =>
          locate e (at_ + 2 + (printExpr c).length + (printStmts a).length + 3) rest'
        | .whileS c body, 0 => locate body (at_ + 2 + (printExpr c).length) rest'
        | .loopS body, 0 => locate body (at_ + 2) rest'
        | .block body, 0 => locate body (at_ + 1) rest'
        | _, _ => none

/-- The first fn named `f` and the token index it starts at in `printFns fs`, from `off`. -/
def fnStart : List Fn → Nat → FnId → Option (Fn × Nat)
  | [], _, _ => none
  | fd :: fs, off, f =>
    if fd.name = f then some (fd, off) else fnStart fs (off + (printFn fd).length) f

/-- The token index of the site's first token, with the tokens expected there. -/
def siteTok (P : Prog) : Site → Option (Nat × List Tok)
  | .header f => do
    let (fd, off) ← fnStart P.fns 0 f
    some (off, (if fd.isRec then [.kRec] else []) ++ [.kFn])
  | .stmt f path => do
    let (fd, off) ← fnStart P.fns 0 f
    let bodyAt := off + (printFn fd).length - (printStmts fd.body).length - 1
    let (k, s) ← locate fd.body bodyAt path.reverse
    some (k, printStmt s)

def countNl (s : String) : Nat := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0

/-- The 1-based line `render` puts token `k` of `ts` on. `render` only appends, and a token
other than `}` starts after the newline that precedes it. -/
def tokLine (ts : List Tok) (k : Nat) : Nat := go ts {} k
where
  go : List Tok → RenderState → Nat → Nat
    | [], s, _ => countNl s.out + 1
    | _ :: _, s, 0 => countNl s.out + 1
    | t :: rest, s, k + 1 => go rest (renderStep s t rest) k

/-- The line of `site` in `render (printProg P)`, if the printer has the expected tokens
there. -/
def siteLine (P : Prog) (site : Site) : Option Nat := do
  let (k, want) ← siteTok P site
  let ts := printProg P
  let want := if P.main = 0 then want else want.map (swapMain P.main)
  if (ts.drop k).take want.length == want then some (tokLine ts k) else none

def siteFn : Site → FnId
  | .stmt f _ | .header f => f

/-- The fn name the compiled program reports: fn `P.main` is `main`. -/
def fnText (P : Prog) (f : FnId) : String :=
  if f = P.main then "main" else Tok.text (.fname (if f = 0 then P.main else f))

end Oracle
