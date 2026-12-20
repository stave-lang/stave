import StaveCore.Print
import StaveCore.Semantics

/-!
Renders sample core programs to Stave source in `target/gen/`, one `NAME.stv` each, and
writes `target/gen/expect.txt`: per program, the model's `run` result. `check.sh` builds and
runs the files with the compiler and compares.

Run from the project root: `lake env lean --run scripts/syntax/samples.lean`.
-/

open StaveCore

namespace SyntaxSamples

def i32 (z : Int) : Expr := .lit .i32 z
def u32 (z : Int) : Expr := .lit .u32 z
def u8 (z : Int) : Expr := .lit .u8 z
def us (z : Int) : Expr := .lit .usize z
def v (x : Nat) : Expr := .var x

def add (a b : Expr) : Expr := .bin (.arith .add .chk) a b
def sub (a b : Expr) : Expr := .bin (.arith .sub .chk) a b
def mul (a b : Expr) : Expr := .bin (.arith .mul .chk) a b
def lt (a b : Expr) : Expr := .cmp .lt a b
def eq (a b : Expr) : Expr := .cmp .eq a b
def wrapTo (t : IntTy) (e : Expr) : Expr := .cast .wrap e t
def asT (t : IntTy) (e : Expr) : Expr := .cast .exact e t

def mkFn (name : FnId) (params : List (VarId × Ty)) (ret : Ty) (body : List Stmt)
    (isRec : Bool := false) (req : List Expr := []) : Fn :=
  { name, isRec, params, ret, req, body }

def ty32 : Ty := .int .i32
def tyu32 : Ty := .int .u32
def tyu8 : Ty := .int .u8

/-- Checked, wrapping and saturating arithmetic, negative literals, `-`, `~`, the casts. -/
def s01 : Prog where
  main := 0
  fns := [mkFn 0 [] ty32
    [ .letS 0 false ty32 (i32 (-7)),
      .letS 1 false ty32 (.un .neg (v 0)),
      .letS 2 false tyu8 (.bin (.arith .add .wrap) (u8 250) (u8 10)),
      .letS 3 false tyu8 (.bin (.arith .add .sat) (u8 250) (u8 10)),
      .letS 4 false (.int .i8) (.bin (.arith .sub .sat) (.lit .i8 (-100)) (.lit .i8 100)),
      .letS 5 false ty32 (.un .bnot (v 0)),
      .letS 6 false (.int .i64) (asT .i64 (v 1)),
      .letS 7 false tyu8 (wrapTo .u8 (i32 300)),
      .letS 8 false tyu8 (.cast .sat (i32 (-1)) .u8),
      .letS 9 false ty32 (.bin (.arith .mul .wrap) (i32 65536) (i32 65537)),
      .ret (some (add (mul (v 1) (i32 10))
        (add (add (asT .i32 (v 2)) (asT .i32 (v 3)))
          (add (wrapTo .i32 (v 4)) (add (v 5) (add (wrapTo .i32 (v 6))
            (add (asT .i32 (v 7)) (add (asT .i32 (v 8)) (v 9))))))))) ]]

/-- `/` and `%` truncate; bit ops; `<<` drops bits, `>>` is arithmetic on signed types,
`<<%` takes the amount modulo the width (a parameter here: a constant amount ≥ the width
is rejected). -/
def s02 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, ty32), (1, ty32)] ty32 [.ret (some (.bin .div (v 0) (v 1)))],
      mkFn 2 [(0, ty32), (1, ty32)] ty32 [.ret (some (.bin .rem (v 0) (v 1)))],
      mkFn 3 [(0, tyu32), (1, tyu32)] tyu32 [.ret (some (.bin .shlw (v 0) (v 1)))],
      mkFn 0 [] ty32
        [ .letS 0 false ty32 (.call 1 [i32 (-7), i32 2]),
          .letS 1 false ty32 (.call 2 [i32 (-7), i32 2]),
          .letS 2 false tyu32 (.bin .bor (.bin .band (u32 12) (u32 10))
            (.bin .bxor (u32 1) (u32 3))),
          .letS 3 false (.int .i8) (.bin .shr (.lit .i8 (-128)) (.lit .i8 7)),
          .letS 4 false tyu8 (.bin .shl (u8 3) (u8 7)),
          .letS 5 false tyu32 (.call 3 [u32 1, u32 33]),
          .ret (some (add (add (mul (v 0) (i32 100)) (v 1))
            (add (wrapTo .i32 (v 2)) (add (add (asT .i32 (v 3)) (asT .i32 (v 4)))
              (wrapTo .i32 (v 5)))))) ] ]

/-- Comparisons, `&&`, `||`, `!`, `bool` equality and casts, nested value ifs, `isize`,
`usize`, the `i64` minimum. -/
def s03 : Prog where
  main := 0
  fns := [mkFn 0 [] ty32
    [ .letS 0 false .bool (lt (i32 3) (i32 4)),
      .letS 1 false .bool (eq (.cmp .ge (.lit .u64 5) (.lit .u64 6)) (.blit false)),
      .letS 2 false .bool (.lor (.cmp .ne (v 0) (v 1))
        (.lor (.cmp .le (.lit .isize 2) (.lit .isize (-2)))
          (.cmp .gt (.lit .i16 7) (.lit .i16 7)))),
      .letS 3 false tyu8 (asT .u8 (v 0)),
      .letS 4 false ty32 (wrapTo .i32 (v 1)),
      .letS 5 false ty32 (.ifte (v 2) (i32 10) (.ifte (eq (v 3) (u8 1)) (i32 20) (i32 30))),
      .letS 6 false (.int .usize) (sub (us 5) (us 2)),
      .letS 7 false (.int .i64) (sub (.lit .i64 (-9223372036854775807)) (.lit .i64 1)),
      .letS 8 false .bool (.land (lt (v 7) (.lit .i64 0)) (.un .lnot (v 2))),
      .ret (some (add (add (v 5) (v 4))
        (add (asT .i32 (v 3)) (add (asT .i32 (v 8)) (wrapTo .i32 (v 6)))))) ]]

/-- Array literals and repeats, places, nested element assignment, `.len()` on places and on
other operands, indexing a call result and a value if. -/
def s04 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, .arr ty32 3)] (.arr ty32 3)
        [ .letS 1 true (.arr ty32 3) (v 0),
          .assign 1 [us 0] (i32 100),
          .ret (some (v 1)) ],
      mkFn 0 [] ty32
        [ .letS 0 false (.arr ty32 3) (.arrLit [i32 1, i32 2, i32 3]),
          .letS 1 true (.arr (.arr tyu32 3) 2) (.arrRep (.arrRep (u32 0) 3) 2),
          .assign 1 [us 1, us 2] (u32 7),
          .assign 1 [us 0, us 1] (u32 5),
          .letS 2 false tyu32 (add (mul (.index (.index (v 1) (us 1)) (us 2)) (u32 10))
            (.index (.index (v 1) (us 0)) (us 1))),
          .letS 3 false ty32 (.index (.call 1 [v 0]) (us 0)),
          .letS 4 false (.int .usize) (add (add (.len (.index (v 1) (us 0))) (.len (v 0)))
            (.len (.arrLit [.blit true, .blit false]))),
          .letS 5 false ty32
            (.index (.ifte (eq (v 4) (us 8)) (v 0) (.call 1 [v 0])) (us 2)),
          .letS 6 false (.int .usize) (.len (.call 1 [v 0])),
          .ret (some (add (add (add (v 3) (.index (v 0) (us 0))) (wrapTo .i32 (v 2)))
            (add (v 5) (wrapTo .i32 (add (v 4) (v 6)))))) ] ]

/-- `loop`, `break`, `continue`, `while`, a block with a shadowing `let`, a shadowing `let`
reading the old binding. -/
def s05 : Prog where
  main := 0
  fns := [mkFn 0 [] ty32
    [ .letS 0 true tyu32 (u32 0),
      .letS 1 true tyu32 (u32 0),
      .loopS
        [ .assign 0 [] (add (v 0) (u32 1)),
          .ifte (.cmp .gt (v 0) (u32 15)) [.brk] [],
          .ifte (eq (.bin .rem (v 0) (u32 2)) (u32 0)) [.cont] [],
          .assign 1 [] (add (v 1) (v 0)) ],
      .letS 2 true ty32 (i32 0),
      .whileS (lt (v 2) (i32 10)) [.assign 2 [] (add (v 2) (i32 3))],
      .letS 3 false ty32 (i32 5),
      .block [.letS 3 false ty32 (add (v 3) (i32 1)), .assign 2 [] (add (v 2) (v 3))],
      .letS 3 false ty32 (mul (v 3) (i32 2)),
      .ret (some (add (add (wrapTo .i32 (v 1)) (v 2)) (v 3))) ]]

/-- `rec fn`, mutual recursion, a `requires` that holds. -/
def s06 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, tyu32)] tyu32 (isRec := true) (req := [lt (v 0) (u32 30)])
        [ .ifte (lt (v 0) (u32 2)) [.ret (some (v 0))]
            [.ret (some (add (.call 1 [sub (v 0) (u32 1)]) (.call 1 [sub (v 0) (u32 2)])))] ],
      mkFn 2 [(0, tyu32)] .bool (isRec := true)
        [ .ifte (eq (v 0) (u32 0)) [.ret (some (.blit true))]
            [.ret (some (.call 3 [sub (v 0) (u32 1)]))] ],
      mkFn 3 [(0, tyu32)] .bool (isRec := true)
        [ .ifte (eq (v 0) (u32 0)) [.ret (some (.blit false))]
            [.ret (some (.call 2 [sub (v 0) (u32 1)]))] ],
      mkFn 0 [] ty32
        [ .letS 0 false tyu32 (.call 1 [u32 10]),
          .letS 1 false ty32 (.ifte (.land (.land (.call 2 [u32 10]) (.call 3 [u32 7]))
            (.un .lnot (.call 3 [u32 4]))) (i32 1) (i32 0)),
          .ret (some (add (wrapTo .i32 (v 0)) (v 1))) ] ]

/-- `+` traps on overflow. -/
def s07 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, tyu8)] tyu8 [.ret (some (add (v 0) (u8 1)))],
      mkFn 0 [] ty32
        [ .letS 0 false tyu8 (.call 1 [u8 254]),
          .letS 1 false tyu8 (.call 1 [v 0]),
          .ret (some (asT .i32 (v 1))) ] ]

/-- An element write past the end traps. -/
def s08 : Prog where
  main := 0
  fns := [mkFn 0 [] ty32
    [ .letS 0 true (.arr tyu8 3) (.arrRep (u8 0) 3),
      .letS 1 true (.int .usize) (us 0),
      .whileS (.cmp .le (v 1) (us 3))
        [ .assign 0 [v 1] (u8 1), .assign 1 [] (add (v 1) (us 1)) ],
      .ret (some (i32 0)) ]]

/-- A false `requires` traps; the zero reaches the callee through another fn, so no
static check sees it. -/
def s09 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, tyu32), (1, tyu32)] tyu32 (req := [.cmp .ne (v 1) (u32 0)])
        [.ret (some (.bin .div (v 0) (v 1)))],
      mkFn 2 [(0, tyu32), (1, tyu32)] tyu32 [.ret (some (.call 1 [v 0, v 1]))],
      mkFn 0 [] ty32
        [ .letS 0 false tyu32 (.call 2 [u32 84, u32 2]),
          .letS 1 false tyu32 (.call 2 [v 0, u32 0]),
          .ret (some (wrapTo .i32 (v 1))) ] ]

/-- Division by zero traps. -/
def s10 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, ty32), (1, ty32)] ty32 [.ret (some (.bin .div (v 0) (v 1)))],
      mkFn 0 [] ty32
        [ .letS 0 false ty32 (.call 1 [i32 10, i32 3]),
          .ret (some (.call 1 [v 0, i32 0])) ] ]

/-- A unit `main`, unit calls as statements, `let _ = e;`, `return;`. -/
def s11 : Prog where
  main := 0
  fns :=
    [ mkFn 1 [(0, tyu32)] .unit
        [ .ifte (.cmp .gt (v 0) (u32 3)) [.ret none] [],
          .letS 1 false tyu32 (mul (v 0) (u32 2)),
          .discard (v 1) ],
      mkFn 2 [(0, tyu32)] tyu32 [.ret (some (add (v 0) (u32 1)))],
      mkFn 0 [] .unit
        [ .expr (.call 1 [u32 5]),
          .expr (.call 1 [u32 1]),
          .discard (.call 2 [u32 3]),
          .letS 0 true .bool (.blit false),
          .assign 0 [] (.lor (.un .lnot (v 0)) (eq (u8 1) (u8 2))),
          .ret none ] ]

/-- The main fn is not fn `0`: printing exchanges the numbers, so fn `3` renders as `main`
and fn `0` as `f3`. -/
def s12 : Prog where
  main := 3
  fns :=
    [ mkFn 0 [(0, ty32)] ty32 [.ret (some (mul (v 0) (i32 3)))],
      mkFn 3 [] ty32 [.ret (some (add (.call 0 [i32 4]) (i32 1)))] ]

def samples : List (String × Prog) :=
  [ ("s01_arith", s01), ("s02_divrem_bits", s02), ("s03_cmp_logic", s03),
    ("s04_arrays", s04), ("s05_loops_scopes", s05), ("s06_rec_requires", s06),
    ("s07_overflow", s07), ("s08_bounds", s08), ("s09_contract", s09),
    ("s10_divzero", s10), ("s11_unit_main", s11), ("s12_main_renamed", s12) ]

def obsText : Obs → String
  | .exit c => s!"exit {c}"
  | .panic .overflow => "panic Overflow"
  | .panic .divByZero => "panic DivByZero"
  | .panic .bounds => "panic Bounds"
  | .panic .contract => "panic Contract"
  | .stuck => "stuck"
  | .timeout => "timeout"

/-- Re-parses the printed tokens and prints the result again: equal tokens, since the
printer is injective on what the parser returns. -/
def roundTrips (P : Prog) : Bool :=
  if P.main = 0 then (parseProg (printProg P)).map printProg == some (printProg P) else true

end SyntaxSamples

open SyntaxSamples in
def main : IO Unit := do
  IO.FS.createDirAll "target/gen"
  let mut expect := ""
  for (name, P) in samples do
    IO.FS.writeFile s!"target/gen/{name}.stv" (render (printProg P))
    unless roundTrips P do
      throw (IO.userError s!"{name}: parse of the printed tokens differs")
    expect := expect ++ s!"{name} {obsText (run 10000 P)}\n"
  IO.FS.writeFile "target/gen/expect.txt" expect
  IO.print expect
