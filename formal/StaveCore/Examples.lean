import StaveCore.Semantics
import StaveCore.Examples.TyTac

/-!
# Stave Core: programs with observed results

Each program is the core AST of a Stave source program; the stated result is what the
compiled program does (exit code, or exit 101 with `panic: <kind>`), in both debug and release
builds. Fn `0` is `main`, the other fns are numbered in source order. Each source variable
name gets one number, in order of first appearance in the program, so a shadowing `let`
rebinds the same number. A negative literal such as `-46340i32` is one literal, as the
compiler folds it. The `rec` marks are copied into `isRec`.

Fuel `10000` is far above what these programs need; `run_stable` in `StaveCore.Fuel` makes
each result hold at every larger fuel. Every program is also well typed (`pNN_ty`), so the core
typing accepts each of these programs the compiler accepts.
-/

namespace StaveCore

/-- `add(40i32, 2i32)`: exits with 42. -/
def p01 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i32), (1, .int .i32)], ret := .int .i32,
        req := [], body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.ret (some (.call 1 [.lit .i32 40, .lit .i32 2]))] } ]

theorem p01_run : run 10000 p01 = .exit 42 := by decide

/-- `inc_wrap(255u8)` wraps to 0, `inc_wrap(9u8)` is 10: exits with 10. -/
def p02 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .wrap) (.var 0) (.lit .u8 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .u8) (.call 1 [.lit .u8 255]),
            .letS 2 false (.int .u8) (.call 1 [.lit .u8 9]),
            .ret (some (.bin (.arith .add .chk)
              (.bin (.arith .mul .chk) (.cast .exact (.var 1) .i32) (.lit .i32 100))
              (.cast .exact (.var 2) .i32))) ] } ]

theorem p02_run : run 10000 p02 = .exit 10 := by decide

/-- `inc(254u8)` is 255, `inc(255u8)` overflows: panics with `Overflow`. -/
def p03 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .u8) (.call 1 [.lit .u8 254]),
            .letS 2 false (.int .u8) (.call 1 [.var 1]),
            .ret (some (.cast .exact (.var 2) .i32)) ] } ]

theorem p03_run : run 10000 p03 = .panic .overflow := by decide

/-- `46340 * 46340` fits `i32`, `46341 * 46341` does not: panics with `Overflow`. -/
def p04 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i32)], ret := .int .i32, req := [],
        body := [.ret (some (.bin (.arith .mul .chk) (.var 0) (.var 0)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .i32) (.call 1 [.lit .i32 (-46340)]),
            .letS 2 false (.int .i32) (.call 1 [.lit .i32 46341]),
            .ret (some (.bin (.arith .add .chk) (.var 1) (.var 2))) ] } ]

theorem p04_run : run 10000 p04 = .panic .overflow := by decide

/-- `0 -% 1` is `u32` max, times 3 wraps to `2^32 - 3`; modulo 256 that is 253. -/
def p05 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.bin (.arith .sub .wrap) (.var 0) (.var 1)))] },
      { name := 2, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.bin (.arith .mul .wrap) (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .u32) (.call 1 [.lit .u32 0, .lit .u32 1]),
            .letS 3 false (.int .u32) (.call 2 [.var 2, .lit .u32 3]),
            .ret (some (.cast .wrap (.bin .rem (.var 3) (.lit .u32 256)) .i32)) ] } ]

theorem p05_run : run 10000 p05 = .exit 253 := by decide

/-- Division truncates toward zero and the remainder has the dividend's sign:
`-7 / 2 = -3`, `-7 % 2 = -1`, `7 % -2 = 1`, so `70 + 1 + 100 = 171`. -/
def p06 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i32), (1, .int .i32)], ret := .int .i32,
        req := [], body := [.ret (some (.bin .div (.var 0) (.var 1)))] },
      { name := 2, isRec := false, params := [(0, .int .i32), (1, .int .i32)], ret := .int .i32,
        req := [], body := [.ret (some (.bin .rem (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .i32) (.call 1 [.lit .i32 (-7), .lit .i32 2]),
            .letS 3 false (.int .i32) (.call 2 [.lit .i32 (-7), .lit .i32 2]),
            .letS 4 false (.int .i32) (.call 2 [.lit .i32 7, .lit .i32 (-2)]),
            .ret (some (.bin (.arith .add .chk)
              (.bin (.arith .add .chk)
                (.bin (.arith .mul .chk)
                  (.bin (.arith .add .chk) (.var 2) (.lit .i32 10)) (.lit .i32 10))
                (.bin (.arith .add .chk) (.var 3) (.lit .i32 2)))
              (.bin (.arith .mul .chk) (.var 4) (.lit .i32 100)))) ] } ]

theorem p06_run : run 10000 p06 = .exit 171 := by decide

/-- `10 / 3` runs, then `3 / 0`: panics with `DivByZero`. -/
def p07 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.bin .div (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .u32) (.call 1 [.lit .u32 10, .lit .u32 3]),
            .letS 3 false (.int .u32) (.call 1 [.var 2, .lit .u32 0]),
            .ret (some (.cast .wrap (.var 3) .i32)) ] } ]

theorem p07_run : run 10000 p07 = .panic .divByZero := by decide

/-- `MIN / 1` runs, `MIN / -1` panics with `Overflow`. -/
def p08 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i32), (1, .int .i32)], ret := .int .i32,
        req := [], body := [.ret (some (.bin .div (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .i32) (.call 1 [.lit .i32 (-2147483648), .lit .i32 1]),
            .letS 3 false (.int .i32) (.call 1 [.var 2, .lit .i32 (-1)]),
            .ret (some (.var 3)) ] } ]

theorem p08_run : run 10000 p08 = .panic .overflow := by decide

/-- `1u32 << 31u32` runs, `1u32 << 32u32` panics with `Overflow`. -/
def p09 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.bin .shl (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .u32) (.call 1 [.lit .u32 1, .lit .u32 31]),
            .letS 3 false (.int .u32) (.call 1 [.lit .u32 1, .lit .u32 32]),
            .ret (some (.cast .wrap (.bin (.arith .add .wrap) (.var 2) (.var 3)) .i32)) ] } ]

theorem p09_run : run 10000 p09 = .panic .overflow := by decide

/-- `3i8 << 7i8` drops the bits shifted out (-128), `>>` is arithmetic on `i32` and logical on
`u32`, `<<%` takes the amount modulo 64: exits with 77. -/
def p10 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i8), (1, .int .i8)], ret := .int .i8,
        req := [], body := [.ret (some (.bin .shl (.var 0) (.var 1)))] },
      { name := 2, isRec := false, params := [(0, .int .i32), (1, .int .i32)], ret := .int .i32,
        req := [], body := [.ret (some (.bin .shr (.var 0) (.var 1)))] },
      { name := 3, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.bin .shr (.var 0) (.var 1)))] },
      { name := 4, isRec := false, params := [(0, .int .u64), (1, .int .u64)], ret := .int .u64,
        req := [], body := [.ret (some (.bin .shlw (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .i8) (.call 1 [.lit .i8 3, .lit .i8 7]),
            .letS 3 false (.int .i32) (.call 2 [.lit .i32 (-8), .lit .i32 1]),
            .letS 4 false (.int .u32) (.call 3 [.lit .u32 4294967288, .lit .u32 1]),
            .letS 5 false (.int .u64) (.call 4 [.lit .u64 1, .lit .u64 69]),
            .ifte (.cmp .ne (.var 2) (.lit .i8 (-128))) [.ret (some (.lit .i32 1))] [],
            .ifte (.cmp .ne (.var 3) (.lit .i32 (-4))) [.ret (some (.lit .i32 2))] [],
            .ifte (.cmp .ne (.var 4) (.lit .u32 2147483644)) [.ret (some (.lit .i32 3))] [],
            .ifte (.cmp .ne (.var 5) (.lit .u64 32)) [.ret (some (.lit .i32 4))] [],
            .ret (some (.lit .i32 77)) ] } ]

theorem p10_run : run 10000 p10 = .exit 77 := by decide

/-- Widening `as`, wrapping and saturating narrowing, `as|` of a negative to unsigned, and
`bool as u8`: exits with 88. -/
def p11 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .u8) (.lit .u8 200),
            .letS 1 false (.int .u32) (.cast .exact (.var 0) .u32),
            .letS 2 false (.int .i64) (.cast .exact (.var 1) .i64),
            .letS 3 false (.int .u32) (.lit .u32 300),
            .letS 4 false (.int .u8) (.cast .wrap (.var 3) .u8),
            .letS 5 false (.int .u8) (.cast .sat (.var 3) .u8),
            .letS 6 false (.int .i8) (.cast .wrap (.var 0) .i8),
            .letS 7 false (.int .i32) (.lit .i32 (-5)),
            .letS 8 false (.int .u8) (.cast .sat (.var 7) .u8),
            .letS 9 false .bool (.blit true),
            .letS 10 false (.int .u8) (.cast .exact (.var 9) .u8),
            .ifte (.cmp .ne (.var 2) (.lit .i64 200)) [.ret (some (.lit .i32 1))] [],
            .ifte (.cmp .ne (.var 4) (.lit .u8 44)) [.ret (some (.lit .i32 2))] [],
            .ifte (.cmp .ne (.var 5) (.lit .u8 255)) [.ret (some (.lit .i32 3))] [],
            .ifte (.cmp .ne (.var 6) (.lit .i8 (-56))) [.ret (some (.lit .i32 4))] [],
            .ifte (.cmp .ne (.var 8) (.lit .u8 0)) [.ret (some (.lit .i32 5))] [],
            .ifte (.cmp .ne (.var 10) (.lit .u8 1)) [.ret (some (.lit .i32 6))] [],
            .ret (some (.lit .i32 88)) ] } ]

theorem p11_run : run 10000 p11 = .exit 88 := by decide

/-- The loop reads `a[4]` of a 4-element array: panics with `Bounds`. -/
def p12 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .arr (.int .u32) 4), (1, .int .usize)],
        ret := .int .u32, req := [], body := [.ret (some (.index (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.arr (.int .u32) 4)
              (.arrLit [.lit .u32 10, .lit .u32 20, .lit .u32 30, .lit .u32 40]),
            .letS 2 true (.int .u32) (.lit .u32 0),
            .letS 1 true (.int .usize) (.lit .usize 0),
            .whileS (.cmp .lt (.var 1) (.lit .usize 5))
              [ .assign 2 [] (.bin (.arith .add .chk) (.var 2) (.call 1 [.var 0, .var 1])),
                .assign 1 [] (.bin (.arith .add .chk) (.var 1) (.lit .usize 1)) ],
            .ret (some (.cast .wrap (.var 2) .i32)) ] } ]

theorem p12_run : run 10000 p12 = .panic .bounds := by decide

/-- The loop writes `a[3]` of a 3-element array: panics with `Bounds`. -/
def p13 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 true (.arr (.int .u8) 3) (.arrRep (.lit .u8 0) 3),
            .letS 1 true (.int .usize) (.lit .usize 0),
            .whileS (.cmp .le (.var 1) (.lit .usize 3))
              [ .assign 0 [.var 1] (.lit .u8 1),
                .assign 1 [] (.bin (.arith .add .chk) (.var 1) (.lit .usize 1)) ],
            .ret (some (.lit .i32 0)) ] } ]

theorem p13_run : run 10000 p13 = .panic .bounds := by decide

/-- Sums `[1, 2, 3, 4, 5]` up to `a.len()`: exits with 15. -/
def p14 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .arr (.int .i32) 5)], ret := .int .i32,
        req := [],
        body :=
          [ .letS 1 true (.int .i32) (.lit .i32 0),
            .letS 2 true (.int .usize) (.lit .usize 0),
            .whileS (.cmp .lt (.var 2) (.len (.var 0)))
              [ .assign 1 [] (.bin (.arith .add .chk) (.var 1) (.index (.var 0) (.var 2))),
                .assign 2 [] (.bin (.arith .add .chk) (.var 2) (.lit .usize 1)) ],
            .ret (some (.var 1)) ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.arr (.int .i32) 5)
              (.arrLit [.lit .i32 1, .lit .i32 2, .lit .i32 3, .lit .i32 4, .lit .i32 5]),
            .ret (some (.call 1 [.var 0])) ] } ]

theorem p14_run : run 10000 p14 = .exit 15 := by decide

/-- `loop` with `break` and `continue` sums the odd numbers up to 15: exits with 64. -/
def p15 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 true (.int .u32) (.lit .u32 0),
            .letS 1 true (.int .u32) (.lit .u32 0),
            .loopS
              [ .assign 0 [] (.bin (.arith .add .chk) (.var 0) (.lit .u32 1)),
                .ifte (.cmp .gt (.var 0) (.lit .u32 15)) [.brk] [],
                .ifte (.cmp .eq (.bin .rem (.var 0) (.lit .u32 2)) (.lit .u32 0)) [.cont] [],
                .assign 1 [] (.bin (.arith .add .chk) (.var 1) (.var 0)) ],
            .ret (some (.cast .wrap (.var 1) .i32)) ] } ]

theorem p15_run : run 10000 p15 = .exit 64 := by decide

/-- `rec fn fib`, `fib(10) = 55`. -/
def p16 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := true, params := [(0, .int .u32)], ret := .int .u32, req := [],
        body :=
          [ .ifte (.cmp .lt (.var 0) (.lit .u32 2)) [.ret (some (.var 0))] [],
            .ret (some (.bin (.arith .add .chk)
              (.call 1 [.bin (.arith .sub .chk) (.var 0) (.lit .u32 1)])
              (.call 1 [.bin (.arith .sub .chk) (.var 0) (.lit .u32 2)]))) ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.ret (some (.cast .wrap (.call 1 [.lit .u32 10]) .i32))] } ]

theorem p16_run : run 10000 p16 = .exit 55 := by decide

/-- `20!` fits `u64`, `21!` does not: panics with `Overflow`. -/
def p17 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := true, params := [(0, .int .u64)], ret := .int .u64, req := [],
        body :=
          [ .ifte (.cmp .eq (.var 0) (.lit .u64 0)) [.ret (some (.lit .u64 1))] [],
            .ret (some (.bin (.arith .mul .chk) (.var 0)
              (.call 1 [.bin (.arith .sub .chk) (.var 0) (.lit .u64 1)]))) ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .u64) (.call 1 [.lit .u64 20]),
            .letS 2 false (.int .u64) (.call 1 [.lit .u64 21]),
            .ret (some (.cast .wrap (.bin (.arith .add .wrap) (.var 1) (.var 2)) .i32)) ] } ]

theorem p17_run : run 10000 p17 = .panic .overflow := by decide +kernel

/-- Mutually recursive `is_even` and `is_odd` under `&&` and `!`: exits with 3. -/
def p18 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := true, params := [(0, .int .u32)], ret := .bool, req := [],
        body :=
          [ .ifte (.cmp .eq (.var 0) (.lit .u32 0)) [.ret (some (.blit true))] [],
            .ret (some (.call 2 [.bin (.arith .sub .chk) (.var 0) (.lit .u32 1)])) ] },
      { name := 2, isRec := true, params := [(0, .int .u32)], ret := .bool, req := [],
        body :=
          [ .ifte (.cmp .eq (.var 0) (.lit .u32 0)) [.ret (some (.blit false))] [],
            .ret (some (.call 1 [.bin (.arith .sub .chk) (.var 0) (.lit .u32 1)])) ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .ifte
              (.land (.land (.call 1 [.lit .u32 10]) (.call 2 [.lit .u32 7]))
                (.un .lnot (.call 2 [.lit .u32 4])))
              [.ret (some (.lit .i32 3))] [],
            .ret (some (.lit .i32 1)) ] } ]

theorem p18_run : run 10000 p18 = .exit 3 := by decide

/-- `requires(b != 0u32)` holds for `84 / 2`, fails for `42 / 0`: panics with `Contract`
before the division runs. -/
def p19 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [.cmp .ne (.var 1) (.lit .u32 0)],
        body := [.ret (some (.bin .div (.var 0) (.var 1)))] },
      { name := 2, isRec := false, params := [(0, .int .u32), (1, .int .u32)], ret := .int .u32,
        req := [], body := [.ret (some (.call 1 [.var 0, .var 1]))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.int .u32) (.call 2 [.lit .u32 84, .lit .u32 2]),
            .letS 3 false (.int .u32) (.call 2 [.var 2, .lit .u32 0]),
            .ret (some (.cast .wrap (.var 3) .i32)) ] } ]

theorem p19_run : run 10000 p19 = .panic .contract := by decide

/-- Every `requires` holds, including the one of the unit fn `note` called as a statement:
exits with 26. -/
def p20 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .usize)], ret := .int .usize,
        req := [.cmp .lt (.var 0) (.lit .usize 4)], body := [.ret (some (.var 0))] },
      { name := 2, isRec := false, params := [(1, .int .u32)], ret := .unit,
        req := [.cmp .lt (.var 1) (.lit .u32 10)], body := [] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.arr (.int .u32) 4)
              (.arrLit [.lit .u32 5, .lit .u32 6, .lit .u32 7, .lit .u32 8]),
            .letS 3 true (.int .u32) (.lit .u32 0),
            .letS 0 true (.int .usize) (.lit .usize 0),
            .whileS (.cmp .lt (.var 0) (.lit .usize 4))
              [ .expr (.call 2 [.index (.var 2) (.call 1 [.var 0])]),
                .assign 3 [] (.bin (.arith .add .chk) (.var 3)
                  (.index (.var 2) (.call 1 [.var 0]))),
                .assign 0 [] (.bin (.arith .add .chk) (.var 0) (.lit .usize 1)) ],
            .ret (some (.cast .wrap (.var 3) .i32)) ] } ]

theorem p20_run : run 10000 p20 = .exit 26 := by decide

/-- The clause `x + 1u8 > x` itself overflows at `x = 255`: panics with `Overflow`, not
`Contract`. -/
def p21 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8,
        req := [.cmp .gt (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)) (.var 0)],
        body := [.ret (some (.var 0))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .u8) (.call 1 [.lit .u8 254]),
            .letS 2 false (.int .u8) (.call 1 [.lit .u8 255]),
            .ret (some (.cast .exact (.bin (.arith .add .wrap) (.var 1) (.var 2)) .i32)) ] } ]

theorem p21_run : run 10000 p21 = .panic .overflow := by decide

/-- `&&` and `||` skip `boom`, which would overflow: exits with 5. -/
def p22 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32)], ret := .bool, req := [],
        body :=
          [.ret (some (.cmp .gt (.bin (.arith .add .chk) (.var 0) (.lit .u32 1))
            (.lit .u32 0)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .u32) (.lit .u32 4294967295),
            .ifte (.land (.cmp .eq (.var 1) (.lit .u32 0)) (.call 1 [.var 1]))
              [.ret (some (.lit .i32 1))] [],
            .ifte (.lor (.cmp .ne (.var 1) (.lit .u32 0)) (.call 1 [.var 1]))
              [.ret (some (.lit .i32 5))] [],
            .ret (some (.lit .i32 2)) ] } ]

theorem p22_run : run 10000 p22 = .exit 5 := by decide

/-- Value `if`, `else if` chains, shadowing `let`s and a block whose binding does not leak:
`12 - 1 + 0 + 20 = 31`. -/
def p23 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .bool), (1, .int .i32), (2, .int .i32)],
        ret := .int .i32, req := [],
        body := [.ret (some (.ifte (.var 0) (.var 1) (.var 2)))] },
      { name := 2, isRec := false, params := [(3, .int .i32)], ret := .int .i32, req := [],
        body :=
          [ .ifte (.cmp .lt (.var 3) (.lit .i32 0)) [.ret (some (.lit .i32 (-1)))]
              [ .ifte (.cmp .eq (.var 3) (.lit .i32 0)) [.ret (some (.lit .i32 0))]
                  [.ret (some (.lit .i32 1))] ] ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 3 false (.int .i32) (.lit .i32 1),
            .letS 3 false (.int .i32) (.bin (.arith .add .chk) (.var 3) (.lit .i32 10)),
            .block [.letS 3 false (.int .i32) (.lit .i32 100)],
            .letS 4 false (.int .i32) (.bin (.arith .add .chk)
              (.call 1 [.cmp .gt (.var 3) (.lit .i32 5), .var 3, .lit .i32 0])
              (.ifte (.cmp .eq (.var 3) (.lit .i32 11)) (.lit .i32 1) (.lit .i32 2))),
            .ret (some (.bin (.arith .add .chk)
              (.bin (.arith .add .chk)
                (.bin (.arith .add .chk) (.var 4) (.call 2 [.lit .i32 (-3)]))
                (.bin (.arith .mul .chk) (.call 2 [.lit .i32 0]) (.lit .i32 7)))
              (.bin (.arith .mul .chk) (.call 2 [.lit .i32 9]) (.lit .i32 20)))) ] } ]

theorem p23_run : run 10000 p23 = .exit 31 := by decide

/-- Arrays are copied on binding and passing; nested element writes `g[i][j] = e`:
`100 + 1 + 75 = 176`. -/
def p24 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .arr (.int .i32) 3)], ret := .int .i32,
        req := [],
        body :=
          [ .letS 1 true (.arr (.int .i32) 3) (.var 0),
            .assign 1 [.lit .usize 0] (.lit .i32 100),
            .ret (some (.index (.var 1) (.lit .usize 0))) ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.arr (.int .i32) 3) (.arrLit [.lit .i32 1, .lit .i32 2, .lit .i32 3]),
            .letS 2 false (.int .i32) (.call 1 [.var 0]),
            .letS 3 true (.arr (.arr (.int .u32) 3) 2) (.arrRep (.arrRep (.lit .u32 0) 3) 2),
            .assign 3 [.lit .usize 1, .lit .usize 2] (.lit .u32 7),
            .assign 3 [.lit .usize 0, .lit .usize 1] (.lit .u32 5),
            .letS 4 false (.int .u32) (.bin (.arith .add .chk)
              (.bin (.arith .add .chk)
                (.bin (.arith .mul .chk)
                  (.index (.index (.var 3) (.lit .usize 1)) (.lit .usize 2)) (.lit .u32 10))
                (.index (.index (.var 3) (.lit .usize 0)) (.lit .usize 1)))
              (.index (.index (.var 3) (.lit .usize 1)) (.lit .usize 1))),
            .ret (some (.bin (.arith .add .chk)
              (.bin (.arith .add .chk) (.var 2) (.index (.var 0) (.lit .usize 0)))
              (.cast .wrap (.var 4) .i32))) ] } ]

theorem p24_run : run 10000 p24 = .exit 176 := by decide

/-- `-MAX` runs, `-MIN` panics with `Overflow`. -/
def p25 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .i64)], ret := .int .i64, req := [],
        body := [.ret (some (.un .neg (.var 0)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .i64) (.call 1 [.lit .i64 9223372036854775807]),
            .letS 2 false (.int .i64) (.bin (.arith .sub .chk) (.var 1) (.lit .i64 1)),
            .letS 3 false (.int .i64) (.call 1 [.var 2]),
            .ret (some (.cast .wrap (.var 3) .i32)) ] } ]

theorem p25_run : run 10000 p25 = .panic .overflow := by decide

/-- `250 +| 10 = 255` and `-100 -| 100 = -128`: exits with 127. -/
def p26 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8), (1, .int .u8)], ret := .int .u8,
        req := [], body := [.ret (some (.bin (.arith .add .sat) (.var 0) (.var 1)))] },
      { name := 2, isRec := false, params := [(0, .int .i8), (1, .int .i8)], ret := .int .i8,
        req := [], body := [.ret (some (.bin (.arith .sub .sat) (.var 0) (.var 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .u8) (.call 1 [.lit .u8 250, .lit .u8 10]),
            .letS 1 false (.int .i8) (.call 2 [.lit .i8 (-100), .lit .i8 100]),
            .ret (some (.bin (.arith .add .chk) (.cast .exact (.var 0) .i32)
              (.cast .exact (.var 1) .i32))) ] } ]

theorem p26_run : run 10000 p26 = .exit 127 := by decide

/-- `main` returns 300; the exit code is 300 mod 256 = 44. -/
def p27 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.letS 0 false (.int .i32) (.lit .i32 300), .ret (some (.var 0))] } ]

theorem p27_run : run 10000 p27 = .exit 44 := by decide

/-- `a[5] = inc(255u8)` checks the index before the right-hand side runs: panics with `Bounds`,
not `Overflow`. -/
def p28 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 1))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 true (.arr (.int .u8) 2) (.arrRep (.lit .u8 0) 2),
            .letS 1 false (.int .usize) (.call 2 [.lit .usize 5]),
            .assign 2 [.var 1] (.call 1 [.lit .u8 255]),
            .ret (some (.lit .i32 0)) ] } ]

theorem p28_run : run 10000 p28 = .panic .bounds := by decide

/-- The source writes `a[i] += inc(255u8)`. The core has no compound assignment; the AST is
`a[i] = a[i] + inc(255u8)`, which reads `a[i]` before the right operand runs, as the compiled
`+=` checks the old element first. Panics with `Bounds`, not `Overflow`. -/
def p29 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 1))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 true (.arr (.int .u8) 2) (.arrRep (.lit .u8 0) 2),
            .letS 1 false (.int .usize) (.call 2 [.lit .usize 5]),
            .assign 2 [.var 1] (.bin (.arith .add .chk) (.index (.var 2) (.var 1))
              (.call 1 [.lit .u8 255])),
            .ret (some (.lit .i32 0)) ] } ]

theorem p29_run : run 10000 p29 = .panic .bounds := by decide

/-- A `loop` left only by `return`: the first `i` with `i * i > 50` is 8. -/
def p30 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32)], ret := .int .u32, req := [],
        body :=
          [ .letS 1 true (.int .u32) (.lit .u32 0),
            .loopS
              [ .ifte (.cmp .gt (.bin (.arith .mul .chk) (.var 1) (.var 1)) (.var 0))
                  [.ret (some (.var 1))] [],
                .assign 1 [] (.bin (.arith .add .chk) (.var 1) (.lit .u32 1)) ] ] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.ret (some (.cast .wrap (.call 1 [.lit .u32 50]) .i32))] } ]

theorem p30_run : run 10000 p30 = .exit 8 := by decide

/-- A unit `main` falls off its end: exits with 0. -/
def p31 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .unit, req := [],
        body :=
          [ .letS 0 true (.int .u32) (.lit .u32 0),
            .whileS (.cmp .lt (.var 0) (.lit .u32 3))
              [.assign 0 [] (.bin (.arith .add .chk) (.var 0) (.lit .u32 1))] ] } ]

theorem p31_run : run 10000 p31 = .exit 0 := by decide

/-- Binary operands run left to right: `inc(255u8)` overflows before `d(1u8, 0u8)` divides by
zero. -/
def p32 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .u8), (2, .int .u8)], ret := .int .u8,
        req := [], body := [.ret (some (.bin .div (.var 1) (.var 2)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 3 false (.int .u8)
              (.bin (.arith .add .wrap) (.call 1 [.lit .u8 255])
                (.call 2 [.lit .u8 1, .lit .u8 0])),
            .ret (some (.cast .exact (.var 3) .i32)) ] } ]

theorem p32_run : run 10000 p32 = .panic .overflow := by decide

/-- Call arguments run left to right: `d(1u8, 0u8)` divides by zero before `inc(255u8)`
overflows. -/
def p33 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .u8), (2, .int .u8)], ret := .int .u8,
        req := [], body := [.ret (some (.bin .div (.var 1) (.var 2)))] },
      { name := 3, isRec := false, params := [(1, .int .u8), (2, .int .u8)], ret := .int .u8,
        req := [], body := [.ret (some (.bin (.arith .add .wrap) (.var 1) (.var 2)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 3 false (.int .u8)
              (.call 3 [.call 2 [.lit .u8 1, .lit .u8 0], .call 1 [.lit .u8 255]]),
            .ret (some (.cast .exact (.var 3) .i32)) ] } ]

theorem p33_run : run 10000 p33 = .panic .divByZero := by decide

/-- `g[i][inc(255u8) as usize]` with `i = 5`: a read through an index chain checks each index
before the next one runs, so `g[5]` traps before `inc` is called. Panics with `Bounds`, not
`Overflow`. -/
def p34 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 1))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 false (.arr (.arr (.int .u8) 2) 2) (.arrRep (.arrRep (.lit .u8 0) 2) 2),
            .letS 1 false (.int .usize) (.call 2 [.lit .usize 5]),
            .letS 3 false (.int .u8)
              (.index (.index (.var 2) (.var 1)) (.cast .exact (.call 1 [.lit .u8 255]) .usize)),
            .ret (some (.cast .exact (.var 3) .i32)) ] } ]

theorem p34_run : run 10000 p34 = .panic .bounds := by decide

/-- `g[1usize][j]` with `j = 9`: the inner index is out of range. Panics with `Bounds`. -/
def p35 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 0))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.arr (.arr (.int .u8) 2) 2) (.arrRep (.arrRep (.lit .u8 3) 2) 2),
            .letS 2 false (.int .usize) (.call 1 [.lit .usize 9]),
            .letS 3 false (.int .u8) (.index (.index (.var 1) (.lit .usize 1)) (.var 2)),
            .ret (some (.cast .exact (.var 3) .i32)) ] } ]

theorem p35_run : run 10000 p35 = .panic .bounds := by decide

/-- `mk(255u8).len()`: the receiver of `.len()` is evaluated, and `mk` overflows. Panics with
`Overflow`. -/
def p36 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .arr (.int .u8) 3,
        req := [],
        body := [.ret (some (.arrRep (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)) 3))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.int .usize) (.len (.call 1 [.lit .u8 255])),
            .ret (some (.cast .wrap (.var 1) .i32)) ] } ]

theorem p36_run : run 10000 p36 = .panic .overflow := by decide

/-- `[inc(255u8); 0]`: a repeat evaluates its element even for length `0`. Panics with
`Overflow`. -/
def p37 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.arr (.int .u8) 0) (.arrRep (.call 1 [.lit .u8 255]) 0),
            .ret (some (.lit .i32 7)) ] } ]

theorem p37_run : run 10000 p37 = .panic .overflow := by decide

/-- `g[i][inc(255u8) as usize] = 1u8` with `i = 5`: an assignment checks each index before the
next one runs. Panics with `Bounds`, not `Overflow`. -/
def p38 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 2, isRec := false, params := [(1, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 1))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 2 true (.arr (.arr (.int .u8) 2) 2) (.arrRep (.arrRep (.lit .u8 0) 2) 2),
            .letS 1 false (.int .usize) (.call 2 [.lit .usize 5]),
            .assign 2 [.var 1, .cast .exact (.call 1 [.lit .u8 255]) .usize] (.lit .u8 1),
            .ret (some (.lit .i32 0)) ] } ]

theorem p38_run : run 10000 p38 = .panic .bounds := by decide

/-- `pick(g, 1, 2) + pick(g, 0, 2)` after `g[1][2] = 40`, where `pick` reads `g[i][j]`: exits
with 41. -/
def p39 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false,
        params := [(0, .arr (.arr (.int .u16) 3) 2), (1, .int .usize), (2, .int .usize)],
        ret := .int .u16, req := [],
        body := [.ret (some (.index (.index (.var 0) (.var 1)) (.var 2)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 true (.arr (.arr (.int .u16) 3) 2) (.arrRep (.arrRep (.lit .u16 1) 3) 2),
            .assign 0 [.lit .usize 1, .lit .usize 2] (.lit .u16 40),
            .letS 3 false (.int .u16) (.call 1 [.var 0, .lit .usize 1, .lit .usize 2]),
            .letS 4 false (.int .u16) (.call 1 [.var 0, .lit .usize 0, .lit .usize 2]),
            .ret (some (.cast .exact (.bin (.arith .add .chk) (.var 3) (.var 4)) .i32)) ] } ]

theorem p39_run : run 10000 p39 = .exit 41 := by decide

/-- `g[i].len()` with `i = 5`: `.len()` evaluates its operand, so `g[5]` traps. Panics with
`Bounds`. -/
def p40 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 0))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.arr (.arr (.int .u8) 3) 2) (.arrRep (.arrRep (.lit .u8 0) 3) 2),
            .letS 0 false (.int .usize) (.call 1 [.lit .usize 5]),
            .letS 2 false (.int .usize) (.len (.index (.var 1) (.var 0))),
            .ret (some (.cast .wrap (.var 2) .i32)) ] } ]

theorem p40_run : run 10000 p40 = .panic .bounds := by decide

/-- `g[inc(255u8) as usize].len()`: the index operand runs, and `inc` overflows. Panics with
`Overflow`. -/
def p41 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u8)], ret := .int .u8, req := [],
        body := [.ret (some (.bin (.arith .add .chk) (.var 0) (.lit .u8 1)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.arr (.arr (.int .u8) 3) 2) (.arrRep (.arrRep (.lit .u8 0) 3) 2),
            .letS 2 false (.int .usize)
              (.len (.index (.var 1) (.cast .exact (.call 1 [.lit .u8 255]) .usize))),
            .ret (some (.cast .wrap (.var 2) .i32)) ] } ]

theorem p41_run : run 10000 p41 = .panic .overflow := by decide

/-- `let _ = g[i];` with `i = 5`: the discarded operand is evaluated, so `g[5]` traps. Panics
with `Bounds`. -/
def p42 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .usize)], ret := .int .usize, req := [],
        body := [.ret (some (.var 0))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 1 false (.arr (.int .u8) 3) (.arrRep (.lit .u8 0) 3),
            .letS 0 false (.int .usize) (.call 1 [.lit .usize 5]),
            .discard (.index (.var 1) (.var 0)),
            .ret (some (.lit .i32 0)) ] } ]

theorem p42_run : run 10000 p42 = .panic .bounds := by decide

/-! ## Typing -/

theorem p01_ty : ProgTy p01 := by prog_ty
theorem p02_ty : ProgTy p02 := by prog_ty
theorem p03_ty : ProgTy p03 := by prog_ty
theorem p04_ty : ProgTy p04 := by prog_ty
theorem p05_ty : ProgTy p05 := by prog_ty
theorem p06_ty : ProgTy p06 := by prog_ty
theorem p07_ty : ProgTy p07 := by prog_ty
theorem p08_ty : ProgTy p08 := by prog_ty
theorem p09_ty : ProgTy p09 := by prog_ty
theorem p10_ty : ProgTy p10 := by prog_ty
theorem p11_ty : ProgTy p11 := by prog_ty
theorem p12_ty : ProgTy p12 := by prog_ty
theorem p13_ty : ProgTy p13 := by prog_ty
theorem p14_ty : ProgTy p14 := by prog_ty
theorem p15_ty : ProgTy p15 := by prog_ty
theorem p16_ty : ProgTy p16 := by prog_ty
theorem p17_ty : ProgTy p17 := by prog_ty
theorem p18_ty : ProgTy p18 := by prog_ty
theorem p19_ty : ProgTy p19 := by prog_ty
theorem p20_ty : ProgTy p20 := by prog_ty
theorem p21_ty : ProgTy p21 := by prog_ty
theorem p22_ty : ProgTy p22 := by prog_ty
theorem p23_ty : ProgTy p23 := by prog_ty
theorem p24_ty : ProgTy p24 := by prog_ty
theorem p25_ty : ProgTy p25 := by prog_ty
theorem p26_ty : ProgTy p26 := by prog_ty
theorem p27_ty : ProgTy p27 := by prog_ty
theorem p28_ty : ProgTy p28 := by prog_ty
theorem p29_ty : ProgTy p29 := by prog_ty
theorem p30_ty : ProgTy p30 := by prog_ty
theorem p31_ty : ProgTy p31 := by prog_ty
theorem p32_ty : ProgTy p32 := by prog_ty
theorem p33_ty : ProgTy p33 := by prog_ty
theorem p34_ty : ProgTy p34 := by prog_ty
theorem p35_ty : ProgTy p35 := by prog_ty
theorem p36_ty : ProgTy p36 := by prog_ty
theorem p37_ty : ProgTy p37 := by prog_ty
theorem p38_ty : ProgTy p38 := by prog_ty
theorem p39_ty : ProgTy p39 := by prog_ty
theorem p40_ty : ProgTy p40 := by prog_ty
theorem p41_ty : ProgTy p41 := by prog_ty
theorem p42_ty : ProgTy p42 := by prog_ty

end StaveCore
