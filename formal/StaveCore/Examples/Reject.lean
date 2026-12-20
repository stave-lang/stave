import StaveCore.Semantics
import StaveCore.Examples.TyTac

/-!
# Stave Core: programs the core typing rejects

Same translation rules as `StaveCore.Examples`. Each `nNN` is a program the compiler rejects
at compile time, and `nNN_not_ty` shows the core typing rejects it too. `n14` is the exception:
the compiler accepts `<` on `bool`, the core does not, so the core is stricter there.

`x01` and `x02` take `.len()` of an indexed array. The compiled `g[i].len()` yields the static
length without checking `i` (`x01` exits with 3), where the core would trap `Bounds`
(`x01_run`), so the core typing leaves these programs out. Index operands are still evaluated
in both (`x02` panics with `Overflow` compiled and in the model).
-/

namespace StaveCore

theorem HasTy.call_inv {P : Prog} {Γ : TyEnv} {f : FnId} {es : List Expr} {τ : Ty}
    (h : HasTy P Γ (.call f es) τ) : ∃ fd : Fn, P.find? f = some fd ∧ fd.ret = τ := by
  cases h with
  | call hf _ => exact ⟨_, hf, rfl⟩

/-- A non-unit fn whose body is only `while true { return 1u32; }`: `while` never counts as
diverging. Compiler: E0207. -/
def n01 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [], ret := .int .u32, req := [],
        body := [.whileS (.blit true) [.ret (some (.lit .u32 1))]] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.ret (some (.cast .wrap (.call 1 []) .i32))] } ]

theorem n01_not_ty : ¬ ProgTy n01 := by
  intro h
  exact absurd ((h.fns_ok _ (List.Mem.head _)).body_dv (by decide)) (by decide)

/-- `-x` on a `u32`. Compiler: E0206. -/
def n02 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [(0, .int .u32)], ret := .int .u32, req := [],
        body := [.ret (some (.un .neg (.var 0)))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.ret (some (.cast .wrap (.call 1 [.lit .u32 1]) .i32))] } ]

theorem n02_not_ty : ¬ ProgTy n02 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 _ =>
    cases h1 with
    | retSome he _ =>
      cases he with
      | neg _ hs => exact absurd hs (by decide)

/-- `break` outside a loop. Compiler: E0201. -/
def n03 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.brk, .ret (some (.lit .i32 0))] } ]

theorem n03_not_ty : ¬ ProgTy n03 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 _ => cases h1

/-- Assignment to an immutable `let`. Compiler: E0503. -/
def n04 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .i32) (.lit .i32 1),
            .assign 0 [] (.lit .i32 2),
            .ret (some (.var 0)) ] } ]

theorem n04_not_ty : ¬ ProgTy n04 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 _ =>
        cases h3 with
        | assign hx _ _ => simp [lookupTy] at hx

/-- A call of a `u32` fn as a statement. Compiler: E0210. -/
def n05 : Prog where
  main := 0
  fns :=
    [ { name := 1, isRec := false, params := [], ret := .int .u32, req := [],
        body := [.ret (some (.lit .u32 1))] },
      { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body := [.expr (.call 1 []), .ret (some (.lit .i32 0))] } ]

theorem n05_not_ty : ¬ ProgTy n05 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.tail _ (List.Mem.head _))).body_ty
  cases hb with
  | cons h1 _ =>
    cases h1 with
    | expr hc =>
      obtain ⟨fd, hf, hr⟩ := HasTy.call_inv hc
      simp only [n05, Prog.find?, findFn] at hf
      simp at hf
      subst hf
      exact absurd hr (by decide)

/-- `a as u8` with `a : u32`: `as` must be lossless. Compiler: E0204. -/
def n07 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .u32) (.lit .u32 300),
            .letS 1 false (.int .u8) (.cast .exact (.var 0) .u8),
            .ret (some (.lit .i32 0)) ] } ]

theorem n07_not_ty : ¬ ProgTy n07 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 _ =>
        cases h3 with
        | letS he _ =>
          cases he with
          | castInt hs hk =>
            cases hs with
            | var hx =>
              simp [lookupTy] at hx
              obtain ⟨rfl, _⟩ := hx
              exact absurd hk (by decide)
          | castBool hs _ =>
            cases hs with
            | var hx => simp [lookupTy] at hx

/-- `a + b` with `a : u32`, `b : u64`. Compiler: E0201. -/
def n08 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .u32) (.lit .u32 1),
            .letS 1 false (.int .u64) (.lit .u64 2),
            .letS 2 false (.int .u64) (.bin (.arith .add .chk) (.var 0) (.var 1)),
            .ret (some (.lit .i32 0)) ] } ]

theorem n08_not_ty : ¬ ProgTy n08 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 h4 =>
        cases h3 with
        | letS _ _ =>
          cases h4 with
          | cons h5 _ =>
            cases h5 with
            | letS he _ =>
              cases he with
              | bin ha _ =>
                cases ha with
                | var hx => simp [lookupTy] at hx

/-- `a + b` with `a : usize`, `b : u64`: `usize` is its own type. Compiler: E0201. -/
def n12 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.int .usize) (.lit .usize 1),
            .letS 1 false (.int .u64) (.lit .u64 2),
            .letS 2 false (.int .u64) (.bin (.arith .add .chk) (.var 0) (.var 1)),
            .ret (some (.lit .i32 0)) ] } ]

theorem n12_not_ty : ¬ ProgTy n12 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 h4 =>
        cases h3 with
        | letS _ _ =>
          cases h4 with
          | cons h5 _ =>
            cases h5 with
            | letS he _ =>
              cases he with
              | bin ha _ =>
                cases ha with
                | var hx => simp [lookupTy] at hx

/-- `a[i]` with `i : u32`: indices are `usize`. Compiler: E0201. -/
def n13 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false (.arr (.int .u8) 2) (.arrLit [.lit .u8 1, .lit .u8 2]),
            .letS 1 false (.int .u32) (.lit .u32 0),
            .ret (some (.cast .exact (.index (.var 0) (.var 1)) .i32)) ] } ]

theorem n13_not_ty : ¬ ProgTy n13 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 h4 =>
        cases h3 with
        | letS _ _ =>
          cases h4 with
          | cons h5 _ =>
            cases h5 with
            | retSome he _ =>
              cases he with
              | castInt hs _ =>
                cases hs with
                | index _ hi =>
                  cases hi with
                  | var hx => simp [lookupTy] at hx
              | castBool hs _ =>
                cases hs with
                | index _ hi =>
                  cases hi with
                  | var hx => simp [lookupTy] at hx

/-- `a < b` on `bool`. The compiler accepts it and exits with 1; the core typing allows only
`==` and `!=` on `bool`. -/
def n14 : Prog where
  main := 0
  fns :=
    [ { name := 0, isRec := false, params := [], ret := .int .i32, req := [],
        body :=
          [ .letS 0 false .bool (.blit false),
            .letS 1 false .bool (.blit true),
            .ifte (.cmp .lt (.var 0) (.var 1)) [.ret (some (.lit .i32 1))] [],
            .ret (some (.lit .i32 0)) ] } ]

theorem n14_not_ty : ¬ ProgTy n14 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.head _)).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 h4 =>
        cases h3 with
        | letS _ _ =>
          cases h4 with
          | cons h5 _ =>
            cases h5 with
            | ifte hc _ _ =>
              cases hc with
              | cmpInt ha _ =>
                cases ha with
                | var hx => simp [lookupTy] at hx
              | cmpBool _ _ hop => exact absurd hop (by decide)

/-- `g[i].len()` with `i = 5`: the compiled program exits with 3. -/
def x01 : Prog where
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

theorem x01_run : run 10000 x01 = .panic .bounds := by decide

theorem x01_not_ty : ¬ ProgTy x01 := by
  intro h
  obtain ⟨_, hb⟩ := (h.fns_ok _ (List.Mem.tail _ (List.Mem.head _))).body_ty
  cases hb with
  | cons h1 h2 =>
    cases h1 with
    | letS _ _ =>
      cases h2 with
      | cons h3 h4 =>
        cases h3 with
        | letS _ _ =>
          cases h4 with
          | cons h5 _ =>
            cases h5 with
            | letS he _ =>
              cases he with
              | len _ hi => exact absurd hi (by decide)

/-- `g[inc(255u8) as usize].len()`: panics with `Overflow`, compiled and in the model. -/
def x02 : Prog where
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

theorem x02_run : run 10000 x02 = .panic .overflow := by decide

end StaveCore
