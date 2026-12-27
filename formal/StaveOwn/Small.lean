import StaveOwn.Once

namespace StaveOwn.Small

open StaveOwn

def types : List TypeDecl := [
  ⟨false, false, true, [[.int .u32]]⟩,
  ⟨false, false, false, [[.adt 0, .adt 0]]⟩,
  ⟨true, false, false, [[.adt 0, .adt 0], [.int .u32, .adt 0]]⟩,
  ⟨false, false, false, [[.int .u32, .adt 0]]⟩]

def u (z : Int) : Expr := .int .u32 z

def d (z : Int) : Expr := .con (.user 0) 0 [u z]

def dof (e : Expr) : Expr := .con (.user 0) 0 [e]

def pair (a b : Expr) : Expr := .con (.user 1) 0 [a, b]

def var (x : VarId) : Expr := .copy (.var x)

def idAt (p : Place) : Place := .field p 0

def reader : Fn := ⟨[(0, .ref false (.adt 0))], .int .u32, [.ret (some (.copy (idAt (.deref (.var 0)))))]⟩

def main (body : List Stmt) : Prog := ⟨types, [⟨[], .unit, body⟩, reader], 0⟩

def rd (e : Expr) : Expr := .call 1 [.ref false (.tmp e)]

def destructure : Prog := main [
  .decl 0 false (.adt 1) (some (pair (d 1) (d 2))),
  .letP (.con (.user 1) 0 [.bind true 1, .wild]) (.var 0),
  .print 0 [idAt (.var 1)],
  .letP (.con (.user 1) 0 [.bind true 2, .wild]) (.tmp (pair (d 3) (d 4))),
  .print 1 [idAt (.var 2)]]

example : run 40 destructure =
    ⟨4, [.drop 1 0 0 (some 2), .print 0 [.int 1], .drop 3 0 0 (some 4), .print 1 [.int 3],
      .drop 2 0 0 (some 3), .drop 0 0 0 (some 1)], .exit 0⟩ := by decide

example : (run 40 destructure).once = true := by decide

def arms (e : Expr) : Stmt :=
  .matchS (.tmp e) [
    (.con (.user 2) 0 [.bind true 1, .wild], [.print 0 [idAt (.var 1)]]),
    (.con (.user 2) 1 [.bind false 1, .wild],
      [.decl 2 false (.adt 0) (some (d 9)), .print 1 [.var 1]])]

def matching : Prog := main [
  arms (.con (.user 2) 0 [d 1, d 2]),
  arms (.con (.user 2) 1 [u 7, d 3]),
  .print 2 []]

example : run 40 matching =
    ⟨4, [.drop 1 0 0 (some 2), .print 0 [.int 1], .drop 0 0 0 (some 1),
      .print 1 [.int 7], .drop 3 0 0 (some 9), .drop 2 0 0 (some 3), .print 2 []], .exit 0⟩ := by
  decide

example : (run 40 matching).once = true := by decide

def item (z : Int) : Expr := .con (.user 3) 0 [u z, d z]

def looping : Prog := main [
  .forArr (.con (.user 3) 0 [.bind false 0, .wild]) (.arr [item 1, item 2, item 3, item 4]) [
    .decl 1 false (.adt 0) (some (dof (.bin (.arith .add .chk) (var 0) (u 10)))),
    .ifte (.cmp .eq (var 0) (u 2)) [.brk] [],
    .print 0 [.var 0]],
  .print 1 []]

example : run 40 looping =
    ⟨6, [.print 0 [.int 1], .drop 4 0 0 (some 11), .drop 0 0 0 (some 1),
      .drop 5 0 0 (some 12), .drop 1 0 0 (some 2), .drop 2 0 0 (some 3), .drop 3 0 0 (some 4),
      .print 1 []], .exit 0⟩ := by decide

example : (run 40 looping).once = true := by decide

def leaving : Prog := ⟨types, [
  ⟨[], .unit, [
    .decl 0 false (.adt 0) (some (.call 2 [d 1, d 2])),
    .print 1 [idAt (.var 0)]]⟩,
  reader,
  ⟨[(0, .adt 0), (1, .adt 0)], .adt 0, [
    .decl 2 false (.adt 0) (some (d 3)),
    .matchS (.tmp (.con (.user 2) 1 [u 5, d 4])) [
      (.con (.user 2) 0 [.wild, .wild], []),
      (.con (.user 2) 1 [.bind false 3, .wild], [
        .decl 4 false (.adt 0) (some (d 6)),
        .ret (some (dof (rd (d 7))))])],
    .ret (some (.move 0))]⟩], 0⟩

example : run 40 leaving =
    ⟨7, [.drop 5 0 0 (some 7), .drop 4 0 0 (some 6), .drop 3 0 0 (some 4), .drop 2 0 0 (some 3),
      .drop 1 0 0 (some 2), .drop 0 0 0 (some 1), .print 1 [.int 7], .drop 6 0 0 (some 7)],
      .exit 0⟩ := by decide

example : (run 40 leaving).once = true := by decide

def storing : Prog := ⟨types, [
  ⟨[], .unit, [
    .decl 0 true (.adt 1) (some (pair (d 1) (d 2))),
    .assign (.field (.var 0) 1) (d 3),
    .expr (.call 2 [.ref true (.field (.var 0) 0), .bool true]),
    .expr (.call 2 [.ref true (.field (.var 0) 0), .bool false]),
    .decl 1 true (.adt 0) (some (.replace (.ref true (.field (.var 0) 0)) (d 5))),
    .expr (.swap (.ref true (.field (.var 0) 1)) (.ref true (.var 1))),
    .assign (.var 0) (pair (d 6) (d 7)),
    .expr (.drop (.move 1)),
    .assign (.var 1) (d 8),
    .print 0 []]⟩,
  reader,
  ⟨[(0, .ref true (.adt 0)), (1, .bool)], .unit, [
    .decl 2 false (.adt 0) (some (d 4)),
    .ifte (var 1) [.assign (.deref (.var 0)) (.move 2)] [],
    .print 1 [idAt (.deref (.var 0))]]⟩], 0⟩

example : run 40 storing =
    ⟨9, [.drop 1 0 0 (some 2), .drop 0 0 0 (some 1), .print 1 [.int 4],
      .print 1 [.int 4], .drop 4 0 0 (some 4), .drop 5 0 0 (some 5), .drop 3 0 0 (some 4),
      .drop 2 0 0 (some 3), .print 0 [], .drop 8 0 0 (some 8), .drop 6 0 0 (some 6),
      .drop 7 0 0 (some 7)], .exit 0⟩ := by decide

example : (run 40 storing).once = true := by decide

def sum (e1 e2 : Expr) : Expr := .bin (.arith .add .chk) e1 e2

def part (hi : Int) : Expr := .sub false (.var 0) (.int .usize 1) (.int .usize hi)

def trapping : Prog := main [
  .at 1 (.decl 0 false (.arr (.int .u32) 3) (some (.arr [u 4, u 5, u 6]))),
  .at 2 (.decl 1 false (.int .u32) (some
    (sum (rd (d 1)) (.ifte (.cmp .lt (u 2) (u 2)) (rd (d 3)) (rd (d 4)))))),
  .at 3 (.decl 2 false (.slice false (.int .u32)) (some (part 3))),
  .at 4 (.decl 3 false (.int .u32) (some (.copy (.index (.deref (.var 2)) (.int .usize 1))))),
  .at 5 (.print 0 [.var 1, .var 3]),
  .at 6 (.decl 4 false (.int .u32) (some
    (sum (rd (d 5)) (.copy (.index (.deref (.var 2)) (.int .usize 2)))))),
  .at 7 (.print 1 [])]

example : run 40 trapping =
    ⟨3, [.drop 1 0 0 (some 4), .drop 0 0 0 (some 1), .print 0 [.int 5, .int 6]], .panic .bounds 6⟩ := by decide

end StaveOwn.Small

namespace StaveOwn.Text

open StaveOwn StaveOwn.Small

inductive Ev where
  | d (z : Int)
  | p (tag : Nat) (zs : List Int)
  deriving DecidableEq, Repr

def Line.ev : Line → Ev
  | .drop _ _ _ id => .d (id.getD 0)
  | .print tag ws => .p tag (ws.map fun | .int z => z | .bool b => if b then 1 else 0)

def kinds : List TypeDecl := types ++ [
  ⟨false, false, false, [[.adt 1, .adt 0]]⟩,
  ⟨false, false, true, [[.int .u32, .adt 0, .adt 0]]⟩,
  ⟨true, false, true, [[.int .u32, .adt 0, .adt 0], [.int .u32]]⟩]

def note : Fn := ⟨[(0, .int .usize)], .int .usize, [.print 9 [.var 0], .ret (some (var 0))]⟩

def seen (body : List Stmt) (fns : List Fn := []) : List Ev × End :=
  let o := run 60 ⟨kinds, [⟨[], .unit, body⟩, reader, note] ++ fns, 0⟩
  (o.lines.map Line.ev, o.fin)

def ix (z : Int) : Expr := .int .usize z

def tell (z : Int) : Expr := .call 2 [ix z]

def h (z : Int) : Expr := .con (.user 3) 0 [u z, d z]

def one (z : Int) : Expr := .con (.user 2) 1 [u z, d z]

def two (a b : Expr) : Expr := .con (.user 2) 0 [a, b]

def guard (z a b : Int) : Expr := .con (.user 5) 0 [u z, d a, d b]

def eats : Expr → Expr := .drop

def isId (e : Expr) (z : Int) : Expr := .cmp .eq (rd e) (u z)

def arrs : Ty := .arr (.arr (.int .u32) 2) 2

def grid : Expr := .arr [.arr [u 1, u 2], .arr [u 3, u 4]]

example : seen [
    .decl 0 false (.adt 0) (some (d 1)),
    .decl 1 false (.adt 0) (some (d 2)),
    .expr (.drop (.move 0)),
    .print 0 []] =
  ([.d 1, .p 0 [], .d 2], .exit 0) := by decide

example : seen [
    .decl 0 false (.adt 3) (some (h 4)),
    .expr (.call 3 [.copy (.field (.var 0) 0), .move 0]),
    .print 0 []]
    [⟨[(0, .int .u32), (1, .adt 3)], .unit, [.print 1 [.var 0, .field (.var 1) 0]]⟩] =
  ([.p 1 [4, 4], .d 4, .p 0 []], .exit 0) := by decide

example : seen [
    .decl 0 false (.adt 3) (some (h 4)),
    .expr (.call 3 [.move 0, .copy (.field (.var 0) 0)])]
    [⟨[(0, .adt 3), (1, .int .u32)], .unit, []⟩] = ([], .stuck 0) := by decide

def adds : Fn := ⟨[(0, .int .u32), (1, .ref true (.int .u32))], .int .u32, [
  .assign (.deref (.var 1)) (u 7),
  .ret (some (.bin (.arith .add .chk) (var 0) (.copy (.deref (.var 1)))))]⟩

example : seen [
    .decl 0 true (.int .u32) (some (u 1)),
    .decl 1 false (.int .u32) (some (.call 3 [var 0, .ref true (.var 0)])),
    .print 0 [.var 0, .var 1]] [adds] =
  ([.p 0 [7, 8]], .exit 0) := by decide

example : seen [
    .decl 0 true (.int .u32) (some (u 1)),
    .opAssign (.arith .add .chk) (.var 0) (.call 3 [u 1, .ref true (.var 0)]),
    .print 0 [.var 0]] [adds] =
  ([.p 0 [9]], .exit 0) := by decide

example : seen [
    .decl 0 false arrs (some grid),
    .decl 1 false (.int .u32) (some (.copy (.index (.index (.var 0) (tell 1)) (tell 0)))),
    .print 0 [.var 1],
    .at 4 (.decl 2 false (.int .u32) (some (.copy (.index (.index (.var 0) (tell 2)) (tell 0)))))] =
  ([.p 9 [1], .p 9 [0], .p 0 [3], .p 9 [2]], .panic .bounds 4) := by decide

example : seen [
    .decl 0 false arrs (some grid),
    .at 2 (.letP .wild (.index (.var 0) (tell 1))),
    .at 3 (.letP .wild (.index (.var 0) (tell 2))),
    .print 0 []] =
  ([.p 9 [1], .p 9 [2]], .panic .bounds 3) := by decide

example : seen [
    .decl 0 false arrs (some grid),
    .at 2 (.matchS (.index (.var 0) (tell 2)) [(.wild, [.print 0 []])])] =
  ([.p 9 [2]], .panic .bounds 2) := by decide

example : seen [
    .decl 0 false (.arr (.adt 1) 1) (some (.arr [pair (d 1) (d 2)])),
    .at 2 (.letP (.con (.user 1) 0 [.wild, .wild]) (.index (.var 0) (tell 0))),
    .print 0 [],
    .at 4 (.letP (.con (.user 1) 0 [.wild, .wild]) (.index (.var 0) (tell 1)))] =
  ([.p 9 [0], .p 0 [], .p 9 [1]], .panic .bounds 4) := by decide

def bump : Fn := ⟨[(0, .ref true (.int .usize))], .int .u32, [
  .opAssign (.arith .add .chk) (.deref (.var 0)) (ix 1),
  .ret (some (u 50))]⟩

example : seen [
    .decl 0 true (.arr (.int .u32) 2) (some (.arr [u 1, u 2])),
    .decl 1 true (.int .usize) (some (ix 0)),
    .assign (.index (.var 0) (var 1)) (.call 3 [.ref true (.var 1)]),
    .print 0 [.var 1, .index (.var 0) (ix 0), .index (.var 0) (ix 1)],
    .at 5 (.assign (.index (.var 0) (tell 2)) (rd (d 1)))] [bump] =
  ([.p 0 [1, 50, 2], .p 9 [2]], .panic .bounds 5) := by decide

example : seen [
    .decl 0 false (.adt 1) (some (pair (d 1) (d 2))),
    .letP (.con (.user 1) 0 [.bind true 1, .wild]) (.var 0),
    .print 0 [],
    .letP (.con (.user 1) 0 [.wild, .bind true 2]) (.tmp (pair (d 3) (d 4))),
    .print 1 []] =
  ([.d 2, .p 0 [], .d 3, .p 1 [], .d 4, .d 1], .exit 0) := by decide

def taking (e : Expr) : List Stmt := [
  .decl 0 false (.adt 2) (some e),
  .matchS (.var 0) [
    (.con (.user 2) 0 [.bind true 1, .wild], [.print 0 []]),
    (.bind true 2, [.print 1 []])],
  .print 2 []]

example : seen (taking (two (d 1) (d 2)) ++ taking (one 3)) =
  ([.d 2, .p 0 [], .d 1, .p 2 [], .p 1 [], .d 3, .p 2 []], .exit 0) := by decide

def reading (p : Place) : Stmt := .matchS p [
  (.con (.user 2) 0 [.bind true 1, .wild], [.print 0 []]),
  (.con (.user 2) 1 [.bind false 1, .wild], [.print 1 [.var 1]])]

example : seen [
    reading (.tmp (two (d 1) (d 2))),
    reading (.tmp (one 3)),
    .decl 0 false (.adt 2) (some (one 4)),
    reading (.var 0),
    .print 2 []] =
  ([.d 2, .p 0 [], .d 1, .p 1 [3], .d 3, .p 1 [4], .p 2 [], .d 4], .exit 0) := by decide

example : seen [
    .letP (.con (.user 4) 0 [.con (.user 1) 0 [.bind true 0, .wild], .wild])
      (.tmp (.con (.user 4) 0 [pair (d 1) (d 2), d 3])),
    .print 0 []] =
  ([.d 2, .d 3, .p 0 [], .d 1], .exit 0) := by decide

def pairs : Expr := .arr [pair (d 1) (d 2), pair (d 3) (d 4), pair (d 5) (d 6)]

example : seen [
    .forArr (.con (.user 1) 0 [.bind true 0, .wild]) pairs [
      .print 0 [],
      .ifte (.cmp .eq (.copy (idAt (.var 0))) (u 3)) [.brk] []],
    .print 1 []] =
  ([.d 2, .p 0 [], .d 1, .d 4, .p 0 [], .d 3, .d 5, .d 6, .p 1 []], .exit 0) := by decide

example : seen [
    .forArr .wild (.arr [d 1, d 2]) [.decl 0 false (.adt 0) (some (d 9)), .print 0 []]] =
  ([.p 0 [], .d 9, .d 1, .p 0 [], .d 9, .d 2], .exit 0) := by decide

def leaves : Fn := ⟨[(1, .adt 0)], .int .u32, [
  .forArr (.con (.user 3) 0 [.bind false 0, .wild]) (.arr [h 1, h 2, h 3, h 4]) [
    .decl 2 false (.adt 0) (some (d 9)),
    .ifte (.cmp .eq (var 0) (u 1)) [.cont] [],
    .print 0 [.var 0],
    .ret (some (var 0))],
  .ret (some (u 0))]⟩

example : seen [
    .decl 0 false (.int .u32) (some (.call 3 [d 8])),
    .print 1 [.var 0]] [leaves] =
  ([.d 9, .d 1, .p 0 [2], .d 9, .d 2, .d 3, .d 4, .d 8, .p 1 [2]], .exit 0) := by decide

example : seen [
    .letP (.con (.user 5) 0 [.wild, .bind true 0, .wild]) (.tmp (guard 1 2 3))] =
  ([], .stuck 0) := by decide

example : seen [
    .decl 0 true (.adt 1) (some (pair (d 1) (d 2))),
    .assign (.field (.var 0) 0) (dof (rd (d 3))),
    .print 0 [],
    .decl 1 false (.adt 1) (some (.move 0)),
    .assign (.var 0) (pair (d 4) (d 5)),
    .print 1 [],
    .assign (.var 0) (pair (d 6) (d 7)),
    .print 2 []] =
  ([.d 1, .d 3, .p 0 [], .p 1 [], .d 4, .d 5, .p 2 [], .d 3, .d 2, .d 6, .d 7], .exit 0) := by decide

example : seen [
    .decl 0 false (.adt 5) (some (guard 1 2 3)),
    .decl 1 false (.adt 6) (some (.con (.user 6) 0 [u 4, d 5, d 6])),
    .decl 2 false (.adt 6) (some (.con (.user 6) 1 [u 7])),
    .decl 3 false (.arr (.adt 0) 2) (some (.arr [d 8, d 9])),
    .print 0 []] =
  ([.p 0 [], .d 8, .d 9, .d 7, .d 4, .d 5, .d 6, .d 1, .d 2, .d 3], .exit 0) := by decide

example : seen [
    .matchS (.tmp (.con (.user 6) 1 [u 1])) [
      (.con (.user 6) 0 [.wild, .wild, .wild], []),
      (.con (.user 6) 1 [.wild], [.print 0 []])],
    .print 1 []] =
  ([.p 0 [], .d 1, .p 1 []], .exit 0) := by decide

example : seen [
    .decl 0 false .bool (some (.land (isId (d 1) 1) (.land (isId (d 2) 9) (isId (d 3) 3)))),
    .print 0 [.var 0],
    .decl 1 false .bool (some (.lor (isId (d 4) 4) (isId (d 5) 5))),
    .print 1 [.var 1]] =
  ([.d 2, .d 1, .p 0 [0], .d 4, .p 1 [1]], .exit 0) := by decide

example : seen [
    .ifte (isId (d 1) 2) [.print 0 []] [.ifte (isId (d 3) 3) [.print 1 []] [.print 2 []]],
    .decl 0 true (.int .u32) (some (u 0)),
    .whileS (.cmp .lt (var 0) (rd (d 2))) [
      .print 3 [.var 0],
      .opAssign (.arith .add .chk) (.var 0) (u 1)]] =
  ([.d 1, .d 3, .p 1 [], .d 2, .p 3 [0], .d 2, .p 3 [1], .d 2], .exit 0) := by decide

example : seen [
    .decl 0 false (.int .u32) (some (sum (rd (d 1)) (.ifte (.bool true) (rd (d 2)) (rd (d 3))))),
    .print 0 [.var 0]] =
  ([.d 2, .d 1, .p 0 [3]], .exit 0) := by decide

example : seen [
    .matchS (.tmp (rd (d 1))) [
      (.int 1, [.decl 0 false (.adt 0) (some (d 2)), .print 0 []]),
      (.wild, [])],
    .forRange 0 .u32 (rd (d 3)) (rd (d 4)) true [.print 1 [.var 0]],
    .forArr .wild (.arr [.con (.user 0) 0 [rd (d 5)], d 6]) [.print 2 [], .brk],
    .print 3 []] =
  ([.p 0 [], .d 2, .d 1, .p 1 [3], .p 1 [4], .d 4, .d 3, .p 2 [], .d 5, .d 6, .d 5, .p 3 []],
    .exit 0) := by decide

example : seen [
    .letP (.con (.user 3) 0 [.bind false 0, .wild]) (.tmp (h 1)),
    .print 0 [.var 0],
    .letP .wild (.tmp (d 2)),
    .print 1 [],
    .decl 1 false (.adt 0) (some (d 3)),
    .letP .wild (.var 1),
    .print 2 []] =
  ([.d 1, .p 0 [1], .d 2, .p 1 [], .p 2 [], .d 3], .exit 0) := by decide

def early : Fn := ⟨[(0, .adt 0), (1, .bool)], .unit, [
  .decl 2 false (.adt 0) (some (d 2)),
  .loopS [
    .decl 3 false (.adt 0) (some (d 3)),
    .matchS (.tmp (rd (d 4))) [
      (.wild, [
        .decl 5 false (.adt 0) (some (d 5)),
        .ifte (var 1) [.decl 6 false (.adt 0) (some (d 6)), .ret none] [],
        .brk])]],
  .print 0 []]⟩

example : seen [.expr (.call 3 [d 1, .bool true]), .print 1 []] [early] =
  ([.d 6, .d 5, .d 4, .d 3, .d 2, .d 1, .p 1 []], .exit 0) := by decide

example : seen [.expr (.call 3 [d 1, .bool false]), .print 1 []] [early] =
  ([.d 5, .d 4, .d 3, .p 0 [], .d 2, .d 1, .p 1 []], .exit 0) := by decide

def flags : Fn := ⟨[(0, .bool)], .unit, [
  .decl 1 false (.adt 0) none,
  .decl 2 false (.adt 0) (some (d 2)),
  .ifte (var 0) [.assign (.var 1) (d 1)] [.expr (.drop (.move 2))],
  .print 0 []]⟩

example : seen [.expr (.call 3 [.bool true]), .expr (.call 3 [.bool false])] [flags] =
  ([.p 0 [], .d 2, .d 1, .d 2, .p 0 []], .exit 0) := by decide

example : seen [
    .decl 0 false (.adt 0) (some (d 1)),
    .at 2 (.decl 1 false (.int .u32) (some (sum (rd (d 2)) (.int .u32 4294967295)))),
    .print 0 []] =
  ([], .panic .overflow 2) := by decide

def puts : Fn := ⟨[(0, .ref true (.adt 0)), (1, .int .u32)], .unit, [
  .assign (.deref (.var 0)) (dof (var 1)),
  .print 5 []]⟩

example : seen [
    .expr (.call 3 [.ref true (.field (.tmp (pair (d 1) (d 2))) 0), u 9]),
    .print 0 []] [puts] =
  ([.d 1, .p 5 [], .d 9, .d 2, .p 0 []], .exit 0) := by decide

example : seen [
    .decl 0 true (.adt 1) (some (pair (d 1) (d 2))),
    .decl 1 true (.adt 0) (some (.replace (.ref true (.field (.var 0) 0)) (dof (rd (d 3))))),
    .print 0 [],
    .expr (.swap (.ref true (.field (.var 0) 1)) (.ref true (.var 1))),
    .print 1 [idAt (.field (.var 0) 0), idAt (.field (.var 0) 1), idAt (.var 1)]] =
  ([.d 3, .p 0 [], .p 1 [3, 1, 2], .d 2, .d 3, .d 1], .exit 0) := by decide

example : seen [
    .decl 0 true (.adt 0) (some (d 1)),
    .forRange 1 .u32 (u 0) (u 4) false [
      .ifte (.cmp .eq (.bin .band (var 1) (u 1)) (u 0)) [.expr (.drop (.move 0))] [],
      .assign (.var 0) (dof (sum (var 1) (u 5))),
      .print 0 [.var 1]],
    .print 1 []] =
  ([.d 1, .p 0 [0], .d 5, .p 0 [1], .d 6, .p 0 [2], .d 7, .p 0 [3], .p 1 [], .d 8], .exit 0) := by
  decide

example : seen [
    .decl 0 true (.adt 2) (some (one 1)),
    .matchS (.tmp (.ref true (.var 0))) [
      (.con (.user 2) 0 [.wild, .wild], []),
      (.con (.user 2) 1 [.bind false 1, .bind false 2], [
        .assign (.deref (.var 1)) (u 6),
        .assign (.deref (.var 2)) (d 7),
        .print 0 []])],
    .matchS (.var 0) [
      (.con (.user 2) 1 [.bind false 3, .wild], [.print 1 [.var 3]]),
      (.wild, [])]] =
  ([.d 1, .p 0 [], .p 1 [6], .d 7], .exit 0) := by decide

example : seen [
    .letP (.con (.user 3) 0 [.bind false 0, .bind true 1]) (.tmp (h 1)),
    .letP (.con (.user 4) 0 [.con (.user 1) 0 [.con (.user 0) 0 [.bind false 2], .wild], .bind true 3])
      (.tmp (.con (.user 4) 0 [pair (d 2) (d 3), d 4])),
    .print 0 [.var 0, .var 2]] =
  ([.d 2, .d 3, .p 0 [1, 2], .d 4, .d 1], .exit 0) := by decide

end StaveOwn.Text
