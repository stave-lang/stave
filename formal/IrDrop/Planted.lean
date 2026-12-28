import IrDrop.Trace
import IrText.Sample
set_option autoImplicit false

namespace Ir.Drop.Planted

open Read.Sample (text)

def top : List String :=
  ["stave.ir 4 \"x86_64-linux-v2\" release opt", "type t0 int u 64", "type t1 fntype t0 -> t0", "site 0 \"app.stv\" 1 4 app.main",
    "site 1 \"app.stv\" 9 4 app.twice", "main @0"]

def bodies : List (List String) := [
  ["fn @0 app.main() -> t0 site 0 {", "b0():", "  %0 = fn.make t1 @2 0", "  %1 = call t0 @1 7", "  %2 = call.ind t0 %0 %1", "  ret %2", "}"],
  ["fn @1 app.twice(t0) -> t0 site 1 {", "b0(%0: t0):", "  %1 = add.wrap t0 %0 %0", "  ret %1", "}"],
  ["fn @2 app.next(t0) -> t0 {", "b0(%0: t0):", "  %1 = add.wrap t0 %0 1", "  ret %1", "}"],
  ["fn @3 app.unused(t0) -> t0 {", "b0(%0: t0):", "  %1 = call t0 @1 %0", "  ret %1", "}"],
  ["fn @4 runtime.panic.trap() known {", "b0():", "  unreachable", "}"],
  ["fn @5 app.shown() symbol \"shown\" {", "b0():", "  ret", "}"],
  ["fn @6 runtime.start.entry() known {", "b0():", "  unreachable", "}"],
  ["fn @7 runtime.panic.on_signal() known {", "b0():", "  unreachable", "}"],
  ["fn @8 runtime.thread.entry() known {", "b0():", "  unreachable", "}"]]

def whole : List String := top ++ bodies.flatten

def read (ls : List String) : Except Why Module :=
  match Read.texts [text ls] with
  | .ok [M] => .ok M
  | .ok _ => .error (.text 1 "not one text")
  | .error w => .error w

def names : List String := ["app.main", "app.twice", "app.next", "app.unused", "runtime.panic.trap", "shown", "runtime.start.entry", "runtime.panic.on_signal", "runtime.thread.entry"]

def rowsOf (fs : List FnId) : List Row := fs.zipIdx.map fun (f, k) => ⟨f, names.getD f "?", 16 * k, 16 * k + 12⟩

def said (rows : List Row) : String :=
  match read whole with
  | .ok M => ((rowFlaw M rows).map RowFlaw.kind).getD "right"
  | .error w => toString (repr w)

def saidTwo (after : List (List String)) : String :=
  match Read.texts [text whole, text (top ++ after.flatten)] with
  | .ok [I, O] => ((flaw I O).map Flaw.kind).getD "right"
  | .ok _ => "?"
  | .error w => toString (repr w)

def without (f : FnId) : List (List String) := (bodies.zipIdx.filter (·.2 != f)).map (·.1)

#guard said (rowsOf [0, 1, 2, 3, 4, 5, 6, 7, 8]) == "right"
#guard said (rowsOf [0, 1, 2, 4, 5, 6, 7, 8]) == "right"
#guard said (rowsOf [0, 2, 3, 4, 5, 6, 7, 8]) == "refers"
#guard said (rowsOf [0, 1, 3, 4, 5, 6, 7, 8]) == "refers"
#guard said (rowsOf [0, 1, 2, 5, 6, 7, 8]) == "root"
#guard said (rowsOf [0, 1, 2, 4, 6, 7, 8]) == "root"
#guard said (rowsOf [1, 2, 4, 5, 6, 7, 8]) == "root"
#guard said ((rowsOf [0, 1, 2, 4, 5, 6, 7, 8]).map fun r => if r.fn ≥ 3 then { r with fn := r.fn - 1 } else r) == "shifted"
#guard said ((rowsOf [0, 1, 2, 4, 5, 6, 7, 8]).map fun r => { r with hi := r.hi + 5 }) == "order"

#guard saidTwo bodies == "right"
#guard saidTwo (without 3) == "right"
#guard saidTwo (without 4) == "root"
#guard saidTwo (without 5) == "root"
#guard saidTwo ((without 3).map fun b => b.map fun l => if l == "  %1 = add.wrap t0 %0 %0" then "  %1 = add.wrap t0 %0 1" else l) == "changed"

def hosted : List (List String) := [
  ["fn @0 app.main() -> t0 {", "b0():", "  ret 7", "}"],
  ["fn @1 app.first(t0) -> t0 {", "b0(%0: t0):", "  %1 = call t0 @3 %0", "  ret %1", "}"],
  ["fn @2 app.second(t0) -> t0 {", "b0(%0: t0):", "  %1 = call t0 @3 %0", "  ret %1", "}"],
  ["fn @3 app.far(t0) -> t0 symbol \"far\" library \"libfar.so.1\""],
  ["fn @4 runtime.start.entry() known {", "b0():", "  unreachable", "}"],
  ["fn @5 runtime.start.c_entry() known {", "b0():", "  unreachable", "}"],
  ["fn @6 runtime.panic.trap() known {", "b0():", "  unreachable", "}"],
  ["fn @7 runtime.panic.on_signal() known {", "b0():", "  unreachable", "}"],
  ["fn @8 runtime.thread.entry() known {", "b0():", "  unreachable", "}"]]

def saidC (fs : List FnId) : String :=
  match read (["stave.ir 4 \"x86_64-linux-v2\" release opt", "type t0 int u 64", "main @0"] ++ hosted.flatten) with
  | .ok M => ((rowFlaw M (fs.zipIdx.map fun (f, k) => ⟨f, ["app.main", "app.first", "app.second", "far", "runtime.start.entry", "runtime.start.c_entry", "runtime.panic.trap", "runtime.panic.on_signal", "runtime.thread.entry"].getD f "?",
      16 * k, 16 * k + 12⟩)).map RowFlaw.kind).getD "right"
  | .error w => toString (repr w)

#guard saidC [0, 1, 2, 4, 5, 6, 7, 8] == "right"
#guard saidC [0, 1, 5, 6, 7, 8] == "right"
#guard saidC [0, 2, 5, 6, 7, 8] == "right"
#guard saidC [0, 5, 6, 7, 8] == "c"
#guard saidC [0, 4, 6, 7, 8] == "root"
#guard saidC [0, 1, 4, 6, 7, 8] == "root"

def loading (first : String) : List (List String) := [
  ["fn @0 app.main() -> t0 {", "b0():", "  ret 7", "}"],
  ["fn @1 app.first() -> t0 {", "b0():", first, "  ret 7", "}"],
  ["fn @2 app.second() -> t0 {", "b0():", "  %0 = intrinsic.dl_open t1 0 0", "  ret 7", "}"],
  ["fn @3 runtime.start.entry() known {", "b0():", "  unreachable", "}"],
  ["fn @4 runtime.panic.trap() known {", "b0():", "  unreachable", "}"],
  ["fn @5 runtime.panic.on_signal() known {", "b0():", "  unreachable", "}"],
  ["fn @6 runtime.thread.entry() known {", "b0():", "  unreachable", "}"]]

def saidLoad (first : String) (drop : List FnId) (absent : List FnId) : String :=
  let all := (loading first).zipIdx.map fun (b, k) => if absent.contains k then b.map (·.replace " known" "") else b
  let names := ["app.main", "app.first", "app.second", "runtime.start.entry", "runtime.panic.trap", "runtime.panic.on_signal", "runtime.thread.entry"]
  let left := (List.range names.length).filter fun f => !drop.contains f
  match read (["stave.ir 4 \"aarch64-linux\" release opt", "type t0 int u 64", "type t1 int u size", "main @0"] ++ all.flatten) with
  | .ok M => ((rowFlaw M (left.zipIdx.map fun (f, k) => ⟨f, names.getD f "?", 16 * k, 16 * k + 12⟩)).map RowFlaw.kind).getD "right"
  | .error w => toString (repr w)

def opening : String := "  %0 = intrinsic.dl_open t1 0 0"

#guard saidLoad opening [] [] == "right"
#guard saidLoad opening [1] [] == "right"
#guard saidLoad opening [2] [] == "right"
#guard saidLoad opening [1, 2] [] == "loader"
#guard saidLoad "  %0 = add.wrap t0 1 2" [2] [] == "loader"
#guard saidLoad opening [] [3] == "missing"
#guard saidLoad opening [] [4] == "missing"
#guard saidLoad opening [] [5] == "right"
#guard saidLoad opening [] [6] == "right"

def le (n x : Nat) : List UInt8 := bytes n x

def table (base : Nat) (l : List (Nat × Nat)) : ByteArray :=
  ⟨(le 8 l.length ++ l.flatMap fun e => le 8 (base + e.1) ++ le 4 e.2 ++ le 4 0).toArray⟩

def traced (l : List (Nat × Nat)) : Option Bool :=
  match read whole with
  | .ok M => some (traceFlaw M 4096 (rowsOf [0, 1, 2, 4, 5]) (table 4096 l)).isNone
  | .error _ => none

#guard traced [(0, 0), (16, 1), (32, noSite), (48, noSite), (64, noSite)] == some true
#guard traced [(0, 0), (16, noSite), (32, 1), (48, noSite), (64, noSite)] == some false
#guard traced [(0, 0), (16, 1), (32, noSite), (40, noSite), (48, noSite), (64, noSite)] == some false
#guard traced [(0, 0), (32, 1), (48, noSite), (64, noSite), (80, noSite)] == some false

end Ir.Drop.Planted
