import Ir.Run
set_option autoImplicit false

namespace Ir

namespace Feature

def implies : List (List Nat) :=
  [[], [0], [1], [1], [], [1], [2, 3, 5], [6], [6], [6], [6], [7], [7], [6], [7], [7, 8, 9], [7],
   [], [17], [17], [17], [18], [21], [], [], [0], [17]]

def grow (fs : List Nat) : List Nat :=
  fs.foldl (fun l f => (implies.getD f []).foldl (fun l g => if l.contains g then l else g :: l) l) fs

def closure (fs : List Nat) : List Nat := (List.range implies.length).foldl (fun l _ => grow l) fs

def base (target : String) : List Nat :=
  match target with
  | "x86_64-linux-v2" => [0]
  | "x86_64-linux-v3" => [2, 3, 4, 5]
  | "x86_64-linux-v4" => [2, 3, 4, 5, 6, 7, 8, 9, 10]
  | "aarch64-linux" => [17]
  | "aarch64-linux+sve" => [21]
  | "aarch64-linux+sve2" => [22]
  | "gpu-sm86" => [23]
  | "wasm32+simd128" => [24]
  | _ => []

end Feature

def Module.opens (M : Module) (a q : FnId) : Bool :=
  match M.head? a, M.head? q with
  | some f, some g => !f.altstack && !g.altstack &&
      (g.needs.isEmpty || let have_ := Feature.closure (Feature.base M.tab.target ++ f.needs); g.needs.all have_.contains)
  | _, _ => false

def Module.calls (M : Module) (f : FnId) : List FnId :=
  ((M.body? f).getD #[]).toList.flatMap fun b => b.insts.toList.filterMap fun i => match i.op with | .call g => some g | _ => none

def Module.reach (M : Module) (a : FnId) : Nat → Std.TreeMap Nat Unit → List FnId → List FnId
  | 0, seen, _ => seen.keys
  | _ + 1, seen, [] => seen.keys
  | n + 1, seen, f :: todo =>
    if !seen.contains f && M.opens a f && (M.body? f).isSome then M.reach a n (seen.insert f ()) (M.calls f ++ todo)
    else M.reach a n seen todo

def Module.below (M : Module) (a : FnId) (steps : Nat := 4000) : List FnId := M.reach a steps ∅ (M.calls a)

#guard [0, 1, 2, 3, 5, 6, 7, 14].all (Feature.closure [14]).contains
#guard (Feature.closure [22]).length == 4 && [17, 18, 21, 22].all (Feature.closure [22]).contains

end Ir
