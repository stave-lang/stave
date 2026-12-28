import WasmLeaf.CallAccept

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (ValTy Instr)
open Ir (World FnId)

def nexts (M : Ir.Module) (f : FnId) (b : Nat) : List Nat := match M.block? f b with
  | some k => match k.term with
    | .br t => [t.blk]
    | .cbr _ t u => [t.blk, u.blk]
    | .switch _ cs d => cs.map (·.2.blk) ++ [d.blk]
    | _ => []
  | none => []

def loops (M : Ir.Module) (f : FnId) : Nat → Nat → List Nat → List Nat × List Nat → List Nat × List Nat
  | 0, _, _, s => s
  | n + 1, b, path, s =>
    if path.contains b then (s.1, if s.2.contains b then s.2 else b :: s.2)
    else if s.1.contains b then s
    else (nexts M f b).foldl (fun s t => loops M f n t (b :: path) s) (b :: s.1, s.2)

inductive Hint
  | stuck | first (h : Head) | wider (i : Nat) (h : Head)

def Head.new (k : Know) (blk : Nat) (env : VEnv) (w : Spot) : Head :=
  ⟨{ k with ver := k.ver + 1 }, ⟨blk, 0, env, []⟩, w, k.atoms, k.ver⟩

abbrev Pinned := List (ValTy × Tm × Tm)

def Head.pinned (h : Head) (n : Nat) (same : Bool) (x y : SV) (t : Pinned) : SV × Pinned :=
  if same then (x, t) else
  let hit := t.findIdx? fun z => z.1 == x.ty && sameS n ⟨x.ty, z.2.1⟩ x && sameS n ⟨x.ty, z.2.2⟩ y
  match hit with
  | some j => (⟨x.ty, .atom (h.atoms + j)⟩, t)
  | none => (⟨x.ty, .atom (h.atoms + t.length)⟩, t ++ [(x.ty, x.tm, y.tm)])

def Head.each (h : Head) (n : Nat) (same : SV → SV → Bool) : List SV → List SV → Pinned → List SV × Pinned
  | x :: xs, y :: ys, t =>
    let r := h.pinned n (same x y) x y t
    let s := h.each n same xs ys r.2
    (r.1 :: s.1, s.2)
  | _, _, t => ([], t)

def Head.widen (h : Head) (k : Know) (env : VEnv) (w : Spot) : Head :=
  let old := fun x : SV => (h.pin x.tm).isNone && inT h.atoms h.ver x.tm
  let e := h.pt.env.foldl (fun (s : VEnv × Pinned) e => match env.lookup e.1 with
    | some a => if a.1 = e.2.1 then
        let r := h.each k.need (fun x y => old x && x.tm == y.tm) e.2.2 a.2 s.2
        ((e.1, (e.2.1, r.1)) :: s.1, r.2) else s
    | none => s) ([], [])
  let l := h.each k.need (fun x y => old x && sameS k.need x y) h.spot.locals w.locals e.2
  let s := h.each k.need (fun x y => old x && sameS k.need x y) h.spot.stack w.stack l.2
  { h with
    know := { h.know with facts := h.know.facts.filter (· ∈ k.facts), spans := h.know.spans.filter (· ∈ k.spans),
                          cells := h.know.cells.filter (· ∈ k.cells), atoms := h.atoms + s.2.length }
    pt := { h.pt with env := e.1.reverse }
    spot := { h.spot with locals := l.1, stack := s.1 } }

def scout (C : Ctx) : Nat → Know → Pt → Spot → Nat → Except Hint Nat
  | 0, _, _, _, _ => .error .stuck
  | n + 1, k, p, w, left =>
    if left = 0 || !slender (w.locals ++ w.stack) (p.env.map (·.2.2)) then .error .stuck else
    let left := left - 1
    match bulk C k w with
    | some y => scout C n y.1 p y.2 left
    | none => match inext C.P C.M C.f C.cuts k p with
    | .wrong => .ok left
    | .stop => match build C p with
      | none => match held C p with
        | none => match bigStep C p with
          | some p' => scout C n k p' w left
          | none => match bigLoad C k p with
          | some y => scout C n y.1 y.2 w left
          | none => if pending C p then match overV C k p w with
            | some y => scout C n y.1 y.2.1 y.2.2 left
            | none => match wnext C.body k w with
              | .to w' => scout C n k p w' left
              | .put w' i op v => scout C n (k.put i op v) p w' left
              | .ask t => (scout C n (k.learn t true) p w left).bind fun left => scout C n (k.learn t false) p w left
              | .stop => .error .stuck
          else .error .stuck
        | some x => match overM C k w x with
          | some y => scout C n y.1 y.2.1 y.2.2 left
          | none => match wnext C.body k w with
            | .to w' => scout C n k p w' left
            | .put w' i op v => scout C n (k.put i op v) p w' left
            | .ask t => (scout C n (k.learn t true) p w left).bind fun left => scout C n (k.learn t false) p w left
            | .stop => .error .stuck
      | some x => match overC C k w x with
        | some y => scout C n y.1 x.2.2.2 y.2 left
        | none => match wnext C.body k w with
          | .to w' => scout C n k p w' left
          | .put w' i op v => scout C n (k.put i op v) p w' left
          | .ask t => (scout C n (k.learn t true) p w left).bind fun left => scout C n (k.learn t false) p w left
          | .stop => .error .stuck
    | .to k' p' => scout C n k' p' w left
    | .ask t => (scout C n (k.learn t true) p w left).bind fun left => scout C n (k.learn t false) p w left
    | .eff e =>
      let told := match e, C.body.code[w.pc]? with
        | .trap _ _, some (.call h) => C.P.handler == some h
        | _, _ => false
      if told || fin C k w e || meet C k w e || finA C k w e then .ok left else match (over C k p w e).or (overB C k p w e) with
        | some x => scout C n x.1 x.2.1 x.2.2 left
        | none => match wnext C.body k w with
          | .to w' =>
            let at_ := match C.body.code[w'.pc]? with | some (.loop _) => true | _ => false
            match e with
            | .cut blk env => if at_ then match C.heads.findIdx? (·.pt.blk == blk) with
                | none => .error (.first (.new k blk env w'))
                | some i => match C.heads[i]? with
                  | some h => if h.spot.pc = w'.pc then .error (.wider i (h.widen k env w')) else scout C n k p w' left
                  | none => .error .stuck
              else scout C n k p w' left
            | _ => scout C n k p w' left
          | .put w' i op v => scout C n (k.put i op v) p w' left
          | .ask t => (scout C n (k.learn t true) p w left).bind fun left => scout C n (k.learn t false) p w left
          | .stop => .error .stuck

def budget : Nat := 20000

def survey (C : Ctx) (fuel : Nat) (s : Know × Pt × Spot) : Nat → List Head → List Head
  | 0, hs => hs
  | n + 1, hs =>
    let C := { C with heads := hs }
    let starts := s :: hs.map fun h => (h.know, h.pt, h.spot)
    let r := starts.foldl (fun (r : Except Hint Nat) x => r.bind fun left => scout C fuel x.1 x.2.1 x.2.2 left) (.ok budget)
    match r with
    | .ok _ | .error .stuck => hs
    | .error (.first h) => survey C fuel s n (hs ++ [h])
    | .error (.wider i h) => survey C fuel s n (hs.take i ++ [h])

def headsOf (P : Prog) (M : Ir.Module) (fuel : Nat) (f : FnId) : List Nat × List Head :=
  match (loops M f 400 0 [] ([], [])).2 with
  | [] => ([], [])
  | cuts => match M.head? f, M.block? f 0, P.fn f with
    | some h, some b, some wf => match P.mod.body? wf, P.mod.sig? wf, paramsS M.tab.types (1 + (preOf M.tab.types h.ret).length) h.params with
      | some body, some t, some as =>
        let C : Ctx := ⟨P, M, f, wf, t.results.length, body, cuts, []⟩
        match begin' C b (preOf M.tab.types h.ret) as with
        | some s => (cuts, survey C fuel s 40 [])
        | none => (cuts, [])
      | _, _, _ => (cuts, [])
    | _, _, _ => (cuts, [])

def accept (P : Prog) (M : Ir.Module) (fuel : Nat) (f : FnId) : Bool :=
  let r := headsOf P M fuel f
  acceptBy r.1 r.2 P M fuel f

theorem accept_ok {P : Prog} {M : Ir.Module} {W : World} {fuel : Nat} {f : FnId} (hL : Placed P W)
    (hP : 0 < P.lo) (h : accept P M fuel f = true) {l : Nat} (hl : 2 ≤ l) : GoalAt l P W M (callsV P M) f :=
  acceptBy_ok hL (quiet_all P) (above_all P M f) hL.mute hP h hl

end WasmLeaf.Path
