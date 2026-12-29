import A64Safe.ChkOnce
import A64Safe.Trim

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run A64Safe.Find

structure Got where
  cfg : Cfg
  P : List Nat
  open_ : List Nat
  tw : List (Nat × List Nat) := []
  ns : List Nat := []
  deriving Repr

def layOf (ws : List (List Width)) (plan : Plan) : Cfg :=
  { M := [], sk := [], term := false, ps := ws.zipIdx.map fun (w, h) => w ++ ((plan.cells.getD h []).map (·.2)), invs := [], cs := [], cells := plan.cells, room := plan.room }

def rows (ls : List Leap) : List Nat :=
  let all := (ls.flatMap fun j => j.av.filterMap fun a => match a.e.l with
    | some ⟨c, [(_, 1)]⟩ => if a.w == .x then (let c := c % 2 ^ 64; if min c (2 ^ 64 - c) ≤ 256 && c != 0 then some c else none) else none
    | _ => none).eraseDups
  let up := if all.contains 1 then all.filter (· != 1) else []
  let down := if all.contains (2 ^ 64 - 1) then (all.filter (· != 2 ^ 64 - 1)).map (2 ^ 64 - ·) else []
  let wide := (up ++ down).eraseDups.take 3 |>.map (2 ^ 64 + ·)
  let thin := (ls.flatMap fun j => j.av.filterMap fun a => match a.e.l with
    | some ⟨c, [(_, 1)]⟩ => if a.w == .w then (let c := c % 2 ^ 32; if c == 1 || c == 2 ^ 32 - 1 then some c else none) else none
    | _ => none).eraseDups
  let near := all.filter fun c => min c (2 ^ 64 - c) ≤ 64
  wide ++ (if thin.isEmpty then [] else [2 ^ 65 + 1]) ++ ((if thin.contains 1 then near else []) ++ (if thin.contains (2 ^ 32 - 1) then near.map (2 ^ 64 - ·) else [])).eraseDups.take 4 |>.map (fun u => if u < 2 ^ 64 then 2 ^ 65 + u else u) |>.cons (2 ^ 66)

def grainsC : Cnd → List Nat
  | .cmp _ .x (.shi .lsl _ k) (.lit 0) => powers .x (64 - k)
  | .cmp _ .w (.shi .lsl _ k) (.lit 0) => if k < 31 then powers .w (32 - k) else []
  | .not c => grainsC c
  | .and a b | .or a b => grainsC a ++ grainsC b
  | _ => []

def grainsQ : Q → List Nat
  | .ret _ | .jump _ _ => []
  | .ite c t f => grainsC c ++ grainsQ t ++ grainsQ f
  | .bind _ (.sel c _ _) k => grainsC c ++ grainsQ k
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => grainsQ k

def upTo (w : Width) (n : Nat) : Nat := ([2 ^ 20, 2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 54, 2 ^ 56, 2 ^ 63 - 1].find? fun k => n ≤ k && k < 2 ^ w.bits).getD (2 ^ w.bits - 1)

def downTo (w : Width) (n : Nat) : Nat := 2 ^ w.bits - 1 - upTo w (2 ^ w.bits - 1 - n)

def eased (soft : Bool) (c : Cfg) (js : List Leap) (f : Fact) : Option Fact :=
  let r := js.foldl (fun r j => r.bind fun (r : Rng) => match f.l.sub? f.w j.av with
    | none => none
    | some L => let b := bnd c.M j.A f.w L; some (min r.1 b.1, max r.2 b.2)) (some (f.lo, f.hi))
  match r with
  | none => none
  | some r =>
    let lo := if soft || r.1 == f.lo then r.1 else if r.1 == 0 then 0 else if 2 ^ (f.w.bits - 1) ≤ r.1 then downTo f.w r.1 else 1
    let hi := if soft || r.2 == f.hi then r.2 else upTo f.w r.2
    if lo == 0 && hi == 2 ^ f.w.bits - 1 then none else some { f with lo, hi }

def mend (dead : List Nat) (qs : List Q) : Nat → Cfg → Cfg
  | 0, c => c
  | f + 1, c =>
    let ls := c.ps.zipIdx.flatMap fun (ws, h) => if dead.contains h then [] else match c.invs[h]? with
      | some I => flow c h (A64Safe.open_ ws I) ws.length (body qs h)
      | none => []
    let invs := c.invs.zipIdx.map fun (I, h) => if h == 0 || dead.contains h then I else
      let js := ls.filter (·.to == h)
      let bs := I.bs.zipIdx.map fun (b, i) => js.foldl (fun b j => match j.av[i]? with
        | none => b
        | some a =>
          let r := match a.e.l with
            | some L => meet a.e.r (bnd c.M j.A a.w L)
            | none => a.e.r
          (min b.1 r.1, max b.2 r.2)) b
      { I with bs, fs := I.fs.filterMap (eased (decide (14 ≤ f)) c js), up := I.up.filter fun u => js.all fun j => upOk c.M j.A j.av u,
               z := js.foldl (fun z j => z &&& j.A.sure c.M) I.z }
    if invs == c.invs then c else mend dead qs f { c with invs }

def large (ws : List (List Width)) : Bool := ws.any (9 < ·.length)

def seekAt (pre : Ask) (cut : Nat) (ws : List (List Width)) (qs0 : List Q) (plan : Plan) : Option (Cfg × List Nat) := do
  let lay := layOf ws plan
  let up ← raiseFrom lay 0 qs0
  let ws := lay.ps
  let qs := (opened ws 0 up).map (fork cut)
  let ps := qs0.map Q.strip
  let own := !plan.cells.isEmpty
  let ks := ((ps.flatMap (if own then tests else lits)).flatMap fun n => [n - 1, n, n + 1]).eraseDups.take 60 ++ [2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 53, 2 ^ 54, 2 ^ 56, 2 ^ 63 - 1]
  let whole := ws.map fun w => some (⟨w.map full, [], 0, []⟩ : Find.Head)
  let wide := (ps.flatMap shifts).eraseDups.filter fun k => 1 ≤ k && k ≤ 6
  let first_ := leapsOf (cfgOf [] [] ws whole) qs whole
  let pace := (stepsOf first_ ++ (qs.flatMap grainsQ).eraseDups.take 3) ++ rows first_ ++ wide.flatMap (fun k => (2 ^ 64 + 2 ^ k) :: powers .x k)
  let M := pace.eraseDups ++ (2 ^ 64 - 1) :: (2 ^ 32 - 1) :: (if large ws then [] else strides (ps.flatMap lits))
  let first : Find.Head := ⟨(ws.headD []).zipIdx.map fun (w, i) => meet (full w) (pre.rs.getD i (full w)), pre.fs.map (fun f => (⟨f.w, f.l⟩, f.lo, f.hi)), 0, []⟩
  let start := ws.zipIdx.map fun (_, i) => if i == 0 then some first else none
  let os := ws.zipIdx.map fun (ps, i) =>
    let from_ (r : Width → Rng) := offs M ps.length (A64Safe.open_ ps ⟨ps.map r, [], 0, [], []⟩) ps.length (body qs i)
    (from_ full ++ from_ fun w => if w == .w then (2 ^ 20, 2 ^ 31) else full w).eraseDups.take 8
  let hs := settle os M [] ws qs ks (if own then 60 + 40 * ws.length else 90) 0 start own
  let c := cfgOf M [] ws hs
  let dead := hs.zipIdx.filterMap fun (h, i) => if h.isNone then some i else none
  let c := mend dead qs 18 { c with term := false }
  let left := (c.ps.zipIdx.flatMap fun (ws, h) => if dead.contains h then [] else match c.invs[h]? with
    | some I => gaps c (A64Safe.open_ ws I) ws.length (body qs h)
    | none => []).eraseDups
  let invs := c.invs.zipIdx.map fun (I, i) => if dead.contains i then { I with fs := [absurd_], bs := (ws.getD i []).map full } else I
  return ({ c with sk := left.filter fun x => numOf x < 3, term := false, invs := invs, cut := cut, cells := plan.cells, room := plan.room }, left.filter fun x => 3 ≤ numOf x)

def traps (l : List Nat) : List Nat := (l.filter fun x => numOf x == 3).map pcOf

def seekUp (pre : Ask) (ws : List (List Width)) (qs : List Q) (ns : List Nat) : Nat → List Nat → Option (Cfg × List Nat)
  | 0, _ => none
  | f + 1, blind =>
    let plan := planOf qs ns blind
    match seekAt pre 0 ws qs plan with
    | none => none
    | some (c, left) =>
      let lost := plan.room.filterMap fun r => if left.contains (code .args r.1) then some r.1 else none
      if lost.isEmpty then some (c, left) else seekUp pre ws qs ns f (if f ≤ 1 then plan.room.map Prod.fst else lost ++ blind)

def pickOf (a b : Option (Cfg × List Nat)) : Option (Cfg × List Nat) := match a, b with
  | none, b => b
  | a, none => a
  | some a, some b => if (traps b.2).length < (traps a.2).length then some b else some a

def slim (pre : Ask) (L : List Want) (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) : Cfg :=
  match ((qsFrom L P z c.base 0 bs).bind (raiseFrom c 0)).map (opened c.ps 0) with
  | none => c
  | some qs =>
    let d := Trim.fewer c (qs.map (split c))
    let d := { d with sk := (over_ d (qs.map (split c))).eraseDups }
    let e := { d with M := d.M ++ [0] }
    if clean e P z bs pre L then e else if clean d P z bs pre L then d else c
where
  over_ (c : Cfg) (qs : List Q) : List Nat := (List.range c.ps.length).flatMap fun h =>
    let ws := c.ps.getD h []
    match c.invs[h]? with
    | some I => (gaps c (A64Safe.open_ ws I) ws.length (body qs h)).filter fun x => numOf x < 3
    | none => []

def seek_ (pre : Ask) (L : List Want) (ws : List (List Width)) (z : Nat) (bs : List Blk) (all : List Nat) (fat : Bool := false) : Option Got := do
  let ns (h : Nat) := (ws.getD h []).length
  let qs ← qsFrom L all z ns 0 bs
  let one := seekAt pre 0 ws qs {}
  let good (x : Option (Cfg × List Nat)) := match x with | some x => (traps x.2).isEmpty | none => false
  let one := if good one || !(1 < ws.length || qs.any fixedLoad) then one else pickOf one (seekUp pre ws qs (ws.map List.length) (if large ws then 2 else 4) [])
  let plan : Plan := match one with | some x => ⟨x.1.cells, x.1.room⟩ | none => {}
  let n := min 5 ((qs.map sels).foldl max 0)
  let one := if n == 0 || good one || large ws then one else
    match (List.range (n + 1)).reverse.find? fun k => 1 ≤ k && qs.all fun q => leaves (fork k q) ≤ 64 with
    | none => one
    | some k => pickOf one (seekAt pre k ws qs plan)
  let (c, left) ← one
  let bad := traps left
  let P := all.filter (!bad.contains ·)
  if P.isEmpty then return ⟨c, [], all, [], []⟩
  if !clean c P z bs pre L then return ⟨c, [], all, [], []⟩
  return ⟨if fat then c else slim pre L c P z bs, P, all.filter bad.contains, [], []⟩

def goals : Prog → List Nat
  | .ret _ => []
  | .jump h _ => [h]
  | .ite _ t e => goals t ++ goals e
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => goals k

def rounds (js : List (List Nat)) : Nat → List Nat → List Nat × List Nat → Nat → List Nat × List Nat
  | 0, _, st, _ => st
  | f + 1, path, st, h =>
    if path.contains h then (st.1, h :: st.2)
    else if st.1.contains h then st
    else
      let q := (js.getD h []).foldl (rounds js f (h :: path)) st
      (h :: q.1, q.2)

structure Twin where
  of : Nat
  up : Nat
  js : List Nat := []

def kin (ts : List Twin) (g : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, i => match ts[i]? with
    | none => none
    | some t => if t.of == g then some i else if i == 0 then none else kin ts g f t.up

def grown (js : List (List Nat)) (loops : List Nat) (most : Nat) : Nat → Nat → List Twin → Option (List Twin)
  | 0, _, _ => none
  | f + 1, i, ts => match ts[i]? with
    | none => some ts
    | some t =>
      let r := (js.getD t.of []).foldl (fun (r : List Twin × List Nat) g =>
        match if loops.contains g then kin r.1 g (most + 1) i else none with
        | some j => (r.1, r.2 ++ [j])
        | none => (r.1 ++ [⟨g, i, []⟩], r.2 ++ [r.1.length])) (ts, [])
      if most < r.1.length then none else grown js loops most f (i + 1) (r.1.set i ⟨t.of, t.up, r.2⟩)

def twins (bs : List Blk) (most : Nat) : Option (List (Nat × List Nat)) :=
  let js := bs.map fun b => goals b.body
  let loops := (rounds js (bs.length + 1) [] ([], []) 0).2
  (grown js loops most (most + 1) 0 [⟨0, 0, []⟩]).bind fun ts =>
    let tw := ts.map fun t => (t.of, t.js)
    if tw.length ≤ bs.length || !copies tw bs then none else some tw

def seekC (pre : Ask) (L : List Want) (ws : List (List Width)) (z : Nat) (bs0 : List Blk) (all : List Nat) (fat : Bool := false) : Option Got :=
  let ns := ws.map List.length
  let bs := onces ns bs0
  let (ns, bs) := if fitting ns bs0 && bs != bs0 then (ns, bs) else ([], bs0)
  let one := (seek_ pre L ws z bs all fat).map fun g => { g with ns := ns }
  let left := match one with | some g => g.open_ | none => all
  if left.isEmpty then one else match twins bs 24 with
    | none => one
    | some tw => match seek_ pre L (tw.map fun t => ws.getD t.1 []) z (clone tw bs) all fat with
      | some g => if g.open_.length < left.length then some { g with tw := tw, ns := ns } else one
      | none => one

end A64Safe.Chk
