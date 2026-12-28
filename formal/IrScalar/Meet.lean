import IrArms.Seek
set_option autoImplicit false

namespace Ir.Scalar

open Seek

def mix (S T : Tab) : Nat → Mix → Tm → Tm → Mix × Tm
  | n, m, a, b =>
    if a.atom && a.same b && (match a with | .name _ => false | _ => true) then (m, a) else
    let key := mixKey a.key b.key
    match (m.seen.getD key []).find? fun p => p.1.same a && p.2.1.same b with
    | some p => (m, p.2.2)
    | none => match n with
      | 0 => m.add key a b (.name m.nodes.size)
      | n + 1 => match look S a, look T b with
        | .app op ty tys as, .app op' ty' tys' bs =>
          if op = op' && ty = ty' && tys = tys' && as.length = bs.length then
            let r := (as.zip bs).foldl (init := (m, [])) fun r p => let q := mix S T n r.1 p.1 p.2; (q.1, q.2 :: r.2)
            r.1.add key a b (.app op ty tys r.2.reverse)
          else m.add key a b (.name m.nodes.size)
        | .elem p i s, .elem q j s' =>
          if s = s' then
            let r := mix S T n m p q; let u := mix S T n r.1 i j; u.1.add key a b (.elem r.2 u.2 s)
          else m.add key a b (.name m.nodes.size)
        | .off p k, .off q k' =>
          if k = k' then let r := mix S T n m p q; r.1.add key a b (.off r.2 k) else m.add key a b (.name m.nodes.size)
        | _, _ => m.add key a b (.name m.nodes.size)

def facts (S T : Tab) (m : Mix) : Mix :=
  S.passed.foldl (init := m.seenFacts S T) fun m i _ => match S.nodes[i]? with
    | some t => if !m.first.contains i && t.kids.all (Seek.known m) then
        match T.look (t.sub fun j => m.first.getD j (.name j)) with
        | some j => if T.passed.contains j then
            let r := mix S T 2 m (.name i) (.name j)
            match r.2 with
            | .name k => if isFree r.1.nodes k then r.1 else { r.1 with passed := k :: r.1.passed }
            | _ => r.1
          else m
        | none => m
      else m
    | none => m

def mixEnv (S T : Tab) (depth : Nat) (m : Mix) (keep : Nat → Bool) (l : List (Nat × Tm)) (env : Std.TreeMap Nat Tm) :
    Mix × List (Nat × Tm) :=
  l.foldr (fun p r => if keep p.1 then match env[p.1]? with
      | some t => let q := mix S T depth r.1 p.2 t; (q.1, (p.1, q.2) :: r.2)
      | none => r
    else r) (m, [])

def mixSpot (S T : Tab) (depth : Nat) (sh : Std.TreeMap Nat Seek.Shape) (m : Mix) (s : Spot) (h : Half) : Mix × Spot :=
  let live := liveAt sh h
  let r := mixEnv S T depth m (fun v => live.elim true (·.contains v)) s.env h.env
  (r.1, { s with env := r.2 })

def join (depth : Nat) (shA shB : Std.TreeMap Nat Seek.Shape) (S : Tab) (d : Place) (x : Cfg) : Place :=
  let m : Mix := {}
  let o := mixSpot S x.tab depth shB m d.out x.out
  let t := mixSpot S x.tab depth shA o.1 d.top x.top
  let l := (d.low.zip x.low).foldr (fun p r => let q := mixSpot S x.tab depth shA r.1 p.1 p.2; (q.1, q.2 :: r.2)) (t.1, [])
  let u := mixEnv S x.tab depth l.1 (fun _ => true) d.slots x.slots
  let m := facts S x.tab u.1
  { nodes := m.nodes, passed := m.passed, truth := m.truth, top := t.2, low := l.2, out := o.2, slots := u.2, lays := d.lays }

end Ir.Scalar
