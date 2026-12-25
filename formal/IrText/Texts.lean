import IrText.Print
set_option autoImplicit false

namespace Ir.Read

def lineOf (b : ByteArray) (i : Nat) (k : Nat := 0) (n : Nat := 1) : Nat :=
  if h : k < b.size then if k < i then lineOf b i (k + 1) (if b[k] == 10 then n + 1 else n) else n else n
termination_by b.size - k

def differ (a b : ByteArray) (k : Nat := 0) : Nat :=
  if h : k < a.size then if at' a k == at' b k then differ a b (k + 1) else k else k
termination_by a.size - k

def why (t : Nat) (b : ByteArray) (i : Nat) (unsupported : Bool) (msg : String) : Why :=
  if unsupported then .unsupported s!"{msg} (text {t}, line {lineOf b i})" else .text (lineOf b i) s!"text {t}: {msg}"

def tops : Nat → List ByteArray → Except Why (List (ByteArray × Top))
  | _, [] => .ok []
  | t, b :: bs => match top b 0 with
    | .no i u m => .error (why t b i u m)
    | .ok a _ => match tops (t + 1) bs with
      | .ok as => .ok ((b, a) :: as)
      | .error e => .error e

def share : Nat → Pool → List (ByteArray × Top) → Except Why (Pool × List (ByteArray × Entry))
  | _, p, [] => .ok (p, [])
  | t, p, (b, a) :: ts => match p.add (t == 0) a with
    | .error m => .error (.text 1 s!"text {t}: {m}")
    | .ok (p, e) => match share (t + 1) p ts with
      | .ok (p, es) => .ok (p, (b, e) :: es)
      | .error e => .error e

structure Shared where
  tab : Tables
  words : Words
  base : Base
  size : Nat

def Shared.make (p : Pool) (target : String) (release : Bool) : Shared :=
  let (p, B) := p.base
  ⟨⟨target, release, ⟨p.keys, p.shapes, layouts p.keys p.shapes⟩, p.decls.toList, p.strs, p.sites, p.statics, p.main, p.init,
    p.cell⟩, Words.make, B, p.heads.size⟩

def body (c : Ctx) (L : Look) (b : ByteArray) (h : Head) (start : Nat) : R (Array Block) :=
  match c.blocks (b.size + 1) #[] #[] b start with
  | .no i u m => .no i u m
  | .ok (vs, bs) j => match Look.blocks { L with vals := vs } h.ret bs with
    | .ok bs => .ok bs j
    | .error m => .no (j - 2) false m

def func (t : Nat) (c : Ctx) (L : Look) (b : ByteArray) (h : Head) (claims : List Claim) (start : Nat) : Except Why Fn :=
  if h.hasBody then
    match body c L b h start with
    | .ok bs _ => .ok ⟨h, claims, some bs⟩
    | .no i u m => .error (why t b i u s!"{h.path}: {m}")
  else .ok ⟨h, claims, none⟩

def funcs (t : Nat) (c : Ctx) (L : Look) (b : ByteArray) (e : Entry) (k : Nat) (fns : Array (Option Fn)) : Except Why (Array (Option Fn)) :=
  if h : k < e.parts.size then
    match e.heads[k]?, e.numbers.fns[k]? with
    | some hd, some f => match func t c L b hd e.parts[k].1 e.parts[k].2 with
      | .ok g => funcs t c L b e (k + 1) (fns.setIfInBounds f (some g))
      | .error e => .error e
    | _, _ => .error (.text 1 s!"text {t}: a function without a head")
  else .ok fns
termination_by e.parts.size - k

def one (S : Shared) (t : Nat) (text : ByteArray) (e : Entry) : Except Why (Numbers × Module) :=
  let own := (e.heads.zip e.numbers.fns).foldl (fun m x => m.insert x.1.name x.2) ∅
  let c : Ctx := ⟨S.words, e.numbers.types.map some, e.numbers.strs, own, S.tab.sites.size, S.tab.statics.size⟩
  let params := (e.numbers.fns.zip e.heads).foldl (fun a x => a.setIfInBounds x.1 (x.2.params.map some))
    (.replicate S.size [])
  match funcs t c ⟨S.tab.types, S.base, params, #[]⟩ text e 0 (.replicate S.size none) with
  | .error w => .error w
  | .ok fns =>
    let M : Module := ⟨S.tab, e.level, fns⟩
    let b := print e.numbers M
    if fns.size = S.size ∧ b = text then match M.flaw with
      | none => .ok (e.numbers, M)
      | some x =>
        let at_ := ((e.numbers.fns.idxOf? x.fn).bind (e.parts[·]?)).elim 0 (·.2)
        .error (why t text (at_ - 1) false s!"{((M.head? x.fn).map (·.path)).getD "?"}, b{x.blk}, place {x.pos}: {x.what}")
    else .error (why t text (differ text b) false "the text does not print back")

def all (S : Shared) : Nat → List (ByteArray × Entry) → Except Why (List (Numbers × Module))
  | _, [] => .ok []
  | t, (b, e) :: es => match one S t b e with
    | .error w => .error w
    | .ok x => match all S (t + 1) es with
      | .ok xs => .ok (x :: xs)
      | .error w => .error w

def Level.rank : Level → Nat | .lowered => 0 | .checked => 1 | .opt => 2

def rises : List Level → Bool
  | a :: b :: ls => decide (Level.rank a ≤ Level.rank b) && rises (b :: ls)
  | _ => true

def numbered (ts : List ByteArray) : Except Why (List (Numbers × Module)) :=
  match tops 0 ts with
  | .error w => .error w
  | .ok [] => .ok []
  | .ok ((b, a) :: as) =>
    if as.all fun x => x.2.target == a.target && x.2.release == a.release then
      if rises (((b, a) :: as).map (·.2.level)) then
        match share 0 .empty ((b, a) :: as) with
        | .error w => .error w
        | .ok (p, es) => all (Shared.make p a.target a.release) 0 es
      else .error (.text 1 "a text of an earlier level after one of a later level")
    else .error (.text 1 "texts of two targets or modes")

def texts (ts : List ByteArray) : Except Why (List Module) :=
  match numbered ts with
  | .ok xs => .ok (xs.map (·.2))
  | .error w => .error w

end Ir.Read
