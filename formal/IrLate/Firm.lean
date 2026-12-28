import IrLate.Rules
set_option autoImplicit false

namespace Ir.Late

open Elide Checked

abbrev Old := Std.TreeMap Vid (Arith × Option Nat)

def firm (ρ : Old) (i : Ir.Inst) : Ir.Inst :=
  match i.res, i.op with
  | some r, .total t => match ρ[r]? with
    | some p => if loosen p.1 = some t then { i with op := .arith p.1, site := p.2 } else i
    | none => i
  | _, _ => i

theorem firm_spec (ρ : Old) (i : Ir.Inst) : firm ρ i = i ∨ ∃ r p t, i.res = some r ∧ ρ[r]? = some p ∧ i.op = .total t ∧ loosen p.1 = some t ∧
    firm ρ i = { i with op := .arith p.1, site := p.2 } := by
  unfold firm
  split
  · rename_i r t hr ho
    split
    · rename_i p hp
      split
      · rename_i hl; exact .inr ⟨r, p, t, hr, hp, ho, hl, rfl⟩
      · exact .inl rfl
    · exact .inl rfl
  · exact .inl rfl

def isCheck (i : Ir.Inst) : Bool := i.op == .checkBounds && i.res.isNone

structure Past where
  old : Old := ∅
  back : List (Bid × Nat × Ir.Inst) := []

def Past.none (p : Past) : Bool := p.old.isEmpty && p.back.isEmpty
def Past.held (p : Past) (i : Ir.Inst) : Bool := p.back.any fun q => decide (q.2.2 = i)
def Past.at (p : Past) (b n : Nat) : List Ir.Inst := (p.back.filter fun q => q.1 == b && q.2.1 == n && isCheck q.2.2).map (·.2.2)

def slotted (l : List Ir.Inst) : Bool := l.any (·.op == .slot)
def Past.put (p : Past) (b n : Nat) (l : List Ir.Inst) : List Ir.Inst :=
  match p.at b n with
  | [] => []
  | c :: cs => if slotted l then [] else c :: cs

def weave (p : Past) (b : Bid) : Nat → List Ir.Inst → List Ir.Inst
  | n, [] => p.put b n []
  | n, i :: l => p.put b n (i :: l) ++ firm p.old i :: weave p b (n + 1) l

inductive Woven (p : Past) : List Ir.Inst → List Ir.Inst → Prop
  | nil : Woven p [] []
  | keep {i : Ir.Inst} {l r : List Ir.Inst} : Woven p l r → Woven p (firm p.old i :: l) (i :: r)
  | extra {c : Ir.Inst} {l r : List Ir.Inst} : isCheck c = true → p.held c = true → slotted r = false → Woven p l r → Woven p (c :: l) r

theorem at_ok {p : Past} {b n : Nat} {c : Ir.Inst} (h : c ∈ p.at b n) : isCheck c = true ∧ p.held c = true := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_filter, Bool.and_eq_true] at hq
  exact ⟨hq.2.2, List.any_eq_true.mpr ⟨q, hq.1, by simp⟩⟩

theorem put_ok {p : Past} {b n : Nat} {l : List Ir.Inst} {c : Ir.Inst} (h : c ∈ p.put b n l) : isCheck c = true ∧ p.held c = true ∧ slotted l = false := by
  unfold Past.put at h
  split at h
  · cases h
  · rename_i d cs e
    split at h
    · cases h
    · rename_i k
      rw [← e] at h
      exact ⟨(at_ok h).1, (at_ok h).2, by simpa using k⟩

theorem Woven.more {p : Past} {l r : List Ir.Inst} (h : Woven p l r) : ∀ (cs : List Ir.Inst),
    (∀ c ∈ cs, isCheck c = true ∧ p.held c = true ∧ slotted r = false) → Woven p (cs ++ l) r
  | [], _ => h
  | c :: cs, k =>
    have c0 := k c (List.mem_cons_self ..)
    .extra c0.1 c0.2.1 c0.2.2 (h.more cs fun c hc => k c (List.mem_cons_of_mem _ hc))

theorem weave_woven (p : Past) (b : Bid) : ∀ (l : List Ir.Inst) (n : Nat), Woven p (weave p b n l) l
  | [], n => by
    have := Woven.more (p := p) .nil (p.put b n []) fun c hc => put_ok hc
    rw [List.append_nil] at this; exact this
  | i :: l, n => (Woven.keep (weave_woven p b l (n + 1))).more _ fun c hc => put_ok hc

def firmBlock (p : Past) (k : Bid) (b : Ir.Block) : Ir.Block := { b with insts := (weave p k 0 b.insts.toList).toArray }
def firmFn (p : Past) (x : Ir.Fn) : Ir.Fn := { x with body := x.body.map (·.mapIdx (firmBlock p)) }

def over (B : Ir.Module) (σ : FnId → Past) : Ir.Module := { B with fns := B.fns.mapIdx fun f x => x.map (firmFn (σ f)) }
def one (B : Ir.Module) (f : FnId) (ρ : Past) : Ir.Module := { B with fns := B.fns.modify f (·.map (firmFn ρ)) }

section
variable {A B M N : Ir.Module} {σ : FnId → Past} {ρ : Past}

theorem over_fn (f : FnId) : (over B σ).fn? f = (B.fn? f).map (firmFn (σ f)) := by
  unfold Module.fn? over
  simp only [Array.getElem?_mapIdx]
  cases B.fns[f]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem one_fn (f u : FnId) : (one B f ρ).fn? u = if f = u then (B.fn? u).map (firmFn ρ) else B.fn? u := by
  unfold Module.fn? one
  simp only [Array.getElem?_modify]
  split
  · cases B.fns[u]? with
    | none => rfl
    | some x => cases x <;> rfl
  · rfl

theorem over_body (f : FnId) : (over B σ).body? f = (B.body? f).map (·.mapIdx (firmBlock (σ f))) := by
  unfold Module.body?
  rw [over_fn]
  cases B.fn? f with
  | none => rfl
  | some x => rfl

theorem over_head (f : FnId) : (over B σ).head? f = B.head? f := by
  unfold Module.head?
  rw [over_fn, Option.map_map]; rfl

theorem over_block (f : FnId) (b : Bid) : (over B σ).block? f b = (B.block? f b).map (firmBlock (σ f) b) := by
  unfold Module.block?
  rw [over_body]
  cases B.body? f with
  | none => rfl
  | some x => simp only [Option.map_some, Option.bind_some, Array.getElem?_mapIdx]

structure Lag (B : Ir.Module) (σ : FnId → Past) (g h : Frame) : Prop where
  fn : h.fn = g.fn
  blk : h.blk = g.blk
  env : h.env = g.env
  slots : h.slots = g.slots
  rest : ∃ k, B.block? g.fn g.blk = some k ∧ (slotted (k.insts.toList.drop h.pos) = true → h.pos = g.pos) ∧
    Woven (σ g.fn) ((firmBlock (σ g.fn) g.blk k).insts.toList.drop g.pos) (k.insts.toList.drop h.pos)

theorem drop_code {M : Ir.Module} {g : Frame} {k : Ir.Block} (h : M.block? g.fn g.blk = some k) :
    M.code g = some (match k.insts.toList.drop g.pos with | i :: _ => .inl i | [] => .inr k.term) := by
  simp only [Module.code, h, Option.map_some]
  rw [← Array.getElem?_toList]
  cases e : k.insts.toList[g.pos]? with
  | none => rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp e)]
  | some i =>
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp e
    rw [List.drop_eq_getElem_cons hl]

theorem Lag.fresh {g h : Frame} {k : Ir.Block} (hk : B.block? g.fn g.blk = some k) (h1 : h.fn = g.fn) (h2 : h.blk = g.blk) (h3 : h.env = g.env)
    (h4 : h.slots = g.slots) (h5 : g.pos = 0) (h6 : h.pos = 0) : Lag B σ g h :=
  ⟨h1, h2, h3, h4, k, hk, fun _ => by rw [h5, h6], by rw [h5, h6]; exact weave_woven (σ g.fn) g.blk k.insts.toList 0⟩

theorem drop_next {l : List Ir.Inst} {n : Nat} {i : Ir.Inst} {r : List Ir.Inst} (h : l.drop n = i :: r) : l.drop (n + 1) = r := by
  rw [← List.drop_drop, h]; rfl

theorem Lag.inst {g h : Frame} (L : Lag B σ g h) {a : Ir.Inst} (ha : (over B σ).code g = some (.inl a)) :
    (∃ b, B.code h = some (.inl b) ∧ firm (σ g.fn).old b = a ∧ (b.op = .slot → h.pos = g.pos) ∧ ∀ e, Lag B σ { g with pos := g.pos + 1, env := e } { h with pos := h.pos + 1, env := e }) ∨
      (isCheck a = true ∧ (σ g.fn).held a = true ∧ Lag B σ { g with pos := g.pos + 1 } h) := by
  obtain ⟨h1, h2, h3, h4, k, hk, even, w⟩ := L
  have cB := drop_code (g := h) (by rw [h1, h2]; exact hk)
  rw [drop_code (by rw [over_block, hk]; rfl)] at ha
  cases el : (firmBlock (σ g.fn) g.blk k).insts.toList.drop g.pos with
  | nil => rw [el] at ha; cases ha
  | cons c l =>
    rw [el] at ha w; cases ha
    generalize er : k.insts.toList.drop h.pos = r at w cB even
    cases w with
    | @keep i _ r' w =>
      refine .inl ⟨_, cB, rfl, fun hs => even (by simp [slotted, hs]), fun e => ⟨h1, h2, rfl, h4, k, hk, ?_, ?_⟩⟩
      · show slotted (List.drop (h.pos + 1) _) = true → h.pos + 1 = g.pos + 1
        rw [drop_next er]
        intro hs
        rw [even (by simp only [slotted, List.any_cons, Bool.or_eq_true]; exact .inr hs)]
      · show Woven _ (List.drop (g.pos + 1) _) (List.drop (h.pos + 1) _)
        rw [drop_next el, drop_next er]; exact w
    | extra c1 c2 c3 w =>
      refine .inr ⟨c1, c2, h1, h2, h3, h4, k, hk, ?_, ?_⟩
      · rw [er, c3]; intro hs; cases hs
      · show Woven _ (List.drop (g.pos + 1) _) (List.drop h.pos _)
        rw [drop_next el, er]; exact w

theorem Lag.term {g h : Frame} (L : Lag B σ g h) {e : Ir.Term} (he : (over B σ).code g = some (.inr e)) : B.code h = some (.inr e) := by
  obtain ⟨h1, h2, h3, h4, k, hk, even, w⟩ := L
  have cB := drop_code (g := h) (by rw [h1, h2]; exact hk)
  rw [drop_code (by rw [over_block, hk]; rfl)] at he
  cases el : (firmBlock (σ g.fn) g.blk k).insts.toList.drop g.pos with
  | cons c l => rw [el] at he; cases he
  | nil =>
    rw [el] at he w; cases he
    generalize k.insts.toList.drop h.pos = r at w cB
    cases w
    exact cB

theorem firm_lays (T : Types) (k : Bid) (b : Ir.Block) : slotLays T (firmBlock ρ k b) = slotLays T b := by
  unfold slotLays firmBlock
  have key : ∀ (l : List Ir.Inst) (n : Nat), ((weave ρ k n l).takeWhile (·.op == .slot)).map (fun i => T.lay (T.pointee (i.ty.getD 0))) =
      (l.takeWhile (·.op == .slot)).map (fun i => T.lay (T.pointee (i.ty.getD 0))) := by
    intro l
    induction l with
    | nil =>
      intro n
      simp only [weave]
      cases e : ρ.put k n [] with
      | nil => rfl
      | cons c cs =>
        have := (put_ok (p := ρ) (b := k) (n := n) (l := []) (c := c) (by rw [e]; exact List.mem_cons_self ..)).1
        simp only [isCheck, Bool.and_eq_true, beq_iff_eq] at this
        rw [List.takeWhile_cons, this.1]; rfl
    | cons i l ih =>
      intro n
      unfold weave
      by_cases hs : i.op = .slot
      · have same : firm ρ.old i = i := by
          rcases firm_spec ρ.old i with h | ⟨r, p, t, _, _, h1, _⟩
          · exact h
          · rw [hs] at h1; cases h1
        have none : ρ.put k n (i :: l) = [] := by
          unfold Past.put
          split
          · rfl
          · rw [ite_eq_left (by simp [slotted, hs])]
        rw [none, List.nil_append, same]
        simp only [List.takeWhile_cons, hs, beq_self_eq_true, ite_true, List.map_cons, ih]
      · have no : ((firm ρ.old i).op == .slot) = false := by
          rcases firm_spec ρ.old i with h | ⟨r, p, t, _, _, _, _, h2⟩
          · rw [h]; simpa using hs
          · rw [h2]; rfl
        have no' : (i.op == .slot) = false := by simpa using hs
        rw [List.takeWhile_cons, no']
        cases e : ρ.put k n (i :: l) with
        | nil => simp only [List.nil_append, List.takeWhile_cons, no]; rfl
        | cons c cs =>
          have := (put_ok (p := ρ) (b := k) (n := n) (l := i :: l) (c := c) (by rw [e]; exact List.mem_cons_self ..)).1
          simp only [isCheck, Bool.and_eq_true, beq_iff_eq] at this
          rw [List.cons_append, List.takeWhile_cons, this.1]; rfl
  exact key b.insts.toList 0

structure Alike (M N : Ir.Module) (u : FnId) : Prop where
  parts : ∀ q, (M.fn? q).map (fun x => (x.head, x.claims)) = (N.fn? q).map fun x => (x.head, x.claims)
  body : M.body? u = N.body? u

theorem one_alike (f : FnId) : Alike (one B f (σ f)) (over B σ) f := by
  refine ⟨fun q => ?_, ?_⟩
  · rw [one_fn, over_fn]
    split
    · simp only [Option.map_map]; rfl
    · rw [Option.map_map]; rfl
  · unfold Module.body?
    rw [one_fn, over_fn, ite_eq_left rfl]

theorem Alike.head {u : FnId} (h : Alike M N u) (q : FnId) : M.head? q = N.head? q := by
  have := congrArg (Option.map (·.1)) (h.parts q)
  rw [Option.map_map, Option.map_map] at this
  exact this

theorem Alike.rows {u : FnId} (h : Alike M N u) (q : FnId) : rowsOf M q = rowsOf N q := by
  have := congrArg (Option.map (·.2)) (h.parts q)
  simp only [Option.map_map] at this
  have : (M.fn? q).map (·.claims) = (N.fn? q).map (·.claims) := this
  unfold rowsOf
  rw [this]

theorem Alike.origin {u : FnId} (h : Alike M N u) (q : FnId) : origin A M q = origin A N q := by
  have := h.head q
  unfold Module.head? at this
  unfold Elide.origin
  cases e1 : M.fn? q <;> cases e2 : N.fn? q <;> rw [e1, e2] at this <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at this
  simp only [Option.bind_some, this]

theorem swapped_alike {u : FnId} (h : Alike M N u) (to : Option FnId) (a b : Ir.Inst) : swapped A M to a b = swapped A N to a b := by
  unfold swapped
  split
  · rw [h.origin]
  · rfl

theorem agree_alike {u : FnId} (h : Alike M N u) (gone : Nat → Bool) (to : Nat → Option FnId) : ∀ (as bs : List Ir.Inst) (k q : Nat),
    agree A M gone to k q as bs = agree A N gone to k q as bs
  | [], [], _, _ => by unfold agree; rfl
  | [], _ :: _, _, _ => by unfold agree; rfl
  | a :: as, [], k, q => by unfold agree; simp only [agree_alike h gone to as]
  | a :: as, b :: bs, k, q => by unfold agree; simp only [agree_alike h gone to as, swapped_alike h]

theorem verify_alike {u : FnId} (h : Alike M N u) {loose : Bool} {c : Elide.Cert} (k : Elide.verify loose A M u u c = true) : Elide.verify loose A N u u c = true := by
  unfold Elide.verify sameBlock Module.sig at k ⊢
  simp only [h.body, h.rows, h.head, agree_alike h] at k ⊢
  exact k

theorem tight_alike {u : FnId} (h : Alike M N u) {gs : List Guard} (k : tight A M u gs = true) : tight A N u gs = true := by
  unfold tight at k ⊢
  rw [← h.rows]; exact k

end

end Ir.Late
