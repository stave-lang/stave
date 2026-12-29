import IrKit.Table
set_option autoImplicit false

namespace Ir

open Tab

structure Half where
  fn : FnId
  body : Array Block
  tys : Std.TreeMap Vid Ty
  blk : Bid := 0
  pos : Nat := 0
  env : Std.TreeMap Vid Tm := ∅
  pick : List Nat := []
  dest : Dest := .none

def typeMap (bs : Array Block) : Std.TreeMap Vid Ty :=
  (bs.toList.flatMap Block.defs).foldr (fun p m => m.insert p.1 p.2) ∅

theorem typeMap_get (bs : Array Block) (v : Vid) : (typeMap bs)[v]? = (bs.toList.flatMap Block.defs).lookup v := by
  unfold typeMap
  induction bs.toList.flatMap Block.defs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨x, t⟩ := p
    simp only [List.foldr_cons, Std.TreeMap.getElem?_insert, List.lookup_cons, ih]
    by_cases h : x = v
    · subst h; simp
    · have h1 : compare x v ≠ .eq := fun e => h (Nat.compare_eq_eq.mp e)
      have h2 : (v == x) = false := by simpa using fun e => h e.symm
      rw [ite_eq_right h1, h2]

structure HalfOk (F : Fixed) (T : Tables) (M : Module) (n : Nat) (φ : Nat → Val) (h : Half) (f : Frame) : Prop where
  fn : f.fn = h.fn
  blk : f.blk = h.blk
  pos : f.pos = h.pos
  body : M.body? h.fn = some h.body
  tys : h.tys = typeMap h.body
  env : ∀ (v : Vid) (t : Tm), h.env[v]? = some t → t.upto n = true ∧ f.env.val v = t.eval F T φ

variable {F : Fixed} {T : Tables} {M : Module} {tab : Tab} {φ ψ : Nat → Val} {h : Half} {f : Frame} {n k : Nat}

theorem HalfOk.mono (o : HalfOk F T M n φ h f) (a : Agree n φ ψ) (hk : n ≤ k) : HalfOk F T M k ψ h f :=
  { o with env := fun v t e => ⟨upto_mono hk t (o.env v t e).1, (o.env v t e).2.trans (Tm.eval_congr a t (o.env v t e).1)⟩ }

theorem HalfOk.bindTo (o : HalfOk F T M n φ h f) {v : Vid} {t : Tm} (h1 : t.upto n = true) (h2 : f.env.val v = t.eval F T φ) :
    HalfOk F T M n φ { h with env := h.env.insert v t } f := by
  refine ⟨o.fn, o.blk, o.pos, o.body, o.tys, fun u s e => ?_⟩
  simp only [Std.TreeMap.getElem?_insert] at e
  split at e
  · rename_i c; cases Nat.compare_eq_eq.mp c; cases e; exact ⟨h1, h2⟩
  · exact o.env u s e

theorem Env.val_insert (e : Env) (r v : Vid) (x : Val) : Env.val (e.insert r x) v = if r = v then x else e.val v := by
  simp only [Env.val, Std.TreeMap.getD_insert]
  by_cases h : r = v
  · subst h; simp
  · have : compare r v ≠ .eq := fun e => h (Nat.compare_eq_eq.mp e)
    rw [ite_eq_right this, ite_eq_right h]

theorem HalfOk.assign (o : HalfOk F T M n φ h f) {v : Vid} {t : Tm} {x : Val} (h1 : t.upto n = true) (h2 : t.eval F T φ = x)
    {b : Bid} {p : Nat} {f' : Frame} (e : f' = { f with blk := b, pos := p, env := f.env.insert v x }) :
    HalfOk F T M n φ { h with blk := b, pos := p, env := h.env.insert v t } f' := by
  subst e
  refine ⟨o.fn, rfl, rfl, o.body, o.tys, fun u s e => ?_⟩
  simp only [Std.TreeMap.getElem?_insert] at e
  rw [Env.val_insert]
  split at e
  · rename_i c; cases Nat.compare_eq_eq.mp c; cases e; rw [ite_eq_left rfl]; exact ⟨h1, h2.symm⟩
  · rename_i c
    rw [ite_eq_right fun e => c (Nat.compare_eq_eq.mpr e)]
    exact o.env u s e

theorem HalfOk.go (o : HalfOk F T M n φ h f) (b : Bid) (p : Nat) {f' : Frame} (e : f' = { f with blk := b, pos := p }) :
    HalfOk F T M n φ { h with blk := b, pos := p } f' := by
  subst e; exact ⟨o.fn, rfl, rfl, o.body, o.tys, o.env⟩

theorem HalfOk.block (o : HalfOk F T M n φ h f) (b : Bid) : M.block? f.fn b = h.body[b]? := by
  simp only [Module.block?, o.fn, o.body, Option.bind_some]

def Half.code (h : Half) : Option (Inst ⊕ Term) :=
  (h.body[h.blk]?).map fun b => match b.insts[h.pos]? with | some i => .inl i | none => .inr b.term

theorem HalfOk.code (o : HalfOk F T M n φ h f) : M.code f = h.code := by
  simp only [Module.code, Half.code, o.block, o.blk, o.pos]
  rfl

def Half.readVar (tab : Tab) (h : Half) (v : Vid) : Tab × Half × Tm :=
  match h.env[v]? with
  | some t => (tab, h, t)
  | none => (tab.free.1, { h with env := h.env.insert v tab.free.2 }, tab.free.2)

structure Took (F : Fixed) (T : Tables) (M : Module) (tab : Tab) (φ : Nat → Val) (h : Half) (f : Frame) (r : Tab × Half × Tm)
    (v : Val) (ψ : Nat → Val) : Prop where
  grown : Grown F T tab φ r.1 r.2.2 v ψ
  half : HalfOk F T M r.1.size ψ r.2.1 f
  same : r.2.1 = { h with env := r.2.1.env }

theorem readVar_spec (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) (v : Vid) :
    ∃ ψ, Took F T M tab φ h f (h.readVar tab v) (f.env.val v) ψ := by
  unfold Half.readVar
  split
  · rename_i t e
    exact ⟨φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, (o.env v t e).1, (o.env v t e).2.symm⟩, o, rfl⟩
  · obtain ⟨ψ, g⟩ := free_spec ht (f.env.val v)
    exact ⟨ψ, g, (o.mono g.agree g.size).bindTo g.upto g.eval.symm, rfl⟩

def litVal (T : Tables) (z : Int) : Option Ty → Val
  | some t => (T.types.key t).val z
  | none => .int z

def constTm (T : Tables) : Opnd → Tm
  | .int z t => (Tm.ofVal (litVal T z t)).getD (.cst (.int z t))
  | o => .cst o

theorem ofVal_atom {v : Val} {t : Tm} (h : Tm.ofVal v = some t) : t.atom = true ∧ ∀ n, t.upto n = true := by
  unfold Tm.ofVal at h; split at h <;> cases h <;> exact ⟨rfl, fun _ => rfl⟩

theorem constTm_spec (T : Tables) (o : Opnd) (ho : ∀ v, o ≠ .val v) (e : Env) :
    (constTm T o).eval F T φ = opnd F T e o ∧ ∀ n, (constTm T o).upto n = true := by
  unfold constTm
  split
  · rename_i z t
    have e1 : ∀ e, opnd F T e (.int z t) = litVal T z t := fun e => by cases t <;> rfl
    rw [e1]
    cases h : Tm.ofVal (litVal T z t) with
    | none => exact ⟨e1 ∅, fun _ => rfl⟩
    | some a => exact ⟨ofVal_eval h, (ofVal_atom h).2⟩
  · refine ⟨?_, fun _ => rfl⟩
    cases o <;> first | rfl | exact absurd rfl (ho _)

def Half.read (T : Tables) (tab : Tab) (h : Half) (o : Opnd) : Tab × Half × Tm :=
  match o with
  | .val v => h.readVar tab v
  | o => (tab, h, constTm T o)

theorem read_spec (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f) (a : Opnd) :
    ∃ ψ, Took F T M tab φ h f (h.read T tab a) (opnd F T f.env a) ψ := by
  unfold Half.read
  split
  · exact readVar_spec ht o _
  · rename_i hne
    obtain ⟨h1, h2⟩ := constTm_spec (F := F) (φ := φ) T a (fun v e => hne v e) f.env
    exact ⟨φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, h2 _, h1⟩, o, rfl⟩

def Half.reads (T : Tables) (tab : Tab) (h : Half) : List Opnd → Tab × Half × List Tm
  | [] => (tab, h, [])
  | a :: as => let r := h.read T tab a; let q := r.2.1.reads T r.1 as; (q.1, q.2.1, r.2.2 :: q.2.2)

structure Tooks (F : Fixed) (T : Tables) (M : Module) (tab : Tab) (φ : Nat → Val) (h : Half) (f : Frame)
    (r : Tab × Half × List Tm) (vs : List Val) (ψ : Nat → Val) : Prop where
  grown : Growns F T tab φ r.1 r.2.2 vs ψ
  half : HalfOk F T M r.1.size ψ r.2.1 f
  same : r.2.1 = { h with env := r.2.1.env }

theorem reads_spec : ∀ (as : List Opnd) {tab : Tab} {φ : Nat → Val} {h : Half}, Fit F T tab φ → HalfOk F T M tab.size φ h f →
    ∃ ψ, Tooks F T M tab φ h f (h.reads T tab as) (as.map (opnd F T f.env)) ψ
  | [], _, φ, _, ht, o => ⟨φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, rfl, rfl⟩, o, rfl⟩
  | a :: as, tab, φ, h, ht, o => by
    obtain ⟨ψ, g, o1, s1⟩ := read_spec ht o a
    obtain ⟨χ, g', o2, s2⟩ := reads_spec as g.fit o1
    refine ⟨χ, ⟨g'.fit, g.agree.trans g'.agree g.size, Nat.le_trans g.size g'.size, ?_, ?_⟩, o2, ?_⟩
    · simp only [Half.reads, Tm.uptos, Bool.and_eq_true]; exact ⟨upto_mono g'.size _ g.upto, g'.uptos⟩
    · simp only [Half.reads, Tm.evals, List.map_cons, g'.evals, ← Tm.eval_congr g'.agree _ g.upto, g.eval]
    · simp only [Half.reads]; rw [s2, s1]

def dry : Fixed where
  fnAddr _ := 0
  fnAt _ := none
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure _ _ _ _ := 0
  trap _ _ _ := none
  other _ _ _ _ := 0

def Half.typed (T : Tables) (h : Half) : List Opnd → List (Option Ty) → Bool
  | a :: as, some t :: ts => (match a with
      | .val v => h.tys[v]? == some t
      | .int z u => T.types.has T.types.depth t (opnd dry T ∅ (.int z u))
      | .float w b => T.types.has T.types.depth t (opnd dry T ∅ (.float w b))
      | .str _ => T.types.fat t
      | _ => false) && h.typed T as ts
  | _ :: as, none :: ts => h.typed T as ts
  | _, _ => true

theorem fat_ok {T : Types} {t : Ty} (h : T.fat t = true) (a n : Word) : T.ok t (.fat a n) := by
  unfold Types.ok Types.depth Types.has
  unfold Types.fat at h
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h ⊢ <;> first | (cases h; done) | exact h

theorem typed_spec (o : HalfOk F T M n φ h f) (hf : f.Fine M) (tab : M.tab = T) {vs : List Vid} (hv : ∀ v ∈ vs, (f.env[v]?).isSome) :
    ∀ {as : List Opnd} {ts : List (Option Ty)}, (∀ a ∈ as, ∀ v ∈ a.uses, v ∈ vs) → h.typed T as ts = true →
      Typed T ts (as.map (opnd F T f.env))
  | [], ts, _, _ => fun k t v _ hv => by simp at hv
  | a :: as, [], _, _ => fun k t v ht _ => by simp at ht
  | a :: as, some t :: ts, hu, ht => by
    simp only [Half.typed, Bool.and_eq_true] at ht
    have ih := typed_spec o hf tab hv (fun a ha => hu a (by simp [ha])) ht.2
    intro k u v h1 h2
    cases k with
    | succ k => exact ih k u v (by simpa using h1) (by simpa using h2)
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
      cases h1
      cases h2
      have h3 := ht.1
      split at h3
      · rename_i x
        have hb := hv x (hu (.val x) (by simp) x (by simp [Opnd.uses]))
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hb
        have : opnd F T f.env (.val x) = y := by
          simp only [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_some]
        rw [this, ← tab]
        refine hf.typed x y t hy ?_
        rw [beq_iff_eq, o.tys, typeMap_get] at h3
        simp only [Module.tyOf, o.fn, o.body, Option.bind_some, h3]
      · exact h3
      · exact h3
      · exact fat_ok h3 _ _
      · cases h3
  | a :: as, none :: ts, hu, ht => by
    simp only [Half.typed] at ht
    have ih := typed_spec o hf tab hv (fun a ha => hu a (by simp [ha])) ht
    intro k u v h1 h2
    cases k with
    | succ k => exact ih k u v (by simpa using h1) (by simpa using h2)
    | zero => simp at h1

theorem typed_inst (o : HalfOk F T M n φ h f) (hf : f.Fine M) (tab : M.tab = T) {i : Inst} (hc : h.code = some (.inl i))
    (ht : h.typed T i.args i.tys = true) : Typed T i.tys (i.args.map (opnd F T f.env)) := by
  have hb : ∃ b, M.block? f.fn f.blk = some b ∧ b.insts[f.pos]? = some i := by
    rw [← o.code] at hc
    simp only [Module.code, Option.map_eq_some_iff] at hc
    obtain ⟨b, h1, h2⟩ := hc
    refine ⟨b, h1, ?_⟩
    split at h2
    · rename_i e; cases h2; exact e
    · cases h2
  obtain ⟨b, h1, h2⟩ := hb
  have hu : b.usesAt f.pos = i.args.flatMap Opnd.uses := by simp only [Block.usesAt, h2]
  exact typed_spec o hf tab (vs := b.usesAt f.pos) (fun v hv => hf.bound b v h1 hv)
    (fun a ha v hv => by rw [hu]; exact List.mem_flatMap.mpr ⟨a, ha, hv⟩) ht

def Types.whole (T : Types) (t : Ty) : Option IT := match T.key t with | .int s w => some ⟨s, w.bits⟩ | _ => none

def Half.owner (T : Types) (h : Half) (m : Std.TreeMap Nat IT) (p : Vid × Tm) : Std.TreeMap Nat IT :=
  match p.2 with
  | .name j => match (h.tys[p.1]?).bind T.whole with | some u => m.insert j u | none => m
  | _ => m

def Half.owned (T : Types) (h : Half) : Thunk (Std.TreeMap Nat IT) := Thunk.mk fun _ => h.env.toList.foldl (h.owner T) ∅

def ownOf (m : Thunk (Std.TreeMap Nat IT)) (i : Nat) : Option IT := m.get[i]?

theorem own_entry (o : HalfOk F T M n φ h f) (hf : f.Fine M) (tab : M.tab = T) {v : Vid} {j : Nat} {t : IT} (h1 : (v, Tm.name j) ∈ h.env.toList)
    (h2 : (h.tys[v]?).bind T.types.whole = some t) : t.fits (φ j).toInt = true := by
  obtain ⟨u, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have h5 := (o.env v (.name j) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1)).2
  simp only [Tm.eval] at h5
  rw [← h5]
  unfold Types.whole at h4
  split at h4
  · rename_i s w k
    cases h4
    cases hx : f.env[v]? with
    | none =>
      rw [show f.env.val v = .int 0 by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_none]]
      cases s <;> cases w <;> rfl
    | some x =>
      rw [show f.env.val v = x by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_some]]
      have := hf.typed v x u hx (by simp only [Module.tyOf, o.fn, o.body, Option.bind_some, ← typeMap_get, ← o.tys, h3])
      rw [tab] at this
      obtain ⟨z, rfl, hz⟩ := ok_int this k
      exact hz
  · cases h4

theorem own_folds (o : HalfOk F T M n φ h f) (hf : f.Fine M) (tab : M.tab = T) : ∀ (l : List (Vid × Tm)) (m : Std.TreeMap Nat IT),
    (∀ p ∈ l, p ∈ h.env.toList) → Vouched φ (fun i => m[i]?) → Vouched φ (fun i => (l.foldl (h.owner T.types) m)[i]?)
  | [], _, _, hm => hm
  | p :: l, m, hl, hm => by
    refine own_folds o hf tab l _ (fun q hq => hl q (.tail _ hq)) ?_
    obtain ⟨v, a⟩ := p
    unfold Half.owner
    dsimp only
    split
    · rename_i j
      split
      · rename_i u hu
        intro i t e
        dsimp only at e
        rw [Std.TreeMap.getElem?_insert] at e
        split at e
        · rename_i c
          cases Nat.compare_eq_eq.mp c
          cases e
          exact own_entry o hf tab (hl _ (.head _)) hu
        · exact hm i t e
      · exact hm
    · exact hm

theorem own_spec (o : HalfOk F T M n φ h f) (hf : f.Fine M) (tab : M.tab = T) : Vouched φ (ownOf (h.owned T.types)) :=
  own_folds o hf tab _ _ (fun _ h => h) fun i t e => by simp at e

end Ir
