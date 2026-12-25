import IrElide.Sem
set_option autoImplicit false

namespace Ir.Elide

open Checked (W128 instSem evalO evalArgs ValOk tyInt inR BindOk)

def Agrees (M : Checked.Module) (fn : Checked.Fn) (I : Checked.Inst) (ys : List Checked.Val) : Act → Prop
  | .val (some x) _ => I.res.isSome ∧ (instSem M fn I ys = .val (absV x) ∨ instSem M fn I ys = .any)
  | .val none _ => I.res = none ∧ (instSem M fn I ys = .unit ∨ instSem M fn I ys = .any)
  | .trap _ | .wrong _ => True
  | .call _ _ _ | .ask _ _ => False

def keysOf (T : Types) (tys : List (Option Ty)) : List Key :=
  tys.map fun u => match u with | some u => T.key u | none => .int true .w64

section
variable {B : Tab} {F : Fixed} {M : Checked.Module} {bs : List Checked.Block} {e : Env} {σ : Checked.Env}

theorem calm_keys {tys : List (Option Ty)} (h : B.calm tys = true) : (keysOf B.B.types tys).any Key.opaque = false := by
  simp only [Tab.calm, List.all_eq_true] at h
  simp only [keysOf, List.any_map, List.any_eq_false, Function.comp_apply]
  intro t ht
  have := h t ht
  cases t with
  | none => simp [Key.opaque]
  | some t => simpa using this

theorem param_calm {op : Op} {t : Ty} {ks : List Key} (h1 : op.lanewise = false) (h2 : op ≠ .select) (h3 : op ≠ .cast .try)
    (h4 : (B.B.types.key t).opaque = false) (h5 : ks.any Key.opaque = false) : B.B.types.param op t ks = false := by
  unfold Types.param
  rw [h1, h4, h5, ite_eq_right h2]
  simp [h3]

theorem act_arith {m : Mem} {fill : Raw} {o : Arith} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}
    (h : B.B.types.param (.arith o) (ty.getD 0) (keysOf B.B.types tys) = false) :
    act F B.B m fill (.arith o) ty tys as =
      match o.run (B.B.types.key (ty.getD 0)).it (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt with
      | .ok z => .val (some ((B.B.types.key (ty.getD 0)).val z)) m
      | .trap k => .trap k := by
  unfold act
  dsimp only
  split
  · rename_i hp; exact absurd (h.symm.trans hp) (by decide)
  · cases Arith.run (B.B.types.key (ty.getD 0)).it o (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt <;> rfl

theorem act_total {m : Mem} {fill : Raw} {o : Total} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}
    (h : B.B.types.param (.total o) (ty.getD 0) (keysOf B.B.types tys) = false) :
    act F B.B m fill (.total o) ty tys as =
      .val (some (o.run B.B.types (ty.getD 0) ((tys.getD 0 none).getD 0) (as.getD 0 (.int 0)) (as.getD 1 (.int 0)))) m := by
  unfold act
  dsimp only
  split
  · rename_i hp; exact absurd (h.symm.trans hp) (by decide)
  · rfl

theorem act_cast {m : Mem} {fill : Raw} {c : Cast} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}
    (h : B.B.types.param (.cast c) (ty.getD 0) (keysOf B.B.types tys) = false) :
    act F B.B m fill (.cast c) ty tys as = .val (some (c.run B.B.types (ty.getD 0) (as.getD 0 (.int 0)))) m := by
  unfold act
  dsimp only
  split
  · rename_i hp; exact absurd (h.symm.trans hp) (by decide)
  · rfl

theorem act_plain_len {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} :
    act F B.B m fill .sliceLen ty tys as = match as.getD 0 (.int 0) with
      | .fat _ n => .val (some (.int n.toNat)) m
      | _ => .wrong .stuck := rfl

theorem act_make {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} :
    act F B.B m fill .sliceMake ty tys as =
      .val (some (.fat (as.getD 0 (.int 0)).word (as.getD 1 (.int 0)).word)) m := rfl

theorem act_check {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} :
    act F B.B m fill .checkBounds ty tys as =
      if (as.getD 0 (.int 0)).toInt < (as.getD 1 (.int 0)).toInt then .val none m else .trap .bounds := rfl

theorem evalArgs_pair {fn : Checked.Fn} {a b : Checked.Opnd} {x y : Checked.Val} (h1 : evalO fn σ a = some x)
    (h2 : evalO fn σ b = some y) : evalArgs fn σ [a, b] = some [x, y] := by
  simp [evalArgs, List.mapM_cons, h1, h2]

theorem evalArgs_single {fn : Checked.Fn} {a : Checked.Opnd} {x : Checked.Val} (h1 : evalO fn σ a = some x) :
    evalArgs fn σ [a] = some [x] := by
  simp [evalArgs, List.mapM_cons, h1]

structure Two (B : Tab) (F : Fixed) (M : Checked.Module) (fn : Checked.Fn) (e : Env) (σ : Checked.Env) (c : Nat → Bool)
    (a b : Opnd) (as : List Checked.Opnd) (x y : Int) : Prop where
  left : opnd F B.B e a = .int x
  right : opnd F B.B e b = .int y
  args : evalArgs fn σ as = some [.int x, .int y]
  inl : ∃ k sb, c k = true ∧ tyInt M k = some sb ∧ inR sb x
  inr : ∃ k sb, c k = true ∧ tyInt M k = some sb ∧ inR sb y

theorem two_ok (hM : M.types = rows) (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {o op : Checked.Op} {c : Nat → Bool}
    {a b : Opnd} {as : List Checked.Opnd} (h : B.two o c a b = some (op, as)) (ha : ∀ v ∈ a.uses, (e[v]?).isSome)
    (hb : ∀ v ∈ b.uses, (e[v]?).isSome) : op = o ∧ ∃ x y, Two B F M (B.fn bs) e σ c a b as x y := by
  unfold Tab.two at h
  split at h
  · rename_i a' b' h1 h2
    cases h
    obtain ⟨x, k, sb, x1, x2, _, x3, x4, x5⟩ := intOpnd_ok (F := F) hM hl ht h1 ha
    obtain ⟨y, l, sc, y1, y2, _, y3, y4, y5⟩ := intOpnd_ok (F := F) hM hl ht h2 hb
    exact ⟨rfl, x, y, x1, y1, evalArgs_pair x2 y2, ⟨k, sb, x3, x4, x5⟩, ⟨l, sc, y3, y4, y5⟩⟩
  · cases h

theorem ofInt_word {s : Bool} {w : IntW} {z : Int} (h : inR (s, w.bits) z) (hz : 0 ≤ z) : (BitVec.ofInt 64 z).toNat = z.toNat := by
  have h2 := h.2
  have : z < 2 ^ 64 := by
    simp only [W128.hiZ] at h2
    cases s <;> cases w <;> simp [IntW.bits] at h2 ⊢ <;> omega
  rw [BitVec.toNat_ofInt]
  omega

theorem Two.same {fn : Checked.Fn} {t : Ty} {a b : Opnd} {as : List Checked.Opnd} {x y : Int} (hM : M.types = rows)
    (k : Two B F M fn e σ (fun c => c == cls B.B.types t) a b as x y) {s : Bool} {w : IntW} (ht : B.B.types.key t = .int s w) :
    inR (s, w.bits) x ∧ inR (s, w.bits) y := by
  obtain ⟨k1, sb, h1, h2, h3⟩ := k.inl
  obtain ⟨k2, sc, h4, h5, h6⟩ := k.inr
  rw [beq_iff_eq] at h1 h4
  rw [h1, cls_int hM ht] at h2
  rw [h4, cls_int hM ht] at h5
  cases h2; cases h5
  exact ⟨h3, h6⟩

theorem mapM_get {α β : Type} {g : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM g = some ys →
    ys.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, ys[i]? = some b ∧ g a = some b
  | [], ys, h => by simp at h; subst h; simp
  | a :: l, ys, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, h1, bs, h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := mapM_get h2
    refine ⟨by simp [h3], fun i x hx => ?_⟩
    cases i with
    | zero => simp at hx; subst hx; exact ⟨b, rfl, h1⟩
    | succ i => exact h4 i x (by simpa using hx)

theorem evalArgs_through {α : Type} {fn : Checked.Fn} {g : α → Option Checked.Opnd} {P : α → Checked.Val → Prop} : ∀ {l : List α} {os : List Checked.Opnd},
    l.mapM g = some os → (∀ a ∈ l, ∀ c, g a = some c → ∃ x, evalO fn σ c = some x ∧ P a x) →
    ∃ ys, evalArgs fn σ os = some ys ∧ ys.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ x, ys[i]? = some x ∧ P a x
  | [], os, h, _ => by simp at h; subst h; exact ⟨[], rfl, rfl, by simp⟩
  | a :: l, os, h, k => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c, h1, cs, h2, rfl⟩ := h
    obtain ⟨x, h3, h4⟩ := k a (by simp) c h1
    obtain ⟨ys, h5, h6, h7⟩ := evalArgs_through h2 fun a ha => k a (List.mem_cons_of_mem _ ha)
    refine ⟨x :: ys, ?_, by simp [h6], fun i b hb => ?_⟩
    · unfold evalArgs at h5 ⊢; simp [List.mapM_cons, h3, h5]
    · cases i with
      | zero => simp at hb; subst hb; exact ⟨x, rfl, h4⟩
      | succ i => exact h7 i b (by simpa using hb)

theorem callArg_ok (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {s : Vow} {p : Opnd × Nat} {c : Checked.Opnd}
    (h : B.callArg s p = some c) (hb : ∀ v ∈ p.1.uses, (e[v]?).isSome) :
    ∃ x, evalO (B.fn bs) σ c = some x ∧ (s.wants p.2 = true → x = absV (opnd F B.B e p.1)) := by
  obtain ⟨o, k⟩ := p
  unfold Tab.callArg at h
  dsimp only at h
  split at h
  · split at h
    · rename_i v
      cases h
      obtain ⟨x, h1, h2, _⟩ := name_ok hl ht (hb v (by simp [Opnd.uses]))
      exact ⟨_, h2, fun _ => by rw [← h1]; rfl⟩
    · rename_i z t
      split at h
      · rename_i hc
        obtain ⟨n, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨w, i, h2⟩ := cls_lt hc
        exact ⟨_, constAt_ok h1, fun _ => by simp only [opnd, h2, Key.val, absV]⟩
      · cases h
    · cases h; exact ⟨_, rfl, fun _ => rfl⟩
    · cases h
  · rename_i hw
    cases h; exact ⟨_, rfl, fun h => absurd h hw⟩

structure Rung (B : Tab) (F : Fixed) (e : Env) (q : FnId) (as : List Opnd) (n : Nat) (s : Vow) (ys : List Checked.Val) : Prop where
  row : ∃ j, n = j + 1 ∧ B.vows[j]? = some s
  fn : s.fn = q
  gets : s.gets = none
  bools : ∀ k ∈ s.ks, ∃ v, as[k]? = some (.val v) ∧ B.of v = 8
  args : ∀ k, s.wants k = true → ys[k]? = ((as.map (opnd F B.B e))[k]?).map absV

theorem callOf_ok (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {q : FnId} {as : List Opnd} {op : Checked.Op} {os : List Checked.Opnd}
    (h : B.callOf q as = some (op, os)) (hb : ∀ o ∈ as, ∀ v ∈ o.uses, (e[v]?).isSome) :
    ∃ n os' s ys, op = .call ∧ os = .func n :: os' ∧ evalArgs (B.fn bs) σ os' = some ys ∧ Rung B F e q as n s ys := by
  unfold Tab.callOf at h
  split at h
  · cases h
  rename_i j hj
  obtain ⟨hj1, hj2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  dsimp only at h
  have hs : B.vows[j]? = some B.vows[j] := List.getElem?_eq_getElem hj1
  rw [hs] at h
  simp only [Option.getD_some] at h
  split at h
  case isFalse => cases h
  rename_i hall
  obtain ⟨os', h1, h2⟩ := Option.map_eq_some_iff.mp h
  cases h2
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hj2
  obtain ⟨ys, h3, h4, h5⟩ := evalArgs_through (σ := σ) (fn := B.fn bs) (P := fun p x => B.vows[j].wants p.2 = true → x = absV (opnd F B.B e p.1)) h1
    fun p hp c hc => callArg_ok hl ht hc (hb _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)))
  refine ⟨j + 1, os', B.vows[j], ys, rfl, rfl, h3, ⟨⟨j, rfl, hs⟩, hj2.1, hj2.2, fun k hk => ?_, fun k hk => ?_⟩⟩
  · have := List.all_eq_true.mp hall k hk
    split at this
    · rename_i v hv; exact ⟨v, hv, eq_of_beq this⟩
    · cases this
  · cases ho : as[k]? with
    | none =>
      have : ys[k]? = none := by
        rw [List.getElem?_eq_none_iff, h4, List.length_zipIdx]; exact List.getElem?_eq_none_iff.mp ho
      rw [this, List.getElem?_map, ho]; rfl
    | some o =>
      obtain ⟨x, h6, h7⟩ := h5 k (o, k) (by rw [List.getElem?_zipIdx, ho]; simp)
      rw [h6, h7 hk, List.getElem?_map, ho]; rfl

theorem model_call_op {i : Inst} {as : List Checked.Opnd} (h : B.model i = some (.call, as)) :
    (∃ q, i.op = .call q ∧ Inst.fresh i = true ∧ B.calling q i.args = some (.call, as)) ∨
      ∃ a, i.op = .load ∧ i.args = [.val a] ∧ i.res.isSome = true ∧ B.loading i.ty a = some (.call, as) := by
  unfold Tab.model at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i q e
    split at h
    · rename_i hf; exact .inl ⟨q, e, hf, h⟩
    · cases h
  · rename_i a e1 e2
    split at h
    · rename_i hr; exact .inr ⟨a, e1, e2, hr, h⟩
    · cases h
  all_goals
    exfalso
    revert h
    try simp only [Tab.two]
    repeat' split
    all_goals simp

theorem calling_op {q : FnId} {as : List Opnd} {op : Checked.Op} {os : List Checked.Opnd} (h : B.calling q as = some (op, os)) : op = .call := by
  unfold Tab.calling at h
  split at h
  · cases h; rfl
  · unfold Tab.callOf at h
    split at h
    · cases h
    · dsimp only at h
      split at h
      · obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h; cases h; rfl
      · cases h

theorem loading_op {t : Option Ty} {a : Vid} {op : Checked.Op} {os : List Checked.Opnd} (h : B.loading t a = some (op, os)) : op = .call := by
  unfold Tab.loading at h
  split at h
  · split at h <;> cases h; rfl
  · cases h

theorem model_sem (hM : M.types = rows) (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {i : Inst} {op : Checked.Op}
    {as : List Checked.Opnd} (h : B.model i = some (op, as)) (hop : op ≠ .call) (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (e[v]?).isSome)
    (hr : ∀ r, i.res = some r → (B.fn bs).valTy[r]? = some (cls B.B.types (i.ty.getD 0))) :
    ∃ ys, evalArgs (B.fn bs) σ as = some ys ∧
      ∀ m fill, Agrees M (B.fn bs) ⟨op, as, i.res, none⟩ ys (act F B.B m fill i.op i.ty i.tys (i.args.map (opnd F B.B e))) := by
  obtain ⟨res, iop, ty, args, tys, site⟩ := i
  dsimp only at h hb hr ⊢
  unfold Tab.model at h
  dsimp only at h
  have rt : ∀ (I : Checked.Inst) r, I.res = some r → res = some r → Checked.resInt M (B.fn bs) I = tyInt M (cls B.B.types (ty.getD 0)) := by
    intro I r h1 h2
    simp only [Checked.resInt, Checked.resTy, h1, Option.bind_some, hr r h2]
  split at h
  · cases h
  rename_i hcalm
  have hks := calm_keys (by simpa using hcalm)
  split at h
  · split at h
    · exact absurd (calling_op h) hop
    · cases h
  · split at h
    · exact absurd (loading_op h) hop
    · cases h
  · rename_i a b
    split at h
    · rename_i hres
      obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
      refine ⟨_, k.args, fun m fill => ?_⟩
      rw [act_check]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt]
      split
      · refine ⟨by simpa using hres, ?_⟩
        rw [Checked.instSem_checkBounds rfl]
        split
        · exact .inl rfl
        · rw [ite_eq_right (by omega)]; exact .inr rfl
      · trivial
    · cases h
  · rename_i s
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨x, h1, h2, h3⟩ := name_ok hl ht (hb (.val s) (by simp) s (by simp [Opnd.uses]))
      rw [hc.2] at h3
      obtain ⟨n, h4⟩ := ValOk.slice hM h3
      obtain ⟨a, k, rfl, h5⟩ := absV_slice h4
      refine ⟨[absV (.fat a k)], evalArgs_single h2, fun m fill => ?_⟩
      rw [act_plain_len]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, opnd, h1]
      exact ⟨hc.1, .inl rfl⟩
    · cases h
  · rename_i p n
    split at h
    · rename_i hc
      obtain ⟨n', h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨z, k, sb, x1, x2, x3, _, x4, x5⟩ := intOpnd_ok (F := F) hM hl ht h1 (hb n (by simp))
      refine ⟨[.other, .int z], evalArgs_pair rfl x2, fun m fill => ?_⟩
      rw [act_make]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, x1]
      refine ⟨hc, ?_⟩
      by_cases hz : 0 ≤ z
      · rw [Checked.instSem_sliceMake rfl hz]
        obtain ⟨s, w, h3⟩ := lt8_int hM x3
        rw [h3] at x4; cases x4
        left
        simp only [absV, Val.word, Val.toInt, ofInt_word x5 hz]
      · right; simp [instSem, hz]
    · cases h
  · rename_i o a b
    split at h
    case isFalse => cases h
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨r, hres⟩ := Option.isSome_iff_exists.mp hc.1
    obtain ⟨s, w, hk⟩ := cls_lt hc.2
    have hi := cls_int hM hk
    have hp : B.B.types.param (.arith o) (ty.getD 0) (keysOf B.B.types tys) = false :=
      param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hks
    have hri : ∀ op as, Checked.resInt M (B.fn bs) ⟨op, as, res, none⟩ = some (s, w.bits) := fun op as => (rt _ r hres hres).trans hi
    cases o
    case add =>
      obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
      refine ⟨_, k.args, fun m fill => ?_⟩
      rw [act_arith hp, hk]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Arith.run, Key.it, IT.keep]
      split
      · rename_i z hz
        split at hz
        · rename_i hf
          cases hz
          exact ⟨hc.1, .inl (by rw [Checked.instSem_add rfl (hri _ _), ite_eq_left (fits_inR.mp hf)]; rfl)⟩
        · cases hz
      · trivial
    case sub =>
      obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
      refine ⟨_, k.args, fun m fill => ?_⟩
      rw [act_arith hp, hk]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Arith.run, Key.it, IT.keep]
      split
      · rename_i z hz
        split at hz
        · rename_i hf
          cases hz
          exact ⟨hc.1, .inl (by rw [Checked.instSem_sub rfl (hri _ _), ite_eq_left (fits_inR.mp hf)]; rfl)⟩
        · cases hz
      · trivial
    case rem =>
      obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
      refine ⟨_, k.args, fun m fill => ?_⟩
      rw [act_arith hp, hk]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Arith.run, Key.it]
      split
      · rename_i z hz
        split at hz
        · cases hz
        · rename_i hy
          split at hz
          · cases hz
            refine ⟨hc.1, ?_⟩
            simp only [instSem, hri, hy, ite_false]
            cases s
            · dsimp only
              split
              · rename_i hxy
                left
                simp only [Key.val, absV]
                rw [Int.tmod_eq_emod_of_nonneg hxy.1]
              · exact .inr rfl
            · exact .inr rfl
          · cases hz
      · trivial
    case shr =>
      obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
      refine ⟨_, k.args, fun m fill => ?_⟩
      rw [act_arith hp, hk]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Arith.run, Key.it, IT.amount]
      split
      · rename_i z hz
        split at hz
        · rename_i n hn
          split at hn
          · rename_i hr'
            cases hn
            cases hz
            refine ⟨hc.1, ?_⟩
            cases s
            · rw [Checked.instSem_shr rfl (hri _ _), ite_eq_left hr']
              split
              · exact .inl rfl
              · exact .inr rfl
            · right; simp only [instSem, hri]
          · cases hn
        · cases hz
      · trivial
    all_goals cases h
  · rename_i v
    split at h
    case isFalse => cases h
    rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨h0, h1⟩, h2⟩ := hc
    have hk := cls_eq8 h2
    obtain ⟨x, h3, h4, h5⟩ := name_ok hl ht (hb (.val v) (by simp) v (by simp [Opnd.uses]))
    rw [h1] at h5
    obtain ⟨b, h6⟩ := ValOk.bool hM h5
    refine ⟨[absV x], evalArgs_single h4, fun m fill => ?_⟩
    rw [act_total (param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hks)]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, opnd, h3, absV_bool h6, Total.run, hk]
    exact ⟨h0, .inl (by cases b <;> rfl)⟩
  · rename_i o a b
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨r, hres⟩ := Option.isSome_iff_exists.mp hc.1
      obtain ⟨s, w, hk⟩ := cls_lt hc.2
      have hi := cls_int hM hk
      have hp : B.B.types.param (.total o) (ty.getD 0) (keysOf B.B.types tys) = false :=
        param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hks
      have hri : ∀ op as, Checked.resInt M (B.fn bs) ⟨op, as, res, none⟩ = some (s, w.bits) := fun op as => (rt _ r hres hres).trans hi
      cases o
      case subSat =>
        obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
        refine ⟨_, k.args, fun m fill => ?_⟩
        rw [act_total hp]
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Total.run, Total.int, hk, Key.it]
        refine ⟨hc.1, .inl ?_⟩
        rw [Checked.instSem_subSat rfl (hri _ _), ite_eq_left (k.same hM hk)]
        simp only [Key.val, absV, Checked.clamp, IT.clamp, Int.min_comm (x - y)]
        rfl
      case and =>
        obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
        refine ⟨_, k.args, fun m fill => ?_⟩
        rw [act_total hp]
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Total.run, Total.int, hk, Key.it]
        refine ⟨hc.1, ?_⟩
        obtain ⟨hx, hy⟩ := k.same hM hk
        cases s
        · left
          have hx0 : 0 ≤ x := by have := hx.1; simpa [W128.loZ] using this
          have hy0 : 0 ≤ y := by have := hy.1; simpa [W128.loZ] using this
          rw [Checked.instSem_and rfl (hri _ _) hx0 hy0, and_wrap (fits_inR.mpr hx) (fits_inR.mpr hy)]
          rfl
        · right; simp only [instSem, hri]
      all_goals cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hk := cls_eq8 hc.2
      have hp : B.B.types.param (.total o) (ty.getD 0) (keysOf B.B.types tys) = false :=
        param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hks
      cases o
      case lt | le | gt | ge | eq | ne =>
        obtain ⟨rfl, x, y, k⟩ := two_ok (F := F) hM hl ht h (hb a (by simp)) (hb b (by simp))
        refine ⟨_, k.args, fun m fill => ?_⟩
        rw [act_total hp]
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt, Total.run, Total.int, hk, Val.same]
        refine ⟨hc.1, .inl ?_⟩
        simp only [instSem, Key.val, absV]
        congr 2 <;> first | (split <;> simp_all <;> omega) | rfl | (simp [bne, BEq.beq])
      all_goals cases h
    · cases h
  · rename_i c a
    split at h
    case isFalse => cases h
    rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨r, hres⟩ := Option.isSome_iff_exists.mp hc.1
    obtain ⟨s, w, hk⟩ := cls_lt hc.2
    have hi := cls_int hM hk
    have hri : ∀ op as, Checked.resInt M (B.fn bs) ⟨op, as, res, none⟩ = some (s, w.bits) := fun op as => (rt _ r hres hres).trans hi
    have cast : ∀ (op : Checked.Op) (a' : Checked.Opnd) (z : Int) (f : Int → Int), (op = .cast ∨ op = .castWrap ∨ op = .castSat) →
        ((IT.mk s w.bits).fits z = true → f z = z) →
        instSem M (B.fn bs) ⟨op, [a'], res, none⟩ [.int z] = .val (.int (f z)) ∨
          instSem M (B.fn bs) ⟨op, [a'], res, none⟩ [.int z] = .any := by
      intro op a' z f ho hf
      by_cases hz : inR (s, w.bits) z
      · left; rw [Checked.instSem_cast ho (hri _ _) hz, hf (fits_inR.mpr hz)]
      · right; rcases ho with rfl | rfl | rfl <;> simp [instSem, hri, hz]
    cases c
    case exact | wrap | sat =>
      obtain ⟨a', h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨z, k, sb, x1, x2, _⟩ := intOpnd_ok (F := F) hM hl ht h1 (hb a (by simp))
      refine ⟨_, evalArgs_single x2, fun m fill => ?_⟩
      rw [act_cast (param_calm rfl (by simp) (by simp) (by rw [hk]; rfl) hks)]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, x1, Cast.run, hk, Key.isInt, Key.it, Key.val, Val.toInt, ite_true]
      exact ⟨hc.1, cast _ _ z _ (by simp) (by first | exact wrap_fit | exact clamp_fit)⟩
    all_goals cases h
  · cases h

end

end Ir.Elide
