import A64Stave.Join

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog Calls ArgList Pre Returns Forever)
open Ir (IT Val Module Vid FnId World Inst Term Tables Opnd IntW)
open Ir.Code (Names Spec Post wpInsts wpTerm exactOp keyAt)

inductive Sty where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

namespace Sty

def signed : Sty → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def size : Sty → IntW
  | .i8 | .u8 => .w8
  | .i16 | .u16 => .w16
  | .i32 | .u32 => .w32
  | .i64 | .u64 => .w64

def key (t : Sty) : Ir.Key := .int t.signed t.size

def wd : Sty → Width
  | .i64 | .u64 => .x
  | _ => .w

def plain : Sty → Bool
  | .u32 | .u64 => true
  | _ => false

def out (t : Sty) {n : Nat} (r : BitVec n) : Val := .int (t.key.it.wrap (r.toNat : Int))

end Sty

inductive WT where
  | par (j : Nat)
  | arg (j : Nat)
  deriving Repr

abbrev WEnv := List (Vid × WT)

def WEnv.look : WEnv → Vid → Option WT
  | [], _ => none
  | (w, x) :: I, v => bif Nat.beq w v then some x else WEnv.look I v

def WEnv.bind : List (Vid × Ir.Ty) → Nat → WEnv → WEnv
  | [], _, I => I
  | p :: ps, j, I => WEnv.bind ps (j + 1) ((p.1, .par j) :: I)

def castsTo (B : Tables) (i : Inst) (k : Ir.Key) : Bool :=
  exactOp B i.op i.ty i.tys && decide (keyAt B i.ty = k)

def passes (I : WEnv) (ts : List Sty) : List Opnd → Nat → Bool
  | [], j => Nat.beq j ts.length
  | .val v :: os, j =>
    (match I.look v, ts[j]? with
      | some (.arg k), some _ => Nat.beq k j
      | some (.par k), some q => Nat.beq k j && q.plain
      | _, _ => false) && passes I ts os (j + 1)
  | _ :: _, _ => false

def wrapEnd (B : Tables) (t : Sty) (r : Vid) : List Inst → Term → Bool
  | [], .ret (some (.val v)) => t.plain && Nat.beq v r
  | [i], .ret (some (.val v)) =>
    match i.op, i.args, i.res with
    | .cast .wrap, [.val a], some q => castsTo B i t.key && (Nat.beq a r && Nat.beq v q)
    | _, _, _ => false
  | _, _ => false

def wrapGo (B : Tables) (ts : List Sty) (t : Sty) (g : FnId) (ret : Option Ir.Ty) (o : Term) : WEnv → List Inst → Bool
  | _, [] => false
  | I, i :: is =>
    match i.op, i.args, i.res with
    | .cast .wrap, [.val v], some r =>
      match I.look v with
      | some (.par j) =>
        match ts[j]? with
        | some q => castsTo B i (un q.wd).key && wrapGo B ts t g ret o ((r, .arg j) :: I) is
        | none => false
      | _ => false
    | .call h, as, some r => Nat.beq h g && (ret == i.ty && (passes I ts as 0 && wrapEnd B t r is o))
    | _, _, _ => false

def wrapOk (M : Module) (f g : FnId) (ts : List Sty) (t : Sty) : Bool :=
  match M.fn? f, M.block? f 0, M.fn? g with
  | some x, some b, some y =>
    decide (x.head.params.map M.tab.types.key = ts.map Sty.key) && (decide (x.head.ret.map M.tab.types.key = some t.key) &&
      (b.params.map (·.2) == x.head.params && (y.body.isSome && (paramsAre M.tab y.head.params (varsAt 0 (ts.map Sty.wd)) &&
        ((Ir.slotLays M.tab.types b).isEmpty && (Nat.beq b.params.length ts.length &&
          wrapGo M.tab ts t g y.head.ret b.term (WEnv.bind b.params 0 []) b.insts.toList))))))
  | _, _, _ => false

def HasSig (M : Module) (f : FnId) (ts : List Sty) (t : Sty) : Prop :=
  ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧ x.head.params.map M.tab.types.key = ts.map Sty.key ∧
    x.head.ret.map M.tab.types.key = some t.key ∧ b.params.map (·.2) = x.head.params

structure Read (t : Sty) (z : Int) (a : A64Run.Val) : Prop where
  wd : a.wd = t.wd
  val : encV a = .int ((un t.wd).key.it.wrap z)
  same : t.plain = true → encV a = .int z

def Reads : List Sty → List Int → List A64Run.Val → Prop
  | [], [], [] => True
  | t :: ts, z :: zs, a :: as => Read t z a ∧ Reads ts zs as
  | _, _, _ => False

theorem Reads.len : ∀ {ts : List Sty} {zs : List Int} {as : List A64Run.Val}, Reads ts zs as → zs.length = ts.length ∧ as.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := h.2.len
    simp [h1, h2]
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem Reads.wds : ∀ {ts : List Sty} {zs : List Int} {as : List A64Run.Val}, Reads ts zs as → as.map A64Run.Val.wd = ts.map Sty.wd
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [List.map_cons, h.1.wd, h.2.wds]
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem Reads.at : ∀ {ts : List Sty} {zs : List Int} {as : List A64Run.Val} (_ : Reads ts zs as) {j : Nat} {t : Sty}, ts[j]? = some t →
    ∃ z a, zs[j]? = some z ∧ as[j]? = some a ∧ Read t z a
  | [], [], [], _, _, _, hj => by simp at hj
  | _ :: _, z :: _, a :: _, h, 0, _, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact ⟨z, a, rfl, rfl, h.1⟩
  | _ :: _, _ :: _, _ :: _, h, j + 1, _, hj => h.2.at (j := j) (by simpa using hj)
  | [], [], _ :: _, h, _, _, _ => h.elim
  | [], _ :: _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _ => h.elim

def WT.Holds (zs : List Int) (as : List A64Run.Val) (v : Val) : WT → Prop
  | .par j => ∃ z, zs[j]? = some z ∧ v = .int z
  | .arg j => ∃ a, as[j]? = some a ∧ v = encV a

def WEnv.Ok (zs : List Int) (as : List A64Run.Val) (I : WEnv) (e : Names) : Prop :=
  ∀ v x, I.look v = some x → x.Holds zs as (e.val v)

theorem WEnv.Ok.put {zs : List Int} {as : List A64Run.Val} {I : WEnv} {e : Names} (h : I.Ok zs as e) {v : Vid} {x : WT} {y : Val}
    (hx : x.Holds zs as y) : WEnv.Ok zs as ((v, x) :: I) ((v, y) :: e) := by
  intro w q hq
  unfold WEnv.look at hq
  unfold Names.val
  cases hb : Nat.beq v w <;> rw [hb] at hq
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false hb)]
    exact h w q hq
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true hb)]
    cases hq
    exact hx

theorem WEnv.bind_ok {zs : List Int} {as : List A64Run.Val} : ∀ {ps : List (Vid × Ir.Ty)} {j : Nat} {I : WEnv} {e : Names}, I.Ok zs as e →
    j + ps.length = zs.length → (WEnv.bind ps j I).Ok zs as (Names.bind ps ((zs.drop j).map Val.int) e)
  | [], _, _, _, h, _ => by unfold WEnv.bind Names.bind; exact h
  | p :: ps, j, I, e, h, hl => by
    simp only [List.length_cons] at hl
    have hj : j < zs.length := by omega
    rw [List.drop_eq_getElem_cons hj, List.map_cons]
    unfold WEnv.bind Names.bind
    exact WEnv.bind_ok (h.put ⟨_, List.getElem?_eq_getElem hj, rfl⟩) (by omega)

theorem passes_ok {F : Ir.Fixed} {B : Tables} {ts : List Sty} {zs : List Int} {as : List A64Run.Val} (hr : Reads ts zs as) {I : WEnv} {e : Names}
    (hI : I.Ok zs as e) : ∀ {os : List Opnd} {j : Nat}, passes I ts os j = true → os.map (e.opnd F B) = (as.drop j).map encV
  | [], j, h => by
    have h := Nat.eq_of_beq_eq_true h
    rw [List.drop_eq_nil_of_le (by rw [hr.len.2, h]; exact Nat.le_refl _)]
    rfl
  | .val v :: os, j, h => by
    simp only [passes, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have key : ∃ a, as[j]? = some a ∧ e.val v = encV a := by
      split at h1
      · rename_i k q hv hq
        cases Nat.eq_of_beq_eq_true h1
        exact hI v _ hv
      · rename_i k q hv hq
        rw [Bool.and_eq_true] at h1
        cases Nat.eq_of_beq_eq_true h1.1
        obtain ⟨z, a, h3, h4, h5⟩ := hr.at hq
        obtain ⟨z', h6, h7⟩ := hI v _ hv
        cases h3.symm.trans h6
        exact ⟨a, h4, h7.trans (h5.same h1.2).symm⟩
      · cases h1
    obtain ⟨a, h3, h4⟩ := key
    obtain ⟨hj, h5⟩ := List.getElem?_eq_some_iff.1 h3
    rw [List.drop_eq_getElem_cons hj, h5, List.map_cons, List.map_cons, passes_ok hr hI h2]
    exact congrArg (· :: _) h4
  | .int _ _ :: _, _, h => by simp [passes] at h

theorem typed_cast_run {B : Tables} {i : Inst} {k : Ir.Key} (h : castsTo B i k = true) (hk : k.isInt = true) (hb : k ≠ .bool) {F : Ir.Fixed} {m : Ir.Mem}
    {fill : Ir.Raw} {v : Val} (ho : i.op = .cast .wrap) : Ir.act F B m fill i.op i.ty i.tys [v] = .val (some (.int (k.it.wrap v.toInt))) m := by
  unfold castsTo at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [ho] at h1 ⊢
  rw [Ir.Code.act_cast h1]
  unfold keyAt at h2
  unfold Ir.Cast.run
  dsimp only [List.getD_cons_zero]
  rw [h2]
  cases k <;> first | cases hk | skip
  · rfl
  · exact absurd rfl hb
  · rfl

section
variable {W : World} {M : Module} {d : Ir.Dest} {rest : List Ir.Frame} {A : Aim W M d rest} {f g : FnId} {m : Ir.Mem} {ts : List Sty} {t : Sty}
  {zs : List Int} {as : List A64Run.Val} {rw : Width}

theorem plain_out (hp : t.plain = true) (r : BitVec t.wd.bits) : U r = t.out r := by
  have := r.isLt
  unfold U Sty.out
  cases t <;> first | cases hp | skip
  · exact congrArg Val.int (ofInt_toNat r ▸ wrapU 32 (r.toNat : Int)).symm
  · exact congrArg Val.int (ofInt_toNat r ▸ wrapU 64 (r.toNat : Int)).symm

theorem wrapEnd_ok {r : BitVec t.wd.bits} (hQ : A.Q (some (t.out r)) m) {q : Vid} {e : Names} (he : e.val q = U r) {is : List Inst} {o : Term}
    (h : wrapEnd M.tab t q is o = true) : wpInsts W.toFixed M.tab A.Call (wpTerm W.toFixed M.tab (A.Go f) A.Q o) is e m := by
  unfold wrapEnd at h
  split at h
  · rw [Bool.and_eq_true] at h
    cases Nat.eq_of_beq_eq_true h.2
    show A.Q (some (e.val _)) m
    rw [he, plain_out h.1]
    exact hQ
  · rename_i i v
    split at h
    · rename_i a q' ho ha hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3⟩ := h
      cases Nat.eq_of_beq_eq_true h2
      cases Nat.eq_of_beq_eq_true h3
      refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
      rw [ha]
      show Ir.Code.wpAct _ m _ e i.res (Ir.act W.toFixed M.tab m fill i.op i.ty i.tys [e.val _])
      rw [typed_cast_run h1 (by cases t <;> rfl) (by cases t <;> nofun) ho, hs, he]
      show A.Q (some (Names.val ((v, _) :: e) v)) m
      unfold Names.val
      rw [ite_eq_left rfl]
      exact hQ
    · cases h
  · cases h

theorem wrapGo_ok {ret : Option Ir.Ty} (hr : Reads ts zs as) {y : Ir.Fn} (hy : M.fn? g = some y) (hb : y.body.isSome = true) (hret : y.head.ret = ret)
    (hp : paramsAre M.tab y.head.params (varsAt 0 (ts.map Sty.wd)) = true)
    (hc : (∃ r : BitVec t.wd.bits, Spec W M g (as.map encV) m (fun v n => v = some (U r) ∧ n = m) ∧ A.Q (some (t.out r)) m) ∨
      A.Lost g (as.map encV) m) {o : Term} :
    ∀ {is : List Inst} {I : WEnv} {e : Names}, I.Ok zs as e → wrapGo M.tab ts t g ret o I is = true →
      wpInsts W.toFixed M.tab A.Call (wpTerm W.toFixed M.tab (A.Go f) A.Q o) is e m
  | [], _, _, _, h => by cases h
  | i :: is, I, e, hI, h => by
    unfold wrapGo at h
    split at h
    · rename_i v r ho ha hs
      split at h
      · rename_i j hv
        split at h
        · rename_i q hq
          rw [Bool.and_eq_true] at h
          obtain ⟨z, a, h1, h2, h3⟩ := hr.at hq
          obtain ⟨z', h4, h5⟩ := hI v _ hv
          cases h1.symm.trans h4
          refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
          rw [ha]
          show Ir.Code.wpAct _ m _ e i.res (Ir.act W.toFixed M.tab m fill i.op i.ty i.tys [e.val v])
          rw [typed_cast_run h.1 (by cases q <;> rfl) (by cases q <;> nofun) ho, hs, h5]
          exact wrapGo_ok hr hy hb hret hp hc (hI.put (x := .arg j) ⟨a, h2, h3.val.symm⟩) h.2
        · cases h
      · cases h
    · rename_i q r ho hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      cases Nat.eq_of_beq_eq_true h1
      refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
      rw [passes_ok hr hI h3, List.drop_zero, ho]
      show A.Call i.ty _ (as.map encV) m _
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hb
      refine ⟨⟨y, bs, hy, hbs, ?_⟩, ?_⟩
      · unfold Ir.Head.fits
        rw [params_ok hp (by rw [varsAt_wd, hr.wds]), hret, h2]
        simp
      · rcases hc with ⟨x, h5, h6⟩ | h5
        · refine .inl (h5.mono ?_)
          rintro _ _ ⟨rfl, rfl⟩
          rw [hs]
          refine wrapEnd_ok h6 ?_ h4
          show Names.val ((r, U x) :: e) r = U x
          unfold Names.val
          exact ite_eq_left rfl
        · exact .inr h5
    · cases h

end

theorem hasSig_of {M : Module} {f g : FnId} {ts : List Sty} {t : Sty} (h : wrapOk M f g ts t = true) : HasSig M f ts t := by
  unfold wrapOk at h
  split at h
  · rename_i x b y hx hb hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨x, b, hx, hb, h.1, h.2.1, h.2.2.1⟩
  · cases h

theorem typed_ir {W : World} {M : Module} {f g : FnId} {ts : List Sty} {t : Sty} {zs : List Int} {as : List A64Run.Val}
    (h : wrapOk M f g ts t = true) (hr : Reads ts zs as) (m : Ir.Mem) :
    HasSig M f ts t ∧
    (∀ r : BitVec t.wd.bits, Spec W M g (as.map encV) m (fun v n => v = some (U r) ∧ n = m) →
      Spec W M f (zs.map Val.int) m fun v n => v = some (t.out r) ∧ n = m) ∧
    (Endless W M g (as.map encV) m → Endless W M f (zs.map Val.int) m) := by
  unfold wrapOk at h
  split at h
  · rename_i x b y hx hb hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have hlen := Nat.eq_of_beq_eq_true h7
    have hI : (WEnv.bind b.params 0 []).Ok zs as (Names.bind b.params (zs.map Val.int) []) :=
      WEnv.bind_ok (j := 0) (fun _ _ h => by cases h) (by rw [Nat.zero_add, hlen, hr.len.1])
    have he := enter_of (as := zs.map Val.int) (m := m) hb (List.isEmpty_iff.1 h6) (by rw [List.length_map, hlen, hr.len.1]; exact Nat.le_refl _)
    refine ⟨⟨x, b, hx, hb, h1, h2, h3⟩, fun r hs => ⟨he.1, he.2.1, fun c d fr n rest e => ?_⟩, fun hs => ⟨he.1, he.2.1, fun c d fr n rest e tr s hr' => ?_⟩⟩
    · obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
      refine (Aim.must W M d rest fun v k => v = some (t.out r) ∧ k = n).block hb ha (wrapGo_ok hr hy h4 rfl h5 (.inl ⟨r, hs, ?_⟩) hI h8)
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
      have hk : ∀ k, Keeps W M k ⟨fr :: rest, n⟩ := fun k =>
        ((Aim.keeps W M d rest k).block hb ha (wrapGo_ok hr hy h4 rfl h5 (.inr hs) hI h8)).pred
      have h9 := runs_of_keeps hr' hk
      exact ⟨h9.1, (h9.2 1).1, (h9.2 1).2.1⟩
  · cases h

theorem out_i8 (r : BitVec 32) : Sty.i8.out r = I (r.setWidth 8) := out_s 8 r (by decide)
where
  out_s (n : Nat) {k : Nat} (r : BitVec k) (hn : 0 < n) : Val.int ((IT.mk true n).wrap (r.toNat : Int)) = I (r.setWidth n) := by
    unfold I
    refine congrArg Val.int ?_
    unfold IT.wrap IT.rep
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    have h2 : ((r.toNat : Int) % ((2 ^ n : Nat) : Int)).toNat = r.toNat % 2 ^ n := by
      rw [← Int.natCast_emod, Int.toNat_natCast]
    simp only [true_and, h2]
    split <;> split <;> first | rfl | omega

theorem out_i16 (r : BitVec 32) : Sty.i16.out r = I (r.setWidth 16) := out_i8.out_s 16 r (by decide)
theorem out_i32 (r : BitVec 32) : Sty.i32.out r = I r := (out_i8.out_s 32 r (by decide)).trans (by rw [BitVec.setWidth_eq])
theorem out_i64 (r : BitVec 64) : Sty.i64.out r = I r := (out_i8.out_s 64 r (by decide)).trans (by rw [BitVec.setWidth_eq])
theorem out_u32 (r : BitVec 32) : Sty.u32.out r = U r := (plain_out (t := .u32) rfl r).symm
theorem out_u64 (r : BitVec 64) : Sty.u64.out r = U r := (plain_out (t := .u64) rfl r).symm
theorem out_u8 (r : BitVec 32) : Sty.u8.out r = U (r.setWidth 8) := by
  unfold Sty.out U
  exact congrArg Val.int ((wrapU 8 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]))
theorem out_u16 (r : BitVec 32) : Sty.u16.out r = U (r.setWidth 16) := by
  unfold Sty.out U
  exact congrArg Val.int ((wrapU 16 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]))

def Sty.core : (t : Sty) → BitVec t.size.bits → A64Run.Val
  | .i8, v => .w (BitVec.signExtend 32 v)
  | .i16, v => .w (BitVec.signExtend 32 v)
  | .i32, v => .w v
  | .i64, v => .x v
  | .u8, v => .w (BitVec.setWidth 32 v)
  | .u16, v => .w (BitVec.setWidth 32 v)
  | .u32, v => .w v
  | .u64, v => .x v

def Sty.num (t : Sty) (v : BitVec t.size.bits) : Int := if t.signed then v.toInt else (v.toNat : Int)

def Sty.val (t : Sty) (v : BitVec t.size.bits) : Val := .int (t.num v)

def Sty.res {n : Nat} (r : BitVec n) : Sty → Val
  | .i8 => I (r.setWidth 8)
  | .i16 => I (r.setWidth 16)
  | .i32 | .i64 => I r
  | .u8 => U (r.setWidth 8)
  | .u16 => U (r.setWidth 16)
  | .u32 | .u64 => U r

theorem out_res {t : Sty} {w : Width} (h : w = t.wd) (r : BitVec w.bits) : t.out r = Sty.res r t := by
  subst h
  cases t
  · exact out_i8 r
  · exact out_i16 r
  · exact out_i32 r
  · exact out_i64 r
  · exact out_u8 r
  · exact out_u16 r
  · exact out_u32 r
  · exact out_u64 r

theorem ofInt_sext {n k : Nat} (v : BitVec n) : BitVec.ofInt k v.toInt = v.signExtend k := rfl

theorem core_reads (t : Sty) (v : BitVec t.size.bits) : Read t (t.num v) (t.core v) := by
  have s32 {n : Nat} (v : BitVec n) : U (v.signExtend 32) = Val.int ((IT.mk false 32).wrap v.toInt) :=
    congrArg Val.int ((wrapU 32 _).trans (by rw [ofInt_sext])).symm
  have s64 {n : Nat} (v : BitVec n) : U (v.signExtend 64) = Val.int ((IT.mk false 64).wrap v.toInt) :=
    congrArg Val.int ((wrapU 64 _).trans (by rw [ofInt_sext])).symm
  have u32 {n : Nat} (v : BitVec n) : U (v.setWidth 32) = Val.int ((IT.mk false 32).wrap (v.toNat : Int)) :=
    congrArg Val.int ((wrapU 32 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat])).symm
  have u64 {n : Nat} (v : BitVec n) : U (v.setWidth 64) = Val.int ((IT.mk false 64).wrap (v.toNat : Int)) :=
    congrArg Val.int ((wrapU 64 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat])).symm
  cases t
  · exact ⟨rfl, s32 v, nofun⟩
  · exact ⟨rfl, s32 v, nofun⟩
  · exact ⟨rfl, (congrArg U (BitVec.signExtend_eq (x := v))).symm.trans (s32 v), nofun⟩
  · exact ⟨rfl, (congrArg U (BitVec.signExtend_eq (x := v))).symm.trans (s64 v), nofun⟩
  · exact ⟨rfl, u32 v, nofun⟩
  · exact ⟨rfl, u32 v, nofun⟩
  · exact ⟨rfl, (congrArg U (BitVec.setWidth_eq v)).symm.trans (u32 v), fun _ => rfl⟩
  · exact ⟨rfl, (congrArg U (BitVec.setWidth_eq v)).symm.trans (u64 v), fun _ => rfl⟩

abbrev TArg := (t : Sty) × BitVec t.size.bits

abbrev TArg.mk (t : Sty) (v : BitVec t.size.bits) : TArg := ⟨t, v⟩

def TArg.core (a : TArg) : A64Run.Val := a.1.core a.2
def TArg.val (a : TArg) : Val := a.1.val a.2

theorem args_read : ∀ vs : List TArg, Reads (vs.map Sigma.fst) (vs.map fun a => a.1.num a.2) (vs.map TArg.core)
  | [] => trivial
  | a :: vs => ⟨core_reads a.1 a.2, args_read vs⟩

section
variable {W : World} {M : Module} {f g : FnId} {u : A64Run.Fn} {ps : List Prog} {C : Calls} {img : A64Run.Mem} {entry : BitVec 64}
  {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} {s : A64.State} {t : Sty}

theorem entry_of (h : Same W M g u ps C img entry den) (f : FnId) (t : Sty) (vs : List TArg)
    (hk : wrapOk M f g (vs.map Sigma.fst) t = true) (hr : u.sig.ret = t.wd) (hp : Pre img entry u.sig.depth s)
    (hw : (vs.map TArg.core).map A64Run.Val.wd = u.sig.args) (ha : ArgList s 0 (vs.map TArg.core) u.sig.locs) :
    HasSig M f (vs.map Sigma.fst) t ∧
    (∀ r, den (vs.map TArg.core) = some r → Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧
      ∀ m, Spec W M f (vs.map TArg.val) m fun v n => v = some (Sty.res r t) ∧ n = m) ∧
    (u.sig.exact = true → den (vs.map TArg.core) = none → Forever s ∧ ∀ m, Endless W M f (vs.map TArg.val) m) := by
  have j := joined_of h (vs.map TArg.core) hp hw ha
  have k := fun m => typed_ir (W := W) hk (args_read vs) m
  have e : (vs.map fun a => a.1.num a.2).map Val.int = vs.map TArg.val := by rw [List.map_map]; rfl
  rw [e] at k
  refine ⟨hasSig_of hk, fun r hd => ⟨(j.1 r hd).1, fun m => ?_⟩, fun hx hd => ⟨(j.2 hx hd).1, fun m => (k m).2.2 ((j.2 hx hd).2 m)⟩⟩
  have q := (j.1 r hd).2 m
  rw [← out_res hr r]
  have key : ∀ {w : Width} (_ : w = t.wd) (r : BitVec w.bits), Spec W M g ((vs.map TArg.core).map encV) m (fun v n => v = some (U r) ∧ n = m) →
      Spec W M f (vs.map TArg.val) m fun v n => v = some (t.out r) ∧ n = m := by
    intro w hw r hs
    subst hw
    exact (k m).2.1 r hs
  exact key hr r q

end

end A64Stave

#print axioms A64Stave.typed_ir
#print axioms A64Stave.entry_of
