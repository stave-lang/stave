import A64Stave.Join
import A64Stave.FloatSpec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog Calls ArgList Pre Returns Forever)
open Ir (IT Val Module Vid FnId World Inst Term Tables Opnd IntW)
open Ir.Code (Names Spec Post wpInsts wpTerm exactOp keyAt)

inductive Sty where
  | i8 | i16 | i32 | i64 | u8 | u16 | u32 | u64 | f64
  deriving DecidableEq, Repr

namespace Sty

def signed : Sty → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

def size : Sty → IntW
  | .i8 | .u8 => .w8
  | .i16 | .u16 => .w16
  | .i32 | .u32 => .w32
  | .i64 | .u64 | .f64 => .w64

def isF : Sty → Bool
  | .f64 => true
  | _ => false

def cls : Sty → Cls
  | .f64 => .dbl
  | _ => .bits

def key : Sty → Ir.Key
  | .f64 => kF
  | t => .int t.signed t.size

def wd : Sty → Width
  | .i64 | .u64 | .f64 => .x
  | _ => .w

def plain : Sty → Bool
  | .u32 | .u64 | .f64 => true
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
      | some (.arg k), some q => !q.isF && Nat.beq k j
      | some (.par k), some q => Nat.beq k j && q.plain
      | _, _ => false) && passes I ts os (j + 1)
  | _ :: _, _ => false

def wrapEnd (B : Tables) (t : Sty) (r : Vid) : List Inst → Term → Bool
  | [], .ret (some (.val v)) => t.plain && Nat.beq v r
  | [i], .ret (some (.val v)) =>
    match i.op, i.args, i.res with
    | .cast .wrap, [.val a], some q => !t.isF && (castsTo B i t.key && (Nat.beq a r && Nat.beq v q))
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
        | some q => !q.isF && (castsTo B i (un q.wd).key && wrapGo B ts t g ret o ((r, .arg j) :: I) is)
        | none => false
      | _ => false
    | .call h, as, some r => Nat.beq h g && (ret == i.ty && (passes I ts as 0 && wrapEnd B t r is o))
    | _, _, _ => false

def wrapK (M : Module) (f g : FnId) (ts : List Sty) (t : Sty) : Bool :=
  match M.fn? f, M.block? f 0, M.fn? g with
  | some x, some b, some y =>
    decide (x.head.params.map M.tab.types.key = ts.map Sty.key) && (decide (x.head.ret.map M.tab.types.key = some t.key) &&
      (b.params.map (·.2) == x.head.params && (y.body.isSome && (paramsC M.tab y.head.params (ts.map Sty.cls) (ts.map Sty.wd) &&
        ((Ir.slotLays M.tab.types b).isEmpty && (Nat.beq b.params.length ts.length &&
          wrapGo M.tab ts t g y.head.ret b.term (WEnv.bind b.params 0 []) b.insts.toList))))))
  | _, _, _ => false

def wrapOk (M : Module) (f g : FnId) (ts : List Sty) (t : Sty) : Bool :=
  ts.all (fun t => !t.isF) && (!t.isF && wrapK M f g ts t)

def HasSig (M : Module) (f : FnId) (ts : List Sty) (t : Sty) : Prop :=
  ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧ x.head.params.map M.tab.types.key = ts.map Sty.key ∧
    x.head.ret.map M.tab.types.key = some t.key ∧ b.params.map (·.2) = x.head.params

structure Read (t : Sty) (z : Val) (a : A64Run.Val) : Prop where
  wd : a.wd = t.wd
  val : t.isF = false → ∃ i, z = .int i ∧ encV a = .int ((un t.wd).key.it.wrap i)
  same : t.plain = true → encC t.cls a = z

def Reads : List Sty → List Val → List A64Run.Val → Prop
  | [], [], [] => True
  | t :: ts, z :: zs, a :: as => Read t z a ∧ Reads ts zs as
  | _, _, _ => False

theorem Reads.len : ∀ {ts : List Sty} {zs : List Val} {as : List A64Run.Val}, Reads ts zs as → zs.length = ts.length ∧ as.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, h => by
    obtain ⟨h1, h2⟩ := h.2.len
    simp [h1, h2]
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem Reads.wds : ∀ {ts : List Sty} {zs : List Val} {as : List A64Run.Val}, Reads ts zs as → as.map A64Run.Val.wd = ts.map Sty.wd
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [List.map_cons, h.1.wd, h.2.wds]
  | [], [], _ :: _, h => h.elim
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | _ :: _, _ :: _, [], h => h.elim

theorem Reads.at : ∀ {ts : List Sty} {zs : List Val} {as : List A64Run.Val} (_ : Reads ts zs as) {j : Nat} {t : Sty}, ts[j]? = some t →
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

def WT.Holds (zs : List Val) (as : List A64Run.Val) (v : Val) : WT → Prop
  | .par j => zs[j]? = some v
  | .arg j => ∃ a, as[j]? = some a ∧ v = encV a

def WEnv.Ok (zs : List Val) (as : List A64Run.Val) (I : WEnv) (e : Names) : Prop :=
  ∀ v x, I.look v = some x → x.Holds zs as (e.val v)

theorem WEnv.Ok.put {zs : List Val} {as : List A64Run.Val} {I : WEnv} {e : Names} (h : I.Ok zs as e) {v : Vid} {x : WT} {y : Val}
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

theorem WEnv.bind_ok {zs : List Val} {as : List A64Run.Val} : ∀ {ps : List (Vid × Ir.Ty)} {j : Nat} {I : WEnv} {e : Names}, I.Ok zs as e →
    j + ps.length = zs.length → (WEnv.bind ps j I).Ok zs as (Names.bind ps (zs.drop j) e)
  | [], _, _, _, h, _ => by unfold WEnv.bind Names.bind; exact h
  | p :: ps, j, I, e, h, hl => by
    simp only [List.length_cons] at hl
    have hj : j < zs.length := by omega
    rw [List.drop_eq_getElem_cons hj]
    unfold WEnv.bind Names.bind
    exact WEnv.bind_ok (h.put (List.getElem?_eq_getElem hj)) (by omega)

theorem cls_bits {t : Sty} (h : t.isF = false) : t.cls = .bits := by cases t <;> first | rfl | cases h

theorem enc_at {ts : List Sty} {as : List A64Run.Val} {j : Nat} {t : Sty} {a : A64Run.Val} (h1 : ts[j]? = some t) (h2 : as[j]? = some a) :
    (encL (ts.map Sty.cls) as)[j]? = some (encC t.cls a) := by
  unfold encL
  rw [List.getElem?_zipWith, List.getElem?_map, h1, h2]
  rfl

theorem passes_ok {F : Ir.Fixed} {B : Tables} {ts : List Sty} {zs : List Val} {as : List A64Run.Val} (hr : Reads ts zs as) {I : WEnv} {e : Names}
    (hI : I.Ok zs as e) : ∀ {os : List Opnd} {j : Nat}, passes I ts os j = true → os.map (e.opnd F B) = (encL (ts.map Sty.cls) as).drop j
  | [], j, h => by
    have h := Nat.eq_of_beq_eq_true h
    rw [List.drop_eq_nil_of_le (by
      unfold encL
      rw [List.length_zipWith, List.length_map, hr.len.2, h, Nat.min_self]
      exact Nat.le_refl _)]
    rfl
  | .val v :: os, j, h => by
    simp only [passes, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have key : (encL (ts.map Sty.cls) as)[j]? = some (e.val v) := by
      split at h1
      · rename_i k q hv hq
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
        cases Nat.eq_of_beq_eq_true h1.2
        obtain ⟨a, h3, h4⟩ := hI v _ hv
        rw [enc_at hq h3, h4, cls_bits h1.1]
        rfl
      · rename_i k q hv hq
        rw [Bool.and_eq_true] at h1
        cases Nat.eq_of_beq_eq_true h1.1
        obtain ⟨z, a, h3, h4, h5⟩ := hr.at hq
        rw [enc_at hq h4, h5.same h1.2, ← h3]
        exact hI v _ hv
      · cases h1
    obtain ⟨hj, h5⟩ := List.getElem?_eq_some_iff.1 key
    rw [List.drop_eq_getElem_cons hj, h5, List.map_cons, passes_ok hr hI h2]
    rfl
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
  {zs : List Val} {as : List A64Run.Val} {rw : Width}

theorem plain_out (hp : t.plain = true) (hf : t.isF = false) (r : BitVec t.wd.bits) : U r = t.out r := by
  have := r.isLt
  unfold U Sty.out
  cases t <;> first | (cases hp; done) | (cases hf; done) | skip
  · exact congrArg Val.int (ofInt_toNat r ▸ wrapU 32 (r.toNat : Int)).symm
  · exact congrArg Val.int (ofInt_toNat r ▸ wrapU 64 (r.toNat : Int)).symm

def Got (t : Sty) (w : Width) (r : BitVec w.bits) (v : Val) : Prop := ∃ q, v = outC t.cls w q ∧ NearR t.cls w r q

def Put (t : Sty) (r : BitVec t.wd.bits) (v : Val) : Prop := (t.isF = false → v = t.out r) ∧ (t.isF = true → Got t t.wd r v)

theorem Got.bits {w : Width} {r : BitVec w.bits} {v : Val} (h : Got t w r v) (hf : t.isF = false) : v = U r := by
  obtain ⟨q, rfl, h⟩ := h
  rw [cls_bits hf] at h ⊢
  cases w <;> (cases h; rfl)

theorem wrapEnd_ok {r : BitVec t.wd.bits} (hQ : ∀ v, Put t r v → A.Q (some v) m) {q : Vid} {e : Names} (he : Got t t.wd r (e.val q)) {is : List Inst} {o : Term}
    (h : wrapEnd M.tab t q is o = true) : wpInsts W.toFixed M.tab A.Call (wpTerm W.toFixed M.tab (A.Go f) A.Q o) is e m := by
  unfold wrapEnd at h
  split at h
  · rw [Bool.and_eq_true] at h
    cases Nat.eq_of_beq_eq_true h.2
    exact hQ _ ⟨fun hf => (he.bits hf).trans (plain_out h.1 hf r), fun _ => he⟩
  · rename_i i v
    split at h
    · rename_i a q' ho ha hs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨h0, h1, h2, h3⟩ := h
      cases Nat.eq_of_beq_eq_true h2
      cases Nat.eq_of_beq_eq_true h3
      refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
      rw [ha]
      show Ir.Code.wpAct _ m _ e i.res (Ir.act W.toFixed M.tab m fill i.op i.ty i.tys [e.val _])
      rw [typed_cast_run h1 (by cases t <;> first | rfl | cases h0) (by cases t <;> nofun) ho, hs, he.bits h0]
      show A.Q (some (Names.val ((v, _) :: e) v)) m
      unfold Names.val
      rw [ite_eq_left rfl]
      exact hQ _ ⟨fun _ => rfl, fun h => by rw [h0] at h; cases h⟩
    · cases h
  · cases h

theorem wrapGo_ok {ret : Option Ir.Ty} (hr : Reads ts zs as) {y : Ir.Fn} (hy : M.fn? g = some y) (hb : y.body.isSome = true) (hret : y.head.ret = ret)
    (hp : paramsC M.tab y.head.params (ts.map Sty.cls) (ts.map Sty.wd) = true)
    (hc : (∃ r : BitVec t.wd.bits, Spec W M g (encL (ts.map Sty.cls) as) m (fun v n => (∃ q, v = some q ∧ Got t t.wd r q) ∧ n = m) ∧
      ∀ v, Put t r v → A.Q (some v) m) ∨ A.Lost g (encL (ts.map Sty.cls) as) m) {o : Term} :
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
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨h0, h⟩ := h
          obtain ⟨z, a, h1, h2, h3⟩ := hr.at hq
          obtain ⟨n, rfl, h4⟩ := h3.val h0
          have h5 := Option.some.inj ((hI v _ hv).symm.trans h1)
          refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
          rw [ha]
          show Ir.Code.wpAct _ m _ e i.res (Ir.act W.toFixed M.tab m fill i.op i.ty i.tys [e.val v])
          rw [typed_cast_run h.1 (by cases q <;> rfl) (by cases q <;> nofun) ho, hs, h5]
          exact wrapGo_ok hr hy hb hret hp hc (hI.put (x := .arg j) ⟨a, h2, h4.symm⟩) h.2
        · cases h
      · cases h
    · rename_i q r ho hs
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      cases Nat.eq_of_beq_eq_true h1
      refine ⟨by rw [ho]; nofun, fun fill => ?_⟩
      rw [passes_ok hr hI h3, List.drop_zero, ho]
      show A.Call i.ty _ (encL (ts.map Sty.cls) as) m _
      obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 hb
      refine ⟨⟨y, bs, hy, hbs, ?_⟩, ?_⟩
      · unfold Ir.Head.fits
        rw [paramsC_ok (by rw [hr.wds]; exact hp), hret, h2]
        simp
      · rcases hc with ⟨x, h5, h6⟩ | h5
        · refine .inl (h5.mono ?_)
          rintro _ _ ⟨⟨q, rfl, h7⟩, rfl⟩
          rw [hs]
          refine wrapEnd_ok h6 ?_ h4
          have h8 : Names.val (Names.give e (some r) (some q)) r = q := ite_eq_left rfl
          rw [h8]
          exact h7
        · exact .inr h5
    · cases h

end

theorem hasSig_of {M : Module} {f g : FnId} {ts : List Sty} {t : Sty} (h : wrapK M f g ts t = true) : HasSig M f ts t := by
  unfold wrapK at h
  split at h
  · rename_i x b y hx hb hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨x, b, hx, hb, h.1, h.2.1, h.2.2.1⟩
  · cases h

theorem typed_ir {W : World} {M : Module} {f g : FnId} {ts : List Sty} {t : Sty} {zs : List Val} {as : List A64Run.Val}
    (h : wrapK M f g ts t = true) (hr : Reads ts zs as) (m : Ir.Mem) :
    HasSig M f ts t ∧
    (∀ r : BitVec t.wd.bits, Spec W M g (encL (ts.map Sty.cls) as) m (fun v n => (∃ q, v = some q ∧ Got t t.wd r q) ∧ n = m) →
      Spec W M f zs m fun v n => (∃ q, v = some q ∧ Put t r q) ∧ n = m) ∧
    (Endless W M g (encL (ts.map Sty.cls) as) m → Endless W M f zs m) := by
  unfold wrapK at h
  split at h
  · rename_i x b y hx hb hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    have hlen := Nat.eq_of_beq_eq_true h7
    have hI : (WEnv.bind b.params 0 []).Ok zs as (Names.bind b.params zs []) :=
      WEnv.bind_ok (j := 0) (fun _ _ h => by cases h) (by rw [Nat.zero_add, hlen, hr.len.1])
    have he := enter_of (as := zs) (m := m) hb (List.isEmpty_iff.1 h6) (by rw [hlen, hr.len.1]; exact Nat.le_refl _)
    refine ⟨⟨x, b, hx, hb, h1, h2, h3⟩, fun r hs => ⟨he.1, he.2.1, fun c d fr n rest e => ?_⟩, fun hs => ⟨he.1, he.2.1, fun c d fr n rest e tr s hr' => ?_⟩⟩
    · obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
      exact (Aim.must W M d rest fun v k => (∃ q, v = some q ∧ Put t r q) ∧ k = n).block hb ha
        (wrapGo_ok hr hy h4 rfl h5 (.inl ⟨r, hs, show ∀ v, Put t r v → (∃ q, some v = some q ∧ Put t r q) ∧ n = n from fun v hv => ⟨⟨v, rfl, hv⟩, rfl⟩⟩) hI h8)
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
theorem out_u32 (r : BitVec 32) : Sty.u32.out r = U r := (plain_out (t := .u32) rfl rfl r).symm
theorem out_u64 (r : BitVec 64) : Sty.u64.out r = U r := (plain_out (t := .u64) rfl rfl r).symm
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
  | .f64, v => .x v

def Sty.num (t : Sty) (v : BitVec t.size.bits) : Int := if t.signed then v.toInt else (v.toNat : Int)

def Sty.val : (t : Sty) → BitVec t.size.bits → Val
  | .f64, v => F64 v
  | t, v => .int (t.num v)

def Sty.res {n : Nat} (r : BitVec n) : Sty → Val
  | .i8 => I (r.setWidth 8)
  | .i16 => I (r.setWidth 16)
  | .i32 | .i64 => I r
  | .u8 => U (r.setWidth 8)
  | .u16 => U (r.setWidth 16)
  | .u32 | .u64 | .f64 => U r

theorem out_res {t : Sty} (hf : t.isF = false) (r : BitVec t.wd.bits) : t.out r = Sty.res r t := by
  cases t
  · exact out_i8 r
  · exact out_i16 r
  · exact out_i32 r
  · exact out_i64 r
  · exact out_u8 r
  · exact out_u16 r
  · exact out_u32 r
  · exact out_u64 r
  · cases hf

def Sty.is : (t : Sty) → (w : Width) → BitVec w.bits → Option Val → Prop
  | .f64, .x, r, v => ∃ q, v = some (F64 q) ∧ Near64 r q
  | t, _, r, v => v = some (Sty.res r t)

theorem put_is {t : Sty} {r : BitVec t.wd.bits} {v : Val} (h : Put t r v) : t.is t.wd r (some v) := by
  cases hf : t.isF with
  | true =>
    cases t <;> first | (cases hf; done) | skip
    obtain ⟨q, h1, h2⟩ := h.2 rfl
    exact ⟨q, congrArg some h1, h2⟩
  | false =>
    have h1 := congrArg some ((h.1 hf).trans (out_res hf r))
    cases t <;> first | (cases hf; done) | exact h1

theorem ofInt_sext {n k : Nat} (v : BitVec n) : BitVec.ofInt k v.toInt = v.signExtend k := rfl

theorem core_reads (t : Sty) (v : BitVec t.size.bits) : Read t (t.val v) (t.core v) := by
  have s32 {n : Nat} (v : BitVec n) : U (v.signExtend 32) = Val.int ((IT.mk false 32).wrap v.toInt) :=
    congrArg Val.int ((wrapU 32 _).trans (by rw [ofInt_sext])).symm
  have s64 {n : Nat} (v : BitVec n) : U (v.signExtend 64) = Val.int ((IT.mk false 64).wrap v.toInt) :=
    congrArg Val.int ((wrapU 64 _).trans (by rw [ofInt_sext])).symm
  have u32 {n : Nat} (v : BitVec n) : U (v.setWidth 32) = Val.int ((IT.mk false 32).wrap (v.toNat : Int)) :=
    congrArg Val.int ((wrapU 32 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat])).symm
  have u64 {n : Nat} (v : BitVec n) : U (v.setWidth 64) = Val.int ((IT.mk false 64).wrap (v.toNat : Int)) :=
    congrArg Val.int ((wrapU 64 _).trans (by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat])).symm
  cases t
  · exact ⟨rfl, fun _ => ⟨_, rfl, s32 v⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, s32 v⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, (congrArg U (BitVec.signExtend_eq (x := v))).symm.trans (s32 v)⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, (congrArg U (BitVec.signExtend_eq (x := v))).symm.trans (s64 v)⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, u32 v⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, u32 v⟩, nofun⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, (congrArg U (BitVec.setWidth_eq v)).symm.trans (u32 v)⟩, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => ⟨_, rfl, (congrArg U (BitVec.setWidth_eq v)).symm.trans (u64 v)⟩, fun _ => rfl⟩
  · exact ⟨rfl, nofun, fun _ => rfl⟩

abbrev TArg := (t : Sty) × BitVec t.size.bits

abbrev TArg.mk (t : Sty) (v : BitVec t.size.bits) : TArg := ⟨t, v⟩

def TArg.core (a : TArg) : A64Run.Val := a.1.core a.2
def TArg.val (a : TArg) : Val := a.1.val a.2

theorem args_read : ∀ vs : List TArg, Reads (vs.map Sigma.fst) (vs.map TArg.val) (vs.map TArg.core)
  | [] => trivial
  | a :: vs => ⟨core_reads a.1 a.2, args_read vs⟩

theorem encL_plain : ∀ {ts : List Sty} {as : List A64Run.Val}, ts.all (fun t => !t.isF) = true → as.length = ts.length →
    encL (ts.map Sty.cls) as = as.map encV
  | [], [], _, _ => rfl
  | t :: ts, a :: as, h, hl => by
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    show encC t.cls a :: encL (ts.map Sty.cls) as = _
    rw [encL_plain h.2 (Nat.succ.inj hl), cls_bits h.1]
    rfl
  | [], _ :: _, _, hl => by cases hl
  | _ :: _, [], _, hl => by cases hl

theorem bits_out {w : Width} (r : BitVec w.bits) : some (U r) = some (outC .bits w r) ∧ NearR .bits w r r := by cases w <;> exact ⟨rfl, rfl⟩

theorem is_at {t : Sty} {w : Width} (h : w = t.wd) {W : World} {M : Module} {f g : FnId} {as : List Val} {zs : List Val} {m : Ir.Mem} {q : Cls} (hq : q = t.cls)
    (k : ∀ r : BitVec t.wd.bits, Spec W M g as m (fun v n => (∃ q, v = some q ∧ Got t t.wd r q) ∧ n = m) →
      Spec W M f zs m fun v n => (∃ q, v = some q ∧ Put t r q) ∧ n = m) (r : BitVec w.bits)
    (hs : Spec W M g as m fun v n => (∃ x, v = some (outC q w x) ∧ NearR q w r x) ∧ n = m) : Spec W M f zs m fun v n => t.is w r v ∧ n = m := by
  subst h
  subst hq
  refine (k r (hs.mono ?_)).mono ?_
  · rintro _ _ ⟨⟨x, rfl, h⟩, rfl⟩
    exact ⟨⟨_, rfl, x, rfl, h⟩, rfl⟩
  · rintro _ _ ⟨⟨x, rfl, h⟩, rfl⟩
    exact ⟨put_is h, rfl⟩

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
  unfold wrapOk at hk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨h1, h2, hk⟩ := hk
  have k := fun m => typed_ir (W := W) hk (args_read vs) m
  rw [encL_plain h1 (by rw [List.length_map, List.length_map])] at k
  refine ⟨hasSig_of hk, fun r hd => ⟨(j.1 r hd).1, fun m => ?_⟩, fun hx hd => ⟨(j.2 hx hd).1, fun m => (k m).2.2 ((j.2 hx hd).2 m)⟩⟩
  refine (is_at hr (cls_bits h2).symm (k m).2.1 r (((j.1 r hd).2 m).mono ?_)).mono ?_
  · rintro _ _ ⟨rfl, rfl⟩
    exact ⟨⟨r, (bits_out r).1, (bits_out r).2⟩, rfl⟩
  · rintro v _ ⟨h3, rfl⟩
    refine ⟨?_, rfl⟩
    cases t <;> first | (cases h2; done) | exact h3

end

section
variable {W : World} {M : Module} {g : FnId} {q : A64Run.Sig} {l : List Bool} {img : A64Run.Mem} {entry : BitVec 64}
  {den : List A64Run.Val → Option (BitVec q.ret.bits)} {s : A64.State}

theorem entry_F (h : SameF W M g q l img entry den) (f : FnId) (t : Sty) (vs : List TArg)
    (hk : wrapK M f g (vs.map Sigma.fst) t = true) (hr : q.ret = t.wd) (ht : resCls q = t.cls) (hq : sigCls q = (vs.map Sigma.fst).map Sty.cls)
    (hp : Pre img entry q.depth s) (hw : (vs.map TArg.core).map A64Run.Val.wd = q.args) (ha : ArgList s 0 (vs.map TArg.core) q.locs) :
    HasSig M f (vs.map Sigma.fst) t ∧
    (∀ r, den (vs.map TArg.core) = some r → Returns q.depth q.keep q.ret s r q.fret ∧
      ∀ m, Spec W M f (vs.map TArg.val) m fun v n => t.is q.ret r v ∧ n = m) ∧
    (q.exact = true → den (vs.map TArg.core) = none → Forever s ∧ ∀ m, Endless W M f (vs.map TArg.val) m) := by
  have j := joinedF_of h (vs.map TArg.core) hp hw (A64Run.args_of ha)
  have k := fun m => typed_ir (W := W) hk (args_read vs) m
  rw [← hq] at k
  exact ⟨hasSig_of hk, fun r hd => ⟨(j.1 r hd).1, fun m => is_at hr ht (k m).2.1 r ((j.1 r hd).2 m)⟩,
    fun hx hd => ⟨(j.2 hx hd).1, fun m => (k m).2.2 ((j.2 hx hd).2 m)⟩⟩

end

end A64Stave

#print axioms A64Stave.typed_ir
#print axioms A64Stave.entry_of
#print axioms A64Stave.entry_F
