import Linear.Run

open Checked Model

namespace Linear

def lighter (I : Inst) : Inst :=
  if I.op = .add then { I with op := .other ADD_WRAP }
  else if I.op = .sub then { I with op := .other SUB_WRAP }
  else if I.op = .other MUL then { I with op := .other MUL_WRAP }
  else I

def lightInst (bs : List Block) (Q F : List Nat) (b j : Nat) (I : Inst) : Inst :=
  if delSite bs Q b j then nopOf I else if delSite bs F b j then lighter I else I

def straight (J N : List Nat) (b : Nat) : Term → Term
  | .cbr c t ta f fa => if b ∈ J then .br t ta else if b ∈ N then .br f fa else .cbr c t ta f fa
  | t => t

def lightBlock (bs : List Block) (Q F J N : List Nat) (b : Nat) (B : Block) : Block where
  params := B.params
  insts := B.insts.mapIdx (lightInst bs Q F b)
  term := straight J N b B.term

def lightP (P : Prog) (Q F J N : List Nat) : Prog := { P with bs := P.bs.mapIdx (lightBlock P.bs Q F J N) }

def Cert.strip (P : Prog) (c : Cert) : Prog :=
  lightP P (c.checks.map (·.inst)) (c.fits.map (·.inst)) (c.jumps.map (·.1)) (c.never.map (·.1))

structure Removable (P : Prog) (C : CallRel) (σ₀ : Env) (Q F J N : List Nat) : Prop where
  quiet : ∀ q ∈ Q, QuietAt .full P C σ₀ q
  fits : ∀ q ∈ F, ∀ b j I σ xs, (flat P.bs)[q]? = some (b, j, I) → LReach .full P C σ₀ (.run b j σ) →
    evalArgs P.fn σ I.args = some xs → ∃ x y t r z, Computes P I xs x y t r z
  jumps : TakenAt .full P C σ₀ true J
  never : TakenAt .full P C σ₀ false N

def Obeys (P : Prog) (b i : Nat) (σ : Env) (I : Inst) (xs : List Val) (s : St) : Prop :=
  ∀ n x y t r d, I.op = .other n → xs = [.int x, .int y] → resInt P.M P.fn I = some t → I.res = some r →
    wordOp n t x y = some d → s = landed b i σ r d

section
variable {P : Prog} {C : CallRel} {σ₀ : Env} {Q F J N : List Nat}

theorem lstep_inst {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {s : St} (hB : P.bs[b]? = some B)
    (hI : B.insts[i]? = some I) (hx : evalArgs P.fn σ I.args = some xs) :
    LStep .full P C (.run b i σ) s ↔ IStep P C b i σ I xs s ∧ Obeys P b i σ I xs s := by
  constructor
  · rintro ⟨⟨hs, _⟩, hw⟩
    refine ⟨?_, fun n x y t r d hop e ht hr hd => ?_⟩
    · cases hs with
      | inst hB' hI' hx' his =>
        rw [hB] at hB'; cases hB'
        rw [hI] at hI'; cases hI'
        rw [hx] at hx'; cases hx'
        exact his
      | br hB' _ _ => rw [hB] at hB'; cases hB'; simp at hI
      | cbrT hB' _ _ _ => rw [hB] at hB'; cases hB'; simp at hI
      | cbrF hB' _ _ _ => rw [hB] at hB'; cases hB'; simp at hI
      | sw hB' _ _ _ => rw [hB] at hB'; cases hB'; simp at hI
      | ret hB' _ _ => rw [hB] at hB'; cases hB'; simp at hI
    · exact hw rfl _ _ _ _ _ _ _ _ _ _ _ rfl hB hI hop (e ▸ hx) ht hr hd
  · rintro ⟨his, h⟩
    refine lstep_of ⟨.inst hB hI hx his, ?_⟩
    intro b' i' σ' B' I' n x y t r d e hB' hI' hop hx' ht hr hd
    cases e
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    rw [hx] at hx'; cases hx'
    exact h n x y t r d hop rfl ht hr hd

theorem lstep_end {b : Nat} {σ : Env} {B : Block} {s : St} (hB : P.bs[b]? = some B)
    (hs : Step P C (.run b B.insts.length σ) s) : LStep .full P C (.run b B.insts.length σ) s := by
  refine lstep_of ⟨hs, ?_⟩
  intro b' i' σ' B' I' _ _ _ _ _ _ e hB' hI'
  cases e
  rw [hB] at hB'; cases hB'
  simp at hI'

theorem lighter_same (I : Inst) : (lighter I).args = I.args ∧ (lighter I).res = I.res := by
  unfold lighter
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem lightInst_args (bs : List Block) (b j : Nat) (I : Inst) : (lightInst bs Q F b j I).args = I.args := by
  unfold lightInst
  repeat' split
  · rfl
  · exact (lighter_same I).1
  · rfl

theorem light_get {b : Nat} : (lightP P Q F J N).bs[b]? = (P.bs[b]?).map (lightBlock P.bs Q F J N b) := List.getElem?_mapIdx

theorem light_insts {b j : Nat} {B : Block} :
    (lightBlock P.bs Q F J N b B).insts[j]? = (B.insts[j]?).map (lightInst P.bs Q F b j) := List.getElem?_mapIdx

theorem light_len {bs : List Block} {b : Nat} {B : Block} : (lightBlock bs Q F J N b B).insts.length = B.insts.length :=
  List.length_mapIdx

theorem Computes.old {I : Inst} {b j : Nat} {σ : Env} {xs : List Val} {x y z : Int} {t : Bool × Nat} {r : Nat} {s : St}
    (hc : Computes P I xs x y t r z) :
    (IStep P C b j σ I xs s ∧ Obeys P b j σ I xs s) ↔ s = .run b (j + 1) (upd σ r (some (.int z))) := by
  obtain ⟨rfl, ht, hr, hin, hop⟩ := hc
  rcases hop with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩
  · have hsem := instSem_add (M := P.M) (fn := P.fn) (a := x) (b := y) hop ht
    rw [iteT hin] at hsem
    constructor
    · rintro ⟨his, _⟩
      obtain ⟨q, hq, _, rfl⟩ := istep_val hsem his
      rw [hr] at hq; cases hq; rfl
    · rintro rfl
      exact ⟨.val hsem hr (bind_int ht hr hin), fun _ _ _ _ _ _ h => (by rw [hop] at h; cases h)⟩
  · have hsem := instSem_sub (M := P.M) (fn := P.fn) (a := x) (b := y) hop ht
    rw [iteT hin] at hsem
    constructor
    · rintro ⟨his, _⟩
      obtain ⟨q, hq, _, rfl⟩ := istep_val hsem his
      rw [hr] at hq; cases hq; rfl
    · rintro rfl
      exact ⟨.val hsem hr (bind_int ht hr hin), fun _ _ _ _ _ _ h => (by rw [hop] at h; cases h)⟩
  · have hd : wordOp MUL t x y = some (.ok (x * y)) := by
      show some (product t x y) = _
      unfold product; rw [iteT hin]
    constructor
    · rintro ⟨_, h⟩
      exact h MUL x y t r _ hop rfl ht hr hd
    · rintro rfl
      refine ⟨.anyVal (other_any hop) hr (bind_int ht hr hin), fun n x' y' t' r' d hop' e ht' hr' hd' => ?_⟩
      rw [hop] at hop'; cases hop'
      cases e
      rw [ht] at ht'; cases ht'
      rw [hr] at hr'; cases hr'
      rw [hd] at hd'; cases hd'
      rfl

theorem Computes.new {I : Inst} {b j : Nat} {σ : Env} {xs : List Val} {x y z : Int} {t : Bool × Nat} {r : Nat} {s : St}
    (hc : Computes P I xs x y t r z) :
    (IStep P C b j σ (lighter I) xs s ∧ Obeys P b j σ (lighter I) xs s) ↔ s = .run b (j + 1) (upd σ r (some (.int z))) := by
  obtain ⟨rfl, ht, hr, hin, hop⟩ := hc
  obtain ⟨n, hn, hd⟩ : ∃ n, (lighter I).op = .other n ∧ wordOp n t x y = some (.ok z) := by
    have hw := wrap_fits (resInt_width ht) hin
    rcases hop with ⟨hop, rfl⟩ | ⟨hop, rfl⟩ | ⟨hop, rfl⟩
    · exact ⟨ADD_WRAP, by simp [lighter, hop], by
        show some (Except.ok (wrap t (x + y))) = _; rw [hw]⟩
    · exact ⟨SUB_WRAP, by simp [lighter, hop], by
        show some (Except.ok (wrap t (x - y))) = _; rw [hw]⟩
    · exact ⟨MUL_WRAP, by simp [lighter, hop], by
        show some (Except.ok (wrap t (x * y))) = _; rw [hw]⟩
  have ht' : resInt P.M P.fn (lighter I) = some t := by
    unfold resInt resTy at *; rw [(lighter_same I).2]; exact ht
  have hr' : (lighter I).res = some r := by rw [(lighter_same I).2]; exact hr
  constructor
  · rintro ⟨_, h⟩
    exact h n x y t r _ hn rfl ht' hr' hd
  · rintro rfl
    refine ⟨.anyVal (other_any hn) hr' (bind_int ht' hr' hin), fun n' x' y' t' r' d hop' e ht'' hr'' hd' => ?_⟩
    rw [hn] at hop'; cases hop'
    cases e
    rw [ht'] at ht''; cases ht''
    rw [hr'] at hr''; cases hr''
    rw [hd] at hd'; cases hd'
    rfl

theorem quiet_one {I : Inst} {b j : Nat} {σ : Env} {xs : List Val} {s : St} (h : instSem P.M P.fn I xs = .unit) :
    (IStep P C b j σ I xs s ∧ Obeys P b j σ I xs s) ↔ I.res = none ∧ s = .run b (j + 1) σ := by
  constructor
  · rintro ⟨his, _⟩; exact his.unit_inv h
  · rintro ⟨hr, rfl⟩
    refine ⟨.unit h hr, fun _ _ _ _ _ _ hop => ?_⟩
    rw [other_any hop] at h; cases h

theorem light_inst (hR : Removable P C σ₀ Q F J N) {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {s : St}
    (hr : LReach .full P C σ₀ (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) :
    LStep .full P C (.run b i σ) s ↔ LStep .full (lightP P Q F J N) C (.run b i σ) s := by
  have hB' : (lightP P Q F J N).bs[b]? = some (lightBlock P.bs Q F J N b B) := by rw [light_get, hB]; rfl
  have hI' : (lightBlock P.bs Q F J N b B).insts[i]? = some (lightInst P.bs Q F b i I) := by rw [light_insts, hI]; rfl
  have hx' : evalArgs (lightP P Q F J N).fn σ (lightInst P.bs Q F b i I).args = some xs := by rw [lightInst_args]; exact hx
  rw [lstep_inst hB hI hx, lstep_inst hB' hI' hx']
  have back : ∀ I', (IStep (lightP P Q F J N) C b i σ I' xs s ∧ Obeys (lightP P Q F J N) b i σ I' xs s) ↔
      (IStep P C b i σ I' xs s ∧ Obeys P b i σ I' xs s) := fun I' =>
    ⟨fun h => ⟨IStep.move (P := lightP P Q F J N) (P' := P) rfl rfl h.1, h.2⟩,
      fun h => ⟨IStep.move (P := P) (P' := lightP P Q F J N) rfl rfl h.1, h.2⟩⟩
  rw [back]
  unfold lightInst
  by_cases hq : delSite P.bs Q b i = true
  · rw [iteT hq]
    obtain ⟨q, hq, hf⟩ := delSite_flat hB hI hq
    rw [quiet_one (hR.quiet q hq b i I σ xs hf hr hx), quiet_one (instSem_nopOf _ _ _ _)]
    exact Iff.rfl
  · rw [iteF hq]
    by_cases hq : delSite P.bs F b i = true
    · rw [iteT hq]
      obtain ⟨q, hq, hf⟩ := delSite_flat hB hI hq
      obtain ⟨x, y, t, r, z, hc⟩ := hR.fits q hq b i I σ xs hf hr hx
      rw [hc.old, hc.new]
    · rw [iteF hq]

theorem light_jump {σ : Env} {t : Nat} {as : List Opnd} {s : St} : Jump P σ t as s ↔ Jump (lightP P Q F J N) σ t as s := by
  constructor
  · rintro ⟨B, xs, hB, hx, hp, rfl⟩
    exact ⟨lightBlock P.bs Q F J N t B, xs, by rw [light_get, hB]; rfl, hx, paramsOk_move rfl rfl hp, rfl⟩
  · rintro ⟨B', xs, hB', hx, hp, rfl⟩
    rw [light_get] at hB'
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp hB'
    exact ⟨B, xs, hB, hx, paramsOk_move rfl rfl hp, rfl⟩

theorem light_step (hR : Removable P C σ₀ Q F J N) {s s' : St} (hr : LReach .full P C σ₀ s) :
    LStep .full P C s s' ↔ LStep .full (lightP P Q F J N) C s s' := by
  have fwd : ∀ {b B}, P.bs[b]? = some B → (lightP P Q F J N).bs[b]? = some (lightBlock P.bs Q F J N b B) := by
    intro b B hB; rw [light_get, hB]; rfl
  have fin : ∀ {b σ B}, P.bs[b]? = some B → Step (lightP P Q F J N) C (.run b B.insts.length σ) s' →
      LStep .full (lightP P Q F J N) C (.run b B.insts.length σ) s' := by
    intro b σ B hB h
    have := lstep_end (C := C) (σ := σ) (s := s') (fwd hB) (by rw [light_len]; exact h)
    rwa [light_len] at this
  have branch : ∀ {b σ B c t ta f fa}, P.bs[b]? = some B → B.term = .cbr c t ta f fa →
      LReach .full P C σ₀ (.run b B.insts.length σ) →
      (b ∈ J → condVal P.fn σ c = some true) ∧ (b ∈ N → condVal P.fn σ c = some false) := by
    intro b σ B c t ta f fa hB ht hr
    have e := blockAt_of hB
    exact ⟨fun h => hR.jumps b h σ c t ta f fa (by rw [e]; exact hr) (by rw [e]; exact ht),
      fun h => hR.never b h σ c t ta f fa (by rw [e]; exact hr) (by rw [e]; exact ht)⟩
  constructor
  · intro h
    cases h.1.1 with
    | inst hB hI hx _ => exact (light_inst hR hr hB hI hx).mp h
    | @br b σ B t as _ hB ht hj =>
      refine fin hB ?_
      have e := Step.br (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .br t as by
        simp [lightBlock, ht, straight]) (light_jump.mp hj)
      rwa [light_len] at e
    | @cbrT b σ B c t ta f fa _ hB ht hc hj =>
      refine fin hB ?_
      obtain ⟨_, h2⟩ := branch hB ht hr
      by_cases hJ : b ∈ J
      · have e := Step.br (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .br t ta by
          simp [lightBlock, ht, straight, hJ]) (light_jump.mp hj)
        rwa [light_len] at e
      · have hN : b ∉ N := fun h => by have := h2 h; rw [hc] at this; cases this
        have e := Step.cbrT (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .cbr c t ta f fa by
          simp [lightBlock, ht, straight, hJ, hN]) hc (light_jump.mp hj)
        rwa [light_len] at e
    | @cbrF b σ B c t ta f fa _ hB ht hc hj =>
      refine fin hB ?_
      obtain ⟨h1, _⟩ := branch hB ht hr
      have hJ : b ∉ J := fun h => by have := h1 h; rw [hc] at this; cases this
      by_cases hN : b ∈ N
      · have e := Step.br (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .br f fa by
          simp [lightBlock, ht, straight, hJ, hN]) (light_jump.mp hj)
        rwa [light_len] at e
      · have e := Step.cbrF (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .cbr c t ta f fa by
          simp [lightBlock, ht, straight, hJ, hN]) hc (light_jump.mp hj)
        rwa [light_len] at e
    | @sw b σ B o ts t as _ hB ht hm hj =>
      refine fin hB ?_
      have e := Step.sw (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .switch o ts by
        simp [lightBlock, ht, straight]) hm (light_jump.mp hj)
      rwa [light_len] at e
    | @ret b σ B o v hB ht he =>
      refine fin hB ?_
      have e := Step.ret (C := C) (σ := σ) (fwd hB) (show (lightBlock P.bs Q F J N b B).term = .ret o by
        simp [lightBlock, ht, straight]) he
      rwa [light_len] at e
  · intro h
    have old : ∀ {b B'}, (lightP P Q F J N).bs[b]? = some B' → ∃ B, P.bs[b]? = some B ∧ B' = lightBlock P.bs Q F J N b B := by
      intro b B' hB'
      rw [light_get] at hB'
      obtain ⟨B, hB, e⟩ := Option.map_eq_some_iff.mp hB'
      exact ⟨B, hB, e.symm⟩
    cases h.1.1 with
    | @inst b i σ B' I' xs _ hB' hI' hx _ =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_insts] at hI'
      obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hI'
      rw [lightInst_args] at hx
      exact (light_inst hR hr hB hI hx).mpr h
    | @br b σ B' t as _ hB' ht hj =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_len] at hr h ⊢
      refine lstep_end hB ?_
      have hj := light_jump.mpr hj
      simp only [lightBlock] at ht
      cases hterm : B.term with
      | br t' a' => rw [hterm] at ht; cases ht; exact .br hB hterm hj
      | switch _ _ => rw [hterm] at ht; cases ht
      | ret _ => rw [hterm] at ht; cases ht
      | unreachable => rw [hterm] at ht; cases ht
      | cbr c t' ta f fa =>
        obtain ⟨h1, h2⟩ := branch hB hterm hr
        rw [hterm] at ht
        simp only [straight] at ht
        split at ht
        · rename_i hm; cases ht; exact .cbrT hB hterm (h1 hm) hj
        · split at ht
          · rename_i hm; cases ht; exact .cbrF hB hterm (h2 hm) hj
          · cases ht
    | @cbrT b σ B' c t ta f fa _ hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_len] at hr h ⊢
      refine lstep_end hB (.cbrT hB (t := t) (ta := ta) (f := f) (fa := fa) ?_ hc (light_jump.mpr hj))
      simp only [lightBlock] at ht
      cases hterm : B.term <;> rw [hterm] at ht <;> simp only [straight] at ht <;> (repeat' split at ht) <;> cases ht
      rfl
    | @cbrF b σ B' c t ta f fa _ hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_len] at hr h ⊢
      refine lstep_end hB (.cbrF hB (t := t) (ta := ta) (f := f) (fa := fa) ?_ hc (light_jump.mpr hj))
      simp only [lightBlock] at ht
      cases hterm : B.term <;> rw [hterm] at ht <;> simp only [straight] at ht <;> (repeat' split at ht) <;> cases ht
      rfl
    | @sw b σ B' o ts t as _ hB' ht hm hj =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_len] at hr h ⊢
      refine lstep_end hB (.sw hB (s := o) (ts := ts) ?_ hm (light_jump.mpr hj))
      simp only [lightBlock] at ht
      cases hterm : B.term <;> rw [hterm] at ht <;> simp only [straight] at ht <;> (repeat' split at ht) <;> cases ht
      rfl
    | @ret b σ B' o v hB' ht he =>
      obtain ⟨B, hB, rfl⟩ := old hB'
      rw [light_len] at hr h ⊢
      refine lstep_end hB (.ret hB (o := o) ?_ he)
      simp only [lightBlock] at ht
      cases hterm : B.term <;> rw [hterm] at ht <;> simp only [straight] at ht <;> (repeat' split at ht) <;> cases ht
      rfl

theorem light_runs (hR : Removable P C σ₀ Q F J N) (s : St) :
    LReach .full P C σ₀ s ↔ LReach .full (lightP P Q F J N) C σ₀ s := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step hs hst ih => exact .step ih ((light_step hR hs).mp hst)
  · intro h
    induction h with
    | init => exact .init
    | step _ hst ih => exact .step ih ((light_step hR ih).mpr hst)

end

theorem strip_keeps_runs {P : Prog} {S : Promises} {c : Cert} {C : CallRel} (h : (acceptAt .full P S c).val = true)
    (hC : Promised S C) {args : List Val} {σ₀ : Env} (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) (s : St) :
    LReach .full P C σ₀ s ↔ LReach .full (c.strip P) C σ₀ s :=
  light_runs {
    quiet := fun q hq => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      exact checks_pass hC h h₀ hpre k hk
    fits := fun q hq b j I σ xs hf hr hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      exact fits_value hC h h₀ hpre hk hf hr hx
    jumps := jumps_fixed hC h h₀ hpre
    never := never_fixed hC h h₀ hpre } s

end Linear
