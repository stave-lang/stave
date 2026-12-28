import Leaf.CallSetRun

set_option autoImplicit false

namespace Leaf.Split

open Ir (World Module Mem Val FnId Bid Vid Ty Opnd Inst Block Frame Env)
open A64Leaf (LeafBody)
open Leaf.Live (termOpnds termTargets val_insert bind_cons bind_other)

inductive Piece where
  | part (b : Bid) (i : Nat)
  | site (b : Bid) (i : Nat)
  deriving DecidableEq, Repr

def Piece.isSite : Piece → Bool
  | .site _ _ => true
  | .part _ _ => false

def calls (i : Inst) : Option FnId := match i.op with | .call g => some g | _ => none

def lowOp (n : Nat) : Opnd → Bool
  | .val v => decide (v < n)
  | _ => true

def exitOf (C : Block) : Ir.Target :=
  match C.term with
  | .switch _ ((_, t) :: _) _ => t
  | _ => ⟨0, []⟩

def waiting (k : Nat) (C : Block) : Ir.Term :=
  .switch (.int 0 none) [(1, exitOf C)] ⟨k, C.params.map fun p => .val p.1⟩

structure SplitOk (n : Nat) (bs cs : Array Block) (src : Array Piece) : Prop where
  base : ∀ (b : Nat) (B : Block), bs[b]? = some B → src[b]? = some (.part b 0) ∧ ∃ C, cs[b]? = some C ∧ C.params = B.params
  part : ∀ (k : Nat) (C : Block) (b i : Nat), cs[k]? = some C → src[k]? = some (.part b i) → ∃ B, bs[b]? = some B ∧
    (∀ p, p < C.insts.size → C.insts[p]? = B.insts[i + p]?) ∧
      ((i + C.insts.size = B.insts.size ∧ C.term = B.term) ∨
        ∃ I j K, B.insts[i + C.insts.size]? = some I ∧ C.term = .br ⟨j, I.args⟩ ∧ cs[j]? = some K ∧
          src[j]? = some (.site b (i + C.insts.size)))
  site : ∀ (k : Nat) (C : Block) (b i : Nat), cs[k]? = some C → src[k]? = some (.site b i) → ∃ B I g, bs[b]? = some B ∧
    B.insts[i]? = some I ∧ calls I = some g ∧ C.insts = #[] ∧ C.term = waiting k C ∧ C.params.length = I.args.length ∧
      (C.params.map Prod.fst).Nodup ∧ ∀ p ∈ C.params, n ≤ p.1
  known : ∀ (k : Nat) (C : Block), cs[k]? = some C → ∃ s, src[k]? = some s
  low : ∀ (b : Nat) (B : Block), bs[b]? = some B → (∀ I ∈ B.insts.toList, ∀ o ∈ I.args, lowOp n o = true) ∧
    (∀ o ∈ termOpnds B.term, lowOp n o = true) ∧
      ∀ t ∈ termTargets B.term, (∀ o ∈ t.args, lowOp n o = true) ∧ t.blk < bs.size

def LowEq (n : Nat) (e e' : Env) : Prop := ∀ v, v < n → e'.val v = e.val v

theorem LowEq.insert {n : Nat} {e e' : Env} (h : LowEq n e e') (r : Vid) (x : Val) : LowEq n (e.insert r x) (e'.insert r x) := by
  intro v hv
  rw [val_insert, val_insert, h v hv]

theorem LowEq.set {n : Nat} {e e' : Env} (h : LowEq n e e') (d : Option Vid) (v : Option Val) : LowEq n (e.set d v) (e'.set d v) := by
  cases d <;> cases v <;> first | exact h | exact h.insert _ _

theorem LowEq.bind {n : Nat} : ∀ (ps : List (Vid × Ty)) (vs : List Val) {e e' : Env}, LowEq n e e' →
    LowEq n (Ir.bind ps vs e) (Ir.bind ps vs e')
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, v :: vs, _, _, h => by rw [bind_cons, bind_cons]; exact LowEq.bind ps vs (h.insert _ _)

theorem LowEq.opnd {n : Nat} {e e' : Env} (h : LowEq n e e') (F : Ir.Fixed) (B : Ir.Tables) {o : Opnd} (ho : lowOp n o = true) :
    Ir.opnd F B e' o = Ir.opnd F B e o := by
  cases o <;> first | rfl | exact h _ (of_decide_eq_true ho)

theorem LowEq.opnds {n : Nat} {e e' : Env} (h : LowEq n e e') (F : Ir.Fixed) (B : Ir.Tables) {os : List Opnd}
    (ho : ∀ o ∈ os, lowOp n o = true) : os.map (Ir.opnd F B e') = os.map (Ir.opnd F B e) :=
  List.map_congr_left fun o hm => h.opnd F B (ho o hm)

theorem bind_val : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) (j : Nat) (p : Vid × Ty) (v : Val),
    (ps.map Prod.fst).Nodup → ps[j]? = some p → vs[j]? = some v → (Ir.bind ps vs e).val p.1 = v
  | [], _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, h => by cases h
  | q :: ps, w :: vs, e, 0, p, v, hn, h1, h2 => by
    cases h1; cases h2
    rw [bind_cons, bind_other _ _ _ _ (List.nodup_cons.mp hn).1, val_insert, ite_eq_left rfl]
  | q :: ps, w :: vs, e, j + 1, p, v, hn, h1, h2 => by
    rw [bind_cons]
    exact bind_val ps vs _ j p v (List.nodup_cons.mp hn).2 h1 h2

structure Split (M M1 : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece) : Prop where
  tab : M1.tab = M.tab
  old : ∀ b, M.block? f b = bs[b]?
  new : ∀ k, M1.block? f k = cs[k]?
  ok : SplitOk n bs cs src

def At (F : Ir.Fixed) (T : Ir.Tables) (bs cs : Array Block) (src : Array Piece) (fr fr1 : Frame) : Prop :=
  ∃ C, cs[fr1.blk]? = some C ∧ match src[fr1.blk]? with
    | some (.part b i) => fr.blk = b ∧ fr.pos = i + fr1.pos ∧ fr1.pos ≤ C.insts.size
    | some (.site b i) => fr.blk = b ∧ fr.pos = i ∧ fr1.pos = 0 ∧ ∃ B I, bs[b]? = some B ∧ B.insts[i]? = some I ∧
        ∀ (j : Nat) (p : Vid × Ty) (o : Opnd), C.params[j]? = some p → I.args[j]? = some o → fr1.env.val p.1 = Ir.opnd F T fr.env o
    | none => False

structure Same (F : Ir.Fixed) (T : Ir.Tables) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece) (fr fr1 : Frame) : Prop where
  fn : fr.fn = f
  fn1 : fr1.fn = f
  slots : fr.slots = []
  slots1 : fr1.slots = []
  env : LowEq n fr.env fr1.env
  at_ : At F T bs cs src fr fr1

def sited (src : Array Piece) (k : Bid) : Bool := (src[k]?.map Piece.isSite).getD false

section Step

variable {F : Ir.Fixed} {M M1 : Module} {f : FnId} {n : Nat} {bs cs : Array Block} {src : Array Piece}

inductive Follows (F : Ir.Fixed) (M : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece) (c : Ir.Choice)
    (fr : Frame) (m : Mem) : Ir.Out → Prop
  | next (fr' fr1' : Frame) (m' : Mem) : Same F M.tab f n bs cs src fr' fr1' → Ir.step F M c ⟨[fr], m⟩ = .next ⟨[fr'], m'⟩ →
      Follows F M f n bs cs src c fr m (.next ⟨[fr1'], m'⟩)
  | wait (fr1' : Frame) : Same F M.tab f n bs cs src fr fr1' → sited src fr1'.blk = true →
      Follows F M f n bs cs src c fr m (.next ⟨[fr1'], m⟩)
  | fin (e : Ir.End) : Ir.step F M c ⟨[fr], m⟩ = .fin e → Follows F M f n bs cs src c fr m (.fin e)

theorem jump_same (H : Split M M1 f n bs cs src) {c : Ir.Choice} {fr fr1 : Frame} {m : Mem} (h : Same F M.tab f n bs cs src fr fr1)
    {t : Ir.Target} (ht : (∀ o ∈ t.args, lowOp n o = true) ∧ t.blk < bs.size)
    (he : Ir.step F M c ⟨[fr], m⟩ = Ir.jump F M fr [] m t) : Follows F M f n bs cs src c fr m (Ir.jump F M1 fr1 [] m t) := by
  have hb : bs[t.blk]? = some (bs[t.blk]'ht.2) := Array.getElem?_eq_getElem ht.2
  obtain ⟨h1, C, h2, h3⟩ := H.ok.base _ _ hb
  unfold Ir.jump at he ⊢
  rw [h.fn, H.old, hb] at he
  rw [h.fn1, H.new, h2]
  dsimp only at he ⊢
  refine .next _ _ _ ?_ he
  refine ⟨rfl, rfl, h.slots, h.slots1, ?_, ⟨C, h2, ?_⟩⟩
  · rw [h3, H.tab, h.env.opnds F M.tab ht.1]
    exact LowEq.bind _ _ h.env
  · dsimp only
    rw [h1]
    exact ⟨rfl, rfl, Nat.zero_le _⟩

theorem step_same (H : Split M M1 f n bs cs src) (hl : LeafBody M1 f) (c : Ir.Choice) {fr fr1 : Frame} {m : Mem}
    (h : Same F M.tab f n bs cs src fr fr1) : Follows F M f n bs cs src c fr m (Ir.step F M1 c ⟨[fr1], m⟩) ∧
      (sited src fr1.blk = true → ∃ fr1', Ir.step F M1 c ⟨[fr1], m⟩ = .next ⟨[fr1'], m⟩ ∧ sited src fr1'.blk = true) := by
  obtain ⟨C, hC, hat⟩ := h.at_
  have hC1 : M1.block? fr1.fn fr1.blk = some C := by rw [h.fn1, H.new]; exact hC
  cases hs : src[fr1.blk]? with
  | none => rw [hs] at hat; exact hat.elim
  | some q =>
    cases q with
    | site b i =>
      rw [hs] at hat
      obtain ⟨e1, e2, e3, B, I, hB, hI, hv⟩ := hat
      obtain ⟨B2, I2, g, hB2, hI2, _, h3, h4, _, hnd, hlow⟩ := H.ok.site _ _ _ _ hC hs
      rw [hB] at hB2; cases hB2
      rw [hI] at hI2; cases hI2
      have hstep : Ir.step F M1 c ⟨[fr1], m⟩ = .next ⟨[{ fr1 with
          blk := fr1.blk, pos := 0, env := Ir.bind C.params (C.params.map fun p => fr1.env.val p.1) fr1.env }], m⟩ := by
        unfold Ir.step
        dsimp only
        rw [hC1]
        dsimp only
        rw [h3, h4]
        unfold waiting Ir.stepTerm
        dsimp only
        have e : (Option.map (fun x => x.2) (List.find? (fun x : Int × Ir.Target => x.1 == (Ir.opnd F M1.tab fr1.env (.int 0 none)).toInt)
            [(1, exitOf C)])).getD ⟨fr1.blk, C.params.map fun p => .val p.1⟩ = ⟨fr1.blk, C.params.map fun p => .val p.1⟩ := rfl
        rw [e]
        unfold Ir.jump
        rw [hC1]
        dsimp only
        rw [List.map_map]
        rfl
      have hs1 : sited src fr1.blk = true := by unfold sited; rw [hs]; rfl
      have heq : Leaf.Live.EnvEq (Ir.bind C.params (C.params.map fun p => fr1.env.val p.1) fr1.env) fr1.env :=
        Leaf.Live.bind_same _ _ _ fun _ _ => rfl
      rw [hstep]
      refine ⟨.wait _ ⟨h.fn, h.fn1, h.slots, h.slots1, fun v hv => (heq v).trans (h.env v hv), C, hC, ?_⟩ hs1, fun _ => ⟨_, rfl, hs1⟩⟩
      dsimp only
      rw [hs]
      exact ⟨e1, e2, rfl, B, I, hB, hI, fun j p o h5 h6 => (heq _).trans (hv j p o h5 h6)⟩
    | part b i =>
      rw [hs] at hat
      obtain ⟨e1, e2, e3⟩ := hat
      obtain ⟨B, hB, hin, hend⟩ := H.ok.part _ _ _ _ hC hs
      obtain ⟨l1, l2, l3⟩ := H.ok.low _ _ hB
      have hB1 : M.block? fr.fn fr.blk = some B := by rw [h.fn, H.old, e1]; exact hB
      refine ⟨?_, fun hq => by unfold sited at hq; rw [hs] at hq; cases hq⟩
      by_cases hp : fr1.pos < C.insts.size
      · have hi : C.insts[fr1.pos]? = some C.insts[fr1.pos] := Array.getElem?_eq_getElem hp
        have hi2 : B.insts[fr.pos]? = some C.insts[fr1.pos] := by rw [e2, ← hin _ hp, hi]
        generalize C.insts[fr1.pos] = x at hi hi2
        have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
        have hm2 := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi2)
        obtain ⟨g1, g2⟩ := hl _ C (by rw [H.new]; exact hC) x hm
        have hargs : x.args.map (Ir.opnd F M1.tab fr1.env) = x.args.map (Ir.opnd F M.tab fr.env) := by
          rw [H.tab]; exact h.env.opnds F M.tab (l1 x hm2)
        have hM : Ir.step F M c ⟨[fr], m⟩ = Ir.stepAct M c fr [] m x
            (Ir.act F M.tab m c.fill x.op x.ty x.tys (x.args.map (Ir.opnd F M.tab fr.env))) := by
          unfold Ir.step
          dsimp only
          rw [hB1]
          dsimp only
          rw [hi2]
          dsimp only
          unfold Ir.stepInst
          rw [ite_eq_right g2]
        have hM1 : Ir.step F M1 c ⟨[fr1], m⟩ = Ir.stepAct M1 c fr1 [] m x
            (Ir.act F M.tab m c.fill x.op x.ty x.tys (x.args.map (Ir.opnd F M.tab fr.env))) := by
          unfold Ir.step
          dsimp only
          rw [hC1]
          dsimp only
          rw [hi]
          dsimp only
          unfold Ir.stepInst
          rw [ite_eq_right g2, hargs, H.tab]
        rw [hM1]
        cases ha : Ir.act F M.tab m c.fill x.op x.ty x.tys (x.args.map (Ir.opnd F M.tab fr.env)) with
        | val v m' =>
          rw [ha] at hM
          refine .next (fr.after x.res v) _ _ ⟨h.fn, h.fn1, h.slots, h.slots1, h.env.set _ _, C, hC, ?_⟩ hM
          show (match src[fr1.blk]? with | some (.part b i) => _ | some (.site b i) => _ | none => False)
          rw [hs]
          exact ⟨e1, by show fr.pos + 1 = i + (fr1.pos + 1); omega, hp⟩
        | trap k => rw [ha] at hM; exact .fin _ hM
        | wrong w => rw [ha] at hM; exact .fin _ hM
        | call g as' st => exact absurd ha ((act_here g1).1 g as' st)
        | ask o as' => exact absurd ha ((act_here g1).2 o as')
      · have hp : fr1.pos = C.insts.size := by omega
        have hi : C.insts[fr1.pos]? = none := Array.getElem?_eq_none (by omega)
        have hM1 : Ir.step F M1 c ⟨[fr1], m⟩ = Ir.stepTerm F M1 fr1 [] m C.term := by
          unfold Ir.step
          dsimp only
          rw [hC1]
          dsimp only
          rw [hi]
        rw [hM1]
        rcases hend with ⟨h1, h2⟩ | ⟨I, j, K, h1, h2, h3, h4⟩
        · have hi2 : B.insts[fr.pos]? = none := Array.getElem?_eq_none (by omega)
          have hM : Ir.step F M c ⟨[fr], m⟩ = Ir.stepTerm F M fr [] m B.term := by
            unfold Ir.step
            dsimp only
            rw [hB1]
            dsimp only
            rw [hi2]
          rw [h2]
          cases ht : B.term with
          | br t =>
            rw [ht] at hM l3
            exact jump_same H h (l3 t List.mem_cons_self) hM
          | cbr o t e =>
            rw [ht] at hM l3 l2
            have ho : Ir.opnd F M1.tab fr1.env o = Ir.opnd F M.tab fr.env o := by
              rw [H.tab]; exact h.env.opnd F M.tab (l2 o List.mem_cons_self)
            unfold Ir.stepTerm at hM ⊢
            dsimp only at hM ⊢
            rw [ho]
            refine jump_same H h ?_ hM
            split
            · exact l3 t List.mem_cons_self
            · exact l3 e (List.mem_cons_of_mem _ List.mem_cons_self)
          | switch o xs d =>
            rw [ht] at hM l3 l2
            have ho : Ir.opnd F M1.tab fr1.env o = Ir.opnd F M.tab fr.env o := by
              rw [H.tab]; exact h.env.opnd F M.tab (l2 o List.mem_cons_self)
            unfold Ir.stepTerm at hM ⊢
            dsimp only at hM ⊢
            rw [ho]
            exact jump_same H h (l3 _ (Leaf.Live.Mapped.find_mem xs _ d)) hM
          | ret o =>
            rw [ht] at hM l2
            have ho : o.map (Ir.opnd F M1.tab fr1.env) = o.map (Ir.opnd F M.tab fr.env) := by
              cases o with
              | none => rfl
              | some o => rw [H.tab]; exact congrArg some (h.env.opnd F M.tab (l2 o List.mem_cons_self))
            unfold Ir.stepTerm at hM ⊢
            dsimp only at hM ⊢
            rw [ho, h.slots1]
            rw [h.slots] at hM
            exact .fin _ hM
          | unreachable =>
            rw [ht] at hM
            exact .fin _ hM
        · rw [h2]
          obtain ⟨B2, I2, g, hB2, hI2, _, _, _, hlen, hnd, hlow⟩ := H.ok.site _ _ _ _ h3 h4
          rw [hB] at hB2; cases hB2
          rw [h1] at hI2; cases hI2
          have hm2 := Array.mem_toList_iff.mpr (Array.mem_of_getElem? h1)
          unfold Ir.stepTerm Ir.jump
          dsimp only
          rw [h.fn1, H.new, h3]
          dsimp only
          rw [H.tab, h.env.opnds F M.tab (l1 I hm2)]
          refine .wait _ ⟨h.fn, rfl, h.slots, h.slots1, fun v hv => ?_, K, h3, ?_⟩ (by unfold sited; rw [h4]; rfl)
          · dsimp only
            rw [bind_other _ _ _ _ fun hm => ?_]
            · exact h.env v hv
            · obtain ⟨p, hp1, rfl⟩ := List.mem_map.mp hm
              have := hlow p hp1
              omega
          · dsimp only
            rw [h4]
            refine ⟨e1, by omega, rfl, B, I, hB, h1, fun q p o h5 h6 => ?_⟩
            exact bind_val _ _ _ q p _ hnd h5 (by rw [List.getElem?_map, h6]; rfl)

end Step

section Runs

variable {W : World} {M M1 : Module} {f : FnId} {n : Nat} {bs cs : Array Block} {src : Array Piece}

theorem run_same (H : Split M M1 f n bs cs src) (hl : LeafBody M1 f) {s t : Ir.State} (h : Ir.Runs W M1 s [] t) :
    ∀ {fr fr1 : Frame} {m : Mem}, s = ⟨[fr1], m⟩ → Same W.toFixed M.tab f n bs cs src fr fr1 →
      (∃ fr' fr1' m', t = ⟨[fr1'], m'⟩ ∧ Same W.toFixed M.tab f n bs cs src fr' fr1' ∧ Ir.Runs W M ⟨[fr], m⟩ [] ⟨[fr'], m'⟩) ∧
        (sited src fr1.blk = true → ∃ fr1' m', t = ⟨[fr1'], m'⟩ ∧ sited src fr1'.blk = true) := by
  generalize ht : ([] : List Ir.Event) = tr at h
  induction h with
  | here s =>
    rintro fr fr1 m rfl hS
    exact ⟨⟨fr, fr1, m, rfl, hS, .here _⟩, fun hq => ⟨fr1, m, rfl, hq⟩⟩
  | more h1 _ ih =>
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht.symm
    subst h2 h3
    rintro fr fr1 m rfl hS
    cases h1 with
    | @silent d _ _ h1 =>
      obtain ⟨k1, k2⟩ := step_same (F := W.toFixed) H hl d (m := m) hS
      refine ⟨?_, fun hq => ?_⟩
      · rw [h1] at k1
        cases k1 with
        | next fr' fr1' m' h4 h5 =>
          obtain ⟨⟨fr2, fr12, m2, rfl, h6, h7⟩, _⟩ := ih rfl rfl h4
          exact ⟨fr2, fr12, m2, rfl, h6, .more (tr := []) (.silent h5) h7⟩
        | wait fr1' h4 h5 =>
          obtain ⟨⟨fr2, fr12, m2, rfl, h6, h7⟩, _⟩ := ih rfl rfl h4
          exact ⟨fr2, fr12, m2, rfl, h6, h7⟩
      · obtain ⟨fr1', h4, h5⟩ := k2 hq
        rw [h1] at h4
        cases h4
        rw [h1] at k1
        cases k1 with
        | next fr' _ m' h6 _ => exact (ih rfl rfl h6).2 h5
        | wait _ h6 _ => exact (ih rfl rfl h6).2 h5

theorem plus_same (H : Split M M1 f n bs cs src) (hl : LeafBody M1 f) {fr fr1 : Frame} {m : Mem} {t : Ir.State}
    (h : Ir.Plus W M1 ⟨[fr1], m⟩ t) (hS : Same W.toFixed M.tab f n bs cs src fr fr1) :
    ∃ fr' fr1' m', t = ⟨[fr1'], m'⟩ ∧ Same W.toFixed M.tab f n bs cs src fr' fr1' ∧ Ir.Runs W M ⟨[fr], m⟩ [] ⟨[fr'], m'⟩ ∧
      (sited src fr1'.blk = false → Passes W M ⟨[fr], m⟩ [] ⟨[fr'], m'⟩) := by
  obtain ⟨x, h1, h2⟩ := h
  cases h1 with
  | @silent d _ _ h1 =>
    obtain ⟨k1, _⟩ := step_same (F := W.toFixed) H hl d (m := m) hS
    rw [h1] at k1
    cases k1 with
    | next fr' fr1' m' h4 h5 =>
      obtain ⟨⟨fr2, fr12, m2, rfl, h6, h7⟩, _⟩ := run_same H hl h2 rfl h4
      exact ⟨fr2, fr12, m2, rfl, h6, .more (tr := []) (.silent h5) h7, fun _ => ⟨_, [], [], .silent h5, h7, rfl⟩⟩
    | wait fr1' h4 h5 =>
      obtain ⟨⟨fr2, fr12, m2, rfl, h6, h7⟩, h8⟩ := run_same H hl h2 rfl h4
      obtain ⟨fr3, m3, e, h9⟩ := h8 h5
      cases e
      exact ⟨fr2, fr12, m2, rfl, h6, h7, fun h => by rw [h9] at h; cases h⟩

theorem ends_same (H : Split M M1 f n bs cs src) (hl : LeafBody M1 f) {fr fr1 : Frame} {m : Mem} {e : Ir.End}
    (h : Ir.Ends W M1 ⟨[fr1], m⟩ [] e) (hS : Same W.toFixed M.tab f n bs cs src fr fr1) : Ir.Ends W M ⟨[fr], m⟩ [] e := by
  obtain ⟨t, c, h1, h2⟩ := h
  obtain ⟨⟨fr2, fr12, m2, rfl, h6, h7⟩, _⟩ := run_same H hl h1 rfl hS
  obtain ⟨k1, _⟩ := step_same (F := W.toFixed) H hl c (m := m2) h6
  rw [h2] at k1
  cases k1 with
  | fin _ h8 => exact ⟨_, c, h7, h8⟩

end Runs

def partOk (bs cs : Array Block) (src : Array Piece) (C : Block) (b i : Nat) : Bool :=
  match bs[b]? with
  | none => false
  | some B =>
    (List.range C.insts.size).all (fun p => decide (C.insts[p]? = B.insts[i + p]?)) &&
      (decide (i + C.insts.size = B.insts.size ∧ C.term = B.term) ||
        match B.insts[i + C.insts.size]?, C.term with
        | some I, .br t => decide (t.args = I.args ∧ t.blk < cs.size ∧ src[t.blk]? = some (.site b (i + C.insts.size)))
        | _, _ => false)

def siteOk (n : Nat) (bs : Array Block) (k : Nat) (C : Block) (b i : Nat) : Bool :=
  match bs[b]?.bind fun B => B.insts[i]? with
  | none => false
  | some I => (calls I).isSome && C.insts.size == 0 && decide (C.term = waiting k C) && decide (C.params.length = I.args.length) &&
      decide (C.params.map Prod.fst).Nodup && C.params.all fun p => decide (n ≤ p.1)

def lowBlock (n k : Nat) (B : Block) : Bool :=
  B.insts.toList.all (fun I => I.args.all (lowOp n)) && (termOpnds B.term).all (lowOp n) &&
    (termTargets B.term).all fun t => t.args.all (lowOp n) && decide (t.blk < k)

def splitOk (n : Nat) (bs cs : Array Block) (src : Array Piece) : Bool :=
  (List.range bs.size).all (fun b => decide (src[b]? = some (.part b 0)) &&
      decide ((cs[b]?).map Block.params = (bs[b]?).map Block.params) && (bs[b]?).all (lowBlock n bs.size)) &&
    (List.range cs.size).all fun k => match cs[k]?, src[k]? with
      | some C, some (.part b i) => partOk bs cs src C b i
      | some C, some (.site b i) => siteOk n bs k C b i
      | _, _ => false

theorem lt_of_get {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) : i < a.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem splitOk_sound {n : Nat} {bs cs : Array Block} {src : Array Piece} (h : splitOk n bs cs src = true) :
    SplitOk n bs cs src := by
  unfold splitOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun b B hB => ?_, fun k C b i hC hs => ?_, fun k C b i hC hs => ?_, fun k C hC => ?_, fun b B hB => ?_⟩
  · obtain ⟨⟨h3, h4⟩, _⟩ := h1 b (lt_of_get hB)
    rw [hB] at h4
    cases hC : cs[b]? with
    | none => rw [hC] at h4; cases h4
    | some C => rw [hC] at h4; exact ⟨h3, C, rfl, Option.some.inj h4⟩
  · have h3 := h2 k (lt_of_get hC)
    rw [hC, hs] at h3
    dsimp only at h3
    unfold partOk at h3
    cases hB : bs[b]? with
    | none => rw [hB] at h3; cases h3
    | some B =>
      rw [hB] at h3
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h3
      refine ⟨B, rfl, h3.1, h3.2.imp_right fun h4 => ?_⟩
      split at h4
      · rename_i I t hI ht
        obtain ⟨h5, h6, h7⟩ := of_decide_eq_true h4
        exact ⟨I, t.blk, cs[t.blk], hI, by rw [ht, ← h5], Array.getElem?_eq_getElem h6, h7⟩
      · cases h4
  · have h3 := h2 k (lt_of_get hC)
    rw [hC, hs] at h3
    dsimp only at h3
    unfold siteOk at h3
    split at h3
    · cases h3
    · rename_i I hI
      obtain ⟨B, hB, hI⟩ := Option.bind_eq_some_iff.mp hI
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
      obtain ⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h3
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h4
      exact ⟨B, I, g, hB, hI, hg, Array.eq_empty_of_size_eq_zero h5, h6, h7, h8, h9⟩
  · have h3 := h2 k (lt_of_get hC)
    rw [hC] at h3
    cases hs : src[k]? with
    | none => rw [hs] at h3; cases h3
    | some s => exact ⟨s, rfl⟩
  · obtain ⟨_, h3⟩ := h1 b (lt_of_get hB)
    rw [hB] at h3
    have h3 : lowBlock n bs.size B = true := by simpa using h3
    unfold lowBlock at h3
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h3
    exact ⟨h3.1.1, h3.1.2, h3.2⟩

structure Bits where
  next : Nat
  fresh : Nat
  out : List (Nat × Block × Piece)

def cutInsts (tys : FnId → List Ty) (b : Bid) (term : Ir.Term) : List Inst → Nat → Nat → Array Inst → List (Vid × Ty) → Nat →
    Bits → Bits
  | [], _, start, acc, ps, cur, st => { st with out := (cur, ⟨ps, acc, term⟩, .part b start) :: st.out }
  | I :: rest, i, start, acc, ps, cur, st =>
    match I.op with
    | .call g =>
      let k := st.next
      let qs := ((List.range I.args.length).map (st.fresh + ·)).zip (tys g ++ List.replicate I.args.length 0)
      let res := match I.res, I.ty with | some r, some t => [(r, t)] | _, _ => []
      let wait := .switch (.int 0 none) [(1, ⟨k + 1, res.map fun p => .int 0 (some p.2)⟩)] ⟨k, qs.map fun p => .val p.1⟩
      cutInsts tys b term rest (i + 1) (i + 1) #[] res (k + 1)
        { next := k + 2, fresh := st.fresh + I.args.length,
          out := (k, ⟨qs, #[], wait⟩, .site b i) :: (cur, ⟨ps, acc, .br ⟨k, I.args⟩⟩, .part b start) :: st.out }
    | _ => cutInsts tys b term rest (i + 1) start (acc.push I) ps cur st

def topOp (n : Nat) : Opnd → Nat
  | .val v => max n (v + 1)
  | _ => n

def topVid (bs : Array Block) : Nat :=
  bs.foldl (fun n b =>
    let n := b.params.foldl (fun n p => max n (p.1 + 1)) n
    let n := b.insts.foldl (fun n i => i.args.foldl topOp ((i.res.map fun r => max n (r + 1)).getD n)) n
    ((termOpnds b.term) ++ (termTargets b.term).flatMap (·.args)).foldl topOp n) 0

def split (tys : FnId → List Ty) (bs : Array Block) : Array Block × Array Piece :=
  let st := bs.foldl (fun (p : Nat × Bits) b => (p.1 + 1, cutInsts tys p.1 b.term b.insts.toList 0 0 #[] b.params p.1 p.2))
    (0, { next := bs.size, fresh := topVid bs, out := [] })
  let bits := st.2
  let cs := bits.out.foldl (fun (a : Array Block) x => a.setIfInBounds x.1 x.2.1) (Array.replicate bits.next ⟨[], #[], .unreachable⟩)
  let src := bits.out.foldl (fun (a : Array Piece) x => a.setIfInBounds x.1 x.2.2) (Array.replicate bits.next (.part 0 0))
  (cs, src)

def splitFn (M : Module) (f : FnId) : Option (Module × Array Block × Array Piece) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body with
    | none => none
    | some bs =>
      let (cs, src) := split (fun g => ((M.head? g).map (·.params)).getD []) bs
      if splitOk (topVid bs) bs cs src then some (Leaf.Live.withBody M f g cs, cs, src) else none

theorem split_of {M M1 : Module} {f : FnId} {cs : Array Block} {src : Array Piece} (h : splitFn M f = some (M1, cs, src)) :
    ∃ n bs, M.body? f = some bs ∧ Split M M1 f n bs cs src ∧ M1.head? f = M.head? f ∧ M1.body? f = some cs := by
  unfold splitFn at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      dsimp only at h
      split at h
      · rename_i hok
        cases h
        have hlt : f < M.fns.size := by
          unfold Ir.Module.fn? at hg
          by_cases hl : f < M.fns.size
          · exact hl
          · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hg; cases hg
        have hnew : (Leaf.Live.withBody M f g (split (fun g => ((M.head? g).map (·.params)).getD []) bs).1).fn? f =
            some { g with body := some (split (fun g => ((M.head? g).map (·.params)).getD []) bs).1 } := by
          unfold Leaf.Live.withBody Ir.Module.fn?
          simp [hlt]
        refine ⟨topVid bs, bs, ?_, ⟨rfl, fun b => ?_, fun k => ?_, splitOk_sound hok⟩, ?_, ?_⟩
        · unfold Ir.Module.body?; rw [hg]; exact hbs
        · unfold Ir.Module.block? Ir.Module.body?; rw [hg]; simp [hbs]
        · unfold Ir.Module.block? Ir.Module.body?; rw [hnew]; rfl
        · unfold Ir.Module.head? at hnew ⊢; rw [hnew, hg]; rfl
        · unfold Ir.Module.body?; rw [hnew]; rfl
      · cases h

end Leaf.Split
