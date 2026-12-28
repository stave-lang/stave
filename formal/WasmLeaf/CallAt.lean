import WasmLeaf.CallScope

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

theorem word_back (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section At

variable {P : Prog} {M : Ir.Module} {W : World} {f : FnId} {own : List Region} {θ : Env}

def EffAt (W : World) (M : Ir.Module) (own : List Region) (θ : Env) (fi : Ir.Frame) (m : Mem) : Eff → Prop
  | .ret a => ∃ v, Ir.Ends W M ⟨[fi], m⟩ [] (.ret v (m.close own)) ∧
      match a, v with | some a, some x => Is θ a.1 x a.2 | none, none => True | _, _ => False
  | .trap q st => Ir.Ends W M ⟨[fi], m⟩ [] (.trap q st m)
  | .store t ty v => ∃ (b : Ir.Block) (i : Ir.Inst) (x y : Val), M.block? fi.fn fi.blk = some b ∧ b.insts[fi.pos]? = some i ∧ i.op ≠ .slot ∧
      (∀ r, Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) =
        Ir.storeAt M.tab.types m x.word ty y) ∧ eval θ t = x.word ∧ Is θ v.1 y v.2
  | .call g res as => ∃ (b : Ir.Block) (i : Ir.Inst), M.block? fi.fn fi.blk = some b ∧ b.insts[fi.pos]? = some i ∧ i.op = .call g ∧
      i.res = res ∧ as.length = i.args.length ∧ Ars θ as (i.args.map (Ir.opnd W.toFixed M.tab fi.env))
  | .halt => ∃ as, Ir.Asks W M ⟨[fi], m⟩ [] (.sys .wasmUnreachable) as m
  | .cut blk env => ∃ fi', Leaf.Passes W M ⟨[fi], m⟩ [] ⟨[fi'], m⟩ ∧ Here fi.fn own θ ⟨blk, 0, env, []⟩ fi'

theorem opndsP_length {T : Types} {L : Where} {strs : Array (List UInt8)} {e : VEnv} : ∀ {os : List Ir.Opnd} {as : List Arg},
    opndsP T L strs e os = some as → as.length = os.length
  | [], as, h => by cases h; rfl
  | o :: os, as, h => by
    obtain ⟨a, _, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    rw [List.length_cons, List.length_cons, opndsP_length h3]

theorem word_getD {a : Arg} {as : List Arg} {xs : List Val} (h : Ars θ (a :: as) xs) : Is θ a.1 (xs.getD 0 (.int 0)) a.2 := by
  cases xs with
  | nil => exact h.elim
  | cons x xs => exact h.1

theorem second_getD {a b : Arg} {as : List Arg} {xs : List Val} (h : Ars θ (a :: b :: as) xs) : Is θ b.1 (xs.getD 1 (.int 0)) b.2 := by
  cases xs with
  | nil => exact h.elim
  | cons x xs => cases xs with
    | nil => exact h.2.elim
    | cons y ys => exact h.2.1

structure Moved (P : Prog) (W : World) (M : Ir.Module) (f : FnId) (own : List Region) (θ : Env) (g : Memory) (fi : Ir.Frame) (m : Mem)
    (k k' : Know) (p' : Pt) : Prop where
  run : ∃ fi', Ir.Runs W M ⟨[fi], m⟩ [] ⟨[fi'], m⟩ ∧ Here f own θ p' fi'
  knows : Knows θ g k'
  same : k'.ver = k.ver ∧ k'.need = k.need ∧ k'.offs = k.offs ∧ k'.cap = k.cap ∧ k'.atoms = k.atoms

def GoOk (P : Prog) (W : World) (M : Ir.Module) (f : FnId) (own : List Region) (θ : Env) (g : Memory) (fi : Ir.Frame) (m : Mem)
    (k : Know) : Go → Prop
  | .to k' p' => Moved P W M f own θ g fi m k k' p'
  | .eff e => EffAt W M own θ fi m e
  | .wrong => ∃ q, Ir.Ends W M ⟨[fi], m⟩ [] (.wrong q)
  | .ask _ | .stop => True

variable {fi : Ir.Frame} {m : Mem} {g : Memory} {k : Know} {p : Pt} {b : Ir.Block}

theorem jumpTo_ok (hL : Placed P W) (H : Here f own θ p fi) {cuts : List Nat} {t : Ir.Target} (K : Knows θ g k)
    (hs : ∀ c, Ir.step W.toFixed M c ⟨[fi], m⟩ = Ir.jump W.toFixed M fi [] m t) :
    GoOk P W M f own θ g fi m k (jumpTo P M f cuts k p t) := by
  unfold jumpTo
  split
  · rename_i b as h1 h2
    have ha := opndsP_ok (F := W.toFixed) hL.fits H.env h2
    have he := bindP_ok (ps := b.params) ha H.env
    have hj : ∀ c, Ir.step W.toFixed M c ⟨[fi], m⟩ =
        .next ⟨[{ fi with blk := t.blk, pos := 0, env := Ir.bind b.params (t.args.map (Ir.opnd W.toFixed M.tab fi.env)) fi.env }], m⟩ := by
      intro c
      rw [hs c]
      unfold Ir.jump
      rw [H.fn, h1]
    have hst : Ir.Step W M ⟨[fi], m⟩ [] _ := .silent (hj (filled fun _ => 0))
    dsimp only
    split
    · exact ⟨_, ⟨_, [], [], hst, .here _, rfl⟩, rfl, rfl, rfl, H.slots, he, bigNone⟩
    · exact ⟨⟨_, .one hst, H.fn, rfl, rfl, H.slots, he, H.big.bind _ _⟩, K, rfl, rfl, rfl, rfl, rfl⟩
  · trivial

theorem pickS_ok {it : IT} {x : Tm} {z : Int} (K : Knows θ g k) (hi : Any it) (hx : IsInt it θ x z) {d : Ir.Target} :
    ∀ {cs : List (Int × Ir.Target)} {t : Ir.Target}, pickS k.facts it x cs d = .inl t →
      ((cs.find? (·.1 == z)).map (·.2)).getD d = t
  | [], t, h => by cases h; rfl
  | (y, u) :: r, t, h => by
    unfold pickS at h
    split at h
    · rename_i hy
      dsimp only at h
      have e : eval θ (mkRel (wd it.bits) .eq x (lit it y)) = b2 (z == y) := rel_eq hi hx (lit_ok hy)
      rw [List.find?_cons]
      split at h
      · rename_i hd
        cases h
        have h1 := (decideT_eval K.facts hd).mpr rfl
        rw [e, b2_ne, beq_iff_eq] at h1
        rw [show ((y, u).1 == z) = true from beq_iff_eq.mpr h1.symm]
        rfl
      · rename_i hd
        have h1 : ¬ (eval θ (mkRel (wd it.bits) .eq x (lit it y)) ≠ 0) := fun h2 => by
          have := (decideT_eval K.facts hd).mp h2
          cases this
        rw [e, b2_ne, beq_iff_eq] at h1
        have h2 : ((y, u).1 == z) = false := by
          rw [beq_eq_false_iff_ne]
          exact fun h3 => h1 h3.symm
        rw [h2]
        exact pickS_ok K hi hx h
      · cases h
    · cases h

theorem term_ok (hL : Placed P W) (H : Here f own θ p fi) {cuts : List Nat} (K : Knows θ g k)
    (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = none) :
    GoOk P W M f own θ g fi m k (term P M f cuts k p b.term) := by
  have hs := fun c => at_term (W := W) (rest := []) (m := m) hb hi c
  unfold term
  split
  · rename_i t e
    exact jumpTo_ok hL H K fun c => by rw [hs c, e]; rfl
  · rename_i c t u e
    split
    · rename_i a h1
      split
      · rename_i x h2
        have h3 := cond_ok (opndP_ok (F := W.toFixed) hL.fits H.env h1) h2
        split
        · rename_i hd
          refine jumpTo_ok hL H K fun c' => ?_
          have := h3.mp ((decideT_eval K.facts hd).mpr rfl)
          rw [hs c', e]
          unfold Ir.stepTerm
          dsimp only
          rw [this]
          rfl
        · rename_i hd
          refine jumpTo_ok hL H K fun c' => ?_
          have h4 : ¬ (Ir.opnd W.toFixed M.tab fi.env c).isTrue = true := fun h5 => by
            have := (decideT_eval K.facts hd).mp (h3.mpr h5)
            cases this
          rw [hs c', e]
          unfold Ir.stepTerm
          dsimp only
          rw [ite_eq_right h4]
        · trivial
      · trivial
    · trivial
  · rename_i c cs d e
    split
    · rename_i a h1
      split
      · rename_i it x h2
        have h3 := scal_ok (opndP_ok (F := W.toFixed) hL.fits H.env h1) h2
        split
        · rename_i t h4
          refine jumpTo_ok hL H K fun c' => ?_
          rw [hs c', e]
          unfold Ir.stepTerm
          dsimp only
          rw [pickS_ok K h3.2 h3.1 h4]
        · trivial
        · trivial
      · trivial
    · trivial
  · rename_i e
    refine ⟨none, ⟨_, filled fun _ => 0, .here _, ?_⟩, trivial⟩
    rw [hs, e, ← H.slots]
    rfl
  · rename_i o e
    split
    · rename_i a h1
      refine ⟨some _, ⟨_, filled fun _ => 0, .here _, ?_⟩, opndP_ok (F := W.toFixed) hL.fits H.env h1⟩
      rw [hs, e, ← H.slots]
      rfl
    · trivial
  · rename_i e
    refine ⟨.unreachable, _, filled fun _ => 0, .here _, ?_⟩
    rw [hs, e]
    rfl

theorem slots_at {need : Nat} {offs : List (Nat × Nat)} {n : Nat} {o : Nat × Nat} (h : offs[n]? = some o) :
    (slotsAt θ need offs)[n]? = some ⟨BitVec.ofNat 64 ((θ.atom 0).toNat - need + o.1), o.2, .slot⟩ := by
  unfold slotsAt
  rw [List.getElem?_map, h]
  rfl

theorem inst_ok (hL : Placed P W) (H : Here f own θ p fi) (K : Knows θ g k) (A : Agree m g) (O : m.Ok) (S : own = slotsAt θ k.need k.offs)
    (Z : Clear θ k m) {i : Ir.Inst}
    (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) :
    (∃ q, Ir.Ends W M ⟨[fi], m⟩ [] (.wrong q)) ∨ GoOk P W M f own θ g fi m k (inst P M k p i) := by
  unfold inst
  dsimp only
  split
  · exact .inr trivial
  · rename_i as h1
    have ha := opndsP_ok (F := W.toFixed) hL.fits H.env h1
    split
    · exact .inr trivial
    · rename_i hp
      have hp : M.tab.types.param i.op (i.ty.getD 0) (keysOf M.tab.types i.tys) = false := by simpa using hp
      split
      · rename_i ho
        split
        · rename_i o h2
          split
          · rename_i h3
            refine .inr ⟨⟨_, .one (.silent (c := filled fun _ => 0) (?_ : _ = Ir.Out.next ⟨[fi.after i.res (some (.addr (BitVec.ofNat 64 ((θ.atom 0).toNat - k.need + o.1))))], m⟩)), H.keep (v := some _) ?_⟩, K, rfl, rfl, rfl, rfl, rfl⟩
            · unfold Ir.step
              dsimp only
              rw [hb]
              dsimp only
              rw [hi]
              dsimp only
              unfold Ir.stepInst
              rw [ite_eq_left ho, H.slots, S, H.pos, slots_at h2]
            · refine ⟨_, _, rfl, rfl, ?_⟩
              have hb := K.base
              have := frT_ok hb.1 hb.2.2 h3
              refine BitVec.eq_of_toNat_eq ?_
              rw [this, BitVec.toNat_ofNat]
              omega
          · exact .inr trivial
        · exact .inr trivial
      · exact .inr trivial
      · rename_i ho
        have h9 : ∃ k', Ir.step W.toFixed M (filled fun _ => 0) ⟨[fi], m⟩ =
            .ask (.sys .wasmUnreachable) (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) k' := by
          rw [at_inst hb hi (by rw [ho]; exact fun e => (nomatch e)), ho]
          exact ⟨_, rfl⟩
        obtain ⟨k', h9⟩ := h9
        exact .inr ⟨_, _, _, k', .here _, h9, rfl⟩
      · rename_i t ho
        have hne : i.op ≠ .slot := by rw [ho]; exact fun e => (nomatch e)
        have hv : ∀ r, Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) =
            .val (some ((M.tab.types.key (i.ty.getD 0)).val (W.table t).toNat)) m := by
          intro r
          rw [ho]
          rfl
        split
        · rename_i a h2 h3
          refine .inr ⟨⟨_, runs_inst (r := fun _ => 0) hb hi hne (hv _), H.keep (v := some _) ?_⟩, K, rfl, rfl, rfl, rfl, rfl⟩
          rw [hL.tables t a h2]
          obtain ⟨w, u, h4, h5⟩ := kind_ptr h3
          rcases h4 with h4 | h4 <;> rw [h4] <;> refine ⟨_, _, rfl, rfl, ?_⟩ <;> exact (word_back _).symm
        · rename_i a h2 h3
          refine .inr ⟨⟨_, runs_inst (r := fun _ => 0) hb hi hne (hv _), H.keep (v := some _) ?_⟩, K, rfl, rfl, rfl, rfl, rfl⟩
          rw [hL.tables t a h2]
          have h6 : (M.tab.types.key (i.ty.getD 0)).val ((BitVec.ofNat 64 a).toNat : Int) = .int (BitVec.ofNat 64 a).toNat := by
            obtain ⟨h4, _, _⟩ := kind_int h3
            rcases kind_key h3 with ⟨s, w, e⟩ | e <;> rw [e] <;> rfl
          rw [h6]
          refine ⟨_, _, rfl, rfl, ⟨?_, ?_⟩, .inr (.inr (.inr rfl))⟩
          · rw [fits_iff]
            unfold IT.lo IT.hi
            simp only [Bool.false_eq_true, ite_false, Int.reducePow]
            have := (BitVec.ofNat 64 a).isLt
            omega
          · show BitVec.ofNat 64 a = canon 64 _
            unfold canon
            rw [ite_eq_left rfl]
            exact (word_back _).symm
        · exact .inr trivial
      · rename_i h2
        exact .inr ⟨b, i, hb, hi, h2, rfl, opndsP_length h1, ha⟩
      · rename_i ho
        split
        · rename_i a sh h2
          split
          · rename_i t h3
            split
            · exact .inr trivial
            · rename_i hz
              have hz := Classical.not_not.mp hz
              split
              · rename_i r h4
                have hw := word_ok (word_getD ha) h3
                have hne : i.op ≠ .slot := by rw [ho]; exact fun e => (nomatch e)
                have hl : ∀ r, Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) =
                    Ir.loadAt M.tab.types m r (eval θ t) (i.ty.getD 0) := by
                  intro r
                  rw [ho, hw]
                  rfl
                cases hc : m.reach (eval θ t) (M.tab.types.lay (i.ty.getD 0)).size false with
                | some q =>
                  refine .inl ⟨q, wrong_inst (r := fun _ => 0) hb hi hne ?_⟩
                  rw [hl]
                  unfold Ir.loadAt
                  rw [hc]
                | none =>
                  have hpos : 0 < wide sh := by
                    cases sh with
                    | int it => rcases (kind_int h2).2.1 with e | e | e | e <;> (show 0 < it.bits / 8; rw [e]; decide)
                    | _ => exact Nat.zero_lt_succ _
                  rw [hz] at hc
                  have L := landed (Z.agree K.view O A) O hc hpos
                  obtain ⟨h5, h6⟩ := readS_ok h2 rfl h4 (by rw [K.view.size]; exact K.size) L
                  obtain ⟨z1, z2⟩ := Z.range O hc hpos
                  refine .inr ⟨⟨_, runs_inst (r := fun i => (θ.mem k.ver).get ((eval θ t).toNat + i)) hb hi hne ?_, H.keep (v := some _) h5⟩,
                    ⟨K.facts, ⟨K.view.size, K.view.get⟩, ?_, K.size, K.base, K.cells⟩, rfl, rfl, rfl, rfl, rfl⟩
                  · rw [hl]
                    unfold Ir.loadAt
                    rw [hz, hc]
                  · intro q hq
                    rcases List.mem_append.mp hq with hq | hq
                    · obtain ⟨y1, y2, y3⟩ := h6 q hq
                      have y4 := L.inside
                      rw [K.view.size] at y4
                      refine ⟨y1, by omega, by show k.cap ≤ _; omega, fun j hj => ?_⟩
                      have := z2 ((eval θ q.1).toNat + j - (eval θ t).toNat) (by omega)
                      rwa [show (eval θ t).toNat + ((eval θ q.1).toNat + j - (eval θ t).toNat) = (eval θ q.1).toNat + j by omega] at this
                    · exact K.spans q hq
              · exact .inr trivial
          · exact .inr trivial
        · exact .inr trivial
      · rename_i ho
        split
        · rename_i a v
          split
          · rename_i t h3
            refine .inr ⟨b, i, _, _, hb, hi, by rw [ho]; exact fun e => (nomatch e), fun r => ?_, word_ok (word_getD ha) h3, second_getD ha⟩
            rw [ho]
            rfl
          · exact .inr trivial
        · exact .inr trivial
      · rename_i h2 _ _ _ _ _ _
        split
        · exact .inr trivial
        · rename_i r h6
          have hs := opQ_ok (F := W.toFixed) hL.fits (m := m) (fill := fun _ => 0) h6 ha hp
          have hne : i.op ≠ .slot := fun e => h2 e
          obtain ⟨k1, k2⟩ := settle_ok K.facts hs
          split
          · rename_i ss h7
            obtain ⟨v, h8, h9⟩ := k1 ss h7
            refine .inr ⟨⟨_, runs_inst hb hi hne h8, H.keep ?_⟩, K, rfl, rfl, rfl, rfl, rfl⟩
            cases hr : r.1 with
            | none => rw [hr] at h9; have h9 : v = none := h9; subst h9; trivial
            | some sh => rw [hr] at h9; obtain ⟨x, rfl, h10⟩ := h9; exact h10
          · rename_i q h7
            exact .inr (ends_inst hb hi hne (k2 q h7))
          · exact .inr trivial
          · exact .inr trivial

theorem inext_ok (hL : Placed P W) (H : Here f own θ p fi) {cuts : List Nat} (K : Knows θ g k) (A : Agree m g) (O : m.Ok)
    (S : own = slotsAt θ k.need k.offs) (Z : Clear θ k m) :
    (∃ q, Ir.Ends W M ⟨[fi], m⟩ [] (.wrong q)) ∨ GoOk P W M f own θ g fi m k (inext P M f cuts k p) := by
  unfold inext
  split
  · exact .inr trivial
  · rename_i b hb
    rw [← H.fn, ← H.blk] at hb
    split
    · rename_i i hi
      rw [← H.pos] at hi
      exact inst_ok hL H K A O S Z hb hi
    · rename_i hi
      rw [← H.pos] at hi
      exact .inr (term_ok hL H K hb hi)

end At

end WasmLeaf.Path
