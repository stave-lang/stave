import Leaf.LowerInst

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image bytes_length bytes_get)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst image_iff gives quiet written)
open Ir.Wf (Sane solid rankAt inner)

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Tools} {r : Array Nat}

theorem store_less {T : Ir.Types} {t : Ir.Ty} {x : Ir.Val} {ws : List (BitVec 64)} {m m' m2 : Ir.Mem} {A : BitVec 64}
    (hi : Image (T.store t x) ws) (hsz : (T.lay t).size < 2 ^ 64) (hm : m.Less m') (hlive : m'.live = m.live) (l2 : m2.live = m'.live)
    (t2 : m2.thread = m'.thread) (o2 : ∀ p : BitVec 64, (∀ j, 0 ≤ j → j < (T.lay t).size → p ≠ A + BitVec.ofNat 64 j) → m2.byte p = m'.byte p)
    (b2 : ∀ i w, ws[i]? = some w → ∀ d, d < 8 → 0 + 8 * i + d < (T.lay t).size →
      m2.byte (A + BitVec.ofNat 64 (0 + 8 * i + d)) = some (UInt8.ofNat (byteAt w d).toNat)) :
    (m.write A (T.store t x)).Less m2 ∧ m2.live = (m.write A (T.store t x)).live := by
  have hl : (T.store t x).length = (T.lay t).size := Ir.store_length T t x
  have hlv : m2.live = (m.write A (T.store t x)).live := by rw [l2, hlive, A64Leaf.mem_live_write]
  refine ⟨⟨fun p b hb => ?_, fun q hq => by rw [hlv]; exact hq, by rw [t2, Leaf.Agg.write_thread]; exact hm.2.2⟩, hlv⟩
  by_cases hp : ∃ j, j < (T.lay t).size ∧ p = A + BitVec.ofNat 64 j
  · obtain ⟨j, hj, rfl⟩ := hp
    rw [A64Leaf.mem_byte_write_at _ _ _ _ (by rw [hl]; exact hj) (by rw [hl]; exact hsz)] at hb
    have hb' : (T.store t x)[j]? = some (some b) := by rw [List.getElem?_eq_getElem (by rw [hl]; exact hj), hb]
    have h1 := image_iff.mp hi
    rw [hl] at h1
    have hlt : j / 8 < ws.length := by omega
    have h2 := h1.2 j b hb' _ (List.getElem?_eq_getElem hlt)
    have h3 := b2 (j / 8) _ (List.getElem?_eq_getElem hlt) (j % 8) (by omega) (by omega)
    rw [show 0 + 8 * (j / 8) + j % 8 = j by omega] at h3
    rw [h3]
    unfold byteAt
    rw [h2, u8_back]
  · have hne : ∀ j, j < (T.lay t).size → p ≠ A + BitVec.ofNat 64 j := fun j hj he => hp ⟨j, hj, he⟩
    rw [A64Leaf.mem_byte_write_other _ _ _ _ (fun j hj => hne j (by rw [← hl]; exact hj))] at hb
    rw [o2 p fun j _ hj => hne j hj]
    exact hm.1 _ _ hb

theorem effect_ok (hK : K.Ok B.types) {D : Dict} {e e' : Ir.Env} {m m' : Ir.Mem} (R : Rel B.types D e e') {i : Ir.Inst}
    {as : List Arg} (ha : argsOf B.types D i.args i.tys = some as) (hrr : i.res = none) (hty : i.ty = none) {nm : Nat → Ir.Vid}
    (hi : ∀ i j, nm i = nm j → i = j) {N : Nat} (hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far nm N o) (hm : m.Less m') (hlive : m'.live = m.live)
    (hf : Leaf.Agg.Fits m) (hl : LoadOk B i e m) {js : List Ir.Inst} {n : Nat} (h : lowerEffect B.types K nm i as = some (js, n))
    (hn : n ≤ N) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Follows F B js i.site e' m' (fun _ _ => True) (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
  obtain ⟨hV, hvt⟩ := args_vals (F := F) R ha
  have hplain : ∀ {x : Mades}, plain B.types i as = some x → quiet i.op = true →
      i.op ≠ .slot ∧ Follows F B x.1 i.site e' m' (fun _ _ => True) (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
    intro x hp hg
    obtain ⟨js, os, n⟩ := x
    obtain ⟨p1, rfl, _⟩ := plain_parts hp
    refine ⟨Leaf.Agg.gives_slot (.inr hg), plain_follows R ha p1 (.inr hg) (fun h => ?_) hm hlive hl fill fun _ _ _ => trivial⟩
    rcases h with h | h <;> rw [h] at hg <;> cases hg
  unfold lowerEffect at h
  split at h
  · rename_i p a t os hop
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, he⟩ := h
      cases he
      exact hplain hx (by rw [hop]; rfl)
    · rename_i hns
      have hns : isScalarTy B.types t = false := by simpa using hns
      split at h
      · rename_i hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        refine ⟨by rw [hop]; nofun, ?_⟩
        generalize i.args.map (Ir.opnd F B e) = xs at hV ⊢
        cases hV with
        | @cons _ _ x0 _ h0 hr =>
        cases hr with
        | @cons _ _ x1 _ h1 hr =>
        cases hr
        obtain ⟨o, g1, g2⟩ := h0.one c2
        cases g1
        obtain ⟨ws, w1, w2⟩ := h1.many hns
        have hact : Ir.act F B m fill i.op i.ty i.tys [x0, x1] = Ir.storeAt B.types m x0.word t x1 := by
          rw [hop, hty, ← hvt] at *
          change (if B.types.param .store 0 (B.types.keysOf [some p, some t]) = true then _ else
            Ir.storeAt B.types m x0.word (B.types.pointee p) x1) = _
          rw [ite_eq_right (by rw [show B.types.param .store 0 (B.types.keysOf [some p, some t]) = false from c3]; decide), c1]
        rw [hact]
        unfold Ir.storeAt
        split
        · trivial
        · rename_i hr
          obtain ⟨e1, m2, d, _, l2, t2, o2, b2⟩ := stores_ok (F := F) (e0 := e') (e := e') (m := m') (A := x0.word) (ws := ws) hK hi c4 h hn
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hfar (p, [y]) (by simp) y (by simp)
              · exact hfar (t, os) (by simp) y hy) (fun _ _ => rfl) ⟨x0, g2, rfl⟩ w1
            (by unfold Leaf.Agg.Fits; rw [hlive]; exact hf) (Ir.Mem.reach_less hm hr)
          obtain ⟨a1, a2⟩ := store_less (m := m) w2 c4 hm hlive l2 t2 o2 b2
          exact .inl ⟨e1, m2, d, a1, a2, trivial⟩
      · cases h
  · split at h
    · rename_i hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨x, hx, he⟩ := h
      cases he
      exact hplain hx hg
    · cases h

theorem Follows.mono {js : List Ir.Inst} {site : Option Nat} {e : Ir.Env} {m : Ir.Mem} {Q Q' : Option Ir.Val → Ir.Env → Prop} {a : Ir.Act}
    (h : Follows F B js site e m Q a) (hQ : ∀ v e1 m2, Does F B js e m e1 m2 → Q v e1 → Q' v e1) : Follows F B js site e m Q' a := by
  cases a with
  | val v m1 =>
    rcases h with ⟨e1, m2, d, a1, a2, q⟩ | h
    · exact .inl ⟨e1, m2, d, a1, a2, hQ v e1 m2 d q⟩
    · exact .inr h
  | _ => exact h

theorem Has.keep {T : Ir.Types} {e e1 : Ir.Env} {a : Arg} {v : Ir.Val} (h : Has T e a v) (hk : ∀ o ∈ a.2, ev T e1 o = ev T e o) : Has T e1 a v := by
  refine ⟨h.ok, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨o, h1, h2⟩ := h.one hs
    exact ⟨o, h1, (hk o (by rw [h1]; exact List.mem_singleton_self o)).trans h2⟩
  · obtain ⟨ws, h1, h2⟩ := h.many hs
    exact ⟨ws, (List.map_congr_left hk).trans h1, h2⟩

theorem avoid_ev {T : Ir.Types} {e e1 : Ir.Env} {ws : List Ir.Vid} {os : List Ir.Opnd} (h : avoids ws os = true)
    (hk : ∀ v, v ∉ ws → e1.val v = e.val v) : ∀ o ∈ os, ev T e1 o = ev T e o := by
  intro o ho
  refine Leaf.Agg.ev_other fun v hv => hk v ?_
  have := List.all_eq_true.mp h o ho
  rw [hv] at this
  simpa using this

theorem look_mem {D : Dict} {v : Ir.Vid} {a : Arg} (h : look D v = some a) : ∃ p ∈ D, p.2 = a := by
  unfold look at h
  cases hf : D.find? (fun p => p.1 == v) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; cases h; exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩

theorem op_avoid {T : Ir.Types} {D : Dict} {ws : List Ir.Vid} (h : D.avoid ws = true) {t : Ir.Ty} {o : Ir.Opnd} {os : List Ir.Opnd}
    (ho : opOf T D t o = some os) : avoids ws os = true := by
  unfold opOf at ho
  split at ho
  · rename_i v
    split at ho
    · rename_i u xs hv
      split at ho
      · cases ho
        obtain ⟨p, hp, he⟩ := look_mem hv
        have := List.all_eq_true.mp h p hp
        rw [he] at this
        exact this
      · cases ho
    · cases ho
  · split at ho
    · cases ho; rfl
    · cases ho
  · cases ho

theorem args_avoid {T : Ir.Types} {D : Dict} {ws : List Ir.Vid} (h : D.avoid ws = true) : ∀ {os : List Ir.Opnd} {ts : List (Option Ir.Ty)}
    {as : List Arg}, argsOf T D os ts = some as → ∀ a ∈ as, avoids ws a.2 = true
  | [], [], _, h1 => by cases h1; nofun
  | [], _ :: _, _, h1 => by cases h1
  | _ :: _, [], _, h1 => by cases h1
  | _ :: _, none :: _, _, h1 => by cases h1
  | o :: os, some t :: ts, as, h1 => by
    simp only [argsOf] at h1
    split at h1
    · rename_i x xs h2 h3
      cases h1
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact op_avoid h h2
      · exact args_avoid h h3 a ha
    · cases h1

theorem avoid_far {nm : Nat → Ir.Vid} {n : Nat} {ws : List Ir.Vid} (hw : ∀ k, k < n → nm k ∈ ws) {os : List Ir.Opnd}
    (h : avoids ws os = true) : ∀ o ∈ os, Far nm n o := by
  intro o ho v hv k hk he
  have := List.all_eq_true.mp h o ho
  rw [hv] at this
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  exact this (by rw [he]; exact hw k hk)

theorem name_inj {C : Cfg} (h : 0 < C.base) (v : Ir.Vid) : ∀ i j, C.name v i = C.name v j → i = j := by
  intro i j he
  unfold Cfg.name at he
  have := Nat.eq_of_mul_eq_mul_left h (Nat.add_right_cancel he)
  omega

theorem names_mem {C : Cfg} {v : Ir.Vid} {n k : Nat} (h : k < n) : C.name v k ∈ C.names v n :=
  List.mem_map.mpr ⟨k, List.mem_range.mpr h, rfl⟩

theorem rel_kept {D : Dict} {e e' e1 : Ir.Env} {m m1 : Ir.Mem} {js : List Ir.Inst} (R : Rel B.types D e e') (hav : D.avoid (written js) = true)
    (d : Does F B js e' m e1 m1) : Rel B.types D e e1 := fun v a ha => by
  obtain ⟨p, hp, he⟩ := look_mem ha
  have := List.all_eq_true.mp hav p hp
  rw [he] at this
  exact (R v a ha).keep (avoid_ev this fun x hx => d.kept x hx)

theorem inst_ok {C : Cfg} (S : Sane B.types C.rank) (hK : C.tools.Ok B.types) (hbase : 0 < C.base) {D D' : Dict} {e e' : Ir.Env} {m m' : Ir.Mem}
    (R : Rel B.types D e e') {i : Ir.Inst} (hm : m.Less m') (hlive : m'.live = m.live) (hf : Leaf.Agg.Fits m) (hl : LoadOk B i e m)
    {js : List Ir.Inst} (h : lowerInst B.types C D i = some (js, D')) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ C.free (written js) = true ∧ Follows F B js i.site e' m' (fun v e1 => Rel B.types D' (e.set i.res v) e1)
      (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
  unfold lowerInst at h
  split at h
  · cases h
  · rename_i as ha
    split at h
    · rename_i rr t hrr hty
      split at h
      · rename_i hfine
        split at h
        · cases h
        · rename_i js' os n hlow
          split at h
          · rename_i hc
            cases h
            obtain ⟨c1, c2, c3, c4, c5⟩ := hc
            have hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far (C.name rr) n o := fun a hm =>
              avoid_far (fun k hk => List.mem_cons_of_mem _ (names_mem hk)) (args_avoid c1 ha a hm)
            obtain ⟨h1, h2⟩ := res_ok (F := F) S hK R ha hrr hty hfine (name_inj hbase rr) hfar hm hlive hf hl hlow (Nat.le_refl n) fill
            refine ⟨h1, c4, h2.mono fun v e1 m2 d q => ?_⟩
            obtain ⟨x, rfl, hx⟩ := q
            rw [hrr]
            intro w a hw
            unfold look at hw
            rw [List.find?_cons] at hw
            dsimp only at hw
            by_cases hwr : rr = w
            · subst hwr
              rw [beq_self_eq_true] at hw
              cases hw
              rw [show (e.set (some rr) (some x)).val rr = x from Option.some.inj (Leaf.Agg.ev_set (T := B.types))]
              exact hx
            · rw [beq_false_of_ne hwr] at hw
              rw [set_val (fun h => hwr h.symm)]
              exact rel_kept R c5 d w a hw
          · cases h
      · cases h
    · rename_i hrr hty
      split at h
      · cases h
      · rename_i js' n hlow
        split at h
        · rename_i hc
          cases h
          obtain ⟨c1, c4, c5⟩ := hc
          have hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far (C.name (C.base - 1)) n o := fun a hm =>
            avoid_far (fun k hk => names_mem hk) (args_avoid c1 ha a hm)
          obtain ⟨h1, h2⟩ := effect_ok (F := F) hK R ha hrr hty (name_inj hbase _) hfar hm hlive hf hl hlow (Nat.le_refl n) fill
          refine ⟨h1, c4, h2.mono fun v e1 m2 d _ => ?_⟩
          rw [hrr]
          exact rel_kept R c5 d
        · cases h
    · cases h

end Leaf.Lower
