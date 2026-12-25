import IrElide.Told
set_option autoImplicit false

namespace Ir.Elide

open Checked (Init Reach)
open Calls (RowOut termWith)

section
variable {Z : Starts} {W : World} {A : Module}

theorem Seat.next {f : Frame} {e : Seen} {p : Nat} (h : Seat Z W A f e p) {k : Block} {i : Inst} (hb : A.block? f.fn f.blk = some k)
    (hi : k.insts[p]? = some i) {env' : Env} {e' : Seen} (gr : Grown e e') (fine' : ({ f with env := env', pos := p + 1 } : Frame).Fine A)
    (made : Inst.plain i = true → Made W.toFixed A.tab i f.env env')
    (pays : ∀ L c x bs, Closed Z W A L → Valid A L f.fn c x bs → Orig A f.fn c e f.env → ∀ g, Fits A f.fn c e' g → Paid (tabOf A c) bs g f.env env' i) :
    Seat Z W A { f with env := env', pos := p + 1 } e' (p + 1) := by
  obtain ⟨y, hy, hk⟩ := block_split hb
  have bound : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := by
    intro o ho v hv
    refine h.fine.bound k v hb ?_
    simp only [Block.usesAt, hi]
    exact List.mem_flatMap.mpr ⟨o, ho, hv⟩
  have mem : i ∈ k.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi
  refine ⟨fine', fun k' hk' => ?_, fun L c x bs hL V g hg => ?_, fun L c x bs V => ?_⟩
  · rw [show A.block? f.fn f.blk = some k from hb] at hk'; cases hk'
    exact (Array.getElem?_eq_some_iff.mp hi).1
  · obtain ⟨args, tr⟩ := h.tracks L c x bs hL V g (gr.fits hg)
    have hx := V.body
    rw [hy] at hx; cases hx
    exact ⟨args, Tracks.inst (f := { f with pos := p }) (f' := { f with env := env', pos := p + 1 }) (F := W.toFixed) V.model rfl hy hk hi h.fine tr fine' rfl
      (made (V.model.plain _ _ hk i mem)) (pays L c y bs hL V (h.orig L c y bs V) g hg)⟩
  · have hx := V.body
    rw [hy] at hx; cases hx
    exact gr.orig ((h.orig L c y bs V).inst V hk hi (made (V.model.plain _ _ hk i mem)) bound)

theorem term_succ {T : Tab} {x : Array Block} {k : Term} {u : Checked.Term} (h : T.term x k = some u) {F : Fixed} {B : Tables} {env : Env} {t : Target}
    (hp : k.pick F B env = some t) : t.blk ∈ u.succs := by
  have at_ : ∀ {t : Target} {q}, T.target x t = some q → q.1 = t.blk := by
    intro t q h
    unfold Tab.target at h
    split at h
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  cases k with
  | br t' =>
    cases hp
    obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [Checked.Term.succs, at_ h1]
  | cbr c a d =>
    simp only [Term.pick, Option.some.injEq] at hp
    simp only [Tab.term] at h
    have : t = a ∨ t = d := by split at hp <;> subst hp <;> simp
    split at h
    · rename_i q r h1 h2
      have e1 := at_ h1
      have e2 := at_ h2
      split at h
      · split at h <;> cases h <;> rcases this with rfl | rfl <;> simp [Checked.Term.succs, e1, e2]
      · cases h; rcases this with rfl | rfl <;> simp [Checked.Term.succs, e1, e2]
    · cases h
  | switch c cs d =>
    simp only [Term.pick, Option.some.injEq] at hp
    obtain ⟨qs, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    have mem : t ∈ cs.map (·.2) ++ [d] := by
      cases hf : cs.find? (·.1 == (opnd F B env c).toInt) with
      | none => rw [hf] at hp; simp at hp; simp [hp]
      | some p => rw [hf] at hp; simp at hp; subst hp; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
    obtain ⟨n, h2⟩ := List.getElem?_of_mem mem
    obtain ⟨q, h3, h4⟩ := (mapM_get h1).2 n t h2
    simp only [Checked.Term.succs, List.mem_map]
    exact ⟨q, List.mem_of_getElem? h3, at_ h4⟩
  | ret => cases hp
  | unreachable => cases hp

theorem Valid.leaves {L : List Oath} {fn : FnId} {c : Sight} {x : Array Block} {bs : List Checked.Block} (V : Valid A L fn c x bs) {n : Nat} {k b : Block} {t : Target}
    {F : Fixed} {env env' : Env} (hk : x[n]? = some k) (hp : k.term.pick F A.tab env' = some t) (hb : x[t.blk]? = some b) {vs : List Val} {q : Vid} (hq : q ∈ c.roots) :
    (bind b.params vs env)[q]? = env[q]? := by
  obtain ⟨u, h1, hB⟩ := V.model.block hk
  obtain ⟨u', h2, hB'⟩ := V.model.block hb
  have ne : t.blk ≠ 0 := by
    intro e0
    have := V.model.wf.noEntryPred n (Checked.lt_of_get hB)
    rw [Checked.blockAt_of hB] at this
    exact this (e0 ▸ term_succ h1 hp)
  refine bind_notin _ _ _ fun h => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨n, hn⟩ := V.root_def hq
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hr
  have same := V.model.wf.uniqueDef r.1 _ (.param t.blk m) hn ⟨Checked.lt_of_get hB', by
    rw [Checked.blockAt_of hB']; show (b.params.map (·.1))[m]? = _; rw [List.getElem?_map, hm]; rfl⟩
  exact ne (Checked.Site.param.inj same).1.symm

theorem Seat.jump {f : Frame} {e : Seen} (h : Seat Z W A f e f.pos) {k b : Block} {t : Target} (hk : A.block? f.fn f.blk = some k)
    (hi : f.pos = k.insts.size) (hp : k.term.pick W.toFixed A.tab f.env = some t) (hb : A.block? f.fn t.blk = some b)
    (fine' : (f.goto W.toFixed A.tab t b).Fine A) : Seat Z W A (f.goto W.toFixed A.tab t b) e 0 := by
  obtain ⟨y, hy, hk⟩ := block_split hk
  have hb' : y[t.blk]? = some b := by simpa only [Module.block?, hy, Option.bind_some] using hb
  refine ⟨fine', fun _ _ => Nat.zero_le _, fun L c x bs hL V g hg => ?_, fun L c x bs V => ?_⟩
  · obtain ⟨args, tr⟩ := h.tracks L c x bs hL V g hg
    have hx := V.body
    rw [show (f.goto W.toFixed A.tab t b).fn = f.fn from rfl, hy] at hx; cases hx
    exact ⟨args, Tracks.jump V.model rfl hy hk hi h.fine tr hp hb' fine'⟩
  · have hx := V.body
    rw [show (f.goto W.toFixed A.tab t b).fn = f.fn from rfl, hy] at hx; cases hx
    have O := h.orig L c y bs V
    refine ⟨fun q hq => (V.leaves hk hp hb' hq).trans (O.roots q hq), fun a j g w h3 h4 h5 => ?_⟩
    obtain ⟨_, g', _, h6⟩ := V.fields a j h3
    have out : (f.goto W.toFixed A.tab t b).env[a]? = f.env[a]? :=
      bind_notin _ _ _ fun h => by obtain ⟨r, r1, r2⟩ := List.mem_map.mp h; exact (h6 _ _ hb').1 r r1 r2
    rw [out] at h5
    exact O.fields a j g w h3 h4 h5

theorem Seat.enter {f : Frame} {b : Block} {as : List Val} (hb : A.block? f.fn 0 = some b) (h0 : f.blk = 0) (he : f.env = bind b.params as ∅)
    (hl : b.params.length ≤ as.length) (fine : ({ f with pos := 0 } : Frame).Fine A) : Seat Z W A f ⟨f.env, []⟩ 0 := by
  obtain ⟨y, hy, hk⟩ := Option.bind_eq_some_iff.mp hb
  refine ⟨fine, fun _ _ => Nat.zero_le _, fun L c x bs hL V g hg => ?_, fun L c x bs V => ⟨fun p hp => rfl, fun a j g w h1 h2 h3 => ?_⟩⟩
  · have hx := V.body
    rw [hy] at hx; cases hx
    rw [h0]
    exact ⟨_, V.model.enter (f := { f with pos := 0 }) rfl hy fine hk he hl⟩
  · have hx := V.body
    rw [hy] at hx; cases hx
    obtain ⟨_, g', _, h4⟩ := V.fields a j h1
    rw [he, bind_notin _ _ _ fun h => by obtain ⟨r, r1, r2⟩ := List.mem_map.mp h; exact (h4 _ _ hk).1 r r1 r2] at h3
    simp at h3

structure Pending (Z : Starts) (W : World) (A : Module) (d : Dest) (q : FnId) (e : Seen) (w : Frame) (v : Seen) : Prop where
  log : ∀ r ∈ e.log, r ∈ v.log
  call : ∃ p k i st as, w.pos = p + 1 ∧ A.block? w.fn w.blk = some k ∧ k.insts[p]? = some i ∧ d = dest i.res st ∧ Seat Z W A w v p ∧
    (∃ m fill, act W.toFixed A.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab w.env)) = .call q as st) ∧
    ∃ b, A.block? q 0 = some b ∧ e.env = bind b.params as ∅ ∧ b.params.length ≤ as.length

inductive Stack (Z : Starts) (W : World) (A : Module) : Dest → FnId → Seen → List Frame → List Seen → Prop
  | nil {d q e} : Stack Z W A d q e [] []
  | cons {d q e w v ws vs} : Pending Z W A d q e w v → Stack Z W A w.dest w.fn v ws vs → Stack Z W A d q e (w :: ws) (v :: vs)

theorem Pending.saw {d : Dest} {q : FnId} {e v : Seen} {w : Frame} (h : Pending Z W A d q e w v) (l : List Glance) :
    Pending Z W A d q (e.saw l) w (v.saw l) := by
  obtain ⟨h1, p, k, i, st, as, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨fun r hr => ?_, p, k, i, st, as, a1, a2, a3, a4, a5.grow (v.saw_grown l), a6, a7⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (h1 r hr)
  · exact List.mem_append_right _ hr

theorem Stack.saw {d : Dest} {q : FnId} {e : Seen} {ws : List Frame} {vs : List Seen} (h : Stack Z W A d q e ws vs) (l : List Glance) :
    Stack Z W A d q (e.saw l) ws (vs.map (Seen.saw l)) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.saw l) ih

def Told (Z : Starts) (W : World) (A : Module) (s : State) (G : List Seen) : Prop :=
  ∃ f rest e vs, s.frames = f :: rest ∧ G = e :: vs ∧ Seat Z W A f e f.pos ∧ Stack Z W A f.dest f.fn e rest vs

theorem notes_same {F : Fixed} {s t : State} {G : List Seen} (h : s.frames.length = t.frames.length) :
    notes F A s t G = G.map (Seen.saw (glances F A s t)) := by
  unfold notes; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem notes_push {F : Fixed} {s t : State} {G : List Seen} (h : s.frames.length < t.frames.length) : notes F A s t G = arrived t :: G := by
  unfold notes; rw [ite_eq_left h]

theorem notes_pop {F : Fixed} {s t : State} {G : List Seen} (h : t.frames.length < s.frames.length) : notes F A s t G = G.tail := by
  unfold notes; rw [ite_eq_right (by omega), ite_eq_left h]

theorem Told.same {s : State} {G : List Seen} (h : Told Z W A s G) {f g : Frame} {rest : List Frame} (hs : s.frames = f :: rest) {t : State}
    (ht : t.frames = g :: rest) (hd : g.dest = f.dest) (hf : g.fn = f.fn)
    (seat : ∀ e, Seat Z W A f e f.pos → Seat Z W A g (e.saw (glances W.toFixed A s t)) g.pos) : Told Z W A t (notes W.toFixed A s t G) := by
  obtain ⟨f', rest', e, vs, h1, rfl, h2, h3⟩ := h
  rw [hs] at h1; cases h1
  refine ⟨g, rest, e.saw (glances W.toFixed A s t), vs.map (Seen.saw (glances W.toFixed A s t)), ht, ?_, seat e h2, ?_⟩
  · rw [notes_same (by rw [hs, ht]; rfl)]; rfl
  · rw [hd, hf]; exact h3.saw _

theorem new_of {i : Inst} {env env' : Env} {f : Frame} {k : Block} (hk : A.block? f.fn f.blk = some k) {p : Nat} (hi : k.insts[p]? = some i)
    (made : Inst.plain i = true → Made W.toFixed A.tab i env env') (fine : ({ f with env := env', pos := p + 1 } : Frame).Fine A)
    {T : Tab} {x : Array Block} {bs : List Checked.Block} (H : Modelled T x bs) (hx : A.body? f.fn = some x) (hT : T.B = A.tab) :
    ∀ r, i.res = some r → ∃ w t, env'[r]? = some w ∧ i.ty = some t ∧ Checked.ValOk (T.mod bs) (cls A.tab.types t) (absV w) := by
  intro r hr
  have mem : i ∈ k.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi
  have hkx : x[f.blk]? = some k := by simpa only [Module.block?, hx, Option.bind_some] using hk
  have plain := H.plain _ _ hkx i mem
  have hw : ∃ w, env'[r]? = some w := by
    rcases (made plain).kept plain with ⟨h, _⟩ | ⟨r', w, h, rfl⟩
    · rw [hr] at h; cases h
    · rw [hr] at h; cases h; exact ⟨w, by rw [Env.get_insert]; simp⟩
  obtain ⟨w, hw⟩ := hw
  simp only [Inst.plain, hr, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at plain
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp plain.1
  have hd := def_inst mem hr ht
  obtain ⟨u, h1, h2⟩ := H.bindOk (f := { f with env := env', pos := p + 1 }) hT hx fine hkx hd hw
  rw [show (progOf T bs).fn = T.fn bs from rfl, H.has hkx hd, hT] at h1
  cases h1
  exact ⟨w, t, hw, ht, h2⟩

theorem Seat.same {f : Frame} {e : Seen} (h : Seat Z W A f e f.pos) {k : Block} {i : Inst} (hb : A.block? f.fn f.blk = some k)
    (hi : k.insts[f.pos]? = some i) {env' : Env} (fine' : ({ f with env := env', pos := f.pos + 1 } : Frame).Fine A)
    (made : Inst.plain i = true → Made W.toFixed A.tab i f.env env')
    (ext : ∀ q, i.op = .call q → A.body? q = none ∧ Passed A W.toFixed { f with env := env', pos := f.pos + 1 }) :
    Seat Z W A { f with env := env', pos := f.pos + 1 } (e.saw (glance W.toFixed A i f.env env')) (f.pos + 1) := by
  refine h.next hb hi (e.saw_grown _) fine' made fun L c x bs hL V O g hg => ?_
  by_cases hq : ∃ q, i.op = .call q
  · obtain ⟨q, hq⟩ := hq
    obtain ⟨none_, pass⟩ := ext q hq
    have plain : Inst.plain i = true := by
      have hkx : x[f.blk]? = some k := by simpa only [Module.block?, V.body, Option.bind_some] using hb
      exact V.model.plain _ _ hkx i (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi)
    have no : ∀ w ∈ L, w.fn ≠ q := by
      rintro w hw rfl
      obtain ⟨y, _, V', _⟩ := sworn_ok (hL w hw).1
      rw [V'.body] at none_; cases none_
    refine paid_call (F := W.toFixed) (o := i.res.bind fun r => (env'[r]?).map absV) V hq (fun fresh k' hk v hv => ?_)
      (fun w hw e => absurd e (no w hw)) (fun w hw e => absurd e (no w hw)) fun r hr => ?_
    · refine pass f.pos k i q rfl hb hi hq fresh k' hk v ?_
      rw [fresh_args fresh ((made plain).kept plain)]; exact hv
    · obtain ⟨w, _, w1, _⟩ := new_of hb hi made fine' V.model V.body rfl r hr
      exact ⟨w, w1, by simp only [hr, Option.bind_some, w1, Option.map_some]⟩
  · by_cases hl : i.op = .load
    · exact paid_load V O hl (new_of hb hi made fine' V.model V.body rfl) hg
    · exact paid_other (fun q h => hq ⟨q, h⟩) hl

theorem Seat.back {f w : Frame} {e v : Seen} {k b : Block} {i : Inst} {p : Nat} {o : Option Opnd} {rest : List Frame} {s : State} {G : List Seen} {st : Bool} {as : List Val}
    (hW : Watched Z W A s G) (hs : s.frames = f :: rest) (hG : G.head? = some e) (h : Seat Z W A f e f.pos) (hk : A.block? f.fn f.blk = some k)
    (hn : f.pos = k.insts.size) (ho : k.term = .ret o) (log : ∀ r ∈ e.log, r ∈ v.log) (hb : A.block? w.fn w.blk = some b) (hi : b.insts[p]? = some i)
    (hd : f.dest = dest i.res st) (hw : Seat Z W A w v p)
    (call : ∃ m fill, act W.toFixed A.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab w.env)) = .call f.fn as st)
    {b0 : Block} (h0 : A.block? f.fn 0 = some b0) (he : e.env = bind b0.params as ∅) (hl : b0.params.length ≤ as.length)
    (fine' : ({ w with env := give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)), pos := p + 1 } : Frame).Fine A)
    (pass : Passed A W.toFixed { w with env := give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)), pos := p + 1 }) :
    Seat Z W A { w with env := give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)), pos := p + 1 } v (p + 1) := by
  obtain ⟨m, fill, call⟩ := call
  have split : i.res = none ∧ give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)) = w.env ∨
      ∃ r x, i.res = some r ∧ give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)) = w.env.insert r x := by
    rw [hd]
    cases i.res with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => cases st <;> exact .inr ⟨r, _, rfl, rfl⟩
  have made : Made W.toFixed A.tab i w.env (give w.env f.dest (o.map (opnd W.toFixed A.tab f.env))) := .open call (by simp) (by simp) (by simp) split
  refine hw.next hb hi ⟨rfl, fun _ h => h⟩ fine' (fun _ => made) fun L c x bs hL V O g hg => ?_
  by_cases hq : ∃ q, i.op = .call q
  case neg =>
    refine paid_other (fun q h => hq ⟨q, h⟩) fun hl => ?_
    rw [hl] at call
    unfold act at call
    dsimp only at call
    split at call
    · unfold Fixed.lanes at call; simp only [Op.mayTrap] at call; cases call
    · unfold loadAt at call; split at call <;> cases call
  obtain ⟨q, hq⟩ := hq
  rw [act_op hq] at call
  cases call
  have ho' : ∀ o', o = some o' → ∀ w ∈ o'.uses, (f.env[w]?).isSome := by
    intro o' e' w hw
    refine h.fine.bound k w hk ?_
    simp only [Block.usesAt, hn, Array.getElem?_size, ho, Term.uses, e']
    simpa using hw
  obtain ⟨y, hy, hky⟩ := block_split hk
  have said : ∀ ol ∈ L, ol.fn = f.fn → (∀ g', Fits A f.fn ol.sight e g' → ∃ args, (∀ n, n < ol.sight.roots.length →
      args[n]? = ((i.args.map (opnd W.toFixed A.tab w.env)).map absV)[n]?) ∧ Gave ol args g' (o.map fun v => absV (opnd W.toFixed A.tab f.env v))) ∧
      (∃ g', Fits A f.fn ol.sight e g') ∧ (∀ r ∈ ol.rows, inside ol.sight.roots.length r = true) ∧ ∀ g, ol.gets = some g → ol.sight.places = [g] := by
    intro ol hol e1
    obtain ⟨x', bs', V', sw, ins, plc⟩ := sworn_ok (hL ol hol).1
    rw [e1] at V'
    refine ⟨fun g' hg' => ?_, fits_some hW (k := 0) (by rw [hs]; rfl) (by rw [← List.head?_eq_getElem?]; exact hG) V' (hL ol hol).2, ins, plc⟩
    obtain ⟨args, tr⟩ := h.tracks L ol.sight x' bs' hL V' g' hg'
    have hx' := V'.body
    rw [hy] at hx'; cases hx'
    rw [hn] at tr
    refine ⟨args, fun n hn' => ?_, sw W.toFixed f.blk k o g' args f.env hky ho tr ho'⟩
    obtain ⟨b1, r1, r2⟩ := V'.first
    have : b1 = b0 := by
      simp only [Module.block?, hy, Option.bind_some, r1, Option.some.injEq] at h0; exact h0
    subst this
    obtain ⟨a1, _⟩ := Tracks.given tr V'.model r1
    rw [r2, List.length_map] at hn'
    have hq1 := List.getElem?_eq_getElem hn'
    have hq2 := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hn' hl)
    have root := (h.orig L ol.sight y bs' V').roots (b1.params[n]).1 (by rw [r2]; exact List.mem_map_of_mem (List.getElem_mem hn'))
    rw [he, bind_get _ _ _ (V'.model.nodup r1) hq1 hq2] at root
    rw [a1, List.getElem?_map, hq1, List.getElem?_map, hq2]
    simp only [Option.map_some, val_get root]
  refine paid_call (F := W.toFixed) (o := match o.map fun v => absV (opnd W.toFixed A.tab f.env v) with
      | some x => some x
      | none => i.res.map fun _ => .int 0) V hq (fun fresh k' hk v hv => ?_) (fun ol hol e1 r hr => ?_) (fun ol hol e1 pl hpl z n j a1 a2 a3 => ?_) fun r hr => ?_
  · exact pass p b i f.fn rfl hb hi hq fresh k' hk v (by rw [fresh_args fresh split]; exact hv)
  · obtain ⟨s1, ⟨g', s2⟩, s3, _⟩ := said ol hol e1
    obtain ⟨args, s4, s5⟩ := s1 g' s2
    have lt := inside_lt (s3 r hr)
    have row := RowOut.swap (fun h => s4 _ (lt.1 h)) (fun h => s4 _ (lt.2 h)) (s5.rows r hr)
    cases o with
    | some o' => exact row
    | none =>
      cases i.res with
      | none => exact row
      | some r' =>
        unfold RowOut at row ⊢
        have none_ : ∀ xs k i, termWith xs (some (.int 0)) k i = termWith xs none k i := by
          intro xs k i; simp [termWith, Checked.lenOf]
        simp only [Option.map_none, Option.map_some, none_] at row ⊢
        exact row
  · obtain ⟨s1, _, _, s3⟩ := said ol hol e1
    have pls := s3 pl hpl
    have fit : Fits A f.fn ol.sight e fun _ => g j := by
      intro j' q a z' h1 h2 h3
      rw [pls] at h1
      cases j' with
      | succ j' => simp at h1
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        refine hg j { pl with arg := n } a z' a3 ?_ (log _ h3)
        rw [V.at_ (q := { pl with arg := n }) a2]
        rw [← h2]
        have root := O.roots z (List.mem_of_getElem? a2)
        have : (i.args.map (opnd W.toFixed A.tab w.env))[pl.arg]? = some (w.env.val z) := by rw [List.getElem?_map, a1]; rfl
        unfold Seen.at at h2 ⊢
        rw [h0] at h2 ⊢
        simp only [Option.map_some, Option.bind_some] at h2 ⊢
        cases hp : b0.params[pl.arg]? with
        | none => rw [hp] at h2; cases h2
        | some u =>
          simp only [Option.map_some]
          have nd : (b0.params.map (·.1)).Nodup := by
            obtain ⟨x', bs', V', _⟩ := sworn_ok (hL ol hol).1
            rw [e1] at V'
            obtain ⟨b1, r1, r2⟩ := V'.first
            have : b1 = b0 := by
              have hx' := V'.body
              simp only [Module.block?, hx', Option.bind_some, r1, Option.some.injEq] at h0; exact h0
            subst this
            exact V'.model.nodup r1
          have got := bind_get b0.params _ ∅ nd hp this
          rw [← he] at got
          rw [val_get got]
          show some ((v.env.val z).word + _) = some ((w.env.val z).word + _)
          simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, root]
    obtain ⟨args, _, s5⟩ := s1 _ fit
    have := s5.read (by rw [hpl]; rfl)
    rw [this]
  · have e2 : f.dest = .reg r := by rw [hd, hr]; rfl
    rw [e2]
    cases o with
    | none => exact ⟨.int 0, by show ((w.env.insert r _)[r]?) = _; rw [Env.get_insert]; simp, by rw [hr]; rfl⟩
    | some o' => exact ⟨opnd W.toFixed A.tab f.env o', by show ((w.env.insert r _)[r]?) = _; rw [Env.get_insert]; simp, rfl⟩

theorem glances_at {F : Fixed} {s t : State} {f g : Frame} {rs ts : List Frame} {i : Inst} (hs : s.frames = f :: rs) (ht : t.frames = g :: ts)
    (hc : A.code f = some (.inl i)) : glances F A s t = glance F A i f.env g.env := by
  unfold glances; rw [hs, ht]; simp only [hc]

theorem glances_term {F : Fixed} {s t : State} {f : Frame} {rs : List Frame} {k : Term} (hs : s.frames = f :: rs)
    (hc : A.code f = some (.inr k)) : glances F A s t = [] := by
  unfold glances; rw [hs]; cases t.frames <;> simp [hc]

theorem Seen.saw_nil (e : Seen) : e.saw [] = e := by simp [Seen.saw]

theorem told_step {s t : State} {tr : List Event} {G : List Seen} (hA : Fine W A) (hW : Watched Z W A s G) (h : Told Z W A s G) (st : Step W A s tr t) :
    Told Z W A t (notes W.toFixed A s t G) := by
  have ht := hW.from_.reached.step st
  have fine := (hA.at ht).2
  have pass := (sound_reached ht).2
  obtain ⟨fs, n⟩ := s
  have told := h
  obtain ⟨f, rest, e, vs, hs, rfl, seat, stack⟩ := h
  cases hs
  have key : (∃ c, step W.toFixed A c ⟨f :: rest, n⟩ = .next t) ∨ ∃ c o as k r m, step W.toFixed A c ⟨f :: rest, n⟩ = .ask o as k ∧ t = k r m := by
    cases st with
    | silent h => exact .inl ⟨_, h⟩
    | outside h _ => exact .inr ⟨_, _, _, _, _, _, h, rfl⟩
  clear st
  cases hb : A.block? f.fn f.blk with
  | none =>
    have : ∀ c, step W.toFixed A c ⟨f :: rest, n⟩ = .fin (.wrong .stuck) := by intro c; unfold step; simp only [hb]
    rcases key with ⟨c, h⟩ | ⟨c, _, _, _, _, _, h, _⟩ <;> rw [this] at h <;> cases h
  | some b =>
  have cd := code_split hb
  cases hi : b.insts[f.pos]? with
  | some i =>
    rw [hi] at cd
    have stay : ∀ {env' : Env} {m : Mem}, t = ⟨{ f with env := env', pos := f.pos + 1 } :: rest, m⟩ → (Inst.plain i = true → Made W.toFixed A.tab i f.env env') →
        (∀ q, i.op = .call q → A.body? q = none) → Told Z W A t (notes W.toFixed A ⟨f :: rest, n⟩ t (e :: vs)) := by
      rintro env' m rfl made ext
      refine told.same rfl rfl rfl rfl fun e' se => ?_
      rw [glances_at rfl rfl cd]
      exact se.same hb hi (fine _ rfl) made fun q hq => ⟨ext q hq, pass _ rfl⟩
    have step_eq : ∀ c, step W.toFixed A c ⟨f :: rest, n⟩ = stepInst W.toFixed A c f rest n i := fun c => step_inst cd
    by_cases hs : i.op = .slot
    · have slot : ∀ c, step W.toFixed A c ⟨f :: rest, n⟩ = match f.slots[f.pos]? with
          | some r => .next ⟨f.after i.res (some (.addr r.base)) :: rest, n⟩
          | none => .fin (.wrong .stuck) := by
        intro c; rw [step_eq]; unfold stepInst; rw [ite_eq_left hs]; rfl
      rcases key with ⟨c, h⟩ | ⟨c, _, _, _, _, _, h, _⟩ <;> rw [slot] at h <;> split at h <;> cases h
      refine stay rfl (fun _ => .slot hs ?_) fun q hq => by rw [hs] at hq; cases hq
      cases i.res with
      | none => exact .inl ⟨rfl, rfl⟩
      | some r => exact .inr ⟨r, _, rfl, rfl⟩
    have acts : ∀ c, step W.toFixed A c ⟨f :: rest, n⟩ = stepAct A c f rest n i (act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env))) := by
      intro c; rw [step_eq]; unfold stepInst; rw [ite_eq_right hs]
    have out : ∃ c, (step W.toFixed A c ⟨f :: rest, n⟩ = .next t ∨ ∃ o as k r m, step W.toFixed A c ⟨f :: rest, n⟩ = .ask o as k ∧ t = k r m) := by
      rcases key with ⟨c, h⟩ | ⟨c, h⟩
      · exact ⟨c, .inl h⟩
      · exact ⟨c, .inr h⟩
    obtain ⟨c, h⟩ := out
    rw [acts] at h
    cases ha : act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) with
    | trap q => rw [ha] at h; rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
    | wrong q => rw [ha] at h; rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
    | val v m' =>
      rw [ha] at h
      rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
      exact stay rfl (fun _ => .val ha) fun q hq => by rw [act_op hq] at ha; cases ha
    | ask o' as' =>
      rw [ha] at h
      rcases h with h | ⟨_, _, _, r, m, h, rfl⟩ <;> cases h
      exact stay rfl (fun hp => .open ha (by simp) (by simp) (by simp) (set_split hp _ _ r)) fun q hq => by rw [act_op hq] at ha; cases ha
    | call q as st =>
      rw [ha] at h
      simp only [stepAct] at h
      split at h
      · rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
      split at h
      · rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
      rename_i x hx
      split at h
      · rename_i hn
        rcases h with h | ⟨_, _, _, r, m, h, rfl⟩ <;> cases h
        refine stay rfl (fun hp => .open ha (by simp) (by simp) (by simp) (set_split hp _ _ r)) fun q' hq => ?_
        rw [act_op hq] at ha; cases ha
        simp only [Module.body?, hx, Option.bind_some, hn]
      · split at h
        · split at h
          · rename_i fr m' he
            rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
            obtain ⟨b0, e1, e2, _, e4, _⟩ := enter_go he
            refine ⟨fr, f.after none none :: rest, ⟨fr.env, []⟩, e :: vs, rfl, ?_, ?_, ?_⟩
            · rw [notes_push (by simp)]; rfl
            · have ff := fine fr rfl
              have p0 : fr.pos = 0 := by rw [e4]
              rw [p0]
              refine Seat.enter (b := b0) (as := as) (by rw [e4]; exact e1) (by rw [e4]) (by rw [e4]) e2 ?_
              rw [← p0]; exact ff
            · refine .cons ⟨by simp, f.pos, b, i, st, as, rfl, hb, hi, by rw [e4], ⟨seat.fine, seat.le, seat.tracks, seat.orig⟩, ⟨n, c.fill, ?_⟩, b0, by rw [e4]; exact e1, by rw [e4], e2⟩ stack
              rw [e4]; exact ha
          · rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
          · rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
        · rcases h with h | ⟨_, _, _, _, _, h, _⟩ <;> cases h
  | none =>
    rw [hi] at cd
    have hn : f.pos = b.insts.size := Nat.le_antisymm (seat.le b hb) (Array.getElem?_eq_none_iff.mp hi)
    have term : ∀ c, step W.toFixed A c ⟨f :: rest, n⟩ = stepTerm W.toFixed A f rest n b.term := fun c => step_term cd
    simp only [term] at key
    cases hp : b.term.pick W.toFixed A.tab f.env with
    | some u =>
      rw [stepTerm_pick hp] at key
      cases hc : A.block? f.fn u.blk with
      | none =>
        rw [jump_none hc] at key
        rcases key with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
      | some d =>
        rw [jump_some hc] at key
        rcases key with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
        refine told.same rfl rfl rfl rfl fun e' se => ?_
        rw [glances_term rfl cd, Seen.saw_nil]
        exact se.jump hb hn hp hc (fine _ rfl)
    | none =>
      cases hr : b.term with
      | br => rw [hr] at hp; cases hp
      | cbr => rw [hr] at hp; cases hp
      | switch => rw [hr] at hp; cases hp
      | unreachable =>
        rw [hr] at key
        rcases key with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
      | ret o =>
        rw [hr] at key
        cases rest with
        | nil => rcases key with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
        | cons w rest =>
          rcases key with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> cases h
          cases stack with
          | cons pend tail =>
            obtain ⟨log, p, k, i, st, as, p1, p2, p3, p4, p5, p6, b0, p7, p8, p9⟩ := pend
            have same : ({ w with env := give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)) } : Frame) =
                { w with env := give w.env f.dest (o.map (opnd W.toFixed A.tab f.env)), pos := p + 1 } := by rw [← p1]
            refine ⟨_, rest, _, _, rfl, notes_pop (by simp), ?_, tail⟩
            have f' := fine _ rfl
            have q' := pass _ rfl
            rw [same] at f' q' ⊢
            exact Seat.back hW rfl rfl seat hb hn hr log p2 p3 p4 p5 p6 p7 p8 p9 f' q'

theorem told_watched {s : State} {G : List Seen} (hA : Fine W A) (h : Watched Z W A s G) : Told Z W A s G := by
  induction h with
  | step h st ih => exact told_step hA h ih st
  | start z a b c =>
    have hr := (Watched.start (W := W) z a b c).from_.reached
    unfold start at c
    split at c
    · rename_i fr m' he
      cases c
      obtain ⟨b0, e1, e2, _, e4, _⟩ := enter_go he
      have ff := (hA.at hr).2 fr rfl
      have p0 : fr.pos = 0 := by rw [e4]
      refine ⟨fr, [], ⟨fr.env, []⟩, [], rfl, rfl, ?_, .nil⟩
      rw [p0]
      refine Seat.enter (b := b0) (by rw [e4]; exact e1) (by rw [e4]) (by rw [e4]) e2 ?_
      rw [← p0]; exact ff
    · cases c

structure Good (Z : Starts) (W : World) (A : Module) (f : Frame) : Prop where
  fine : f.Fine A
  tracks : ∀ L c x bs, Closed Z W A L → Valid A L f.fn c x bs → Clear Z W A c → ∃ g args, Tracks c.vows g (progOf (tabOf A c) bs) args f.env f.blk f.pos

theorem good_from {s : State} (hA : Fine W A) (h : From Z W A s) : ∀ f, s.frames.head? = some f → Good Z W A f := by
  intro f hf
  obtain ⟨G, hW⟩ := h.watched
  obtain ⟨f', rest, e, vs, hs, rfl, seat, _⟩ := told_watched hA hW
  rw [hs] at hf; cases hf
  refine ⟨seat.fine, fun L c x bs hL V hc => ?_⟩
  obtain ⟨g, hg⟩ := fits_some hW (k := 0) (by rw [hs]; rfl) rfl V hc
  exact ⟨g, seat.tracks L c x bs hL V g hg⟩

end

end Ir.Elide
