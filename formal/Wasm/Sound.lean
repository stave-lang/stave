import Wasm.Safe
import Wasm.Run

set_option autoImplicit false

namespace Wasm

theorem one_value {vs : List Value} {a : ValTy} (h : vs.map Value.type = [a]) : ∃ v, vs = [v] ∧ v.type = a := by
  match vs, h with
  | [v], h => exact ⟨v, rfl, by simpa using h⟩

theorem two_values {vs : List Value} {a b : ValTy} (h : vs.map Value.type = [a, b]) : ∃ v w, vs = [v, w] ∧ v.type = a ∧ w.type = b := by
  match vs, h with
  | [v, w], h => exact ⟨v, w, rfl, by simpa using h⟩

theorem three_values {vs : List Value} {a b c : ValTy} (h : vs.map Value.type = [a, b, c]) :
    ∃ u v w, vs = [u, v, w] ∧ u.type = a ∧ v.type = b ∧ w.type = c := by
  match vs, h with
  | [u, v, w], h => exact ⟨u, v, w, rfl, by simpa using h⟩

theorem type_i64 {v : Value} (h : v.type = .i64) : ∃ x, v = .i64 x := by cases v <;> first | exact ⟨_, rfl⟩ | cases h
theorem type_f32 {v : Value} (h : v.type = .f32) : ∃ x, v = .f32 x := by cases v <;> first | exact ⟨_, rfl⟩ | cases h
theorem type_f64 {v : Value} (h : v.type = .f64) : ∃ x, v = .f64 x := by cases v <;> first | exact ⟨_, rfl⟩ | cases h

theorem number_some {t : FltTy} {v : Value} (h : v.type = t.val) : ∃ n, t.number? v = some n := by
  cases t <;> cases v <;> first | exact ⟨_, rfl⟩ | cases h

theorem number_type {t : FltTy} {v : Value} {n : Nat} (h : t.number? v = some n) : v.type = t.val := by
  cases t <;> cases v <;> first | rfl | cases h

theorem value_type (t : FltTy) (n : Nat) : (t.value n).type = t.val := by cases t <;> rfl

def Gives (g : Option ValTy) (st : List Value) : Eff → Prop
  | .ok st' _ => ∃ r, st' = r ++ st ∧ r.map Value.type = g.toList
  | .trap _ => True
  | .ask _ k => ∀ v st' m, k v = some (st', m) → ∃ r, st' = r ++ st ∧ r.map Value.type = g.toList
  | .stuck _ => False

theorem gives_one {v : Value} {t : ValTy} {st : List Value} {m : Memory} (h : v.type = t) : Gives (some t) st (.ok (v :: st) m) :=
  ⟨[v], rfl, by simp [h]⟩

theorem gives_none {st : List Value} {m : Memory} : Gives none st (.ok st m) := ⟨[], rfl, rfl⟩

theorem result_gives (t : FltTy) (keeps loose : Bool) (n : Nat) (st : List Value) (m : Memory) :
    Gives (some t.val) st (t.result keeps loose n st m) := by
  unfold FltTy.result
  split
  · exact gives_one (value_type t n)
  · split
    · intro v st' m' h
      unfold FltTy.reply at h
      split at h
      · rename_i b hb
        split at h
        · cases h; exact ⟨[v], rfl, by simp [number_type hb]⟩
        · cases h
      · cases h
    · exact gives_one (value_type t n)

theorem cvt_gives {op : Cvt} {v : Value} (h : v.type = op.source) (h1 : op ≠ .demote) (h2 : op ≠ .promote) :
    ∃ w, op.eval v = some w ∧ w.type = op.target := by
  cases op with
  | demote => exact absurd rfl h1
  | promote => exact absurd rfl h2
  | convert t s u =>
    cases s <;> cases v <;> cases h <;> exact ⟨_, rfl, value_type t _⟩
  | truncSat to src u =>
    obtain ⟨n, hn⟩ := number_some (t := src) h
    cases to with
    | i32 => exact ⟨.i32 (src.sat u n), by simp only [Cvt.eval, hn, Option.map_some], rfl⟩
    | i64 => exact ⟨.i64 (src.sat u n), by simp only [Cvt.eval, hn, Option.map_some], rfl⟩
  | _ => cases v <;> cases h <;> exact ⟨_, rfl, rfl⟩

theorem vec_gives {v : Vec} {g : Sig} (h : (Instr.vec v).sig = some g) (most : Nat) (vs st : List Value) (m : Memory)
    (ht : vs.map Value.type = g.takes) : Gives g.gives st (plain most (.vec v) (vs ++ st) m) := by
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp : ∀ {out : List Value}, Pushed s.push st out → ∃ r, out = r ++ st ∧ r.map Value.type = s.push.toList := by
    intro out hp
    unfold Pushed at hp
    split at hp
    · rename_i t e
      obtain ⟨w, hw, rfl⟩ := hp
      exact ⟨[w], rfl, by rw [e]; simp [hw]⟩
    · rename_i e
      subst hp
      exact ⟨[], rfl, by rw [e]; rfl⟩
  have := Vec.exec_typed hs vs st m ht
  show Gives s.push st (v.exec (vs ++ st) m)
  cases he : v.exec (vs ++ st) m with
  | ok out m' => rw [he] at this; exact hp this.1
  | trap k => exact trivial
  | ask q k => rw [he] at this; exact fun w st' m' h => hp (this.2.1 w _ h).1
  | stuck w => rw [he] at this; exact this.elim

theorem plain_gives {i : Instr} {g : Sig} (h : i.sig = some g) (most : Nat) (vs st : List Value) (m : Memory)
    (ht : vs.map Value.type = g.takes) : Gives g.gives st (plain most i (vs ++ st) m) := by
  cases i with
  | nop => cases h; cases List.map_eq_nil_iff.mp ht; exact gives_none
  | i32Const | i64Const | f32Const | f64Const | memorySize => cases h; cases List.map_eq_nil_iff.mp ht; exact gives_one rfl
  | load op x =>
    simp only [Instr.sig] at h
    split at h
    · cases h
      obtain ⟨v, rfl, hv⟩ := one_value ht
      obtain ⟨a, rfl⟩ := type_i32 hv
      simp only [plain, List.cons_append, List.nil_append]
      split
      · exact gives_one (by cases op <;> rfl)
      · exact trivial
    · cases h
  | store op x =>
    simp only [Instr.sig] at h
    split at h
    · cases h
      obtain ⟨v, w, rfl, hv, hw⟩ := two_values ht
      obtain ⟨a, rfl⟩ := type_i32 hw
      have hn : ∃ n, op.number v = some n := by cases op <;> cases v <;> first | exact ⟨_, rfl⟩ | cases hv
      obtain ⟨n, hn⟩ := hn
      simp only [plain, List.cons_append, List.nil_append, hn]
      split
      · exact gives_none
      · exact trivial
    · cases h
  | memoryGrow =>
    cases h
    obtain ⟨v, rfl, hv⟩ := one_value ht
    obtain ⟨a, rfl⟩ := type_i32 hv
    intro v st' m' h
    cases v with
    | i32 r =>
      simp only [growTo] at h
      split at h
      · cases h; exact ⟨[.i32 r], rfl, rfl⟩
      · split at h
        · cases h; exact ⟨[.i32 r], rfl, rfl⟩
        · cases h
    | _ => cases h
  | memoryCopy | memoryFill =>
    cases h
    obtain ⟨u, v, w, rfl, h1, h2, h3⟩ := three_values ht
    obtain ⟨a, rfl⟩ := type_i32 h1
    obtain ⟨b, rfl⟩ := type_i32 h2
    obtain ⟨c, rfl⟩ := type_i32 h3
    simp only [plain, List.cons_append, List.nil_append]
    split
    · exact gives_none
    · exact trivial
  | eqz t =>
    cases h
    obtain ⟨v, rfl, hv⟩ := one_value ht
    cases t <;> cases v <;> cases hv <;> exact gives_one rfl
  | intRel t op =>
    cases h
    obtain ⟨v, w, rfl, hv, hw⟩ := two_values ht
    cases t <;> cases v <;> cases hv <;> cases w <;> cases hw <;> exact gives_one rfl
  | intUn t op =>
    cases h
    obtain ⟨v, rfl, hv⟩ := one_value ht
    cases t <;> cases v <;> cases hv <;> exact gives_one rfl
  | intBin t op =>
    cases h
    obtain ⟨v, w, rfl, hv, hw⟩ := two_values ht
    cases t <;> cases v <;> cases hv <;> cases w <;> cases hw <;>
      (simp only [plain, List.cons_append, List.nil_append]; split <;> first | exact gives_one rfl | exact trivial)
  | fltRel t op =>
    cases h
    obtain ⟨v, w, rfl, hv, hw⟩ := two_values ht
    obtain ⟨a, ha⟩ := number_some hv
    obtain ⟨b, hb⟩ := number_some hw
    simp only [plain, List.cons_append, List.nil_append, ha, hb]
    exact gives_one rfl
  | fltUn t op =>
    cases h
    obtain ⟨v, rfl, hv⟩ := one_value ht
    obtain ⟨a, ha⟩ := number_some hv
    simp only [plain, List.cons_append, List.nil_append, ha]
    exact result_gives ..
  | fltBin t op =>
    cases h
    obtain ⟨v, w, rfl, hv, hw⟩ := two_values ht
    obtain ⟨a, ha⟩ := number_some hv
    obtain ⟨b, hb⟩ := number_some hw
    simp only [plain, List.cons_append, List.nil_append, ha, hb]
    exact result_gives ..
  | cvt op =>
    cases h
    obtain ⟨v, rfl, hv⟩ := one_value ht
    by_cases h1 : op = .demote
    · subst h1; obtain ⟨a, rfl⟩ := type_f64 hv; exact result_gives .f32 ..
    · by_cases h2 : op = .promote
      · subst h2; obtain ⟨a, rfl⟩ := type_f32 hv; exact result_gives .f64 ..
      · obtain ⟨w, hw, hwt⟩ := cvt_gives hv h1 h2
        have : plain most (.cvt op) ([v] ++ st) m = .ok (w :: st) m := by
          simp only [List.cons_append, List.nil_append]
          unfold plain
          split <;> simp_all
        rw [this]
        exact gives_one hwt
  | vec v => exact vec_gives h most vs st m ht
  | _ => cases h

structure FrameOk (M : Module) (fr : Frame) (b : Body) (t : FuncTy) (s : Typing) : Prop where
  body : M.body? fr.fn = some b
  sig : M.sig? fr.fn = some t
  typed : Typed (M.ctx t b) b.code
  live : s.Live
  stack : types fr.stack = s.all
  labels : Labels (M.ctx t b) b.code fr.labels s.ctrls
  locals : fr.locals.map Value.type = t.params ++ b.expand
  arity : fr.arity = t.results.length

def FrameIs (M : Module) (fr : Frame) (t : FuncTy) : Prop :=
  ∃ b s, trace (M.ctx t b) b.code fr.pc = some s ∧ FrameOk M fr b t s

inductive Callers (M : Module) (R : List ValTy) : List ValTy → List Frame → Prop
  | nil : Callers M R R []
  | cons {ts : List ValTy} {g : Frame} {tl : List Frame} {t : FuncTy}
      (frame : ∀ vs, vs.map Value.type = ts → FrameIs M { g with stack := vs ++ g.stack } t)
      (rest : Callers M R t.results.reverse tl) : Callers M R ts (g :: tl)

structure StateOk (M : Module) (R : List ValTy) (s : State) : Prop where
  globals : s.globals.map Value.type = M.globals.map Global.type
  frames : ∃ fr rest t, s.frames = fr :: rest ∧ FrameIs M fr t ∧ Callers M R t.results.reverse rest

def OutOk (M : Module) (R : List ValTy) : Out → Prop
  | .next t => StateOk M R t
  | .done vs _ => vs.map Value.type = R
  | .ask _ k => ∀ v t, k v = some t → StateOk M R t
  | .trap _ | .full => True
  | .stuck w => ∃ f, w = .host f ∧ M.body? f = none ∧ (M.sig? f).isSome = true

theorem valid_body {M : Module} (h : M.valid = true) {f : Nat} {b : Body} {t : FuncTy} (hb : M.body? f = some b) (ht : M.sig? f = some t) :
    Typed (M.ctx t b) b.code := by
  unfold Module.valid Module.invalid? at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hbad
      unfold Module.body? at hb
      split at hb
      · cases hb
      · rename_i hi
        have hk := (Array.getElem?_eq_some_iff.mp hb).1
        have := List.findSome?_eq_none_iff.mp hbad (f - M.imports.size) (List.mem_range.mpr hk)
        rw [hb, show M.imports.size + (f - M.imports.size) = f by omega] at this
        dsimp only at this
        split at this
        · rename_i u hu
          unfold Module.checkBody at hu
          split at hu
          · cases hu
          · rw [ht] at hu
            exact typed_of_walk hu
        · cases this

theorem leave_ok {M : Module} {R : List ValTy} {s : State} {fr : Frame} {rest : List Frame} {t : FuncTy} {vs st : List Value}
    (hg : s.globals.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest) (ha : fr.arity = t.results.length)
    (hs : fr.stack = vs ++ st) (hv : vs.map Value.type = t.results.reverse) : OutOk M R (leave s fr rest) := by
  have hl : vs.length = fr.arity := by
    have := congrArg List.length hv
    rw [List.length_map, List.length_reverse] at this
    rw [this, ha]
  have hk : fr.stack.take fr.arity = vs := by rw [hs, ← hl, List.take_left]
  unfold leave
  rw [ite_eq_right (by rw [hs, List.length_append]; omega), hk]
  cases hc with
  | nil => exact hv
  | cons frame rest => exact ⟨hg, _, _, _, rfl, frame vs hv, rest⟩

theorem types_drop {st : List Value} {xs ys : List (Option ValTy)} (h : types st = xs ++ ys) : types (st.drop (st.length - ys.length)) = ys := by
  have hl := congrArg List.length h
  simp only [types, List.length_map, List.length_append] at hl
  have : types (st.drop (st.length - ys.length)) = (types st).drop (st.length - ys.length) := List.map_drop
  rw [this, h, show st.length - ys.length = xs.length by omega, List.drop_left]

theorem branch_ok {M : Module} {R : List ValTy} {s : State} {fr : Frame} {rest : List Frame} {b : Body} {t : FuncTy} {q r : Typing} {l : Nat}
    {ts : List ValTy} (hg : s.globals.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest)
    (hf : FrameOk M fr b t q) (ht : (M.ctx t b).target q l = some ts) (hp : q.pops ts = some r) : OutOk M R (branch s fr rest l) := by
  obtain ⟨vs, st, hs, hv, hst, _, hct⟩ := Typing.pops_live ts hf.live hf.stack hp
  unfold branch
  unfold Ctx.target at ht
  rw [hf.labels.length]
  split at ht
  · rename_i hl
    cases ht
    rw [ite_eq_left hl]
    exact leave_ok hg hc hf.arity hs hv
  · rename_i hl
    rw [ite_eq_right hl]
    obtain ⟨c, hcl, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨lab, hlab, hrest, up, hup⟩ := hf.labels.get l c hcl
    rw [hlab]
    dsimp only
    cases hrest with
    | cons height arity cont tail =>
      have ha : vs.length = lab.arity := by rw [arity, ← hv, List.length_map]
      have hall : types st = (r.vals ++ up) ++ under (c :: q.ctrls.drop (l + 1)) := by
        rw [hst, Typing.all, hct, hup, List.append_assoc]
      have hdrop : types (fr.stack.drop (fr.stack.length - lab.height)) = under (c :: q.ctrls.drop (l + 1)) := by
        rw [height]
        refine types_drop (xs := types vs ++ (r.vals ++ up)) ?_
        simp only [hs, types_append, hall, List.append_assoc]
      have hlen := congrArg List.length hall
      simp only [types, List.length_map, List.length_append] at hlen
      rw [ite_eq_right (by rw [hs, List.length_append, height]; omega)]
      have htake : fr.stack.take lab.arity = vs := by rw [hs, ← ha, List.take_left]
      have hmem : c ∈ q.ctrls := List.mem_of_getElem? hcl
      refine ⟨hg, _, _, t, rfl, ⟨b, _, cont, ⟨hf.body, hf.sig, hf.typed, ⟨hf.live.2 c hmem, fun x hx => hf.live.2 x (List.mem_of_mem_drop hx)⟩, ?_, tail, hf.locals, hf.arity⟩⟩, hc⟩
      show types (fr.stack.take lab.arity ++ fr.stack.drop (fr.stack.length - lab.height)) = _
      rw [htake, types_append, hdrop, types_some hv]
      simp [Typing.all, under]

theorem expand_types (b : Body) : (b.locals.flatMap fun p => List.replicate p.1 p.2.zero).map Value.type = b.expand := by
  simp only [Body.expand, List.map_flatMap]
  congr 1
  funext p
  simp only [List.map_replicate]
  congr 1
  cases p.2 <;> rfl

theorem invoke_ok {M : Module} (hM : M.valid = true) {R : List ValTy} {s : State} {fr : Frame} {rest : List Frame} {b : Body} {t u : FuncTy}
    {q r : Typing} {f : Nat} (hg : s.globals.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest)
    (hf : FrameOk M fr b t q) (hu : M.sig? f = some u) (hp : q.pops u.params.reverse = some r)
    (ht : trace (M.ctx t b) b.code (fr.pc + 1) = some (r.pushes u.results.reverse)) : OutOk M R (invoke M s fr rest f) := by
  obtain ⟨vs, st, hs, hv, hst, hl, hct⟩ := Typing.pops_live _ hf.live hf.stack hp
  have hn : vs.length = u.params.length := by rw [← List.length_reverse (as := u.params), ← hv, List.length_map]
  unfold invoke
  rw [hu]
  dsimp only
  rw [ite_eq_right (by rw [hs, List.length_append]; omega)]
  have htake : fr.stack.take u.params.length = vs := by rw [hs, ← hn, List.take_left]
  have hdrop : fr.stack.drop u.params.length = st := by rw [hs, ← hn, List.drop_left]
  rw [htake, hdrop]
  unfold Module.activation
  cases hb : M.body? f with
  | none => exact ⟨f, rfl, hb, by rw [hu]; rfl⟩
  | some c =>
    simp only [hu, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    split
    · exact trivial
    · refine ⟨hg, _, _, u, rfl, ⟨c, .first, rfl, ⟨hb, hu, valid_body hM hb hu, ⟨rfl, fun x hx => by cases hx⟩, rfl, .nil, ?_, rfl⟩⟩, .cons (t := t) ?_ hc⟩
      · rw [List.map_append, List.map_reverse, hv, List.reverse_reverse]
        exact congrArg (u.params ++ ·) (expand_types c)
      · intro ws hw
        exact ⟨b, _, ht, ⟨hf.body, hf.sig, hf.typed, hl.of ⟨rfl, rfl⟩, Typing.pushes_all hw hst, by show Labels _ _ _ r.ctrls; rw [hct]; exact hf.labels, hf.locals, hf.arity⟩⟩

theorem FrameOk.with {M : Module} {fr : Frame} {b : Body} {t : FuncTy} {s q : Typing} (h : FrameOk M fr b t s) {st : List Value}
    (hl : q.Live) (hc : q.ctrls = s.ctrls) (hs : types st = q.all) : FrameOk M { fr with stack := st } b t q :=
  ⟨h.body, h.sig, h.typed, hl, hs, by rw [hc]; exact h.labels, h.locals, h.arity⟩

theorem moved {M : Module} {R : List ValTy} {S : State} {fr : Frame} {rest : List Frame} {b : Body} {t : FuncTy} {s r : Typing}
    {st ls gs : List Value} {m : Memory} (hg : gs.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest)
    (hf : FrameOk M fr b t s) (hr : trace (M.ctx t b) b.code (fr.pc + 1) = some r) (hl : r.Live) (hct : r.ctrls = s.ctrls)
    (hs : types st = r.all) (hls : ls.map Value.type = fr.locals.map Value.type) :
    StateOk M R { S with frames := { fr with pc := fr.pc + 1, stack := st, locals := ls } :: rest, globals := gs, mem := m } :=
  ⟨hg, _, _, t, rfl, ⟨b, r, hr, hf.body, hf.sig, hf.typed, hl, hs, by rw [hct]; exact hf.labels, hls.trans hf.locals, hf.arity⟩, hc⟩

theorem set_types {l : List Value} {x : Nat} {v w : Value} (hw : l[x]? = some w) (h : v.type = w.type) :
    (l.set x v).map Value.type = l.map Value.type := by
  rw [List.map_set, h]
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_set]
  split
  · rename_i hk
    subst hk
    split
    · rw [List.getElem?_map, hw]; rfl
    · rename_i hn
      rw [List.getElem?_eq_none (by omega)]
  · rfl

theorem local_type {M : Module} {fr : Frame} {b : Body} {t : FuncTy} {s : Typing} (h : FrameOk M fr b t s) {x : Nat} {ty : ValTy}
    (hx : (M.ctx t b).locals[x]? = some ty) : ∃ w, fr.locals[x]? = some w ∧ w.type = ty := by
  unfold Module.ctx at hx
  simp only [List.getElem?_toArray] at hx
  rw [← h.locals, List.getElem?_map, Option.map_eq_some_iff] at hx
  exact hx

theorem global_type {M : Module} {S : State} (h : S.globals.map Value.type = M.globals.map Global.type) {x : Nat} {g : Global}
    (hx : M.globals[x]? = some g) : ∃ w, S.globals[x]? = some w ∧ w.type = g.type := by
  have := congrArg (·[x]?) h
  simp only [List.getElem?_map, hx, Option.map_some, Option.map_eq_some_iff] at this
  exact this

theorem exec_plain {M : Module} {b : Body} {S : State} {fr : Frame} {rest : List Frame} {i : Instr} (h : i.sig.isSome = true) :
    exec M b S fr rest i = match plain M.mostPages i fr.stack S.mem with
      | .ok st m => .next { S with frames := fr.go st :: rest, mem := m }
      | .trap k => .trap k
      | .stuck w => .stuck w
      | .ask q k => .ask q fun v => (k v).map fun p => { S with frames := fr.go p.1 :: rest, mem := p.2 } := by
  cases i <;> first | rfl | cases h

theorem plain_ok {M : Module} {R : List ValTy} {S : State} {fr : Frame} {rest : List Frame} {b : Body} {t : FuncTy} {s r : Typing} {i : Instr}
    {g : Sig} (hg : S.globals.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest)
    (hf : FrameOk M fr b t s) (hr : trace (M.ctx t b) b.code (fr.pc + 1) = some r) (hi : i.sig = some g)
    (hk : (s.pops g.takes).map (·.pushes g.gives.toList) = some r) : OutOk M R (exec M b S fr rest i) := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨vs, st, hs, hvs, hst, hl, hct⟩ := Typing.pops_live _ hf.live hf.stack hq
  have hp := plain_gives hi M.mostPages vs st S.mem hvs
  rw [exec_plain (by rw [hi]; rfl), hs]
  cases h : plain M.mostPages i (vs ++ st) S.mem with
  | ok st' m =>
    rw [h] at hp
    obtain ⟨us, rfl, hu⟩ := hp
    exact moved (S := S) (ls := fr.locals) hg hc hf hr (hl.of ⟨rfl, rfl⟩) hct (Typing.pushes_all hu hst) rfl
  | trap k => exact trivial
  | stuck w => rw [h] at hp; exact hp.elim
  | ask q k =>
    rw [h] at hp
    intro v S' he
    obtain ⟨⟨st', m⟩, hkv, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨us, rfl, hu⟩ := hp v _ _ hkv
    exact moved (S := S) (ls := fr.locals) hg hc hf hr (hl.of ⟨rfl, rfl⟩) hct (Typing.pushes_all hu hst) rfl

theorem entered {M : Module} {fr : Frame} {b : Body} {t : FuncTy} {s : Typing} {st : List Value} {o : Ctrl} {pc : Nat} {l : Label}
    (hf : FrameOk M { fr with stack := st } b t s) (hb : o.base = s.vals) (ho : o.out = s.dead)
    (hr : trace (M.ctx t b) b.code pc = some ⟨[], false, o :: s.ctrls⟩) (hh : l.height = st.length) (ha : l.arity = o.label.length)
    (hcont : trace (M.ctx t b) b.code l.cont = some ⟨o.label.map some ++ o.base, o.out, s.ctrls⟩) :
    FrameIs M { fr with pc := pc, stack := st, labels := l :: fr.labels } t := by
  have hs : types st = under (o :: s.ctrls) := by
    have := hf.stack
    show types st = o.base ++ under s.ctrls
    rw [hb]; exact this
  refine ⟨b, _, hr, hf.body, hf.sig, hf.typed, ⟨rfl, ?_⟩, hs, .cons ?_ ha hcont hf.labels, hf.locals, hf.arity⟩
  · intro c hc
    cases hc with
    | head => rw [ho]; exact hf.live.1
    | tail _ hc => exact hf.live.2 c hc
  · rw [hh, ← hs]; simp [types]

theorem arity_length (t : BlockTy) : t.arity = t.list.length := by cases t <;> rfl

theorem exec_ok {M : Module} (hM : M.valid = true) {R : List ValTy} {S : State} {fr : Frame} {rest : List Frame} {b : Body} {t : FuncTy}
    {s r : Typing} {i : Instr} (hg : S.globals.map Value.type = M.globals.map Global.type) (hc : Callers M R t.results.reverse rest)
    (hf : FrameOk M fr b t s) (ht : trace (M.ctx t b) b.code fr.pc = some s)
    (hk : check (M.ctx t b) fr.pc i s = some r) (hr : trace (M.ctx t b) b.code (fr.pc + 1) = some r) :
    OutOk M R (exec M b S fr rest i) := by
  cases i with
  | unreachable => exact trivial
  | block ty =>
    cases hk
    obtain ⟨sp, c', h1, _, _, h4⟩ := span_typed hf.typed hr
    simp only [exec, Body.span, h1]
    exact ⟨hg, _, _, t, rfl, entered (hf.with hf.live rfl hf.stack) rfl rfl hr rfl (arity_length ty) h4, hc⟩
  | loop ty =>
    cases hk
    simp only [exec]
    exact ⟨hg, _, _, t, rfl, entered (hf.with hf.live rfl hf.stack) rfl rfl hr rfl rfl ht, hc⟩
  | if_ ty =>
    simp only [check, Option.map_eq_some_iff] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
    obtain ⟨c, rfl⟩ := type_i32 hv
    obtain ⟨sp, c', h1, h2, h3, h4⟩ := span_typed hf.typed hr
    have hw := hf.with hl hct hst
    simp only [exec, hs, Body.span, h1]
    split
    · exact ⟨hg, _, _, t, rfl, entered hw rfl rfl hr rfl (arity_length ty) h4, hc⟩
    · cases ho : sp.other with
      | some p =>
        rw [ho] at h2
        obtain ⟨_, rfl, h2⟩ := h2
        exact ⟨hg, _, _, t, rfl, entered hw rfl rfl h2 rfl (arity_length ty) h4, hc⟩
      | none =>
        rw [ho] at h2
        cases (show c' = _ from h2)
        have he : ty = .empty := h3 rfl
        subst he
        exact ⟨hg, _, _, t, rfl, ⟨b, _, h4, hw.body, hw.sig, hw.typed, hl, hst, hw.labels, hw.locals, hw.arity⟩, hc⟩
  | else_ =>
    simp only [check] at hk
    split at hk
    · cases hk
    · rename_i c cs hcs
      split at hk
      · rename_i he
        obtain ⟨vs, st, h1, h2, h3⟩ := Typing.ends_live hf.live hf.stack he.2
        have hlab := hf.labels
        have hlive := hf.live.2
        rw [hcs] at hlab hlive h3
        simp only [exec]
        generalize fr.labels = ls at hlab
        cases hlab with
        | cons height arity cont tail =>
          have hlb : c.label = c.type.list := by unfold Ctrl.label; rw [he.1]; rfl
          refine ⟨hg, _, _, t, rfl, ⟨b, _, cont, hf.body, hf.sig, hf.typed,
            ⟨hlive c (by simp), fun x hx => hlive x (by simp [hx])⟩, ?_, tail, hf.locals, hf.arity⟩, hc⟩
          show types fr.stack = _
          rw [h1, types_append, types_some h2, h3, hlb]
          simp [Typing.all, under]
      · cases hk
  | end_ =>
    simp only [check] at hk
    split at hk
    · cases hk
    · rename_i c cs hcs
      split at hk
      · rename_i he
        cases hk
        obtain ⟨vs, st, h1, h2, h3⟩ := Typing.ends_live hf.live hf.stack he.1
        have hlab := hf.labels
        have hlive := hf.live.2
        rw [hcs] at hlab hlive h3
        simp only [exec]
        generalize fr.labels = ls at hlab
        cases hlab with
        | cons height arity cont tail =>
          refine ⟨hg, _, _, t, rfl, ⟨b, _, hr, hf.body, hf.sig, hf.typed,
            ⟨hlive c (by simp), fun x hx => hlive x (by simp [hx])⟩, ?_, tail, hf.locals, hf.arity⟩, hc⟩
          show types fr.stack = _
          rw [h1, types_append, types_some h2, h3]
          simp [Typing.all, under]
      · cases hk
  | br l =>
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨ts, h1, q, h2, _⟩ := hk
    exact branch_ok hg hc hf h1 h2
  | brIf l =>
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨q, hq, ts, h1, q2, h2, rfl⟩ := hk
    obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
    obtain ⟨c, rfl⟩ := type_i32 hv
    simp only [exec, hs]
    split
    · obtain ⟨vs, st', h3, h4, h5, h6, h7⟩ := Typing.pops_live ts hl hst h2
      refine moved (S := S) (ls := fr.locals) (gs := S.globals) (m := S.mem) hg hc hf hr (h6.of ⟨rfl, rfl⟩) (h7.trans hct) ?_ rfl
      rw [h3]; exact Typing.pushes_all h4 h5
    · exact branch_ok hg hc (hf.with hl hct hst) h1 h2
  | brTable ls d =>
    simp only [check, Option.bind_eq_some_iff] at hk
    obtain ⟨q, hq, ts, h1, hk⟩ := hk
    split at hk
    · rename_i hall
      obtain ⟨q2, h2, _⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
      obtain ⟨c, rfl⟩ := type_i32 hv
      have hw := hf.with hl hct hst
      simp only [exec, hs]
      cases hx : ls[c.toNat]? with
      | none => exact branch_ok hg hc hw h1 h2
      | some l =>
        have := List.all_eq_true.mp hall l (List.mem_of_getElem? hx)
        cases h3 : (M.ctx t b).target q l with
        | none => rw [h3] at this; cases this
        | some us =>
          rw [h3, Option.any_some, Bool.and_eq_true] at this
          obtain ⟨q3, h5⟩ := Option.isSome_iff_exists.mp this.2
          exact branch_ok hg hc hw h3 h5
    · cases hk
  | return_ =>
    simp only [check, Option.map_eq_some_iff] at hk
    obtain ⟨q, h1, _⟩ := hk
    obtain ⟨vs, st, h3, h4, _⟩ := Typing.pops_live _ hf.live hf.stack h1
    exact leave_ok hg hc hf.arity h3 h4
  | call f =>
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨u, hu, q, h1, rfl⟩ := hk
    exact invoke_ok hM hg hc hf hu h1 hr
  | callIndirect ty =>
    simp only [check] at hk
    split at hk
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
      obtain ⟨q, hq, u, hu, q2, h1, rfl⟩ := hk
      obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
      obtain ⟨c, rfl⟩ := type_i32 hv
      simp only [exec, hs]
      split
      · exact trivial
      · split
        · exact trivial
        · rename_i f hslot
          rw [show M.types[ty]? = some u from hu]
          dsimp only
          split
          · rename_i hsig
            exact invoke_ok hM hg hc (hf.with hl hct hst) hsig h1 hr
          · exact trivial
    · cases hk
  | drop =>
    simp only [check, Option.map_eq_some_iff] at hk
    obtain ⟨⟨w, q⟩, hq, rfl⟩ := hk
    obtain ⟨v, st, hs, _, hst, hl, hct⟩ := Typing.popAny_live hf.live hf.stack hq
    simp only [exec, hs, plain]
    exact moved (S := S) (ls := fr.locals) hg hc hf hr hl hct hst rfl
  | select =>
    simp only [check, Option.bind_eq_some_iff] at hk
    obtain ⟨q, hq, ⟨a, q1⟩, h1, ⟨a2, q2⟩, h2, hk⟩ := hk
    obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
    obtain ⟨c, rfl⟩ := type_i32 hv
    obtain ⟨v1, st1, rfl, hv1, hst1, hl1, hct1⟩ := Typing.popAny_live hl hst h1
    obtain ⟨v2, st2, rfl, hv2, hst2, hl2, hct2⟩ := Typing.popAny_live hl1 hst1 h2
    split at hk
    · rename_i hab
      cases hk
      subst hv1 hv2
      have hab : v1.type = v2.type := by simpa using hab
      simp only [exec, hs, plain]
      refine moved (S := S) (ls := fr.locals) hg hc hf hr (hl2.of ⟨rfl, rfl⟩) (hct2.trans (hct1.trans hct)) ?_ rfl
      have e : some (if c = 0 then v1 else v2).type = some v1.type := by split <;> simp [hab]
      simp only [types, List.map_cons, Typing.all, reduceCtorEq, ite_false, List.cons_append, List.cons.injEq]
      exact ⟨by simpa using e, hst2⟩
    · cases hk
  | localGet x =>
    simp only [check, Option.map_eq_some_iff] at hk
    obtain ⟨ty, hx, rfl⟩ := hk
    obtain ⟨w, hw, rfl⟩ := local_type hf hx
    simp only [exec, hw]
    refine moved (S := S) (ls := fr.locals) (gs := S.globals) (m := S.mem) hg hc hf hr (hf.live.of ⟨rfl, rfl⟩) rfl ?_ rfl
    exact Typing.pushes_all (ts := [w.type]) (vs := [w]) rfl hf.stack
  | localSet x =>
    simp only [check, Option.bind_eq_some_iff] at hk
    obtain ⟨ty, hx, hq⟩ := hk
    obtain ⟨w, hw, rfl⟩ := local_type hf hx
    obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
    simp only [exec, hs]
    rw [ite_eq_left (List.getElem?_eq_some_iff.mp hw).1]
    exact moved (S := S) (gs := S.globals) (m := S.mem) hg hc hf hr hl hct hst (set_types hw hv)
  | localTee x =>
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hk
    obtain ⟨ty, hx, q, hq, rfl⟩ := hk
    obtain ⟨w, hw, rfl⟩ := local_type hf hx
    obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
    simp only [exec, hs]
    rw [ite_eq_left (List.getElem?_eq_some_iff.mp hw).1]
    refine moved (S := S) (gs := S.globals) (m := S.mem) hg hc hf hr (hl.of ⟨rfl, rfl⟩) hct ?_ (set_types hw hv)
    exact Typing.pushes_all (ts := [w.type]) (vs := [v]) (by simp [hv]) hst
  | globalGet x =>
    simp only [check, Option.map_eq_some_iff] at hk
    obtain ⟨g, hx, rfl⟩ := hk
    obtain ⟨w, hw, hwt⟩ := global_type hg hx
    simp only [exec, hw]
    refine moved (S := S) (ls := fr.locals) (gs := S.globals) (m := S.mem) hg hc hf hr (hf.live.of ⟨rfl, rfl⟩) rfl ?_ rfl
    exact Typing.pushes_all (ts := [g.type]) (vs := [w]) (by simp [hwt]) hf.stack
  | globalSet x =>
    simp only [check, Option.bind_eq_some_iff] at hk
    obtain ⟨g, hx, hq⟩ := hk
    split at hq
    · obtain ⟨w, hw, hwt⟩ := global_type hg hx
      obtain ⟨v, st, hs, hv, hst, hl, hct⟩ := Typing.pop_live hf.live hf.stack hq
      simp only [exec, hs]
      rw [ite_eq_left (List.getElem?_eq_some_iff.mp hw).1]
      exact moved (S := S) (ls := fr.locals) (m := S.mem) ((set_types hw (hv.trans hwt.symm)).trans hg) hc hf hr hl hct hst rfl
    · cases hq
  | _ =>
    simp only [check] at hk
    split at hk
    · cases hk
    · obtain ⟨g, hsig, hk⟩ := Option.bind_eq_some_iff.mp hk
      exact plain_ok hg hc hf hr hsig hk

theorem step_ok {M : Module} (hM : M.valid = true) {R : List ValTy} {S : State} (h : StateOk M R S) :
    OutOk M R (step M S) := by
  obtain ⟨hg, fr, rest, t, hS, ⟨b, s, ht, hf⟩, hc⟩ := h
  have hlt := trace_lt hf.typed.pos ht
  have hi : b.code[fr.pc]? = some b.code[fr.pc] := Array.getElem?_eq_getElem hlt
  rw [step_eq hS hf.body hi]
  rcases Nat.lt_or_ge (fr.pc + 1) b.code.size with hn | hn
  · obtain ⟨r, hr⟩ := hf.typed.all _ hn
    have hk := trace_next ht hi hn
    rw [hr] at hk
    exact exec_ok hM hg hc hf ht hk.symm hr
  · obtain ⟨h1, h2, h3⟩ := hf.typed.last _ _ ht (by omega)
    rw [hi] at h1
    rw [Option.some.inj h1]
    obtain ⟨vs, st, h4, h5, _⟩ := Typing.ends_live hf.live hf.stack h3
    have hlab := hf.labels
    rw [h2] at hlab
    simp only [exec]
    generalize fr.labels = ls at hlab
    cases hlab
    exact leave_ok hg hc hf.arity h4 h5

theorem goes_ok {M : Module} (hM : M.valid = true) {R : List ValTy} {S T : State} (h : StateOk M R S) (hr : Goes M S T) : StateOk M R T := by
  induction hr with
  | here => exact h
  | next e _ ih =>
    have := step_ok hM h
    rw [e] at this
    exact ih this
  | reply v e r _ ih =>
    have := step_ok hM h
    rw [e] at this
    exact ih (this v _ r)

theorem body_some {M : Module} (hM : M.valid = true) (hi : M.imports = #[]) {f : Nat} (hf : (M.sig? f).isSome = true) : M.body? f ≠ none := by
  have hz : M.funcs.size = M.code.size := by
    unfold Module.valid Module.invalid? at hM
    split at hM
    · cases hM
    · rename_i h
      have := List.find?_eq_none.mp h _ (List.mem_cons_self ..)
      simpa using this
  intro hb
  unfold Module.sig? Module.typeAt at hf
  unfold Module.body? at hb
  simp only [hi, List.size_toArray, List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hf hb
  have hn : M.funcs[f]? = none := Array.getElem?_eq_none (by rw [hz]; exact Array.getElem?_eq_none_iff.mp hb)
  rw [hn] at hf
  cases hf

theorem never_stuck {M : Module} (hM : M.valid = true) (hi : M.imports = #[]) {R : List ValTy} {S T : State}
    (h : StateOk M R S) (hr : Goes M S T) (w : Stuck) : step M T ≠ .stuck w := by
  intro e
  have := step_ok hM (goes_ok hM h hr)
  rw [e] at this
  obtain ⟨f, _, h1, h2⟩ := this
  exact body_some hM hi h2 h1

theorem enter_ok {M : Module} (hM : M.valid = true) {S : State} {f : Nat} {t : FuncTy} {args : List Value} {T : State}
    (hg : S.globals.map Value.type = M.globals.map Global.type) (ht : M.sig? f = some t) (ha : args.map Value.type = t.params)
    (h : S.enter M f args = some T) : StateOk M t.results.reverse T := by
  unfold State.enter Module.activation at h
  cases hb : M.body? f with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb, ht] at h
    cases h
    refine ⟨hg, _, _, t, rfl, ⟨b, .first, rfl, hb, ht, valid_body hM hb ht, ⟨rfl, fun x hx => by cases hx⟩, rfl, .nil, ?_, rfl⟩, .nil⟩
    rw [List.map_append, ha]
    exact congrArg (t.params ++ ·) (expand_types b)

theorem globals_ok {M : Module} (hM : M.valid = true) {n : Nat} {S : State} (h : M.instance n = some S) :
    S.globals.map Value.type = M.globals.map Global.type := by
  have hz : ∀ g ∈ M.globals, constTy g.init = some g.type := by
    unfold Module.valid Module.invalid? at hM
    split at hM
    · cases hM
    · rename_i h
      have := List.find?_eq_none.mp h ("a global whose value has another type", M.globals.all fun g => constTy g.init = some g.type)
        (by simp [Module.shape])
      simpa using this
  unfold Module.instance at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gs, hgs, _, _, m, _, h⟩ := h
  cases h
  dsimp only
  clear hM
  generalize M.globals = l at hz hgs ⊢
  induction l generalizing gs with
  | nil => cases hgs; rfl
  | cons g l ih =>
    rw [List.mapM_cons] at hgs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hgs
    obtain ⟨v, hv, vs, hvs, h⟩ := hgs
    cases h
    have hg := hz g (by simp)
    rw [List.map_cons, List.map_cons, ih _ (fun x hx => hz x (by simp [hx])) hvs]
    congr 1
    unfold constant at hv
    split at hv <;> first | (cases hv; rename_i e; rw [e] at hg; exact Option.some.inj hg) | cases hv

theorem Module.safe {M : Module} (hM : M.valid = true) (hi : M.imports = #[]) {n f : Nat} {t : FuncTy} {args : List Value}
    {S T U : State} (hS : M.instance n = some S) (ht : M.sig? f = some t) (ha : args.map Value.type = t.params) (hT : S.enter M f args = some T)
    (h : Goes M T U) : (∀ w, step M U ≠ .stuck w) ∧ ∀ vs V, step M U = .done vs V → vs.map Value.type = t.results.reverse := by
  have h0 := enter_ok hM (globals_ok hM hS) ht ha hT
  refine ⟨never_stuck hM hi h0 h, fun vs V e => ?_⟩
  have := step_ok hM (goes_ok hM h0 h)
  rw [e] at this
  exact this

theorem Module.runs_safe {M : Module} (hM : M.valid = true) (hi : M.imports = #[]) {n f : Nat} {t : FuncTy} {args : List Value}
    {S T : State} (hS : M.instance n = some S) (ht : M.sig? f = some t) (ha : args.map Value.type = t.params) (hT : S.enter M f args = some T)
    (answer : State → Ask → Value) (most : Nat) (w : Stuck) : (runs M answer most 0 T).last ≠ .stuck w := by
  intro e
  obtain ⟨U, hU, h⟩ := runs_goes M answer most 0 T
  rw [e] at h
  exact (Module.safe hM hi hS ht ha hT hU).1 w h.1

end Wasm
