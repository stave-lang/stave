import Wasm.Valid
import Wasm.Step

set_option autoImplicit false

namespace Wasm

def trace (C : Ctx) (code : Array Instr) : Nat → Option Typing
  | 0 => some .first
  | k + 1 => match trace C code k, code[k]? with
    | some s, some i => if k + 1 < code.size then check C k i s else none
    | _, _ => none

theorem trace_next {C : Ctx} {code : Array Instr} {k : Nat} {s : Typing} {i : Instr} (h : trace C code k = some s)
    (hi : code[k]? = some i) (hk : k + 1 < code.size) : trace C code (k + 1) = check C k i s := by
  rw [trace, h, hi]
  exact ite_eq_left hk

theorem trace_lt {C : Ctx} {code : Array Instr} (h0 : 0 < code.size) {k : Nat} {s : Typing} (h : trace C code k = some s) : k < code.size := by
  cases k with
  | zero => exact h0
  | succ k =>
    rw [trace] at h
    split at h
    · split at h
      · assumption
      · cases h
    · cases h

structure Typed (C : Ctx) (code : Array Instr) : Prop where
  pos : 0 < code.size
  all : ∀ k, k < code.size → ∃ s, trace C code k = some s
  last : ∀ k s, trace C code k = some s → k + 1 = code.size →
    code[k]? = some .end_ ∧ s.ctrls = [] ∧ s.ends C.results.reverse = true

theorem walk_typed {C : Ctx} {code : Array Instr} (n : Nat) : ∀ (pc : Nat) (s : Typing), trace C code pc = some s →
    walk C code n pc s = .ok () →
    (∀ k, pc ≤ k → k < code.size → ∃ s, trace C code k = some s) ∧
    (∀ k s, pc ≤ k → trace C code k = some s → k + 1 = code.size →
      code[k]? = some .end_ ∧ s.ctrls = [] ∧ s.ends C.results.reverse = true) := by
  induction n with
  | zero => intro pc s _ h; cases h
  | succ n ih =>
    intro pc s ht h
    unfold walk at h
    split at h
    · cases h
    · rename_i i hi
      split at h
      · rename_i hz
        split at h
        · rename_i he
          refine ⟨fun k h1 h2 => ⟨s, by rw [show k = pc by omega]; exact ht⟩, fun k s' h1 h2 h3 => ?_⟩
          have : k = pc := by omega
          subst this
          rw [ht] at h2
          cases h2
          exact ⟨by rw [hi, he.1], he.2⟩
        · cases h
      · rename_i hz
        have hl : pc < code.size := (Array.getElem?_eq_some_iff.mp hi).1
        split at h
        · cases h
        · rename_i s' hc
          have hn := trace_next ht hi (by omega)
          rw [hc] at hn
          have := ih (pc + 1) s' hn h
          refine ⟨fun k h1 h2 => ?_, fun k s'' h1 h2 h3 => ?_⟩
          · rcases Nat.eq_or_lt_of_le h1 with h1 | h1
            · subst h1; exact ⟨s, ht⟩
            · exact this.1 k h1 h2
          · rcases Nat.eq_or_lt_of_le h1 with h1 | h1
            · omega
            · exact this.2 k s'' h1 h2 h3

theorem typed_of_walk {C : Ctx} {code : Array Instr} (h : walk C code code.size 0 .first = .ok ()) : Typed C code := by
  have h0 : 0 < code.size := by
    rcases Nat.eq_zero_or_pos code.size with h0 | h0
    · rw [h0] at h; cases h
    · exact h0
  have := walk_typed code.size 0 .first rfl h
  exact ⟨h0, fun k => this.1 k (Nat.zero_le _), fun k s => this.2 k s (Nat.zero_le _)⟩

theorem Typed.next {C : Ctx} {code : Array Instr} (h : Typed C code) {k : Nat} {s : Typing} (hs : trace C code k = some s)
    (hc : s.ctrls ≠ [] ∨ code[k]? ≠ some .end_) :
    ∃ i s', code[k]? = some i ∧ k + 1 < code.size ∧ check C k i s = some s' ∧ trace C code (k + 1) = some s' := by
  have hk := trace_lt h.pos hs
  have hn : k + 1 < code.size := by
    rcases Nat.lt_or_ge (k + 1) code.size with hn | hn
    · exact hn
    · have := h.last k s hs (by omega)
      rcases hc with hc | hc
      · exact absurd this.2.1 hc
      · exact absurd this.1 hc
  obtain ⟨s', hs'⟩ := h.all (k + 1) hn
  have hi : code[k]? = some code[k] := Array.getElem?_eq_getElem hk
  refine ⟨code[k], s', hi, hn, ?_, hs'⟩
  rw [← trace_next hs hi hn, hs']

namespace Typing

theorem pop_ctrls {s r : Typing} {t : ValTy} (h : s.pop t = some r) : r.ctrls = s.ctrls ∧ r.dead = s.dead := by
  unfold pop at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

theorem pops_ctrls (ts : List ValTy) : ∀ {s r : Typing}, s.pops ts = some r → r.ctrls = s.ctrls ∧ r.dead = s.dead := by
  induction ts with
  | nil => intro s r h; cases h; exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    intro s r h
    simp only [pops, Option.bind_eq_some_iff] at h
    obtain ⟨q, h1, h2⟩ := h
    have a := pop_ctrls h1
    have b := ih h2
    exact ⟨b.1.trans a.1, b.2.trans a.2⟩

theorem popAny_ctrls {s r : Typing} {v : Option ValTy} (h : s.popAny = some (v, r)) : r.ctrls = s.ctrls ∧ r.dead = s.dead := by
  unfold popAny at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h; exact ⟨rfl, rfl⟩

end Typing

inductive Moves (pc : Nat) (s r : Typing) : Instr → Prop
  | same {i : Instr} (h : r.ctrls = s.ctrls) (h1 : ∀ t, i ≠ .block t) (h2 : ∀ t, i ≠ .loop t) (h3 : ∀ t, i ≠ .if_ t) (h4 : i ≠ .else_) (h5 : i ≠ .end_) :
    Moves pc s r i
  | block (t : BlockTy) (c : Ctrl) (h : r.ctrls = c :: s.ctrls) : Moves pc s r (.block t)
  | loop (t : BlockTy) (c : Ctrl) (h : r.ctrls = c :: s.ctrls) : Moves pc s r (.loop t)
  | cond (t : BlockTy) (c : Ctrl) (h : r.ctrls = c :: s.ctrls) : Moves pc s r (.if_ t)
  | other (c : Ctrl) (cs : List Ctrl) (h : s.ctrls = c :: cs) (hk : c.kind = .cond) (hr : r = ⟨[], false, { c with kind := .other } :: cs⟩) :
    Moves pc s r .else_
  | stop (c : Ctrl) (cs : List Ctrl) (h : s.ctrls = c :: cs) (hk : c.kind = .cond → c.type = .empty)
    (hr : r = ⟨c.type.list.map some ++ c.base, c.out, cs⟩) : Moves pc s r .end_

theorem check_moves {C : Ctx} {pc : Nat} {i : Instr} {s r : Typing} (h : check C pc i s = some r) : Moves pc s r i := by
  have hp : ∀ {ts : List ValTy} {us : List ValTy} {q r : Typing}, q.ctrls = s.ctrls → (q.pops ts).map (·.pushes us) = some r → r.ctrls = s.ctrls := by
    intro ts us q r hq h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, h1, rfl⟩ := h
    exact (Typing.pops_ctrls _ h1).1.trans hq
  have hs : ∀ {ts : List ValTy} {q r : Typing}, q.ctrls = s.ctrls → (q.pops ts).map Typing.stop = some r → r.ctrls = s.ctrls := by
    intro ts q r hq h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, h1, rfl⟩ := h
    exact (Typing.pops_ctrls _ h1).1.trans hq
  cases i with
  | unreachable => cases h; exact .same rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  | block t => cases h; exact .block t _ rfl
  | loop t => cases h; exact .loop t _ rfl
  | if_ t =>
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨a, h1, rfl⟩ := h
    refine .cond t ⟨.cond, pc, t, a.vals, a.dead⟩ ?_
    rw [← (Typing.pop_ctrls h1).1]; rfl
  | else_ =>
    simp only [check] at h
    split at h
    · cases h
    · rename_i c cs hc
      split at h
      · rename_i hk; cases h; exact .other c cs hc hk.1 rfl
      · cases h
  | end_ =>
    simp only [check] at h
    split at h
    · cases h
    · rename_i c cs hc
      split at h
      · rename_i hk; cases h; exact .stop c cs hc hk.2 rfl
      · cases h
  | br l =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨ts, _, h⟩ := h
    exact .same (hs rfl h) (by simp) (by simp) (by simp) (by simp) (by simp)
  | brIf l =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, ts, _, h⟩ := h
    exact .same (hp (Typing.pop_ctrls h1).1 h) (by simp) (by simp) (by simp) (by simp) (by simp)
  | brTable ls d =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, ts, _, h⟩ := h
    split at h
    · exact .same (hs (Typing.pop_ctrls h1).1 h) (by simp) (by simp) (by simp) (by simp) (by simp)
    · cases h
  | return_ => exact .same (hs rfl h) (by simp) (by simp) (by simp) (by simp) (by simp)
  | call f =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨t, _, h⟩ := h
    exact .same (hp rfl h) (by simp) (by simp) (by simp) (by simp) (by simp)
  | callIndirect ty =>
    simp only [check] at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, h1, t, _, h⟩ := h
      exact .same (hp (Typing.pop_ctrls h1).1 h) (by simp) (by simp) (by simp) (by simp) (by simp)
    · cases h
  | drop =>
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨⟨v, a⟩, h1, rfl⟩ := h
    exact .same (Typing.popAny_ctrls h1).1 (by simp) (by simp) (by simp) (by simp) (by simp)
  | select =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨a, h1, ⟨v, b⟩, h2, ⟨w, c⟩, h3, h⟩ := h
    split at h
    · cases h
      exact .same ((Typing.popAny_ctrls h3).1.trans ((Typing.popAny_ctrls h2).1.trans (Typing.pop_ctrls h1).1)) (by simp) (by simp) (by simp) (by simp) (by simp)
    · cases h
  | localGet x =>
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨t, _, rfl⟩ := h
    exact .same rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  | localSet x =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨t, _, h⟩ := h
    exact .same (Typing.pop_ctrls h).1 (by simp) (by simp) (by simp) (by simp) (by simp)
  | localTee x =>
    simp only [check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨t, _, a, h, rfl⟩ := h
    exact .same (Typing.pop_ctrls h).1 (by simp) (by simp) (by simp) (by simp) (by simp)
  | globalGet x =>
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨t, _, rfl⟩ := h
    exact .same rfl (by simp) (by simp) (by simp) (by simp) (by simp)
  | globalSet x =>
    simp only [check, Option.bind_eq_some_iff] at h
    obtain ⟨t, _, h⟩ := h
    split at h
    · exact .same (Typing.pop_ctrls h).1 (by simp) (by simp) (by simp) (by simp) (by simp)
    · cases h
  | _ =>
    simp only [check] at h
    split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨g, _, h⟩ := h
      exact .same (hp rfl h) (by simp) (by simp) (by simp) (by simp) (by simp)

def Opened (C : Ctx) (code : Array Instr) (o : Ctrl) (rest : List Ctrl) : Option Nat → Ctrl → Prop
  | none, c => c = o
  | some p, c => o.kind = .cond ∧ c = { o with kind := .other } ∧ trace C code (p + 1) = some ⟨[], false, c :: rest⟩

theorem seek_typed {C : Ctx} {code : Array Instr} (h : Typed C code) (o : Ctrl) (rest : List Ctrl) (n : Nat) :
    ∀ (pc : Nat) (inner : List Ctrl) (c : Ctrl) (e : Option Nat) (s : Typing), trace C code pc = some s → s.ctrls = inner ++ c :: rest →
      Opened C code o rest e c → code.size ≤ pc + n →
      ∃ sp c', seek code n pc inner.length e = some sp ∧ Opened C code o rest sp.other c' ∧ (c'.kind = .cond → c'.type = .empty) ∧
        trace C code (sp.stop + 1) = some ⟨o.type.list.map some ++ o.base, o.out, rest⟩ := by
  induction n with
  | zero => intro pc inner c e s ht _ _ hn; have := trace_lt h.pos ht; omega
  | succ n ih =>
    intro pc inner c e s ht hs ho hn
    obtain ⟨i, r, hi, hk, hc, hr⟩ := h.next ht (.inl (by rw [hs]; simp))
    unfold seek
    rw [hi]
    cases check_moves hc with
    | same hsame h1 h2 h3 h4 h5 =>
      have := ih (pc + 1) inner c e r hr (hsame.trans hs) ho (by omega)
      cases i <;> first | exact this | exact absurd rfl (h1 _) | exact absurd rfl (h2 _) | exact absurd rfl (h3 _) | exact absurd rfl h4 | exact absurd rfl h5
    | block t c1 hb => exact ih (pc + 1) (c1 :: inner) c e r hr (by rw [hb, hs]; rfl) ho (by omega)
    | loop t c1 hb => exact ih (pc + 1) (c1 :: inner) c e r hr (by rw [hb, hs]; rfl) ho (by omega)
    | cond t c1 hb => exact ih (pc + 1) (c1 :: inner) c e r hr (by rw [hb, hs]; rfl) ho (by omega)
    | other c1 cs hb hkind he =>
      rw [hs] at hb
      cases inner with
      | nil =>
        cases hb
        cases e with
        | some p => rw [ho.2.1] at hkind; cases hkind
        | none =>
          cases (show c = o from ho)
          have := ih (pc + 1) [] { o with kind := .other } (some pc) r hr (by rw [he]; rfl) ⟨hkind, rfl, by rw [hr, he]⟩ (by omega)
          simpa using this
      | cons x inner =>
        cases hb
        have := ih (pc + 1) ({ c1 with kind := .other } :: inner) c e r hr (by rw [he]; rfl) ho (by omega)
        simpa using this
    | stop c1 cs hb hkind he =>
      rw [hs] at hb
      cases inner with
      | nil =>
        cases hb
        refine ⟨⟨e, pc⟩, c, by simp, ho, hkind, ?_⟩
        rw [hr, he]
        cases e with
        | none => cases (show c = o from ho); rfl
        | some p => rw [ho.2.1]
      | cons x inner =>
        cases hb
        have := ih (pc + 1) inner c e r hr (by rw [he]; rfl) ho (by omega)
        simpa using this

theorem span_typed {C : Ctx} {code : Array Instr} (h : Typed C code) {pc : Nat} {o : Ctrl} {rest : List Ctrl}
    (ht : trace C code (pc + 1) = some ⟨[], false, o :: rest⟩) :
    ∃ sp c', seek code code.size (pc + 1) 0 none = some sp ∧ Opened C code o rest sp.other c' ∧ (c'.kind = .cond → c'.type = .empty) ∧
      trace C code (sp.stop + 1) = some ⟨o.type.list.map some ++ o.base, o.out, rest⟩ :=
  seek_typed h o rest code.size (pc + 1) [] o none _ ht rfl rfl (by omega)

def types (vs : List Value) : List (Option ValTy) := vs.map fun v => some v.type

theorem types_append (vs us : List Value) : types (vs ++ us) = types vs ++ types us := List.map_append

theorem types_some {vs : List Value} {ts : List ValTy} (h : vs.map Value.type = ts) : types vs = ts.map some := by
  subst h; simp [types]

def under (cs : List Ctrl) : List (Option ValTy) := cs.flatMap Ctrl.base

namespace Typing

def all (s : Typing) : List (Option ValTy) := s.vals ++ under s.ctrls

def Live (s : Typing) : Prop := s.dead = false ∧ ∀ c ∈ s.ctrls, c.out = false

theorem Live.of {s r : Typing} (h : s.Live) (hr : r.ctrls = s.ctrls ∧ r.dead = s.dead) : r.Live := by
  unfold Live
  rw [hr.1, hr.2]
  exact h

theorem pop_live {s r : Typing} {t : ValTy} {st : List Value} (hl : s.Live) (hs : types st = s.all) (h : s.pop t = some r) :
    ∃ v st', st = v :: st' ∧ v.type = t ∧ types st' = r.all ∧ r.Live ∧ r.ctrls = s.ctrls := by
  have hc := pop_ctrls h
  unfold pop at h
  split at h
  · rw [hl.1] at h; cases h
  · rename_i v vs hv
    split at h
    · rename_i ho
      cases h
      unfold all at hs
      rw [hv] at hs
      cases st with
      | nil => cases hs
      | cons x st =>
        simp only [types, List.map_cons, List.cons_append, List.cons.injEq] at hs
        refine ⟨x, st, rfl, ?_, hs.2, hl.of hc, hc.1⟩
        rw [← hs.1] at ho
        simpa using ho
    · cases h

theorem popAny_live {s r : Typing} {t : Option ValTy} {st : List Value} (hl : s.Live) (hs : types st = s.all) (h : s.popAny = some (t, r)) :
    ∃ v st', st = v :: st' ∧ some v.type = t ∧ types st' = r.all ∧ r.Live ∧ r.ctrls = s.ctrls := by
  have hc := popAny_ctrls h
  unfold popAny at h
  split at h
  · rw [hl.1] at h; cases h
  · rename_i v vs hv
    cases h
    unfold all at hs
    rw [hv] at hs
    cases st with
    | nil => cases hs
    | cons x st =>
      simp only [types, List.map_cons, List.cons_append, List.cons.injEq] at hs
      exact ⟨x, st, rfl, hs.1, hs.2, hl.of hc, hc.1⟩

theorem pops_live (ts : List ValTy) : ∀ {s r : Typing} {st : List Value}, s.Live → types st = s.all → s.pops ts = some r →
    ∃ vs st', st = vs ++ st' ∧ vs.map Value.type = ts ∧ types st' = r.all ∧ r.Live ∧ r.ctrls = s.ctrls := by
  induction ts with
  | nil => intro s r st hl hs h; cases h; exact ⟨[], st, rfl, rfl, hs, hl, rfl⟩
  | cons t ts ih =>
    intro s r st hl hs h
    simp only [pops, Option.bind_eq_some_iff] at h
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨v, st1, rfl, hv, hs1, hl1, hc1⟩ := pop_live hl hs h1
    obtain ⟨vs, st2, rfl, hvs, hs2, hl2, hc2⟩ := ih hl1 hs1 h2
    exact ⟨v :: vs, st2, rfl, by simp [hv, hvs], hs2, hl2, hc2.trans hc1⟩

theorem ends_live {ts : List ValTy} {s : Typing} {st : List Value} (hl : s.Live) (hs : types st = s.all) (h : s.ends ts = true) :
    ∃ vs st', st = vs ++ st' ∧ vs.map Value.type = ts ∧ types st' = under s.ctrls := by
  unfold ends at h
  split at h
  · rename_i r hr
    obtain ⟨vs, st', h1, h2, h3, _, h5⟩ := pops_live ts hl hs hr
    refine ⟨vs, st', h1, h2, ?_⟩
    rw [h3, all, List.isEmpty_iff.mp h, h5]; rfl
  · cases h

theorem pushes_all {s : Typing} {ts : List ValTy} {vs st : List Value} (hv : vs.map Value.type = ts) (hs : types st = s.all) :
    types (vs ++ st) = (s.pushes ts).all := by
  rw [types_append, types_some hv, hs]
  simp [all, pushes]

end Typing

inductive Labels (C : Ctx) (code : Array Instr) : List Label → List Ctrl → Prop
  | nil : Labels C code [] []
  | cons {l : Label} {ls : List Label} {c : Ctrl} {cs : List Ctrl} (height : l.height = (under (c :: cs)).length) (arity : l.arity = c.label.length)
    (cont : trace C code l.cont = some ⟨c.label.map some ++ c.base, c.out, cs⟩) (rest : Labels C code ls cs) : Labels C code (l :: ls) (c :: cs)

theorem Labels.length {C : Ctx} {code : Array Instr} {ls : List Label} {cs : List Ctrl} (h : Labels C code ls cs) : ls.length = cs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => simp [ih]

theorem Labels.get {C : Ctx} {code : Array Instr} {ls : List Label} {cs : List Ctrl} (h : Labels C code ls cs) :
    ∀ (k : Nat) (c : Ctrl), cs[k]? = some c → ∃ l, ls[k]? = some l ∧ Labels C code (l :: ls.drop (k + 1)) (c :: cs.drop (k + 1)) ∧
      ∃ up, under cs = up ++ under (c :: cs.drop (k + 1)) := by
  induction h with
  | nil => intro k c h; simp at h
  | @cons l ls c cs h1 h2 h3 h4 ih =>
    intro k x hx
    cases k with
    | zero => cases hx; exact ⟨l, rfl, .cons h1 h2 h3 h4, [], rfl⟩
    | succ k =>
      obtain ⟨l', a, b, up, e⟩ := ih k x hx
      exact ⟨l', a, b, c.base ++ up, by show c.base ++ under cs = _; rw [e, List.append_assoc]; rfl⟩

end Wasm
