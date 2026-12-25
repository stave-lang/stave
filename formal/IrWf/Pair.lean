import IrText
import IrWf.Sound
set_option autoImplicit false

namespace Ir.Pair

inductive Look | absent | same | fits | refused (w : Why)

def Look.good : Look → Bool | .refused _ => false | _ => true

def headsDiffer (a b : Head) : String :=
  let l := [(a.name == b.name, "id"), (a.path == b.path, "path"), (a.gargs == b.gargs, "type arguments"), (a.params == b.params, "parameters"),
    (a.ret == b.ret, "result"), (a.needs == b.needs, "CPU features"), (a.symbol == b.symbol, "link name"), (a.library == b.library, "library"), (a.variadic == b.variadic, "variadic mark"),
    (a.known == b.known, "known mark"), (a.altstack == b.altstack, "altstack mark"), (a.unbuilt == b.unbuilt, "unbuilt mark"),
    (a.site == b.site, "place")]
  "another header: " ++ ", ".intercalate ((l.filter fun p => !p.1).map (·.2))

def Agree (chk : Check) (A B : Module) (f : FnId) : Prop :=
  (A.head? f = B.head? f ∧ A.body? f = B.body? f) ∨ ((A.head? f = none ∨ A.head? f = B.head? f) ∧ chk A B f = .ok ())

def look (chk : Check) (A B : Module) (f : FnId) : Look :=
  if A.head? f = B.head? f ∧ A.body? f = B.body? f then if (B.fn? f).isSome then .same else .absent
  else match A.head? f, B.head? f with
    | some _, none => .refused (.differs 0 0 "the output lacks the function")
    | some a, some b => if a = b then ask else .refused (.differs 0 0 (headsDiffer a b))
    | none, _ => ask
where
  ask := match chk A B f with
    | .ok _ => .fits
    | .error w => .refused w

theorem ask_ok {chk : Check} {A B : Module} {f : FnId} (h : (look.ask chk A B f).good = true) : chk A B f = .ok () := by
  unfold look.ask at h
  split at h
  · rename_i u k; exact k
  · cases h

theorem look_agree {chk : Check} {A B : Module} {f : FnId} (h : (look chk A B f).good = true) : Agree chk A B f := by
  unfold look at h
  split at h
  · rename_i e; exact .inl e
  · split at h
    · cases h
    · rename_i a b ha hb
      split at h
      · rename_i e; exact .inr ⟨.inr (by rw [ha, hb, e]), ask_ok h⟩
      · cases h
    · rename_i ha; exact .inr ⟨.inl ha, ask_ok h⟩

theorem past {M : Module} {f : FnId} (h : M.fns.size ≤ f) : M.head? f = none ∧ M.body? f = none := by
  have : M.fn? f = none := by unfold Module.fn?; rw [Array.getElem?_eq_none h]; rfl
  exact ⟨by rw [Module.head?, this]; rfl, by rw [Module.body?, this]; rfl⟩

theorem outside {chk : Check} {A B : Module} {f : FnId} (hs : A.fns.size = B.fns.size) (hf : ¬ f < B.fns.size) : Agree chk A B f := by
  have a := past (M := A) (f := f) (hs ▸ Nat.le_of_not_lt hf)
  have b := past (M := B) (f := f) (Nat.le_of_not_lt hf)
  exact .inl ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

def every (chk : Check) (A B : Module) : Bool := (List.range B.fns.size).all fun f => (look chk A B f).good

theorem every_pairwise {chk : Check} {A B : Module} (t : A.tab = B.tab ∧ A.fns.size = B.fns.size) (h : every chk A B = true) :
    Pairwise chk A B := by
  refine ⟨t.1, t.2, fun f => ?_⟩
  by_cases hf : f < B.fns.size
  · exact look_agree (List.all_eq_true.mp h f (List.mem_range.mpr hf))
  · exact outside t.2 hf

theorem texts_pairwise {chk : Check} {ts : List ByteArray} {A B : Module} (r : Read.texts ts = .ok [A, B]) (h : every chk A B = true) :
    Pairwise chk A B := every_pairwise (Read.texts_same r (A := A) (B := B) (by simp) (by simp)) h

theorem sound (s : Stage) (p : s.Plain) {ts : List ByteArray} {A B : Module} (r : Read.texts ts = .ok [A, B]) (hA : Wf.check A = .ok ())
    (hB : Wf.check B = .ok ()) (h : every s.check A B = true) (W : World) : Refines W A B :=
  p.sound (Wf.fine hA W) (Wf.fine hB W) (texts_pairwise r h)

end Ir.Pair
