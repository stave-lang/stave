import IrMem.Defs
import IrElide.Wide
set_option autoImplicit false

namespace Ir.Opt

section
variable {W : World} {A B : Module} {meets : FnId → List Meet} {Z : Starts}

structure WalksFrom (Z : Starts) (W : World) (A B : Module) (meets : FnId → List Meet) (N : Nat) : Prop where
  walk : ∀ q, ∀ x ∈ meets q, ∀ f g n m, g.fn = q → x.Rel W.toFixed A.tab f g n → ∀ s t, (pass W A B meets).duo.On [f] g n m s t →
    Elide.From Z W A s → Walk W A B (pass W A B meets).duo.Cut N false false s t

theorem refines_from {N : Nat} (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (all : ∀ q, Paired A B meets q)
    (walks : WalksFrom Z W A B meets N) : RefinesFrom Z W A B where
  tab := tab
  head f _ _ _ _ hh := Paired.head (all f) hh
  starts f _ _ _ ha hs := Paired.starts tab (all f) ha hs
  run f as m c t z ha hm ht := by
    have link := fun q => Pass.link (P := pass W A B meets) tab (Paired.pair tab all q)
    have base : Pass.Base (pass W A B meets) (Elide.From Z W A) (Reached W B) :=
      ⟨⟨hA, hB, tab⟩, fun _ _ _ _ _ _ _ _ => .link (link _)⟩
    have hb : ArgsOk B f as := by
      obtain ⟨x, hx, hl, hv⟩ := ha
      exact ⟨x, Paired.head (all f) hx, hl, tab ▸ hv⟩
    refine base.follows (fun h k => h.step k) (fun h k => h.step k) (fun h => h.reached) id ⟨N, fun fs g n m r s t on z _ => ?_⟩ (link f) ha
      (.refl m) hm hm ht (fun c' s hs => ⟨f, as, m, c', s, [], z, ha, hm, hs, .here _⟩) ⟨f, as, m, c, t, [], hb, hm, ht, .here _⟩
    obtain ⟨x, hx, f, rfl, r⟩ := r
    exact walks.walk _ x hx f g n m rfl r s t on z

theorem over {a b : Inst} {q : FnId} {as : List Val} {st : Bool} {f g : Frame} {n m : Mem} {x : Meet} {i o : Bool}
    (H : (pass W A B meets).duo.Sane) (all : ∀ q, Paired A B meets q)
    (ha : A.code f = some (.inl a)) (hb : B.code g = some (.inl b)) (sa : a.op ≠ .slot) (sb : b.op ≠ .slot)
    (ca : ∀ fill, act W.toFixed A.tab n fill a.op a.ty a.tys (Duo.inputs W.toFixed A f a) = .call q as st)
    (cb : ∀ fill, act W.toFixed B.tab m fill b.op b.ty b.tys (Duo.inputs W.toFixed B g b) = .call q as st)
    (want : wants a st = wants b st) (hx : x ∈ meets g.fn)
    (ext : ∀ r n', x.Rel W.toFixed A.tab (f.after a.res (answer A.tab.types a.ty r)) (g.after b.res (answer B.tab.types b.ty r)) n')
    (wait : ∀ v n', x.Rel W.toFixed A.tab ((f.after none none).gave (dest a.res st) v) ((g.after none none).gave (dest b.res st) v) n') :
    (pass W A B meets).duo.Goal 2 i o [f] g n m :=
  Duo.Goal.call (k := 0) H ha hb sa sb ca cb want (Pass.link (P := pass W A B meets) H.tab (Paired.pair H.tab all q))
    (fun _ _ _ r n' _ _ _ _ => Duo.Goal.cut (.inr ⟨x, hx, _, rfl, ext r n'⟩))
    fun _ _ _ v n' _ _ _ _ _ _ _ _ => .inr ⟨x, hx, _, rfl, wait v n'⟩

end

end Ir.Opt
