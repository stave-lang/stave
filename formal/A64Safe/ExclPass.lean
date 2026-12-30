import A64Safe.ExclEnd
import A64Safe.PassNest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Excl

open A64 A64Run A64Safe A64Safe.Need A64Safe.Pass

variable {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask}

theorem runs_out {n : Nat} {as : List Val} {M : Mem} {Q : BitVec o.u.sig.ret.bits → Mem → Prop}
    (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, Late o.u.sig.ret noCalls bs' k n 0 as noMem M [] ans ∧ (∀ pc, outer o.u.sig.ret noCalls bs' k 0 as noMem M ans ≠ .error (.outside pc)) ∧
      outer o.u.sig.ret noCalls bs' k 0 as noMem M ans ≠ .error .asked ∧ ∀ r M', outer o.u.sig.ret noCalls bs' k 0 as noMem M ans = .ok (r, M') → Q r M')
    (hg : backs bs = true) : ∃ ans k r M', outer o.u.sig.ret noCalls bs' k 0 as noMem M ans = .ok (r, M') ∧ Q r M' := by
  subst hb
  rw [certOf, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨_, hc, h0⟩ := hc
  have hp := hc
  simp only [certLuck, All.certAll, Bool.and_eq_true] at hp
  obtain ⟨⟨_, hp⟩, _⟩ := hp
  split at hp
  · obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) hw.symm hi
    obtain ⟨ans, hl, h4, h5, h7⟩ := hf (n * (top c + 1) + (enc (rk (envOf as) I.rank) + 1))
    have hs : All.Spot c (enc (rk (envOf as) I.rank) + 1) 0 as noMem :=
      ⟨[], ws, I, by rw [h0]; trivial, h1, h2, by rw [List.append_nil]; exact h3, by rw [List.append_nil]; exact Nat.lt_succ_self _⟩
    rw [← All.fenced_strip a] at h4 h5 hl
    rcases luck_on hc _ n _ _ _ _ _ _ _ hs (Nat.le_refl _) hl h4 h5 with ⟨⟨r, M'⟩, h8⟩ | ⟨pc, h8⟩
    · have h9 := outerS_strip _ (All.fenced_run a _ h8)
      exact ⟨ans, _, r, M', h9, h7 r M' h9⟩
    · exact absurd h8 (outerS_back (All.fenced_backs a hg) _)
  · cases hp

theorem gets_tried {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens} {as : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem}
    {img : Mem} {t : State} {entry : BitVec 64} {callee data : Nat → BitVec 64} {I : Nat → List Val → Prop}
    (hx : ExclEnds t) (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true)
    (hp : Pre img entry o.u.sig.depth t) (hM : Lends img o.u.sig.depth t M) (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs')
    (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd)) (hi : meets (as ++ gs.map Val.x) pre = true) (hk : o.checkG bs' = true) (hn : o.u.callees = [])
    (hl : Placed img entry o.u.code callee data) (hd : A64Run.Holds img o.u.data data) (hgm : GMapOk o gs data) (hwd : as.map Val.wd = o.u.sig.args)
    (ha : ArgsAt t as o.u.sig.locs) (hs : Strange img entry callee o M t) (hr : o.u.sig.fret = false)
    (hj : ∀ h vs, I h vs → BlkP (bufsOf as gs ls) I (blockAt bs' h) vs) (h0 : I 0 (as ++ gs.map Val.x))
    (hq : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true)) (hz : o.loose.h = false) (hg : backs bs = true := by kernel_rfl) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧ (ofLens name ws rd wr ls).Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M' := by
  obtain ⟨n, hn'⟩ := hx
  have hB := lens_covers hH hrw ho
  obtain ⟨ans, k, r, M', h1, j, u, h2, h3, h4, h5⟩ := runs_out (n := n)
    (Q := fun r M' => ∃ j u, runN j t = some u ∧ ResAt u o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u t.pc t M u) o.u.sig.depth o.u.sig.keep o.loose M M' t u ∧
      ∀ a b, img a = some b → u.mem a = some b) hc hb hw hi (hg := hg) fun k => by
    obtain ⟨ans, _, _, e1, e2, _, e3, _⟩ := calls_late_t (checkG_split hk).1 ⟨data, hl, hd, hgm⟩ (none_ok hn) noCalls_float hp hwd ha hM hs (.none_ (checkG_split hk).2 _ _ _) k
    exact ⟨ans, e1 n hn', stays_in hj k h0 hB, e2, e3⟩
  rw [hr] at h3
  refine ⟨j, u, r, M', h2, h3, came_of h4 hz (fun a b hb _ => h5 a b hb), lens_gives hH hrw ho ?_⟩
  rcases hq with hq | ⟨hq, ha⟩
  · exact .inl (outer_quiet hq k h1)
  · exact .inr ⟨hq, outer_keep (B := bufsOf as gs ls) hj ha k h0 hB h1⟩

end A64Safe.Excl

#print axioms A64Safe.Excl.gets_tried
