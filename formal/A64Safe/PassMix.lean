import A64Safe.PassNest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Pass

open A64 A64Run A64Safe A64Safe.Need

section

variable {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens}
  {as us : List Val} {gs ps : List (BitVec 64)} {zs : List Nat} {M : Mem} {img : Mem} {t : State} {entry : BitVec 64} {callee data : Nat → BitVec 64} {I : Nat → List Val → Prop}

theorem gets_mixed (hH : (ofLens name ws rd wr ls).GivenAt ⟨as, ps, zs, gs, M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true)
    (hp : Pre img entry o.u.sig.depth t) (hM : Lends img o.u.sig.depth t M) (hc : All.certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs')
    (hw : c.ps[0]? = some ((us ++ gs.map Val.x).map Val.wd)) (hi : meets (us ++ gs.map Val.x) pre = true) (hk : o.checkG bs' = true) (hn : o.u.callees = [])
    (hl : Placed img entry o.u.code callee data) (hd : A64Run.Holds img o.u.data data) (hgm : GMapOk o gs data) (hwd : us.map Val.wd = o.u.sig.args)
    (ha : ArgsAt t us o.u.sig.locs) (hs : Strange img entry callee o M t) (hr : o.u.sig.fret = false)
    (hj : ∀ h vs, I h vs → BlkP (bufsOf as gs ls) I (blockAt bs' h) vs) (h0 : I 0 (us ++ gs.map Val.x))
    (hq : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true)) (hz : o.loose.h = false) (hg : backs bs = true := by kernel_rfl) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧ (ofLens name ws rd wr ls).Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M' := by
  have hB := lens_covers hH hrw ho
  obtain ⟨ans, k, r, M', h1, j, u, h2, h3, h4, h5⟩ := runs_out (P := fun _ _ => True)
    (Q := fun r M' => ∃ j u, runN j t = some u ∧ ResAt u o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u t.pc t M u) o.u.sig.depth o.u.sig.keep o.loose M M' t u ∧
      ∀ a b, img a = some b → u.mem a = some b) hc hb hw hi (hg := hg) fun k => by
    obtain ⟨ans, _, _, e1, _, e2⟩ := calls_kept_g hk ⟨data, hl, hd, hgm⟩ (none_ok hn) noCalls_float hp hwd ha hM hs k
    exact ⟨ans, stays_in hj k h0 hB, e1, e2⟩
  rw [hr] at h3
  refine ⟨j, u, r, M', h2, h3, came_of h4 hz (fun a b hb _ => h5 a b hb), lens_gives hH hrw ho ?_⟩
  rcases hq with hq | ⟨hq, ha⟩
  · exact .inl (outer_quiet hq k h1)
  · exact .inr ⟨hq, outer_keep (B := bufsOf as gs ls) hj ha k h0 hB h1⟩

end

end A64Safe.Pass

#print axioms A64Safe.Pass.gets_mixed
