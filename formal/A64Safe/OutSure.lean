import A64Safe.OutFill
import A64Safe.PassGlue

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Fill

open A64 A64Run A64Safe.Pass

def twinOf (p q : Span) : Bool := q.wr && decide (p = { q with wr := false, fill := none })

def sureSpan (k : Nat) (l : List Span) (p : Span) : Option Span :=
  if p.at_ = k then if p.wr then some { p with fill := none } else if l.any (twinOf p) then none else some p else some p

def sure (k : Nat) (D : Deal) (ap : List (Nat × Nat) := []) : Deal := { D with spans := D.spans.filterMap (sureSpan k D.spans), apart := ap }

def plainAt (i : Nat) (s : Size) (p : Span) : Bool := decide (p.at_ = i ∧ p.size = s ∧ p.off = .lit 0 ∧ p.when_ = .tt) && !p.null && !p.zero && !p.stop

def parted (k : Nat) (size : Size) (D : Deal) (ap : List (Nat × Size)) : Bool :=
  ap.all fun q => D.apart.any fun (i, j) => match D.spans[i]?, D.spans[j]? with
    | some p, some r => plainAt q.1 q.2 p && plainAt k size r
    | _, _ => false

def plainFill : Option Size → Bool
  | none | some (.lit _) => true
  | _ => false

def surely (k : Nat) (size : Size) (D : Deal) : Bool :=
  D.apart.isEmpty && D.spans.all fun p => !p.stop && (!(p.wr && decide (p.at_ = k)) || decide (p.size = size) && decide (p.off = .lit 0) && decide (p.when_ = .tt) && !p.null && !p.zero && plainFill p.fill)

section

variable {k : Nat} {size : Size} {D : Deal} {ap : List (Nat × Nat)}

theorem sure_from {p' : Span} (h : p' ∈ (sure k D ap).spans) : ∃ p ∈ D.spans, p' = p ∨ p' = { p with fill := none } := by
  obtain ⟨p, h1, h2⟩ := List.mem_filterMap.1 h
  refine ⟨p, h1, ?_⟩
  unfold sureSpan at h2
  split at h2
  · split at h2
    · cases h2; exact .inr rfl
    · split at h2
      · cases h2
      · cases h2; exact .inl rfl
  · cases h2; exact .inl rfl

theorem sure_to (hs : surely k size D = true) {p : Span} (h : p ∈ D.spans) :
    p ∈ (sure k D ap).spans ∨ plainFill p.fill = true ∧ ∃ p' ∈ (sure k D ap).spans, p' = { p with fill := none } ∨ p.wr = false ∧ p.fill = none ∧ p' = { p with wr := true } := by
  unfold surely at hs
  rw [Bool.and_eq_true, List.all_eq_true] at hs
  have hs := And.intro hs.1 fun p hp => (Bool.and_eq_true_iff.1 (hs.2 p hp)).2
  by_cases hk : p.at_ = k
  · by_cases hw : p.wr = true
    · have h1 := hs.2 p h
      rw [hw, decide_eq_true hk] at h1
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      refine .inr ⟨h1.2, { p with fill := none }, List.mem_filterMap.2 ⟨p, h, ?_⟩, .inl rfl⟩
      unfold sureSpan
      rw [ite_eq_left hk, ite_eq_left hw]
    · have hw := Bool.eq_false_iff.2 hw
      by_cases ht : D.spans.any (twinOf p) = true
      · obtain ⟨q, hq, h1⟩ := List.any_eq_true.1 ht
        unfold twinOf at h1
        rw [Bool.and_eq_true, decide_eq_true_eq] at h1
        have h2 : q.at_ = k := by rw [← hk, h1.2]
        refine .inr ⟨by rw [h1.2]; rfl, { q with fill := none }, List.mem_filterMap.2 ⟨q, hq, ?_⟩, .inr ⟨hw, by rw [h1.2], ?_⟩⟩
        · unfold sureSpan
          rw [ite_eq_left h2, ite_eq_left h1.1]
        · obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := q
          have h3 : q4 = true := h1.1
          subst h3
          rw [h1.2]
      · refine .inl (List.mem_filterMap.2 ⟨p, h, ?_⟩)
        unfold sureSpan
        rw [ite_eq_left hk, ite_eq_right (by rw [hw]; exact Bool.false_ne_true), ite_eq_right ht]
  · refine .inl (List.mem_filterMap.2 ⟨p, h, ?_⟩)
    unfold sureSpan
    rw [ite_eq_right hk]

theorem plain_ok {M z : Mem} {vs : List Got} {p : Span} (h : plainFill p.fill = true) : (match p.fill with | some f => f.ok M z vs | none => true) = true := by
  cases hf : p.fill with
  | none => rfl
  | some f =>
    rw [hf] at h
    cases f with
    | lit n => rfl
    | _ => cases h

theorem unstopped (hs : surely k size D = true) {p : Span} (h : p ∈ D.spans) : p.stop = false := by
  unfold surely at hs
  rw [Bool.and_eq_true, List.all_eq_true] at hs
  have h1 := (Bool.and_eq_true_iff.1 (hs.2 p h)).1
  rwa [Bool.not_eq_true'] at h1

theorem len_as {M z : Mem} {vs : List Got} {p : Span} (h : p.stop = false) : ({ p with wr := true } : Span).len M z vs = p.len M z vs := by
  rw [All.len_plain (.inr rfl), All.len_plain (.inl h)]

theorem sure_hits (hs : surely k size D = true) (s : State) (a : BitVec 64) : (sure k D ap).hits s a = D.hits s a := by
  have hv : (sure k D ap).seen s = D.seen s := rfl
  unfold Deal.hits
  rw [hv]
  generalize D.seen s = vs
  have hit {r : BitVec 64} {p p' : Span} (e : p' = { p with fill := none }) (w : Got × Nat × Nat) (hw : p'.write s.mem noMem vs r = some w) :
      ∃ w', p.write s.mem noMem vs r = some w' ∧ lentHit a w' = lentHit a w := by
    subst e
    unfold Span.write at hw ⊢
    have e1 : ({ p with fill := none } : Span).asks s.mem noMem vs = p.asks s.mem noMem vs := rfl
    rw [e1] at hw
    split at hw
    · rename_i hc
      rw [ite_eq_left hc]
      dsimp only at hw ⊢
      split at hw
      · rename_i x hx
        cases hw
        first
          | exact ⟨_, rfl, rfl⟩
          | (rw [hx]; exact ⟨_, rfl, rfl⟩)
      · rename_i n o hx
        cases hw
        first
          | exact ⟨_, rfl, rfl⟩
          | (rw [hx]; exact ⟨_, rfl, rfl⟩)
      · cases hw
    · cases hw
  have tih {r : BitVec 64} {p p' : Span} (e : p' = { p with fill := none }) (w : Got × Nat × Nat) (hw : p.write s.mem noMem vs r = some w) :
      ∃ w', p'.write s.mem noMem vs r = some w' ∧ lentHit a w' = lentHit a w := by
    subst e
    unfold Span.write at hw ⊢
    have e1 : ({ p with fill := none } : Span).asks s.mem noMem vs = p.asks s.mem noMem vs := rfl
    rw [e1]
    split at hw
    · rename_i hc
      rw [ite_eq_left hc]
      dsimp only at hw ⊢
      split at hw
      · rename_i x hx
        cases hw
        first
          | exact ⟨_, rfl, rfl⟩
          | (rw [hx]; exact ⟨_, rfl, rfl⟩)
      · rename_i n o hx
        cases hw
        first
          | exact ⟨_, rfl, rfl⟩
          | (rw [hx]; exact ⟨_, rfl, rfl⟩)
      · cases hw
    · cases hw
  rw [Bool.eq_iff_iff]
  unfold Deal.writes
  constructor
  · intro h
    obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 h
    obtain ⟨p', h3, h4⟩ := List.mem_filterMap.1 h1
    obtain ⟨p, h5, rfl | h6⟩ := sure_from h3
    · exact List.any_eq_true.2 ⟨w, List.mem_filterMap.2 ⟨_, h5, h4⟩, h2⟩
    · obtain ⟨w', h7, h8⟩ := hit h6 w h4
      exact List.any_eq_true.2 ⟨w', List.mem_filterMap.2 ⟨p, h5, h7⟩, h8.trans h2⟩
  · intro h
    obtain ⟨w, h1, h2⟩ := List.any_eq_true.1 h
    obtain ⟨p, h3, h4⟩ := List.mem_filterMap.1 h1
    rcases sure_to hs h3 with h5 | ⟨_, p', h5, h6 | ⟨h6, _⟩⟩
    · exact List.any_eq_true.2 ⟨w, List.mem_filterMap.2 ⟨p, h5, h4⟩, h2⟩
    · obtain ⟨w', h7, h8⟩ := tih h6 w h4
      exact List.any_eq_true.2 ⟨w', List.mem_filterMap.2 ⟨p', h5, h7⟩, h8.trans h2⟩
    · unfold Span.write at h4
      rw [h6] at h4
      cases h4

theorem sure_touch (hs : surely k size D = true) (s : State) (a : BitVec 64) (h : D.touch s a = true) : (sure k D ap).touch s a = true := by
  obtain ⟨p, h1, h2⟩ := List.any_eq_true.1 h
  rcases sure_to hs h1 with h3 | ⟨_, p', h3, rfl | ⟨_, _, rfl⟩⟩
  · exact List.any_eq_true.2 ⟨p, h3, h2⟩
  · exact List.any_eq_true.2 ⟨_, h3, h2⟩
  · refine List.any_eq_true.2 ⟨_, h3, ?_⟩
    unfold Span.reach at h2 ⊢
    rwa [len_as (unstopped hs h1)]

theorem sure_meant (hs : surely k size D = true) (s : State) {hp : HeapB} (h : Meant (sure k D ap) hp s = true) : Meant D hp s = true := by
  unfold Meant at h ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, ?_⟩, ?_⟩, h.2⟩
  · have h1 := h.1.1.2
    have hv : (sure k D ap).seen s = D.seen s := rfl
    rw [hv] at h1
    unfold Deal.needOk at h1 ⊢
    rw [Bool.and_eq_true, List.all_eq_true] at h1 ⊢
    refine ⟨h1.1, fun p hp => ?_⟩
    rcases sure_to hs hp with h3 | ⟨hf, p', h3, rfl | ⟨_, _, rfl⟩⟩
    · exact h1.2 p h3
    · have h4 := h1.2 _ h3
      rw [Bool.and_eq_true] at h4 ⊢
      refine ⟨?_, h4.2⟩
      have h5 := h4.1
      unfold Span.ok at h5 ⊢
      rw [Bool.and_eq_true] at h5 ⊢
      exact ⟨h5.1, plain_ok hf⟩
    · have h4 := h1.2 { p with wr := true } h3
      rw [Bool.and_eq_true] at h4 ⊢
      refine ⟨h4.1, ?_⟩
      have h5 := h4.2
      unfold Span.lentOk at h5 ⊢
      rwa [len_as (unstopped hs hp)] at h5
  · unfold surely at hs
    rw [Bool.and_eq_true, List.isEmpty_iff] at hs
    unfold Deal.apartOk
    rw [hs.1]
    rfl

theorem obeys_sure {img : Mem} {entry : BitVec 64} {room : Nat} {s0 : State} {K : Shelf} {D' : Deal} (k : Nat) (size : Size)
    (hs : (surely k size D && decide (sure k D D'.apart = D')) = true) (h : Obeys img entry room s0 K D) : Obeys img entry room s0 K D' := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hs, he⟩ := hs
  generalize D'.apart = l at he
  subst he
  intro hg i s hp h1 h2 h0 h3 h4
  obtain ⟨j, t, h5, h6, h7⟩ := h hg i s hp h1 h2 h0 ⟨by
    obtain ⟨d, e1, e2, e3, e4⟩ := h3.sp
    exact ⟨d, e1, e2, e3, fun a ha => e4 a (sure_touch hs s a ha)⟩, h3.code, h3.mapped⟩ (sure_meant hs s h4)
  refine ⟨j, t, h5, h6, ⟨h7.pc, h7.sp, h7.regs, h7.fregs, fun a e1 e2 e3 => h7.frame a e1 e2 ?_, h7.code, h7.mapped, fun e1 a e2 e3 e4 => h7.tidy e1 a e2 e3 ?_, h7.back, h7.fresh, h7.own⟩⟩
  · rw [← sure_hits hs]; exact e3
  · rw [← sure_hits hs]; exact e4

end

def counts (p : Span) : Bool := p.wr && !decide (p.fill = some (.lit 0))

def Filled (o : OFn) (bs : List Blk) (D : Deal) (p : Span) : Prop :=
  counts p = false ∨ ∃ ap, (plainAt p.at_ p.size p && decide (p.fill = none) && parted p.at_ p.size D ap) = true ∧ Fills o.u.sig.ret o.u.sig.args bs p.at_ p.size ap

def direct (o : OFn) (D : Deal) : Bool :=
  decide (o.u.callees = []) && decide (o.u.sig.args = D.args) && !o.u.sig.fret && viaReg0 o.u && (List.range D.args.length).all fun i => o.u.sig.locs.getD i i == i

inductive Vouched (img : Mem) (far : List String) : BitVec 64 → Deal → Prop
  | told {entry : BitVec 64} {D : Deal} (h : far.contains D.name = true) : Vouched img far entry D
  | quiet {entry : BitVec 64} {D : Deal} (h : D.spans.all (fun p => !counts p) = true) : Vouched img far entry D
  | runs {entry : BitVec 64} {D : Deal} {callee data : Nat → BitVec 64} (o : OFn) (bs : List Blk) (ha : entry.toNat % 4 = 0) (hl : Placed img entry o.u.code callee data)
      (hd : A64Run.Holds img o.u.data data) (hg : GMapOk o [] data) (hc : o.checkG bs = true) (hu : direct o D = true) (hf : Each (Filled o bs D) D.spans)
      (hn : ∀ g, g ∈ asked o.u.code → Vouched img far (callee g) (o.u.dealOf g)) : Vouched img far entry D

def Backed (img : Mem) (far : List String) (callee : Nat → BitVec 64) (u : A64Run.Fn) : Prop := ∀ g, g ∈ asked u.code → Vouched img far (callee g) (u.dealOf g)

theorem Vouched.mono {img : Mem} {far far' : List String} {entry : BitVec 64} {D : Deal} (hf : (far.all far'.contains) = true) (h : Vouched img far entry D) : Vouched img far' entry D := by
  induction h with
  | told h => exact .told (List.all_eq_true.1 hf _ (List.contains_iff_mem.1 h))
  | quiet h => exact .quiet h
  | runs o bs ha hl hd hg hc hu h _ ih => exact .runs o bs ha hl hd hg hc hu h ih

theorem Vouched.writes {img : Mem} {far : List String} {entry : BitVec 64} {D : Deal} {p : Span} (h : Vouched img far entry D) (hf : far.contains D.name = false) (hp : p ∈ D.spans)
    (hc : counts p = true) : ∃ (o : OFn) (bs : List Blk) (callee data : Nat → BitVec 64) (ap : List (Nat × Size)), Placed img entry o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧
      GMapOk o [] data ∧ o.checkG bs = true ∧ direct o D = true ∧ parted p.at_ p.size D ap = true ∧ Fills o.u.sig.ret o.u.sig.args bs p.at_ p.size ap := by
  cases h with
  | told h => rw [hf] at h; cases h
  | quiet h =>
    have h := List.all_eq_true.1 h p hp
    rw [hc] at h
    cases h
  | @runs _ _ callee data o bs ha hl hd hg hk hu he _ =>
    rcases he.all p hp with h | ⟨ap, h, h1⟩
    · rw [hc] at h; cases h
    · rw [Bool.and_eq_true] at h
      exact ⟨o, bs, callee, data, ap, hl, hd, hg, hk, hu, h.2, h1⟩

structure Sworn (img : Mem) (far : List String) (entry : BitVec 64) (room : Nat) (s0 : State) (K : Shelf) (D : Deal) : Prop where
  obeys : Obeys img entry room s0 K D
  vouched : Vouched img far entry D

theorem Sworn.mono {img : Mem} {far far' : List String} {entry : BitVec 64} {room : Nat} {s0 : State} {K : Shelf} {D : Deal} (hf : (far.all far'.contains) = true)
    (h : Sworn img far entry room s0 K D) : Sworn img far' entry room s0 K D := ⟨h.obeys, h.vouched.mono hf⟩

theorem all_obey {img : Mem} {far : List String} {callee : Nat → BitVec 64} {room : Nat} {s0 : State} {K : Shelf} {f : Nat → Deal} : ∀ {l : List Nat},
    Each (fun g => Sworn img far (callee g) room s0 K (f g)) l → Each (fun g => Obeys img (callee g) room s0 K (f g)) l
  | [], _ => trivial
  | _ :: _, h => ⟨h.1.obeys, all_obey h.2⟩

theorem backed {img : Mem} {far : List String} {callee : Nat → BitVec 64} {room : Nat} {s0 : State} {K : Shelf} {u : A64Run.Fn} {l : List Nat} (hl : ((asked u.code).all fun g => l.contains g) = true)
    (h : Each (fun g => Sworn img far (callee g) room s0 K (u.dealOf g)) l) : Backed img far callee u :=
  fun g hg => (h.all g (List.contains_iff_mem.1 (List.all_eq_true.1 hl g hg))).vouched

theorem rests {img : Mem} {far : List String} {callee : Nat → BitVec 64} {u : A64Run.Fn} {l : List Nat} (hl : ((asked u.code).all fun g => l.contains g) = true)
    (h : Each (fun g => Vouched img far (callee g) (u.dealOf g)) l) : Backed img far callee u :=
  fun g hg => h.all g (List.contains_iff_mem.1 (List.all_eq_true.1 hl g hg))

end A64Safe.Fill

#print axioms A64Safe.Fill.obeys_sure
#print axioms A64Safe.Fill.Vouched.mono
#print axioms A64Safe.Fill.Vouched.writes
#print axioms A64Safe.Fill.backed
#print axioms A64Safe.Fill.rests
