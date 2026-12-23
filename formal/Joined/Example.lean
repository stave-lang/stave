import Joined.Program

open Checked Model Calls
open Checked.Examples (paramsOk_cons paramsOk_nil ok_u64 ok_bool ok_refSlice frozenAll_cons frozenAll_nil frozen_not notFrozen
  init_of ja_nil)

namespace Joined

section
variable {S : Type} {n : Nat} {N : Module} {H : Host S} {P : Prog} {f : Frame} {fs : List Frame} {s : S} {B : Checked.Block}

theorem live_inst (hP : progAt N f.fn = some P) (hB : P.bs[f.blk]? = some B) {I : Inst} {xs : List Val} {s' : St}
    (hI : B.insts[f.ix]? = some I) (hx : evalArgs P.fn f.env I.args = some xs)
    (hc : ∀ g ys, instSem P.M P.fn I xs ≠ .call g ys) (ha : instSem P.M P.fn I xs ≠ .any)
    (hs : IStep P noCall f.blk f.ix f.env I xs s') (hn : NamedConf n (put f.fn fs s')) :
    JStep n N H (.live (.run f fs) s) none (.live (put f.fn fs s') s) := by
  refine .quiet ⟨.plain (fun f' fs' Q g ys e hQ hv => ?_) (.inner hP (fun g ys h => ?_) ⟨.inst hB hI hx hs, exact_inst hB hI ha⟩), hn⟩
  · cases e
    rw [hP] at hQ; cases hQ
    obtain ⟨B', I', _, hB', hI', hop, _⟩ := hv
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    exact ha (instSem_other hop)
  · exact hc g ys (Boundary.callAt_args h hB hI hx)

theorem live_term (hP : progAt N f.fn = some P) (hB : P.bs[f.blk]? = some B) (hl : f.ix = B.insts.length) {s' : St}
    (hs : Step P noCall (.run f.blk f.ix f.env) s') (hn : NamedConf n (put f.fn fs s')) :
    JStep n N H (.live (.run f fs) s) none (.live (put f.fn fs s') s) := by
  have hnone : B.insts[f.ix]? = none := by rw [hl]; exact List.getElem?_eq_none (Nat.le_refl _)
  refine .quiet ⟨.plain (fun f' fs' Q g ys e hQ hv => ?_) (.inner hP (noCall_term hB hnone) ⟨hs, exact_term hB hnone⟩), hn⟩
  cases e
  rw [hP] at hQ; cases hQ
  obtain ⟨B', I', _, hB', hI', _⟩ := hv
  rw [hB] at hB'; cases hB'
  rw [hnone] at hI'; cases hI'

theorem live_enter (hP : progAt N f.fn = some P) {g : Nat} {ys : List Val} {f' : Frame} (hc : CallAt P f g ys)
    (he : Enter N g ys f') (hn : NamedConf n (.run f' (f :: fs))) :
    JStep n N H (.live (.run f fs) s) none (.live (.run f' (f :: fs)) s) :=
  .quiet ⟨.plain (fun _ _ _ _ _ e hQ hv => by cases e; rw [hP] at hQ; cases hQ; exact callAt_not_value hc hv) (.enter hP hc he), hn⟩

theorem live_host (hP : progAt N f.fn = some P) {g : Nat} {ys : List Val} {f' : Frame} {v : Option Val} {s' : S}
    (hc : CallAt P f g ys) (hg : progAt N g = none) (hr : Resume P f v f') (hs : H g ys s (.done (.ret v) s'))
    (hn : NamedConf n (.run f' fs)) :
    JStep n N H (.live (.run f fs) s) (some ⟨g, ys, .ret v⟩) (.live (.run f' fs) s') :=
  .host ⟨.plain (fun _ _ _ _ _ e hQ hv => by cases e; rw [hP] at hQ; cases hQ; exact callAt_not_value hc hv)
    (.foreign hP hc hg trivial hr), hn⟩ hs

end

theorem num_named {n : Nat} {z : Int} : Named n (.int z) := fun _ h => by cases h

theorem bool_named {n : Nat} {b : Bool} : Named n (.bool b) := fun _ h => by cases h

theorem slice_named {n k : Nat} : Named n (.slice k) := fun _ h => by cases h

theorem empty_named {n : Nat} : EnvNamed n (fun _ => none) := fun _ _ h => by cases h

theorem feed_named {n : Nat} {ps : List Nat} {xs : List Val} (h : ∀ x ∈ xs, Named n x) :
    EnvNamed n (bindAll ps xs (fun _ => none)) := envNamed_bindAll empty_named h

theorem feed_entry_named {n h s : Nat} {b : Int} {f₀ : Frame} (h₀ : Enter feedModule 1 [.int h, .slice s, .int b] f₀) :
    NamedConf n (.run f₀ []) := by
  obtain ⟨P, args, _, ha, ⟨B0, _, _, _, he⟩, _⟩ := h₀
  show EnvNamed n f₀.env
  rw [he]
  refine feed_named (fun x hx k e => ?_)
  subst e
  have := List.mem_map_of_mem (f := seen) hx
  rw [ha] at this
  simp [seen] at this

theorem feed_is_safe {size : Nat → Nat} {h : Nat} {b : Int} {f₀ : Frame}
    (h₀ : Enter feedModule 1 [.int h, .slice (size h), .int b] f₀) {s₀ : Heap} (hi : Good size s₀) :
    JLockstep 5 (JStep 5 feedModule (serve feedDesk)) (JStep 5 (apply feedModule feedPlan) (serve feedDesk))
        (.live (.run f₀ []) s₀) (.live (.run f₀ []) s₀) ∧
      ∀ tr j, JRuns 5 (apply feedModule feedPlan) (serve feedDesk) (.live (.run f₀ []) s₀) tr j →
        ∃ c s, j = .live c s ∧ (Good size s ∨ ∃ k, c = .trap k) ∧
          ∀ k zs, Asks (apply feedModule feedPlan) c k zs → ∃ a, feedDesk k (zs.map seen) = some a ∧ a.Need size :=
  program_keeps_bounds_and_memory feed_closed feed_planOk (feed_vetted _ size) (feed_served size) h₀ (feed_entry_named h₀)
    ⟨fun p hp => by cases List.mem_singleton.mp (show p ∈ [(0, 1)] from hp); exact ⟨h, rfl, rfl⟩, fun _ hr => by cases hr⟩ hi

def feedHeap : Heap where
  world := {
    mem := ⟨[⟨true, List.replicate 3 ⟨some 5, [([0], .active)]⟩⟩], 1⟩
    ask := fun _ p n => { ret := n, writes := if n = 0 then [] else [(p, 9)] } }
  bufs := [Buffers.Buf.fresh]
  views := [⟨⟨0, 0, [0]⟩, 3⟩]

def feedSize (v : Nat) : Nat := if v = 0 then 3 else 0

theorem feed_heap_good : Good feedSize feedHeap where
  fresh := by
    intro b o s hs e he k hk
    have hb : b = 0 := by
      have := Mem.slotAt_lt hs
      have : b < 1 := this
      omega
    subst hb
    have ho : o < 3 := by
      have : (List.replicate 3 (⟨some 5, [([0], .active)]⟩ : Slot))[o]? = some s := hs
      simpa using (List.getElem?_eq_some_iff.mp this).1
    have hs' : (List.replicate 3 (⟨some 5, [([0], .active)]⟩ : Slot))[o]? = some s := hs
    rw [List.getElem?_replicate, ite_eq_left ho] at hs'
    cases hs'
    cases List.mem_singleton.mp he
    cases List.mem_singleton.mp hk
    exact Nat.zero_lt_one
  tidy := ⟨fun t p n e he => by
    simp only [feedHeap] at he
    split at he
    · cases he
    · cases List.mem_singleton.mp he
      exact ⟨rfl, rfl, Nat.le_refl _, by show p.off < p.off + n; omega⟩⟩
  bufs := fun i u hu => by
    cases List.mem_singleton.mp (Threads.mem_of_at hu)
    exact ⟨[], Buffers.fresh_holds _⟩
  lone := fun i j u v _ _ hv hc => by
    cases List.mem_singleton.mp (Threads.mem_of_at hv)
    exact absurd hc (Nat.lt_irrefl _)
  views := fun q hq => by
    cases List.mem_singleton.mp hq
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp only at hi; omega
    rcases this with rfl | rfl | rfl <;>
      exact ⟨⟨⟨some 5, [([0], .active)]⟩, rfl, by decide, by decide⟩, by decide⟩
  split := List.pairwise_singleton _ _
  away := fun i u hu q _ _ hm => by
    cases List.mem_singleton.mp (Threads.mem_of_at hu)
    exact absurd hm.1 (Nat.lt_irrefl _)
  sized := fun v => by
    cases v with
    | zero => rfl
    | succ v => rfl

def entryArgs : List Val := [.int 0, .slice 3, .int 0]

def entryEnv : Env := bindAll [0, 1, 2] entryArgs (fun _ => none)

theorem entry_ok {P : Prog} {B0 : Checked.Block} {k : Int} (hB : P.bs[0]? = some B0) (hp : B0.params = [0, 1, 2])
    (hM : P.M.types = Checked.Examples.tys) (hC : P.M.cell = some 9) (hk : W128.loZ false 64 ≤ k ∧ k ≤ W128.hiZ false 64)
    (h0 : P.fn.valTy[0]? = some 0) (h1 : P.fn.valTy[1]? = some 3) (h2 : P.fn.valTy[2]? = some 0) :
    Init P [.int 0, .slice 3, .int k] (bindAll [0, 1, 2] [.int 0, .slice 3, .int k] (fun _ => none)) := by
  have g1 : ParamsOk P [0, 1, 2] [.int 0, .slice 3, .int k] :=
    paramsOk_cons ⟨0, h0, ok_u64 hM (by decide)⟩ (paramsOk_cons ⟨3, h1, ok_refSlice hM 3⟩
      (paramsOk_cons ⟨0, h2, ok_u64 hM hk⟩ paramsOk_nil))
  have g2 : Checked.Examples.FrozenAll P [0, 1, 2] [.int 0, .slice 3, .int k] :=
    frozenAll_cons (frozen_not h0 (notFrozen _ hM hC 0 (by decide)))
      (frozenAll_cons (frozen_not h1 (notFrozen _ hM hC 3 (by decide)))
        (frozenAll_cons (frozen_not h2 (notFrozen _ hM hC 0 (by decide))) frozenAll_nil))
  rw [← hp] at g1 g2 ⊢
  exact init_of hB g1 g2

theorem feed_enters : Enter feedModule 1 entryArgs ⟨1, 0, 0, entryEnv⟩ :=
  ⟨totalProg, entryArgs, rfl, rfl, entry_ok (B0 := totalBody[0]) rfl rfl rfl rfl (by decide) rfl rfl rfl, rfl, rfl, rfl⟩

def slim : Module := apply feedModule feedPlan

def slimTotal : Prog := ⟨slim, slim.fns[1]'(by decide), rewrite 5 totalProg [] [] [2]⟩

def slimGet : Prog := ⟨slim, slim.fns[5]'(by decide), rewrite 5 getProg [1] [] []⟩

theorem slim_total : progAt slim 1 = some slimTotal := rfl

theorem slim_get : progAt slim 5 = some slimGet := rfl

theorem slim_moves : (slimGet.bs.flatMap (·.insts)).map (·.op) = [.sliceLen, .nop, .call] ∧
    ((((progAt slim 0).map (·.bs)).getD []).flatMap (·.insts)).map (·.op) = [.sliceLen, .checkBounds, .call] ∧
    ((slimTotal.bs.flatMap (·.insts)).filter (·.op = .call)).map (·.args.head?) = [some (.func 2), some (.func 5), some (.func 4)] := by
  decide

def env₁ : Env := upd entryEnv 3 (some (.int 3))
def env₂ : Env := bindAll [4] [.int 0] env₁
def env₃ : Env := upd env₂ 5 (some (.bool true))
def env₄ : Env := upd entryEnv 3 (some (.int 3))

theorem entry_named {n : Nat} : EnvNamed n entryEnv := feed_named (fun x hx => by
  simp only [entryArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact num_named
  · exact slice_named
  · exact num_named)

theorem env₁_named {n : Nat} : EnvNamed n env₁ := envNamed_upd entry_named num_named

theorem env₂_named {n : Nat} : EnvNamed n env₂ := envNamed_bindAll env₁_named (fun x hx => by
  cases List.mem_singleton.mp hx; exact num_named)

theorem env₃_named {n : Nat} : EnvNamed n env₃ := envNamed_upd env₂_named bool_named

theorem zero_passed : jumpArgs slimTotal.M slimTotal.fn env₁ [4] [.const 0] = some [.int 0] := by
  have : jumpArgs slimTotal.M slimTotal.fn env₁ [4] [.const 0] = some [.int (⟨0, 0⟩ : W128).toInt] := rfl
  rw [this, Linear.const_zero]

theorem first_fill : ∃ s, serve feedDesk 2 [.int 0, .slice 3] feedHeap (.done (.ret (some (.int 3))) s) := by
  obtain ⟨w, hw⟩ : ∃ w, fillView ⟨⟨0, 0, [0]⟩, 3⟩ feedHeap.world = .ok 3 w := ⟨_, rfl⟩
  refine ⟨{ feedHeap with world := w }, ?_⟩
  show _ = after feedHeap _ _ (fillView ⟨⟨0, 0, [0]⟩, 3⟩ feedHeap.world)
  rw [hw]; rfl

theorem raw_load_is_reached : ∃ tr f fs s, JRuns 5 slim (serve feedDesk) (.live (.run ⟨1, 0, 0, entryEnv⟩ []) feedHeap) tr
      (.live (.run f fs) s) ∧ f.fn = 5 ∧ tr = [⟨2, [.int 0, .slice 3], .ret (some (.int 3))⟩] ∧
      Asks slim (.run f fs) 3 [.int 0, .slice 3, .int 0] := by
  have hu : ∀ (P : Prog) (r z : Nat), P.M.types = Checked.Examples.tys → P.fn.valTy[r]? = some 0 → z ≤ 1000 →
      BindOk P r (.int z) := fun _ _ _ h1 h2 h3 => ⟨0, h2, ok_u64 h1 (Linear.small h3)⟩
  obtain ⟨s₁, hs₁⟩ := first_fill
  have c0 : CallAt slimTotal ⟨1, 0, 0, entryEnv⟩ 2 [.int 0, .slice 3] := ⟨slimTotal.bs[0], _, _, rfl, rfl, rfl, rfl⟩
  have s1 := live_host (n := 5) (N := slim) (H := serve feedDesk) (fs := []) (s := feedHeap) (v := some (.int 3))
    (f' := ⟨1, 0, 1, env₁⟩) slim_total c0 rfl
    ⟨slimTotal.bs[0], _, rfl, rfl, .int 3, rfl, hu slimTotal 3 3 rfl rfl (by decide), rfl⟩ hs₁ env₁_named
  have s2 := live_term (s := s₁) (n := 5) (N := slim) (H := serve feedDesk) (f := ⟨1, 0, 1, env₁⟩) (fs := []) (B := slimTotal.bs[0])
    (s' := .run 1 0 env₂) slim_total rfl rfl
    (.br (B := slimTotal.bs[0]) rfl rfl ⟨slimTotal.bs[1], [.int 0], rfl, zero_passed,
      paramsOk_cons (hu slimTotal 4 0 rfl rfl (by decide)) paramsOk_nil, rfl⟩) env₂_named
  have s3 := live_inst (s := s₁) (n := 5) (N := slim) (H := serve feedDesk) (f := ⟨1, 1, 0, env₂⟩) (fs := []) (B := slimTotal.bs[1])
    (xs := [.int 0, .int 3]) (s' := .run 1 1 env₃) slim_total rfl rfl rfl (fun _ _ h => by cases h) (fun h => by cases h)
    (.val rfl rfl ⟨1, rfl, ok_bool rfl true⟩) env₃_named
  have s4 := live_term (s := s₁) (n := 5) (N := slim) (H := serve feedDesk) (f := ⟨1, 1, 1, env₃⟩) (fs := []) (B := slimTotal.bs[1])
    (s' := .run 2 0 env₃) slim_total rfl rfl
    (.cbrT (B := slimTotal.bs[1]) rfl rfl rfl ⟨slimTotal.bs[2], [], rfl, ja_nil, paramsOk_nil, rfl⟩) env₃_named
  have c1 : CallAt slimTotal ⟨1, 2, 0, env₃⟩ 5 [.int 0, .slice 3, .int 0] := ⟨slimTotal.bs[2], _, _, rfl, rfl, rfl, rfl⟩
  have e1 : Enter slim 5 [.int 0, .slice 3, .int 0] ⟨5, 0, 0, entryEnv⟩ :=
    ⟨slimGet, entryArgs, slim_get, rfl, entry_ok (B0 := slimGet.bs[0]) rfl rfl rfl rfl (by decide) rfl rfl rfl, rfl, rfl, rfl⟩
  have s5 := live_enter (s := s₁) (n := 5) (H := serve feedDesk) (fs := []) (N := slim) slim_total c1 e1 entry_named
  have s6 := live_inst (s := s₁) (n := 5) (N := slim) (H := serve feedDesk) (f := ⟨5, 0, 0, entryEnv⟩) (fs := [⟨1, 2, 0, env₃⟩])
    (B := slimGet.bs[0]) (xs := [.slice 3]) (s' := .run 0 1 env₁) slim_get rfl rfl rfl (fun _ _ h => by cases h)
    (fun h => by cases h) (.val rfl rfl (hu slimGet 3 3 rfl rfl (by decide))) env₁_named
  have s7 := live_inst (s := s₁) (n := 5) (N := slim) (H := serve feedDesk) (f := ⟨5, 0, 1, env₁⟩) (fs := [⟨1, 2, 0, env₃⟩])
    (B := slimGet.bs[0]) (xs := [.int 0, .int 3]) (s' := .run 0 2 env₁) slim_get rfl rfl rfl (fun _ _ h => by cases h)
    (fun h => by cases h) (.unit rfl rfl) env₁_named
  refine ⟨_, _, _, _, .step (.step (.step (.step (.step (.step (.step .init s1) s2) s3) s4) s5) s6) s7, rfl, rfl, ?_⟩
  exact ⟨slimGet, _, _, rfl, slim_get, .inl ⟨slimGet.bs[0], _, _, rfl, rfl, rfl, rfl⟩, rfl⟩

end Joined
