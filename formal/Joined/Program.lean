import Joined.Heap
import Joined.Needs

open Checked Model Calls Linear

namespace Joined

section
variable {M : Module} {X T : Nat → Pact} {pl : Plan} {size : Nat → Nat} {desk : Nat → List Val → Option Call}

theorem program_keeps_bounds_and_memory (hc : Closed M) (hp : PlanOk M X pl) (hT : Vetted M.fns.length M T)
    (hS : Served M T X size desk) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀)
    (hn : NamedConf M.fns.length (.run f₀ [])) (hpre : (T g).pre (ys.map seen)) {h₀' : Heap} (hi : Good size h₀') :
    JLockstep M.fns.length (JStep M.fns.length M (serve desk)) (JStep M.fns.length (apply M pl) (serve desk))
        (.live (.run f₀ []) h₀') (.live (.run f₀ []) h₀') ∧
      ∀ tr j, JRuns M.fns.length (apply M pl) (serve desk) (.live (.run f₀ []) h₀') tr j →
        ∃ c h, j = .live c h ∧ (Good size h ∨ ∃ k, c = .trap k) ∧
          ∀ k zs, Asks (apply M pl) c k zs → ∃ a, desk k (zs.map seen) = some a ∧ a.Need size := by
  have hH := heap_proved hS
  refine ⟨joint_lockstep hc hp hT hH h₀ hn hpre hi, fun tr j hr => ?_⟩
  obtain ⟨c₀, c, h, rfl, _, ht⟩ := joint_runs hc hp hT hH h₀ hn hpre hi hr
  refine ⟨c, h, rfl, ht.good.imp id (fun ⟨k, e⟩ => ⟨k, (same_trap ht.rel.same).mp e⟩), fun k zs ha => ?_⟩
  have hask := asks_same hc hp ht.rel ht.named ha
  exact hS.needs k _ (asked_outer hc ht.named hask) (asked_need hT ht.keeps ht.named hask)

end

def getBody : List Block := [
  ⟨[0, 1, 2], [⟨.sliceLen, [.val 1], some 3, none⟩, ⟨.checkBounds, [.val 2, .val 3], none, none⟩,
    ⟨.call, [.func 3, .val 0, .val 1, .val 2], some 4, none⟩], .ret (some (.val 4))⟩]

def totalBody : List Block := [
  ⟨[0, 1, 2], [⟨.call, [.func 2, .val 0, .val 1], some 3, none⟩], .br 1 [.const 0]⟩,
  ⟨[4], [⟨.lt, [.val 4, .val 3], some 5, none⟩], .cbr (.val 5) 2 [] 3 []⟩,
  ⟨[], [⟨.call, [.func 0, .val 0, .val 1, .val 4], some 6, none⟩, ⟨.call, [.func 4, .val 2, .val 6], none, none⟩,
    ⟨.add, [.val 4, .const 1], some 7, none⟩], .br 1 [.val 7]⟩,
  ⟨[], [], .ret none⟩]

def imported (params : List Nat) (ret : Option Nat) : Fn := { params, ret, valTy := [], consts := [], body := none, known := .none }

def feedModule : Module where
  fns := [
    { params := [0, 3, 0], ret := some 0, valTy := [0, 3, 0, 0, 0], consts := [], body := some getBody, known := .none },
    { params := [0, 3, 0], ret := none, valTy := [0, 3, 0, 0, 0, 1, 0, 0], consts := [.int ⟨0, 0⟩, .int ⟨0, 1⟩],
      body := some totalBody, known := .none },
    imported [0, 3] (some 0), imported [0, 3, 0] (some 0), imported [0, 0] none]
  types := Checked.Examples.tys
  cell := some 9

def getProg : Prog := ⟨feedModule, feedModule.fns[0], getBody⟩
def totalProg : Prog := ⟨feedModule, feedModule.fns[1], totalBody⟩

def outline (params : List Nat) : Prog := ⟨feedModule, feedModule.fns[2], [⟨params, [], .ret none⟩]⟩

def below (i s : Nat) : Row := ⟨[(1, val i), (-1, len s)], -1⟩
def upTo (v s : Nat) : Row := ⟨[(1, val v), (-1, len s)], 0⟩
def natural (v : Nat) : Row := ⟨[(-1, val v)], 0⟩

def getCert : Cert where
  blocks := [{ inv := [below 2 1] }]
  edges := []
  checks := [{ inst := 1, below := [⟨1, 0⟩, ⟨1, 2⟩] }]

def totalCert : Cert where
  blocks := [{}, { inv := [upTo 3 1] },
    { inv := [upTo 3 1, ⟨[(1, val 4), (-1, val 3)], -1⟩], proved := [{ place := 0, proofs := [[⟨1, 1⟩, ⟨1, 0⟩]] }] }, {}]
  edges := [edge 0 1 [[⟨1, 0⟩]], edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]], edge 1 3 [], edge 2 1 [[⟨1, 0⟩]]]
  calls := [2]

def recvCert : Cert := { blocks := [{}], edges := [], post := [upTo RESULT 1] }

def rules : Nat → Option (Prog × Cert) := fun g =>
  if g = 0 then some (getProg, getCert) else if g = 1 then some (totalProg, totalCert)
  else if g = 2 then some (outline [0, 1], recvCert) else none

theorem get_accepted : (acceptWith getProg (promisesOf rules) getCert).val = true := by decide

theorem total_accepted : (acceptWith totalProg (promisesOf rules) totalCert).val = true := by decide

def getNeeds : Cert where
  blocks := [{ typed := [Linear.val 2], proved := [{ place := 2, proofs := [[⟨1, 4⟩, ⟨1, 2⟩], [⟨1, 0⟩]] }] }]
  edges := []

def totalNeeds : Cert where
  blocks := [{}, {}, {}, {}]
  edges := [edge 0 1 [], edge 1 2 [], edge 1 3 [], edge 2 1 []]

def loadCert : Cert := { blocks := [{ inv := [below 2 1, natural 2] }], edges := [] }

def needs : Nat → Option (Prog × Cert) := fun g =>
  if g = 0 then some (getProg, getNeeds) else if g = 1 then some (totalProg, totalNeeds)
  else if g = 3 then some (outline [0, 1, 2], loadCert) else none

def together : Nat → List (Nat × Nat) := fun g => if g = 4 then [] else [(0, 1)]

def feedNeeds (size : Nat → Nat) : Nat → Pact := meet (hands size together) (pactsOf needs)

def feedPlan : Plan := fun g => if g = 0 then getCert.insideAll else totalCert.alwaysAll

def num (x : Option Val) : Nat := match x with
  | some (.int z) => z.toNat
  | _ => 0

def feedDesk : Nat → List Val → Option Call := fun g ys =>
  if g = 2 then some (.fill (num ys[0]?)) else if g = 3 then some (.load (num ys[0]?) (num ys[2]?))
  else if g = 4 then some (.vec (num ys[0]?) (.push (num ys[1]?))) else none

theorem feed_moves : (feedPlan 1).calls = [2] ∧ (feedPlan 0).entryChecks = [1] ∧ (feedPlan 0).checks = [] := by decide

theorem feed_functions {g : Nat} {P : Prog} (h : progAt feedModule g = some P) :
    (g = 0 ∧ P = getProg) ∨ (g = 1 ∧ P = totalProg) := by
  match g with
  | 0 => cases h; exact .inl ⟨rfl, rfl⟩
  | 1 => cases h; exact .inr ⟨rfl, rfl⟩
  | 2 => cases h
  | 3 => cases h
  | 4 => cases h
  | g + 5 => simp [progAt, feedModule] at h

theorem feed_closed : Closed feedModule := (moduleOk_sound (by decide)).1

theorem feed_planOk : PlanOk feedModule (pactsOf rules) feedPlan := by
  intro g P hP
  rcases feed_functions hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fnOk_of (inside_fnOk get_accepted rfl (book_agreed _) rfl)
  · exact fnOk_of (own_fnOk total_accepted rfl rfl (book_agreed _) rfl)

theorem feed_vetted (n : Nat) (size : Nat → Nat) : Vetted n feedModule (feedNeeds size) := by
  refine vetted_meet (carried_vetted (fun g P hP => ?_)) (book_vetted (m := .plain) (fun g P hP => ?_))
  · rcases feed_functions hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases feed_functions hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨getNeeds, rfl, by decide, by decide, by decide⟩
    · exact ⟨totalNeeds, rfl, by decide, by decide, by decide⟩

theorem outer_cases {g : Nat} (h : Outer feedModule g) : g = 2 ∨ g = 3 ∨ g = 4 := by
  obtain ⟨h1, h2⟩ := h
  have : g < 5 := h1
  match g with
  | 0 => cases h2
  | 1 => cases h2
  | 2 => exact .inl rfl
  | 3 => exact .inr (.inl rfl)
  | 4 => exact .inr (.inr rfl)

theorem feed_served (size : Nat → Nat) : Served feedModule (feedNeeds size) (pactsOf rules) size feedDesk where
  needs := fun g ys hP hpre => by
    rcases outer_cases hP with rfl | rfl | rfl
    · exact ⟨_, rfl, trivial⟩
    · refine ⟨_, rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hpre
      obtain ⟨h, e1, e2⟩ := h1 (0, 1) (by decide)
      have hrow : (below 2 1).Holds (paramNode ys [0, 1, 2]) := h2 _ (by decide)
      have hnat : (natural 2).Holds (paramNode ys [0, 1, 2]) := h2 _ (by decide)
      have hlen : paramNode ys [0, 1, 2] (Linear.len 1) = size h := by
        show ((match ys[1]? with | none => 0 | some x => (lenOf x : Int)) : Int) = _
        rw [e2]; rfl
      have hidx : (num ys[2]? : Int) = max 0 (paramNode ys [0, 1, 2] (Linear.val 2)) := by
        show _ = max (0 : Int) ((match ys[2]? with | none => 0 | some x => (match x with | .int z => z | _ => 0)) : Int)
        unfold num
        split <;> rename_i x hx
        · rw [hx]; simp only; omega
        · cases hy : ys[2]? with
          | none => rfl
          | some y => cases y <;> first | rfl | exact absurd hy (hx _)
      simp only [Row.Holds, below, natural, Lin.eval, hlen] at hrow hnat
      have e1 : num ys[0]? = h := by rw [e1]; rfl
      show num ys[2]? < size (num ys[0]?)
      rw [e1]
      omega
    · exact ⟨_, rfl, trivial⟩
  says := fun g ys c v hP hpre hc hs => by
    rcases outer_cases hP with rfl | rfl | rfl
    · cases hc
      obtain ⟨n, hn, rfl⟩ := hs
      obtain ⟨h, e1, e2⟩ := hpre.1 (0, 1) (by decide)
      refine ⟨fun _ r hr => ?_, trivial, trivial⟩
      cases List.mem_singleton.mp (show r ∈ [upTo RESULT 1] from hr)
      show (upTo RESULT 1).Holds (resultNode ys [0, 1] (some (.int n)))
      have hlen : resultNode ys [0, 1] (some (.int n)) (Linear.len 1) = size h := by
        show ((match ys[1]? with | none => 0 | some x => (lenOf x : Int)) : Int) = _
        rw [e2]; rfl
      have hres : resultNode ys [0, 1] (some (.int n)) (Linear.val RESULT) = n := rfl
      have e1 : num ys[0]? = h := by rw [e1]; rfl
      rw [e1] at hn
      simp only [Row.Holds, upTo, Lin.eval, hlen, hres]
      omega
    · exact ⟨trivial, trivial, fun _ r hr => by cases hr⟩
    · exact ⟨trivial, trivial, trivial⟩

end Joined
