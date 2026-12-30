import A64Safe.ExclEnd
import A64Safe.Find

set_option autoImplicit false

namespace A64Safe.Excl

open A64 A64Run A64Safe.All

def tries (bs : List SBlk) : Bool := bs.any fun b => (bare b.moves).any fun m => m.mark == some true

def lend (f g : Cfg) : Cfg :=
  { f with M := (f.M ++ g.M).eraseDups, term := true, cut := max f.cut g.cut, invs := (f.invs.zip g.invs).map fun p => { p.1 with rank := p.2.rank } }

def pick (accept : Cfg → Bool) (f g : Cfg) : Option Cfg := [g, lend f g].find? accept

def noted : String := "; every run ends only if an exclusive store succeeds at some time, that is if only finitely many exclusive stores of the run fail [assume excl_ends]"

def tried (f vs : String) (binds said : String) : String :=
  let said := (said.splitOn "\n\n").headD ""
  let said := said.replace s!"∃ ans, Heard {f}.fn.u base s ans ∧ " s!"∃ ans, (Heard {f}.fn.u base s ans ∧ Late {f}.fn.u.sig.ret noCalls {f}.blocks k n 0 {vs} noMem M [] ans) ∧ "
  let said := said.replace "A64Safe.fine_" "A64Safe.Excl.fine_"
  s!"theorem {f}.tried {binds} (n : Nat) (hn : LastBy n s) (k : Nat) :\n{(said.dropEnd 2).toString} hn k\n\n"

end A64Safe.Excl
