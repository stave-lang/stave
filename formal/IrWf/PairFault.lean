import IrWf.Pair
import IrText.Sample
set_option autoImplicit false

namespace Ir.Pair.Planted

open Read.Sample (top f g text swapped)

def yes : Check := fun _ _ _ => .ok ()
def no : Check := fun _ _ _ => .error (.unsupported "asked")

def looked (chk : Check) (a b : List String) (n : FnId) : String :=
  match Read.texts [text (top "checked" ++ a), text (top "opt" ++ b)] with
  | .ok [A, B] => match look chk A B n with
    | .absent => "absent"
    | .same => "same"
    | .fits => "fits"
    | .refused (.differs _ _ m) => m
    | .refused (.unsupported m) => m
    | .refused _ => "other"
  | .ok _ => "count"
  | .error _ => "unread"

def headed (h : String) : List String := swapped "fn @0 app.f(t0, t1) -> t0 site 0 {" h f

#guard looked no f f 0 == "same"
#guard looked no f f 1 == "absent"
#guard looked no f (swapped "  ret %4" "  ret %0" f) 0 == "asked"
#guard looked yes f (swapped "  ret %4" "  ret %0" f) 0 == "fits"
#guard looked yes f (headed "fn @0 app.f(t0, t1) -> t0 altstack site 0 {") 0 == "another header: altstack mark"
#guard looked yes f (headed "fn @0 app.f(t0, t1) -> t0 known site 0 {") 0 == "another header: known mark"
#guard looked yes f (headed "fn @0 app.f(t0, t1) -> t0 {") 0 == "another header: place"
#guard looked yes f (headed "fn @0 app.f(t0, t1) -> t0 needs(avx2) site 0 {") 0 == "another header: CPU features"
#guard looked yes (headed "fn @0 app.f(t0, t1) -> t0 symbol \"f\" library \"a\" site 0 {") (headed "fn @0 app.f(t0, t1) -> t0 symbol \"f\" library \"b\" site 0 {") 0
  == "another header: library"
#guard looked yes (headed "fn @0 app.f(t0, t1) -> t0 symbol \"f\" site 0 {") (headed "fn @0 app.f(t0, t1) -> t0 symbol \"f\" library \"b\" site 0 {") 0
  == "another header: library"
#guard looked yes (f ++ g "@0") f 1 == "the output lacks the function"
#guard looked no f (f ++ g "@0") 1 == "asked"
#guard (match Read.texts [text (top "checked" ++ f), text (top "opt" ++ f ++ g "@0")] with
  | .ok [A, B] => every yes A B && !every no A B
  | _ => false)

end Ir.Pair.Planted
