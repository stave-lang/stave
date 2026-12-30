import A64Stave.Corpus
import A64Stave.Print

set_option autoImplicit false

namespace A64Stave.Test.PrintFloat

open A64 (Width)
open A64Run (E Rhs Cnd Prog Sig Fn Callee fbase)
open A64Stave.Print (Src function lit64)

def text (args : List (Width × Nat)) (ret : Width) (fret : Bool) (ps : List Prog) (heads : List (List Width) := []) (size : Nat := 0)
    (cs : List (String × Callee) := []) (loose : List (List Bool) := []) : Except String String :=
  let g : Sig := ⟨args.map (·.1), ret, 64, [], true, args.map (·.2), fret⟩
  let u : Fn := { code := [], sig := g, lo := 0, size, heads := (g.args :: heads).map fun ws => ⟨0, ws, A64Run.entrySt g⟩, callees := cs.map (·.2) }
  function ⟨"f", cs.map (·.1), u, ps, loose⟩

def d2 : List (Width × Nat) := [(.x, 64), (.x, 65)]
def d3 : List (Width × Nat) := [(.x, 64), (.x, 65), (.x, 66)]

def line (r : Except String String) (n : Nat) : String :=
  match r with
  | .ok t => ((t.splitOn "\n").getD n "").trimAscii.toString
  | .error e => s!"refused: {e}"

def X (i : Nat) : Width × E := (.x, .var .x i)
def W (i : Nat) : Width × E := (.w, .var .w i)

def opX (args : List (Width × Nat)) (g : Nat) (as : List (Width × E)) : String :=
  line (text args .x (g < 10) [.callT .x (fbase + g) as (.ret (.var .x args.length))]) 1
def opW (args : List (Width × Nat)) (g : Nat) (as : List (Width × E)) : String :=
  line (text args .w false [.callT .w (fbase + g) as (.ret (.var .w args.length))]) 1

#guard line (text d2 .x true [.callT .x fbase [X 0, X 1] (.ret (.var .x 2))]) 0 == "pub fn f(v0: f64, v1: f64) -> f64 {"
#guard opX d2 0 [X 0, X 1] == "let v2: f64 = (v0 + v1);"
#guard opX d2 1 [X 1, X 0] == "let v2: f64 = (v1 - v0);"
#guard opX d2 2 [X 0, X 1] == "let v2: f64 = (v0 * v1);"
#guard opX d2 3 [X 0, X 1] == "let v2: f64 = (v0 / v1);"
#guard opX d2 4 [X 0, X 1] == "let v2: f64 = (-(v0 * v1));"
#guard opX d3 5 [X 0, X 1, X 2] == "let v3: f64 = v1.fma(v2, v0);"
#guard opX [(.w, 0)] 6 [W 0] == "let v1: f64 = ((v0 as% i32) as f64);"
#guard opX [(.w, 0)] 7 [W 0] == "let v1: f64 = (v0 as f64);"
#guard opX [(.x, 0)] 8 [X 0] == "let v1: f64 = ((v0 as% i64) as~ f64);"
#guard opX [(.x, 0)] 9 [X 0] == "let v1: f64 = (v0 as~ f64);"
#guard opX [(.x, 64)] 10 [X 0] == "let v1: u64 = ((v0 as| i64) as% u64);"
#guard opX [(.x, 64)] 11 [X 0] == "let v1: u64 = (v0 as| u64);"
#guard opW [(.x, 64)] 0 [X 0] == "let v1: u32 = ((v0 as| i32) as% u32);"
#guard opW [(.x, 64)] 1 [X 0] == "let v1: u32 = (v0 as| u32);"
#guard opW d2 2 [X 0, X 1] == "let v2: u32 = (v0 < v1).select(0u32, (v0 == v1).select(1u32, (v0 > v1).select(2u32, 3u32)));"
#guard opX d2 12 [X 0] == "refused: float operation 12 has no Stave text"

#guard line (text d2 .x true [.ret (.bin .xor (.var .x 0) (.lit 0x8000000000000000))]) 1 == "return (-v0);"
#guard line (text d2 .x true [.ret (.bin .and (.var .x 0) (.lit 0x7fffffffffffffff))]) 1 == "return v0.abs();"
#guard line (text d2 .x true [.bind .x (.sel (.cmp .eq .x (.var .x 0) (.lit 0)) (.var .x 1) (.lit 0x3ff0000000000000)) (.ret (.var .x 2))]) 1 ==
  "let v2: f64 = (f64x2.splat(v0).bitcast::<u64x2>().extract::<0>() == 0u64).select(v1, 1.0f64);"
#guard line (text [(.x, 0)] .x true [.ret (.var .x 0)]) 1 == "return u64x2.splat(v0).bitcast::<f64x2>().extract::<0>();"

def nanBits : String := "refused: the result depends on the bits of a NaN, which Stave leaves open"

#guard line (text d2 .x false [.callT .x fbase [X 0, X 1] (.ret (.var .x 2))]) 0 == nanBits
#guard line (text d2 .x false [.callT .x fbase [X 0, X 1] (.ret (.bin .and (.var .x 2) (.lit 0x7fffffffffffffff)))]) 0 == nanBits
#guard line (text d2 .w false [.callT .x fbase [X 0, X 1] (.ite (.bit .x (.var .x 2) 51) (.ret (.lit 1)) (.ret (.lit 2)))]) 0 == nanBits
#guard line (text [(.w, 0)] .x false [.callT .x (fbase + 7) [W 0] (.ret (.var .x 1))]) 2 ==
  "return f64x2.splat(v1).bitcast::<u64x2>().extract::<0>();"

def reads : String × Callee := ("bits", ⟨⟨[.x], .x, 0, [], true, [64], false⟩, true⟩)
#guard line (text d2 .x false [.callT .x 0 [X 1] (.ret (.var .x 2))] [] 0 [reads] [[false]]) 1 == "let v2: u64 = bits(v1);"
#guard line (text d2 .x false [.callT .x fbase [X 0, X 1] (.callT .x 0 [X 2] (.ret (.var .x 3)))] [] 0 [reads] [[false]]) 0 ==
  nanBits ++ ": bits reads the bits of an argument"

def array (off : E) : Except String String :=
  text [(.x, 0), (.x, 64)] .x true [.callT .x fbase [X 1, X 1] (.store .x 16 (.lit 0) (.lit 0) (.store .x 16 (.lit 8) (.var .x 1)
    (.store .x 16 off (.var .x 2) (.load .x (.lit 0) (.ret (.var .x 3))))))] [] 16
#guard (array (.shi .lsl (.bin .and (.var .x 0) (.lit 1)) 3)).toOption.map (·.splitOn "\n") == some
  ["pub fn f(v0: u64, v1: f64) -> f64 {", "    let mut z00: f64 = 0.0f64;", "    let mut z02: f64 = 0.0f64;", "    let v2: f64 = (v1 + v1);",
    "    z00 = 0.0f64;", "    z02 = v1;", "    let i3: u64 = (((v0 & 1u64) <<% 3u64) >>% 3u64);", "    let x3: f64 = v2;",
    "    z00 = (i3 == 0u64).select(x3, z00);", "    z02 = (i3 == 1u64).select(x3, z02);", "    let v3: f64 = z00;", "    return v3;", "}", ""]
#guard line (array (.shi .lsl (.bin .and (.var .x 0) (.lit 1)) 2)) 0 == "refused: a computed stack offset is not shown to be a multiple of 8"

#guard lit64 0 == "0.0f64" && lit64 (2 ^ 63) == "(-0.0f64)" && lit64 0x3fb999999999999a == "0.1f64" && lit64 1 == "5.0e-324f64"
#guard lit64 0x7fefffffffffffff == "1.7976931348623157e308f64" && lit64 0x41efffffffe00000 == "4294967295.0f64"
#guard lit64 (0x7ff * 2 ^ 52) == "(1.0f64 / 0.0f64)" && lit64 (0xfff * 2 ^ 52) == "(-1.0f64 / 0.0f64)"
#guard lit64 0x7ff0000000000001 == "u64x2.splat(9218868437227405313u64).bitcast::<f64x2>().extract::<0>()"

def scaled (names : String) : List (String × Option Nat) :=
  (A64Stave.Corpus.liftAll ["fn flt d 1 d 0 %page:8:0 %page:9:1 %ldrd:1:8:0 %ldrd:2:9:1 1f420400 d65f03c0 =3fe8dd2f1a9fbe77 =3ff3c083126e978d" ++ names]).map fun (n, r) => (n, r.toOption.map (·.code))

#guard scaled "" == [("flt", some 6)] && scaled " &?table:fixed:.rodata.cst8" == [("flt", some 6)]

end A64Stave.Test.PrintFloat
