#!/usr/bin/env python3
import io
import os
import sys
import tokenize
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

import plant_faults
import randprog


FIXTURE_IR_MEM = """stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
type t1 int u size
type t2 int s 64
type t3 int s 32
type t4 bool
type t5 ref mut t0
type t6 array t0 8
type t7 ref mut t6
type t8 tuple t0 t0
type t9 ref mut t8
main @1
fn @0 main.p_0(t7, t1) -> t0 {
b0(%0: t7, %1: t1):
  %2 = slot t5
  %3 = slot t5
  store () %2 10
  store () %3 20
  %4 = load t0 %2
  %5 = load t0 %3
  %6 = add t0 %4 %5 !1
  br b1(0, %6, %4)
b1(%7: t1, %8: t0, %9: t0):
  %10 = lt t4 %7 8
  cbr %10 b2() b3()
b2():
  check.bounds () %7 8 !2
  %11 = addr.elem t5 %0 %7
  %12 = load t0 %11
  %13 = add.wrap t0 %12 1
  %14 = addr.elem t5 %0 %7
  store () %14 %13
  %15 = call t0 @2 %12 !3
  %16 = addr.elem t5 %0 %7
  %17 = load t0 %16
  %18 = select t0 %10 %17 %12
  %19 = cast.wrap t3 %18
  %20 = cast t2 %19
  %21 = shl t0 %18 %7 !4
  %22 = div t0 %18 3 !5
  %23 = make t8 %18 %22
  %24 = add.wrap t1 %7 1
  %25 = add.wrap t0 %8 %15
  %26 = xor t0 %9 %17
  br b1(%24, %25, %26)
b3():
  %27 = add.wrap t0 %8 %9
  ret %27
}
fn @1 main.main() -> t3 {
b0():
  ret 0
}
fn @2 main.helper(t0) -> t0 {
b0(%0: t0):
  ret %0
}
"""

FIXTURE_IR_ADDR = """stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
type t1 int u size
type t2 bool
type t3 ref mut t0
type t4 tuple t0 t0
type t5 ref mut t4
fn @0 main.p_0(t5, t0) -> t0 {
b0(%0: t5, %1: t0):
  %2 = addr.field t3 %0 0
  %3 = load t0 %2
  %4 = add.wrap t0 %3 %1
  %5 = addr.field t3 %0 0
  store () %5 %4
  %6 = addr.field t3 %0 0
  %7 = load t0 %6
  %8 = addr.field t3 %0 1
  %9 = load t0 %8
  %10 = sub t0 %7 %9 !1
  ret %10
}
"""

FIXTURE_IR_MULTI_BACK = """stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
type t1 bool
fn @0 main.p_0(t0) -> t0 {
b0(%0: t0):
  br b1(0, %0)
b1(%1: t0, %2: t0):
  %3 = lt t1 %1 6
  cbr %3 b2() b5()
b2():
  %4 = add.wrap t0 %1 1
  %5 = eq t1 %1 2
  cbr %5 b3() b4()
b3():
  br b1(%4, %2)
b4():
  %6 = add.wrap t0 %2 3
  br b1(%4, %6)
b5():
  ret %2
}
"""

FIXTURE_IR_NONZERO = """stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
fn @0 main.p_0(t0, t0) -> t0 {
b0(%0: t0, %1: t0):
  check.nonzero () %1 !1
  %2 = div t0 %0 %1 !2
  ret %2
}
"""

FIXTURE_IR_DYN_LOOP = """stave.ir 4 "x86_64-linux-v2" release opt
type t0 int u 64
type t1 bool
fn @0 main.p_0(t0) -> t0 {
b0(%0: t0):
  br b1(0, 0)
b1(%1: t0, %2: t0):
  %3 = lt t1 %1 %0
  cbr %3 b2() b3()
b2():
  %4 = add.wrap t0 %2 %1
  %5 = add.wrap t0 %1 1
  br b1(%5, %4)
b3():
  ret %2
}
"""


class TestNet(unittest.TestCase):
    def test_determinism_all_kinds(self):
        new_kinds = ["alias_mut", "loop_traps", "struct_ret", "early_exit", "nested_loops", "int_edges"]
        for k in new_kinds:
            self.assertIn(k, randprog.KINDS)
        for k in randprog.KINDS:
            if k == "all":
                continue
            b1 = randprog.gen_bundle(12345, k, "p_0", allow_traps=True)
            b2 = randprog.gen_bundle(12345, k, "p_0", allow_traps=True)
            self.assertEqual(b1.decls, b2.decls, f"non-deterministic kind {k}")
            self.assertEqual(b1.is_trapping, b2.is_trapping, f"trap flag mismatch {k}")
        self.assertTrue(randprog.gen_bundle(77, "loop_traps", "p_0", allow_traps=True).is_trapping)

    def test_all_kind_weights_cover_new_kinds(self):
        seen_nontrap = set()
        seen_trap = set()
        for sd in range(1, 500):
            seen_nontrap.add(randprog.pick_effective_kind(sd, "all", allow_traps=False))
            seen_trap.add(randprog.pick_effective_kind(sd, "all", allow_traps=True))
        for k in ["alias_mut", "struct_ret", "early_exit", "nested_loops", "int_edges"]:
            self.assertIn(k, seen_nontrap)
        self.assertNotIn("traps", seen_nontrap)
        self.assertNotIn("loop_traps", seen_nontrap)
        self.assertIn("traps", seen_trap)
        self.assertIn("loop_traps", seen_trap)

    def test_zero_comments_in_python_files(self):
        for fname in ("randprog.py", "plant_faults.py", "test_net.py"):
            path = os.path.join(HERE, fname)
            with open(path, "r", encoding="utf-8") as f:
                src = f.read()
            tokens = tokenize.generate_tokens(io.StringIO(src).readline)
            for tok_type, tok_str, start, _, _ in tokens:
                if tok_type == tokenize.COMMENT:
                    self.assertTrue(
                        start[0] == 1 and tok_str.startswith("#!"),
                        f"comment in {fname}:{start[0]}: {tok_str}",
                    )

    def test_zero_comments_in_generated_stave(self):
        for k in randprog.KINDS:
            if k == "all":
                continue
            for sd in (10, 21, 32):
                b = randprog.gen_bundle(sd, k, "p_0", allow_traps=True)
                src = randprog.assemble_source([b], "native")
                self.assertNotIn("//", src, f"line comment in generated {k} seed {sd}")
                self.assertNotIn("/*", src, f"block comment in generated {k} seed {sd}")

    def test_opt_switches_comparison_logic(self):
        ok1 = {"status": "ok", "rc": 0, "digests": {0: 111, 1: 222}}
        ok2 = {"status": "ok", "rc": 0, "digests": {0: 111, 1: 222}}
        ok_bad = {"status": "ok", "rc": 0, "digests": {0: 111, 1: 999}}
        self.assertIsNone(randprog.compare_opt_results(ok1, ok2, 2))
        d = randprog.compare_opt_results(ok1, ok_bad, 2)
        self.assertEqual(d["type"], "value")
        self.assertEqual(d["index"], 1)

        t1 = {"status": "trap", "rc": 101, "kind": "Bounds", "file": "p.stv", "line": 42, "raw": ""}
        t2 = {"status": "trap", "rc": 101, "kind": "Bounds", "file": "p.stv", "line": 42, "raw": ""}
        t_kind = {"status": "trap", "rc": 101, "kind": "Overflow", "file": "p.stv", "line": 42, "raw": ""}
        t_line = {"status": "trap", "rc": 101, "kind": "Bounds", "file": "p.stv", "line": 43, "raw": ""}
        t_file = {"status": "trap", "rc": 101, "kind": "Bounds", "file": "q.stv", "line": 42, "raw": ""}
        t_unk = {"status": "trap", "rc": 101, "kind": "Bounds", "file": "<unknown>", "line": 0, "raw": ""}
        self.assertIsNone(randprog.compare_opt_results(t1, t2, 1))
        self.assertEqual(randprog.compare_opt_results(t1, t_kind, 1)["type"], "trap_kind")
        self.assertEqual(randprog.compare_opt_results(t1, t_line, 1)["type"], "trap_site")
        self.assertEqual(randprog.compare_opt_results(t1, t_file, 1)["type"], "trap_site")
        self.assertEqual(randprog.compare_opt_results(t1, t_unk, 1)["type"], "trap_site")
        self.assertEqual(randprog.compare_opt_results(ok1, t1, 1)["type"], "ok_vs_trap")
        self.assertEqual(randprog.compare_opt_results(t1, ok1, 1)["type"], "trap_vs_ok")

        ok_two_bad = {"status": "ok", "rc": 0, "digests": {0: 888, 1: 222, 2: 999}}
        ok_three = {"status": "ok", "rc": 0, "digests": {0: 111, 1: 222, 2: 333}}
        self.assertEqual(randprog.find_opt_diff_indices(ok_three, ok_three, 3), [])
        self.assertEqual(randprog.find_opt_diff_indices(ok_three, ok_two_bad, 3), [0, 2])
        self.assertIsNone(randprog.find_opt_diff_indices(ok_three, t1, 3))
        self.assertIsNone(randprog.find_opt_diff_indices(t1, ok_three, 3))

    def test_opt_switch_batch_reports_all_failing_seeds(self):
        import tempfile

        class FakeRunner:
            def __init__(self):
                self.single_calls = 0

            def run_leg(self, leg, npath, sdir, tag):
                if sdir.endswith("_3"):
                    return {"status": "ok", "rc": 0, "digests": {0: 10, 1: 20, 2: 30}}
                seed = int(os.path.basename(sdir).split("_")[1])
                return {"status": "ok", "rc": 0, "digests": {0: seed}}

            def dump_release_ir(self, npath, sdir, tag):
                return os.path.join(sdir, f"{tag}.ir"), None

            def run_ir_opt(self, ir_path, cfg):
                return os.path.basename(ir_path), None

            def emit_link_run_ir(self, opt_text, sdir, tag):
                if opt_text.startswith("b"):
                    return {"status": "ok", "rc": 0, "digests": {0: 99, 1: 20, 2: 88}}
                self.single_calls += 1
                seed = int(os.path.basename(sdir).split("_")[1])
                if seed in (100, 102):
                    return {"status": "ok", "rc": 0, "digests": {0: seed + 1}}
                return {"status": "ok", "rc": 0, "digests": {0: seed}}

        runner = FakeRunner()
        with tempfile.TemporaryDirectory() as td:
            res = randprog.eval_opt_switch_batch(
                runner, [100, 101, 102], "int_edges", ["debug", "opt-full"], td
            )
        self.assertEqual([r["seed"] for r in res], [100, 101, 102])
        self.assertEqual(len(res[0]["diffs"]), 1)
        self.assertEqual(len(res[1]["diffs"]), 0)
        self.assertEqual(len(res[2]["diffs"]), 1)
        self.assertEqual(runner.single_calls, 2)

    def test_plant_faults_inventory(self):
        self.assertEqual(len(plant_faults.FAULTS), 15)
        counts = {}
        for phase, fid, desc in plant_faults.FAULTS:
            counts[phase] = counts.get(phase, 0) + 1
            self.assertIn(fid, plant_faults.TRANSFORMS)
            self.assertTrue(len(desc) > 5)
        self.assertEqual(counts, {"mem": 3, "scalar": 3, "loops": 3, "checks": 3, "regs": 3})

    def test_all_15_plant_transforms_on_fixtures(self):
        for _, fid, _ in plant_faults.FAULTS:
            out, changed = plant_faults.apply_fault(FIXTURE_IR_MEM, fid)
            self.assertTrue(changed, f"fault {fid} did not apply to fixture")
            self.assertNotEqual(out, FIXTURE_IR_MEM, f"fault {fid} produced identical IR")
            out2, changed2 = plant_faults.apply_fault(FIXTURE_IR_MEM, fid)
            self.assertTrue(changed2)
            self.assertEqual(out, out2, f"fault {fid} is not deterministic")
            self.assertIn("fn @0 main.p_0(", out)
            self.assertIn("fn @1 main.main(", out)
            self.assertEqual(out.count("{"), out.count("}"))

    def test_specific_plant_transform_behaviors(self):
        out_stale, ch = plant_faults.apply_fault(FIXTURE_IR_ADDR, "mem_stale_load_forward")
        self.assertTrue(ch)
        self.assertNotIn("%7 = load", out_stale)

        out_drop, ch = plant_faults.apply_fault(FIXTURE_IR_ADDR, "mem_drop_store")
        self.assertTrue(ch)
        self.assertNotIn("store ()", out_drop)

        out_cmp, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "scalar_cmp_flip")
        self.assertTrue(ch)
        self.assertIn("= le t4", out_cmp)

        out_sel, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "scalar_select_swap")
        self.assertTrue(ch)
        self.assertIn("select t0 %10 %12 %17", out_sel)

        out_cast, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "scalar_drop_cast_ext")
        self.assertTrue(ch)
        self.assertIn("and t2", out_cast)

        out_b, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "checks_drop_bounds")
        self.assertTrue(ch)
        self.assertNotIn("check.bounds", out_b)

        out_w, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "checks_arith_to_wrap")
        self.assertTrue(ch)
        self.assertIn("add.wrap t0 %4 %5", out_w)

        out_sh, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "checks_drop_div_shift")
        self.assertTrue(ch)
        self.assertIn("shl.wrap t0", out_sh)

        out_nz, ch = plant_faults.apply_fault(FIXTURE_IR_NONZERO, "checks_drop_div_shift")
        self.assertTrue(ch)
        self.assertNotIn("check.nonzero", out_nz)

        out_lp, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "loops_drop_last_iter")
        self.assertTrue(ch)
        self.assertIn("lt t4 %7 7", out_lp)

        out_dyn_lp, ch = plant_faults.apply_fault(FIXTURE_IR_DYN_LOOP, "loops_drop_last_iter")
        self.assertTrue(ch)
        self.assertIn("= sub.sat t0 %0 1", out_dyn_lp)
        self.assertNotIn("sub.wrap", out_dyn_lp)

        out_mb, ch = plant_faults.apply_fault(FIXTURE_IR_MULTI_BACK, "loops_bad_ind_step")
        self.assertTrue(ch)
        self.assertIn("br b1(%1, %2)", out_mb)

        out_sl, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "regs_slot_alias")
        self.assertTrue(ch)
        self.assertEqual(out_sl.count("= slot t5"), 1)

        out_mk, ch = plant_faults.apply_fault(FIXTURE_IR_MEM, "regs_tuple_field_swap")
        self.assertTrue(ch)
        self.assertIn("make t8 %18 %18", out_mk)


if __name__ == "__main__":
    unittest.main()
