import copy, importlib.util, json, os, sys, tempfile, tomllib, unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
FIXTURE = os.path.join(ROOT, "tests", "golden", "unsafe-report")
spec = importlib.util.spec_from_file_location("unsafe_core", os.path.join(HERE, "unsafe_core.py"))
core = importlib.util.module_from_spec(spec)
spec.loader.exec_module(core)

TABLE = """words = ["intrinsic"]

[[primitive]]
name = "slots"
contract = "Slot i holds a value."
files = ["std/a.stv"]
core = ["std/a.stv"]
sites = 2
lines = 9
outside = false
basis = "lean"
theorems = ["Buffers/Ops.push_full"]
assumes = []

[[primitive]]
name = "syscall"
contract = "The kernel touches what it is lent."
files = ["runtime/", "std/a.stv"]
default = ["std/a.stv:impl"]
core = []
sites = 1
lines = 1
outside = true
basis = "assumption"
theorems = []
assumes = ["The kernel keeps to its documents."]

[trusting]
"std/a.stv" = ["A.f text"]

[known_paths]
absent = ["runtime.os.pread64"]
runtime-wasm = ["runtime.start.entry_wasm"]

[cost]
bodies_percent = 5
instructions_percent = 0.5

[cost.bodies]
empty = 100

[cost.instructions]
print = 100000
"""

FILES = {
    "std/a.stv": "",
    "std/map.stv": "pub struct X<K> {}\nimpl<K: Eq> X<K> {\n    pub fn new() { let c = '{'; }\n}\n",
    "runtime/os.stv": "pub fn read() {}\npub fn fork() {}\n",
    "runtime/syscalls.list": "read\nsend_file\ntls x\nexit compiler\n",
    "runtime/x/sys.stv": "pub const NR_READ: usize = 0;\npub const NR_SEND_FILE: usize = 1; // const NR_GONE\npub const NR_TLS: usize = 2;\n",
    "runtime/y/sys.stv": "pub const NR_READ: usize = 3;\npub const NR_SEND_FILE: usize = 4;\n",
    "runtime-wasm/os.stv": "pub fn read() {}\npub fn fork() {}\n",
    "runtime-gpu/os.stv": "pub fn read() {}\npub fn fork() {}\n",
    "runtime-gpu/thread.stv": "pub fn start() {}\n",
    "runtime-wasm/start.stv": "pub fn entry_wasm() {}\n",
    "runtime/thread.stv": "pub fn start() {}\n",
    "runtime-wasm/thread.stv": "pub unsafe(\"x\") fn start() {}\n",
    "compiler/src/effects.stv": "f(\"runtime.os.read\");\nf(\"runtime.os.pread64\"); // \"runtime.os.gone\"\n",
    "compiler/src/lib_check.stv": "let mods = [\"runtime.thread\", \"runtime.os\"];\nlet items = [\"start\", \"fork\"];\n",
    "compiler/src/lw_known.stv": "find(\"runtime.os\", \"fork\");\n",
    "compiler/src/mono.stv": "let wasm_mods = [\"runtime.start\"];\nlet wasm_items = [\"entry_wasm\"];\n",
    "compiler/src/traits.stv": "known(\"std.map\", mem.str_bytes(\"X\"));\n",
    "contracts/tables/known.toml": "[[item]]\nmodule = \"runtime.os\"\nname = \"read\"\n[[item]]\nmodule = \"std.map\"\nname = \"X\"\nmethod = \"new\"\n",
    "formal/Buffers/Ops.lean": "/- theorem gone : /- x -/ True -/\n-- theorem gone : True\n@[simp] theorem push_full : True := trivial\ntheorem push_fuller : True := trivial\n",
}

REPORT = {
    "markers": [],
    "trusting": [{"file": "std/a.stv", "line": 4, "fn": "A.f", "how": "text", "at": 5}],
    "primitives": [{"name": "slots", "sites": 2, "lines": 9}, {"name": "syscall", "sites": 1, "lines": 1}],
    "total": {"sites": 3, "texts": 3, "lines": 3, "core": 0},
}

MEASURED = {"bodies": {"empty": 100}, "instructions": {"print": 100000}}


class Gate(unittest.TestCase):
    def run_on(self, table=TABLE, files=None, report=REPORT, measured=MEASURED, strict=False):
        with tempfile.TemporaryDirectory() as root:
            for name, text in {**FILES, **(files or {})}.items():
                if text is None:
                    continue
                path = os.path.join(root, name)
                os.makedirs(os.path.dirname(path), exist_ok=True)
                with open(path, "w", encoding="utf-8") as f:
                    f.write(text)
            path = os.path.join(root, "table.toml")
            with open(path, "w", encoding="utf-8") as f:
                f.write(table)
            return core.check(root, path, report, measured, strict)

    def refuses(self, part, **changes):
        _, bad, _ = self.run_on(**changes)
        self.assertEqual(len(bad), 1, bad)
        self.assertIn(part, bad[0])

    def report(self, **changes):
        return {**copy.deepcopy(REPORT), **changes}

    def test_a_sound_tree_passes(self):
        self.assertEqual(self.run_on()[1], [])

    def test_a_marker_without_a_primitive(self):
        marker = {"file": "std/a.stv", "line": 3, "problem": "no primitive lists this file", "text": "x"}
        self.refuses("std/a.stv:3: no primitive lists this file", report=self.report(markers=[marker]))

    def test_more_sites_than_the_number(self):
        rows = [{"name": "slots", "sites": 3, "lines": 9}, {"name": "syscall", "sites": 1, "lines": 1}]
        self.refuses("slots has 3 sites, its number is 2", report=self.report(primitives=rows))

    def test_one_wide_block_in_place_of_small_ones(self):
        rows = [{"name": "slots", "sites": 2, "lines": 10}, {"name": "syscall", "sites": 1, "lines": 1}]
        self.refuses("slots has 10 lines inside markers, its number is 9", report=self.report(primitives=rows))

    def test_fewer_sites_are_a_note(self):
        rows = [{"name": "slots", "sites": 1, "lines": 9}, {"name": "syscall", "sites": 1, "lines": 1}]
        _, bad, hints = self.run_on(report=self.report(primitives=rows))
        self.assertEqual(bad, [])
        self.assertIn("slots has 1 sites, its number is 2", "\n".join(hints))
        self.refuses("slots has 1 sites, its number is 2: lower it", report=self.report(primitives=rows), strict=True)
        self.refuses("A.f text no longer trusts its caller", report=self.report(trusting=[]), strict=True)
        self.assertEqual(self.run_on(strict=True)[1], [])

    def test_a_new_fn_that_trusts_its_caller(self):
        for how in ("text", "pointer", "number", "index"):
            row = {"file": "std/a.stv", "line": 9, "fn": "g", "how": how, "param": "p", "at": 10}
            self.refuses("std/a.stv:9: safe fn g trusts its caller (%s" % how, report=self.report(trusting=REPORT["trusting"] + [row]))

    def test_a_second_parameter_of_a_known_fn(self):
        rows = REPORT["trusting"] + [{"file": "std/a.stv", "line": 4, "fn": "A.f", "how": "number", "param": p, "at": 5} for p in ("p", "q")]
        known = TABLE.replace('["A.f text"]', '["A.f text", "A.f number p"]')
        self.refuses("safe fn A.f trusts its caller (number q", table=known, report=self.report(trusting=rows))
        self.refuses("trusting: std/a.stv: `A.f number` is", table=TABLE.replace("A.f text", "A.f number"), report=self.report(trusting=[]))

    def test_a_pointer_anyone_can_set(self):
        row = {"file": "std/a.stv", "line": 9, "fn": "S.p", "how": "field", "at": 9}
        self.refuses("std/a.stv:9: anyone can set the raw pointer S.p", report=self.report(trusting=REPORT["trusting"] + [row]))

    def test_a_second_fn_of_a_known_name(self):
        self.refuses("safe fn A.f trusts", report=self.report(trusting=REPORT["trusting"] * 2))

    def test_the_first_heap_of_wasm(self):
        with open(os.path.join(FIXTURE, "report.json"), encoding="utf-8") as f:
            report = json.load(f)
        with open(os.path.join(FIXTURE, "table.toml"), "rb") as f:
            table = tomllib.load(f)
        bad, _ = core.trusting_errors(report, table)
        names = [line.partition("safe fn ")[2].partition(" ")[0] for line in bad]
        self.assertEqual(names, ["Heap.above", "Heap.carve", "Heap.carve", "Heap.lay", "Heap.lay_idle", "Heap.rest"])
        self.assertEqual(core.marker_errors(report) + core.site_errors(report, table)[0] + core.table_errors(table, ROOT), [])

    def test_a_missing_theorem(self):
        self.refuses("theorem gone is not in formal/Buffers/Ops.lean", table=TABLE.replace("push_full", "gone"))
        self.refuses("theorem push_ful is not in", table=TABLE.replace("push_full", "push_ful"))
        self.refuses("theorem push_full is not in", files={"formal/Buffers/Ops.lean": None})

    def test_a_missing_fn_the_compiler_names(self):
        self.refuses("names runtime.os.read, which is not in runtime-wasm/os.stv", files={"runtime-wasm/os.stv": "// fn read\npub fn fork() {}\n"})
        self.refuses("lib_check.stv names runtime.thread.start, which is not in runtime/thread.stv", files={"runtime/thread.stv": "pub fn started() {}\n"})
        self.refuses("names runtime.os.fork, which is not in runtime-gpu/os.stv", files={"runtime-gpu/os.stv": "pub fn read() {}\nimpl P {\n    fn fork() {}\n}\n"})
        self.refuses("mono.stv names runtime.start.entry_wasm, which is not in runtime-wasm/start.stv", files={"runtime-wasm/start.stv": ""})
        self.refuses("runtime/start.stv has runtime.start.entry_wasm: take it off `runtime-wasm`", files={"runtime/start.stv": "fn entry_wasm() {}\n"})
        self.refuses("known.toml names std.map.X.new, which is not in std/map.stv", files={"std/map.stv": "pub struct X {}\nimpl Y {\n    fn new() {}\n}\n"})

    def test_a_name_that_two_runtimes_have(self):
        two = TABLE.replace("runtime-wasm = [\"runtime.start.entry_wasm\"]", "runtime = [\"runtime.start.entry_wasm\"]\nruntime-wasm = [\"runtime.start.entry_wasm\"]")
        both = {"runtime/start.stv": FILES.get("runtime/start.stv", "") + "fn entry_wasm() {}\n"}
        self.assertEqual(self.run_on(table=two, files=both)[1], [])
        self.refuses("names runtime.start.entry_wasm, which is not in runtime/start.stv", table=two)

    def test_a_name_that_no_runtime_has(self):
        self.refuses("names runtime.os.pread64, which is not in runtime/os.stv", table=TABLE.replace("runtime.os.pread64", "runtime.os.read"), files={"runtime-gpu/os.stv": FILES["runtime-gpu/os.stv"].replace("read", "pread64"), "runtime-wasm/os.stv": FILES["runtime-wasm/os.stv"].replace("read", "pread64"), "compiler/src/effects.stv": "f(\"runtime.os.read\", \"runtime.os.pread64\");", "runtime/os.stv": "pub fn fork() {}\n"})
        self.refuses("runtime/os.stv has runtime.os.pread64", files={"runtime/os.stv": FILES["runtime/os.stv"] + "pub fn pread64() {}\n"})
        self.refuses("the compiler does not name runtime.os.lost", table=TABLE.replace("absent = [", "absent = [\"runtime.os.lost\", "))

    def test_a_list_of_names_that_moved(self):
        self.refuses("compiler/src/lib_check.stv: found no fn named by its path", files={"compiler/src/lib_check.stv": ""})

    def test_the_list_of_system_calls(self):
        self.refuses("runtime/y/sys.stv has no NR_SEND_FILE", files={"runtime/y/sys.stv": "const NR_READ: usize = 3;\n"})
        self.refuses("runtime/y/sys.stv: NR_TLS is not in", files={"runtime/y/sys.stv": FILES["runtime/y/sys.stv"] + "const NR_TLS: usize = 5;\n"})
        self.refuses("runtime/x/sys.stv: NR_EXIT is not in", files={"runtime/x/sys.stv": FILES["runtime/x/sys.stv"] + "const NR_EXIT: usize = 5;\n"})
        self.refuses("runtime/syscalls.list does not exist", files={"runtime/syscalls.list": None})

    def test_cost(self):
        self.refuses("bodies of empty: 106", measured={**MEASURED, "bodies": {"empty": 106}})
        self.refuses("instructions of print: 100501", measured={**MEASURED, "instructions": {"print": 100501}})
        self.refuses("bodies of empty were not measured", measured={})
        self.refuses("bodies of more has no number", measured={"bodies": {"empty": 105, "more": 1}, "instructions": {"print": 100500}})

    def test_the_table_itself(self):
        self.refuses("the contract is one sentence", table=TABLE.replace("Slot i holds a value.", "Slot i. Holds."))
        self.refuses("std/b.stv does not exist", table=TABLE.replace('files = ["std/a.stv"]', 'files = ["std/a.stv", "std/b.stv"]'))
        self.refuses("core file std/b.stv is not in `files`", table=TABLE.replace('core = ["std/a.stv"]', 'core = ["std/b.stv"]'))
        self.refuses("basis lean needs `theorems`", table=TABLE.replace('["Buffers/Ops.push_full"]', "[]"))
        self.refuses("basis assumption needs `assumes`", table=TABLE.replace('["The kernel keeps to its documents."]', "[]"))
        self.refuses("names no file of `files` or no kind", table=TABLE.replace("a.stv:impl", "a.stv:imp"))
        self.refuses("`limit` is no key of a primitive", table=TABLE.replace("sites = 1\n", "sites = 1\nlimit = 1\n"))
        self.assertIn("syscall: `lines` is missing or no int", self.run_on(table=TABLE.replace("\nlines = 1\n", "\n"))[1])
        self.refuses("stands once", table=TABLE.replace('words = ["intrinsic"]', 'words = ["slots"]'))

    def test_bless_only_lowers(self):
        rows = [{"name": "slots", "sites": 1, "lines": 4}, {"name": "syscall", "sites": 1, "lines": 1}]
        report = self.report(primitives=rows, trusting=[])
        table, bad, _ = self.run_on(report=report, measured={"bodies": {"empty": 90}, "instructions": {"print": 100400}})
        self.assertEqual(bad, [])
        text = core.lowered(TABLE, report, table, {"bodies": {"empty": 90}, "instructions": {"print": 100400}})
        want = TABLE.replace("sites = 2\nlines = 9", "sites = 1\nlines = 4").replace('"std/a.stv" = ["A.f text"]\n', "").replace("empty = 100", "empty = 90")
        self.assertEqual(text, want)
        self.assertEqual(core.lowered(TABLE, REPORT, tomllib.loads(TABLE), MEASURED), TABLE)


if __name__ == "__main__":
    unittest.main(argv=sys.argv[:1])
