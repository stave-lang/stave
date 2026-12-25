#!/usr/bin/env python3
import argparse
import re
import sys

FAULTS = [
    ("mem", "mem_stale_load_forward", "store-ignored load forwarding across store to same address"),
    ("mem", "mem_alias_blind_call", "alias-blind load forwarding across call or intervening store"),
    ("mem", "mem_drop_store", "drop a store before read or return"),
    ("scalar", "scalar_cmp_flip", "flip strict and inclusive integer comparison"),
    ("scalar", "scalar_select_swap", "swap true and false arms of select"),
    ("scalar", "scalar_drop_cast_ext", "mask off sign extension on signed widening cast or swap cast.wrap to cast.sat"),
    ("loops", "loops_drop_last_iter", "off-by-one loop exit bound dropping final iteration"),
    ("loops", "loops_hoist_variant", "hoist loop-variant value by reusing initial header value on back-edge"),
    ("loops", "loops_bad_ind_step", "mis-update loop induction step on back-edge or continue path"),
    ("checks", "checks_drop_bounds", "drop a check.bounds instruction"),
    ("checks", "checks_arith_to_wrap", "convert trapping add/sub/mul to wrapping op"),
    ("checks", "checks_drop_div_shift", "drop check.nonzero, shift range check, or div-by-zero trap"),
    ("regs", "regs_swap_accumulators", "swap two live same-type registers on block transfer or return"),
    ("regs", "regs_tuple_field_swap", "overwrite one field or element of aggregate make or addr.field with sibling"),
    ("regs", "regs_slot_alias", "alias two local slots or loads of the same type in one function"),
]

FAULT_IDS = [f[1] for f in FAULTS]
FAULT_MAP = {f[1]: {"phase": f[0], "id": f[1], "description": f[2]} for f in FAULTS}

REG_RE = re.compile(r"%(\d+)\b")
FN_HEAD_RE = re.compile(r"^fn @(\d+) (\S+)\(([^)]*)\)(?: -> (\S+))?(?: site \d+)? \{$")
SITE_RE = re.compile(r'^site (\d+) "[^"]*" \d+ \d+ (\S+)$')
CALL_TARGET_RE = re.compile(r"\bcall \S+ @(\d+)\b")
TYPE_INT_RE = re.compile(r"^type (t\d+) int ([us]) (\d+|size)$")
TYPE_REF_RE = re.compile(r"^type (t\d+) ref (?:mut )?(t\d+)$")
BLOCK_HEAD_RE = re.compile(r"^(b\d+)\(([^)]*)\):$")
INST_DEF_RE = re.compile(r"^(  )(%\d+) = ([a-zA-Z0-9_.]+) (\S+)(.*)$")
INST_VOID_RE = re.compile(r"^(  )([a-zA-Z0-9_.]+) (\S+)(.*)$")
BR_RE = re.compile(r"^(  br )(b\d+)\(([^)]*)\)$")
CBR_RE = re.compile(r"^(  cbr )(\S+) (b\d+)\(([^)]*)\) (b\d+)\(([^)]*)\)$")
RET_RE = re.compile(r"^(  ret)(?: (\S+))?$")


def parse_types(lines):
    ints = {}
    refs = {}
    for ln in lines:
        m = TYPE_INT_RE.match(ln)
        if m:
            w = 64 if m.group(3) == "size" else int(m.group(3))
            ints[m.group(1)] = (m.group(2), w)
            continue
        m = TYPE_REF_RE.match(ln)
        if m:
            refs[m.group(1)] = m.group(2)
    return ints, refs


def parse_user_sites(lines):
    sites = set()
    for ln in lines:
        m = SITE_RE.match(ln)
        if m and m.group(2).startswith("main.p_"):
            sites.add(f"!{m.group(1)}")
    return sites


def split_module(ir_text):
    lines = ir_text.splitlines()
    blocks = []
    i = 0
    while i < len(lines):
        m = FN_HEAD_RE.match(lines[i])
        if m:
            start = i
            j = i + 1
            while j < len(lines) and lines[j] != "}":
                j += 1
            if j < len(lines):
                blocks.append((start, j + 1, m.group(2), m.group(1)))
                i = j + 1
                continue
        i += 1
    return lines, blocks


def reachable_fn_ids(lines, fn_spans):
    by_id = {fid: (start, end, name) for start, end, name, fid in fn_spans}
    roots = [fid for _, _, name, fid in fn_spans if name == "main.main"]
    if not roots:
        return None
    seen = set()
    stack = list(roots)
    while stack:
        fid = stack.pop()
        if fid in seen or fid not in by_id:
            continue
        seen.add(fid)
        start, end, _ = by_id[fid]
        for ln in lines[start:end]:
            for tm in CALL_TARGET_RE.findall(ln):
                if tm not in seen:
                    stack.append(tm)
    return seen


def pick_target_fns(lines, fn_spans):
    reach = reachable_fn_ids(lines, fn_spans)
    reach_user = []
    reach_main = []
    fallback_user = []
    fallback_main = []
    for start, end, name, fid in fn_spans:
        is_reach = reach is None or fid in reach
        if name.startswith("main.p_"):
            if is_reach:
                reach_user.append((start, end, name))
            else:
                fallback_user.append((start, end, name))
        elif name == "main.main":
            reach_main.append((start, end, name))
        elif name.startswith("main."):
            if is_reach:
                fallback_main.append((start, end, name))
    return reach_user + reach_main + fallback_main + fallback_user


def parse_fn_blocks(fn_lines):
    blocks = []
    cur_label = None
    cur_params = []
    cur_body_start = None
    for idx in range(1, len(fn_lines) - 1):
        m = BLOCK_HEAD_RE.match(fn_lines[idx])
        if m:
            if cur_label is not None:
                blocks.append((cur_label, cur_params, cur_body_start, idx))
            cur_label = m.group(1)
            raw = m.group(2).strip()
            params = []
            if raw:
                for p in raw.split(","):
                    p = p.strip()
                    rn, rt = p.split(":", 1)
                    params.append((rn.strip(), rt.strip()))
            cur_params = params
            cur_body_start = idx + 1
    if cur_label is not None:
        blocks.append((cur_label, cur_params, cur_body_start, len(fn_lines) - 1))
    return blocks


def replace_reg_in_line(line, old_reg, new_reg):
    pat = re.compile(re.escape(old_reg) + r"(?!\d)")
    return pat.sub(new_reg, line)


def replace_reg_rhs(line, old_reg, new_reg):
    if line.startswith("  %") and " = " in line:
        lhs, rhs = line.split(" = ", 1)
        return lhs + " = " + replace_reg_in_line(rhs, old_reg, new_reg)
    return replace_reg_in_line(line, old_reg, new_reg)


def substitute_after(fn_lines, start_idx, old_reg, new_reg):
    out = list(fn_lines)
    for k in range(start_idx, len(out) - 1):
        out[k] = replace_reg_rhs(out[k], old_reg, new_reg)
    return out


def renumber_fn_values(fn_lines):
    mapping = {}
    nxt = 0
    out = [fn_lines[0]]
    for ln in fn_lines[1:-1]:
        bm = BLOCK_HEAD_RE.match(ln)
        if bm:
            raw = bm.group(2).strip()
            if not raw:
                out.append(ln)
            else:
                parts = []
                for p in raw.split(","):
                    p = p.strip()
                    rn, rt = p.split(":", 1)
                    rn = rn.strip()
                    rt = rt.strip()
                    new_rn = f"%{nxt}"
                    nxt += 1
                    mapping[rn] = new_rn
                    parts.append(f"{new_rn}: {rt}")
                out.append(f"{bm.group(1)}({', '.join(parts)}):")
            continue
        if ln.startswith("  %") and " = " in ln:
            lhs, rhs = ln.split(" = ", 1)
            old_def = lhs.strip()
            new_rhs = REG_RE.sub(lambda m: mapping.get(m.group(0), m.group(0)), rhs)
            new_def = f"%{nxt}"
            nxt += 1
            mapping[old_def] = new_def
            out.append(f"  {new_def} = {new_rhs}")
            continue
        out.append(REG_RE.sub(lambda m: mapping.get(m.group(0), m.group(0)), ln))
    out.append(fn_lines[-1])
    return out


def collect_reg_types(fn_lines):
    rtypes = {}
    for ln in fn_lines[1:-1]:
        bm = BLOCK_HEAD_RE.match(ln)
        if bm:
            raw = bm.group(2).strip()
            if raw:
                for p in raw.split(","):
                    rn, rt = p.strip().split(":", 1)
                    rtypes[rn.strip()] = rt.strip()
            continue
        dm = INST_DEF_RE.match(ln)
        if dm:
            rtypes[dm.group(2)] = dm.group(4)
    return rtypes


def parse_args_and_site(rest):
    s = rest.strip()
    site = ""
    parts = s.split()
    if parts and parts[-1].startswith("!"):
        site = parts[-1]
        parts = parts[:-1]
    return parts, site


def compute_dominators(fn_lines, blocks):
    n = len(blocks)
    if n == 0:
        return []
    idx_by_label = {b[0]: i for i, b in enumerate(blocks)}
    preds = [set() for _ in range(n)]
    for si, (_, _, sbstart, sbend) in enumerate(blocks):
        for li in range(sbstart, sbend):
            bm = BR_RE.match(fn_lines[li])
            if bm and bm.group(2) in idx_by_label:
                preds[idx_by_label[bm.group(2)]].add(si)
            cm = CBR_RE.match(fn_lines[li])
            if cm:
                if cm.group(3) in idx_by_label:
                    preds[idx_by_label[cm.group(3)]].add(si)
                if cm.group(5) in idx_by_label:
                    preds[idx_by_label[cm.group(5)]].add(si)
                continue
            if fn_lines[li].startswith("  switch "):
                for tm in re.findall(r":(b\d+)\(", fn_lines[li]):
                    if tm in idx_by_label:
                        preds[idx_by_label[tm]].add(si)
    dom = [set(range(n)) for _ in range(n)]
    dom[0] = {0}
    changed = True
    while changed:
        changed = False
        for i in range(1, n):
            if not preds[i]:
                new_d = {i}
            else:
                it = iter(preds[i])
                new_d = set(dom[next(it)])
                for p in it:
                    new_d &= dom[p]
                new_d.add(i)
            if new_d != dom[i]:
                dom[i] = new_d
                changed = True
    return dom


def find_loops(fn_lines):
    blocks = parse_fn_blocks(fn_lines)
    idx_by_label = {b[0]: i for i, b in enumerate(blocks)}
    dom = compute_dominators(fn_lines, blocks)
    loops = []
    for bi, (lbl, params, bstart, bend) in enumerate(blocks):
        back_edges = []
        for si in range(bi, len(blocks)):
            if bi not in dom[si]:
                continue
            slbl, _, sbstart, sbend = blocks[si]
            for li in range(sbstart, sbend):
                bm = BR_RE.match(fn_lines[li])
                if bm and bm.group(2) == lbl:
                    args = [x.strip() for x in bm.group(3).split(",") if x.strip()]
                    back_edges.append((si, li, "br", args))
                cm = CBR_RE.match(fn_lines[li])
                if cm:
                    if cm.group(3) == lbl:
                        args = [x.strip() for x in cm.group(4).split(",") if x.strip()]
                        back_edges.append((si, li, "cbr_t", args))
                    if cm.group(5) == lbl:
                        args = [x.strip() for x in cm.group(6).split(",") if x.strip()]
                        back_edges.append((si, li, "cbr_f", args))
        if back_edges:
            loops.append((bi, lbl, params, bstart, bend, back_edges))
    return blocks, idx_by_label, loops


def fault_mem_stale_load_forward(fn_lines, ints, refs):
    blocks = parse_fn_blocks(fn_lines)
    for _, _, bstart, bend in blocks:
        addr_expr = {}
        loaded_by_key = {}
        stored_keys = set()
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if dm:
                reg, op, ty, rest = dm.group(2), dm.group(3), dm.group(4), dm.group(5)
                args, _ = parse_args_and_site(rest)
                if op in ("addr.elem", "addr.field") and len(args) == 2:
                    addr_expr[reg] = (op, args[0], args[1])
                elif op == "load" and len(args) == 1:
                    ptr = args[0]
                    key = (addr_expr.get(ptr, ("ptr", ptr)), ty)
                    if key in stored_keys and key in loaded_by_key:
                        stale = loaded_by_key[key]
                        out = substitute_after(fn_lines, li + 1, reg, stale)
                        del out[li]
                        return renumber_fn_values(out), True
                    loaded_by_key[key] = reg
                continue
            vm = INST_VOID_RE.match(fn_lines[li])
            if vm and vm.group(2) == "store":
                args, _ = parse_args_and_site(vm.group(4))
                if len(args) == 2:
                    ptr = args[0]
                    ak = addr_expr.get(ptr, ("ptr", ptr))
                    for k in list(loaded_by_key.keys()):
                        if k[0] == ak:
                            stored_keys.add(k)
    return fn_lines, False


def fault_mem_alias_blind_call(fn_lines, ints, refs):
    blocks = parse_fn_blocks(fn_lines)
    for _, _, bstart, bend in blocks:
        addr_expr = {}
        loaded_by_key = {}
        seen_clobber = set()
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if dm:
                reg, op, ty, rest = dm.group(2), dm.group(3), dm.group(4), dm.group(5)
                args, _ = parse_args_and_site(rest)
                if op in ("addr.elem", "addr.field") and len(args) == 2:
                    addr_expr[reg] = (op, args[0], args[1])
                elif op == "load" and len(args) == 1:
                    ptr = args[0]
                    key = (addr_expr.get(ptr, ("ptr", ptr)), ty)
                    if key in seen_clobber and key in loaded_by_key:
                        stale = loaded_by_key[key]
                        out = substitute_after(fn_lines, li + 1, reg, stale)
                        del out[li]
                        return renumber_fn_values(out), True
                    loaded_by_key[key] = reg
                elif op == "call":
                    for k in loaded_by_key:
                        seen_clobber.add(k)
                continue
            vm = INST_VOID_RE.match(fn_lines[li])
            if vm:
                op = vm.group(2)
                if op == "store":
                    args, _ = parse_args_and_site(vm.group(4))
                    if len(args) == 2:
                        for k in loaded_by_key:
                            seen_clobber.add(k)
                elif op == "call":
                    for k in loaded_by_key:
                        seen_clobber.add(k)
    return fn_lines, False


def fault_mem_drop_store(fn_lines, ints, refs):
    blocks = parse_fn_blocks(fn_lines)
    slot_regs = set()
    addr_regs = set()
    for ln in fn_lines[1:-1]:
        dm = INST_DEF_RE.match(ln)
        if dm:
            if dm.group(3) == "slot":
                slot_regs.add(dm.group(2))
            elif dm.group(3) in ("addr.elem", "addr.field"):
                addr_regs.add(dm.group(2))
    first_any = None
    for _, _, bstart, bend in blocks:
        for li in range(bstart, bend):
            vm = INST_VOID_RE.match(fn_lines[li])
            if vm and vm.group(2) == "store":
                args, _ = parse_args_and_site(vm.group(4))
                if len(args) == 2:
                    ptr = args[0]
                    if first_any is None:
                        first_any = li
                    if ptr in addr_regs or ptr not in slot_regs:
                        out = list(fn_lines)
                        del out[li]
                        return out, True
    if first_any is not None:
        out = list(fn_lines)
        del out[first_any]
        return out, True
    return fn_lines, False


def fault_scalar_cmp_flip(fn_lines, ints, refs):
    flip = {"lt": "le", "le": "lt", "gt": "ge", "ge": "gt"}
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in flip:
            op = dm.group(3)
            out = list(fn_lines)
            out[li] = f"{dm.group(1)}{dm.group(2)} = {flip[op]} {dm.group(4)}{dm.group(5)}"
            return out, True
    return fn_lines, False


def fault_scalar_select_swap(fn_lines, ints, refs):
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "select":
            args, site = parse_args_and_site(dm.group(5))
            if len(args) == 3 and args[1] != args[2]:
                tail = f" {site}" if site else ""
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = select {dm.group(4)} {args[0]} {args[2]} {args[1]}{tail}"
                return out, True
    return fn_lines, False


def fault_scalar_drop_cast_ext(fn_lines, ints, refs):
    rtypes = collect_reg_types(fn_lines)
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "cast":
            dst_t = dm.group(4)
            args, site = parse_args_and_site(dm.group(5))
            if len(args) == 1 and dst_t in ints and ints[dst_t][0] == "s":
                src_t = rtypes.get(args[0])
                if src_t in ints and ints[src_t][0] == "s" and ints[src_t][1] < ints[dst_t][1]:
                    mask = (1 << ints[src_t][1]) - 1
                    tmp = "%999999"
                    out = substitute_after(fn_lines, li + 1, dm.group(2), tmp)
                    out.insert(li + 1, f"  {tmp} = and {dst_t} {dm.group(2)} {mask}")
                    return renumber_fn_values(out), True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "cast.wrap":
            dst_t = dm.group(4)
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) == 1 and dst_t in ints:
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = cast.sat {dst_t} {args[0]}"
                return out, True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in ("add", "sub", "mul"):
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) == 2:
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)}.wrap {dm.group(4)} {args[0]} {args[1]}"
                return out, True
    return fn_lines, False


def fault_loops_drop_last_iter(fn_lines, ints, refs):
    blocks, _, loops = find_loops(fn_lines)
    rtypes = collect_reg_types(fn_lines)
    for bi, lbl, params, bstart, bend, _ in loops:
        if bend <= bstart:
            continue
        pnames = {p[0] for p in params}
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if not dm:
                continue
            op = dm.group(3)
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) != 2:
                continue
            if op == "lt" and (args[0] in pnames or args[1] in pnames):
                if args[1].lstrip("-").isdigit():
                    val = int(args[1])
                    if val >= 2:
                        out = list(fn_lines)
                        out[li] = f"{dm.group(1)}{dm.group(2)} = lt {dm.group(4)} {args[0]} {val - 1}"
                        return out, True
                elif args[1].startswith("%") and args[1] in rtypes and rtypes[args[1]] in ints:
                    bt = rtypes[args[1]]
                    tmp = "%999999"
                    out = list(fn_lines)
                    out[li] = f"{dm.group(1)}{dm.group(2)} = lt {dm.group(4)} {args[0]} {tmp}"
                    out.insert(li, f"  {tmp} = sub.wrap {bt} {args[1]} 1")
                    return renumber_fn_values(out), True
            if op == "le" and (args[0] in pnames or args[1] in pnames):
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = lt {dm.group(4)} {args[0]} {args[1]}"
                return out, True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "lt":
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) == 2 and args[1].isdigit() and int(args[1]) >= 2:
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = lt {dm.group(4)} {args[0]} {int(args[1]) - 1}"
                return out, True
    return fn_lines, False


def fault_loops_hoist_variant(fn_lines, ints, refs):
    _, _, loops = find_loops(fn_lines)
    for _, lbl, params, bstart, bend, back_edges in loops:
        if not params:
            continue
        cond_regs = set()
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if dm and dm.group(3) in ("lt", "le", "gt", "ge", "eq", "ne"):
                args, _ = parse_args_and_site(dm.group(5))
                for a in args:
                    if a.startswith("%"):
                        cond_regs.add(a)
        for pi, (pr, _) in enumerate(params):
            if pr in cond_regs:
                continue
            for _, bli, kind, args in back_edges:
                if pi < len(args) and args[pi] != pr:
                    new_args = list(args)
                    new_args[pi] = pr
                    out = list(fn_lines)
                    if kind == "br":
                        out[bli] = f"  br {lbl}({', '.join(new_args)})"
                    else:
                        cm = CBR_RE.match(out[bli])
                        if kind == "cbr_t":
                            out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({', '.join(new_args)}) {cm.group(5)}({cm.group(6)})"
                        else:
                            out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({cm.group(4)}) {cm.group(5)}({', '.join(new_args)})"
                    return out, True
    return fn_lines, False


def fault_loops_bad_ind_step(fn_lines, ints, refs):
    _, _, loops = find_loops(fn_lines)
    def_line = {}
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm:
            def_line[dm.group(2)] = li
    for _, lbl, params, bstart, bend, back_edges in loops:
        if len(back_edges) >= 2:
            for pi, (pr, _) in enumerate(params):
                for _, bli, kind, args in back_edges:
                    if pi < len(args) and args[pi] != pr:
                        new_args = list(args)
                        new_args[pi] = pr
                        out = list(fn_lines)
                        if kind == "br":
                            out[bli] = f"  br {lbl}({', '.join(new_args)})"
                        else:
                            cm = CBR_RE.match(out[bli])
                            if kind == "cbr_t":
                                out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({', '.join(new_args)}) {cm.group(5)}({cm.group(6)})"
                            else:
                                out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({cm.group(4)}) {cm.group(5)}({', '.join(new_args)})"
                        return out, True
        for pi, (pr, _) in enumerate(params):
            for _, _, _, args in back_edges:
                if pi < len(args) and args[pi] in def_line:
                    dli = def_line[args[pi]]
                    dm = INST_DEF_RE.match(fn_lines[dli])
                    if dm and dm.group(3) in ("add", "add.wrap"):
                        dargs, site = parse_args_and_site(dm.group(5))
                        if len(dargs) == 2 and dargs[1].isdigit() and int(dargs[1]) >= 1:
                            step = int(dargs[1]) + 1
                            tail = f" {site}" if site else ""
                            out = list(fn_lines)
                            out[dli] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)} {dm.group(4)} {dargs[0]} {step}{tail}"
                            return out, True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in ("add", "add.wrap"):
            args, site = parse_args_and_site(dm.group(5))
            if len(args) == 2 and args[1] == "1":
                tail = f" {site}" if site else ""
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)} {dm.group(4)} {args[0]} 2{tail}"
                return out, True
    return fn_lines, False


def fault_checks_drop_bounds(fn_lines, ints, refs, user_sites=None):
    first_any = None
    for li in range(1, len(fn_lines) - 1):
        vm = INST_VOID_RE.match(fn_lines[li])
        if vm and vm.group(2) == "check.bounds":
            _, site = parse_args_and_site(vm.group(4))
            if first_any is None:
                first_any = li
            if not user_sites or site in user_sites:
                out = list(fn_lines)
                del out[li]
                return out, True
    if first_any is not None:
        out = list(fn_lines)
        del out[first_any]
        return out, True
    return fn_lines, False


def fault_checks_arith_to_wrap(fn_lines, ints, refs, user_sites=None):
    first_any = None
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in ("add", "sub", "mul"):
            args, site = parse_args_and_site(dm.group(5))
            if len(args) == 2:
                if first_any is None:
                    first_any = (li, dm, args)
                if not user_sites or site in user_sites:
                    out = list(fn_lines)
                    out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)}.wrap {dm.group(4)} {args[0]} {args[1]}"
                    return out, True
    if first_any is not None:
        li, dm, args = first_any
        out = list(fn_lines)
        out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)}.wrap {dm.group(4)} {args[0]} {args[1]}"
        return out, True
    return fn_lines, False


def fault_checks_drop_div_shift(fn_lines, ints, refs):
    for li in range(1, len(fn_lines) - 1):
        vm = INST_VOID_RE.match(fn_lines[li])
        if vm and vm.group(2) == "check.nonzero":
            out = list(fn_lines)
            del out[li]
            return out, True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in ("shl", "shr", "vec.shl", "vec.shr"):
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) == 2:
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)}.wrap {dm.group(4)} {args[0]} {args[1]}"
                return out, True
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) in ("div", "rem"):
            args, site = parse_args_and_site(dm.group(5))
            if len(args) == 2:
                tmp = "%999999"
                tail = f" {site}" if site else ""
                out = list(fn_lines)
                out[li] = f"{dm.group(1)}{dm.group(2)} = {dm.group(3)} {dm.group(4)} {args[0]} {tmp}{tail}"
                out.insert(li, f"  {tmp} = or {dm.group(4)} {args[1]} 1")
                return renumber_fn_values(out), True
    return fn_lines, False


def fault_regs_swap_accumulators(fn_lines, ints, refs):
    _, _, loops = find_loops(fn_lines)
    for _, lbl, params, _, _, back_edges in loops:
        for i in range(len(params)):
            for j in range(i + 1, len(params)):
                if params[i][1] == params[j][1]:
                    for _, bli, kind, args in back_edges:
                        if j < len(args) and args[i] != args[j]:
                            new_args = list(args)
                            new_args[i], new_args[j] = new_args[j], new_args[i]
                            out = list(fn_lines)
                            if kind == "br":
                                out[bli] = f"  br {lbl}({', '.join(new_args)})"
                            else:
                                cm = CBR_RE.match(out[bli])
                                if kind == "cbr_t":
                                    out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({', '.join(new_args)}) {cm.group(5)}({cm.group(6)})"
                                else:
                                    out[bli] = f"{cm.group(1)}{cm.group(2)} {cm.group(3)}({cm.group(4)}) {cm.group(5)}({', '.join(new_args)})"
                            return out, True
    blocks = parse_fn_blocks(fn_lines)
    for _, _, bstart, bend in blocks:
        by_type = {}
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if dm and dm.group(4) in ints:
                by_type.setdefault(dm.group(4), []).append(dm.group(2))
            rm = RET_RE.match(fn_lines[li])
            if rm and rm.group(2) and rm.group(2).startswith("%"):
                rr = rm.group(2)
                for ty, regs in by_type.items():
                    if rr in regs and len(regs) >= 2:
                        alt = regs[0] if regs[0] != rr else regs[1]
                        out = list(fn_lines)
                        out[li] = f"  ret {alt}"
                        return out, True
    return fn_lines, False


def fault_regs_tuple_field_swap(fn_lines, ints, refs):
    rtypes = collect_reg_types(fn_lines)
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "make":
            args, _ = parse_args_and_site(dm.group(5))
            for i in range(len(args)):
                for j in range(i + 1, len(args)):
                    ti = rtypes.get(args[i]) if args[i].startswith("%") else None
                    tj = rtypes.get(args[j]) if args[j].startswith("%") else None
                    same = (ti is not None and ti == tj) or (args[i].isdigit() and args[j].isdigit())
                    if same and args[i] != args[j]:
                        new_args = list(args)
                        new_args[j] = new_args[i]
                        out = list(fn_lines)
                        out[li] = f"{dm.group(1)}{dm.group(2)} = make {dm.group(4)} {' '.join(new_args)}"
                        return out, True
    addr_by_base_type = {}
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "addr.field":
            args, _ = parse_args_and_site(dm.group(5))
            if len(args) == 2:
                key = (args[0], dm.group(4))
                if key in addr_by_base_type and addr_by_base_type[key] != args[1]:
                    out = list(fn_lines)
                    out[li] = f"{dm.group(1)}{dm.group(2)} = addr.field {dm.group(4)} {args[0]} {addr_by_base_type[key]}"
                    return out, True
                addr_by_base_type[key] = args[1]
    return fn_lines, False


def fault_regs_slot_alias(fn_lines, ints, refs):
    slots_by_type = {}
    for li in range(1, len(fn_lines) - 1):
        dm = INST_DEF_RE.match(fn_lines[li])
        if dm and dm.group(3) == "slot":
            ty = dm.group(4)
            reg = dm.group(2)
            if ty in slots_by_type:
                first_reg = slots_by_type[ty]
                out = substitute_after(fn_lines, li + 1, reg, first_reg)
                del out[li]
                return renumber_fn_values(out), True
            slots_by_type[ty] = reg
    blocks = parse_fn_blocks(fn_lines)
    for _, _, bstart, bend in blocks:
        loads_by_type = {}
        for li in range(bstart, bend):
            dm = INST_DEF_RE.match(fn_lines[li])
            if dm and dm.group(3) == "load" and dm.group(4) in ints:
                ty = dm.group(4)
                reg = dm.group(2)
                if ty in loads_by_type:
                    first_reg = loads_by_type[ty]
                    out = substitute_after(fn_lines, li + 1, reg, first_reg)
                    del out[li]
                    return renumber_fn_values(out), True
                loads_by_type[ty] = reg
    return fn_lines, False


TRANSFORMS = {
    "mem_stale_load_forward": fault_mem_stale_load_forward,
    "mem_alias_blind_call": fault_mem_alias_blind_call,
    "mem_drop_store": fault_mem_drop_store,
    "scalar_cmp_flip": fault_scalar_cmp_flip,
    "scalar_select_swap": fault_scalar_select_swap,
    "scalar_drop_cast_ext": fault_scalar_drop_cast_ext,
    "loops_drop_last_iter": fault_loops_drop_last_iter,
    "loops_hoist_variant": fault_loops_hoist_variant,
    "loops_bad_ind_step": fault_loops_bad_ind_step,
    "checks_drop_bounds": fault_checks_drop_bounds,
    "checks_arith_to_wrap": fault_checks_arith_to_wrap,
    "checks_drop_div_shift": fault_checks_drop_div_shift,
    "regs_swap_accumulators": fault_regs_swap_accumulators,
    "regs_tuple_field_swap": fault_regs_tuple_field_swap,
    "regs_slot_alias": fault_regs_slot_alias,
}


def apply_fault(ir_text, fault_id):
    if fault_id not in TRANSFORMS:
        raise ValueError(f"unknown fault id: {fault_id}")
    transform = TRANSFORMS[fault_id]
    lines, spans = split_module(ir_text)
    ints, refs = parse_types(lines)
    user_sites = parse_user_sites(lines)
    targets = pick_target_fns(lines, spans)
    for start, end, _ in targets:
        fn_lines = lines[start:end]
        if fault_id in ("checks_drop_bounds", "checks_arith_to_wrap"):
            new_fn, changed = transform(fn_lines, ints, refs, user_sites=user_sites)
        else:
            new_fn, changed = transform(fn_lines, ints, refs)
        if changed:
            out_lines = lines[:start] + new_fn + lines[end:]
            return "\n".join(out_lines) + ("\n" if ir_text.endswith("\n") else ""), True
    return ir_text, False


def main():
    ap = argparse.ArgumentParser(description="Inject a deterministic IR-level fault into Stave opt IR.")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--fault", choices=FAULT_IDS)
    ap.add_argument("--input")
    ap.add_argument("--output")
    args = ap.parse_args()
    if args.list:
        for phase, fid, desc in FAULTS:
            print(f"{phase}\t{fid}\t{desc}")
        return 0
    if not args.fault or not args.input:
        ap.error("--fault and --input are required unless --list is set")
    with open(args.input, "r", encoding="utf-8") as f:
        text = f.read()
    out, changed = apply_fault(text, args.fault)
    if args.output:
        with open(args.output, "w", encoding="utf-8") as f:
            f.write(out)
    else:
        sys.stdout.write(out)
    return 0 if changed else 3


if __name__ == "__main__":
    sys.exit(main())
