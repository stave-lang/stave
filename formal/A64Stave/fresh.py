import os, re, subprocess
from concurrent.futures import ThreadPoolExecutor

import known, objects, silent, verdict

KIND, OPEN, TOOL = 'heap_unwritten', 'heap:written', 'a64ub'
MAKERS, FURTHER = {'contract:malloc', 'contract:realloc'}, {'contract:aligned_alloc', 'contract:reallocarray'}
BESIDE = {'stores_outside_frame', 'in_bounds'}


def unread(names):
    return bool(FURTHER & set(names)) or any(re.search(r'\bfresh\b', c.form) for n in names if n.startswith(verdict.GIVEN) and (c := known.files.names.get(n[len(verdict.GIVEN):])))


def asks(names):
    return bool(MAKERS & set(names)) or unread(names)


def shown(rows):
    return any(t[2:4] == [KIND, 'proved'] and t[4] for t in rows)


def lost(rows):
    return next((t[5] for t in rows if t[2:4] == [KIND, 'hint']), '')


def rest(text, names):
    out = []
    for x in verdict.names_of(text):
        if x in BESIDE:
            continue
        if x.startswith('callee:'):
            x = next((y for y in ('contract:' + x[7:], verdict.GIVEN + x[7:]) if y in names), x)
        out.append(x)
    return sorted(set(out))


def ask(a, program, path, wanted, folder, tool, run_lean):
    sigs = {d.name: (args, ret) for d, args, ret in program.said.values() if d.path == path and args is not None}
    try:
        _, lines, own, _ = silent.lines_of(path, sigs, silent.said_of({}, known.files))
    except objects.Refused as e:
        return {}, str(e), {}
    said = {n: 'the signature has a type that a64ub does not read' for n in wanted if n not in lines}
    lines = [lines[n] for n in wanted if n in lines]
    if not lines:
        return {}, '', said
    os.makedirs(folder, exist_ok=True)
    for f in os.listdir(folder):
        if f.endswith('.ub.lean'):
            os.remove(os.path.join(folder, f))
    limit = a.block_limit * len(lines)
    try:
        r = subprocess.run([tool, folder], input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        return {}, f'no answer in {limit} s', {}
    if r.returncode:
        return {}, f'{TOOL} stopped with exit {r.returncode}', {}
    out = {}
    for n, _, kind, verdict_, theorem, text in (l.split('\t') for l in r.stdout.splitlines() if l.count('\t') == 5):
        if kind != KIND:
            if kind == 'falls' and verdict_ == 'unknown':
                said.setdefault(n, text)
            continue
        if verdict_ != 'proved' or not theorem:
            said[n] = text
            continue
        base = os.path.join(folder, re.sub(r'\W', '_', n))
        good, bad = set(), 'not checked by Lean' if a.no_lean else 'no theorem'
        for path_ in (base + '.ub.lean', base + '.heap.ub.lean'):
            if not a.no_lean and theorem not in good and os.path.exists(path_):
                more, errors, code = run_lean(a, path_)
                good |= more
                bad = f'no answer in {a.lean_limit} s' if code is None else next(iter(errors.values()), bad)
        if theorem in good:
            out[n] = theorem, text
        else:
            said[n] = bad if a.no_lean else f'Lean: {bad}'
    return out, '', said


def settle(a, program, who, table, tool, run_lean):
    names, sure = {}, {}
    for t in table:
        if t[3] == 'proved' and t[4]:
            names.setdefault(t[0], set()).update(verdict.names_of(t[5]))
            sure.setdefault(t[0], set()).add(t[2])
    todo = {}
    for n, l in names.items():
        d = who.get(n)
        if d and d.path and asks(l) and not unread(l) and sure[n] & {'whole', 'all'} and sum(x.name == d.name for x in program.objects[d.path].defs) == 1:
            todo.setdefault(d.path, {})[d.name] = n
        elif unread(l):
            table.append([n, '', KIND, 'hint', '', f'{TOOL} knows new blocks of malloc, calloc and realloc only'])
    if not todo:
        return []
    top = os.path.join(a.out, a.name + '.heap')
    if not os.path.exists(tool):
        return [f'{TOOL} is not built: {sum(map(len, todo.values()))} functions with a new block of the heap do not count']
    paths = sorted(todo)
    with ThreadPoolExecutor(a.jobs) as pool:
        said = list(pool.map(lambda k: ask(a, program, paths[k], todo[paths[k]], os.path.join(top, str(k)), tool, run_lean), range(len(paths))))
    late = []
    for path, (rows, why, lost_) in zip(paths, said):
        late += [f'{TOOL}: {os.path.basename(path)}: {why}'] * bool(why and not why.startswith('no answer'))
        table += [[n, '', KIND, 'hint', '', lost_.get(name) or why or f'{TOOL} has no row of this kind'] for name, n in todo[path].items() if name not in rows]
        for name, (theorem, text) in rows.items():
            n = todo[path][name]
            more = rest(text, names[n])
            table.append([n, '', KIND, 'proved', theorem, f'{verdict.bare(text)} [assume {" ".join(more)}]'])
    return late
