const { spawnSync } = require('child_process');
const fs = require('fs');
const path = require('path');

const dir = process.argv[2];
const load = (name) => new WebAssembly.Module(fs.readFileSync(path.join(dir, name + '.wasm')));
const padded = (k, f) => (k === 0 ? f() : padded(k - 1, f));

function text(e) {
  const at = Number(e.stave_last_panic_ptr());
  return Buffer.from(new Uint8Array(e.memory.buffer, at, Number(e.stave_last_panic_len()))).toString();
}

function fresh(module, args) {
  const e = new WebAssembly.Instance(module, {}).exports;
  e.setup(...args);
  return e;
}

function deepest(fits) {
  let lo = 1;
  let hi = 1 << 22;
  while (lo + 1 < hi) {
    const mid = (lo + hi) >> 1;
    try {
      fits(mid);
      lo = mid;
    } catch {
      hi = mid;
    }
  }
  return lo;
}

function cut(name, seeds, pads, below) {
  const module = load(name);
  const count = { cut: 0, same: 0, poisoned: 0, wrong: 0 };
  for (const args of seeds) {
    const whole = fresh(module, args);
    whole.dive(3, ...args);
    if (whole.probe(...args) !== 0n) count.wrong++;
    const limit = deepest((n) => fresh(module, args).dive(n, ...args));
    for (let p = 0; p < pads; p++) {
      for (let n = limit - below; n <= limit + 2; n++) {
        const e = fresh(module, args);
        try {
          padded(p, () => e.dive(n, ...args));
          continue;
        } catch {
          count.cut++;
        }
        const before = text(e);
        try {
          if (e.probe(...args) === 0n) count.same++;
          else count.wrong++;
        } catch (x) {
          const right = x instanceof WebAssembly.RuntimeError && before === '' && text(e).startsWith('panic: Poisoned at ');
          if (right) count.poisoned++;
          else count.wrong++;
        }
      }
    }
  }
  console.log(name, JSON.stringify(count));
  return count.wrong === 0 && count.cut > 0 && count.poisoned === 0;
}

function addresses(name, want) {
  const e = new WebAssembly.Instance(load(name), {}).exports;
  const got = want.map(([seed, rounds]) => e.run(seed, rounds));
  console.log(name, got.join(' '));
  return want.every(([, , hash], k) => got[k] === hash);
}

function random(seed) {
  const mask = (1n << 64n) - 1n;
  let x = BigInt(seed);
  return () => {
    x ^= (x << 13n) & mask;
    x ^= x >> 7n;
    x ^= (x << 17n) & mask;
    return Number(x >> 20n);
  };
}

function size(r, huge) {
  const k = r() % 16;
  const x = r();
  if (k < 3) return (x % 600) + 1;
  if (k < 5) return (x % 33000) + 1;
  if (k < 13) return 32769 + (x % 70000);
  if (k < 15 || huge === 0) return 32769 + (x % 700000);
  return 1 + (x % huge);
}

const HEADER = 16;
const LEAST = 32;
const HELD = 1;
const BELOW_HELD = 2;

class Heap {
  constructor(module) {
    this.e = new WebAssembly.Instance(module, {}).exports;
    this.live = [];
    this.bad = [];
    this.tag = 0;
    const p = this.take(40000, HEADER);
    this.base = p - HEADER;
  }

  spots(b) {
    const out = [0, b.n - 1];
    for (let i = 1; i < 16; i++) out.push(Math.floor((b.n * i) / 16));
    for (let i = 1; i < 40 && i < b.n; i++) out.push(i, b.n - 1 - i);
    return out;
  }

  fill(b) {
    const u = new Uint8Array(this.e.memory.buffer);
    for (const o of this.spots(b)) u[b.p + o] = (b.tag * 31 + o * 7) & 255;
  }

  keeps(b, at, n) {
    const u = new Uint8Array(this.e.memory.buffer);
    return this.spots(b).every((o) => o >= n || u[at + o] === ((b.tag * 31 + o * 7) & 255));
  }

  add(p, n, al) {
    if (p % al !== 0) this.bad.push(`${p} is no multiple of ${al}`);
    for (const b of this.live) if (p < b.p + b.n && b.p < p + n) this.bad.push(`${p}+${n} overlaps ${b.p}+${b.n}`);
    const b = { p, n, al, tag: ++this.tag };
    this.live.push(b);
    this.fill(b);
  }

  take(n, al) {
    const p = Number(this.e.take(BigInt(n), BigInt(al)));
    if (p !== 0) this.add(p, n, al);
    return p;
  }

  give(j) {
    const b = this.live.splice(j, 1)[0];
    if (!this.keeps(b, b.p, b.n)) this.bad.push(`content of ${b.p}+${b.n}`);
    this.e.give(BigInt(b.p), BigInt(b.n), BigInt(b.al));
  }

  change(j, n) {
    const b = this.live[j];
    const p = Number(this.e.change(BigInt(b.p), BigInt(b.n), BigInt(b.al), BigInt(n)));
    if (!this.keeps(b, p === 0 ? b.p : p, p === 0 ? b.n : n)) this.bad.push(`content of ${b.p}+${b.n} after a change to ${n}`);
    if (p !== 0) {
      this.live.splice(j, 1);
      this.add(p, n, b.al);
    }
    return p;
  }

  step(r, huge) {
    const k = r() % 10;
    const al = 2 ** (r() % (r() % 6 === 0 ? 21 : 14));
    if ((k < 4 && this.live.length < 120) || this.live.length === 0) return this.take(size(r, huge), al);
    const j = r() % this.live.length;
    if (k < 8) return this.change(j, size(r, huge));
    this.give(j);
    return -1;
  }

  walk() {
    const d = new DataView(this.e.memory.buffer);
    const word = (a) => Number(d.getBigUint64(a, true));
    const end = this.e.memory.buffer.byteLength;
    const before = this.bad.length;
    let a = this.base;
    let below = BELOW_HELD;
    let free = false;
    while (a + 8 <= end && word(a) !== 0) {
      const w = word(a);
      const n = Math.floor(w / 16) * 16;
      const held = (w & HELD) !== 0;
      if (n < LEAST || a + n > end || (w & 12) !== 0) {
        this.bad.push('a header that is none');
        return false;
      }
      if ((w & BELOW_HELD) !== below) this.bad.push('a wrong flag for the block below');
      if (!held) {
        if (free) this.bad.push('two free blocks side by side');
        if (word(a + n - 8) !== n) this.bad.push('a wrong size at the end of a free block');
        const next = word(a + 16);
        if (word(word(a + 8)) !== a) this.bad.push('a free block that its list does not name');
        if (next >= this.base && word(next + 8) !== a + 16) this.bad.push('a broken back link');
      }
      free = !held;
      below = held ? BELOW_HELD : 0;
      a += n;
    }
    return this.bad.length === before;
  }
}

function walked(name, runs) {
  const module = load(name);
  let steps = 0;
  let none = 0;
  let bad = [];
  for (const [seed, rounds, huge] of runs) {
    const h = new Heap(module);
    const r = random(seed);
    for (let i = 0; i < rounds && h.bad.length === 0; i++) {
      if (h.step(r, huge) === 0) none++;
      if (i % 5 === 0) h.walk();
      steps++;
    }
    const before = Number(h.e.mapped() & 0xffffffffn);
    while (h.live.length > 0 && h.bad.length === 0) h.give(h.live.length - 1);
    h.walk();
    if (Number(h.e.mapped() & 0xffffffffn) !== 0 || before === 0) h.bad.push('mapped() does not count the blocks');
    bad = bad.concat(h.bad.slice(0, 2));
  }
  console.log(name, JSON.stringify({ steps, none, bad }));
  return bad.length === 0 && none > 0;
}

function torn(name, seeds, pads, below) {
  const module = load(name);
  const count = { cut: 0, broken: 0, poisoned: 0, wrong: 0 };
  const made = (seed) => {
    const h = new Heap(module);
    const r = random(seed);
    for (let i = 0; i < 60; i++) {
      if (r() % 10 < 7 || h.live.length < 4) h.take(size(r, 0), 2 ** (r() % 14));
      else h.give(r() % h.live.length);
    }
    return [h, r];
  };
  const plan = (h, r, op) => {
    const n = size(r, 0);
    const al = 2 ** (r() % 14);
    if (op === 0) return { op, p: 0, n, al, m: 0 };
    const large = h.live.filter((b) => b.n > 32768);
    const b = large[r() % large.length];
    return { op, p: b.p, n: b.n, al: b.al, m: op === 2 ? n : 0, b };
  };
  const go = (h, d, o) => h.e.cut(d, o.op, BigInt(o.p), BigInt(o.n), BigInt(o.al), BigInt(o.m));
  for (let s = 1; s <= seeds; s++) {
    for (let op = 0; op < 3; op++) {
      const limit = deepest((d) => {
        const [h, r] = made(s * 977);
        go(h, d, plan(h, r, op));
      });
      for (let p = 0; p < pads; p++) {
        for (let d = limit - below; d <= limit + 2; d++) {
          const [h, r] = made(s * 977);
          const o = plan(h, r, op);
          try {
            padded(p, () => go(h, d, o));
            continue;
          } catch {
            count.cut++;
          }
          if (o.b) h.live.splice(h.live.indexOf(o.b), 1);
          const whole = h.walk();
          h.bad = [];
          if (!whole) count.broken++;
          let poisoned = false;
          for (let i = 0; i < 40 && !poisoned && h.bad.length === 0; i++) {
            try {
              h.step(r, 0);
            } catch {
              poisoned = true;
              if (!text(h.e).startsWith('panic: Poisoned at ')) h.bad.push('another panic');
            }
          }
          for (const b of h.live) if (!h.keeps(b, b.p, b.n)) h.bad.push('content');
          if (poisoned) count.poisoned++;
          if (h.bad.length > 0 || (!whole && !poisoned)) count.wrong++;
        }
      }
    }
  }
  console.log(name, JSON.stringify(count));
  return count.wrong === 0 && count.cut > 0 && count.broken === 0 && count.poisoned === 0;
}

function refused(name, want) {
  const module = load(name);
  const got = want.map((_, k) => {
    const e = new WebAssembly.Instance(module, {}).exports;
    try {
      e.wrong(k);
      return '';
    } catch {
      return text(e).split(' ')[1];
    }
  });
  console.log(name, got.join(' '));
  return want.every((kind, k) => got[k] === kind);
}

function kept(name) {
  const e = new WebAssembly.Instance(load(name), {}).exports;
  const p = e.take(100000n, 16n);
  e.take(100n, 16n);
  try {
    e.wrong(12);
    return false;
  } catch {
    if (text(e) !== '') return false;
  }
  const small = e.take(100n, 16n);
  const said = [() => e.take(100000n, 16n), () => e.give(p, 100000n, 16n), () => e.change(p, 100000n, 16n, 200000n)].map((f) => {
    try {
      f();
      return 'nothing';
    } catch {
      return text(e).split(' ')[1];
    }
  });
  console.log(name, 'cut while the heap is marked:', said.join(' '));
  return small !== 0n && said.every((s) => s === 'Poisoned');
}

const MODES = ['--liftoff-only', '--no-liftoff'];
const mode = MODES.find((m) => process.execArgv.includes(m));
if (mode === undefined) {
  const run = (m) => spawnSync(process.execPath, [m, __filename, dir], { stdio: 'inherit', timeout: 280000 }).status;
  process.exit(MODES.map(run).every((status) => status === 0) ? 0 : 1);
}
console.log(mode);
const ok = [
  addresses('wasm_addresses', [
    [88172645463325252n, 40000n, 1576154065498822290n],
    [99991n, 40000n, 7763711405503703165n],
  ]),
  cut('wasm_cut_one_block', [[]], 12, 30),
  cut('wasm_cut_many_blocks', [[1n], [2n], [3n]], 6, 14),
  walked('wasm_walk', [
    [88172645463325252n, 2500, 0],
    [424242n, 700, 600000000],
    [31337n, 2500, 0],
  ]),
  torn('wasm_walk', 3, 3, 6),
  refused('wasm_walk', ['Bounds', 'Bounds', 'Bounds', 'Bounds', 'Bounds', 'Bounds', 'Bounds', 'Bounds', 'Bounds', 'Poisoned', 'Bounds', '']),
  kept('wasm_walk'),
];
process.exit(ok.every((x) => x) ? 0 : 1);
