import { readFileSync, writeSync } from "node:fs"
import { Script } from "node:vm"

const [folder, runs, seed, seconds] = [process.argv[2], ...process.argv.slice(3, 6).map(Number)]
const job = JSON.parse(readFileSync(`${folder}/job.json`, "utf8"))
const modules = ["plain", "changed", "marked"].map(n => new WebAssembly.Module(readFileSync(`${folder}/${n}.wasm`)))
const PAGES = 2
const LEAST = 2000
const FACTOR = 20
const call = new Script("planted()")

let state = seed >>> 0
const next = () => {
  state = (state + 0x6d2b79f5) >>> 0
  let t = state
  t = Math.imul(t ^ (t >>> 15), t | 1)
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61)
  return (t ^ (t >>> 14)) >>> 0
}
const below = n => next() % n
const wide = () => (BigInt(next()) << 32n) | BigInt(next())

const integer = bits => {
  const pick = below(8)
  let v
  if (pick < 4) v = BigInt(below(70))
  else if (pick === 4) v = (1n << BigInt(below(bits))) - BigInt(below(3))
  else if (pick === 5) v = -BigInt(below(5))
  else if (pick === 6) v = BigInt(below(5000))
  else v = wide()
  return BigInt.asUintN(bits, v)
}

const argument = (kind, base) => {
  const place = () => BigInt(base + 16 * below(2000))
  if (kind.is === "bool") return [below(2)]
  if (kind.is === "int") {
    const v = kind.signed ? BigInt.asIntN(kind.bits, integer(kind.bits)) : integer(kind.bits)
    return [kind.bits === 64 ? v : Number(BigInt.asIntN(32, v))]
  }
  if (kind.is === "wide") return [place(), BigInt(below(40))]
  return [place()]
}

const fill = (view, base, size) => {
  for (let at = base; at < base + size; at += 8) {
    const pick = below(8)
    const v = pick < 3 ? BigInt(below(64)) : pick === 3 ? 0n : pick < 6 ? BigInt(base + 16 * below(2000)) : pick === 6 ? wide() : 0x0101010101010101n * BigInt(below(256))
    view.setBigUint64(at, BigInt.asUintN(64, v), true)
  }
}

const go = (module, args, image, base, limit) => {
  const { exports } = new WebAssembly.Instance(module)
  exports.memory.grow(PAGES)
  const bytes = new Uint8Array(exports.memory.buffer)
  bytes.set(image, base)
  let end
  let late = false
  globalThis.planted = () => String(exports[job.name](...args))
  const start = performance.now()
  try {
    end = call.runInThisContext({ timeout: limit })
  } catch (e) {
    late = e.code === "ERR_SCRIPT_EXECUTION_TIMEOUT"
    if (!late && !(e instanceof WebAssembly.RuntimeError) && !(e instanceof RangeError)) throw e
    end = late ? `no end in ${limit} ms` : `trap ${e.message}`
  }
  return { end, late, time: performance.now() - start, bytes: Buffer.from(exports.memory.buffer) }
}

const base = new WebAssembly.Instance(modules[0]).exports.memory.buffer.byteLength
const image = new Uint8Array(PAGES * 65536)
const above = b => b.subarray(job.stack)
let done = 0
let reached = 0
let frames = 0
let endless = 0
const last = performance.now() + 1000 * seconds
for (let k = 0; k < runs && performance.now() < last; k++) {
  if (k % 8 === 0) {
    const room = new ArrayBuffer(base + image.length)
    fill(new DataView(room), base, image.length)
    image.set(new Uint8Array(room, base))
  }
  const args = (job.out ? [BigInt(base + 65536 + 16 * below(2000))] : []).concat(job.params.flatMap(p => argument(p, base)))
  const a = go(modules[0], args, image, base, LEAST)
  if (a.late) endless++
  else {
    const limit = Math.max(LEAST, Math.ceil(FACTOR * a.time))
    const b = go(modules[1], args, image, base, limit)
    if (a.end !== b.end || !above(a.bytes).equals(above(b.bytes))) {
      writeSync(1, `different ${k} (${args.join(", ")}): ${a.end}, changed ${b.end}${above(a.bytes).equals(above(b.bytes)) ? "" : ", other memory"}\n`)
      process.exit(1)
    }
    const c = go(modules[2], args, image, base, limit)
    if (c.end !== a.end || !c.bytes.equals(a.bytes)) reached++
    if (!a.bytes.equals(b.bytes)) frames++
    done++
  }
  writeSync(1, `${done} ${reached} ${frames} ${endless}\n`)
}
