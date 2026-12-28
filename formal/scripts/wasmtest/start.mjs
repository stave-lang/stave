import { readFileSync } from "node:fs";
import { name } from "./names.mjs";

for (const file of process.argv.slice(2)) {
  const { exports } = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(file)), {});
  let last = "done";
  try {
    exports._start();
  } catch (e) {
    last = name(e);
  }
  const now = new Uint8Array(exports.memory.buffer);
  let h = 2166136261;
  for (let a = 0; a < now.length; a++) {
    if (now[a] !== 0) h = Math.imul(Math.imul(h ^ a, 16777619) ^ now[a], 16777619);
  }
  console.log(file, last, now.length / 65536, h >>> 0);
}
