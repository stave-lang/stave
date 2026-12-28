import { readFileSync, writeFileSync } from "node:fs";
import { name } from "./names.mjs";

const dir = process.argv[2];
const out = [];
for (const line of readFileSync(`${dir}/list`, "utf8").trim().split("\n")) {
  const [id, count] = line.split(" ");
  const module = new WebAssembly.Module(readFileSync(`${dir}/${id}.wasm`));
  const first = new Uint8Array(new WebAssembly.Instance(module, {}).exports.m.buffer.slice(0));
  for (let k = 0; k < Number(count); k++) {
    const { exports } = new WebAssembly.Instance(module, {});
    let last = "done";
    try {
      exports[`t${k}`]();
    } catch (e) {
      last = name(e);
    }
    const now = new Uint8Array(exports.m.buffer);
    const diff = [];
    if (Buffer.compare(now.subarray(0, first.length), first) !== 0 || now.length !== first.length) {
      for (let a = 0; a < now.length; a++) if (now[a] !== (first[a] ?? 0)) diff.push(`${a}:${now[a]}`);
    }
    out.push([id, k, last, now.length / 65536, ...diff].join(" "));
  }
}
writeFileSync(`${dir}/results`, out.join("\n") + "\n");
