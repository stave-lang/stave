import { readFileSync } from "node:fs";

const all = readFileSync(process.argv[2]);
let same = 0;
let loose = 0;
let strict = 0;
for (let at = 0; at < all.length; ) {
  const size = all.readUInt32LE(at);
  const mine = all[at + 4] === 1;
  const bytes = all.subarray(at + 5, at + 5 + size);
  const node = WebAssembly.validate(bytes);
  if (mine === node) same++;
  else {
    if (mine) loose++;
    else strict++;
    if (loose + strict <= 5) console.log(`offset ${at}: model ${mine}, node ${node}`);
  }
  at += 5 + size;
}
console.log(`${same} verdicts the same, ${loose} valid only in the model, ${strict} valid only in node`);
process.exit(loose + strict === 0 && same > 0 ? 0 : 1);
