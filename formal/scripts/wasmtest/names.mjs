const traps = [
  [/unreachable/, "unreachable"],
  [/memory access out of bounds/, "memory"],
  [/divide by zero|remainder by zero/, "zero"],
  [/divide result unrepresentable/, "overflow"],
  [/table index is out of bounds/, "table"],
  [/null function or function signature mismatch|indirect call to null|signature mismatch/, "signature"],
  [/Maximum call stack size exceeded/, "full"],
];

export function name(e) {
  const hit = traps.find(([r]) => r.test(e.message));
  return hit ? hit[1] : "other:" + e.message.replaceAll(" ", "_");
}
