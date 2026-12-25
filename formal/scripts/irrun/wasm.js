const fs = require("fs");
const instance = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2])), { env: {} });
try {
  instance.exports._start();
} catch (e) {
  if (!(e instanceof WebAssembly.RuntimeError)) throw e;
  const { stave_last_panic_ptr: ptr, stave_last_panic_len: len, memory } = instance.exports;
  fs.writeSync(2, new Uint8Array(memory.buffer, ptr(), len()));
  process.exitCode = 101;
}
