import ctypes
import os
import signal
import sys
import time

THREADS = 1024
SLOT = 32
LIMIT = 5.0


def main():
    folder = sys.argv[1]
    cuda = ctypes.CDLL("libcuda.so.1")

    def call(name, *args):
        r = getattr(cuda, name)(*args)
        if r != 0:
            sys.exit(f"card.py: {name} gives error {r}")

    text = open(os.path.join(folder, "cases.ptx"), "rb").read()
    names = open(os.path.join(folder, "cases.txt")).read().split()
    data = open(os.path.join(folder, "cases.in"), "rb").read()
    size = THREADS * SLOT
    if not names or len(data) == 0 or len(data) % size != 0:
        sys.exit("card.py: no probes or no inputs")
    signal.alarm(int(sys.argv[2]) if len(sys.argv) > 2 else 300)
    call("cuInit", 0)
    dev = ctypes.c_int()
    call("cuDeviceGet", ctypes.byref(dev), 0)
    ctx = ctypes.c_void_p()
    call("cuDevicePrimaryCtxRetain", ctypes.byref(ctx), dev)
    call("cuCtxSetCurrent", ctx)
    log = ctypes.create_string_buffer(8192)
    keys = (ctypes.c_int * 2)(5, 6)
    vals = (ctypes.c_void_p * 2)(ctypes.cast(log, ctypes.c_void_p).value, 8192)
    mod = ctypes.c_void_p()
    begin = time.monotonic()
    r = cuda.cuModuleLoadDataEx(ctypes.byref(mod), text + b"\0", 2, keys, vals)
    if r != 0:
        sys.exit(f"card.py: the text is refused ({r}): {log.value.decode(errors='replace')}")
    print(f"card.py: {len(names)} kernels compiled in {time.monotonic() - begin:.1f} s")
    src = ctypes.c_uint64()
    dst = ctypes.c_uint64()
    call("cuMemAlloc_v2", ctypes.byref(src), ctypes.c_size_t(size))
    call("cuMemAlloc_v2", ctypes.byref(dst), ctypes.c_size_t(size))
    parts = [
        ctypes.c_uint64(src.value),
        ctypes.c_uint64(dst.value),
        ctypes.c_uint32(0xDEADBEEF),
        ctypes.c_uint16(0x8001),
        ctypes.c_uint8(0xFE),
        ctypes.c_uint8(0x9D),
        ctypes.create_string_buffer(bytes((i * 37 + 129) % 256 for i in range(16)), 16),
    ]
    args = (ctypes.c_void_p * len(parts))(*[ctypes.cast(ctypes.pointer(p), ctypes.c_void_p).value for p in parts])
    out = ctypes.create_string_buffer(size)
    done = 0
    with open(os.path.join(folder, "cases.out"), "wb") as f:
        for name in names:
            fn = ctypes.c_void_p()
            call("cuModuleGetFunction", ctypes.byref(fn), mod, name.encode())
            for at in range(0, len(data), size):
                call("cuMemcpyHtoD_v2", src, data[at:at + size], ctypes.c_size_t(size))
                call("cuMemsetD8_v2", dst, ctypes.c_ubyte(0xAA), ctypes.c_size_t(size))
                call("cuLaunchKernel", fn, 1, 1, 1, THREADS, 1, 1, 0, None, args, None)
                end = time.monotonic() + LIMIT
                while True:
                    r = cuda.cuStreamQuery(None)
                    if r == 0:
                        break
                    if r != 600:
                        sys.exit(f"card.py: {name}: error {r}")
                    if time.monotonic() > end:
                        print(f"card.py: {name}: no end after {LIMIT} s", flush=True)
                        os._exit(3)
                call("cuMemcpyDtoH_v2", out, dst, ctypes.c_size_t(size))
                f.write(out.raw)
                done += 1
    print(f"card.py: {done} launches")


main()
