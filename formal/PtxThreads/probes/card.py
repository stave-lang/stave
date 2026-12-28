import ctypes
import os
import sys
import time


def main():
    path, blocks, size = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    name = os.path.basename(path)[: -len(".ptx")]
    cuda = ctypes.CDLL("libcuda.so.1")

    def call(what, *args):
        r = getattr(cuda, what)(*args)
        if r != 0:
            sys.exit(f"{name}: {what} gives error {r}")

    call("cuInit", 0)
    dev = ctypes.c_int()
    call("cuDeviceGet", ctypes.byref(dev), 0)
    ctx = ctypes.c_void_p()
    call("cuDevicePrimaryCtxRetain", ctypes.byref(ctx), dev)
    call("cuCtxSetCurrent", ctx)
    mod = ctypes.c_void_p()
    call("cuModuleLoadData", ctypes.byref(mod), open(path, "rb").read() + b"\0")
    fn = ctypes.c_void_p()
    call("cuModuleGetFunction", ctypes.byref(fn), mod, name.encode())
    n = blocks * size * 4
    buf = ctypes.c_uint64()
    call("cuMemAlloc_v2", ctypes.byref(buf), ctypes.c_size_t(n))
    call("cuMemsetD8_v2", buf, ctypes.c_ubyte(0), ctypes.c_size_t(n))
    args = (ctypes.c_void_p * 1)(ctypes.cast(ctypes.pointer(buf), ctypes.c_void_p).value)
    call("cuLaunchKernel", fn, blocks, 1, 1, size, 1, 1, 0, None, args, None)
    end = time.monotonic() + 5.0
    while True:
        r = cuda.cuStreamQuery(None)
        if r == 0:
            break
        if r != 600:
            sys.exit(f"{name}: error {r}")
        if time.monotonic() > end:
            print(f"{name}: no end after 5 s", flush=True)
            os._exit(3)
    out = (ctypes.c_uint32 * (blocks * size))()
    call("cuMemcpyDtoH_v2", out, buf, ctypes.c_size_t(n))
    show = list(out)[:6] + list(out)[-2:]
    print(f"{name}: card, words {' '.join(map(str, show))}")


main()
