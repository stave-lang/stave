#include "shim.h"
#include "librec.c"

int __stdcall DllMain(void *module, unsigned int reason, void *reserved) {
    (void)module;
    (void)reserved;
    if (reason == 1) {
        rec_ctor();
    }
    if (reason == 0) {
        rec_dtor();
    }
    return 1;
}
