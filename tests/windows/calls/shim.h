#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>

typedef ptrdiff_t ssize_t;

#define PRId32 "d"
#define PRIu32 "u"
#define PRId64 "lld"
#define PRIu64 "llu"
#define PRIx64 "llx"
#define PRIdPTR "lld"
#define PRIuPTR "llu"
#define EINTR 4
#define STDOUT_FILENO 1
#define stdout 0

__declspec(dllimport) void *GetStdHandle(unsigned int which);
__declspec(dllimport) int WriteFile(void *file, const void *from, unsigned int len, unsigned int *done, void *overlapped);
__declspec(dllimport) __declspec(noreturn) void ExitProcess(unsigned int code);
__declspec(dllimport) int __stdio_common_vsprintf(unsigned long long options, char *to, size_t n, const char *format, void *locale, va_list args);
size_t strlen(const char *s);

int _fltused = 1;
static int errno;

static int fflush(int stream) {
    (void)stream;
    return 0;
}

static ssize_t write(int fd, const void *from, size_t len) {
    unsigned int done = 0;
    (void)fd;
    return WriteFile(GetStdHandle((unsigned int)-11), from, (unsigned int)len, &done, 0) ? (ssize_t)done : -1;
}

static int vsnprintf(char *to, size_t n, const char *format, va_list args) {
    return __stdio_common_vsprintf(2, to, n, format, 0, args);
}

static int snprintf(char *to, size_t n, const char *format, ...) {
    va_list args;
    va_start(args, format);
    int r = vsnprintf(to, n, format, args);
    va_end(args);
    return r;
}

static __declspec(noreturn) void _exit(int code) {
    ExitProcess((unsigned int)code);
}
