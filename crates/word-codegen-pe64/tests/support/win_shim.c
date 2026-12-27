#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <iconv.h>
#include <netinet/in.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

#define MS_ABI __attribute__((ms_abi))
#define MS MS_ABI __attribute__((noinline))
#define CLOBBER() \
    __asm__ volatile("mov $-1,%%rax; mov $-1,%%rcx; mov $-1,%%rdx; mov $-1,%%r8; mov $-1,%%r9; mov $-1,%%r10; mov $-1,%%r11" \
                     ::: "rax", "rcx", "rdx", "r8", "r9", "r10", "r11")
#define ENTER() \
    do { \
        if ((uintptr_t)__builtin_frame_address(0) & 15) die("misaligned stack", __func__); \
        CLOBBER(); \
    } while (0)
#define REQUIRE(c) do { if (!(c)) die("bad argument " #c, __func__); } while (0)

#define FILE_BASE 0x100u
#define SOCK_BASE 0x2000u
#define THREAD_BASE 0x40000u
#define BAD ((uint64_t)-1)

static _Thread_local uint32_t last_error;
static atomic_int wsa_starts;
static atomic_int live_maps;

static void die(const char *what, const char *where) {
    fprintf(stderr, "shim: %s in %s\n", what, where);
    _exit(99);
}

static uint32_t win_error(void) {
    switch (errno) {
        case ENOENT: return 2;
        case ENOTDIR: return 3;
        case EACCES: case EISDIR: return 5;
        case EBADF: return 6;
        case EPIPE: return 232;
        default: return 1000 + (uint32_t)errno;
    }
}

static uint32_t wsa_error(void) {
    switch (errno) {
        case EBADF: case ENOTSOCK: return 10038;
        case EADDRINUSE: return 10048;
        case ECONNREFUSED: return 10061;
        default: return 11000 + (uint32_t)errno;
    }
}

static int file_fd(uint64_t h) { return h >= FILE_BASE && h < SOCK_BASE ? (int)(h - FILE_BASE) : -1; }
static int sock_fd(uint64_t h) { return h >= SOCK_BASE && h < THREAD_BASE ? (int)(h - SOCK_BASE) : -1; }

static MS void k_exit(uint32_t code) {
    ENTER();
    dprintf(3, "%u", code);
    _exit(0);
}

static MS uint32_t k_last_error(void) { ENTER(); return last_error; }

static MS uint64_t k_std_handle(uint32_t which) {
    ENTER();
    REQUIRE(which == (uint32_t)-10 || which == (uint32_t)-11 || which == (uint32_t)-12);
    return FILE_BASE + ((uint32_t)-10 - which);
}

static size_t convert(const char *to, const char *from, const void *src, size_t n, void *dst, size_t cap) {
    iconv_t cd = iconv_open(to, from);
    REQUIRE(cd != (iconv_t)-1);
    char *in = (char *)src, *out = dst;
    size_t left = cap;
    size_t result = iconv(cd, &in, &n, &out, &left);
    iconv_close(cd);
    return result == (size_t)-1 ? 0 : cap - left;
}

static MS int k_wide(uint32_t cp, uint32_t flags, const char *src, int len, uint16_t *dst, int cap) {
    ENTER();
    REQUIRE(cp == 65001 && flags == 8 && len > 0 && cap > 0);
    return (int)(convert("UTF-16LE", "UTF-8", src, len, dst, 2 * cap) / 2);
}

static size_t wide_len(const uint16_t *src) {
    size_t n = 0;
    while (src[n]) ++n;
    return n;
}

static MS int k_utf8(uint32_t cp, uint32_t flags, const uint16_t *src, int len, char *dst, int cap,
                     const char *fallback, int *used) {
    ENTER();
    REQUIRE(cp == 65001 && !flags && (len == -1 || len > 0) && cap > 0 && !fallback && !used);
    size_t units = len == -1 ? wide_len(src) + 1 : (size_t)len;
    size_t n = convert("UTF-8", "UTF-16LE", src, 2 * units, dst, cap);
    if (!n) last_error = 122;
    return (int)n;
}

static MS uint64_t k_create_file(const uint16_t *wide, uint32_t access, uint32_t share, void *sec, uint32_t disp,
                                 uint32_t attrs, void *template_file) {
    ENTER();
    REQUIRE(share == 7 && !sec && attrs == 0x80 && !template_file);
    char path[4096];
    size_t len = wide_len(wide);
    REQUIRE(convert("UTF-8", "UTF-16LE", wide, (len + 1) * 2, path, sizeof(path)));
    int flags;
    switch (access) {
        case 0x80000000u: flags = O_RDONLY; break;
        case 0x40000000u: flags = O_WRONLY; break;
        case 0xC0000000u: flags = O_RDWR; break;
        case 0x00100004u: flags = O_WRONLY | O_APPEND; break;
        case 0x80100004u: flags = O_RDWR | O_APPEND; break;
        default: die("unexpected access mask", __func__); return BAD;
    }
    switch (disp) {
        case 2: flags |= O_CREAT | O_TRUNC; break;
        case 3: break;
        case 4: flags |= O_CREAT; break;
        case 5: REQUIRE(access & 0x40000000u); flags |= O_TRUNC; break;
        default: die("unexpected disposition", __func__);
    }
    int fd = open(path, flags, 0644);
    if (fd < 0) { last_error = win_error(); return BAD; }
    return FILE_BASE + (uint64_t)fd;
}

static MS uint32_t k_read(uint64_t h, void *buf, uint32_t n, uint32_t *got, void *overlapped) {
    ENTER();
    REQUIRE(got && !overlapped);
    int fd = file_fd(h);
    ssize_t r = fd < 0 ? (errno = EBADF, -1) : read(fd, buf, n);
    if (r < 0) { last_error = win_error(); return 0; }
    *got = (uint32_t)r;
    return 1;
}

static MS uint32_t k_console_mode(uint64_t h, uint32_t *mode) {
    ENTER();
    *mode = 0;
    return isatty(file_fd(h));
}
static MS uint32_t k_write(uint64_t h, const void *buf, uint32_t n, uint32_t *written, void *overlapped) {
    ENTER();
    REQUIRE(written && !overlapped);
    int fd = file_fd(h);
    ssize_t w = fd < 0 ? (errno = EBADF, -1) : write(fd, buf, n);
    if (w < 0) { last_error = win_error(); return 0; }
    *written = (uint32_t)w;
    return 1;
}

struct thread { pthread_t id; void *start; void *param; atomic_int state; };
static struct thread threads[64];
static atomic_int thread_count;

static MS uint32_t k_close(uint64_t h) {
    ENTER();
    if (h >= THREAD_BASE) {
        struct thread *t = &threads[h - THREAD_BASE];
        REQUIRE(atomic_exchange(&t->state, 3) == 2);
        return 1;
    }
    int fd = file_fd(h);
    if (fd < 0 || close(fd)) { last_error = 6; return 0; }
    return 1;
}

static void *thread_main(void *p) {
    struct thread *t = p;
    typedef MS_ABI uint32_t (*start_fn)(void *);
    ((start_fn)t->start)(t->param);
    return 0;
}

static MS uint64_t k_create_thread(void *sec, uint64_t stack, void *start, void *param, uint32_t flags, uint32_t *tid) {
    ENTER();
    REQUIRE(!sec && stack == 8u << 20 && flags == 0x10000 && !tid);
    int i = atomic_fetch_add(&thread_count, 1);
    REQUIRE(i < 64);
    threads[i].start = start;
    threads[i].param = param;
    atomic_store(&threads[i].state, 1);
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, stack);
    if (pthread_create(&threads[i].id, &attr, thread_main, &threads[i])) { last_error = 8; return 0; }
    return THREAD_BASE + (uint64_t)i;
}

static MS uint32_t k_wait(uint64_t h, uint32_t timeout) {
    ENTER();
    REQUIRE(h >= THREAD_BASE && timeout == 0xFFFFFFFFu);
    struct thread *t = &threads[h - THREAD_BASE];
    REQUIRE(atomic_exchange(&t->state, 2) == 1);
    REQUIRE(pthread_join(t->id, 0) == 0);
    return 0;
}

static MS void *k_alloc(void *addr, uint64_t n, uint32_t type, uint32_t protect) {
    ENTER();
    REQUIRE(!addr && type == 0x3000 && protect == 4);
    if (n == 0 || n > (1ull << 40)) { last_error = 87; return 0; }
    uint8_t *p = mmap(0, n + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { last_error = 8; return 0; }
    *(uint64_t *)p = n + 4096;
    atomic_fetch_add(&live_maps, 1);
    return p + 4096;
}

static MS uint32_t k_free(uint8_t *addr, uint64_t n, uint32_t type) {
    ENTER();
    REQUIRE(n == 0 && type == 0x8000);
    atomic_fetch_sub(&live_maps, 1);
    return munmap(addr - 4096, *(uint64_t *)(addr - 4096)) == 0;
}

static MS uint32_t k_env(const uint16_t *name, uint16_t *buf, uint32_t size) {
    ENTER();
    char key[256];
    REQUIRE(convert("UTF-8", "UTF-16LE", name, (wide_len(name) + 1) * 2, key, sizeof(key)));
    const char *v = getenv(key);
    if (!v) { last_error = 203; return 0; }
    size_t bytes = strlen(v) + 1;
    uint16_t *wide = malloc(bytes * sizeof(*wide));
    REQUIRE(wide);
    size_t units = convert("UTF-16LE", "UTF-8", v, bytes, wide, 2 * bytes) / 2;
    REQUIRE(units > 0);
    if (size >= units) memcpy(buf, wide, 2 * units);
    free(wide);
    last_error = 0;
    return (uint32_t)(size < units ? units : units - 1);
}

static MS int32_t w_startup(uint32_t version, uint8_t *data) {
    ENTER();
    REQUIRE(version == 0x0202 && data);
    REQUIRE(atomic_fetch_add(&wsa_starts, 1) == 0);
    memset(data, 0xEE, 408);
    usleep(2000);
    return 0;
}

static MS int32_t w_last_error(void) { ENTER(); return (int32_t)last_error; }

static MS uint64_t w_socket(int32_t family, int32_t type, int32_t protocol) {
    ENTER();
    REQUIRE(atomic_load(&wsa_starts) == 1 && family == 2 && type == 1 && protocol == 6);
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) { last_error = wsa_error(); return BAD; }
    return SOCK_BASE + (uint64_t)fd;
}

static MS int32_t w_setsockopt(uint64_t s, int32_t level, int32_t name, const int32_t *value, int32_t len) {
    ENTER();
    REQUIRE(sock_fd(s) >= 0 && level == 0xFFFF && name == -5 && *value == 1 && len == 4);
    return 0;
}

static int32_t wsa_result(int r) {
    if (r < 0) { last_error = wsa_error(); return -1; }
    return r;
}

static MS int32_t w_bind(uint64_t s, const struct sockaddr_in *a, int32_t len) {
    ENTER();
    REQUIRE(len == 16 && a->sin_family == 2 && a->sin_addr.s_addr == htonl(0x7F000001));
    return wsa_result(bind(sock_fd(s), (const struct sockaddr *)a, 16));
}

static MS int32_t w_listen(uint64_t s, int32_t backlog) {
    ENTER();
    REQUIRE(backlog == 16);
    return wsa_result(listen(sock_fd(s), backlog));
}

static MS int32_t w_connect(uint64_t s, const struct sockaddr_in *a, int32_t len) {
    ENTER();
    REQUIRE(len == 16 && a->sin_family == 2);
    return wsa_result(connect(sock_fd(s), (const struct sockaddr *)a, 16));
}

static MS uint64_t w_accept(uint64_t s, void *a, void *len) {
    ENTER();
    REQUIRE(!a && !len);
    int fd = accept(sock_fd(s), 0, 0);
    if (fd < 0) { last_error = wsa_error(); return BAD; }
    return SOCK_BASE + (uint64_t)fd;
}

static MS int32_t w_send(uint64_t s, const void *buf, int32_t n, int32_t flags) {
    ENTER();
    REQUIRE(n >= 0 && flags == 0);
    return wsa_result((int)send(sock_fd(s), buf, (size_t)n, MSG_NOSIGNAL));
}

static MS int32_t w_recv(uint64_t s, void *buf, int32_t n, int32_t flags) {
    ENTER();
    REQUIRE(n >= 0 && flags == 0);
    return wsa_result((int)recv(sock_fd(s), buf, (size_t)n, 0));
}

static MS int32_t w_close(uint64_t s) {
    ENTER();
    int fd = sock_fd(s);
    return wsa_result(fd < 0 ? (errno = ENOTSOCK, -1) : close(fd));
}

static MS int32_t c_fflush(void *stream) {
    ENTER();
    REQUIRE(!stream);
    REQUIRE(write(1, "[flush]", 7) == 7);
    return 0;
}

static MS int64_t c_identity(int64_t v) { ENTER(); return v; }

struct sym { const char *dll, *name; void *fn; };
#define K(n, f) {"KERNEL32.dll", n, (void *)f}
#define W(n, f) {"WS2_32.dll", n, (void *)f}
static const struct sym SYMS[] = {
    K("ExitProcess", k_exit), K("GetStdHandle", k_std_handle), K("GetConsoleMode", k_console_mode), K("WriteFile", k_write), K("ReadFile", k_read),
    K("MultiByteToWideChar", k_wide), K("CreateFileW", k_create_file), K("CloseHandle", k_close), K("GetLastError", k_last_error),
    K("CreateThread", k_create_thread), K("WaitForSingleObject", k_wait), K("VirtualAlloc", k_alloc),
    K("VirtualFree", k_free), K("GetEnvironmentVariableW", k_env), K("WideCharToMultiByte", k_utf8),
    {"msvcrt.dll", "fflush", (void *)c_fflush}, {"msvcrt.dll", "t_identity", (void *)c_identity},
    W("WSAStartup", w_startup), W("WSAGetLastError", w_last_error), W("socket", w_socket),
    W("setsockopt", w_setsockopt), W("bind", w_bind), W("listen", w_listen), W("accept", w_accept),
    W("connect", w_connect), W("send", w_send), W("recv", w_recv), W("closesocket", w_close),
};

static uint32_t u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t u16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }

static uint8_t *load(const char *path, uint32_t *entry) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); _exit(98); }
    static uint8_t file[1 << 22];
    if (fread(file, 1, sizeof file, fp) < 0x200) _exit(98);
    fclose(fp);
    const uint8_t *pe = file + u32(file + 0x3c), *opt = pe + 24;
    uint32_t size = u32(opt + 56), headers = u32(opt + 60);
    uint8_t *base = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memcpy(base, file, headers);
    const uint8_t *sec = opt + u16(pe + 20);
    int nsec = u16(pe + 6);
    for (int i = 0; i < nsec; i++)
        memcpy(base + u32(sec + i * 40 + 12), file + u32(sec + i * 40 + 20), u32(sec + i * 40 + 16));
    for (const uint8_t *d = base + u32(opt + 120); u32(d + 12); d += 20) {
        const char *dll = (const char *)base + u32(d + 12);
        uint64_t *ilt = (uint64_t *)(base + u32(d)), *iat = (uint64_t *)(base + u32(d + 16));
        for (; *ilt; ilt++, iat++) {
            const char *name = (const char *)base + *ilt + 2;
            void *fn = 0;
            for (size_t s = 0; s < sizeof SYMS / sizeof *SYMS; s++)
                if (!strcmp(SYMS[s].dll, dll) && !strcmp(SYMS[s].name, name)) fn = SYMS[s].fn;
            if (!fn) { fprintf(stderr, "UNRESOLVED %s!%s\n", dll, name); _exit(97); }
            *iat = (uint64_t)fn;
        }
    }
    for (int i = 0; i < nsec; i++)
        if (u32(sec + i * 40 + 36) & 0x20000000)
            mprotect(base + u32(sec + i * 40 + 12), u32(sec + i * 40 + 8), PROT_READ | PROT_EXEC);
    *entry = u32(opt + 16);
    return base;
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        int out[2], code[2];
        if (pipe(out) || pipe(code)) return 2;
        fflush(stdout);
        pid_t pid = fork();
        if (pid == 0) {
            close(out[0]);
            close(code[0]);
            dup2(out[1], 1);
            dup2(code[1], 3);
            alarm(60);
            uint32_t entry;
            uint8_t *base = load(argv[i], &entry);
            __asm__ volatile("and $-16, %%rsp; call *%0" ::"r"(base + entry));
            _exit(94);
        }
        close(out[1]);
        close(code[1]);
        static char buf[1 << 16], cbuf[64];
        size_t n = 0;
        ssize_t r;
        while ((r = read(out[0], buf + n, sizeof buf - n)) > 0) n += (size_t)r;
        ssize_t c = read(code[0], cbuf, sizeof cbuf - 1);
        cbuf[c > 0 ? c : 0] = 0;
        int status = 0;
        waitpid(pid, &status, 0);
        close(out[0]);
        close(code[0]);
        printf("%s %d %s ", argv[i], WIFSIGNALED(status) ? WTERMSIG(status) : -WEXITSTATUS(status), c > 0 ? cbuf : "-");
        for (size_t k = 0; k < n; k++) printf("%02x", (uint8_t)buf[k]);
        printf("\n");
    }
    return 0;
}
