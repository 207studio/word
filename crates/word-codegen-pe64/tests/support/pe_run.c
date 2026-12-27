#define _GNU_SOURCE
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MS_ABI __attribute__((ms_abi))
#define MS MS_ABI __attribute__((noinline))
#define ALIGNED() \
    do { if ((uintptr_t)__builtin_frame_address(0) & 15) { fprintf(stderr, "misaligned stack in %s\n", __func__); _exit(99); } } while (0)
#define CLOBBER() \
    __asm__ volatile("mov $-1,%%rax; mov $-1,%%rcx; mov $-1,%%rdx; mov $-1,%%r8; mov $-1,%%r9; mov $-1,%%r10; mov $-1,%%r11;" \
                     "pcmpeqd %%xmm0,%%xmm0; pcmpeqd %%xmm1,%%xmm1; pcmpeqd %%xmm2,%%xmm2; pcmpeqd %%xmm3,%%xmm3; pcmpeqd %%xmm4,%%xmm4; pcmpeqd %%xmm5,%%xmm5" \
                     ::: "rax", "rcx", "rdx", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5")
#define ENTER() do { ALIGNED(); CLOBBER(); } while (0)

static int64_t bits64(double v) { int64_t b; if (v != v) return 0x7ff8000000000000LL; memcpy(&b, &v, 8); return b; }
static int64_t bits32(float v) { uint32_t b; if (v != v) return 0x7fc00000; memcpy(&b, &v, 4); return b; }

static MS void k_exit(uint32_t code) { dprintf(3, "%u", code); _exit(0); }
static MS uint64_t k_std_handle(uint32_t which) { ENTER(); return which == (uint32_t)-11 ? 1 : 2; }
static MS uint32_t k_console_mode(uint64_t h, uint32_t *mode) {
    ENTER();
    *mode = 0;
    return isatty((int)h);
}
static MS uint32_t k_write(uint64_t h, const void *p, uint32_t n, uint32_t *written, void *ov) {
    ENTER(); (void)ov; ssize_t w = write((int)h, p, n); if (w < 0) return 0; *written = (uint32_t)w; return 1;
}
static MS void *k_alloc(void *a, uint64_t n, uint32_t t, uint32_t prot) {
    ENTER(); (void)a; (void)t; (void)prot;
    void *p = mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); return p == MAP_FAILED ? 0 : p;
}
static MS uint32_t k_free(void *a, uint64_t n, uint32_t t) { ENTER(); (void)a; (void)n; (void)t; return 1; }
static MS uint32_t k_qpc(int64_t *out) { ENTER(); *out = 123456789012345LL; return 1; }
static MS uint32_t k_qpf(int64_t *out) { ENTER(); *out = 3579545; return 1; }

static MS uint32_t c_fflush(void *f) { ENTER(); (void)f; return 0; }
static MS int64_t t_i64(int64_t v) { ENTER(); return v; }
static MS double t_f64(double v) { ENTER(); return v; }
static MS float t_f32(float v) { ENTER(); return v; }
static MS int64_t t_bits64(double v) { ENTER(); return bits64(v); }
static MS int64_t t_bits32(float v) { ENTER(); return bits32(v); }
static MS uint64_t t_garbage(void) { ENTER(); return 0xA5A5A5A5A5A58181ULL; }
static MS double t_mix(int64_t a, double b, int32_t c, float d, uint8_t e, uint64_t f, int16_t g, uint32_t h, double i, float j, int8_t k) {
    ENTER();
    return (double)a + 3 * b + 5 * (double)c + 7 * (double)d + 11 * (double)e + 13 * (double)(f & 1) + 17 * (double)g +
           19 * (double)h + 23 * i + 29 * (double)j + 31 * (double)k;
}
static MS float t_fmix(float a, float b, float c, float d, float e, float f) { ENTER(); return a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * f; }
static MS void t_bump(int64_t *p) { ENTER(); *p = *p * 3 + 1; }
static MS int64_t t_sum(const uint8_t *p, uint64_t n) { ENTER(); int64_t s = 0; for (uint64_t i = 0; i < n; i++) s = s * 10 + p[i]; return s; }

struct sym { const char *dll, *name; void *fn; };
#define K(n, f) {"KERNEL32.dll", n, (void *)f}
#define C(n, f) {"msvcrt.dll", n, (void *)f}
static const struct sym SYMS[] = {
    K("ExitProcess", k_exit), K("GetStdHandle", k_std_handle), K("GetConsoleMode", k_console_mode), K("WriteFile", k_write), K("VirtualAlloc", k_alloc),
    K("VirtualFree", k_free), K("QueryPerformanceCounter", k_qpc), K("QueryPerformanceFrequency", k_qpf),
    C("fflush", c_fflush), C("t_i64", t_i64),
    C("t_f64", t_f64), C("t_f32", t_f32), C("t_bits64", t_bits64), C("t_bits32", t_bits32), C("g_i8", t_garbage),
    C("g_u8", t_garbage), C("g_i16", t_garbage), C("g_u16", t_garbage), C("g_i32", t_garbage), C("g_u32", t_garbage),
    C("g_bool", t_garbage), C("t_mix", t_mix), C("t_fmix", t_fmix), C("t_bump", t_bump), C("t_sum", t_sum),
};

static uint32_t u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint16_t u16(const uint8_t *p) { uint16_t v; memcpy(&v, p, 2); return v; }

struct image { uint8_t *base; uint32_t entry, exp; };

static struct image load(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); _exit(98); }
    static uint8_t file[1 << 22];
    if (fread(file, 1, sizeof file, fp) < 0x200) _exit(98);
    fclose(fp);
    const uint8_t *pe = file + u32(file + 0x3c), *opt = pe + 24;
    uint32_t size = u32(opt + 56), headers = u32(opt + 60);
    struct image im = {mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0), u32(opt + 16), u32(opt + 112)};
    memcpy(im.base, file, headers);
    const uint8_t *sec = opt + u16(pe + 20);
    int nsec = u16(pe + 6);
    for (int i = 0; i < nsec; i++) memcpy(im.base + u32(sec + i * 40 + 12), file + u32(sec + i * 40 + 20), u32(sec + i * 40 + 16));
    for (const uint8_t *d = im.base + u32(opt + 120); u32(d + 12); d += 20) {
        const char *dll = (const char *)im.base + u32(d + 12);
        uint64_t *ilt = (uint64_t *)(im.base + u32(d)), *iat = (uint64_t *)(im.base + u32(d + 16));
        for (; *ilt; ilt++, iat++) {
            const char *name = (const char *)im.base + *ilt + 2;
            void *fn = 0;
            for (size_t s = 0; s < sizeof SYMS / sizeof *SYMS; s++)
                if (!strcmp(SYMS[s].dll, dll) && !strcmp(SYMS[s].name, name)) fn = SYMS[s].fn;
            if (!fn) { fprintf(stderr, "UNRESOLVED %s!%s\n", dll, name); _exit(97); }
            *iat = (uint64_t)fn;
        }
    }
    for (int i = 0; i < nsec; i++)
        if (u32(sec + i * 40 + 36) & 0x20000000)
            mprotect(im.base + u32(sec + i * 40 + 12), u32(sec + i * 40 + 8), PROT_READ | PROT_EXEC);
    return im;
}

static void *export_of(struct image im, const char *want) {
    const uint8_t *d = im.base + im.exp;
    for (uint32_t i = 0; i < u32(d + 24); i++) {
        if (!strcmp((const char *)im.base + u32(im.base + u32(d + 32) + 4 * i), want)) {
            uint16_t ord = u16(im.base + u32(d + 36) + 2 * i);
            return im.base + u32(im.base + u32(d + 28) + 4 * ord);
        }
    }
    fprintf(stderr, "missing export %s\n", want);
    _exit(96);
}

__attribute__((used)) uint8_t pc_before[160] __attribute__((aligned(16))), pc_after[160] __attribute__((aligned(16)));
__attribute__((used)) uint64_t pc_regs[7], pc_result;

static uint64_t preserved_call(void *fn) {
    memset(pc_before, 0x5a, sizeof pc_before);
    __asm__ volatile(
        "push %%rbx; push %%rsi; push %%rdi; push %%r12; push %%r13; push %%r14; push %%r15; push %%rbp;"
        "mov %%rsp, %%rbp; and $-16, %%rsp; sub $32, %%rsp;"
        "movaps pc_before+0(%%rip),%%xmm6;movaps pc_before+16(%%rip),%%xmm7;movaps pc_before+32(%%rip),%%xmm8;movaps pc_before+48(%%rip),%%xmm9;movaps pc_before+64(%%rip),%%xmm10;movaps pc_before+80(%%rip),%%xmm11;movaps pc_before+96(%%rip),%%xmm12;movaps pc_before+112(%%rip),%%xmm13;movaps pc_before+128(%%rip),%%xmm14;movaps pc_before+144(%%rip),%%xmm15;"
        "mov $0x11,%%rbx; mov $0x22,%%rsi; mov $0x33,%%rdi; mov $0x44,%%r12; mov $0x55,%%r13; mov $0x66,%%r14; mov $0x77,%%r15;"
        "call *%%rax; mov %%rax, pc_result(%%rip);"
        "mov %%rbx, pc_regs+0(%%rip);mov %%rsi, pc_regs+8(%%rip);mov %%rdi, pc_regs+16(%%rip);mov %%r12, pc_regs+24(%%rip);mov %%r13, pc_regs+32(%%rip);mov %%r14, pc_regs+40(%%rip);mov %%r15, pc_regs+48(%%rip);"
        "movaps %%xmm6, pc_after+0(%%rip);movaps %%xmm7, pc_after+16(%%rip);movaps %%xmm8, pc_after+32(%%rip);movaps %%xmm9, pc_after+48(%%rip);movaps %%xmm10, pc_after+64(%%rip);movaps %%xmm11, pc_after+80(%%rip);movaps %%xmm12, pc_after+96(%%rip);movaps %%xmm13, pc_after+112(%%rip);movaps %%xmm14, pc_after+128(%%rip);movaps %%xmm15, pc_after+144(%%rip);"
        "mov %%rbp, %%rsp; pop %%rbp; pop %%r15; pop %%r14; pop %%r13; pop %%r12; pop %%rdi; pop %%rsi; pop %%rbx;"
        : "+a"(fn)
        :
        : "rcx", "rdx", "r8", "r9", "r10", "r11", "memory", "cc", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6",
          "xmm7", "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
    static const uint64_t want[7] = {0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77};
    if (memcmp(pc_regs, want, sizeof want) || memcmp(pc_before, pc_after, sizeof pc_before)) {
        fprintf(stderr, "callee-saved register clobbered\n");
        _exit(95);
    }
    return pc_result;
}

#define G 0xC3C3C3C3C3C3C300ULL
#define P(v) printf("%lld\n", (long long)(v))

static void run_exports(struct image im) {
    typedef MS_ABI int64_t (*f_add)(int64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
    P(((f_add)export_of(im, "x_add"))(1000, G | 0xfb, G | 200, G | 1, G | 0xfffe, 0xFFFFFFFF00000007ULL));
    typedef MS_ABI double (*f_fmix)(double, float, int64_t, double, float, double, uint64_t, uint64_t, uint64_t);
    P(bits64(((f_fmix)export_of(im, "x_fmix"))(1.5, 2.25f, -3, 4.125, 5.5f, -6.75, G | 250, G | 1, G | 0x80)));
    typedef MS_ABI float (*f_f32)(float, float);
    P(bits32(((f_f32)export_of(im, "x_f32"))(1.5f, -0.25f)));
    typedef MS_ABI bool (*f_bool)(int64_t);
    P(((f_bool)export_of(im, "x_bool"))(5));
    P(((f_bool)export_of(im, "x_bool"))(-5));
    typedef MS_ABI int8_t (*f_i8)(uint64_t);
    P(((f_i8)export_of(im, "x_narrow"))(G | 0x9c));
    typedef MS_ABI uint64_t (*f_u64)(uint64_t, uint64_t);
    P(((f_u64)export_of(im, "x_u64"))(0xFFFFFFFFFFFFFFF0ULL, 7));
    int64_t cell = 14;
    typedef MS_ABI void (*f_inout)(int64_t *);
    ((f_inout)export_of(im, "x_inout"))(&cell);
    P(cell);
    typedef MS_ABI int64_t (*f_slice)(const uint8_t *, uint64_t);
    P(((f_slice)export_of(im, "x_slice"))((const uint8_t *)"\x03\x01\x04", 3));
    typedef MS_ABI double (*f_const)(void);
    P(bits64(((f_const)export_of(im, "x_const"))()));
    typedef MS_ABI float (*f_const32)(void);
    P(bits32(((f_const32)export_of(im, "x_const32"))()));
    fflush(stdout);
    P(preserved_call(export_of(im, "x_busy")));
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
            alarm(20);
            struct image im = load(argv[i]);
            if (strstr(argv[i], "exports")) {
                run_exports(im);
                fflush(stdout);
                dprintf(3, "0");
                _exit(0);
            }
            __asm__ volatile("and $-16, %%rsp; call *%0" ::"r"(im.base + im.entry));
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
        printf("%s %d %s ", argv[i], status, c > 0 ? cbuf : "-");
        for (size_t k = 0; k < n; k++) printf("%02x", (uint8_t)buf[k]);
        printf("\n");
    }
    return 0;
}
