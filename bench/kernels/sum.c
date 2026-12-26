#include <stdint.h>
#include <stdio.h>
#include <time.h>

static int64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

#define wadd(a, b) ((int64_t)((uint64_t)(a) + (uint64_t)(b)))
#define shr(a, n) ((int64_t)((uint64_t)(a) >> (n)))
#define wmul(a, b) ((int64_t)((uint64_t)(a) * (uint64_t)(b)))

static int64_t kernel(int64_t seed, int64_t iters) {
    int64_t state = seed;
    int64_t acc = 0;
    int64_t i = 0;
    while (i < iters) {
        state = wadd(wmul(state, 6364136223846793005LL), 1442695040888963407LL);
        acc = wadd(acc, shr(state, 33) ^ shr(acc, 7));
        i = i + 1;
    }
    return acc;
}

int main(void) {
    volatile int64_t seed = 12345, iters = 150000000;
    int64_t initial = seed, n = iters;
    int64_t t0 = now_ns();
    int64_t res = kernel(initial, n);
    int64_t t1 = now_ns();
    printf("%lld\n%lld\n", (long long)res, (long long)(t1 - t0));
    return 0;
}
