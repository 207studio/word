#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

static int64_t count_above(const int32_t *s, int64_t n, int32_t threshold) {
    int64_t count = 0;
    for (int64_t i = 0; i < n; ++i) {
        if (s[i] > threshold) ++count;
    }
    return count;
}

int main(void) {
    volatile int64_t length = 1048579, seed = 1973, passes = 128;
    int64_t n = length, rounds = passes;
    uint64_t state = (uint64_t)seed;
    int32_t *data = malloc((size_t)n * sizeof(*data));
    if (!data) return 1;
    for (int64_t i = 0; i < n; ++i) {
        state = state * 1664525 + 1013904223;
        data[i] = (int32_t)((state >> 16) & 65535) - 32768;
    }
    uint64_t t0 = now_ns();
    int64_t total = 0;
    for (int64_t r = 0; r < rounds; ++r) {
        total += count_above(data, n, (int32_t)(r * 257 - 16384));
    }
    uint64_t t1 = now_ns();
    printf("%lld\n%llu\n", (long long)total, (unsigned long long)(t1 - t0));
    free(data);
    return 0;
}
