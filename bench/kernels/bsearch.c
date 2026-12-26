#include "std_mirror.h"

static int64_t search(const int64_t *s, int64_t len, int64_t key) {
    int64_t lo = 0;
    int64_t hi = len;
    while (lo < hi) {
        int64_t mid = lo + (hi - lo) / 2;
        if (s[mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static int64_t kernel(const int64_t *s, int64_t len, int64_t seed, int64_t queries) {
    int64_t state = seed;
    int64_t acc = 0;
    int64_t q = 0;
    while (q < queries) {
        state = wadd(wmul(state, 6364136223846793005LL), 1442695040888963407LL);
        int64_t key = shr(state, 33) & 4194303;
        acc = wadd(wmul(acc, 31), search(s, len, key));
        q = q + 1;
    }
    return acc;
}

int main(void) {
    volatile int64_t count = 1048576, seed = 12345, queries = 1500000;
    Vec data = {0, 0, 0};
    int64_t n = count, initial = seed, requests = queries;
    int64_t i = 0;
    while (i < n) {
        vec_push(&data, i * 4 + 1);
        i = i + 1;
    }
    int64_t t0 = now_ns();
    int64_t res = kernel(data.ptr, data.init, initial, requests);
    int64_t t1 = now_ns();
    printf("%lld\n%lld\n", (long long)res, (long long)(t1 - t0));
    vec_drop(&data);
    return 0;
}
