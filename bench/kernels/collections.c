#ifdef WORD_BENCH_COMPACT_MAP
#include "compact_map.h"
#else
#include "std_mirror.h"
#endif

static int64_t kernel(int64_t count, int64_t rounds) {
    Vec keys = {0, 0, 0};
    int64_t i = 0;
    while (i < count) {
        vec_push(&keys, wadd(wmul(i, 6364136223846793005LL), 1442695040888963407LL));
        i = i + 1;
    }
    Map m = {0};
    int64_t acc = 0;
    int64_t j = 0;
    while (j < count) {
        if (j < vec_len(&keys)) {
            map_insert_i64(&m, vec_get(&keys, j), j);
        }
        j = j + 1;
    }
    int64_t r = 0;
    while (r < rounds) {
        int64_t k = 0;
        while (k < count) {
            if (k < vec_len(&keys)) {
                int64_t key = wadd(vec_get(&keys, k), r & 1);
                Option found = map_get_i64(&m, key);
                if (found.some) {
                    acc = wadd(wmul(acc, 31), found.value);
                } else {
                    acc = wadd(acc, 1);
                }
            }
            k = k + 1;
        }
        r = r + 1;
    }
    int64_t result = wadd(wmul(acc, 1000003), map_len(&m));
    map_drop(&m);
    vec_drop(&keys);
    return result;
}

int main(void) {
    volatile int64_t count = 200000, rounds = 16;
    int64_t n = count, passes = rounds;
    int64_t t0 = now_ns();
    int64_t res = kernel(n, passes);
    int64_t t1 = now_ns();
    printf("%lld\n%lld\n", (long long)res, (long long)(t1 - t0));
    return 0;
}
