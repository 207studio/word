#include "compact_map.h"

static int64_t key(int64_t i) {
    return wadd(wmul(i, 6364136223846793005LL), 1442695040888963407LL);
}

static int64_t scan(const Map *m, int64_t count, int64_t acc) {
    for (int64_t i = 0; i < count; ++i) {
        Option v = map_get_i64(m, key(i));
        acc = wadd(wmul(acc, 31), v.some ? v.value : -1);
    }
    return acc;
}

static int64_t kernel(int64_t count, int64_t rounds) {
    Map m = {0};
    for (int64_t i = 0; i < count; ++i) map_insert_i64(&m, key(i), i);
    int64_t acc = 0;
    for (int64_t r = 0; r < rounds; ++r) {
        for (int64_t j = r & 1; j < count; j += 2) {
            Option old = map_remove_i64(&m, key(j));
            acc = wadd(wmul(acc, 31), old.some ? old.value : -1);
        }
        acc = scan(&m, count, acc);
        for (int64_t k = r & 1; k < count; k += 2) {
            int64_t next = wadd(k, wmul(r + 1, count));
            map_insert_i64(&m, key(k), next);
        }
        acc = scan(&m, count, acc);
    }
    int64_t result = wadd(wmul(acc, 1000003), map_len(&m));
    map_drop(&m);
    return result;
}

int main(void) {
    volatile int64_t count = 200000, rounds = 4;
    int64_t n = count, passes = rounds;
    int64_t t0 = now_ns();
    int64_t res = kernel(n, passes);
    int64_t t1 = now_ns();
    printf("%lld\n%lld\n", (long long)res, (long long)(t1 - t0));
    return 0;
}
