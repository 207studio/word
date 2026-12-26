#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct { int64_t *ptr; int64_t cap; int64_t init; } Vec;
typedef struct { int64_t some; int64_t value; } Option;
typedef struct { int64_t key, value; } Pair;
typedef struct {
    uint8_t *ctrl;
    Pair *pairs;
    int64_t cap, len, used;
} Map;

static inline int64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

#define wadd(a, b) ((int64_t)((uint64_t)(a) + (uint64_t)(b)))
#define shr(a, n) ((int64_t)((uint64_t)(a) >> (n)))
#define wmul(a, b) ((int64_t)((uint64_t)(a) * (uint64_t)(b)))

static inline void vec_push(Vec *v, int64_t x) {
    if (v->init == v->cap) {
        if (v->cap >= 33554432) abort();
        v->cap = v->cap ? v->cap * 2 : 1;
        v->ptr = realloc(v->ptr, (size_t)v->cap * sizeof(*v->ptr));
        if (!v->ptr) abort();
    }
    v->ptr[v->init++] = x;
}

static inline int64_t vec_get(const Vec *v, int64_t i) { return v->ptr[i]; }
static inline int64_t vec_len(const Vec *v) { return v->init; }
static inline void vec_drop(Vec *v) { free(v->ptr); }

static inline uint64_t hash_i64(int64_t x) {
    uint64_t h = (uint64_t)x * UINT64_C(11400714819323198485);
    return h + (h >> 32);
}

static inline uint32_t *positions(const Map *m) {
    return (uint32_t *)(m->ctrl + m->cap);
}

static inline uint8_t tag(uint64_t h) {
    return (uint8_t)((h >> 57) | 128);
}

static inline int64_t map_slot(const Map *m, uint64_t h, int64_t k) {
    if (!m->cap) return -1;
    int64_t mask = m->cap - 1;
    int64_t p = h & mask;
    for (; m->ctrl[p]; p = (p + 1) & mask) {
        if (m->ctrl[p] == tag(h) && m->pairs[positions(m)[p]].key == k) return p;
    }
    return -1;
}

static inline void map_place(Map *m, uint64_t h, int64_t i) {
    int64_t mask = m->cap - 1;
    int64_t p = h & mask;
    while (m->ctrl[p] >= 128) p = (p + 1) & mask;
    if (m->ctrl[p] == 0) m->used++;
    m->ctrl[p] = tag(h);
    positions(m)[p] = (uint32_t)i;
}

static inline void map_prepare(Map *m) {
    if ((m->len + 1) * 8 > m->cap * 7) {
        if (m->cap >= 16777216) abort();
        m->cap = m->cap ? 2 * m->cap : 8;
        m->pairs = realloc(m->pairs, (size_t)m->cap * sizeof(Pair));
        if (!m->pairs) abort();
    } else if ((m->used + 1) * 16 <= m->cap * 15) return;
    free(m->ctrl);
    m->ctrl = calloc((size_t)m->cap, 1 + sizeof(uint32_t));
    if (!m->ctrl) abort();
    m->used = 0;
    for (int64_t i = 0; i < m->len; ++i) map_place(m, hash_i64(m->pairs[i].key), i);
}

static inline Option map_insert_i64(Map *m, int64_t k, int64_t val) {
    uint64_t h = hash_i64(k);
    int64_t p = map_slot(m, h, k);
    if (p >= 0) {
        Pair *entry = &m->pairs[positions(m)[p]];
        int64_t old = entry->value;
        entry->value = val;
        return (Option){1, old};
    }
    map_prepare(m);
    m->pairs[m->len] = (Pair){k, val};
    map_place(m, h, m->len++);
    return (Option){0, 0};
}

static inline Option map_remove_i64(Map *m, int64_t k) {
    int64_t p = map_slot(m, hash_i64(k), k);
    if (p < 0) return (Option){0, 0};
    uint32_t i = positions(m)[p];
    int64_t old = m->pairs[i].value;
    m->ctrl[p] = 1;
    if (i != --m->len) {
        Pair last = m->pairs[m->len];
        int64_t moved = map_slot(m, hash_i64(last.key), last.key);
        if (moved < 0) abort();
        m->pairs[i] = last;
        positions(m)[moved] = i;
    }
    return (Option){1, old};
}

static inline Option map_get_i64(const Map *m, int64_t k) {
    int64_t p = map_slot(m, hash_i64(k), k);
    if (p < 0) return (Option){0, 0};
    return (Option){1, m->pairs[positions(m)[p]].value};
}

static inline int64_t map_len(const Map *m) { return m->len; }
static inline void map_drop(Map *m) {
    free(m->ctrl);
    free(m->pairs);
}
