#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#pragma clang diagnostic ignored "-Wunused-function"

#define RAW_LIMIT 268435456

typedef struct { int64_t *ptr; int64_t cap; int64_t init; } Vec;
typedef struct { int64_t some; int64_t value; } Option;
typedef struct { Vec index, hashes, keys, vals; } Map;

static int64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

#define wadd(a, b) ((int64_t)((uint64_t)(a) + (uint64_t)(b)))
#define shr(a, n) ((int64_t)((uint64_t)(a) >> (n)))
#define wmul(a, b) ((int64_t)((uint64_t)(a) * (uint64_t)(b)))

static void rawbuf_reserve(Vec *b, int64_t need) {
    if (need <= b->cap) return;
    int64_t max = RAW_LIMIT / (int64_t)sizeof(int64_t);
    if (need > max) abort();
    int64_t grown = b->cap * 2;
    if (grown < need) grown = need;
    if (grown > max) grown = max;
    int64_t *fresh = malloc((size_t)grown * sizeof(int64_t));
    if (!fresh) abort();
    if (b->init > 0) memmove(fresh, b->ptr, (size_t)b->init * sizeof(int64_t));
    if (b->cap > 0) free(b->ptr);
    b->ptr = fresh;
    b->cap = grown;
}

static void rawbuf_push(Vec *b, int64_t v) {
    rawbuf_reserve(b, b->init + 1);
    b->ptr[b->init] = v;
    b->init = b->init + 1;
}

static int64_t rawbuf_pop(Vec *b) {
    b->init = b->init - 1;
    return b->ptr[b->init];
}

static int64_t rawbuf_get(const Vec *b, int64_t i) { return b->ptr[i]; }

static int64_t rawbuf_replace(Vec *b, int64_t i, int64_t v) {
    int64_t previous = b->ptr[i];
    b->ptr[i] = v;
    return previous;
}

static void vec_push(Vec *v, int64_t x) { rawbuf_push(v, x); }
static int64_t vec_get(const Vec *v, int64_t i) { return rawbuf_get(v, i); }
static int64_t vec_replace(Vec *v, int64_t i, int64_t x) { return rawbuf_replace(v, i, x); }
static void vec_set(Vec *v, int64_t i, int64_t x) { rawbuf_replace(v, i, x); }
static int64_t vec_len(const Vec *v) { return v->init; }
static void vec_reserve(Vec *v, int64_t need) { rawbuf_reserve(v, need); }

static void vec_clear(Vec *v) {
    while (v->init > 0) rawbuf_pop(v);
}

static void vec_drop(Vec *v) {
    int64_t i = v->init;
    while (i > 0) i = i - 1;
    if (v->cap > 0) free(v->ptr);
}

static int64_t hash_i64(int64_t x) {
    int64_t h = -3750763034362895579LL;
    int64_t i = 0;
    while (i < 8) {
        h = wmul(h ^ (shr(x, i * 8) & 255), 1099511628211LL);
        i = i + 1;
    }
    return h;
}

static int64_t map_home(int64_t h, int64_t size) {
    int64_t p = h % size;
    if (p < 0) p = p + size;
    if (p < 0 || p >= size) p = 0;
    return p;
}

static int64_t map_next(int64_t p, int64_t size) {
    if (p + 1 < size) return p + 1;
    return 0;
}

static void map_place(Vec *index, int64_t h, int64_t entry) {
    int64_t size = index->init;
    if (size == 0) abort();
    int64_t p = map_home(h, size);
    int64_t c = 0;
    while (c < size) {
        int64_t e = vec_get(index, p);
        if (e < 0) {
            vec_set(index, p, entry);
            return;
        }
        p = map_next(p, size);
        c = c + 1;
    }
    abort();
}

static void map_rebuild(Vec *index, const Vec *hashes, int64_t count, int64_t size) {
    vec_clear(index);
    vec_reserve(index, size);
    int64_t i = 0;
    while (i < size) {
        vec_push(index, -1);
        i = i + 1;
    }
    int64_t e = 0;
    while (e < count) {
        int64_t h = vec_get(hashes, e);
        map_place(index, h, e);
        e = e + 1;
    }
}

static void map_append(Map *m, int64_t h, int64_t k, int64_t val) {
    int64_t count = m->vals.init;
    int64_t size = m->index.init;
    if ((count + 1) * 4 > size * 3) {
        int64_t grown = size * 2;
        if (grown < 8) grown = 8;
        map_rebuild(&m->index, &m->hashes, count, grown);
    }
    vec_push(&m->hashes, h);
    vec_push(&m->keys, k);
    vec_push(&m->vals, val);
    map_place(&m->index, h, count);
}

static int64_t map_find_i64(const Map *m, int64_t k) {
    int64_t size = m->index.init;
    if (size == 0) return -1;
    int64_t h = hash_i64(k);
    int64_t p = map_home(h, size);
    int64_t c = 0;
    while (c < size) {
        int64_t e = vec_get(&m->index, p);
        if (e < 0) return -1;
        if (e < m->vals.init) {
            int64_t stored = vec_get(&m->keys, e);
            if (stored == k) return e;
        }
        p = map_next(p, size);
        c = c + 1;
    }
    return -1;
}

static Option map_insert_i64(Map *m, int64_t k, int64_t val) {
    int64_t i = map_find_i64(m, k);
    if (i >= 0) {
        int64_t previous = vec_replace(&m->vals, i, val);
        return (Option){1, previous};
    }
    int64_t h = hash_i64(k);
    map_append(m, h, k, val);
    return (Option){0, 0};
}

static Option map_get_i64(const Map *m, int64_t k) {
    int64_t i = map_find_i64(m, k);
    if (i < 0) return (Option){0, 0};
    int64_t x = vec_get(&m->vals, i);
    return (Option){1, x};
}

static int64_t map_len(const Map *m) { return m->vals.init; }

static void map_drop(Map *m) {
    vec_drop(&m->index);
    vec_drop(&m->hashes);
    vec_drop(&m->keys);
    vec_drop(&m->vals);
}
