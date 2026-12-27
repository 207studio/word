#include <json-c/json.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct row { int id; long count, ms; };

static int compare(const void *a, const void *b) {
    const struct row *left = a, *right = b;
    return (left->count < right->count) - (left->count > right->count);
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    if (strcmp(argv[1], "jsonl") == 0) {
        char line[65536];
        struct row rows[256] = {0};
        int bad = 0;
        while (fgets(line, sizeof line, stdin)) {
            struct json_object *d = json_tokener_parse(line), *path, *ms;
            if (!d) { bad++; continue; }
            if (!json_object_object_get_ex(d, "path", &path) ||
                !json_object_object_get_ex(d, "ms", &ms)) return 2;
            const char *key = json_object_get_string(path);
            if (strncmp(key, "/api/", 5)) return 3;
            int id = atoi(key + 5);
            if (id < 0 || id >= 256) return 4;
            rows[id].id = id;
            rows[id].count++;
            rows[id].ms += json_object_get_int64(ms);
            json_object_put(d);
        }
        qsort(rows, 256, sizeof *rows, compare);
        for (int i = 0; i < 5; i++) printf("%ld %ld /api/%d\n", rows[i].count, rows[i].ms, rows[i].id);
        printf("bad %d\n", bad);
    } else if (strcmp(argv[1], "echo") == 0) {
        char line[4096];
        while (fgets(line, sizeof line, stdin)) {
            if (fputs(line, stdout) == EOF) return 5;
        }
    } else if (strcmp(argv[1], "print") == 0) {
        for (int i = 0; i < 300000; i++) printf("%d\n", i);
    } else if (strcmp(argv[1], "print1m") == 0) {
        char line[128];
        memset(line, 'x', 127);
        line[127] = 0;
        for (int i = 0; i < 8192; i++) if (puts(line) == EOF) return 5;
    } else {
        char buf[4096];
        size_t sum = 0;
        if (strcmp(argv[1], "line") == 0) {
            while (fgets(buf, sizeof buf, stdin)) sum += strlen(buf);
        } else if (strcmp(argv[1], "read") == 0) {
            size_t n;
            while ((n = fread(buf, 1, sizeof buf, stdin))) sum += n;
        } else return 5;
        printf("%zu\n", sum);
    }
    return ferror(stdin) || fflush(stdout) || ferror(stdout);
}
