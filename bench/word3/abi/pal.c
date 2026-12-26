#include "word_pal.h"
#include <assert.h>
#include <stddef.h>
#include <stdio.h>

_Static_assert(sizeof(word_pal_page_t) == 65536, "page");
_Static_assert(sizeof(word_pal_header_t) == 256, "header");
_Static_assert(sizeof(word_pal_event_t) == 64, "event");
_Static_assert(sizeof(word_pal_request_t) == 64, "request");
_Static_assert(sizeof(word_pal_draw_t) == 64, "draw");
_Static_assert(offsetof(word_pal_page_t, requests) == 256, "requests");
_Static_assert(offsetof(word_pal_page_t, events) == 4096, "events");
_Static_assert(offsetof(word_pal_page_t, input) == 8192, "input");
_Static_assert(offsetof(word_pal_page_t, state) == 12288, "state");
_Static_assert(offsetof(word_pal_page_t, draw) == 16384, "draw");
_Static_assert(offsetof(word_pal_page_t, text) == 49152, "text");
_Static_assert(offsetof(word_pal_page_t, payload) == 57344, "payload");

static word_pal_instance_t instance = WORD_PAL_INSTANCE_INIT;

#ifdef PAL_BINDINGS
static int calls;

int64_t word_pal_v1_step(int64_t *data) {
    static word_pal_instance_t other = WORD_PAL_INSTANCE_INIT;
    assert(data == instance.words);
    assert(++calls == 1);
    assert(word_pal_step(&instance, data, sizeof(instance.words)) == 4);
    assert(word_pal_step(&other, data, sizeof(instance.words)) == 4);
    data[8191] = INT64_C(9007199254740993);
    return 0;
}

int main(void) {
    assert(word_pal_step(&instance, NULL, sizeof(instance.words)) == 2);
    assert(word_pal_step(&instance, (char *)instance.words + 1, sizeof(instance.words)) == 2);
    assert(word_pal_step(&instance, instance.words, sizeof(instance.words) - 1) == 2);
    assert(calls == 0);
    assert(word_pal_step(&instance, instance.words, sizeof(instance.words)) == 0);
    assert(calls == 1 && instance.words[8191] == INT64_C(9007199254740993));
}
#else
#include "dashboard.h"

int main(int argc, char **argv) {
    assert(argc == 2);
    FILE *input = fopen(argv[1], "rb");
    assert(input);
    size_t count;
    while ((count = fread(instance.words, 1, sizeof(instance.words), input))) {
        assert(count == sizeof(instance.words));
        int64_t status = word_pal_step(&instance, instance.words, sizeof(instance.words));
        assert(fwrite(&status, sizeof(status), 1, stdout) == 1);
        assert(fwrite(instance.words, sizeof(instance.words), 1, stdout) == 1);
    }
    assert(feof(input) && !ferror(input));
    return fclose(input) != 0;
}
#endif
