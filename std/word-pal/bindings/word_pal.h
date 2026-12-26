#ifndef WORD_PAL_H
#define WORD_PAL_H

#include <stddef.h>
#include <stdint.h>
#include <stdatomic.h>

#define WORD_PAL_MAGIC INT64_C(827084887)
#define WORD_PAL_MAJOR INT64_C(1)
#define WORD_PAL_MINOR INT64_C(0)
#define WORD_PAL_DRAW_VERSION INT64_C(2)
#define WORD_PAL_PAGE_BYTES INT64_C(65536)
#define WORD_PAL_WORD_BYTES INT64_C(8)
#define WORD_PAL_PAGE_WORDS INT64_C(8192)
#define WORD_PAL_RECORD_WORDS INT64_C(8)
#define WORD_PAL_RECORD_BYTES INT64_C(64)
#define WORD_PAL_HEADER_BASE INT64_C(0)
#define WORD_PAL_REQUEST_BASE INT64_C(32)
#define WORD_PAL_EVENT_BASE INT64_C(512)
#define WORD_PAL_INPUT_BASE INT64_C(1024)
#define WORD_PAL_STATE_BASE INT64_C(1536)
#define WORD_PAL_DRAW_BASE INT64_C(2048)
#define WORD_PAL_TEXT_BASE INT64_C(6144)
#define WORD_PAL_PAYLOAD_BASE INT64_C(7168)
#define WORD_PAL_REQUEST_CAP INT64_C(60)
#define WORD_PAL_EVENT_CAP INT64_C(64)
#define WORD_PAL_INPUT_CAP INT64_C(4096)
#define WORD_PAL_STATE_CAP INT64_C(4096)
#define WORD_PAL_DRAW_CAP INT64_C(512)
#define WORD_PAL_TEXT_CAP INT64_C(8192)
#define WORD_PAL_PAYLOAD_CAP INT64_C(8192)
#define WORD_PAL_HEADER_WORDS INT64_C(32)
#define WORD_PAL_PLATFORM_MAC INT64_C(1)
#define WORD_PAL_PLATFORM_WINDOWS INT64_C(2)
#define WORD_PAL_PLATFORM_LINUX INT64_C(3)
#define WORD_PAL_PLATFORM_WEB INT64_C(4)
#define WORD_PAL_PLATFORM_ANDROID INT64_C(5)
#define WORD_PAL_PLATFORM_IOS INT64_C(6)
#define WORD_PAL_POINTER_MOUSE INT64_C(1)
#define WORD_PAL_POINTER_TOUCH INT64_C(2)
#define WORD_PAL_POINTER_PEN INT64_C(3)
#define WORD_PAL_POINTER_DOWN INT64_C(1)
#define WORD_PAL_POINTER_MOVE INT64_C(2)
#define WORD_PAL_POINTER_UP INT64_C(3)
#define WORD_PAL_POINTER_CANCEL INT64_C(4)
#define WORD_PAL_MOD_CTRL INT64_C(1)
#define WORD_PAL_MOD_SHIFT INT64_C(2)
#define WORD_PAL_MOD_ALT INT64_C(4)
#define WORD_PAL_MOD_CMD INT64_C(8)
#define WORD_PAL_MAX_CLIPS INT64_C(32)
#define WORD_PAL_MAX_COORD INT64_C(1000000)
#define WORD_PAL_MAX_DIMENSION INT64_C(16384)
#define WORD_PAL_MIN_SCALE INT64_C(16384)
#define WORD_PAL_MAX_SCALE INT64_C(524288)
#define WORD_PAL_MAX_FONT_SLOT INT64_C(32767)
#define WORD_PAL_MAX_FONT_SIZE INT64_C(512)
#define WORD_PAL_GRANT_TIMER INT64_C(1)
#define WORD_PAL_GRANT_READ INT64_C(2)
#define WORD_PAL_GRANT_WRITE INT64_C(4)
#define WORD_PAL_GRANT_NET INT64_C(8)
#define WORD_PAL_GRANT_CLIPBOARD INT64_C(16)
#define WORD_PAL_GRANT_IMAGE INT64_C(32)
#define WORD_PAL_GRANT_WINDOW INT64_C(64)
#define WORD_PAL_ACTION_REDRAW INT64_C(1)
#define WORD_PAL_ACTION_CLOSE INT64_C(2)
#define WORD_PAL_STATUS_OK INT64_C(0)
#define WORD_PAL_STATUS_ABI INT64_C(1)
#define WORD_PAL_STATUS_RANGE INT64_C(2)
#define WORD_PAL_STATUS_UTF8 INT64_C(3)
#define WORD_PAL_STATUS_PROTOCOL INT64_C(4)
#define WORD_PAL_STATUS_CAPACITY INT64_C(5)
#define WORD_PAL_STATUS_STATE INT64_C(6)
#define WORD_PAL_PHASE_INIT INT64_C(0)
#define WORD_PAL_PHASE_FRAME INT64_C(1)
#define WORD_PAL_PHASE_SUSPEND INT64_C(2)
#define WORD_PAL_PHASE_RESUME INT64_C(3)
#define WORD_PAL_PHASE_SHUTDOWN INT64_C(4)
#define WORD_PAL_EVENT_POINTER INT64_C(1)
#define WORD_PAL_EVENT_KEY INT64_C(2)
#define WORD_PAL_EVENT_TEXT INT64_C(3)
#define WORD_PAL_EVENT_RESIZE INT64_C(4)
#define WORD_PAL_EVENT_TIMER INT64_C(5)
#define WORD_PAL_EVENT_COMPLETION INT64_C(6)
#define WORD_PAL_EVENT_FOCUS INT64_C(7)
#define WORD_PAL_EVENT_CLOSE INT64_C(8)
#define WORD_PAL_EVENT_SCROLL INT64_C(9)
#define WORD_PAL_OP_ARM INT64_C(1)
#define WORD_PAL_OP_CANCEL INT64_C(2)
#define WORD_PAL_OP_SET_TITLE INT64_C(3)
#define WORD_PAL_OP_OPEN_READ INT64_C(10)
#define WORD_PAL_OP_OPEN_WRITE INT64_C(11)
#define WORD_PAL_OP_READ INT64_C(12)
#define WORD_PAL_OP_WRITE INT64_C(13)
#define WORD_PAL_OP_CONNECT INT64_C(20)
#define WORD_PAL_OP_RECEIVE INT64_C(21)
#define WORD_PAL_OP_SEND INT64_C(22)
#define WORD_PAL_OP_CLOSE INT64_C(30)
#define WORD_PAL_OP_CLIPBOARD_READ INT64_C(40)
#define WORD_PAL_OP_CLIPBOARD_WRITE INT64_C(41)
#define WORD_PAL_SERVICE_OK INT64_C(0)
#define WORD_PAL_SERVICE_DENIED INT64_C(1)
#define WORD_PAL_SERVICE_UNSUPPORTED INT64_C(2)
#define WORD_PAL_SERVICE_BAD_HANDLE INT64_C(3)
#define WORD_PAL_SERVICE_INVALID INT64_C(4)
#define WORD_PAL_SERVICE_IO INT64_C(5)
#define WORD_PAL_SERVICE_CANCELLED INT64_C(6)
#define WORD_PAL_SERVICE_EOF INT64_C(7)
#define WORD_PAL_SERVICE_TOO_LARGE INT64_C(8)
#define WORD_PAL_SERVICE_BUSY INT64_C(9)
#define WORD_PAL_DRAW_RECT INT64_C(1)
#define WORD_PAL_DRAW_ROUNDED_RECT INT64_C(2)
#define WORD_PAL_DRAW_TEXT_RUN INT64_C(3)
#define WORD_PAL_DRAW_CLIP_PUSH INT64_C(4)
#define WORD_PAL_DRAW_CLIP_POP INT64_C(5)
#define WORD_PAL_DRAW_IMAGE INT64_C(6)
#define WORD_PAL_H_MAGIC INT64_C(0)
#define WORD_PAL_H_MAJOR INT64_C(1)
#define WORD_PAL_H_MINOR INT64_C(2)
#define WORD_PAL_H_PAGE_BYTES INT64_C(3)
#define WORD_PAL_H_SEQ INT64_C(4)
#define WORD_PAL_H_PHASE INT64_C(5)
#define WORD_PAL_H_INSTANCE INT64_C(6)
#define WORD_PAL_H_SURFACE INT64_C(7)
#define WORD_PAL_H_PLATFORM INT64_C(8)
#define WORD_PAL_H_GRANTS INT64_C(9)
#define WORD_PAL_H_WIDTH INT64_C(10)
#define WORD_PAL_H_HEIGHT INT64_C(11)
#define WORD_PAL_H_SCALE_Q16 INT64_C(12)
#define WORD_PAL_H_INSET_TOP INT64_C(13)
#define WORD_PAL_H_INSET_RIGHT INT64_C(14)
#define WORD_PAL_H_INSET_BOTTOM INT64_C(15)
#define WORD_PAL_H_INSET_LEFT INT64_C(16)
#define WORD_PAL_H_NOW_US INT64_C(17)
#define WORD_PAL_H_DELTA_US INT64_C(18)
#define WORD_PAL_H_EVENT_COUNT INT64_C(19)
#define WORD_PAL_H_INPUT_BYTES INT64_C(20)
#define WORD_PAL_H_STATE_BYTES INT64_C(21)
#define WORD_PAL_H_STATE_SCHEMA INT64_C(22)
#define WORD_PAL_H_DRAW_VERSION INT64_C(23)
#define WORD_PAL_H_DRAW_COUNT INT64_C(24)
#define WORD_PAL_H_TEXT_BYTES INT64_C(25)
#define WORD_PAL_H_REQUEST_COUNT INT64_C(26)
#define WORD_PAL_H_REQUEST_BYTES INT64_C(27)
#define WORD_PAL_H_ACTIONS INT64_C(28)
#define WORD_PAL_H_RESERVED0 INT64_C(29)
#define WORD_PAL_H_RESERVED1 INT64_C(30)
#define WORD_PAL_H_RESERVED2 INT64_C(31)
#define WORD_PAL_R_OP INT64_C(0)
#define WORD_PAL_R_ID INT64_C(1)
#define WORD_PAL_R_CAP INT64_C(2)
#define WORD_PAL_R_HANDLE INT64_C(3)
#define WORD_PAL_R_A INT64_C(4)
#define WORD_PAL_R_B INT64_C(5)
#define WORD_PAL_R_OFF INT64_C(6)
#define WORD_PAL_R_LEN INT64_C(7)
#define WORD_PAL_E_KIND INT64_C(0)
#define WORD_PAL_E_ID INT64_C(1)
#define WORD_PAL_E_TIME_US INT64_C(2)
#define WORD_PAL_E_DETAIL INT64_C(3)
#define WORD_PAL_E_A INT64_C(4)
#define WORD_PAL_E_B INT64_C(5)
#define WORD_PAL_E_C INT64_C(6)
#define WORD_PAL_E_D INT64_C(7)
#define WORD_PAL_D_OP INT64_C(0)
#define WORD_PAL_D_X INT64_C(1)
#define WORD_PAL_D_Y INT64_C(2)
#define WORD_PAL_D_W INT64_C(3)
#define WORD_PAL_D_H INT64_C(4)
#define WORD_PAL_D_RGBA INT64_C(5)
#define WORD_PAL_D_P INT64_C(6)
#define WORD_PAL_D_Q INT64_C(7)

typedef struct {
    int64_t magic;
    int64_t major;
    int64_t minor;
    int64_t page_bytes;
    int64_t seq;
    int64_t phase;
    int64_t instance;
    int64_t surface;
    int64_t platform;
    int64_t grants;
    int64_t width;
    int64_t height;
    int64_t scale_q16;
    int64_t inset_top;
    int64_t inset_right;
    int64_t inset_bottom;
    int64_t inset_left;
    int64_t now_us;
    int64_t delta_us;
    int64_t event_count;
    int64_t input_bytes;
    int64_t state_bytes;
    int64_t state_schema;
    int64_t draw_version;
    int64_t draw_count;
    int64_t text_bytes;
    int64_t request_count;
    int64_t request_bytes;
    int64_t actions;
    int64_t reserved0;
    int64_t reserved1;
    int64_t reserved2;
} word_pal_header_t;
_Static_assert(sizeof(word_pal_header_t) == 256, "header size");
_Static_assert(offsetof(word_pal_header_t, magic) == 0, "header.magic");
_Static_assert(offsetof(word_pal_header_t, major) == 8, "header.major");
_Static_assert(offsetof(word_pal_header_t, minor) == 16, "header.minor");
_Static_assert(offsetof(word_pal_header_t, page_bytes) == 24, "header.page_bytes");
_Static_assert(offsetof(word_pal_header_t, seq) == 32, "header.seq");
_Static_assert(offsetof(word_pal_header_t, phase) == 40, "header.phase");
_Static_assert(offsetof(word_pal_header_t, instance) == 48, "header.instance");
_Static_assert(offsetof(word_pal_header_t, surface) == 56, "header.surface");
_Static_assert(offsetof(word_pal_header_t, platform) == 64, "header.platform");
_Static_assert(offsetof(word_pal_header_t, grants) == 72, "header.grants");
_Static_assert(offsetof(word_pal_header_t, width) == 80, "header.width");
_Static_assert(offsetof(word_pal_header_t, height) == 88, "header.height");
_Static_assert(offsetof(word_pal_header_t, scale_q16) == 96, "header.scale_q16");
_Static_assert(offsetof(word_pal_header_t, inset_top) == 104, "header.inset_top");
_Static_assert(offsetof(word_pal_header_t, inset_right) == 112, "header.inset_right");
_Static_assert(offsetof(word_pal_header_t, inset_bottom) == 120, "header.inset_bottom");
_Static_assert(offsetof(word_pal_header_t, inset_left) == 128, "header.inset_left");
_Static_assert(offsetof(word_pal_header_t, now_us) == 136, "header.now_us");
_Static_assert(offsetof(word_pal_header_t, delta_us) == 144, "header.delta_us");
_Static_assert(offsetof(word_pal_header_t, event_count) == 152, "header.event_count");
_Static_assert(offsetof(word_pal_header_t, input_bytes) == 160, "header.input_bytes");
_Static_assert(offsetof(word_pal_header_t, state_bytes) == 168, "header.state_bytes");
_Static_assert(offsetof(word_pal_header_t, state_schema) == 176, "header.state_schema");
_Static_assert(offsetof(word_pal_header_t, draw_version) == 184, "header.draw_version");
_Static_assert(offsetof(word_pal_header_t, draw_count) == 192, "header.draw_count");
_Static_assert(offsetof(word_pal_header_t, text_bytes) == 200, "header.text_bytes");
_Static_assert(offsetof(word_pal_header_t, request_count) == 208, "header.request_count");
_Static_assert(offsetof(word_pal_header_t, request_bytes) == 216, "header.request_bytes");
_Static_assert(offsetof(word_pal_header_t, actions) == 224, "header.actions");
_Static_assert(offsetof(word_pal_header_t, reserved0) == 232, "header.reserved0");
_Static_assert(offsetof(word_pal_header_t, reserved1) == 240, "header.reserved1");
_Static_assert(offsetof(word_pal_header_t, reserved2) == 248, "header.reserved2");

typedef struct {
    int64_t op;
    int64_t id;
    int64_t cap;
    int64_t handle;
    int64_t a;
    int64_t b;
    int64_t off;
    int64_t len;
} word_pal_request_t;
_Static_assert(sizeof(word_pal_request_t) == 64, "request size");
_Static_assert(offsetof(word_pal_request_t, op) == 0, "request.op");
_Static_assert(offsetof(word_pal_request_t, id) == 8, "request.id");
_Static_assert(offsetof(word_pal_request_t, cap) == 16, "request.cap");
_Static_assert(offsetof(word_pal_request_t, handle) == 24, "request.handle");
_Static_assert(offsetof(word_pal_request_t, a) == 32, "request.a");
_Static_assert(offsetof(word_pal_request_t, b) == 40, "request.b");
_Static_assert(offsetof(word_pal_request_t, off) == 48, "request.off");
_Static_assert(offsetof(word_pal_request_t, len) == 56, "request.len");

typedef struct {
    int64_t kind;
    int64_t id;
    int64_t time_us;
    int64_t detail;
    int64_t a;
    int64_t b;
    int64_t c;
    int64_t d;
} word_pal_event_t;
_Static_assert(sizeof(word_pal_event_t) == 64, "event size");
_Static_assert(offsetof(word_pal_event_t, kind) == 0, "event.kind");
_Static_assert(offsetof(word_pal_event_t, id) == 8, "event.id");
_Static_assert(offsetof(word_pal_event_t, time_us) == 16, "event.time_us");
_Static_assert(offsetof(word_pal_event_t, detail) == 24, "event.detail");
_Static_assert(offsetof(word_pal_event_t, a) == 32, "event.a");
_Static_assert(offsetof(word_pal_event_t, b) == 40, "event.b");
_Static_assert(offsetof(word_pal_event_t, c) == 48, "event.c");
_Static_assert(offsetof(word_pal_event_t, d) == 56, "event.d");

typedef struct {
    int64_t op;
    int64_t x;
    int64_t y;
    int64_t w;
    int64_t h;
    int64_t rgba;
    int64_t p;
    int64_t q;
} word_pal_draw_t;
_Static_assert(sizeof(word_pal_draw_t) == 64, "draw size");
_Static_assert(offsetof(word_pal_draw_t, op) == 0, "draw.op");
_Static_assert(offsetof(word_pal_draw_t, x) == 8, "draw.x");
_Static_assert(offsetof(word_pal_draw_t, y) == 16, "draw.y");
_Static_assert(offsetof(word_pal_draw_t, w) == 24, "draw.w");
_Static_assert(offsetof(word_pal_draw_t, h) == 32, "draw.h");
_Static_assert(offsetof(word_pal_draw_t, rgba) == 40, "draw.rgba");
_Static_assert(offsetof(word_pal_draw_t, p) == 48, "draw.p");
_Static_assert(offsetof(word_pal_draw_t, q) == 56, "draw.q");

typedef struct {
    _Alignas(WORD_PAL_WORD_BYTES) word_pal_header_t header;
    word_pal_request_t requests[60];
    word_pal_event_t events[64];
    uint8_t input[4096];
    uint8_t state[4096];
    word_pal_draw_t draw[512];
    uint8_t text[8192];
    uint8_t payload[8192];
} word_pal_page_t;
_Static_assert(offsetof(word_pal_page_t, header) == 0, "page.header");
_Static_assert(offsetof(word_pal_page_t, requests) == 256, "page.requests");
_Static_assert(offsetof(word_pal_page_t, events) == 4096, "page.events");
_Static_assert(offsetof(word_pal_page_t, input) == 8192, "page.input");
_Static_assert(offsetof(word_pal_page_t, state) == 12288, "page.state");
_Static_assert(offsetof(word_pal_page_t, draw) == 16384, "page.draw");
_Static_assert(offsetof(word_pal_page_t, text) == 49152, "page.text");
_Static_assert(offsetof(word_pal_page_t, payload) == 57344, "page.payload");
_Static_assert(sizeof(word_pal_page_t) == WORD_PAL_PAGE_BYTES, "page size");
_Static_assert(_Alignof(word_pal_page_t) == WORD_PAL_WORD_BYTES, "page alignment");

int64_t word_pal_v1_step(int64_t *page);

typedef struct {
    atomic_flag busy;
    _Alignas(WORD_PAL_WORD_BYTES) int64_t words[WORD_PAL_PAGE_WORDS];
} word_pal_instance_t;

#define WORD_PAL_INSTANCE_INIT { ATOMIC_FLAG_INIT, { 0 } }

static inline int64_t word_pal_step(word_pal_instance_t *instance, void *page, size_t bytes) {
    const uintptr_t base = (uintptr_t)page;
    if (!instance || (uintptr_t)instance % _Alignof(word_pal_instance_t) ||
        (uintptr_t)instance > UINTPTR_MAX - sizeof(*instance) || !page ||
        bytes != WORD_PAL_PAGE_BYTES || base % WORD_PAL_WORD_BYTES || base > UINTPTR_MAX - bytes) {
        return WORD_PAL_STATUS_RANGE;
    }
    const uint16_t endian = 1;
    if (*(const unsigned char *)&endian != 1) {
        return WORD_PAL_STATUS_ABI;
    }
    if (page != instance->words || atomic_flag_test_and_set_explicit(&instance->busy, memory_order_acquire)) {
        return WORD_PAL_STATUS_PROTOCOL;
    }
    const int64_t status = word_pal_v1_step(instance->words);
    atomic_flag_clear_explicit(&instance->busy, memory_order_release);
    return status >= WORD_PAL_STATUS_OK && status <= WORD_PAL_STATUS_STATE
        ? status : WORD_PAL_STATUS_PROTOCOL;
}

#endif
