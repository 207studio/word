export const PAL = Object.freeze({
  MAGIC: 827084887,
  MAJOR: 1,
  MINOR: 0,
  DRAW_VERSION: 2,
  PAGE_BYTES: 65536,
  WORD_BYTES: 8,
  PAGE_WORDS: 8192,
  RECORD_WORDS: 8,
  RECORD_BYTES: 64,
  HEADER_BASE: 0,
  REQUEST_BASE: 32,
  EVENT_BASE: 512,
  INPUT_BASE: 1024,
  STATE_BASE: 1536,
  DRAW_BASE: 2048,
  TEXT_BASE: 6144,
  PAYLOAD_BASE: 7168,
  REQUEST_CAP: 60,
  EVENT_CAP: 64,
  INPUT_CAP: 4096,
  STATE_CAP: 4096,
  DRAW_CAP: 512,
  TEXT_CAP: 8192,
  PAYLOAD_CAP: 8192,
  HEADER_WORDS: 32,
  PLATFORM_MAC: 1,
  PLATFORM_WINDOWS: 2,
  PLATFORM_LINUX: 3,
  PLATFORM_WEB: 4,
  PLATFORM_ANDROID: 5,
  PLATFORM_IOS: 6,
  POINTER_MOUSE: 1,
  POINTER_TOUCH: 2,
  POINTER_PEN: 3,
  POINTER_DOWN: 1,
  POINTER_MOVE: 2,
  POINTER_UP: 3,
  POINTER_CANCEL: 4,
  MOD_CTRL: 1,
  MOD_SHIFT: 2,
  MOD_ALT: 4,
  MOD_CMD: 8,
  MAX_CLIPS: 32,
  MAX_COORD: 1000000,
  MAX_DIMENSION: 16384,
  MIN_SCALE: 16384,
  MAX_SCALE: 524288,
  MAX_FONT_SLOT: 32767,
  MAX_FONT_SIZE: 512,
  GRANT_TIMER: 1,
  GRANT_READ: 2,
  GRANT_WRITE: 4,
  GRANT_NET: 8,
  GRANT_CLIPBOARD: 16,
  GRANT_IMAGE: 32,
  GRANT_WINDOW: 64,
  ACTION_REDRAW: 1,
  ACTION_CLOSE: 2,
  STATUS_OK: 0,
  STATUS_ABI: 1,
  STATUS_RANGE: 2,
  STATUS_UTF8: 3,
  STATUS_PROTOCOL: 4,
  STATUS_CAPACITY: 5,
  STATUS_STATE: 6,
  PHASE_INIT: 0,
  PHASE_FRAME: 1,
  PHASE_SUSPEND: 2,
  PHASE_RESUME: 3,
  PHASE_SHUTDOWN: 4,
  EVENT_POINTER: 1,
  EVENT_KEY: 2,
  EVENT_TEXT: 3,
  EVENT_RESIZE: 4,
  EVENT_TIMER: 5,
  EVENT_COMPLETION: 6,
  EVENT_FOCUS: 7,
  EVENT_CLOSE: 8,
  EVENT_SCROLL: 9,
  OP_ARM: 1,
  OP_CANCEL: 2,
  OP_SET_TITLE: 3,
  OP_OPEN_READ: 10,
  OP_OPEN_WRITE: 11,
  OP_READ: 12,
  OP_WRITE: 13,
  OP_CONNECT: 20,
  OP_RECEIVE: 21,
  OP_SEND: 22,
  OP_CLOSE: 30,
  OP_CLIPBOARD_READ: 40,
  OP_CLIPBOARD_WRITE: 41,
  SERVICE_OK: 0,
  SERVICE_DENIED: 1,
  SERVICE_UNSUPPORTED: 2,
  SERVICE_BAD_HANDLE: 3,
  SERVICE_INVALID: 4,
  SERVICE_IO: 5,
  SERVICE_CANCELLED: 6,
  SERVICE_EOF: 7,
  SERVICE_TOO_LARGE: 8,
  SERVICE_BUSY: 9,
  DRAW_RECT: 1,
  DRAW_ROUNDED_RECT: 2,
  DRAW_TEXT_RUN: 3,
  DRAW_CLIP_PUSH: 4,
  DRAW_CLIP_POP: 5,
  DRAW_IMAGE: 6,
  H_MAGIC: 0,
  H_MAJOR: 1,
  H_MINOR: 2,
  H_PAGE_BYTES: 3,
  H_SEQ: 4,
  H_PHASE: 5,
  H_INSTANCE: 6,
  H_SURFACE: 7,
  H_PLATFORM: 8,
  H_GRANTS: 9,
  H_WIDTH: 10,
  H_HEIGHT: 11,
  H_SCALE_Q16: 12,
  H_INSET_TOP: 13,
  H_INSET_RIGHT: 14,
  H_INSET_BOTTOM: 15,
  H_INSET_LEFT: 16,
  H_NOW_US: 17,
  H_DELTA_US: 18,
  H_EVENT_COUNT: 19,
  H_INPUT_BYTES: 20,
  H_STATE_BYTES: 21,
  H_STATE_SCHEMA: 22,
  H_DRAW_VERSION: 23,
  H_DRAW_COUNT: 24,
  H_TEXT_BYTES: 25,
  H_REQUEST_COUNT: 26,
  H_REQUEST_BYTES: 27,
  H_ACTIONS: 28,
  H_RESERVED0: 29,
  H_RESERVED1: 30,
  H_RESERVED2: 31,
  R_OP: 0,
  R_ID: 1,
  R_CAP: 2,
  R_HANDLE: 3,
  R_A: 4,
  R_B: 5,
  R_OFF: 6,
  R_LEN: 7,
  E_KIND: 0,
  E_ID: 1,
  E_TIME_US: 2,
  E_DETAIL: 3,
  E_A: 4,
  E_B: 5,
  E_C: 6,
  E_D: 7,
  D_OP: 0,
  D_X: 1,
  D_Y: 2,
  D_W: 3,
  D_H: 4,
  D_RGBA: 5,
  D_P: 6,
  D_Q: 7,
});

const active = new WeakSet();
const owners = new WeakMap();

function checkedView(memory, address) {
  if (!(memory instanceof WebAssembly.Memory) || !(address instanceof WebAssembly.Global)) {
    throw new TypeError("missing PAL memory or page global");
  }
  const base = address.value;
  const buffer = memory.buffer;
  if (!Number.isSafeInteger(base) || base <= 0 || base % PAL.WORD_BYTES !== 0 ||
      base > buffer.byteLength - PAL.PAGE_BYTES) {
    throw new RangeError("invalid PAL page");
  }
  return new DataView(buffer, base, PAL.PAGE_BYTES);
}

export function view(exports) {
  const memory = exports.memory;
  if (active.has(memory)) throw new Error("PAL reentry");
  const page = checkedView(memory, exports.word_pal_page_base);
  owners.set(page, memory);
  return page;
}

function offset(page, index) {
  const memory = owners.get(page);
  if (active.has(memory)) throw new Error("PAL reentry");
  if (!memory || page.buffer !== memory.buffer || !Number.isSafeInteger(index) ||
      index < 0 || index >= PAL.PAGE_WORDS) {
    throw new RangeError("invalid PAL word");
  }
  return index * PAL.WORD_BYTES;
}

export function get(page, index) {
  return page.getBigInt64(offset(page, index), true);
}

export function set(page, index, value) {
  if (typeof value !== "bigint") throw new TypeError("expected bigint");
  if (BigInt.asIntN(64, value) !== value) throw new RangeError("expected i64");
  page.setBigInt64(offset(page, index), value, true);
}

export function step(exports) {
  const memory = exports.memory;
  if (active.has(memory)) throw new Error("PAL reentry");
  active.add(memory);
  try {
    const address = exports.word_pal_page_base;
    const base = checkedView(memory, address).byteOffset;
    const result = exports.word_pal_v1_step(base);
    if (checkedView(memory, address).byteOffset !== base || typeof result !== "bigint" ||
        result < BigInt(PAL.STATUS_OK) || result > BigInt(PAL.STATUS_STATE)) {
      throw new TypeError("invalid PAL export");
    }
    return result;
  } finally {
    active.delete(memory);
  }
}
