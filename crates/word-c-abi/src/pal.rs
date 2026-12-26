mod bindings;
pub mod host;

pub struct PalSchemaV1;

macro_rules! define_schema {
    ($($name:ident = $value:expr,)+) => {
        impl PalSchemaV1 {
            $(pub const $name: i64 = $value;)+
            pub const CONSTANTS: &'static [(&'static str, i64)] = &[
                $((stringify!($name), Self::$name),)+
            ];
        }
    };
}

define_schema! {
    MAGIC = 0x314c5057,
    MAJOR = 1,
    MINOR = 0,
    DRAW_VERSION = 2,
    PAGE_BYTES = 65536,
    WORD_BYTES = 8,
    PAGE_WORDS = Self::PAGE_BYTES / Self::WORD_BYTES,
    RECORD_WORDS = 8,
    RECORD_BYTES = Self::RECORD_WORDS * Self::WORD_BYTES,
    HEADER_BASE = 0,
    REQUEST_BASE = 32,
    EVENT_BASE = 512,
    INPUT_BASE = 1024,
    STATE_BASE = 1536,
    DRAW_BASE = 2048,
    TEXT_BASE = 6144,
    PAYLOAD_BASE = 7168,
    REQUEST_CAP = (Self::EVENT_BASE - Self::REQUEST_BASE) / Self::RECORD_WORDS,
    EVENT_CAP = (Self::INPUT_BASE - Self::EVENT_BASE) / Self::RECORD_WORDS,
    INPUT_CAP = (Self::STATE_BASE - Self::INPUT_BASE) * Self::WORD_BYTES,
    STATE_CAP = (Self::DRAW_BASE - Self::STATE_BASE) * Self::WORD_BYTES,
    DRAW_CAP = (Self::TEXT_BASE - Self::DRAW_BASE) / Self::RECORD_WORDS,
    TEXT_CAP = (Self::PAYLOAD_BASE - Self::TEXT_BASE) * Self::WORD_BYTES,
    PAYLOAD_CAP = (Self::PAGE_WORDS - Self::PAYLOAD_BASE) * Self::WORD_BYTES,
    HEADER_WORDS = Self::REQUEST_BASE - Self::HEADER_BASE,
    PLATFORM_MAC = 1,
    PLATFORM_WINDOWS = 2,
    PLATFORM_LINUX = 3,
    PLATFORM_WEB = 4,
    PLATFORM_ANDROID = 5,
    PLATFORM_IOS = 6,
    POINTER_MOUSE = 1,
    POINTER_TOUCH = 2,
    POINTER_PEN = 3,
    POINTER_DOWN = 1,
    POINTER_MOVE = 2,
    POINTER_UP = 3,
    POINTER_CANCEL = 4,
    MOD_CTRL = 1,
    MOD_SHIFT = 2,
    MOD_ALT = 4,
    MOD_CMD = 8,
    MAX_CLIPS = 32,
    MAX_COORD = 1000000,
    MAX_DIMENSION = 16384,
    MIN_SCALE = 16384,
    MAX_SCALE = 524288,
    MAX_FONT_SLOT = 32767,
    MAX_FONT_SIZE = 512,
    GRANT_TIMER = 1,
    GRANT_READ = 2,
    GRANT_WRITE = 4,
    GRANT_NET = 8,
    GRANT_CLIPBOARD = 16,
    GRANT_IMAGE = 32,
    GRANT_WINDOW = 64,
    ACTION_REDRAW = 1,
    ACTION_CLOSE = 2,
    STATUS_OK = 0,
    STATUS_ABI = 1,
    STATUS_RANGE = 2,
    STATUS_UTF8 = 3,
    STATUS_PROTOCOL = 4,
    STATUS_CAPACITY = 5,
    STATUS_STATE = 6,
    PHASE_INIT = 0,
    PHASE_FRAME = 1,
    PHASE_SUSPEND = 2,
    PHASE_RESUME = 3,
    PHASE_SHUTDOWN = 4,
    EVENT_POINTER = 1,
    EVENT_KEY = 2,
    EVENT_TEXT = 3,
    EVENT_RESIZE = 4,
    EVENT_TIMER = 5,
    EVENT_COMPLETION = 6,
    EVENT_FOCUS = 7,
    EVENT_CLOSE = 8,
    EVENT_SCROLL = 9,
    OP_ARM = 1,
    OP_CANCEL = 2,
    OP_SET_TITLE = 3,
    OP_OPEN_READ = 10,
    OP_OPEN_WRITE = 11,
    OP_READ = 12,
    OP_WRITE = 13,
    OP_CONNECT = 20,
    OP_RECEIVE = 21,
    OP_SEND = 22,
    OP_CLOSE = 30,
    OP_CLIPBOARD_READ = 40,
    OP_CLIPBOARD_WRITE = 41,
    SERVICE_OK = 0,
    SERVICE_DENIED = 1,
    SERVICE_UNSUPPORTED = 2,
    SERVICE_BAD_HANDLE = 3,
    SERVICE_INVALID = 4,
    SERVICE_IO = 5,
    SERVICE_CANCELLED = 6,
    SERVICE_EOF = 7,
    SERVICE_TOO_LARGE = 8,
    SERVICE_BUSY = 9,
    DRAW_RECT = 1,
    DRAW_ROUNDED_RECT = 2,
    DRAW_TEXT_RUN = 3,
    DRAW_CLIP_PUSH = 4,
    DRAW_CLIP_POP = 5,
    DRAW_IMAGE = 6,
    H_MAGIC = 0,
    H_MAJOR = 1,
    H_MINOR = 2,
    H_PAGE_BYTES = 3,
    H_SEQ = 4,
    H_PHASE = 5,
    H_INSTANCE = 6,
    H_SURFACE = 7,
    H_PLATFORM = 8,
    H_GRANTS = 9,
    H_WIDTH = 10,
    H_HEIGHT = 11,
    H_SCALE_Q16 = 12,
    H_INSET_TOP = 13,
    H_INSET_RIGHT = 14,
    H_INSET_BOTTOM = 15,
    H_INSET_LEFT = 16,
    H_NOW_US = 17,
    H_DELTA_US = 18,
    H_EVENT_COUNT = 19,
    H_INPUT_BYTES = 20,
    H_STATE_BYTES = 21,
    H_STATE_SCHEMA = 22,
    H_DRAW_VERSION = 23,
    H_DRAW_COUNT = 24,
    H_TEXT_BYTES = 25,
    H_REQUEST_COUNT = 26,
    H_REQUEST_BYTES = 27,
    H_ACTIONS = 28,
    H_RESERVED0 = 29,
    H_RESERVED1 = 30,
    H_RESERVED2 = 31,
    R_OP = 0,
    R_ID = 1,
    R_CAP = 2,
    R_HANDLE = 3,
    R_A = 4,
    R_B = 5,
    R_OFF = 6,
    R_LEN = 7,
    E_KIND = 0,
    E_ID = 1,
    E_TIME_US = 2,
    E_DETAIL = 3,
    E_A = 4,
    E_B = 5,
    E_C = 6,
    E_D = 7,
    D_OP = 0,
    D_X = 1,
    D_Y = 2,
    D_W = 3,
    D_H = 4,
    D_RGBA = 5,
    D_P = 6,
    D_Q = 7,
}

#[derive(Clone, Copy)]
pub struct Region {
    pub name: &'static str,
    pub base: i64,
    pub capacity: i64,
    pub stride: i64,
    record: Option<(&'static str, &'static str)>,
}

impl Region {
    const fn records(
        name: &'static str,
        base: i64,
        capacity: i64,
        record: &'static str,
        prefix: &'static str,
    ) -> Self {
        Self {
            name,
            base,
            capacity,
            stride: PalSchemaV1::RECORD_BYTES,
            record: Some((record, prefix)),
        }
    }

    const fn pool(name: &'static str, base: i64, capacity: i64) -> Self {
        Self {
            name,
            base,
            capacity,
            stride: 1,
            record: None,
        }
    }

    pub fn byte_offset(self) -> i64 {
        self.base * PalSchemaV1::WORD_BYTES
    }

    pub fn byte_range(self, offset: i64, len: i64, used: i64) -> Option<std::ops::Range<usize>> {
        if !(0..=self.capacity).contains(&used)
            || !(0..=used).contains(&offset)
            || !(0..=used - offset).contains(&len)
        {
            return None;
        }
        let start = self.byte_offset() + offset * self.stride;
        Some(start as usize..(start + len * self.stride) as usize)
    }

    pub(crate) fn record_name(self) -> Option<&'static str> {
        self.record.map(|(name, _)| name)
    }

    pub(crate) fn fields(self) -> impl Iterator<Item = (String, i64)> {
        PalSchemaV1::CONSTANTS
            .iter()
            .filter_map(move |(name, slot)| {
                let field = name.strip_prefix(self.record?.1)?;
                Some((field.to_ascii_lowercase(), slot * PalSchemaV1::WORD_BYTES))
            })
    }
}

impl PalSchemaV1 {
    pub const ENTRY: &'static str = "word_pal_v1_step";
    pub const PAGE_GLOBAL: &'static str = "word_pal_page_base";
    pub const REGIONS: [Region; 8] = [
        Region {
            name: "header",
            base: Self::HEADER_BASE,
            capacity: 1,
            stride: Self::HEADER_WORDS * Self::WORD_BYTES,
            record: Some(("header", "H_")),
        },
        Region::records(
            "requests",
            Self::REQUEST_BASE,
            Self::REQUEST_CAP,
            "request",
            "R_",
        ),
        Region::records("events", Self::EVENT_BASE, Self::EVENT_CAP, "event", "E_"),
        Region::pool("input", Self::INPUT_BASE, Self::INPUT_CAP),
        Region::pool("state", Self::STATE_BASE, Self::STATE_CAP),
        Region::records("draw", Self::DRAW_BASE, Self::DRAW_CAP, "draw", "D_"),
        Region::pool("text", Self::TEXT_BASE, Self::TEXT_CAP),
        Region::pool("payload", Self::PAYLOAD_BASE, Self::PAYLOAD_CAP),
    ];
}

#[cfg(test)]
mod tests {
    use super::PalSchemaV1 as Pal;

    #[test]
    fn regions_and_fields_partition_the_wire_page() {
        let mut cursor = 0;
        for region in Pal::REGIONS {
            let span = region
                .byte_range(0, region.capacity, region.capacity)
                .unwrap();
            assert_eq!(span.start, cursor, "{}", region.name);
            assert_eq!(span.len(), (region.capacity * region.stride) as usize);
            cursor = span.end;
            if region.record_name().is_some() {
                let offsets: Vec<_> = region.fields().map(|(_, offset)| offset).collect();
                let expected: Vec<_> = (0..region.stride)
                    .step_by(Pal::WORD_BYTES as usize)
                    .collect();
                assert_eq!(offsets, expected, "{}", region.name);
            }
        }
        assert_eq!(cursor, 65536);
    }

    #[test]
    fn ranges_reject_overflow_and_unused_capacity() {
        for region in Pal::REGIONS {
            let cap = region.capacity;
            let end = (region.byte_offset() + cap * region.stride) as usize;
            assert_eq!(region.byte_range(cap, 0, cap), Some(end..end));
            for (off, len, used) in [
                (-1, 0, cap),
                (0, -1, cap),
                (0, 0, -1),
                (0, 0, cap + 1),
                (cap, 1, cap),
                (cap, 0, cap - 1),
                (0, cap, cap - 1),
                (i64::MAX, 1, cap),
                (1, i64::MAX, cap),
                (0, 1, i64::MAX),
            ] {
                assert_eq!(region.byte_range(off, len, used), None);
            }
        }
    }
}
