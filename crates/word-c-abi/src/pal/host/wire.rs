use super::{require, Policy, Request, Result, S};
use crate::pal::Region;

pub type Record = [i64; S::RECORD_WORDS as usize];

const REQUESTS: Region = S::REGIONS[1];
const EVENTS: Region = S::REGIONS[2];
const INPUT: Region = S::REGIONS[3];
const STATE: Region = S::REGIONS[4];
const DRAW: Region = S::REGIONS[5];
const TEXT: Region = S::REGIONS[6];
const PAYLOAD: Region = S::REGIONS[7];

#[derive(Clone, Copy)]
pub(super) struct Page<'a>(&'a [u8; S::PAGE_BYTES as usize]);

impl<'a> Page<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        Ok(Self(bytes.try_into().map_err(|_| S::STATUS_RANGE)?))
    }

    pub fn get(self, slot: i64) -> i64 {
        let start = (slot * S::WORD_BYTES) as usize;
        i64::from_le_bytes(
            self.0[start..start + S::WORD_BYTES as usize]
                .try_into()
                .unwrap(),
        )
    }

    fn records(self, region: Region, count: i64) -> impl Iterator<Item = Record> + 'a {
        (0..count).map(move |n| {
            let base = region.base + n * S::RECORD_WORDS;
            std::array::from_fn(|i| self.get(base + i as i64))
        })
    }

    fn bytes(self, region: Region, off: i64, len: i64, used: i64) -> Result<&'a [u8]> {
        let span = region.byte_range(off, len, used).ok_or(S::STATUS_RANGE)?;
        self.0.get(span).ok_or(S::STATUS_RANGE)
    }

    fn zero_tail(self, region: Region, used: i64) -> Result<()> {
        require((0..=region.capacity).contains(&used), S::STATUS_RANGE)?;
        require(
            self.bytes(region, used, region.capacity - used, region.capacity)?
                .iter()
                .all(|&b| b == 0),
            S::STATUS_PROTOCOL,
        )
    }

    pub fn state(self) -> Result<&'a [u8]> {
        let used = self.get(S::H_STATE_BYTES);
        self.zero_tail(STATE, used)?;
        self.bytes(STATE, 0, used, used)
    }

    pub fn events(self) -> impl Iterator<Item = Record> + 'a {
        self.records(EVENTS, self.get(S::H_EVENT_COUNT))
    }

    pub fn input(self, off: i64, len: i64) -> Result<&'a [u8]> {
        self.bytes(INPUT, off, len, self.get(S::H_INPUT_BYTES))
    }

    pub fn validate(self, schema: i64) -> Result<()> {
        let h = |slot| self.get(slot);
        require(
            h(S::H_MAGIC) == S::MAGIC
                && h(S::H_MAJOR) == S::MAJOR
                && h(S::H_MINOR) == S::MINOR
                && h(S::H_PAGE_BYTES) == S::PAGE_BYTES
                && h(S::H_DRAW_VERSION) == S::DRAW_VERSION,
            S::STATUS_ABI,
        )?;
        require(
            schema > 0 && h(S::H_STATE_SCHEMA) == schema,
            S::STATUS_STATE,
        )?;
        let phase = h(S::H_PHASE);
        require(
            h(S::H_SEQ) > 0
                && (S::PHASE_INIT..=S::PHASE_SHUTDOWN).contains(&phase)
                && (phase == S::PHASE_INIT) == (h(S::H_SEQ) == 1)
                && (0..S::GRANT_WINDOW * 2).contains(&h(S::H_GRANTS))
                && (!matches!(phase, S::PHASE_INIT | S::PHASE_RESUME) || h(S::H_DELTA_US) == 0)
                && (S::H_DRAW_COUNT..S::HEADER_WORDS).all(|i| h(i) == 0),
            S::STATUS_PROTOCOL,
        )?;
        let extent = |size, near, far| {
            (1..=S::MAX_DIMENSION).contains(&size)
                && (0..=size).contains(&near)
                && (0..=size - near).contains(&far)
        };
        require(
            h(S::H_INSTANCE) > 0
                && h(S::H_SURFACE) > 0
                && (S::PLATFORM_MAC..=S::PLATFORM_IOS).contains(&h(S::H_PLATFORM))
                && (S::MIN_SCALE..=S::MAX_SCALE).contains(&h(S::H_SCALE_Q16))
                && extent(h(S::H_WIDTH), h(S::H_INSET_LEFT), h(S::H_INSET_RIGHT))
                && extent(h(S::H_HEIGHT), h(S::H_INSET_TOP), h(S::H_INSET_BOTTOM))
                && h(S::H_NOW_US) >= 0
                && h(S::H_DELTA_US) >= 0,
            S::STATUS_RANGE,
        )?;
        self.zero_tail(EVENTS, h(S::H_EVENT_COUNT))?;
        self.zero_tail(INPUT, h(S::H_INPUT_BYTES))?;
        self.zero_tail(REQUESTS, 0)?;
        self.zero_tail(DRAW, 0)?;
        self.zero_tail(TEXT, 0)?;
        self.zero_tail(PAYLOAD, 0)?;
        self.state()?;
        for [kind, id, time, detail, a, b, c, d] in self.events() {
            require(
                id >= 0 && (0..=h(S::H_NOW_US)).contains(&time),
                S::STATUS_RANGE,
            )?;
            let mods = (0..=S::MOD_CTRL | S::MOD_SHIFT | S::MOD_ALT | S::MOD_CMD).contains(&detail);
            let surface = id == h(S::H_SURFACE) && detail == 0;
            let valid = match kind {
                S::EVENT_POINTER => {
                    (S::POINTER_MOUSE..=S::POINTER_PEN).contains(&detail)
                        && (S::POINTER_DOWN..=S::POINTER_CANCEL).contains(&c)
                        && d >= 0
                }
                S::EVENT_KEY => {
                    matches!(id, 4..=164 | 176..=221 | 224..=231)
                        && mods
                        && matches!(a, 0 | 1)
                        && matches!(b, 0 | 1)
                        && c == 0
                        && d == 0
                }
                S::EVENT_TEXT => {
                    utf8(self.input(a, b)?)?;
                    if b == 0 && a < h(S::H_INPUT_BYTES) {
                        require(self.input(a, 1)?[0] & 0xc0 != 0x80, S::STATUS_UTF8)?;
                    }
                    id == 0 && detail == 0 && c == 0 && d == 0
                }
                S::EVENT_RESIZE => {
                    surface
                        && a == h(S::H_WIDTH)
                        && b == h(S::H_HEIGHT)
                        && c == h(S::H_SCALE_Q16)
                        && d == 0
                }
                S::EVENT_TIMER => {
                    id > 0 && detail == 0 && (0..=time).contains(&a) && [b, c, d] == [0; 3]
                }
                S::EVENT_COMPLETION => {
                    self.input(c, d)?;
                    id > 0
                        && (S::SERVICE_OK..=S::SERVICE_BUSY).contains(&detail)
                        && a >= 0
                        && (0..=S::PAYLOAD_CAP).contains(&b)
                }
                S::EVENT_FOCUS => surface && matches!(a, 0 | 1) && [b, c, d] == [0; 3],
                S::EVENT_CLOSE => surface && [a, b, c, d] == [0; 4],
                S::EVENT_SCROLL => mods,
                _ => false,
            };
            require(valid, S::STATUS_PROTOCOL)?;
        }
        Ok(())
    }

    pub fn output(self, before: Self, policy: &Policy) -> Result<Vec<Request>> {
        require(
            (0..S::H_DRAW_COUNT)
                .filter(|&i| i != S::H_STATE_BYTES)
                .all(|i| self.get(i) == before.get(i))
                && (S::H_RESERVED0..S::HEADER_WORDS).all(|i| self.get(i) == 0)
                && (S::EVENT_BASE..S::STATE_BASE).all(|i| self.get(i) == before.get(i)),
            S::STATUS_PROTOCOL,
        )?;
        let actions = self.get(S::H_ACTIONS);
        let grants = self.get(S::H_GRANTS) & policy.grants;
        require(
            actions & !(S::ACTION_REDRAW | S::ACTION_CLOSE) == 0
                && (actions & S::ACTION_CLOSE == 0 || grants & S::GRANT_WINDOW != 0),
            S::STATUS_PROTOCOL,
        )?;
        for (region, slot) in [
            (REQUESTS, S::H_REQUEST_COUNT),
            (DRAW, S::H_DRAW_COUNT),
            (TEXT, S::H_TEXT_BYTES),
            (PAYLOAD, S::H_REQUEST_BYTES),
            (STATE, S::H_STATE_BYTES),
        ] {
            let count = self.get(slot);
            require(count <= region.capacity, S::STATUS_CAPACITY)?;
            self.zero_tail(region, count)?;
        }
        self.validate_draws(policy, grants)?;
        let count = self.get(S::H_REQUEST_COUNT);
        require(
            count == 0 || self.get(S::H_PHASE) != S::PHASE_SHUTDOWN,
            S::STATUS_PROTOCOL,
        )?;
        self.records(REQUESTS, count)
            .map(|r| self.request(r))
            .collect()
    }

    fn validate_draws(self, policy: &Policy, grants: i64) -> Result<()> {
        let used = self.get(S::H_TEXT_BYTES);
        utf8(self.bytes(TEXT, 0, used, used)?)?;
        let mut depth = 0;
        for [op, x, y, w, h, rgba, p, q] in self.records(DRAW, self.get(S::H_DRAW_COUNT)) {
            require(
                [x, y]
                    .iter()
                    .all(|v| (-S::MAX_COORD..=S::MAX_COORD).contains(v))
                    && [w, h].iter().all(|v| (0..=S::MAX_COORD).contains(v))
                    && u32::try_from(rgba).is_ok(),
                S::STATUS_RANGE,
            )?;
            match op {
                S::DRAW_RECT => require(p == 0 && q == 0, S::STATUS_PROTOCOL)?,
                S::DRAW_ROUNDED_RECT => {
                    require((0..=w.min(h) / 2).contains(&p), S::STATUS_RANGE)?;
                    require(q == 0, S::STATUS_PROTOCOL)?;
                }
                S::DRAW_TEXT_RUN => {
                    let (font, len, off) = (q >> 48, (q >> 32) & 0xffff, q & 0xffff_ffff);
                    require(
                        (1..=S::MAX_FONT_SIZE).contains(&p) && len > 0 && font > 0,
                        S::STATUS_RANGE,
                    )?;
                    require(policy.fonts.contains(&font), S::STATUS_PROTOCOL)?;
                    let line = utf8(self.bytes(TEXT, off, len, used)?)?;
                    require(!line.contains(['\n', '\r']), S::STATUS_PROTOCOL)?;
                }
                S::DRAW_CLIP_PUSH => {
                    require([rgba, p, q] == [0; 3], S::STATUS_PROTOCOL)?;
                    require(depth < S::MAX_CLIPS, S::STATUS_CAPACITY)?;
                    depth += 1;
                }
                S::DRAW_CLIP_POP => {
                    require(
                        depth > 0 && [x, y, w, h, rgba, p, q] == [0; 7],
                        S::STATUS_PROTOCOL,
                    )?;
                    depth -= 1;
                }
                S::DRAW_IMAGE => require(
                    grants & S::GRANT_IMAGE != 0
                        && p > 0
                        && policy.images.contains(&p)
                        && rgba == i64::from(u32::MAX)
                        && q == 0,
                    S::STATUS_PROTOCOL,
                )?,
                _ => return Err(S::STATUS_PROTOCOL),
            }
        }
        require(depth == 0, S::STATUS_PROTOCOL)
    }

    fn request(self, [op, id, cap, handle, a, b, off, len]: Record) -> Result<Request> {
        require(
            id > 0 && cap >= 0 && handle >= 0 && b == 0,
            S::STATUS_PROTOCOL,
        )?;
        let payload = self.bytes(PAYLOAD, off, len, self.get(S::H_REQUEST_BYTES))?;
        let empty = off == 0 && len == 0;
        let resource = cap > 0 && handle > 0;
        let valid = match op {
            S::OP_ARM | S::OP_CANCEL => {
                cap == 0
                    && handle == 0
                    && empty
                    && if op == S::OP_ARM {
                        a >= 0
                    } else {
                        a > 0 && a < id
                    }
            }
            S::OP_SET_TITLE => {
                utf8(payload)?;
                cap == 0 && handle == self.get(S::H_SURFACE) && a == 0
            }
            S::OP_OPEN_READ | S::OP_OPEN_WRITE => {
                let path = utf8(payload)?;
                require(
                    !path.contains(['\0', '\\', ':'])
                        && path.split('/').all(|s| !matches!(s, "" | "." | "..")),
                    S::STATUS_PROTOCOL,
                )?;
                cap > 0 && handle == 0 && a == 0
            }
            S::OP_READ | S::OP_RECEIVE => {
                require((1..=S::INPUT_CAP).contains(&a), S::STATUS_RANGE)?;
                resource && empty
            }
            S::OP_WRITE | S::OP_SEND => resource && a == 0,
            S::OP_CONNECT | S::OP_CLIPBOARD_READ => cap > 0 && handle == 0 && a == 0 && empty,
            S::OP_CLIPBOARD_WRITE => {
                utf8(payload)?;
                cap > 0 && handle == 0 && a == 0
            }
            S::OP_CLOSE => resource && a == 0 && empty,
            _ => false,
        };
        require(valid, S::STATUS_PROTOCOL)?;
        Ok(Request {
            op,
            id,
            cap,
            handle,
            argument: a,
            payload: payload.to_vec(),
        })
    }
}

pub(super) fn utf8(bytes: &[u8]) -> Result<&str> {
    std::str::from_utf8(bytes).map_err(|_| S::STATUS_UTF8)
}
