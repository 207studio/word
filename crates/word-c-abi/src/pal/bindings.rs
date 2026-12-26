use super::PalSchemaV1;

impl PalSchemaV1 {
    pub fn word_constants() -> String {
        Self::CONSTANTS
            .iter()
            .map(|(name, value)| format!("pub const PAL_{name}: i64 = {value};\n"))
            .collect()
    }

    pub fn javascript() -> String {
        let mut source = String::from("export const PAL = Object.freeze({\n");
        for (name, value) in Self::CONSTANTS {
            source.push_str(&format!("  {name}: {value},\n"));
        }
        source.push_str(
            r#"});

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
  const page = checkedView(memory, exports.@PAGE_GLOBAL@);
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
    const address = exports.@PAGE_GLOBAL@;
    const base = checkedView(memory, address).byteOffset;
    const result = exports.@ENTRY@(base);
    if (checkedView(memory, address).byteOffset !== base || typeof result !== "bigint" ||
        result < BigInt(PAL.STATUS_OK) || result > BigInt(PAL.STATUS_STATE)) {
      throw new TypeError("invalid PAL export");
    }
    return result;
  } finally {
    active.delete(memory);
  }
}
"#,
        );
        source
            .replace("@PAGE_GLOBAL@", Self::PAGE_GLOBAL)
            .replace("@ENTRY@", Self::ENTRY)
    }

    pub fn golden_manifest() -> String {
        let constants = Self::CONSTANTS
            .iter()
            .map(|(name, value)| format!("    \"{name}\": {value}"))
            .collect::<Vec<_>>()
            .join(",\n");
        let regions = Self::REGIONS
            .iter()
            .map(|region| {
                let fields = region
                    .fields()
                    .map(|(name, offset)| format!("\"{name}\": {offset}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    r#"    "{}": {{"offset": {}, "capacity": {}, "stride": {}, "fields": {{{fields}}}}}"#,
                    region.name, region.byte_offset(), region.capacity, region.stride
                )
            })
            .collect::<Vec<_>>()
            .join(",\n");
        let input = [
            Self::MAGIC,
            Self::MAJOR,
            Self::MINOR,
            Self::PAGE_BYTES,
            42,
            Self::PHASE_FRAME,
            7,
            11,
            Self::PLATFORM_WEB,
            Self::GRANT_TIMER,
            320,
            240,
            65536,
            0,
            0,
            0,
            0,
            1000,
            1000,
            1,
            0,
            8,
            1,
            Self::DRAW_VERSION,
        ];
        let event = [
            Self::EVENT_POINTER,
            5,
            900,
            Self::POINTER_MOUSE,
            24,
            30,
            Self::POINTER_DOWN,
            1,
        ];
        let text = "A한";
        let text_len = text.len() as i64;
        let draw = [
            [Self::DRAW_CLIP_PUSH, 0, 0, 320, 240, 0, 0, 0],
            [Self::DRAW_RECT, 0, 0, 320, 240, 0x102030ff, 0, 0],
            [
                Self::DRAW_ROUNDED_RECT,
                event[Self::E_A as usize],
                event[Self::E_B as usize],
                80,
                40,
                0x306090ff,
                8,
                0,
            ],
            [
                Self::DRAW_TEXT_RUN,
                28,
                36,
                72,
                24,
                0xffffffff,
                16,
                (1 << 48) | (text_len << 32),
            ],
            [Self::DRAW_CLIP_POP, 0, 0, 0, 0, 0, 0, 0],
        ];
        let records = draw
            .iter()
            .enumerate()
            .map(|(i, row)| {
                format!(
                    "    \"{}\": {row:?}",
                    Self::DRAW_BASE + i as i64 * Self::RECORD_WORDS
                )
            })
            .collect::<Vec<_>>()
            .join(",\n");
        format!(
            r#"{{
  "page_bytes": {},
  "byte_order": "little",
  "constants": {{
{constants}
  }},
  "regions": {{
{regions}
  }},
  "input_words": {{
    "{}": {input:?},
    "{}": {event:?},
    "{}": [9007199254740993]
  }},
  "output_words": {{
    "{}": [{}, {text_len}, 1, 0],
    "{}": [{}, 7, 0, 0, 2000, 0, 0, 0],
{records}
  }},
  "text": "{text}",
  "input_sha256": "00f8cb80f2100fcb8b79d96214f010f5a2a517b47afb2082b38d9daee6f15729",
  "output_sha256": "c76829d2488dfdff2720c0c8711b7b6b7f040e4d97f7a430fe645ded3cff2a4f"
}}
"#,
            Self::PAGE_BYTES,
            Self::HEADER_BASE,
            Self::EVENT_BASE,
            Self::STATE_BASE,
            Self::H_DRAW_COUNT,
            draw.len(),
            Self::REQUEST_BASE,
            Self::OP_ARM
        )
    }
}

#[cfg(test)]
mod tests {
    use super::PalSchemaV1;
    use std::process::Command;

    #[test]
    fn adapter_invalidates_stale_views_and_releases_the_guard_on_traps() {
        let mut source = PalSchemaV1::javascript();
        source.push_str(
            r#"
import assert from "node:assert/strict";
const memory = new WebAssembly.Memory({initial: 2});
const app = {memory, word_pal_page_base: new WebAssembly.Global({value: "i32"}, 65536)};
const page = view(app);
assert.throws(() => get(new DataView(memory.buffer, 0, 65536), 0));
assert.throws(() => set(page, 0, 1));
assert.throws(() => set(page, 0, 1n << 63n));
assert.throws(() => set(page, 0, -(1n << 63n) - 1n));
set(page, 8191, -(1n << 63n));
app.word_pal_v1_step = () => {
  assert.throws(() => get(page, 0), /reentry/);
  assert.throws(() => set(page, 0, 0n), /reentry/);
  assert.throws(() => view(app), /reentry/);
  assert.throws(() => step({...app}), /reentry/);
  memory.grow(1);
  throw new WebAssembly.RuntimeError("trap");
};
assert.throws(() => step(app), WebAssembly.RuntimeError);
assert.throws(() => get(page, 8191));
app.word_pal_v1_step = () => 0n;
assert.equal(step(app), 0n);
assert.equal(get(view(app), 8191), -(1n << 63n));
"#,
        );
        let output = Command::new("node")
            .args(["--input-type=module", "-e", &source])
            .output()
            .expect("run Node");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}
