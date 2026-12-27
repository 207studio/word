use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use word_codegen::pal::host::{Host, Policy};
use word_hash::sha256_hex;

const APP: &str = "examples/pal-dashboard";
const PAGE: usize = 65536;
const INPUT: &str = "00f8cb80f2100fcb8b79d96214f010f5a2a517b47afb2082b38d9daee6f15729";
const OUTPUT: &str = "c76829d2488dfdff2720c0c8711b7b6b7f040e4d97f7a430fe645ded3cff2a4f";

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap()
}

struct Suite {
    dir: PathBuf,
    compiler: PathBuf,
}

impl Suite {
    fn new(label: &str) -> Self {
        let dir = env::temp_dir().join(format!("word-pal-{label}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let compiler = env::var_os("WORD3_PAL_COMPILER")
            .map_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_wordc")), PathBuf::from);
        if env::var_os("WORD3_PAL_COMPILER").is_some() {
            println!("pal-compiler {}", sha256_hex(&fs::read(&compiler).unwrap()));
        }
        Self { dir, compiler }
    }

    fn wordc(&self, action: &str, workspace: &Path, target: &str) -> Command {
        let mut cmd = Command::new(&self.compiler);
        cmd.current_dir(root())
            .env_remove("WORD_STD")
            .env("WORD_PAL", root().join("std/word-pal"))
            .env("WORD_UI", root().join("std/word-ui"))
            .env("WORD_CACHE_DIR", self.dir.join("cache"))
            .args(["ws", action])
            .arg(workspace)
            .arg(format!("--target={target}"))
            .arg("--format=agent");
        cmd
    }

    fn clang(&self) -> Command {
        let mut cmd = Command::new("clang");
        cmd.current_dir(&self.dir)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-I."])
            .arg("-I")
            .arg(root().join("std/word-pal/bindings"))
            .arg(root().join("bench/word3/abi/pal.c"))
            .args(["-o", "host"]);
        cmd
    }

    fn run(&self, cases: &[Case]) -> Vec<u8> {
        let pages = self.dir.join("pages");
        let bytes: Vec<u8> = cases.iter().flat_map(|c| c.input.iter().copied()).collect();
        fs::write(&pages, bytes).unwrap();
        let mut reference: Option<Vec<u8>> = None;
        for release in [false, true] {
            for (target, name) in [("wasm32", "dashboard.wasm"), ("macos-arm64", "dashboard.o")] {
                if target == "macos-arm64"
                    && !cfg!(all(target_os = "macos", target_arch = "aarch64"))
                {
                    continue;
                }
                let artifact = self.dir.join(name);
                let mut cmd = self.wordc("build", Path::new(APP), target);
                cmd.args(["--crate=pal-dashboard", "--no-cache", "--jobs=1", "-o"])
                    .arg(&artifact);
                if release {
                    cmd.arg("--release");
                }
                if target != "wasm32" {
                    cmd.arg("--linker=none");
                }
                let report = agent(&mut cmd, 0);
                check_grants(&report, 1);
                let digest = sha256_hex(&fs::read(&artifact).unwrap());
                assert!(
                    report.contains(&digest) && report.contains(&format!("\"release\": {release}")),
                    "{report}"
                );
                let result = if target == "wasm32" {
                    checked(node().arg(&artifact).arg(&pages), 0)
                } else {
                    let header = fs::read_to_string(self.dir.join("dashboard.h")).unwrap();
                    assert!(header.contains("word_pal_v1_step"), "{header}");
                    checked(self.clang().arg(&artifact), 0);
                    checked(Command::new(self.dir.join("host")).arg(&pages), 0)
                };
                assert_eq!(result.len(), cases.len() * (8 + PAGE));
                for (case, record) in cases.iter().zip(result.as_chunks::<{ 8 + PAGE }>().0) {
                    case.check(record);
                }
                let hash = sha256_hex(&result);
                if let Some(previous) = &reference {
                    assert!(previous == &result, "{target} release={release} parity");
                } else {
                    reference = Some(result);
                }
                println!("pal-run {target} {release} {} {digest} {hash}", cases.len());
            }
        }
        reference.unwrap()
    }
}

impl Drop for Suite {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn checked(cmd: &mut Command, exit: i32) -> Vec<u8> {
    let out = cmd
        .output()
        .unwrap_or_else(|error| panic!("{cmd:?}: {error}"));
    if env::var_os("WORD3_PAL_COMPILER").is_some() {
        println!("pal-command {cmd:?} {}", out.status);
        if !out.stderr.is_empty() {
            println!("pal-stderr {}", String::from_utf8_lossy(&out.stderr));
        }
    }
    assert_eq!(
        out.status.code(),
        Some(exit),
        "{cmd:?}\n{}\n{}",
        String::from_utf8_lossy(&out.stdout[..out.stdout.len().min(8192)]),
        String::from_utf8_lossy(&out.stderr)
    );
    out.stdout
}

fn agent(cmd: &mut Command, exit: i32) -> String {
    let report = String::from_utf8(checked(cmd, exit)).unwrap();
    if env::var_os("WORD3_PAL_COMPILER").is_some() {
        println!("pal-agent {report}");
    }
    assert!(
        report.contains(&format!("\"ok\": {}", exit == 0)),
        "{cmd:?}: {report}"
    );
    report
}

fn node() -> Command {
    let mut cmd = Command::new("node");
    cmd.arg(root().join("bench/word3/abi/pal.mjs"));
    cmd
}

fn vector() -> (Vec<u8>, Vec<u8>) {
    let mut input = checked(node().arg("vector"), 0);
    assert_eq!(input.len(), PAGE * 2);
    let output = input.split_off(PAGE);
    assert_eq!(sha256_hex(&input), INPUT);
    assert_eq!(sha256_hex(&output), OUTPUT);
    (input, output)
}

fn put(page: &mut [u8], slot: usize, words: &[i64]) {
    let (slots, _) = page.as_chunks_mut::<8>();
    for (word, dst) in words.iter().zip(&mut slots[slot..slot + words.len()]) {
        dst.copy_from_slice(&word.to_le_bytes());
    }
}

struct Case {
    name: String,
    input: Vec<u8>,
    status: i64,
    expected: Option<Vec<u8>>,
}

impl Case {
    fn check(&self, record: &[u8]) {
        let status = i64::from_le_bytes(record[..8].try_into().unwrap());
        assert_eq!(status, self.status, "{}", self.name);
        let page = &record[8..];
        let compare = |expected: &[u8], range: std::ops::Range<usize>| {
            if let Some(i) = range.into_iter().find(|&i| expected[i] != page[i]) {
                panic!(
                    "{} byte {i} expected {}, got {}",
                    self.name, expected[i], page[i]
                );
            }
        };
        if let Some(expected) = &self.expected {
            compare(expected, 0..PAGE);
            assert_eq!(sha256_hex(page), sha256_hex(expected));
        } else {
            for range in [0..168, 176..192, 232..256, 4096..12288] {
                compare(&self.input, range);
            }
        }
    }
}

#[test]
fn pal_bindings() {
    let mut end = 0;
    for (region, (capacity, stride)) in word_codegen::pal::PalSchemaV1::REGIONS.iter().zip([
        (1, 256),
        (60, 64),
        (64, 64),
        (4096, 1),
        (4096, 1),
        (512, 64),
        (8192, 1),
        (8192, 1),
    ]) {
        let next = end + (capacity * stride) as usize;
        assert_eq!(region.byte_range(0, capacity, capacity), Some(end..next));
        assert_eq!(region.byte_range(capacity, 0, capacity), Some(next..next));
        for (off, len) in [
            (-1, 0),
            (0, -1),
            (capacity, 1),
            (1, i64::MAX),
            (i64::MAX, 1),
        ] {
            assert_eq!(region.byte_range(off, len, capacity), None);
        }
        end = next;
    }
    assert_eq!(end, PAGE);
    let suite = Suite::new("bindings");
    checked(suite.clang().arg("-DPAL_BINDINGS"), 0);
    checked(&mut Command::new(suite.dir.join("host")), 0);
    checked(node().arg("bindings"), 0);
    vector();
}

#[test]
fn pal_wire() {
    let (input, output) = vector();
    let mut cases = Vec::new();
    for (x, y) in [(24, 30), (51, 73), (24, 30)] {
        let mut data = input.clone();
        let mut expected = output.clone();
        put(&mut data, 516, &[x, y]);
        put(&mut expected, 516, &[x, y]);
        put(&mut expected, 2065, &[x, y]);
        put(&mut expected, 2073, &[x + 4, y + 6]);
        cases.push(Case {
            name: format!("pointer {x},{y}"),
            input: data,
            status: 0,
            expected: Some(expected),
        });
    }
    let mut init = input.clone();
    put(&mut init, 4, &[1, 0]);
    put(&mut init, 18, &[0, 1, 0, 0]);
    put(&mut init, 1536, &[0]);
    let mut frame = input.clone();
    put(&mut frame, 4, &[2]);
    put(&mut frame, 17, &[2000]);
    put(&mut frame, 21, &[24]);
    put(&mut frame, 1536, &[24, 30, 0]);
    put(&mut frame, 514, &[1900]);
    for (name, data) in [("init", &init), ("frame", &frame)] {
        cases.push(Case {
            name: name.into(),
            input: data.clone(),
            status: 0,
            expected: None,
        });
    }
    let results = Suite::new("wire").run(&cases);
    let mut records = results.rchunks_exact(PAGE + 8);
    let rendered = &records.next().unwrap()[8..];
    let initialized = &records.next().unwrap()[8..];
    let mut policy = Policy::new(1, 1, 1);
    policy.fonts.insert(1);
    let mut host = Host::new(policy);
    host.step(&init, |page| {
        page.copy_from_slice(initialized);
        0
    })
    .unwrap();
    let initial = host.state().to_vec();
    for slot in [0, 4, 9, 22, 31, 512, 516, 1023, 1024, 1535] {
        let rejection = host.step(&frame, |page| {
            page.copy_from_slice(rendered);
            page[slot * 8] ^= 1;
            0
        });
        assert_eq!(rejection.unwrap_err(), 4, "input mutation at {slot}");
        assert_eq!(host.state(), initial);
        assert_eq!((host.outstanding(), host.pending()), (0, 0));
    }
    let accepted = host
        .step(&frame, |page| {
            page.copy_from_slice(rendered);
            0
        })
        .unwrap();
    assert_eq!(accepted.requests.len(), 1);
    assert_eq!(
        (accepted.requests[0].id, accepted.requests[0].argument),
        (7, 3000)
    );
    assert_eq!(host.outstanding(), 1);
}

#[test]
fn pal_faults() {
    let (input, output) = vector();
    let mut cases = Vec::new();
    let mut add = |name: String, data: Vec<u8>, status| {
        cases.push(Case {
            name,
            expected: (status != 0).then(|| data.clone()),
            input: data,
            status,
        });
    };
    for (status, changes) in [
        (1, &[(0, 0), (1, 2), (2, 1), (3, 65535), (23, 1)][..]),
        (
            2,
            &[
                (6, 0),
                (7, -1),
                (8, 0),
                (8, 7),
                (10, 0),
                (10, 16385),
                (11, 0),
                (11, 16385),
                (12, 16383),
                (12, 524289),
                (13, -1),
                (14, 321),
                (15, i64::MAX),
                (16, -1),
                (17, -1),
                (18, -1),
                (19, -1),
                (19, 65),
                (20, -1),
                (20, 4097),
                (21, -1),
                (21, 4097),
                (513, -1),
                (514, -1),
                (514, 1001),
            ][..],
        ),
        (
            4,
            &[
                (4, 0),
                (4, 1),
                (5, -1),
                (5, 0),
                (5, 3),
                (5, 5),
                (9, -1),
                (9, 128),
                (24, 513),
                (25, 8193),
                (26, 61),
                (27, 8193),
                (28, 4),
                (29, 1),
                (30, -1),
                (31, 1),
                (512, 10),
                (515, 0),
                (518, 5),
                (519, -1),
                (32, 1),
                (520, 1),
                (1024, 1),
                (1537, 1),
                (2048, 1),
                (6144, 1),
                (8191, 9007199254740993),
            ][..],
        ),
        (6, &[(22, 0), (22, 2)][..]),
    ] {
        for &(slot, value) in changes {
            let mut data = input.clone();
            put(&mut data, slot, &[value]);
            add(format!("w[{slot}]={value}"), data, status);
        }
    }
    for (status, event) in [
        (4, [2, 4, 900, 16, 1, 0, 0, 0]),
        (4, [2, 4, 900, 0, 1, 0, 1, 0]),
        (2, [3, 0, 900, 0, -1, 1, 0, 0]),
        (2, [3, 0, 900, 0, i64::MAX, 2, 0, 0]),
        (2, [3, 0, 900, 0, 1, i64::MAX, 0, 0]),
        (4, [4, 11, 900, 0, 319, 240, 65536, 0]),
        (4, [5, 0, 900, 0, 700, 0, 0, 0]),
        (4, [6, 1, 900, 10, 0, 0, 0, 0]),
        (2, [6, 1, 900, 0, 0, 1, i64::MAX, 1]),
        (4, [7, 11, 900, 0, 2, 0, 0, 0]),
        (4, [8, 12, 900, 0, 0, 0, 0, 0]),
        (4, [9, 1, 900, 16, 0, 0, 0, 0]),
        (0, [1, 1, 900, 2, -9, -7, 2, 0]),
        (0, [2, 4, 900, 15, 1, 1, 0, 0]),
        (0, [4, 11, 900, 0, 320, 240, 65536, 0]),
        (0, [5, 1, 900, 0, 700, 0, 0, 0]),
        (0, [6, 1, 900, 9, 0, 0, 0, 0]),
        (0, [7, 11, 900, 0, 1, 0, 0, 0]),
        (0, [8, 11, 900, 0, 0, 0, 0, 0]),
        (0, [9, 1, 900, 15, -1, -1, 1, -1]),
    ] {
        let mut data = input.clone();
        put(&mut data, 512, &event);
        add(format!("event {event:?}"), data, status);
    }
    for (status, start, text) in [
        (3, 0, &[0xc0, 0x80][..]),
        (3, 0, &[0xed, 0xa0, 0x80][..]),
        (3, 0, &[0xf4, 0x90, 0x80, 0x80][..]),
        (3, 0, &[0xe2, 0x82][..]),
        (3, 1, "한".as_bytes()),
        (0, 0, "A한🦀".as_bytes()),
    ] {
        let mut data = input.clone();
        let off = 4096 - text.len() + start;
        put(&mut data, 20, &[4096]);
        put(
            &mut data,
            512,
            &[3, 0, 900, 0, off as i64, (4096 - off) as i64, 0, 0],
        );
        data[12288 - text.len()..12288].copy_from_slice(text);
        add(format!("text {text:?}+{start}"), data, status);
    }
    for (slot, values) in [
        (8, &[6, 127, 16384, 16384, 524288][..]),
        (10, &[1, 1, 16384, 0, 1, 1, 0][..]),
        (17, &[9007199254740993, 0, 1][..]),
        (6, &[9007199254740993, i64::MAX][..]),
    ] {
        let mut data = input.clone();
        put(&mut data, slot, values);
        add(format!("boundary {values:?}"), data, 0);
    }
    let mut full = input.clone();
    put(&mut full, 19, &[64, 4096, 4096]);
    for i in 0..64 {
        put(&mut full, 512 + i * 8, &[1, 5, 900, 1, 24, 30, 2, 1]);
    }
    add("full input".into(), full.clone(), 0);
    put(&mut full, 1016, &[10]);
    add("bad last event".into(), full, 4);
    cases.push(Case {
        name: "retry".into(),
        input,
        status: 0,
        expected: Some(output),
    });
    let results = Suite::new("faults").run(&cases);
    let retry = cases.last().unwrap();
    output_faults(&retry.input, &results[results.len() - PAGE..]);
}

fn output_faults(input: &[u8], rendered: &[u8]) {
    let mut init = input.to_vec();
    put(&mut init, 4, &[1, 0]);
    put(&mut init, 18, &[0]);
    let mut policy = Policy::new(1, 1, 127);
    policy.fonts.insert(1);
    let mut host = Host::new(policy);
    host.step(&init, |_| 0).unwrap();
    let mut frame = input.to_vec();
    put(&mut frame, 4, &[2]);
    let mut output = rendered.to_vec();
    put(&mut output, 4, &[2]);
    for (status, slot, words) in [
        (5, 24, &[513][..]),
        (5, 25, &[8193][..]),
        (5, 26, &[61][..]),
        (5, 27, &[8193][..]),
        (4, 28, &[2][..]),
        (4, 32, &[9][..]),
        (4, 33, &[0][..]),
        (2, 38, &[i64::MAX, 1][..]),
        (4, 2048, &[5, 0, 0, 0, 0, 0, 0, 0][..]),
        (4, 2080, &[1][..]),
        (4, 2056, &[6, 0, 0, 1, 1, 4294967295, 2, 0][..]),
        (4, 2056, &[7][..]),
        (2, 2061, &[4294967296][..]),
        (2, 2070, &[21][..]),
        (4, 2079, &[(2 << 48) | (4 << 32)][..]),
        (3, 2079, &[(1 << 48) | (2 << 32) | 2][..]),
        (2, 2079, &[(1 << 48) | (4 << 32) | 0xffffffff][..]),
        (3, 6144, &[0x80a0ed][..]),
    ] {
        let rejected = host.step(&frame, |page| {
            page.copy_from_slice(&output);
            put(page, slot, words);
            0
        });
        assert_eq!(rejected.unwrap_err(), status, "output w[{slot}]={words:?}");
        assert_eq!((host.outstanding(), host.pending()), (0, 0));
    }
    let mut full = frame.clone();
    put(&mut full, 24, &[512, 8192, 60, 8192]);
    for id in 1..=60 {
        put(&mut full, 32 + 8 * (id - 1), &[1, id as i64, 0, 0, 2000]);
    }
    for i in 0..512 {
        let op = match i {
            0..32 => 4,
            32..64 => 5,
            _ => 1,
        };
        put(&mut full, 2048 + i * 8, &[op]);
    }
    full[49152..57344].fill(b'a');
    put(&mut full, 8191, &[9007199254740993]);
    let clips = host.step(&frame, |page| {
        page.copy_from_slice(&full);
        put(page, 2048 + 32 * 8, &[4]);
        0
    });
    assert_eq!(clips.unwrap_err(), 5);
    assert_eq!(host.outstanding(), 0);
    let accepted = host
        .step(&frame, |page| {
            page.copy_from_slice(&full);
            0
        })
        .unwrap();
    assert_eq!(accepted.requests.len(), 60);
    assert_eq!(host.outstanding(), 60);
}

fn check_grants(report: &str, expected: i64) {
    let (_, pal) = report
        .split_once("\"pal\": {")
        .unwrap_or_else(|| panic!("no PAL metadata: {report}"));
    assert!(
        pal.contains(&format!("\"grants\": {expected},"))
            && pal.contains("\"system_calls\": []")
            && pal.contains("\"extern_calls\": []")
            && pal.contains("\"requires_host_validation\": true"),
        "{report}"
    );
}

fn probe(suite: &Suite, effect: &str, services: &str, declarations: &str, body: &str) {
    let package = suite.dir.join("crates/probe");
    fs::create_dir_all(package.join("src")).unwrap();
    fs::write(
        suite.dir.join("Word.toml"),
        "[workspace]\nmembers = [\"crates/*\"]\n",
    )
    .unwrap();
    let allowed = if effect.is_empty() {
        String::new()
    } else {
        format!("\"{effect}\"")
    };
    fs::write(
        package.join("Word.toml"),
        format!(
            r#"[package]
name = "probe"
kind = "lib"
deps = ["word-pal"]
allowed_effects = [{allowed}]
targets = ["wasm32"]
[pal]
abi = 1
app = "probe"
fonts = ["1:dashboard"]
assets = ["1:icon"]
services = [{services}]
"#
        ),
    )
    .unwrap();
    let effects = if effect.is_empty() {
        String::new()
    } else {
        format!("eff {{ {effect} }}")
    };
    fs::write(
        package.join("src/lib.word"),
        format!(
            r#"{declarations}
pub extern "C" fn word_pal_v1_step(inout page: [i64; 8192]) -> i64 {effects} {{
    {body}
}}
"#
        ),
    )
    .unwrap();
}

#[test]
fn pal_grants() {
    let suite = Suite::new("grants");
    for workspace in ["std/word-ui", "std/word-pal", APP] {
        let report = agent(&mut suite.wordc("audit", Path::new(workspace), "wasm32"), 0);
        assert!(
            report.contains("\"raw_mem_crates\": []") && !report.contains("\"sealed\": [\""),
            "{report}"
        );
        if workspace == APP {
            check_grants(&report, 1);
            for name in ["word-pal", "word-ui-core", "pal-dashboard"] {
                assert!(
                    report.contains(&format!("\"crate\": \"{name}\"")),
                    "{report}"
                );
            }
        }
    }
    let audit = |exit| agent(&mut suite.wordc("audit", &suite.dir, "wasm32"), exit);
    for (name, args, effect, service, mask) in [
        ("arm", "1, 2000", "clock", "timer", 1),
        ("cancel", "2, 1", "clock", "timer", 1),
        ("open_read", "1, 2, 0, 1", "fs", "read", 2),
        ("read", "1, 2, 3, 4096", "fs", "read", 2),
        ("open_write", "1, 2, 0, 1", "fs", "write", 4),
        ("write", "1, 2, 3, 0, 1", "fs", "write", 4),
        ("close_file", "1, 2, 3", "fs", "read", 0),
        ("connect", "1, 2", "net", "net", 8),
        ("receive", "1, 2, 3, 4096", "net", "net", 8),
        ("send", "1, 2, 3, 0, 1", "net", "net", 8),
        ("close_net", "1, 2, 3", "net", "net", 8),
        ("clipboard_read", "1, 2", "os", "clipboard", 16),
        ("clipboard_write", "1, 2, 0, 1", "os", "clipboard", 16),
        ("set_title", "1, 0, 1", "os", "window", 64),
    ] {
        let declarations = format!("use word_pal::{{pal_{name}}}\nfn issue(inout page: [i64; 8192]) -> i64 eff {{ {effect} }} {{ ret pal_{name}(page, {args}); }}");
        let body = "ret issue(page);";
        probe(
            &suite,
            effect,
            &format!("\"{service}\""),
            &declarations,
            body,
        );
        let report = audit(0);
        check_grants(&report, mask);
        assert!(
            report.contains(&format!("\"effects\": [\"{effect}\"]")),
            "{report}"
        );
        let other = if service == "read" { "\"write\"" } else { "" };
        probe(&suite, effect, other, &declarations, body);
        check_grants(&audit(0), 0);
        let manifest = suite.dir.join("crates/probe/Word.toml");
        let source = fs::read_to_string(&manifest).unwrap();
        fs::write(
            &manifest,
            source.replace(
                &format!("allowed_effects = [\"{effect}\"]"),
                "allowed_effects = []",
            ),
        )
        .unwrap();
        let denied = audit(3);
        assert!(
            denied.contains("E_CAP_BUDGET_EXCEEDED")
                && denied.contains(&format!("\"effect\": \"{effect}\"")),
            "{denied}"
        );
        check_grants(&denied, 0);
        println!("pal-constructor {name} {mask}");
    }
    probe(&suite, "", "\"image\"", "", "ret 0;");
    check_grants(&audit(0), 32);
    probe(
        &suite,
        "",
        "\"timer\", \"write\"",
        "fn pal_arm() -> i64 { ret 0; }",
        "page[26] = 1; page[27] = 1; page[32] = 11; page[33] = 1; page[34] = 2;
         page[39] = 1; page[7168] = 120; ret pal_arm();",
    );
    check_grants(&audit(0), 0);
    let wasm = suite.dir.join("manual.wasm");
    let build = agent(
        suite
            .wordc("build", &suite.dir, "wasm32")
            .args(["--crate=probe", "--no-cache", "-o"])
            .arg(&wasm),
        0,
    );
    check_grants(&build, 0);
    let (mut input, _) = vector();
    put(&mut input, 4, &[1, 0]);
    put(&mut input, 9, &[4]);
    put(&mut input, 18, &[0]);
    let path = suite.dir.join("manual.page");
    fs::write(&path, &input).unwrap();
    let result = checked(node().arg(&wasm).arg(&path), 0);
    assert_eq!(result.len(), PAGE + 8);
    assert_eq!(result[..8], [0; 8]);
    for (deployable, dispatched) in [(0, 0), (4, 1)] {
        let mut policy = Policy::new(1, deployable, 4);
        policy.capabilities.insert(2, 4);
        let mut host = Host::new(policy);
        let accepted = host
            .step(&input, |page| {
                page.copy_from_slice(&result[8..]);
                0
            })
            .unwrap();
        assert_eq!(accepted.requests.len(), dispatched);
        assert_eq!(host.pending(), 1 - dispatched);
        if dispatched == 0 {
            let mut next = input.clone();
            put(&mut next, 4, &[2, 1]);
            host.prepare(&mut next).unwrap();
            assert_eq!(
                next[8 * 512..8 * 516],
                [6i64, 1, 1000, 1].map(i64::to_le_bytes).concat()
            );
        }
    }
    for (effect, declaration, call) in [
        ("os", "", "os.argc()"),
        ("fs", "", r#"match fs.open("x", 0, 0) { FileResult::Ok(f) => fs.close(f), FileResult::Err(_) => 0 }"#),
        ("net", "", "match net.tcp_listen(19876) { TcpListenerResult::Ok(s) => net.close(s), TcpListenerResult::Err(_) => 0 }"),
        (
            "clock",
            "fn direct() -> i64 eff { clock } { ret clock.now_ns(); }",
            "direct()",
        ),
        (
            "io",
            "fn direct() -> i64 eff { io } { io.print(1.5); ret 0; }",
            "direct()",
        ),
        (
            "ffi",
            "extern \"C\" fn other() -> i64 eff { ffi };",
            "other()",
        ),
    ] {
        probe(
            &suite,
            effect,
            "\"timer\"",
            declaration,
            &format!("ret {call};"),
        );
        let report = audit(3);
        assert!(report.contains("pal.boundary"), "{report}");
        let out = suite.dir.join("denied.wasm");
        let report = agent(
            suite
                .wordc("build", &suite.dir, "wasm32")
                .args(["--crate=probe", "--no-cache", "-o"])
                .arg(&out),
            1,
        );
        assert!(
            !out.exists() && report.contains("E_PAL_BOUNDARY"),
            "{report}"
        );
    }
}
