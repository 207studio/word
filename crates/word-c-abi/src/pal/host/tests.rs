use super::*;

const ALL: i64 = S::GRANT_WINDOW * 2 - 1;
const HANDLE: i64 = (1 << 53) + 1;

fn policy() -> Policy {
    let mut p = Policy::new(1, ALL, ALL);
    p.fonts.extend([1, S::MAX_FONT_SLOT]);
    p.images.insert(4);
    p.capabilities.extend([
        (2, S::GRANT_READ | S::GRANT_WRITE),
        (3, S::GRANT_READ),
        (4, S::GRANT_NET),
        (5, S::GRANT_CLIPBOARD),
    ]);
    p
}

fn page(seq: i64, phase: i64) -> Vec<u8> {
    let mut bytes = vec![0; S::PAGE_BYTES as usize];
    let head = [
        S::MAGIC,
        S::MAJOR,
        S::MINOR,
        S::PAGE_BYTES,
        seq,
        phase,
        7,
        11,
        S::PLATFORM_WEB,
        ALL,
        320,
        240,
        65536,
        0,
        0,
        0,
        0,
        1000 * seq,
        0,
        0,
        0,
        0,
        1,
        S::DRAW_VERSION,
    ];
    for (i, n) in head.into_iter().enumerate() {
        put(&mut bytes, i as i64, n);
    }
    bytes
}

fn init() -> Vec<u8> {
    page(1, S::PHASE_INIT)
}

fn next(host: &mut Host, seq: i64) -> Vec<u8> {
    let mut input = page(seq, S::PHASE_FRAME);
    host.prepare(&mut input).unwrap();
    input
}

fn records(bytes: &mut [u8], base: i64, slot: i64, rows: &[Record]) {
    put(bytes, slot, rows.len() as i64);
    for (i, value) in rows.iter().flatten().enumerate() {
        put(bytes, base + i as i64, *value);
    }
}

fn pool(bytes: &mut [u8], base: i64, slot: i64, data: &[u8]) {
    let offset = (base * S::WORD_BYTES) as usize;
    bytes[offset..offset + data.len()].copy_from_slice(data);
    put(bytes, slot, data.len() as i64);
}

fn requests(bytes: &mut [u8], rows: &[Record], payload: &[u8]) -> i64 {
    pool(bytes, S::PAYLOAD_BASE, S::H_REQUEST_BYTES, payload);
    records(bytes, S::REQUEST_BASE, S::H_REQUEST_COUNT, rows);
    S::STATUS_OK
}

fn draw(bytes: &mut [u8], rows: &[Record], text: &[u8]) -> i64 {
    pool(bytes, S::TEXT_BASE, S::H_TEXT_BYTES, text);
    records(bytes, S::DRAW_BASE, S::H_DRAW_COUNT, rows);
    S::STATUS_OK
}

fn arm(id: i64) -> Record {
    [S::OP_ARM, id, 0, 0, 2000, 0, 0, 0]
}

fn events(input: &[u8]) -> Vec<Record> {
    Page::parse(input).unwrap().events().collect()
}

fn rejected(status: i64, f: impl FnOnce(&mut [u8])) {
    let mut host = Host::new(policy());
    let result = host.step(&init(), |out| {
        f(out);
        S::STATUS_OK
    });
    assert_eq!(result.unwrap_err(), status);
    assert_eq!(
        (host.state().len(), host.outstanding(), host.pending()),
        (0, 0, 0)
    );
}

#[test]
fn corrupt_inputs_never_reach_the_step_function() {
    let mut host = Host::new(policy());
    let mut bytes = init();
    for (slot, value, status) in [
        (S::H_MAGIC, 0, S::STATUS_ABI),
        (S::H_MAJOR, 2, S::STATUS_ABI),
        (S::H_MINOR, 1, S::STATUS_ABI),
        (S::H_DRAW_VERSION, 1, S::STATUS_ABI),
        (S::H_STATE_SCHEMA, 2, S::STATUS_STATE),
        (S::H_INSET_RIGHT, i64::MAX, S::STATUS_RANGE),
        (S::H_EVENT_COUNT, 65, S::STATUS_RANGE),
        (S::H_STATE_BYTES, -1, S::STATUS_RANGE),
        (S::H_INPUT_BYTES, i64::MAX, S::STATUS_RANGE),
        (S::H_GRANTS, 128, S::STATUS_PROTOCOL),
        (S::H_RESERVED2, 1, S::STATUS_PROTOCOL),
        (S::PAGE_WORDS - 1, HANDLE, S::STATUS_PROTOCOL),
    ] {
        let old = Page::parse(&bytes).unwrap().get(slot);
        put(&mut bytes, slot, value);
        assert_eq!(host.step(&bytes, |_| unreachable!()).unwrap_err(), status);
        put(&mut bytes, slot, old);
    }
    assert_eq!(
        host.step(&bytes[1..], |_| unreachable!()).unwrap_err(),
        S::STATUS_RANGE
    );
    for (row, status) in [
        ([S::EVENT_TEXT, 0, 0, 0, i64::MAX, 2, 0, 0], S::STATUS_RANGE),
        ([S::EVENT_TEXT, 0, 0, 0, 0, 3, 0, 0], S::STATUS_UTF8),
        (
            [S::EVENT_COMPLETION, 1, 0, 0, 0, 0, 0, 0],
            S::STATUS_PROTOCOL,
        ),
        ([S::EVENT_TIMER, 1, 0, 0, 0, 0, 0, 0], S::STATUS_PROTOCOL),
        ([S::EVENT_POINTER, 1, 1001, 1, 0, 0, 1, 0], S::STATUS_RANGE),
        (
            [S::EVENT_RESIZE, 11, 0, 0, 320, 0, 65536, 0],
            S::STATUS_PROTOCOL,
        ),
    ] {
        pool(
            &mut bytes,
            S::INPUT_BASE,
            S::H_INPUT_BYTES,
            &[0xed, 0xa0, 0x80],
        );
        records(&mut bytes, S::EVENT_BASE, S::H_EVENT_COUNT, &[row]);
        assert_eq!(host.step(&bytes, |_| unreachable!()).unwrap_err(), status);
    }
}

#[test]
fn immutable_input_and_output_framing_are_checked_before_commit() {
    for slot in [
        S::H_SEQ,
        S::H_SURFACE,
        S::H_NOW_US,
        S::H_DRAW_VERSION,
        S::H_RESERVED0,
        S::EVENT_BASE,
        S::INPUT_BASE,
        S::REQUEST_BASE,
        S::STATE_BASE,
        S::TEXT_BASE,
        S::PAGE_WORDS - 1,
    ] {
        rejected(S::STATUS_PROTOCOL, |out| put(out, slot, 88));
    }
    for (slot, cap) in [
        (S::H_DRAW_COUNT, S::DRAW_CAP),
        (S::H_REQUEST_COUNT, S::REQUEST_CAP),
        (S::H_TEXT_BYTES, S::TEXT_CAP),
        (S::H_REQUEST_BYTES, S::PAYLOAD_CAP),
    ] {
        rejected(S::STATUS_CAPACITY, |out| put(out, slot, cap + 1));
        rejected(S::STATUS_RANGE, |out| put(out, slot, -1));
    }
    rejected(S::STATUS_PROTOCOL, |out| put(out, S::H_ACTIONS, 4));
}

#[test]
fn clip_depth_packing_colors_and_registered_assets() {
    let push = [S::DRAW_CLIP_PUSH, 0, 0, 0, 0, 0, 0, 0];
    let pop = [S::DRAW_CLIP_POP, 0, 0, 0, 0, 0, 0, 0];
    let text = |slot: i64, len: i64, off: i64| {
        [
            S::DRAW_TEXT_RUN,
            0,
            0,
            72,
            24,
            0xffff_ffff,
            16,
            (slot << 48) | (len << 32) | off,
        ]
    };
    let image = [S::DRAW_IMAGE, 0, 0, 1, 1, 0xffff_ffff, 4, 0];
    let check = |rows: &[Record], bytes: &[u8], status| {
        rejected(status, |out| {
            draw(out, rows, bytes);
        });
    };
    check(&[pop], &[], S::STATUS_PROTOCOL);
    check(&[push], &[], S::STATUS_PROTOCOL);
    check(&[push; 33], &[], S::STATUS_CAPACITY);
    check(
        &[[S::DRAW_RECT, 0, 0, 0, 0, 1 << 32, 0, 0]],
        &[],
        S::STATUS_RANGE,
    );
    check(
        &[[S::DRAW_RECT, i64::MIN, 0, 0, 0, 0, 0, 0]],
        &[],
        S::STATUS_RANGE,
    );
    check(
        &[[S::DRAW_ROUNDED_RECT, 0, 0, 80, 40, 0, i64::MAX, 0]],
        &[],
        S::STATUS_RANGE,
    );
    check(
        &[[S::DRAW_IMAGE, 0, 0, 1, 1, 0xffff_ffff, 3, 0]],
        &[],
        S::STATUS_PROTOCOL,
    );
    check(
        &[[S::DRAW_IMAGE, 0, 0, 1, 1, 0, 4, 0]],
        &[],
        S::STATUS_PROTOCOL,
    );
    check(&[[7, 0, 0, 0, 0, 0, 0, 0]], &[], S::STATUS_PROTOCOL);
    check(&[text(2, 1, 0)], b"a", S::STATUS_PROTOCOL);
    check(&[text(1, 1, 0xffff_ffff)], b"a", S::STATUS_RANGE);
    check(&[text(1, 2, 1)], "한".as_bytes(), S::STATUS_UTF8);
    check(&[text(1, 2, 0)], "한".as_bytes(), S::STATUS_UTF8);
    check(&[text(1, 3, 0)], &[0xed, 0xa0, 0x80], S::STATUS_UTF8);
    check(&[text(1, 1, 0)], b"\n", S::STATUS_PROTOCOL);
    let mut rows = vec![push; 32];
    rows.extend([image, text(1, 4, 0)]);
    rows.extend([pop; 32]);
    Host::new(policy())
        .step(&init(), |out| draw(out, &rows, "A한".as_bytes()))
        .unwrap();
}

#[test]
fn every_region_accepts_its_exact_maximum_in_one_page() {
    let mut input = init();
    let event = [S::EVENT_TEXT, 0, 1000, 0, 0, S::INPUT_CAP, 0, 0];
    records(&mut input, S::EVENT_BASE, S::H_EVENT_COUNT, &[event; 64]);
    pool(&mut input, S::INPUT_BASE, S::H_INPUT_BYTES, &[b'a'; 4096]);
    pool(&mut input, S::STATE_BASE, S::H_STATE_BYTES, &[255; 4096]);
    let mut host = Host::new(policy());
    let accepted = host
        .step(&input, |out| {
            let text = [
                S::DRAW_TEXT_RUN,
                -1000000,
                1000000,
                1000000,
                1000000,
                0xffff_ffff,
                512,
                (S::MAX_FONT_SLOT << 48) | (S::TEXT_CAP << 32),
            ];
            draw(out, &[text; 512], &[b'x'; 8192]);
            let batch: Vec<_> = (1..=60)
                .map(|id| [S::OP_SET_TITLE, id, 0, 11, 0, 0, 0, S::PAYLOAD_CAP])
                .collect();
            requests(out, &batch, &[b'y'; 8192])
        })
        .unwrap();
    assert_eq!(accepted.requests.len(), 60);
    assert_eq!(accepted.page.last(), Some(&b'y'));
    assert_eq!(host.state(), &[255; 4096]);
    assert_eq!(host.outstanding(), 60);
}

#[test]
fn retry_retains_input_state_and_ids_until_the_whole_batch_succeeds() {
    let mut host = Host::new(policy());
    let bytes = init();
    let fail = host.step(&bytes, |out| {
        pool(out, S::STATE_BASE, S::H_STATE_BYTES, b"bad");
        requests(out, &[arm(1), arm(1)], &[])
    });
    assert_eq!(fail.unwrap_err(), S::STATUS_PROTOCOL);
    assert!(host.state().is_empty());
    assert_eq!(host.outstanding(), 0);
    let mut altered = bytes.clone();
    put(&mut altered, S::H_NOW_US, 999);
    assert_eq!(
        host.step(&altered, |_| unreachable!()).unwrap_err(),
        S::STATUS_PROTOCOL
    );
    host.step(&bytes, |out| {
        pool(out, S::STATE_BASE, S::H_STATE_BYTES, b"good");
        requests(out, &[arm(1)], &[])
    })
    .unwrap();
    assert_eq!(host.state(), b"good");
    assert_eq!(
        host.step(&bytes, |_| unreachable!()).unwrap_err(),
        S::STATUS_PROTOCOL
    );
    assert_eq!(host.outstanding(), 1);
    host.fire(1, 2000).unwrap();
    assert_eq!(host.fire(1, 2000), Err(S::STATUS_PROTOCOL));
    let frame = next(&mut host, 2);
    assert_eq!(
        events(&frame),
        [[S::EVENT_TIMER, 1, 2000, 0, 2000, 0, 0, 0]]
    );
    assert_eq!(
        host.step(&frame, |out| {
            put(out, S::STATE_BASE, 0);
            S::STATUS_CAPACITY
        })
        .unwrap_err(),
        S::STATUS_CAPACITY
    );
    assert_eq!(host.state(), b"good");
    assert_eq!(next(&mut host, 3), frame);
    assert_eq!(host.pending(), 1);
    assert_eq!(
        host.step(&frame, |out| requests(out, &[arm(1)], &[]))
            .unwrap_err(),
        S::STATUS_PROTOCOL
    );
    host.step(&frame, |_| S::STATUS_OK).unwrap();
    assert_eq!(host.pending(), 0);
}

#[test]
fn capacity_is_distinct_from_busy_and_control_operations_can_make_progress() {
    rejected(S::STATUS_CAPACITY, |out| put(out, S::H_REQUEST_COUNT, 61));
    let mut host = Host::new(policy());
    let batch: Vec<_> = (1..=60).map(arm).collect();
    host.step(&init(), |out| requests(out, &batch, &[]))
        .unwrap();
    let frame = next(&mut host, 2);
    let busy = host
        .step(&frame, |out| requests(out, &[arm(61)], &[]))
        .unwrap();
    assert!(busy.requests.is_empty());
    assert_eq!(host.outstanding(), 60);
    let frame = next(&mut host, 3);
    assert_eq!(
        events(&frame),
        [[S::EVENT_COMPLETION, 61, 2000, S::SERVICE_BUSY, 0, 0, 0, 0]]
    );
    let cancel = [S::OP_CANCEL, 62, 0, 0, 1, 0, 0, 0];
    let result = host
        .step(&frame, |out| requests(out, &[cancel, arm(63)], &[]))
        .unwrap();
    assert_eq!(result.requests.len(), 2);
    assert_eq!(host.outstanding(), 60);
    assert_eq!(host.fire(1, 3000), Err(S::STATUS_PROTOCOL));
    let frame = next(&mut host, 4);
    assert_eq!(
        events(&frame),
        [
            [
                S::EVENT_COMPLETION,
                1,
                3000,
                S::SERVICE_CANCELLED,
                0,
                0,
                0,
                0
            ],
            [S::EVENT_COMPLETION, 62, 3000, S::SERVICE_OK, 0, 0, 0, 0],
        ]
    );
    host.fire(2, 4000).unwrap();
    host.step(&frame, |out| {
        requests(out, &[[S::OP_CANCEL, 64, 0, 0, 2, 0, 0, 0]], &[])
    })
    .unwrap();
    let frame = next(&mut host, 5);
    assert_eq!(
        events(&frame),
        [
            [S::EVENT_TIMER, 2, 4000, 0, 2000, 0, 0, 0],
            [
                S::EVENT_COMPLETION,
                64,
                4000,
                S::SERVICE_INVALID,
                0,
                0,
                0,
                0
            ],
        ]
    );
}

#[test]
fn failure_to_reserve_terminals_rejects_the_batch_before_execution() {
    let mut p = policy();
    p.terminal_capacity = 1;
    let mut host = Host::new(p);
    host.step(&init(), |out| requests(out, &[arm(1)], &[]))
        .unwrap();
    let frame = next(&mut host, 2);
    assert_eq!(
        host.step(&frame, |out| requests(out, &[arm(2)], &[]))
            .unwrap_err(),
        S::STATUS_CAPACITY
    );
    assert_eq!((host.outstanding(), host.pending()), (1, 0));
    host.step(&frame, |_| S::STATUS_OK).unwrap();
    host.fire(1, 2000).unwrap();
    let frame = next(&mut host, 3);
    host.step(&frame, |out| requests(out, &[arm(2)], &[]))
        .unwrap();
    assert_eq!((host.outstanding(), host.pending()), (1, 0));
}

#[test]
fn undeclared_services_and_fabricated_handles_never_dispatch() {
    let mut p = Policy::new(
        1,
        S::GRANT_TIMER | S::GRANT_READ | S::GRANT_NET,
        S::GRANT_TIMER | S::GRANT_READ | S::GRANT_WRITE | S::GRANT_WINDOW,
    );
    p.capabilities.insert(2, ALL);
    assert_eq!(p.grants(), S::GRANT_TIMER | S::GRANT_READ);
    let mut host = Host::new(p);
    let input = init();
    for action in [S::ACTION_CLOSE, S::ACTION_REDRAW | S::ACTION_CLOSE] {
        assert_eq!(
            host.step(&input, |out| {
                put(out, S::H_ACTIONS, action);
                requests(out, &[arm(1)], &[])
            })
            .unwrap_err(),
            S::STATUS_PROTOCOL
        );
    }
    let result = host
        .step(&input, |out| {
            requests(
                out,
                &[
                    [S::OP_OPEN_WRITE, 1, 2, 0, 0, 0, 0, 1],
                    [S::OP_READ, 2, 2, HANDLE, 1, 0, 0, 0],
                    [S::OP_CONNECT, 3, 2, 0, 0, 0, 0, 0],
                    [S::OP_OPEN_READ, 4, 77, 0, 0, 0, 0, 1],
                    [S::OP_SET_TITLE, 5, 0, 11, 0, 0, 0, 1],
                    arm(6),
                ],
                b"a",
            )
        })
        .unwrap();
    assert_eq!(
        result.requests.iter().map(|r| r.id).collect::<Vec<_>>(),
        [6]
    );
    let statuses: Vec<_> = events(&next(&mut host, 2))
        .iter()
        .map(|e| e[S::E_DETAIL as usize])
        .collect();
    assert_eq!(
        statuses,
        [
            S::SERVICE_DENIED,
            S::SERVICE_BAD_HANDLE,
            S::SERVICE_DENIED,
            S::SERVICE_DENIED,
            S::SERVICE_DENIED
        ]
    );
    assert_eq!(host.outstanding(), 1);
}

#[test]
fn file_handles_are_instance_scoped_typed_and_invalidated_at_close() {
    let open = [S::OP_OPEN_READ, 1, 2, 0, 0, 0, 0, 1];
    let mut host = Host::new(policy());
    let mut accepted = host
        .step(&init(), |out| requests(out, &[open], b"x"))
        .unwrap();
    accepted.page.fill(0);
    assert_eq!(accepted.requests[0].payload, b"x");
    assert_eq!(
        host.complete(1, 1000, 0, 0, 0, &[]),
        Err(S::STATUS_PROTOCOL)
    );
    host.complete(1, 1000, 0, HANDLE, 0, &[]).unwrap();
    assert_eq!(
        host.complete(1, 1000, 0, HANDLE, 0, &[]),
        Err(S::STATUS_PROTOCOL)
    );
    let read = [S::OP_READ, 2, 2, HANDLE, 4, 0, 0, 0];
    let mut other = Host::new(policy());
    assert!(other
        .step(&init(), |out| requests(out, &[read], &[]))
        .unwrap()
        .requests
        .is_empty());
    let frame = next(&mut host, 2);
    assert_eq!(events(&frame)[0][S::E_A as usize], HANDLE);
    let result = host
        .step(&frame, |out| {
            requests(
                out,
                &[
                    read,
                    [S::OP_READ, 3, 3, HANDLE, 4, 0, 0, 0],
                    [S::OP_WRITE, 4, 2, HANDLE, 0, 0, 0, 1],
                    [S::OP_CLOSE, 5, 2, HANDLE, 0, 0, 0, 0],
                    [S::OP_READ, 6, 2, HANDLE, 4, 0, 0, 0],
                ],
                b"x",
            )
        })
        .unwrap();
    assert_eq!(
        result.requests.iter().map(|r| r.id).collect::<Vec<_>>(),
        [2, 5]
    );
    assert_eq!(
        host.complete(2, 2000, 0, 0, 5, b"abcde"),
        Err(S::STATUS_RANGE)
    );
    host.complete(2, 2000, 0, 0, 3, b"xyz").unwrap();
    host.complete(5, 2000, 0, 0, 0, &[]).unwrap();
    let input = next(&mut host, 3);
    let rows = events(&input);
    assert_eq!(rows.len(), 5);
    assert!(rows[..3].iter().all(|r| r[3] == S::SERVICE_BAD_HANDLE));
    assert_eq!(Page::parse(&input).unwrap().input(0, 3).unwrap(), b"xyz");
    let mut altered = input.clone();
    altered[(S::INPUT_BASE * S::WORD_BYTES) as usize] ^= 1;
    assert_eq!(
        host.step(&altered, |_| unreachable!()).unwrap_err(),
        S::STATUS_PROTOCOL
    );
    assert_eq!(host.pending(), 5);
    host.step(&input, |_| 0).unwrap();
    assert_eq!((host.pending(), host.outstanding()), (0, 0));
}

#[test]
fn a_full_input_pool_defers_whole_results_across_failed_frames() {
    let mut host = Host::new(policy());
    let mut input = init();
    records(
        &mut input,
        S::EVENT_BASE,
        S::H_EVENT_COUNT,
        &[[S::EVENT_POINTER, 1, 1000, 1, 1, 2, S::POINTER_DOWN, 1]],
    );
    host.step(&input, |out| {
        requests(
            out,
            &[
                [S::OP_CLIPBOARD_READ, 1, 5, 0, 0, 0, 0, 0],
                [S::OP_CLIPBOARD_READ, 2, 5, 0, 0, 0, 0, 0],
            ],
            &[],
        )
    })
    .unwrap();
    let max = [b'z'; 4096];
    assert_eq!(
        host.complete(1, 1000, 0, 0, 1, &[0xff]),
        Err(S::STATUS_UTF8)
    );
    host.complete(1, 1000, 0, 0, 4096, &max).unwrap();
    host.complete(2, 1000, 0, 0, 3, "한".as_bytes()).unwrap();
    let frame = next(&mut host, 2);
    assert_eq!(events(&frame).len(), 1);
    assert_eq!(Page::parse(&frame).unwrap().input(0, 4096).unwrap(), max);
    assert_eq!(host.step(&frame, |_| -1).unwrap_err(), S::STATUS_PROTOCOL);
    assert_eq!(host.pending(), 2);
    host.step(&frame, |_| 0).unwrap();
    let frame = next(&mut host, 3);
    assert_eq!(events(&frame).len(), 1);
    assert_eq!(
        Page::parse(&frame).unwrap().input(0, 3).unwrap(),
        "한".as_bytes()
    );
    let result = host
        .step(&frame, |out| {
            requests(out, &[[S::OP_CLIPBOARD_WRITE, 3, 5, 0, 0, 0, 0, 1]], b"x")
        })
        .unwrap();
    assert!(result.requests.is_empty());
    assert_eq!(events(&next(&mut host, 4))[0][3], S::SERVICE_DENIED);
}

#[test]
fn malformed_requests_reject_the_entire_frame_before_any_dispatch() {
    for (row, status) in [
        ([S::OP_ARM, 2, 0, 0, 10, 1, 0, 0], S::STATUS_PROTOCOL),
        ([S::OP_OPEN_READ, 2, 2, 0, 0, 0, 0, 4], S::STATUS_PROTOCOL),
        ([S::OP_SET_TITLE, 2, 0, 7, 0, 0, 0, 1], S::STATUS_PROTOCOL),
        (
            [S::OP_OPEN_WRITE, 2, 2, 0, 0, 0, i64::MAX, 1],
            S::STATUS_RANGE,
        ),
        ([S::OP_READ, 2, 2, 1, 0, 0, 0, 0], S::STATUS_RANGE),
        ([S::OP_CONNECT, 2, 4, 0, 0, 0, 0, 1], S::STATUS_PROTOCOL),
        (
            [S::OP_CLIPBOARD_WRITE, 2, 5, 0, 0, 0, 1, i64::MAX],
            S::STATUS_RANGE,
        ),
        ([S::OP_CLOSE, 2, 2, 0, 0, 0, 0, 0], S::STATUS_PROTOCOL),
        ([42, 2, 1, 0, 0, 0, 0, 0], S::STATUS_PROTOCOL),
    ] {
        rejected(status, |out| {
            requests(out, &[arm(1), row], b"../a");
        });
    }
    rejected(S::STATUS_UTF8, |out| {
        requests(
            out,
            &[arm(1), [S::OP_SET_TITLE, 2, 0, 11, 0, 0, 0, 2]],
            &[0xc0, 0x80],
        );
    });
}

#[test]
fn lifecycle_rejects_replays_and_only_resume_can_replace_the_surface() {
    let mut host = Host::new(policy());
    host.step(&init(), |out| requests(out, &[arm(1)], &[]))
        .unwrap();
    for phase in [S::PHASE_INIT, S::PHASE_RESUME] {
        assert_eq!(
            host.step(&page(2, phase), |_| unreachable!()).unwrap_err(),
            S::STATUS_PROTOCOL
        );
    }
    let mut invalid = page(2, S::PHASE_FRAME);
    put(&mut invalid, S::H_SURFACE, 12);
    assert_eq!(
        host.step(&invalid, |_| unreachable!()).unwrap_err(),
        S::STATUS_PROTOCOL
    );
    host.step(&page(2, S::PHASE_SUSPEND), |_| 0).unwrap();
    assert_eq!(
        host.step(&page(3, S::PHASE_FRAME), |_| unreachable!())
            .unwrap_err(),
        S::STATUS_PROTOCOL
    );
    let mut resume = page(3, S::PHASE_RESUME);
    put(&mut resume, S::H_SURFACE, 12);
    host.step(&resume, |_| 0).unwrap();
    let mut stop = page(4, S::PHASE_SHUTDOWN);
    put(&mut stop, S::H_SURFACE, 12);
    assert_eq!(
        host.step(&stop, |out| requests(out, &[arm(2)], &[]))
            .unwrap_err(),
        S::STATUS_PROTOCOL
    );
    assert_eq!(host.outstanding(), 1);
    host.step(&stop, |_| 0).unwrap();
    assert_eq!((host.outstanding(), host.pending()), (0, 0));
    assert_eq!(host.fire(1, 5000), Err(S::STATUS_PROTOCOL));
    put(&mut stop, S::H_SEQ, 5);
    assert_eq!(
        host.step(&stop, |_| unreachable!()).unwrap_err(),
        S::STATUS_PROTOCOL
    );
    let mut suspended = Host::new(policy());
    suspended.step(&init(), |_| 0).unwrap();
    suspended.step(&page(2, S::PHASE_SUSPEND), |_| 0).unwrap();
    suspended.step(&page(3, S::PHASE_SHUTDOWN), |_| 0).unwrap();
}

#[test]
fn older_completions_precede_new_input_and_a_full_page_defers_the_remainder() {
    let mut host = Host::new(policy());
    let batch: Vec<_> = (1..=60).map(arm).collect();
    host.step(&init(), |out| requests(out, &batch, &[]))
        .unwrap();
    let batch: Vec<_> = (61..=120).map(arm).collect();
    host.step(&page(2, S::PHASE_FRAME), |out| requests(out, &batch, &[]))
        .unwrap();
    let mut input = page(3, S::PHASE_FRAME);
    let ups: Vec<_> = (1..=64)
        .map(|id| [S::EVENT_POINTER, id, 2500, 1, 10, 20, S::POINTER_UP, 0])
        .collect();
    records(&mut input, S::EVENT_BASE, S::H_EVENT_COUNT, &ups);
    host.prepare(&mut input).unwrap();
    let rows = events(&input);
    assert_eq!(rows.len(), 64);
    assert_eq!(
        rows[0],
        [S::EVENT_COMPLETION, 61, 2000, S::SERVICE_BUSY, 0, 0, 0, 0]
    );
    assert_eq!(&rows[60..], &ups[..4]);
    let more: Vec<_> = (121..=125).map(arm).collect();
    let accepted = host.step(&input, |out| requests(out, &more, &[])).unwrap();
    assert!(accepted.requests.is_empty());
    let frame = next(&mut host, 4);
    assert_eq!(&events(&frame)[..60], &ups[4..]);
    assert_eq!(events(&frame)[60][1], 121);
    host.step(&frame, |_| 0).unwrap();
    assert_eq!(host.pending(), 1);
}

#[test]
fn reservation_can_be_extended_without_replacing_the_failed_input() {
    let mut p = policy();
    p.terminal_capacity = 1;
    let mut host = Host::new(p);
    host.step(&init(), |out| requests(out, &[arm(1)], &[]))
        .unwrap();
    let input = next(&mut host, 2);
    let issue = |out: &mut [u8]| requests(out, &[arm(2)], &[]);
    assert_eq!(host.step(&input, issue).unwrap_err(), S::STATUS_CAPACITY);
    assert_eq!(host.outstanding(), 1);
    host.reserve_terminals(2).unwrap();
    let same = next(&mut host, 3);
    assert_eq!(input, same);
    assert_eq!(host.step(&same, issue).unwrap().requests[0].id, 2);
    assert_eq!(host.outstanding(), 2);
}

#[test]
fn an_empty_text_range_cannot_start_inside_a_codepoint() {
    let mut host = Host::new(policy());
    let mut input = init();
    pool(&mut input, S::INPUT_BASE, S::H_INPUT_BYTES, "한".as_bytes());
    records(
        &mut input,
        S::EVENT_BASE,
        S::H_EVENT_COUNT,
        &[[S::EVENT_TEXT, 0, 10, 0, 1, 0, 0, 0]],
    );
    assert_eq!(
        host.step(&input, |_| unreachable!()).unwrap_err(),
        S::STATUS_UTF8
    );
    put(&mut input, S::EVENT_BASE + S::E_A, 3);
    host.step(&input, |_| 0).unwrap();
    rejected(S::STATUS_CAPACITY, |out| {
        put(out, S::H_STATE_BYTES, S::STATE_CAP + 1)
    });
}
