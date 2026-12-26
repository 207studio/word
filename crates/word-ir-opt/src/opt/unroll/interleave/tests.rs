use crate::testkit::*;
use word_ir::{Inst, IrBinOp::*, IrModule, IrType, StrId, ValueId};

fn searches(data: &[i64]) -> IrModule {
    let mut types = vec![WORD; 27];
    for v in [3, 21] {
        types[v] = IrType::Ptr;
    }
    for v in [11, 16, 23] {
        types[v] = IrType::Bool;
    }
    let blocks = vec![
        block(
            0,
            vec![
                Inst::StrPtr {
                    dst: ValueId(3),
                    str_id: StrId(0),
                },
                constant(4, 0),
                constant(5, 1),
                constant(6, 8),
                constant(7, 13),
            ],
            jump(1, &[2, 4, 4]),
        ),
        param_block(
            1,
            &[(8, WORD), (9, WORD), (10, WORD)],
            vec![bin(11, Lt, 10, 1)],
            branch(11, 2, &[], 3, &[]),
        ),
        block(
            2,
            vec![bin(12, WrappingAdd, 8, 5), bin(13, WrappingMul, 9, 7)],
            jump(4, &[4, 0]),
        ),
        block(3, vec![], ret(9)),
        param_block(
            4,
            &[(14, WORD), (15, WORD)],
            vec![bin(16, Lt, 14, 15)],
            branch(16, 5, &[], 6, &[]),
        ),
        block(
            5,
            vec![
                bin(17, Sub, 15, 14),
                bin(18, Shr, 17, 5),
                bin(19, Add, 14, 18),
                bin(20, Mul, 19, 6),
                bin(21, Add, 3, 20),
                load(22, 21),
                bin(23, Lt, 22, 12),
            ],
            branch(23, 7, &[], 8, &[]),
        ),
        block(
            6,
            vec![bin(25, WrappingAdd, 13, 14), bin(26, Add, 10, 5)],
            jump(1, &[12, 25, 26]),
        ),
        block(7, vec![bin(24, Add, 19, 5)], jump(4, &[24, 15])),
        block(8, vec![], jump(4, &[14, 19])),
    ];
    let mut m = empty_module(vec![func(&[WORD; 3], WORD, &[], blocks, types)]);
    m.strings
        .push(String::from_utf8(data.iter().flat_map(|v| v.to_le_bytes()).collect()).unwrap());
    m
}

#[test]
fn interleaved_searches_preserve_every_remainder_and_uneven_path() {
    let data: Vec<_> = (0..63).map(|i| i / 2).collect();
    let mut samples = Vec::new();
    for n in 0..=63 {
        for queries in [-1, 0, 1, 4, 5, 6, 7, 8, 9, 10, 13, 17] {
            samples.push(vec![n, queries, n / 3 - 4]);
        }
    }
    samples.push(vec![0, i64::MIN, 0]);
    samples.push(vec![63, 27, i64::MAX - 4]);
    let m = searches(&data);
    let opt = check(&m, &samples);
    for sample in &samples {
        let [length, queries, seed] = sample[..] else {
            unreachable!()
        };
        let mut key = seed;
        let mut total = 0i64;
        for _ in 0..queries {
            key = key.wrapping_add(1);
            let index = data[..length as usize].partition_point(|&x| x < key);
            total = total.wrapping_mul(13).wrapping_add(index as i64);
        }
        assert_eq!(run(&opt, sample), scalar(total));
    }
    let unsorted = searches(&[3, 1, 4, 1, 5, 9, 2, 6, 5]);
    check(&unsorted, &[vec![9, 23, -3], vec![8, 12, 0]]);
}

#[test]
fn an_index_or_key_depending_on_an_earlier_search_prevents_batching() {
    let m = searches(&[1, 2, 4, 8]);
    for (b, at, replacement) in [
        (2, 0, bin(12, WrappingAdd, 9, 5)),
        (5, 0, bin(17, Sub, 15, 4)),
        (5, 3, bin(20, Mul, 19, 7)),
        (7, 0, bin(24, Add, 19, 7)),
    ] {
        let mut f = m.functions[0].clone();
        f.blocks[b].insts[at] = replacement;
        let cfg = word_ir::cfg::ControlFlow::new(&f);
        assert!(!super::super::run(&mut f, &cfg));
    }
}
