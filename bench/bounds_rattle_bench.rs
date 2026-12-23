use std::hint::black_box;
use std::time::Instant;

#[inline(never)]
fn lookup_sum(tbl: &[i64], iters: i64) -> i64 {
    let mut i: i64 = 0;
    let mut acc: i64 = 0;
    while i < iters {
        let idx = ((i.wrapping_mul(7).wrapping_add(acc)) & 15) as usize;
        acc = acc.wrapping_add(tbl[idx]);
        i += 1;
    }
    acc
}

fn main() {
    let tbl = black_box(vec![3i64, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9, 3]);
    let t0 = Instant::now();
    let res = lookup_sum(&tbl, black_box(50_000_000));
    let us = t0.elapsed().as_micros();
    println!("{}", res);
    println!("{}", us);
}
