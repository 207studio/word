fn inner(mask: i64, v: i64, w: i64) -> i64 { ret (w & mask) ^ v; }
fn invoke(mask: i64, v: i64, x: i64) -> i64 { ret inner(mask, v, x); }
fn outer(mask: i64, v: i64) -> i64 { ret invoke(mask, v, 47); }
fn apply(mask: i64, x: i64) -> i64 { ret outer(mask, x); }

pub fn probe(mask: i64, x: i64) -> i64 {
    ret apply(mask, x);
}

fn main() -> i64 { ret probe(63, 5); }
