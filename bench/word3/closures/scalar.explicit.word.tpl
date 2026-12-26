fn body(mask: i64, v: i64) -> i64 { ret v & mask; }
fn apply(mask: i64, x: i64) -> i64 { ret body(mask, x); }

pub fn probe(mask: i64, x: i64) -> i64 {
    ret apply(mask, x);
}

fn main() -> i64 {
    let a = probe(58, 47);
    let b = probe(16, 47);
    ret a ^ b;
}
