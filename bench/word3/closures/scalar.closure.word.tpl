fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }

pub fn probe(mask: i64, x: i64) -> i64 {
    ret apply(|v| v & mask, x);
}

fn main() -> i64 {
    let a = probe(58, 47);
    let b = probe(16, 47);
    ret a ^ b;
}
