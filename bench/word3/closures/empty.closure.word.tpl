fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }

pub fn probe(x: i64) -> i64 {
    ret apply(|v| v & 63, x);
}

fn main() -> i64 { ret probe(106); }
