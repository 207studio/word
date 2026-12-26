fn body(v: i64) -> i64 { ret v & 63; }
fn apply(x: i64) -> i64 { ret body(x); }

pub fn probe(x: i64) -> i64 {
    ret apply(x);
}

fn main() -> i64 { ret probe(106); }
