fn body(inout state: i64, v: i64) -> i64 {
    state = state ^ v;
    ret state;
}

fn apply(inout state: i64, x: i64) -> i64 { ret body(state, x); }

pub fn probe(seed: i64, x: i64) -> i64 {
    let state = seed;
    let value = apply(state, x);
    ret state & value;
}

fn main() -> i64 { ret probe(40, 2); }
