fn apply<F: FnMut(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }

pub fn probe(seed: i64, x: i64) -> i64 {
    let state = seed;
    let value = apply(|v| {
        state = state ^ v;
        ret state;
    }, x);
    ret state & value;
}

fn main() -> i64 { ret probe(40, 2); }
