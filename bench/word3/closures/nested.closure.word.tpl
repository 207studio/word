fn invoke<G: Fn(i64) -> i64>(g: G, x: i64) -> i64 { ret g(x); }
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }

pub fn probe(mask: i64, x: i64) -> i64 {
    ret apply(|v| invoke(|w| (w & mask) ^ v, 47), x);
}

fn main() -> i64 { ret probe(63, 5); }
