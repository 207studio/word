enum Result<T, E> { Ok(T), Err(E) }
struct Meter { len: i64 }

fn fail() -> Result<i64, i64> eff { io } {
    io.println(80);
    ret .Err(83);
}

fn update(inout m: Meter, inout stamp: i64) -> Result<bool, i64> eff { io } {
    m.len = 81;
    stamp = 82;
    let x = @site@;
    m.len = 0;
    stamp = 0;
    ret .Ok(x > 0);
}

fn main() -> i64 eff { io } {
    let m = Meter { len: 10 };
    let stamp: i64 = 11;
    match update(m, stamp) {
        .Ok(v) => { ret 1; },
        .Err(e) => { io.println(m.len); io.println(stamp); io.println(e); ret 0; },
    }
}
