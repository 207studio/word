enum Option<T> { None, Some(T) }

fn pick(k: i64) -> Option<Option<i64>> eff { io } {
    io.println(k);
    if k == 50 { ret .None; }
    if k == 51 { ret .Some(.None); }
    ret .Some(.Some(k));
}

fn nested(k: i64) -> Option<bool> eff { io } {
    let x: i64 = match k {
        49 => 0,
        _ => match k {
            53 => 1,
            _ => @site@,
        },
    };
    io.println(x);
    ret .Some(x == k);
}

fn observe(k: i64) eff { io } {
    match nested(k) {
        .None => { io.println(54); },
        .Some(v) => { if v { io.println(55); } else { io.println(56); } },
    }
}

fn main() -> i64 eff { io } {
    observe(49);
    observe(50);
    observe(51);
    observe(52);
    observe(53);
    ret 0;
}
