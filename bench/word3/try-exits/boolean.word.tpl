enum Option<T> { None, Some(T) }

fn gate(k: i64) -> Option<bool> eff { io } {
    io.println(k);
    if k == 60 { ret .Some(true); }
    ret .None;
}

fn both(flag: bool) -> Option<i64> eff { io } {
    let a = @site@;
    let b = @site@;
    let c = @site@;
    if a || !b || !c { ret .Some(0); }
    let d = @site@;
    io.println(92);
    ret .Some(1);
}

fn main() -> i64 eff { io } {
    match both(false) {
        .None => { io.println(62); ret 0; },
        .Some(v) => { ret 1; },
    }
}
