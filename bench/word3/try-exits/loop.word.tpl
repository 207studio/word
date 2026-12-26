enum Option<T> { None, Some(T) }

fn check(i: i64, fail: bool) -> Option<bool> eff { io } {
    io.println(i);
    if i == 2 && fail { ret .None; }
    ret .Some(i < 2);
}

fn run_loop(fail: bool) -> Option<i64> eff { io } {
    let i: i64 = 0;
    @site@
        inv i >= 0 && i <= 2
        dec 2 - i
    {
        @site@ { break; }
        io.println(70);
        i = i + 1;
    }
    io.println(71);
    ret .Some(i);
}

fn main() -> i64 eff { io } {
    match run_loop(false) {
        .Some(v) => { io.println(v); },
        .None => { ret 1; },
    }
    match run_loop(true) {
        .None => { io.println(72); ret 0; },
        .Some(v) => { ret 2; },
    }
}
