enum Option<T> { None, Some(T) }
struct Pair { a: i64, b: i64 }

impl Pair {
    fn use_second(view self, n: i64) -> i64 eff { io } {
        io.println(n);
        ret self.b;
    }
}

fn mark(k: i64) -> i64 eff { io } {
    io.println(k);
    ret k;
}

fn get(k: i64) -> Option<i64> eff { io } {
    io.println(k);
    if k == 108 { ret .None; }
    ret .Some(k);
}

fn receiver() -> Option<Pair> eff { io } {
    io.println(105);
    ret .Some(Pair { a: 1, b: 107 });
}

fn aggregate() -> Option<i64> eff { io } {
    @site@
    ret .Some(p.b);
}

fn main() -> i64 eff { io } {
    match aggregate() {
        .Some(v) => { ret 1; },
        .None => { io.println(110); ret 0; },
    }
}
