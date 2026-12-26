enum Result<T, E> { Ok(T), Err(E) }
struct Tag { n: i64 }
drop Tag(self) eff { io } { io.println(self.n); }

fn first() -> Tag eff { io } {
    io.println(10);
    ret Tag { n: 20 };
}

fn middle() -> Result<i64, Tag> eff { io } {
    io.println(11);
    let error = Tag { n: 22 };
    io.println(12);
    ret .Err(error);
}

fn later() -> i64 eff { io } { io.println(90); ret 3; }

fn combine(own a: Tag, b: i64, c: i64) -> bool eff { io } {
    io.println(91);
    ret true;
}

fn outer() -> Result<bool, Tag> eff { io } {
    let local = Tag { n: 21 };
    @site@
}

fn main() -> i64 eff { io } {
    match outer() {
        .Ok(v) => { ret 1; },
        .Err(e) => { if e.n != 22 { ret 2; } ret 0; },
    }
}
