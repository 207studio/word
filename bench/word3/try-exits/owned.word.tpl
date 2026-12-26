enum Result<T, E> { Ok(T), Err(E) }
struct Tag { n: i64 }
drop Tag(self) eff { io } { io.println(self.n); }

fn make(n: i64) -> Result<Tag, Tag> eff { io } {
    io.println(n);
    if n == 33 { ret .Err(Tag { n: 43 }); }
    if n == 32 { ret .Ok(Tag { n: 42 }); }
    ret .Ok(Tag { n: 41 });
}

fn outer() -> Result<bool, Tag> eff { io } {
    @site@
    let source = make(32);
    let live = @site@;
    if live.n != 42 { ret .Ok(false); }
    let next = @site@;
    ret .Ok(next.n == 0);
}

fn main() -> i64 eff { io } {
    match outer() {
        .Err(e) => { io.println(34); ret 0; },
        .Ok(v) => { ret 1; },
    }
}
