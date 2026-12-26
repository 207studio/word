struct Tag { id: i64 }
drop Tag(self) eff { io } { io.println(self.id); }

fn take(own item: Tag, v: i64) -> i64 eff { io } { ret item.id & v; }

fn apply<F: FnOnce(i64) -> i64 eff { io }>(f: F, x: i64, run: bool) -> i64 eff { io } {
    if run { ret f(x); }
    ret 0;
}

pub fn probe(id: i64, x: i64, run: bool) -> i64 eff { io } {
    let item = Tag { id: id };
    ret apply(move |v| take(item, v), x, run);
}

fn main() -> i64 eff { io } {
    let called = probe(58, 47, true);
    let unused = probe(59, 47, false);
    ret called ^ unused;
}
