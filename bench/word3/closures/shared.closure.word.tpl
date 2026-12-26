struct Tag { id: i64 }
drop Tag(self) eff { io } { io.println(self.id); }

fn read(view item: Tag, v: i64) -> i64 { ret item.id & v; }
fn apply<F: Fn(i64) -> i64>(f: F, x: i64) -> i64 { ret f(x); }

pub fn probe(id: i64, x: i64) -> i64 eff { io } {
    let item = Tag { id: id };
    let value = apply(|v| read(item, v), x);
    ret value & item.id;
}

fn main() -> i64 eff { io } { ret probe(58, 47); }
