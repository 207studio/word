struct Tag { id: i64 }
drop Tag(self) eff { io } { io.println(self.id); }

fn read(view item: Tag, v: i64) -> i64 { ret item.id & v; }
fn body(view item: Tag, v: i64) -> i64 { ret read(item, v); }
fn apply(view item: Tag, x: i64) -> i64 { ret body(item, x); }

pub fn probe(id: i64, x: i64) -> i64 eff { io } {
    let item = Tag { id: id };
    let value = apply(item, x);
    ret value & item.id;
}

fn main() -> i64 eff { io } { ret probe(58, 47); }
