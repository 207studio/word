use super::vector::{binary, binding, distinct, field, int, primitive, var, written};
use super::Operation;
use crate::summary::field_path;
use crate::UnitCx;
use std::collections::HashMap;
use word_ast::{BinOp, Expr, ExprKind, FnDecl, Ownership, Stmt, StmtKind, Type, UnOp};

fn result(s: &Stmt) -> Option<&Expr> {
    let StmtKind::Return(e) = &s.kind else {
        return None;
    };
    Some(e)
}

fn effect(s: &Stmt) -> Option<&Expr> {
    let StmtKind::Expr(e) = &s.kind else {
        return None;
    };
    Some(e)
}

fn branch(s: &Stmt) -> Option<(&Expr, &[Stmt])> {
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &s.kind
    else {
        return None;
    };
    else_body.is_empty().then_some((cond, then_body))
}

pub(super) fn map_arguments(decl: &word_ast::StructDecl) -> Option<(&str, &str)> {
    if !decl.is_opaque || decl.collection_kind()? != word_ast::CollectionKind::Map {
        return None;
    }
    decl.instance_suffix()?.split_once("__")
}

fn row_bytes(e: &Expr) -> Option<i64> {
    match &e.kind {
        ExprKind::Int(i) => Some(*i),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } if callee == "mem.size_of" && args.is_empty() => {
            let [ty] = type_args.as_slice() else {
                return None;
            };
            crate::array_ssa::flat_element(ty)
                .then(|| word_ir::layout::mem_width_of(ty).bytes() as i64)
        }
        ExprKind::BinOp(op, a, b) => {
            let (x, y) = (row_bytes(a)?, row_bytes(b)?);
            match op {
                BinOp::Add => x.checked_add(y),
                BinOp::Mul => x.checked_mul(y),
                BinOp::Div => x.checked_div(y),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn preserves_pairs_on_resize(f: &FnDecl) -> Option<()> {
    let [buffer, capacity] = f.params.as_slice() else {
        return None;
    };
    let [width, bytes, check, resize, slots, update, done] = f.body.as_slice() else {
        return None;
    };
    let b = &buffer.name;
    let cap = &capacity.name;
    for stmt in [width, bytes] {
        if !matches!(
            stmt.kind,
            StmtKind::Let {
                ownership: Ownership::Copy,
                ty: Type::Infer | Type::I64,
                ..
            }
        ) {
            return None;
        }
    }
    let (stride, size) = binding(width)?;
    let (total, byte_count) = binding(bytes)?;
    let row = row_bytes(size)?;
    let (count, unit) = binary(byte_count, BinOp::Mul)?;
    let (limit, rejected) = branch(check)?;
    let (tested, max) = binary(limit, BinOp::Gt)?;
    let [failure] = rejected else { return None };
    let StmtKind::If {
        cond,
        then_body,
        else_body,
    } = &resize.kind
    else {
        return None;
    };
    let (allocated, zero) = binary(cond, BinOp::Gt)?;
    let ([free, grow], [create]) = (then_body.as_slice(), else_body.as_slice()) else {
        return None;
    };
    let [old_slots, old_slot_bytes] = primitive(effect(free)?, "mem.free", &[])? else {
        return None;
    };
    let (old_capacity, slot_width) = binary(old_slot_bytes, BinOp::Mul)?;
    let (growth, replace) = branch(grow)?;
    let (requested, previous) = binary(growth, BinOp::Gt)?;
    let [reallocate] = replace else { return None };
    let [ptr, old_bytes, new_bytes] =
        primitive(written(reallocate, b, "pairs")?, "mem.realloc", &[])?
    else {
        return None;
    };
    let (previous_cap, previous_stride) = binary(old_bytes, BinOp::Mul)?;
    let [initial] = primitive(written(create, b, "pairs")?, "mem.alloc", &[])? else {
        return None;
    };
    let [slot_bytes] = primitive(written(slots, b, "slots")?, "mem.alloc", &[])? else {
        return None;
    };
    let (new_cap, slot_size) = binary(slot_bytes, BinOp::Mul)?;
    (f.crate_name == "std-alloc"
        && buffer.ownership == Ownership::Inout
        && capacity.ownership == Ownership::Copy
        && capacity.ty == Type::I64
        && distinct(f, &[stride, total])
        && row == 16
        && var(count, cap)
        && var(unit, stride)
        && var(tested, total)
        && int(max, 268435456)
        && matches!(result(failure)?.kind, ExprKind::Bool(false))
        && field(allocated, b, "cap")
        && int(zero, 0)
        && field(old_slots, b, "slots")
        && field(old_capacity, b, "cap")
        && int(slot_width, 5)
        && var(requested, cap)
        && field(previous, b, "cap")
        && field(ptr, b, "pairs")
        && field(previous_cap, b, "cap")
        && var(previous_stride, stride)
        && var(new_bytes, total)
        && var(initial, total)
        && var(new_cap, cap)
        && int(slot_size, 5)
        && var(written(update, b, "cap")?, cap)
        && matches!(result(done)?.kind, ExprKind::Bool(true)))
    .then_some(())
}

#[derive(Clone, Copy)]
enum Role {
    Insert,
    Get,
    Contains,
    Remove,
    Find,
    Probe,
    Matches,
    Equal,
    Hash,
    Mix,
    StoredHash,
    Tag,
    Vacant,
    Gap,
    Prepare,
    Grow,
    Place,
    Append,
    RemoveSlot,
    SlotOf,
    Erase,
    Capacity,
    GrowCapacity,
    Resize,
    Control,
    Overflow,
    Position,
    Mark,
    Key,
    Read,
    Replace,
    Push,
    SwapRemove,
}

enum Pattern<'a> {
    Path(&'static str, &'static [&'static str]),
    Int(i64),
    Bool(bool),
    Binary(BinOp, &'a [Self; 2]),
    Cast(&'a Self, &'a Type),
    Primitive(&'static str, &'a [Type], &'a [Self]),
    Call(Role, &'a [Self]),
    Option(Option<&'a Self>),
    Bind(&'static str, &'a Type, &'a Self),
    Assign(&'static str, &'static [&'static str], &'a Self),
    Return(&'a Self),
    If(&'a Self, &'a [Self], &'a [Self]),
    While(&'a Self, &'a [Self]),
}

macro_rules! pat {
    ((let $name:ident $ty:ident $e:tt)) => {Pattern::Bind(stringify!($name), $ty, &pat!($e))};
    ((set $root:ident $(.$field:ident)* = $e:tt)) => {
        Pattern::Assign(stringify!($root), &[$(stringify!($field)),*], &pat!($e))
    };
    ((ret $e:tt)) => {Pattern::Return(&pat!($e))};
    ((if $cond:tt {$($yes:tt)*} $({$($no:tt)*})?)) => {
        Pattern::If(&pat!($cond), &[$(pat!($yes)),*], &[$($(pat!($no)),*)?])
    };
    ((while $cond:tt {$($body:tt)*})) => {Pattern::While(&pat!($cond), &[$(pat!($body)),*])};
    ((as $e:tt $ty:ident)) => {Pattern::Cast(&pat!($e), $ty)};
    ((some $e:tt)) => {Pattern::Option(Some(&pat!($e)))};
    (none) => {Pattern::Option(None)};
    (true) => {Pattern::Bool(true)};
    (false) => {Pattern::Bool(false)};
    ([$role:ident $($arg:tt)*]) => {Pattern::Call(Role::$role, &[$(pat!($arg)),*])};
    ([$name:literal <$ty:ident> $($arg:tt)*]) => {
        Pattern::Primitive($name, std::slice::from_ref($ty), &[$(pat!($arg)),*])
    };
    ([$name:literal $($arg:tt)*]) => {
        Pattern::Primitive($name, &[], &[$(pat!($arg)),*])
    };
    (($name:ident $(.$field:ident)+)) => {
        Pattern::Path(stringify!($name), &[$(stringify!($field)),+])
    };
    ((stride $t:ident)) => {pat!((Mul (Div (Add ["mem.size_of" <$t>] 7) 8) 8))};
    ((row $k:ident $v:ident)) => {pat!((Mul (Add (Div (Add ["mem.size_of" <$k>] 7) 8) (Div (Add ["mem.size_of" <$v>] 7) 8)) 8))};
    (($op:ident $a:tt $b:tt)) => {Pattern::Binary(BinOp::$op, &[pat!($a), pat!($b)])};
    ((neg $n:literal)) => {Pattern::Int(-$n)};
    ($n:literal) => {Pattern::Int($n)};
    ($v:ident) => {Pattern::Path(stringify!($v), &[])};
}

struct Table<'a, 's, 'p> {
    cx: &'a UnitCx<'s, 'p>,
    map: &'a Type,
    buffer: Type,
    key: &'a Type,
    value: Type,
    option: Type,
}

struct Check<'a, 's, 'p> {
    table: &'a Table<'a, 's, 'p>,
    f: &'a FnDecl,
    names: HashMap<&'static str, &'a str>,
}

impl<'a> Check<'a, '_, '_> {
    fn bind(&mut self, id: &'static str, actual: &'a str) -> Option<()> {
        (!self.names.values().any(|s| *s == actual) && self.names.insert(id, actual).is_none())
            .then_some(())
    }

    fn block(&mut self, stmts: &'a [Stmt], expected: &[Pattern<'_>]) -> Option<()> {
        use Pattern as P;
        if stmts.len() != expected.len() {
            return None;
        }
        for (s, pat) in stmts.iter().zip(expected) {
            match (&s.kind, pat) {
                (
                    StmtKind::Let {
                        name,
                        value,
                        ty,
                        ownership: Ownership::Copy,
                        refinement: None,
                    },
                    P::Bind(id, t, expr),
                ) if ty == *t
                    || **t == Type::Infer
                        && matches!(expr, P::Primitive("mem.take", [result], _) if ty == result) =>
                {
                    self.expr(value, expr)?;
                    self.bind(id, name)?;
                }
                (StmtKind::Assign { name, value }, P::Assign(id, [], expr))
                    if name == *self.names.get(id)? =>
                {
                    self.expr(value, expr)?
                }
                (
                    StmtKind::FieldAssign {
                        target,
                        fields,
                        value,
                    },
                    P::Assign(id, path, expr),
                ) if target == *self.names.get(id)? && fields == *path => self.expr(value, expr)?,
                (StmtKind::Return(e), P::Return(expr)) => self.expr(e, expr)?,
                (
                    StmtKind::If {
                        cond,
                        then_body,
                        else_body,
                    },
                    P::If(test, yes, no),
                ) => {
                    self.expr(cond, test)?;
                    self.block(then_body, yes)?;
                    self.block(else_body, no)?;
                }
                (
                    StmtKind::While {
                        test_prefix,
                        cond,
                        body,
                        ..
                    },
                    P::While(test, steps),
                ) if test_prefix.is_empty() => {
                    self.expr(cond, test)?;
                    self.block(body, steps)?;
                }
                (StmtKind::Expr(e), P::Call(..) | P::Primitive(..)) => self.expr(e, pat)?,
                _ => return None,
            }
        }
        Some(())
    }

    fn args(&self, args: &[Expr], expected: &[Pattern<'_>]) -> Option<()> {
        if args.len() != expected.len() {
            return None;
        }
        args.iter()
            .zip(expected)
            .try_for_each(|(a, p)| self.expr(a, p))
    }

    fn expr(&self, e: &Expr, pat: &Pattern<'_>) -> Option<()> {
        use Pattern as P;
        match pat {
            P::Path(id, fields) => {
                let mut root = e;
                for field in fields.iter().rev() {
                    let ExprKind::FieldAccess(base, name) = &root.kind else {
                        return None;
                    };
                    if name != field {
                        return None;
                    }
                    root = base;
                }
                var(root, self.names.get(id)?).then_some(())
            }
            P::Int(n) => (int(e, *n)
                || matches!(&e.kind,ExprKind::UnOp(UnOp::Neg,x) if *n < 0 && int(x,-*n)))
            .then_some(()),
            P::Bool(b) => matches!(e.kind,ExprKind::Bool(x) if x==*b).then_some(()),
            P::Binary(op, [left, right]) => {
                let (a, b) = binary(e, *op)?;
                self.expr(a, left)?;
                self.expr(b, right)
            }
            P::Cast(expr, ty) => {
                let ExprKind::Cast(x, target) = &e.kind else {
                    return None;
                };
                (target == *ty).then_some(())?;
                self.expr(x, expr)
            }
            P::Primitive(name, types, args) => self.args(primitive(e, name, types)?, args),
            P::Call(role, expected) => {
                let ExprKind::Call {
                    args, type_args, ..
                } = &e.kind
                else {
                    return None;
                };
                if !type_args.is_empty() {
                    return None;
                }
                self.args(args, expected)?;
                let target = self.table.cx.resolve_call_sig(self.f, e)?;
                self.table.check(&target, *role)
            }
            P::Option(value) => {
                let ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    payload,
                    type_args,
                } = &e.kind
                else {
                    return None;
                };
                if !matches!(&self.table.option,Type::Enum(n) if n==enum_name)
                    || !type_args.is_empty()
                {
                    return None;
                }
                match (variant.as_str(), payload, value) {
                    ("Some", Some(x), Some(expr)) => self.expr(x, expr),
                    ("None", None, None) => Some(()),
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

impl Table<'_, '_, '_> {
    fn check(&self, f: &FnDecl, role: Role) -> Option<()> {
        use Ownership::{Copy, Inout, Own, View};
        use Role::*;
        let (map, buf, k, v, opt) = (self.map, &self.buffer, self.key, &self.value, &self.option);
        let (int, byte, position, boolean, unit, auto) = (
            &Type::I64,
            &Type::U8,
            &Type::U32,
            &Type::Bool,
            &Type::Unit,
            &Type::Infer,
        );
        let mut check = Check {
            table: self,
            f,
            names: HashMap::new(),
        };
        let owner = match role {
            Mix => "std-core",
            Capacity | GrowCapacity | Resize | Control | Overflow | Position | Mark | Key
            | Read | Replace | Push | SwapRemove => "std-alloc",
            _ => "std-collections",
        };
        if f.crate_name != owner
            || f.ret_ownership != if matches!(role, Key) { View } else { Copy }
            || f.is_lemma
            || f.is_extern_c
        {
            return None;
        }
        macro_rules! rule {
            (($($id:ident: $mode:ident $ty:ident),*) -> $ret:ident $($step:tt)*) => {{
                let params = [$( (stringify!($id), $mode, $ty) ),*];
                if f.ret_ty != *$ret || f.params.len()!=params.len() {return None;}
                for (p,(id,mode,ty)) in f.params.iter().zip(params) {
                    if p.ownership!=mode || p.ty != *ty {return None;}
                    check.bind(id,&p.name)?;
                }
                check.block(&f.body, &[$(pat!($step)),*])
            }};
        }
        match role {
            Insert => rule!((m:Inout map, key:Own k, val:Own v) -> opt
                (let h auto [Hash key])
                (let p auto [Vacant m h])
                (if (Ge p 0) {
                    (set m.used = (Add (m.used) 1))
                    [Push (m.table) p (as [Tag h] byte) key val]
                    (ret none)
                })
                (let i auto [Probe m key h false])
                (if (Ge i 0) {
                    (let old v [Replace (m.table) i val])
                    (ret (some old))
                })
                [Grow m h key val]
                (ret none)
            ),
            Get => rule!((m:View map, key:View k) -> opt
                (let i auto [Find m key])
                (if (Lt i 0) {(ret none)})
                (let val v [Read (m.table) i])
                (ret (some val))
            ),
            Contains => rule!((m:View map, key:View k) -> boolean
                (let i auto [Find m key])
                (if (Lt i 0) {(ret false)})
                (ret true)
            ),
            Find => rule!((m:View map, key:View k) -> int
                (ret [Probe m key [Hash key] false])
            ),
            Probe => rule!((m:View map, key:View k, h:Copy int, slot:Copy boolean) -> int
                (let size auto (m.table.cap))
                (if (Eq size 0) {(ret (neg 1))})
                (let mask auto (Sub size 1))
                (let p auto (BitAnd h mask))
                (let tag auto [Tag h])
                (let c int 0)
                (while (Lt c size) {
                    (let ctrl int (as [Control (m.table) p] int))
                    (if (Eq (BitAnd ctrl 254) tag) {
                        (let i auto [Position (m.table) p])
                        (if (Lt i (m.table.init)) {
                            (if [Matches key [Key (m.table) i]] {
                                (if slot {(ret p)})
                                (ret i)
                            })
                        })
                    })
                    (if (Eq (BitAnd ctrl 1) 0) {(ret (neg 1))})
                    (set p = (BitAnd (Add p 1) mask))
                    (set c = (Add c 1))
                })
                (ret (neg 1))
            ),
            Matches => rule!((query:View k, stored:View k) -> boolean (ret [Equal stored query])),
            Equal => rule!((a:View k, b:View k) -> boolean (ret (Eq a b))),
            StoredHash => rule!((x:View k) -> int (ret [Hash x])),
            Hash if *k == Type::I64 => rule!((x:View k) -> int (ret [Mix x])),
            Hash => rule!((x:View k) -> int
                (let high k 9223372036854775807)
                (if (Le x high) {(ret [Mix (as x int)])})
                (let low int (as (Sub (Sub x high) 1) int))
                (ret [Mix (Sub (Sub low 9223372036854775807) 1)])
            ),
            Mix => rule!((x:Copy int) -> int
                (let h auto ["wrapping_mul" x (neg 7046029254386353131)])
                (ret ["wrapping_add" h (Shr h 32)])
            ),
            Tag => rule!((h:Copy int) -> int (ret (BitOr (BitAnd (Shr h 56) 126) 128))),
            Vacant => rule!((m:View map, h:Copy int) -> int
                (let size auto (m.table.cap))
                (if (Gt (Mul (Add (m.used) 1) 8) (Mul size 7)) {(ret (neg 1))})
                (if (Ge (m.table.init) size) {(ret (neg 1))})
                (let p auto (BitAnd h (Sub size 1)))
                (if (Eq [Control (m.table) p] 0) {(ret p)})
                (ret (neg 1))
            ),
            Gap => rule!((m:Inout map, h:Copy int) -> int
                (let size auto (m.table.cap))
                (let mask auto (Sub size 1))
                (let p auto (BitAnd h mask))
                (let c int 0)
                (while (Lt c size) {
                    (if (Lt [Control (m.table) p] 128) {(ret p)})
                    [Overflow (m.table) p]
                    (set p = (BitAnd (Add p 1) mask))
                    (set c = (Add c 1))
                })
                ["rt.trap"]
            ),
            Prepare => rule!((m:Inout map) -> int
                (let count auto (m.table.init))
                (let cap auto (m.table.cap))
                (if (Gt (Mul (Add count 1) 8) (Mul cap 7)) {
                    (set cap = [Capacity (m.table)])
                } {
                    (if (Le (Mul (Add (m.used) 1) 16) (Mul cap 15)) {(ret 0)})
                })
                (if (Or (Lt cap 8) (Gt cap 16777216)) {["rt.trap"]})
                (if (Ne (Mod cap 8) 0) {["rt.trap"]})
                (if (Eq [Resize (m.table) cap] false) {["rt.trap"]})
                (set m.used = count)
                (ret count)
            ),
            Grow => rule!((m:Inout map, h:Copy int, key:Own k, val:Own v) -> unit
                (let count auto [Prepare m])
                (let j int 0)
                (while (Lt j count) {
                    (let mixed auto [StoredHash [Key (m.table) j]])
                    [Place m mixed j]
                    (set j = (Add j 1))
                })
                [Append m h key val]
            ),
            Place => rule!((m:Inout map, h:Copy int, i:Copy int) -> unit
                (let p auto [Gap m h])
                [Mark (m.table) p (as [Tag h] byte) i]
            ),
            Append => rule!((m:Inout map, h:Copy int, key:Own k, val:Own v) -> unit
                (let p auto [Gap m h])
                (let tag auto [Tag h])
                (if (Eq [Control (m.table) p] 0) {
                    (set m.used = (Add (m.used) 1))
                } {
                    (set tag = (BitOr (BitAnd tag 126) 129))
                })
                [Push (m.table) p (as tag byte) key val]
            ),
            Remove => rule!((m:Inout map, key:View k) -> opt
                (let slot auto [Probe m key [Hash key] true])
                (ret [RemoveSlot m slot])
            ),
            RemoveSlot => rule!((m:Inout map, slot:Copy int) -> opt
                (if (Lt slot 0) {(ret none)})
                (let i auto [Position (m.table) slot])
                (if (Ge i (m.table.init)) {["rt.trap"]})
                (let last auto (Sub (m.table.init) 1))
                (let other auto slot)
                (if (Ne i last) {
                    (let moved auto [StoredHash [Key (m.table) last]])
                    (set other = [SlotOf m moved last])
                })
                (ret (some [Erase m i slot other]))
            ),
            SlotOf => rule!((m:View map, h:Copy int, i:Copy int) -> int
                (let size auto (m.table.cap))
                (let mask auto (Sub size 1))
                (let p auto (BitAnd h mask))
                (let c int 0)
                (while (Lt c size) {
                    (let ctrl auto [Control (m.table) p])
                    (if (And (Ge ctrl 128) (Eq [Position (m.table) p] i)) {(ret p)})
                    (if (Eq (BitAnd ctrl 1) 0) {["rt.trap"]})
                    (set p = (BitAnd (Add p 1) mask))
                    (set c = (Add c 1))
                })
                ["rt.trap"]
            ),
            Erase => rule!((m:Inout map, i:Copy int, slot:Copy int, other:Copy int) -> v
                (let val v [SwapRemove (m.table) i slot other])
                (if (And (Eq [Control (m.table) slot] 0) (Gt (m.used) 0)) {
                    (set m.used = (Sub (m.used) 1))
                })
                (ret val)
            ),
            Capacity => rule!((b:View buf) -> int
                (let width auto (row k v))
                (ret ["max" [GrowCapacity (b.cap) (Mul (b.cap) width)] 8])
            ),
            GrowCapacity => rule!((cap:Copy int, bytes:Copy int) -> int
                (if (And (Ge cap 16) (Le bytes 1048576)) {(ret (Mul cap 4))})
                (ret (Mul cap 2))
            ),
            Resize => {
                if f.params.first()?.ty != *buf || f.ret_ty != *boolean {
                    return None;
                }
                preserves_pairs_on_resize(f)
            }
            Control => rule!((b:View buf, p:Copy int) -> byte (ret ["mem.load_u8" (b.slots) p])),
            Overflow => rule!((b:Inout buf, p:Copy int) -> unit
                (let tag auto (as ["mem.load_u8" (b.slots) p] int))
                (if (Ge tag 128) {
                    ["mem.store_u8" (b.slots) p (as (BitOr (BitAnd tag 126) 129) byte)]
                })
            ),
            Position => rule!((b:View buf, p:Copy int) -> int
                (ret (as ["mem.copy" <position> (b.slots) (Add (b.cap) (Mul p 4))] int))
            ),
            Mark => rule!((b:Inout buf, p:Copy int, tag:Copy byte, i:Copy int) -> unit
                ["mem.put" <position> (b.slots) (Add (b.cap) (Mul p 4)) (as i position)]
                ["mem.store_u8" (b.slots) p tag]
            ),
            Key => rule!((b:View buf, i:Copy int) -> k
                (let width auto (row k v))
                (ret ["mem.place" <k> (b.pairs) (Mul i width)])
            ),
            Read => rule!((b:View buf, i:Copy int) -> v
                (let stride auto (stride k))
                (let width auto (Add stride (stride v)))
                (ret ["mem.copy" <v> (b.pairs) (Add (Mul i width) stride)])
            ),
            Replace => rule!((b:Inout buf, i:Copy int, val:Own v) -> v
                (let stride auto (stride k))
                (let width auto (Add stride (stride v)))
                (let offset auto (Add (Mul i width) stride))
                (let old auto ["mem.take" <v> (b.pairs) offset])
                ["mem.put" <v> (b.pairs) offset val]
                (ret old)
            ),
            Push => rule!((b:Inout buf, p:Copy int, tag:Copy byte, key:Own k, val:Own v) -> unit
                (let stride auto (stride k))
                (let width auto (Add stride (stride v)))
                (let i auto (b.init))
                (let offset auto (Mul i width))
                ["mem.put" <k> (b.pairs) offset key]
                ["mem.put" <v> (b.pairs) (Add offset stride) val]
                (set b.init = (Add i 1))
                [Mark b p tag i]
            ),
            SwapRemove => rule!((b:Inout buf, i:Copy int, slot:Copy int, other:Copy int) -> v
                (let last auto (Sub (b.init) 1))
                (let ctrl auto [Control b slot])
                (if (Or (Lt ctrl 128) (Ne [Position b slot] i)) {["rt.trap"]})
                (if (Ne i last) {
                    (if (Or (Or (Eq other slot) (Lt [Control b other] 128)) (Ne [Position b other] last)) {["rt.trap"]})
                })
                (let stride auto (stride k))
                (let width auto (Add stride (stride v)))
                (let offset auto (Mul i width))
                (let key auto ["mem.take" <k> (b.pairs) offset])
                (let val auto ["mem.take" <v> (b.pairs) (Add offset stride)])
                ["mem.store_u8" (b.slots) slot (BitAnd ctrl 1)]
                (if (Ne i last) {
                    (let src auto (Mul last width))
                    (let mk auto ["mem.take" <k> (b.pairs) src])
                    (let mv auto ["mem.take" <v> (b.pairs) (Add src stride)])
                    ["mem.put" <k> (b.pairs) offset mk]
                    ["mem.put" <v> (b.pairs) (Add offset stride) mv]
                    ["mem.put" <position> (b.slots) (Add (b.cap) (Mul other 4)) (as i position)]
                })
                (set b.init = last)
                (ret val)
            ),
        }
    }
}

fn literal<'a>(stmt: &'a Stmt, ty: &Type) -> Option<&'a [(String, Expr)]> {
    let ExprKind::StructLit {
        name,
        fields,
        type_args,
    } = &result(stmt)?.kind
    else {
        return None;
    };
    (matches!(ty, Type::Struct(n) if n == name) && type_args.is_empty()).then_some(fields)
}

impl Table<'_, '_, '_> {
    fn empty(&self, f: &FnDecl) -> Option<()> {
        let [init, done] = f.body.as_slice() else {
            return None;
        };
        let StmtKind::Let {
            name,
            ownership: Ownership::Copy,
            ty,
            value,
            ..
        } = &init.kind
        else {
            return None;
        };
        let ExprKind::Call {
            args, type_args, ..
        } = &value.kind
        else {
            return None;
        };
        let [(table, base), (used, count)] = literal(done, self.map)? else {
            return None;
        };
        if *ty != self.buffer
            || !args.is_empty()
            || !type_args.is_empty()
            || table != "table"
            || !var(base, name)
            || used != "used"
            || !int(count, 0)
        {
            return None;
        }
        let new = self.cx.resolve_call_sig(f, value)?;
        let [stmt] = new.body.as_slice() else {
            return None;
        };
        let fields = literal(stmt, &self.buffer)?;
        (new.crate_name == "std-alloc"
            && new.params.is_empty()
            && new.ret_ty == self.buffer
            && fields.len() == 4
            && fields
                .iter()
                .zip(["slots", "pairs", "cap", "init"])
                .all(|((field, value), expected)| field == expected && int(value, 0)))
        .then_some(())
    }
}

impl UnitCx<'_, '_> {
    pub(super) fn table_operation(&self, f: &FnDecl) -> Option<Operation> {
        let [map, key, rest @ ..] = f.params.as_slice() else {
            return None;
        };
        if !matches!(key.ty, Type::I64 | Type::U64) || f.ret_ownership != Ownership::Copy {
            return None;
        }
        let Type::Struct(name) = &map.ty else {
            return None;
        };
        let decl = self.types.struct_decl(&f.crate_name, name)?;
        let [(table, buffer), (used, Type::I64)] = decl.fields.as_slice() else {
            return None;
        };
        let Type::Struct(buf) = buffer else {
            return None;
        };
        let raw = self.types.struct_decl(&f.crate_name, buf)?;
        let (key_name, value_name) = map_arguments(decl)?;
        if decl.crate_name != f.crate_name
            || table != "table"
            || used != "used"
            || raw.crate_name != "std-alloc"
            || !raw.is_opaque
            || raw.instance_suffix()? != decl.instance_suffix()?
            || raw.fields.len() != 4
            || !raw
                .fields
                .iter()
                .zip(["slots", "pairs", "cap", "init"])
                .all(|((n, t), field)| n == field && *t == Type::I64)
            || key.ty.display() != key_name
        {
            return None;
        }
        let [len] = decl.models.as_slice() else {
            return None;
        };
        let [init, cap] = raw.models.as_slice() else {
            return None;
        };
        if len.name != "len"
            || len.ty != Type::I64
            || field_path(&len.expr)? != "table.len"
            || init.name != "len"
            || init.ty != Type::I64
            || !var(&init.expr, "init")
            || cap.name != "capacity"
            || cap.ty != Type::I64
            || !var(&cap.expr, "cap")
        {
            return None;
        }
        let value = super::scalar_type(value_name)?;
        let option = self
            .option_variants(&f.ret_ty)
            .is_some_and(|(some, _)| some.payload.as_ref() == Some(&value));
        let (role, op) = match (map.ownership, rest, &f.ret_ty) {
            (Ownership::Inout, [v], _)
                if v.ty == value && v.ownership == Ownership::Own && option =>
            {
                (Role::Insert, Operation::Insert)
            }
            (Ownership::View, [], _) if option => (Role::Get, Operation::Find),
            (Ownership::View, [], Type::Bool) => (Role::Contains, Operation::Contains),
            (Ownership::Inout, [], _) if option => (Role::Remove, Operation::Remove),
            _ => return None,
        };
        let proof = Table {
            cx: self,
            map: &map.ty,
            buffer: buffer.clone(),
            key: &key.ty,
            value,
            option: f.ret_ty.clone(),
        };
        for constructor in self.program.functions.iter().filter(|g| {
            g.crate_name == decl.crate_name && g.params.is_empty() && g.ret_ty == map.ty
        }) {
            proof.empty(constructor)?;
        }
        if key.ownership == Ownership::Copy {
            let [stmt] = f.body.as_slice() else {
                return None;
            };
            let call = result(stmt)?;
            let ExprKind::Call {
                args, type_args, ..
            } = &call.kind
            else {
                return None;
            };
            if !type_args.is_empty()
                || args.len() != f.params.len()
                || !args.iter().zip(&f.params).all(|(e, p)| var(e, &p.name))
            {
                return None;
            }
            proof.check(&*self.resolve_call_sig(f, call)?, role)?;
        } else {
            proof.check(f, role)?;
        }
        Some(op)
    }
}
