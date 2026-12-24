use std::collections::{BTreeMap, HashMap, HashSet};
use word_ast::ast::{BinOp, ConstDecl, Expr, ExprKind, Program, Type, UnOp};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstVal {
    Int(i128),
    Bool(bool),
    Float(u64),
}

#[derive(Debug, Default, Clone)]
pub struct ConstTable {
    pub values: BTreeMap<String, ConstVal>,
}

impl ConstTable {
    pub fn get_usize(&self, crate_name: &str, name: &str) -> Option<usize> {
        let val = self.get_i128(crate_name, name)?;
        usize::try_from(val).ok()
    }

    pub fn get_i64(&self, crate_name: &str, name: &str) -> Option<i64> {
        let val = self.get_i128(crate_name, name)?;
        i64::try_from(val).ok()
    }

    pub fn get_i128(&self, crate_name: &str, name: &str) -> Option<i128> {
        if !crate_name.is_empty() && !name.contains("::") {
            let qual = format!("{}::{}", crate_name, name);
            if let Some(ConstVal::Int(v)) = self.values.get(&qual) {
                return Some(*v);
            }
            let mangled = format!("{}__{}", crate_name.replace('-', "_"), name);
            if let Some(ConstVal::Int(v)) = self.values.get(&mangled) {
                return Some(*v);
            }
        }
        if let Some(ConstVal::Int(v)) = self.values.get(name) {
            return Some(*v);
        }
        if name.contains("::") {
            let mangled = name.replace("::", "__");
            if let Some(ConstVal::Int(v)) = self.values.get(&mangled) {
                return Some(*v);
            }
        }
        None
    }

    pub fn as_i64_map(&self) -> HashMap<String, i64> {
        let mut out = HashMap::new();
        for (k, v) in &self.values {
            if let ConstVal::Int(n) = v {
                if let Ok(i) = i64::try_from(*n) {
                    out.insert(k.clone(), i);
                }
            }
        }
        out
    }
}

pub fn eval_program_consts(program: &Program) -> ConstTable {
    let mut by_key: HashMap<String, &ConstDecl> = HashMap::new();
    let mut keys: Vec<String> = Vec::with_capacity(program.consts.len());
    for c in &program.consts {
        let key = const_key(&c.crate_name, &c.name);
        by_key.insert(key.clone(), c);
        by_key.entry(c.name.clone()).or_insert(c);
        keys.push(key);
    }
    let mut table = ConstTable::default();
    let mut visiting = HashSet::new();
    for key in keys {
        let _ = eval_named(&key, &by_key, &mut table, &mut visiting, 0);
    }
    for c in &program.consts {
        let key = const_key(&c.crate_name, &c.name);
        if let Some(&val) = table.values.get(&key) {
            table.values.entry(c.name.clone()).or_insert(val);
            if !c.crate_name.is_empty() && !c.name.contains("::") {
                let mangled = format!("{}__{}", c.crate_name.replace('-', "_"), c.name);
                table.values.entry(mangled).or_insert(val);
            }
        }
    }
    table
}

fn const_key(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() || name.contains("::") {
        name.to_string()
    } else {
        format!("{}::{}", crate_name, name)
    }
}

fn lookup_decl<'a>(
    crate_name: &str,
    name: &str,
    by_key: &HashMap<String, &'a ConstDecl>,
) -> Option<(String, &'a ConstDecl)> {
    if !crate_name.is_empty() && !name.contains("::") {
        let qual = format!("{}::{}", crate_name, name);
        if let Some(&d) = by_key.get(&qual) {
            return Some((qual, d));
        }
        let mangled = format!("{}__{}", crate_name.replace('-', "_"), name);
        if let Some(&d) = by_key.get(&mangled) {
            return Some((const_key(&d.crate_name, &d.name), d));
        }
    }
    if let Some(&d) = by_key.get(name) {
        return Some((const_key(&d.crate_name, &d.name), d));
    }
    if name.contains("::") {
        let mangled = name.replace("::", "__");
        if let Some(&d) = by_key.get(&mangled) {
            return Some((const_key(&d.crate_name, &d.name), d));
        }
    }
    None
}

fn eval_named(
    key: &str,
    by_key: &HashMap<String, &ConstDecl>,
    table: &mut ConstTable,
    visiting: &mut HashSet<String>,
    depth: usize,
) -> Option<ConstVal> {
    if let Some(&v) = table.values.get(key) {
        return Some(v);
    }
    if depth > 64 || !visiting.insert(key.to_string()) {
        return None;
    }
    let decl = *by_key.get(key)?;
    let val = eval_expr(&decl.crate_name, &decl.value, by_key, table, visiting, depth + 1);
    visiting.remove(key);
    if let Some(v) = val {
        table.values.insert(key.to_string(), v);
    }
    val
}

fn eval_expr(
    crate_name: &str,
    expr: &Expr,
    by_key: &HashMap<String, &ConstDecl>,
    table: &mut ConstTable,
    visiting: &mut HashSet<String>,
    depth: usize,
) -> Option<ConstVal> {
    if depth > 64 {
        return None;
    }
    match &expr.kind {
        ExprKind::Int(n) => Some(ConstVal::Int(*n as i128)),
        ExprKind::Bool(b) => Some(ConstVal::Bool(*b)),
        ExprKind::Float(bits) => Some(ConstVal::Float(*bits)),
        ExprKind::Var(name) => {
            let (k, _) = lookup_decl(crate_name, name, by_key)?;
            eval_named(&k, by_key, table, visiting, depth + 1)
        }
        ExprKind::UnOp(UnOp::Neg, x) => match eval_expr(crate_name, x, by_key, table, visiting, depth + 1)? {
            ConstVal::Int(n) => n.checked_neg().map(ConstVal::Int),
            _ => None,
        },
        ExprKind::UnOp(UnOp::Not, x) => match eval_expr(crate_name, x, by_key, table, visiting, depth + 1)? {
            ConstVal::Bool(b) => Some(ConstVal::Bool(!b)),
            _ => None,
        },
        ExprKind::Cast(x, to) => match eval_expr(crate_name, x, by_key, table, visiting, depth + 1)? {
            ConstVal::Int(n) if to.is_integer() => {
                let (lo, hi) = to.int_bounds()?;
                (n >= lo && n <= hi).then_some(ConstVal::Int(n))
            }
            ConstVal::Bool(b) if to.is_integer() => Some(ConstVal::Int(if b { 1 } else { 0 })),
            _ => None,
        },
        ExprKind::BinOp(op, l, r) => {
            let lv = eval_expr(crate_name, l, by_key, table, visiting, depth + 1)?;
            let rv = eval_expr(crate_name, r, by_key, table, visiting, depth + 1)?;
            match (op, lv, rv) {
                (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_add(b).map(ConstVal::Int),
                (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_sub(b).map(ConstVal::Int),
                (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => a.checked_mul(b).map(ConstVal::Int),
                (BinOp::Div, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => a.checked_div(b).map(ConstVal::Int),
                (BinOp::Mod, ConstVal::Int(a), ConstVal::Int(b)) if b != 0 => a.checked_rem(b).map(ConstVal::Int),
                (BinOp::BitAnd, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a & b)),
                (BinOp::BitOr, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a | b)),
                (BinOp::BitXor, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Int(a ^ b)),
                (BinOp::Shl, ConstVal::Int(a), ConstVal::Int(b)) if (0..64).contains(&b) => {
                    Some(ConstVal::Int((a as i64).wrapping_shl(b as u32) as i128))
                }
                (BinOp::Shr, ConstVal::Int(a), ConstVal::Int(b)) if (0..64).contains(&b) => {
                    Some(ConstVal::Int((a as i64).wrapping_shr(b as u32) as i128))
                }
                (BinOp::Eq, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a == b)),
                (BinOp::Ne, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a != b)),
                (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a < b)),
                (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a <= b)),
                (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a > b)),
                (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Some(ConstVal::Bool(a >= b)),
                (BinOp::And, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a && b)),
                (BinOp::Or, ConstVal::Bool(a), ConstVal::Bool(b)) => Some(ConstVal::Bool(a || b)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub fn fold_named_arrays_in_type(ty: &Type, crate_name: &str, consts: &ConstTable) -> Type {
    match ty {
        Type::NamedArray(elem, name) => {
            let e = fold_named_arrays_in_type(elem, crate_name, consts);
            if let Some(len) = consts.get_usize(crate_name, name) {
                Type::Array(Box::new(e), len)
            } else {
                Type::NamedArray(Box::new(e), name.clone())
            }
        }
        Type::Array(elem, n) => Type::Array(Box::new(fold_named_arrays_in_type(elem, crate_name, consts)), *n),
        Type::Slice(elem) => Type::Slice(Box::new(fold_named_arrays_in_type(elem, crate_name, consts))),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| fold_named_arrays_in_type(a, crate_name, consts)).collect(),
        },
        other => other.clone(),
    }
}
