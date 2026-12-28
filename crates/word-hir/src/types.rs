use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use word_ast::ast::{DropInfo, Expr, Program, Type};

use crate::ids::canonical_key;

const MAX_DROP_DEPTH: usize = 24;
const MAX_SLICE_PATHS: usize = 1024;
const MAX_SLICE_PATH_STEPS: usize = 8192;

pub(crate) type StructFields = HashMap<String, Vec<(String, Type, Option<Expr>)>>;
pub(crate) type EnumPayloads = HashMap<String, Vec<Type>>;

type NodeKey = (String, String, usize);

pub(crate) struct TypeTables {
    pub drop_info: DropInfo,
    const_types: HashMap<String, Type>,
    pub struct_fields: StructFields,
    pub view_fields: HashMap<String, BTreeSet<String>>,
    pub enum_payloads: EnumPayloads,
    struct_params: HashMap<String, Vec<String>>,
    tuple_arities: HashMap<String, usize>,
    enum_params: HashMap<String, Vec<String>>,
    variants: HashMap<(String, String), Option<Type>>,
    slice_structs: HashSet<String>,
    slice_enums: HashSet<String>,
    may_free_memo: RefCell<HashMap<NodeKey, bool>>,
    slice_path_memo: RefCell<HashMap<String, Option<Rc<BTreeSet<String>>>>>,
}

fn qualified<'a, V>(map: &'a HashMap<String, V>, crate_name: &str, name: &str) -> Option<&'a V> {
    map.get(&canonical_key(crate_name, name))
        .or_else(|| map.get(name))
}

pub(crate) fn substitute(ty: &Type, params: &[String], args: &[Type]) -> Type {
    let sub = |t: &Type| Box::new(substitute(t, params, args));
    match ty {
        Type::TypeParam(p) => params
            .iter()
            .position(|x| x == p)
            .and_then(|i| args.get(i))
            .unwrap_or(ty)
            .clone(),
        Type::Array(e, n) => Type::Array(sub(e), *n),
        Type::NamedArray(e, n) => Type::NamedArray(sub(e), n.clone()),
        Type::Slice(e) => Type::Slice(sub(e)),
        Type::Generic { name, args: inner } => Type::Generic {
            name: name.clone(),
            args: inner.iter().map(|t| substitute(t, params, args)).collect(),
        },
        _ => ty.clone(),
    }
}

pub(crate) fn inferred_tuple(name: &str, args: Vec<Type>) -> Type {
    let mut pending = args.iter().collect::<Vec<_>>();
    let mut remaining = crate::typeck::TYPE_NODE_BUDGET - 1;
    while let Some(ty) = pending.pop() {
        if remaining == 0 {
            return Type::Infer;
        }
        remaining -= 1;
        match ty {
            Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t) => pending.push(t),
            Type::Generic { args, .. } => pending.extend(args),
            _ => {}
        }
    }
    Type::Generic {
        name: name.into(),
        args,
    }
}

impl TypeTables {
    pub fn new(program: &Program) -> Self {
        let mut t = TypeTables {
            drop_info: DropInfo::new(program),
            const_types: HashMap::new(),
            struct_fields: HashMap::new(),
            view_fields: HashMap::new(),
            enum_payloads: HashMap::new(),
            struct_params: HashMap::new(),
            tuple_arities: HashMap::new(),
            enum_params: HashMap::new(),
            variants: HashMap::new(),
            slice_structs: HashSet::new(),
            slice_enums: HashSet::new(),
            may_free_memo: RefCell::new(HashMap::new()),
            slice_path_memo: RefCell::new(HashMap::new()),
        };
        let names = |crate_name: &str, name: &str| {
            let mut out = vec![name.to_string()];
            if !crate_name.is_empty() && !name.contains("::") {
                out.push(format!("{}::{}", crate_name, name));
            }
            out
        };
        for c in &program.consts {
            for key in names(&c.crate_name, &c.name) {
                t.const_types.insert(key, c.ty.clone());
            }
        }
        for s in &program.structs {
            let fs: Vec<(String, Type, Option<Expr>)> = s
                .fields
                .iter()
                .enumerate()
                .map(|(i, (n, t))| (n.clone(), t.clone(), s.defaults.get(i).cloned().flatten()))
                .collect();
            let arity =
                word_ast::tuple_arity(s.mono_origin.as_deref().unwrap_or(&s.name)).filter(|&n| {
                    n == s.fields.len()
                        && s.fields
                            .iter()
                            .enumerate()
                            .all(|(i, (name, _))| *name == i.to_string())
                });
            for key in names(&s.crate_name, &s.name) {
                if let Some(n) = arity {
                    t.tuple_arities.insert(key.clone(), n);
                }
                if !s.view_fields.is_empty() {
                    t.view_fields
                        .insert(key.clone(), s.view_fields.iter().cloned().collect());
                }
                t.struct_fields.insert(key.clone(), fs.clone());
                t.struct_params.insert(key, s.type_params.clone());
            }
        }
        for e in &program.enums {
            let ps: Vec<Type> = e
                .variants
                .iter()
                .filter_map(|v| v.payload.clone())
                .collect();
            for key in names(&e.crate_name, &e.name) {
                t.enum_payloads.insert(key.clone(), ps.clone());
                t.enum_params.insert(key.clone(), e.type_params.clone());
                for v in &e.variants {
                    t.variants
                        .insert((key.clone(), v.name.clone()), v.payload.clone());
                }
            }
        }
        t.close_slice_types();
        t
    }

    fn close_slice_types(&mut self) {
        let mut users: HashMap<&str, Vec<(bool, &str)>> = HashMap::new();
        let members = self
            .struct_fields
            .iter()
            .map(|(n, fs)| {
                (
                    true,
                    n.as_str(),
                    fs.iter().map(|f| &f.1).collect::<Vec<_>>(),
                )
            })
            .chain(
                self.enum_payloads
                    .iter()
                    .map(|(n, ps)| (false, n.as_str(), ps.iter().collect())),
            )
            .collect::<Vec<_>>();
        for (is_struct, name, tys) in &members {
            let mut stack: Vec<&Type> = tys.clone();
            while let Some(ty) = stack.pop() {
                match ty {
                    Type::Array(e, _) | Type::NamedArray(e, _) => stack.push(e),
                    Type::Struct(n) | Type::Enum(n) => {
                        users.entry(n).or_default().push((*is_struct, name));
                    }
                    Type::Generic { name: n, args } => {
                        users.entry(n).or_default().push((*is_struct, name));
                        stack.extend(args);
                    }
                    _ => {}
                }
            }
        }
        let mut structs = HashSet::new();
        let mut enums = HashSet::new();
        let mut work: Vec<(bool, &str)> = members.iter().map(|m| (m.0, m.1)).collect();
        while let Some((is_struct, name)) = work.pop() {
            if (is_struct && structs.contains(name)) || (!is_struct && enums.contains(name)) {
                continue;
            }
            let hit = if is_struct {
                self.struct_fields
                    .get(name)
                    .is_some_and(|fs| fs.iter().any(|f| self.slice_in(&f.1, &structs, &enums)))
            } else {
                self.enum_payloads
                    .get(name)
                    .is_some_and(|ps| ps.iter().any(|p| self.slice_in(p, &structs, &enums)))
            };
            if hit {
                if is_struct {
                    structs.insert(name.to_string());
                } else {
                    enums.insert(name.to_string());
                }
                if let Some(us) = users.get(name) {
                    work.extend(us.iter().copied());
                }
            }
        }
        self.slice_structs = structs;
        self.slice_enums = enums;
    }

    fn slice_in(&self, ty: &Type, structs: &HashSet<String>, enums: &HashSet<String>) -> bool {
        match ty {
            Type::Slice(_) | Type::TypeParam(_) => true,
            Type::Array(e, _) | Type::NamedArray(e, _) => self.slice_in(e, structs, enums),
            Type::Struct(n) => structs.contains(n),
            Type::Enum(n) => enums.contains(n),
            Type::Generic { name, args } => {
                if args.iter().any(|a| self.slice_in(a, structs, enums)) {
                    true
                } else if self.struct_fields.contains_key(name) {
                    structs.contains(name)
                } else if self.enum_payloads.contains_key(name) {
                    enums.contains(name)
                } else {
                    true
                }
            }
            _ => false,
        }
    }

    pub fn may_contain_slice(&self, ty: &Type) -> bool {
        self.slice_in(ty, &self.slice_structs, &self.slice_enums)
    }

    pub fn const_ty(&self, crate_name: &str, name: &str) -> Option<Type> {
        qualified(&self.const_types, crate_name, name).cloned()
    }

    pub fn may_drop(&self, ty: Option<&Type>, crate_name: &str) -> bool {
        match ty {
            None | Some(Type::Infer) => true,
            Some(t) => self.drop_info.needs_drop(t) && self.may_free(t, crate_name, 0),
        }
    }

    pub fn may_free(&self, ty: &Type, crate_name: &str, depth: usize) -> bool {
        if depth > MAX_DROP_DEPTH {
            return true;
        }
        let member =
            |t: &Type| self.drop_info.needs_drop(t) && self.may_free(t, crate_name, depth + 1);
        match ty {
            Type::Generic { name, args } if word_ast::tuple_arity(name).is_some() => {
                args.iter().any(member)
            }
            Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
                let key = (crate_name.to_string(), n.clone(), depth);
                if let Some(&hit) = self.may_free_memo.borrow().get(&key) {
                    return hit;
                }
                let qual = canonical_key(crate_name, n);
                let hit = self
                    .drop_info
                    .decl(&qual)
                    .or_else(|| self.drop_info.decl(n))
                    .is_some_and(|d| d.effects.iter().any(|e| e == "mem" || e == "raw_mem"))
                    || qualified(&self.struct_fields, crate_name, n)
                        .is_some_and(|fs| fs.iter().any(|(_, ft, _)| member(ft)))
                    || qualified(&self.enum_payloads, crate_name, n)
                        .is_some_and(|ps| ps.iter().any(&member));
                self.may_free_memo.borrow_mut().insert(key, hit);
                hit
            }
            Type::Array(e, _) | Type::NamedArray(e, _) => member(e),
            _ => false,
        }
    }

    pub fn collect_drop_nodes(
        &self,
        ty: &Type,
        crate_name: &str,
        seen: &mut HashSet<String>,
        out: &mut BTreeSet<String>,
    ) {
        let mut work = vec![ty];
        while let Some(ty) = work.pop() {
            if !self.drop_info.needs_drop(ty) {
                continue;
            }
            match ty {
                Type::Generic { name, args } if word_ast::tuple_arity(name).is_some() => {
                    work.extend(args)
                }
                Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
                    if !seen.insert(n.clone()) {
                        continue;
                    }
                    let qual = canonical_key(crate_name, n);
                    if self.drop_info.decl(&qual).is_some() {
                        out.insert(crate::summary::drop_node_key(&qual));
                    } else if self.drop_info.decl(n).is_some() {
                        out.insert(crate::summary::drop_node_key(n));
                    }
                    if let Some(fs) = qualified(&self.struct_fields, crate_name, n) {
                        work.extend(fs.iter().map(|f| &f.1));
                    }
                    if let Some(ps) = qualified(&self.enum_payloads, crate_name, n) {
                        work.extend(ps);
                    }
                }
                Type::Array(e, _) | Type::NamedArray(e, _) => work.push(e),
                _ => {}
            }
        }
    }

    pub fn tuple_arity(&self, ty: &Type, crate_name: &str) -> Option<usize> {
        let (name, args) = match ty {
            Type::Generic { name, args } => (name, Some(args)),
            Type::Struct(name) => (name, None),
            _ => return None,
        };
        let n = *qualified(&self.tuple_arities, crate_name, name)?;
        (args.is_none_or(|args| args.len() == n) && self.drop_info.decl(name).is_none())
            .then_some(n)
    }

    pub fn field_names(&self, base: &Type, crate_name: &str) -> Vec<String> {
        match base {
            Type::Struct(n) | Type::Generic { name: n, .. } => {
                qualified(&self.struct_fields, crate_name, n)
                    .map(|fs| fs.iter().map(|f| f.0.clone()).collect())
                    .unwrap_or_default()
            }
            _ => Vec::new(),
        }
    }

    pub fn struct_slice_paths(&self, sname: &str) -> Option<Rc<BTreeSet<String>>> {
        if let Some(hit) = self.slice_path_memo.borrow().get(sname) {
            return hit.clone();
        }
        let mut out = BTreeSet::new();
        let mut steps = 0;
        let complete = self.walk_slice_paths(sname, "", &mut out, &mut Vec::new(), &mut steps);
        let result = complete.then(|| Rc::new(out));
        self.slice_path_memo
            .borrow_mut()
            .insert(sname.to_string(), result.clone());
        result
    }

    fn walk_slice_paths<'a>(
        &'a self,
        sname: &'a str,
        prefix: &str,
        out: &mut BTreeSet<String>,
        visiting: &mut Vec<&'a str>,
        steps: &mut usize,
    ) -> bool {
        if visiting.contains(&sname) {
            return true;
        }
        visiting.push(sname);
        if let Some(fields) = self.struct_fields.get(sname) {
            for (fname, fty, _) in fields {
                *steps += 1;
                if *steps > MAX_SLICE_PATH_STEPS || out.len() > MAX_SLICE_PATHS {
                    return false;
                }
                let sub = match fty {
                    Type::Struct(sub) => Some(sub),
                    Type::Generic { name, .. } if self.struct_fields.contains_key(name) => {
                        Some(name)
                    }
                    _ => None,
                };
                let is_leaf = sub.is_none()
                    && matches!(
                        fty,
                        Type::Slice(_)
                            | Type::TypeParam(_)
                            | Type::Array(..)
                            | Type::NamedArray(..)
                            | Type::Enum(_)
                            | Type::Generic { .. }
                    )
                    && self.may_contain_slice(fty);
                if !is_leaf && !sub.is_some_and(|s| self.slice_structs.contains(s)) {
                    continue;
                }
                let rel = if prefix.is_empty() {
                    fname.clone()
                } else {
                    format!("{}.{}", prefix, fname)
                };
                match sub {
                    Some(s) => {
                        if !self.walk_slice_paths(s, &rel, out, visiting, steps) {
                            return false;
                        }
                    }
                    None => {
                        out.insert(rel);
                    }
                }
            }
        }
        visiting.pop();
        true
    }

    pub fn field_ty(&self, base: &Type, field: &str, crate_name: &str) -> Option<Type> {
        let (name, args): (&str, &[Type]) = match base {
            Type::Struct(n) => (n, &[]),
            Type::Generic { name, args } => (name, args),
            Type::Slice(_) if field == "len" => return Some(Type::I64),
            _ => return None,
        };
        let fty = qualified(&self.struct_fields, crate_name, name)?
            .iter()
            .find(|f| f.0 == field)
            .map(|f| &f.1)?;
        let params = qualified(&self.struct_params, crate_name, name)?;
        Some(substitute(fty, params, args))
    }

    pub fn variant_payload(
        &self,
        enum_name: &str,
        variant: &str,
        scrutinee: Option<&Type>,
        crate_name: &str,
    ) -> Option<Option<Type>> {
        let (name, args): (&str, &[Type]) = match scrutinee {
            Some(Type::Generic { name, args }) => (name, args),
            Some(Type::Enum(n)) => (n, &[]),
            _ => (enum_name, &[]),
        };
        let ty = self
            .variants
            .get(&(canonical_key(crate_name, name), variant.to_string()))
            .or_else(|| self.variants.get(&(name.to_string(), variant.to_string())))?;
        let params = qualified(&self.enum_params, crate_name, name)?;
        Some(ty.as_ref().map(|ty| substitute(ty, params, args)))
    }
}
