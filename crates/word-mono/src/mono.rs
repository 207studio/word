use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use word_ast::ast::{
    builtin_os_result_enums, DropDecl, DropInfo, EnumDecl, ExprKind, ExternFnDecl, FnDecl,
    IfaceImplDecl, Param, Program, Span, StructDecl, Type, TypeBound,
};

use crate::mangle::mangle_instance;
use crate::refs::Refs;
use crate::subst::{zip_subst, Subst};

const MAX_DEPTH: usize = 64;
const MAX_INSTANCES: usize = 4096;
const MAX_NAME: usize = 2048;

#[derive(Clone, Copy)]
pub(crate) enum TypeDecl<'a> {
    Struct(&'a StructDecl),
    Enum(&'a EnumDecl),
}

#[derive(Clone, Copy)]
pub(crate) enum FnRef<'a> {
    Fn(&'a FnDecl),
    Extern(&'a ExternFnDecl),
}

pub(crate) struct Entry<T> {
    pub crate_name: String,
    pub name: String,
    pub decl: T,
}

pub(crate) struct Index<T> {
    pub items: Vec<Entry<T>>,
    by_name: HashMap<String, Vec<usize>>,
}

impl<T> Index<T> {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            by_name: HashMap::new(),
        }
    }

    fn add(&mut self, crate_name: &str, name: &str, decl: T) {
        self.by_name
            .entry(name.to_string())
            .or_default()
            .push(self.items.len());
        self.items.push(Entry {
            crate_name: crate_name.to_string(),
            name: name.to_string(),
            decl,
        });
    }

    pub(crate) fn find(&self, used: &str, context: &str) -> Option<usize> {
        if let Some(ids) = self.by_name.get(used) {
            let local = ids.iter().find(|&&i| self.items[i].crate_name == context);
            return local
                .or_else(|| ids.first().filter(|_| ids.len() == 1))
                .copied();
        }
        let (crate_name, name) = used.rsplit_once("::")?;
        self.by_name
            .get(name)?
            .iter()
            .find(|&&i| self.items[i].crate_name == crate_name)
            .copied()
    }

    pub(crate) fn canonical(&self, i: usize) -> String {
        let e = &self.items[i];
        let shared = self.by_name.get(&e.name).is_some_and(|ids| ids.len() > 1);
        if shared && !e.crate_name.is_empty() && !e.name.contains("::") {
            format!("{}::{}", e.crate_name, e.name)
        } else {
            e.name.clone()
        }
    }

    fn declares(&self, name: &str) -> bool {
        self.by_name.contains_key(name)
    }
}

#[derive(Clone)]
pub(crate) struct Instance {
    pub template: usize,
    pub args: Vec<Type>,
    depth: usize,
}

enum Work {
    Type(String),
    Fn(String),
}

pub(crate) struct Mono<'a> {
    program: &'a Program,
    pub types: Index<TypeDecl<'a>>,
    pub fns: Index<FnRef<'a>>,
    pub consts: HashMap<String, Type>,
    const_ints: HashMap<String, i64>,
    pub instances: HashMap<String, Instance>,
    fn_instances: HashMap<String, Instance>,
    queue: VecDeque<Work>,
    queued_types: HashSet<String>,
    queued_fns: HashSet<String>,
    out_structs: HashMap<usize, BTreeMap<String, StructDecl>>,
    out_enums: HashMap<usize, BTreeMap<String, EnumDecl>>,
    out_fns: HashMap<usize, BTreeMap<String, FnDecl>>,
    out_drops: HashMap<usize, BTreeMap<String, DropDecl>>,
    pub scopes: Vec<HashMap<String, Option<Type>>>,
    pub subst: Subst,
    pub crate_name: String,
    depth: usize,
    pub ret_ty: Type,
    pub span: Span,
}

pub fn monomorphize_program(program: &Program) -> Result<Program, String> {
    let mut resolved = program.clone();
    word_ast::resolve_surface(&mut resolved)?;
    if !resolved.has_generics() {
        return Ok(resolved);
    }
    let builtins = builtin_os_result_enums();
    Mono::new(&resolved, &builtins).run()
}

impl<'a> Mono<'a> {
    fn new(program: &'a Program, builtins: &'a [EnumDecl]) -> Self {
        let mut types = Index::new();
        for s in &program.structs {
            types.add(&s.crate_name, &s.name, TypeDecl::Struct(s));
        }
        for e in &program.enums {
            types.add(&e.crate_name, &e.name, TypeDecl::Enum(e));
        }
        for e in builtins {
            if !types.declares(&e.name) {
                types.add(&e.crate_name, &e.name, TypeDecl::Enum(e));
            }
        }
        let mut fns = Index::new();
        for f in &program.functions {
            fns.add(&f.crate_name, &f.name, FnRef::Fn(f));
        }
        for f in &program.extern_fns {
            fns.add(&f.crate_name, &f.name, FnRef::Extern(f));
        }
        let const_ints = program
            .consts
            .iter()
            .filter_map(|c| match c.value.kind {
                ExprKind::Int(n) => Some((c.name.clone(), n)),
                _ => None,
            })
            .collect();
        Self {
            program,
            types,
            fns,
            consts: HashMap::new(),
            const_ints,
            instances: HashMap::new(),
            fn_instances: HashMap::new(),
            queue: VecDeque::new(),
            queued_types: HashSet::new(),
            queued_fns: HashSet::new(),
            out_structs: HashMap::new(),
            out_enums: HashMap::new(),
            out_fns: HashMap::new(),
            out_drops: HashMap::new(),
            scopes: Vec::new(),
            subst: Subst::new(),
            crate_name: String::new(),
            depth: 0,
            ret_ty: Type::Unit,
            span: Span::new(0, 0),
        }
    }

    pub(crate) fn error(span: Span, code: &str, msg: &str) -> String {
        format!("line {}:{}: {}: {}", span.line, span.col, code, msg)
    }

    pub(crate) fn fail<T>(&self, code: &str, msg: &str) -> Result<T, String> {
        Err(Self::error(self.span, code, msg))
    }

    pub(crate) fn find_type(&self, name: &str, context: &str) -> Option<usize> {
        self.types.find(name, context)
    }

    pub(crate) fn type_params(&self, i: usize) -> &'a [String] {
        match self.types.items[i].decl {
            TypeDecl::Struct(s) => &s.type_params,
            TypeDecl::Enum(e) => &e.type_params,
        }
    }

    pub(crate) fn is_generic_fn(&self, name: &str, context: &str) -> bool {
        self.fns.find(name, context).is_some_and(
            |i| matches!(self.fns.items[i].decl, FnRef::Fn(f) if !f.type_params.is_empty()),
        )
    }

    pub(crate) fn nominal(&self, i: usize, name: String) -> Type {
        match self.types.items[i].decl {
            TypeDecl::Struct(_) => Type::Struct(name),
            TypeDecl::Enum(_) => Type::Enum(name),
        }
    }

    pub(crate) fn concrete_here(&mut self, ty: &Type) -> Result<Type, String> {
        let context = self.crate_name.clone();
        let subst = self.subst.clone();
        self.concretize(ty, &subst, &context)
    }

    pub(crate) fn concretize(
        &mut self,
        ty: &Type,
        subst: &Subst,
        context: &str,
    ) -> Result<Type, String> {
        Ok(match ty {
            Type::TypeParam(p) => match subst.get(p) {
                Some(t) => t.clone(),
                None => {
                    return self.fail("E_MONO_UNKNOWN", &format!("unbound type parameter '{}'", p))
                }
            },
            Type::Array(e, n) => Type::Array(Box::new(self.concretize(e, subst, context)?), *n),
            Type::NamedArray(e, n) => {
                Type::NamedArray(Box::new(self.concretize(e, subst, context)?), n.clone())
            }
            Type::Slice(e) => Type::Slice(Box::new(self.concretize(e, subst, context)?)),
            Type::Generic { name, args } => {
                let Some(i) = self.types.find(name, context) else {
                    return self.fail(
                        "E_MONO_UNKNOWN",
                        &format!("unknown or ambiguous generic type '{}'", name),
                    );
                };
                let want = self.type_params(i).len();
                if want != args.len() || want == 0 {
                    return self.fail(
                        "E_MONO_ARITY",
                        &format!(
                            "type '{}' expects {} type argument(s), got {}",
                            name,
                            want,
                            args.len()
                        ),
                    );
                }
                let mut concrete = Vec::with_capacity(args.len());
                for a in args {
                    concrete.push(self.concretize(a, subst, context)?);
                }
                let instance = self.type_instance(i, concrete)?;
                self.nominal(i, instance)
            }
            Type::Struct(name) | Type::Enum(name) => match self.types.find(name, context) {
                Some(i) if !self.type_params(i).is_empty() => {
                    return self.fail(
                        "E_MONO_ARITY",
                        &format!(
                            "generic type '{}' expects {} type argument(s), got 0",
                            name,
                            self.type_params(i).len()
                        ),
                    )
                }
                Some(i) if self.types.canonical(i) != self.types.items[i].name => {
                    self.nominal(i, self.types.canonical(i))
                }
                _ => ty.clone(),
            },
            _ => ty.clone(),
        })
    }

    fn register(&self, name: &str, template: usize, args: &[Type]) -> Result<Instance, String> {
        let depth = self.depth + 1;
        if depth > MAX_DEPTH
            || name.len() > MAX_NAME
            || self.instances.len() + self.fn_instances.len() >= MAX_INSTANCES
        {
            let shown: String = name.chars().take(80).collect();
            return self.fail(
                "E_MONO_RECURSION",
                &format!("generic instantiation does not terminate at '{}'", shown),
            );
        }
        Ok(Instance {
            template,
            args: args.to_vec(),
            depth,
        })
    }

    fn collision<T>(&self, name: &str) -> Result<T, String> {
        self.fail(
            "E_MONO_COLLISION",
            &format!("instantiation name '{}' collides with another symbol", name),
        )
    }

    fn normalize(&self, ty: &Type) -> Type {
        match ty {
            Type::Struct(n) | Type::Enum(n) => match self.types.find(n, &self.crate_name) {
                Some(i) => self.nominal(i, self.types.canonical(i)),
                None => ty.clone(),
            },
            Type::Array(e, n) => Type::Array(Box::new(self.normalize(e)), *n),
            Type::NamedArray(e, n) => Type::NamedArray(Box::new(self.normalize(e)), n.clone()),
            Type::Slice(e) => Type::Slice(Box::new(self.normalize(e))),
            _ => ty.clone(),
        }
    }

    pub(crate) fn type_instance(&mut self, i: usize, args: Vec<Type>) -> Result<String, String> {
        let args: Vec<Type> = args.iter().map(|a| self.normalize(a)).collect();
        let name = mangle_instance(&self.types.canonical(i), &args, &self.const_ints);
        if let Some(prev) = self.instances.get(&name) {
            if prev.template != i || prev.args != args {
                return self.collision(&name);
            }
            return Ok(name);
        }
        if self.types.declares(&name) {
            return self.collision(&name);
        }
        let inst = self.register(&name, i, &args)?;
        self.instances.insert(name.clone(), inst);
        Ok(name)
    }

    pub(crate) fn fn_instance(&mut self, i: usize, args: Vec<Type>) -> Result<String, String> {
        let args: Vec<Type> = args.iter().map(|a| self.normalize(a)).collect();
        let name = mangle_instance(&self.fns.canonical(i), &args, &self.const_ints);
        if let Some(prev) = self.fn_instances.get(&name) {
            if prev.template != i || prev.args != args {
                return self.collision(&name);
            }
            return Ok(name);
        }
        if self.fns.declares(&name) {
            return self.collision(&name);
        }
        let inst = self.register(&name, i, &args)?;
        self.fn_instances.insert(name.clone(), inst);
        Ok(name)
    }

    fn commit(&mut self, refs: Refs) {
        for name in refs.types {
            if self.instances.contains_key(&name) && self.queued_types.insert(name.clone()) {
                self.queue.push_back(Work::Type(name));
            }
        }
        for name in refs.fns {
            if self.fn_instances.contains_key(&name) && self.queued_fns.insert(name.clone()) {
                self.queue.push_back(Work::Fn(name));
            }
        }
    }

    fn enter(&mut self, crate_name: &str, span: Span, depth: usize, subst: Subst) {
        self.subst = subst;
        self.crate_name = crate_name.to_string();
        self.span = span;
        self.depth = depth;
        self.ret_ty = Type::Unit;
        self.scopes = vec![HashMap::new()];
    }

    fn params(&mut self, params: &[Param]) -> Result<Vec<Param>, String> {
        let mut out = Vec::with_capacity(params.len());
        for p in params {
            self.span = p.span;
            let mut p2 = p.clone();
            p2.ty = self.concrete_here(&p.ty)?;
            self.declare(&p2.name, Some(p2.ty.clone()));
            out.push(p2);
        }
        for p in &mut out {
            if let Some(r) = &p.refinement {
                p.refinement = Some(self.contract(r)?);
            }
        }
        Ok(out)
    }

    fn function(&mut self, f: &FnDecl) -> Result<FnDecl, String> {
        let mut out = f.clone();
        out.params = self.params(&f.params)?;
        self.span = f.span;
        out.ret_ty = self.concrete_here(&f.ret_ty)?;
        self.ret_ty = out.ret_ty.clone();
        for r in &mut out.requires {
            *r = self.contract(r)?;
        }
        self.scopes.push(HashMap::new());
        self.declare("ret", Some(out.ret_ty.clone()));
        if let Some(r) = &f.ret_refinement {
            out.ret_refinement = Some(self.contract(r)?);
        }
        for e in &mut out.ensures {
            *e = self.contract(e)?;
        }
        self.scopes.pop();
        if let Some(d) = &f.decreases {
            out.decreases = Some(self.rewrite(d, None)?);
        }
        out.body = self.block(&f.body, None)?;
        out.type_params = Vec::new();
        Ok(out)
    }

    fn invariants(&mut self, s: &mut StructDecl) -> Result<(), String> {
        self.scopes.push(HashMap::new());
        for (name, ty) in &s.fields {
            self.declare(name, Some(ty.clone()));
        }
        for m in &mut s.models {
            m.ty = self.concrete_here(&m.ty)?;
            m.expr = self.contract(&m.expr)?;
            self.declare(&m.name, Some(m.ty.clone()));
        }
        for inv in &mut s.invariants {
            *inv = self.contract(inv)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn drop_decl(&mut self, d: &DropDecl, self_ty: Type) -> Result<DropDecl, String> {
        let mut out = d.clone();
        self.declare(&d.self_name, Some(self_ty));
        out.body = self.block(&d.body, None)?;
        out.type_params = Vec::new();
        Ok(out)
    }

    fn drops_of(&self, i: usize) -> Vec<(usize, &'a DropDecl)> {
        self.program
            .drops
            .iter()
            .enumerate()
            .filter(|(_, d)| self.types.find(&d.type_name, &d.crate_name) == Some(i))
            .collect()
    }

    fn expand_type(&mut self, name: &str) -> Result<(), String> {
        let Some(inst) = self.instances.get(name).cloned() else {
            return Ok(());
        };
        let i = inst.template;
        let subst = zip_subst(self.type_params(i), &inst.args);
        let origin = self.types.items[i].name.clone();
        match self.types.items[i].decl {
            TypeDecl::Struct(s) => {
                self.enter(&s.crate_name, s.span, inst.depth, subst.clone());
                let mut out = s.clone();
                for (j, (_, ty)) in out.fields.iter_mut().enumerate() {
                    *ty = self.concrete_here(ty)?;
                    if let Some(Some(d)) = out.defaults.get_mut(j) {
                        self.span = d.span;
                        *d = self.rewrite(d, Some(ty))?;
                    }
                }
                self.invariants(&mut out)?;
                out.name = name.to_string();
                out.type_params = Vec::new();
                out.mono_origin = Some(origin.clone());
                let mut refs = Refs::default();
                refs.struct_decl(&out);
                self.commit(refs);
                self.out_structs
                    .entry(i)
                    .or_default()
                    .insert(name.to_string(), out);
            }
            TypeDecl::Enum(e) => {
                self.enter(&e.crate_name, e.span, inst.depth, subst.clone());
                let mut out = e.clone();
                for v in &mut out.variants {
                    if let Some(p) = &v.payload {
                        v.payload = Some(self.concrete_here(p)?);
                    }
                }
                out.name = name.to_string();
                out.type_params = Vec::new();
                out.mono_origin = Some(origin.clone());
                let mut refs = Refs::default();
                out.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .for_each(|t| refs.ty(t));
                self.commit(refs);
                self.out_enums
                    .entry(i)
                    .or_default()
                    .insert(name.to_string(), out);
            }
        }
        for (slot, d) in self.drops_of(i) {
            let drop_subst = zip_subst(&d.type_params, &inst.args);
            self.enter(&d.crate_name, d.span, inst.depth, drop_subst);
            let params = self.type_params(i);
            if !d.type_params.is_empty() && d.type_params.len() != params.len() {
                return self.fail(
                    "E_MONO_ARITY",
                    &format!(
                        "drop for '{}' declares {} type parameter(s), type has {}",
                        d.type_name,
                        d.type_params.len(),
                        params.len()
                    ),
                );
            }
            let self_ty = self.nominal(i, name.to_string());
            let mut out = self.drop_decl(d, self_ty)?;
            out.type_name = name.to_string();
            out.mono_origin = Some(origin.clone());
            let mut refs = Refs::default();
            refs.drop_decl(&out);
            self.commit(refs);
            self.out_drops
                .entry(slot)
                .or_default()
                .insert(name.to_string(), out);
        }
        Ok(())
    }

    fn expand_fn(&mut self, name: &str) -> Result<(), String> {
        let Some(inst) = self.fn_instances.get(name).cloned() else {
            return Ok(());
        };
        let FnRef::Fn(f) = self.fns.items[inst.template].decl else {
            return Ok(());
        };
        let subst = zip_subst(&f.type_params, &inst.args);
        self.check_type_bounds(&f.type_bounds, &subst, f.span)?;
        self.enter(&f.crate_name, f.span, inst.depth, subst);
        let mut out = self.function(f)?;
        out.name = name.to_string();
        out.type_bounds.clear();
        out.mono_origin = Some(f.name.clone());
        let mut refs = Refs::default();
        refs.function(&out);
        self.commit(refs);
        self.out_fns
            .entry(inst.template)
            .or_default()
            .insert(name.to_string(), out);
        Ok(())
    }

    pub(crate) fn find_iface_impl<'b>(
        &'b self,
        iface_name: &str,
        concrete_ty: &Type,
    ) -> Option<&'b IfaceImplDecl> {
        let want_iface = iface_name.rsplit("::").next().unwrap_or(iface_name);
        let want_iface_short = want_iface.rsplit_once("__").map_or(want_iface, |(_, t)| t);
        let target_key = self.concrete_target_base(concrete_ty);
        let target_short = target_key.rsplit_once("__").map_or(target_key.as_str(), |(_, t)| t);
        self.program.iface_impls.iter().find(|imp| {
            let imp_iface = imp.iface_name.rsplit("::").next().unwrap_or(&imp.iface_name);
            let imp_iface_short = imp_iface.rsplit_once("__").map_or(imp_iface, |(_, t)| t);
            let iface_ok = imp.iface_name == iface_name || imp_iface_short == want_iface_short;
            let imp_short = imp
                .target_base
                .rsplit_once("__")
                .map_or(imp.target_base.as_str(), |(_, t)| t);
            iface_ok && (imp.target_base == target_key || imp_short == target_short)
        })
    }

    fn concrete_target_base(&self, ty: &Type) -> String {
        match ty {
            Type::Struct(n) | Type::Enum(n) => {
                if let Some(inst) = self.instances.get(n) {
                    self.types.items[inst.template].name.clone()
                } else {
                    n.clone()
                }
            }
            Type::Generic { name, .. } => name.clone(),
            Type::Resource { name, .. } => name.clone(),
            other => other.display(),
        }
    }

    fn check_type_bounds(
        &self,
        bounds: &[(String, Vec<TypeBound>)],
        subst: &Subst,
        span: Span,
    ) -> Result<(), String> {
        if bounds.is_empty() {
            return Ok(());
        }
        let drops = DropInfo::new(self.program);
        for (tp, bs) in bounds {
            let Some(concrete) = subst.get(tp) else {
                continue;
            };
            for b in bs {
                if b.iface == "Copy" {
                    if concrete.is_linear() || drops.needs_drop(concrete) {
                        return Err(Self::error(
                            span,
                            "E_IFACE_NOT_IMPLEMENTED",
                            &format!(
                                "type `{}` does not satisfy `Copy` bound required for `{}`",
                                concrete.display(),
                                tp
                            ),
                        ));
                    }
                    continue;
                }
                if self.find_iface_impl(&b.iface, concrete).is_none() {
                    return Err(Self::error(
                        span,
                        "E_IFACE_NOT_IMPLEMENTED",
                        &format!(
                            "type `{}` does not implement interface `{}` required for `{}`",
                            concrete.display(),
                            b.iface,
                            tp
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn run(mut self) -> Result<Program, String> {
        let program = self.program;
        let mut out = Program {
            imports: program.imports.clone(),
            uses: program.uses.clone(),
            resources: program.resources.clone(),
            ifaces: program.ifaces.clone(),
            iface_impls: program.iface_impls.clone(),
            ..Program::default()
        };
        for f in &program.functions {
            if f.type_params.is_empty() {
                continue;
            }
            if f.name == "main" || f.is_extern_c {
                self.span = f.span;
                return self.fail(
                    "E_MONO_UNKNOWN",
                    &format!("'{}' is an entry point and cannot be generic", f.name),
                );
            }
        }

        for c in &program.consts {
            self.enter(&c.crate_name, c.span, 0, Subst::new());
            let ty = self.concrete_here(&c.ty)?;
            self.consts.insert(c.name.clone(), ty);
        }
        for c in &program.consts {
            self.enter(&c.crate_name, c.span, 0, Subst::new());
            let mut c2 = c.clone();
            c2.ty = self.concrete_here(&c.ty)?;
            c2.value = self.rewrite(&c.value, Some(&c2.ty))?;
            out.consts.push(c2);
        }
        for a in &program.type_aliases {
            self.enter(&a.crate_name, a.span, 0, Subst::new());
            let mut a2 = a.clone();
            a2.base = self.concrete_here(&a.base)?;
            if let Some(r) = &a.refinement {
                self.declare("self", Some(a2.base.clone()));
                a2.refinement = Some(self.contract(r)?);
            }
            out.type_aliases.push(a2);
        }

        let mut structs = HashMap::new();
        for (i, s) in program.structs.iter().enumerate() {
            if !s.type_params.is_empty() {
                continue;
            }
            self.enter(&s.crate_name, s.span, 0, Subst::new());
            let mut s2 = s.clone();
            for (j, (_, ty)) in s2.fields.iter_mut().enumerate() {
                *ty = self.concrete_here(ty)?;
                if let Some(Some(d)) = s2.defaults.get_mut(j) {
                    *d = self.rewrite(d, Some(ty))?;
                }
            }
            self.invariants(&mut s2)?;
            structs.insert(i, s2);
        }
        let mut enums = HashMap::new();
        for (i, e) in program.enums.iter().enumerate() {
            if !e.type_params.is_empty() {
                continue;
            }
            self.enter(&e.crate_name, e.span, 0, Subst::new());
            let mut e2 = e.clone();
            for v in &mut e2.variants {
                if let Some(p) = &v.payload {
                    v.payload = Some(self.concrete_here(p)?);
                }
            }
            enums.insert(i, e2);
        }
        for f in &program.extern_fns {
            self.enter(&f.crate_name, f.span, 0, Subst::new());
            let mut f2 = f.clone();
            f2.params = self.params(&f.params)?;
            self.span = f.span;
            f2.ret_ty = self.concrete_here(&f.ret_ty)?;
            out.extern_fns.push(f2);
        }
        let mut fns = HashMap::new();
        for (i, f) in program.functions.iter().enumerate() {
            if !f.type_params.is_empty() {
                continue;
            }
            self.enter(&f.crate_name, f.span, 0, Subst::new());
            fns.insert(i, self.function(f)?);
        }
        let mut drops = HashMap::new();
        let mut generic_drops = HashSet::new();
        for (slot, d) in program.drops.iter().enumerate() {
            self.enter(&d.crate_name, d.span, 0, Subst::new());
            let found = self.types.find(&d.type_name, &d.crate_name);
            if found.is_some_and(|i| !self.type_params(i).is_empty()) {
                generic_drops.insert(slot);
                continue;
            }
            if !d.type_params.is_empty() {
                let code = if found.is_some() {
                    "E_MONO_ARITY"
                } else {
                    "E_MONO_UNKNOWN"
                };
                return self.fail(
                    code,
                    &format!("generic drop for non-generic type '{}'", d.type_name),
                );
            }
            let self_ty = match found {
                Some(i) => self.nominal(i, d.type_name.clone()),
                None => Type::Struct(d.type_name.clone()),
            };
            drops.insert(slot, self.drop_decl(d, self_ty)?);
        }

        let mut refs = Refs::default();
        for c in &out.consts {
            refs.ty(&c.ty);
            refs.expr(&c.value);
        }
        for a in &out.type_aliases {
            refs.ty(&a.base);
            a.refinement.iter().for_each(|r| refs.expr(r));
        }
        for (i, _) in program.structs.iter().enumerate() {
            if let Some(s) = structs.get(&i) {
                refs.struct_decl(s);
            }
        }
        for (i, _) in program.enums.iter().enumerate() {
            if let Some(e) = enums.get(&i) {
                e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .for_each(|t| refs.ty(t));
            }
        }
        for f in &out.extern_fns {
            refs.params(&f.params);
            refs.ty(&f.ret_ty);
        }
        for (i, _) in program.functions.iter().enumerate() {
            if let Some(f) = fns.get(&i) {
                refs.function(f);
            }
        }
        for (slot, _) in program.drops.iter().enumerate() {
            if let Some(d) = drops.get(&slot) {
                refs.drop_decl(d);
            }
        }
        self.commit(refs);

        while let Some(work) = self.queue.pop_front() {
            match work {
                Work::Type(name) => self.expand_type(&name)?,
                Work::Fn(name) => self.expand_fn(&name)?,
            }
        }

        let struct_count = program.structs.len();
        for i in 0..struct_count {
            match structs.remove(&i) {
                Some(s) => out.structs.push(s),
                None => out.structs.extend(
                    self.out_structs
                        .remove(&i)
                        .unwrap_or_default()
                        .into_values(),
                ),
            }
        }
        for i in 0..program.enums.len() {
            match enums.remove(&i) {
                Some(e) => out.enums.push(e),
                None => out.enums.extend(
                    self.out_enums
                        .remove(&(struct_count + i))
                        .unwrap_or_default()
                        .into_values(),
                ),
            }
        }
        for i in 0..program.functions.len() {
            match fns.remove(&i) {
                Some(f) => out.functions.push(f),
                None => out
                    .functions
                    .extend(self.out_fns.remove(&i).unwrap_or_default().into_values()),
            }
        }
        for slot in 0..program.drops.len() {
            if generic_drops.contains(&slot) {
                out.drops.extend(
                    self.out_drops
                        .remove(&slot)
                        .unwrap_or_default()
                        .into_values(),
                );
            } else if let Some(d) = drops.remove(&slot) {
                out.drops.push(d);
            }
        }
        Ok(out)
    }
}
