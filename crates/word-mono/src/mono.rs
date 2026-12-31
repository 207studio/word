use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use word_ast::ast::{
    Bound, DropDecl, EnumDecl, ExternFnDecl, FnDecl, IfaceImplDecl, Param, Program, Span,
    StructDecl, Type,
};
use word_hir::{canonical_key, ConstTable};

use crate::closure::{Closures, Specialization};
use crate::mangle::{mangle_instance, mangle_static};
use crate::refs::{Refs, TypeUse};
use crate::subst::{parametric, zip_subst, Subst};
use crate::walk::{Probes, Slot};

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
    canonical_names: HashSet<String>,
}

impl<T> Index<T> {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            by_name: HashMap::new(),
            canonical_names: HashSet::new(),
        }
    }

    fn add(&mut self, crate_name: &str, name: &str, decl: T) {
        self.by_name
            .entry(name.to_string())
            .or_default()
            .push(self.items.len());
        if !crate_name.is_empty() && !name.contains("::") {
            self.canonical_names
                .insert(format!("{}::{}", crate_name, name));
        }
        self.canonical_names.insert(name.to_string());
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

    pub(crate) fn declares(&self, name: &str) -> bool {
        self.by_name.contains_key(name) || self.canonical_names.contains(name)
    }
}

#[derive(Clone)]
pub(crate) struct Instance {
    pub template: usize,
    pub args: Vec<Type>,
    rec_depth: usize,
    ancestors: Vec<(bool, usize)>,
}

impl Instance {
    fn plain(template: usize) -> Self {
        Self {
            template,
            args: Vec::new(),
            rec_depth: 0,
            ancestors: Vec::new(),
        }
    }
}

type BoundKey = (String, Vec<Type>, Type);

#[derive(Debug, Clone, Default)]
pub struct MonoSeeds {
    pub functions: BTreeSet<String>,
    pub abi_types: BTreeSet<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanMode {
    Check,
    Emit,
}

#[derive(Debug)]
pub struct MonoPlan {
    pub program: Program,
    pub reason: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Hash, Eq, PartialEq)]
enum Work {
    Layout(usize, String),
    Body(usize, String),
    Constant(usize),
    Extern(usize),
    Drop(usize, String),
    Trampoline(String),
    Literal(String),
}

#[derive(PartialEq, Eq)]
enum State {
    Queued,
    Expanding,
    Done,
}

pub(crate) struct Mono<'a> {
    pub program: &'a Program,
    pub issues: Option<&'a mut Vec<String>>,
    pub dropped_returns: Option<&'a mut BTreeSet<String>>,
    drops: std::cell::OnceCell<word_ast::DropInfo>,
    pub closures: Closures,
    pub types: Index<TypeDecl<'a>>,
    pub fns: Index<FnRef<'a>>,
    pub consts: HashMap<String, Type>,
    pub const_table: ConstTable,
    const_ints: HashMap<String, i64>,
    pub instances: HashMap<String, Instance>,
    fn_instances: HashMap<String, (Instance, Span)>,
    pub(crate) instantiation_site: Option<Span>,
    pub probes: Probes,
    pub in_proof: bool,
    proven_bounds: HashMap<BoundKey, Option<usize>>,
    queue: VecDeque<Work>,
    deferred_layouts: BTreeMap<(usize, String), String>,
    states: HashMap<Work, State>,
    mode: PlanMode,
    rewrite_bodies: bool,
    reason: BTreeMap<String, String>,
    pub(crate) current: String,
    constants: Index<usize>,
    out_structs: HashMap<usize, BTreeMap<String, StructDecl>>,
    out_enums: HashMap<usize, BTreeMap<String, EnumDecl>>,
    out_fns: HashMap<usize, BTreeMap<String, FnDecl>>,
    open_calls: BTreeMap<(String, Type), FnDecl>,
    out_drops: HashMap<usize, BTreeMap<String, DropDecl>>,
    pub scopes: Vec<HashMap<String, Slot>>,
    pub loop_entry: Vec<HashMap<String, Slot>>,
    pub subst: Subst,
    pub crate_name: String,
    pub(crate) rec_depth: usize,
    pub(crate) ancestors: Vec<(bool, usize)>,
    pub ret_ty: Type,
    pub span: Span,
}

pub fn monomorphize_program(program: &Program) -> Result<Program, String> {
    crate::elaborate_program(program)
}

impl<'a> Mono<'a> {
    pub(crate) fn new(
        program: &'a Program,
        builtins: &'a [EnumDecl],
        plans: word_hir::Elaboration,
    ) -> Self {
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
        let mut constants = Index::new();
        for (i, c) in program.consts.iter().enumerate() {
            constants.add(&c.crate_name, &c.name, i);
        }
        let const_table = word_hir::eval_program_consts(program);
        let const_ints = const_table.as_i64_map();
        Self {
            program,
            issues: None,
            dropped_returns: None,
            drops: Default::default(),
            closures: Closures::new(plans),
            types,
            fns,
            consts: HashMap::new(),
            const_table,
            const_ints,
            instances: HashMap::new(),
            fn_instances: HashMap::new(),
            instantiation_site: None,
            probes: Probes::default(),
            in_proof: false,
            proven_bounds: HashMap::new(),
            queue: VecDeque::new(),
            deferred_layouts: BTreeMap::new(),
            states: HashMap::new(),
            mode: PlanMode::Check,
            rewrite_bodies: true,
            reason: BTreeMap::new(),
            current: String::new(),
            constants,
            out_structs: HashMap::new(),
            out_enums: HashMap::new(),
            out_fns: HashMap::new(),
            open_calls: BTreeMap::new(),
            out_drops: HashMap::new(),
            scopes: Vec::new(),
            loop_entry: Vec::new(),
            subst: Subst::new(),
            crate_name: String::new(),
            rec_depth: 0,
            ancestors: Vec::new(),
            ret_ty: Type::Unit,
            span: Span::new(0, 0),
        }
    }

    pub(crate) fn error(span: Span, code: &str, msg: &str) -> String {
        format!(
            "line {}:{}: {code}: {msg} [file_id={}]",
            span.line, span.col, span.file_id
        )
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
                let elem = Box::new(self.concretize(e, subst, context)?);
                if let Some(len) = self.const_table.get_usize(context, n) {
                    Type::Array(elem, len)
                } else {
                    Type::NamedArray(elem, n.clone())
                }
            }
            Type::Slice(e) => Type::Slice(Box::new(self.concretize(e, subst, context)?)),
            Type::Generic { name, args }
                if self.in_proof && matches!(name.as_str(), "Seq" | "Map") =>
            {
                Type::Generic {
                    name: name.clone(),
                    args: args
                        .iter()
                        .map(|a| self.concretize(a, subst, context))
                        .collect::<Result<_, _>>()?,
                }
            }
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

    fn register(
        &self,
        name: &str,
        is_fn: bool,
        template: usize,
        args: &[Type],
    ) -> Result<Instance, String> {
        let proof = is_fn && matches!(self.fns.items[template].decl, FnRef::Fn(f) if f.is_proof());
        if !proof
            && args.iter().any(|mut ty| {
                while let Type::Array(t, _) | Type::NamedArray(t, _) | Type::Slice(t) = ty {
                    ty = t;
                }
                matches!(ty, Type::Generic { name, .. } if matches!(name.as_str(), "Seq" | "Map"))
            })
        {
            return self.fail(
                "E_PROOF_ESCAPE",
                "a ghost collection cannot specialize a runtime type or function",
            );
        }
        let key = (is_fn, template);
        let rec_depth = if self.ancestors.contains(&key) {
            self.rec_depth + 1
        } else {
            self.rec_depth
        };
        if rec_depth > MAX_DEPTH
            || name.len() > MAX_NAME
            || (!self.probes.active
                && self.instances.len() + self.fn_instances.len() >= MAX_INSTANCES)
        {
            let mut chain = vec![name.to_owned()];
            let mut at = self.current.as_str();
            while !at.is_empty() && chain.len() <= self.reason.len() {
                chain.push(at.to_owned());
                let Some(parent) = self.reason.get(at) else {
                    break;
                };
                at = parent;
            }
            chain.reverse();
            return self.fail(
                "E_MONO_RECURSION",
                &format!(
                    "generic instantiation does not terminate: {}",
                    chain.join(" -> ")
                ),
            );
        }
        let mut ancestors = self.ancestors.clone();
        if !ancestors.contains(&key) {
            ancestors.push(key);
        }
        Ok(Instance {
            template,
            args: args.to_vec(),
            rec_depth,
            ancestors,
        })
    }

    pub(crate) fn collision<T>(&self, name: &str) -> Result<T, String> {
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
            Type::NamedArray(e, n) => {
                let elem = Box::new(self.normalize(e));
                if let Some(len) = self.const_table.get_usize(&self.crate_name, n) {
                    Type::Array(elem, len)
                } else {
                    Type::NamedArray(elem, n.clone())
                }
            }
            Type::Slice(e) => Type::Slice(Box::new(self.normalize(e))),
            _ => ty.clone(),
        }
    }

    pub(crate) fn instance(&self, name: &str) -> Option<&Instance> {
        self.instances
            .get(name)
            .or_else(|| self.probes.types.get(name))
    }

    pub(crate) fn type_instance(&mut self, i: usize, args: Vec<Type>) -> Result<String, String> {
        let args: Vec<Type> = args.iter().map(|a| self.normalize(a)).collect();
        let name = mangle_instance(&self.types.canonical(i), &args, &self.const_ints);
        if let Some(prev) = self.instance(&name) {
            if prev.template != i || prev.args != args {
                return self.collision(&name);
            }
            if self.probes.active || self.instances.contains_key(&name) {
                return Ok(name);
            }
        }
        if self.types.declares(&name) {
            return self.collision(&name);
        }
        let inst = self.register(&name, false, i, &args)?;
        if self.probes.active {
            self.probes.types.insert(name.clone(), inst);
        } else {
            self.instances.insert(name.clone(), inst);
        }
        Ok(name)
    }

    pub(crate) fn fn_instance(
        &mut self,
        i: usize,
        args: Vec<Type>,
        callbacks: Specialization,
    ) -> Result<String, String> {
        let args: Vec<Type> = args.iter().map(|a| self.normalize(a)).collect();
        let base = self.fns.canonical(i);
        let name = if callbacks.is_empty() {
            mangle_instance(&base, &args, &self.const_ints)
        } else {
            mangle_static(&base, &args, &callbacks)
        };
        if let Some((prev, _)) = self.fn_instances.get(&name) {
            if prev.template != i
                || prev.args != args
                || self
                    .closures
                    .instances
                    .get(&name)
                    .is_some_and(|s| s != &callbacks)
            {
                return self.collision(&name);
            }
            return Ok(name);
        }
        if self.fns.declares(&name) {
            return self.collision(&name);
        }
        let inst = self.register(&name, true, i, &args)?;
        if !callbacks.is_empty() {
            self.closures.instances.insert(name.clone(), callbacks);
        }
        let site = self.instantiation_site.unwrap_or(self.span);
        self.fn_instances.insert(name.clone(), (inst, site));
        Ok(name)
    }

    pub(crate) fn proof_function(&self, name: &str) -> bool {
        self.fn_instances
            .get(name)
            .map(|(inst, _)| inst.template)
            .or_else(|| self.fns.find(name, &self.crate_name))
            .is_some_and(|i| matches!(self.fns.items[i].decl, FnRef::Fn(f) if f.is_proof()))
    }

    fn key(&self, work: &Work) -> String {
        match work {
            Work::Body(i, n) => canonical_key(&self.fns.items[*i].crate_name, n),
            Work::Layout(i, n) => format!(
                "type {}",
                canonical_key(&self.types.items[*i].crate_name, n)
            ),
            Work::Constant(i) => {
                let c = &self.program.consts[*i];
                format!("const {}", canonical_key(&c.crate_name, &c.name))
            }
            Work::Extern(i) => format!("extern {}", self.program.extern_fns[*i].name),
            Work::Drop(i, n) => format!(
                "drop {}",
                canonical_key(&self.program.drops[*i].crate_name, n)
            ),
            Work::Trampoline(n) => format!("thread {n}"),
            Work::Literal(value) => format!("literal {:016x}", crate::mangle::fingerprint(value)),
        }
    }

    fn enqueue(&mut self, work: Work) {
        if self.states.contains_key(&work) {
            return;
        }
        let key = self.key(&work);
        self.reason
            .entry(key)
            .or_insert_with(|| self.current.clone());
        self.states.insert(work.clone(), State::Queued);
        self.queue.push_back(work);
    }

    fn enqueue_fn(&mut self, name: &str) -> bool {
        let name = self
            .closures
            .owners
            .get(name)
            .map_or(name, |(target, _)| target);
        if self.mode == PlanMode::Emit && self.proof_function(name) {
            return false;
        }
        if let Some((inst, _)) = self.fn_instances.get(name) {
            self.enqueue(Work::Body(inst.template, name.to_owned()));
        } else if let Some(i) = self.fns.find(name, &self.crate_name) {
            match self.fns.items[i].decl {
                FnRef::Fn(f) if f.type_params.is_empty() => {
                    self.enqueue(Work::Body(i, f.name.clone()))
                }
                FnRef::Extern(_) => self.enqueue(Work::Extern(i - self.program.functions.len())),
                _ => return false,
            }
        } else {
            return false;
        }
        true
    }

    fn enqueue_type(&mut self, i: usize, name: String, usage: TypeUse) {
        match usage {
            TypeUse::Value => self.enqueue(Work::Layout(i, name)),
            TypeUse::Layout => {
                self.deferred_layouts
                    .entry((i, name))
                    .or_insert_with(|| self.current.clone());
            }
        }
    }

    pub(crate) fn defer_dispatch(
        &mut self,
        selector: Type,
        signature: word_ast::ast::CallableBound,
        span: Span,
    ) -> Result<String, String> {
        let key = (self.crate_name.clone(), selector);
        if let Some(decl) = self.open_calls.get(&key) {
            return Ok(decl.name.clone());
        }
        let name = format!(
            "{}_open{}",
            word_ast::ast::DISPATCH_PREFIX,
            self.open_calls.len()
        );
        if !self.probes.active {
            let decl = word_surface::surface::dispatch_declaration(
                name.clone(),
                &key.0,
                span,
                key.1.clone(),
                signature,
            );
            self.commit(|refs| refs.function(&decl))?;
            self.open_calls.insert(key, decl);
        }
        Ok(name)
    }

    fn commit(&mut self, collect: impl FnOnce(&mut Refs)) -> Result<(), String> {
        let mut refs = Refs {
            runtime: (self.mode == PlanMode::Emit).then_some(self),
            ..Refs::default()
        };
        collect(&mut refs);
        let Refs {
            closure,
            types,
            fns,
            constants,
            threads,
            literals,
            ..
        } = refs;
        if let Some(span) = closure {
            return Self::escape(span);
        }
        for (name, usage) in types {
            if let Some(inst) = self.instances.get(&name) {
                self.enqueue_type(inst.template, name, usage);
            } else if let Some(i) = self.types.find(&name, &self.crate_name) {
                if self.type_params(i).is_empty()
                    && i < self.program.structs.len() + self.program.enums.len()
                {
                    self.enqueue_type(i, self.types.items[i].name.clone(), usage);
                }
            }
        }
        for name in fns {
            self.enqueue_fn(&name);
        }
        if self.mode == PlanMode::Emit {
            for name in constants {
                if let Some(i) = self.constants.find(&name, &self.crate_name) {
                    self.enqueue(Work::Constant(i));
                }
            }
            for name in threads {
                let Some(i) = self.fns.find(&name, &self.crate_name) else {
                    return self.fail("E_MONO_UNKNOWN", &format!("missing thread target '{name}'"));
                };
                self.enqueue(Work::Trampoline(canonical_key(
                    &self.fns.items[i].crate_name,
                    &self.fns.items[i].name,
                )));
            }
            for value in literals {
                self.enqueue(Work::Literal(value));
            }
        }
        Ok(())
    }

    fn enter(
        &mut self,
        crate_name: &str,
        span: Span,
        rec_depth: usize,
        ancestors: Vec<(bool, usize)>,
        subst: Subst,
    ) {
        self.closures.context = Default::default();
        self.instantiation_site = None;
        self.in_proof = false;
        self.subst = subst;
        self.crate_name = crate_name.to_string();
        self.span = span;
        self.rec_depth = rec_depth;
        self.ancestors = ancestors;
        self.ret_ty = Type::Unit;
        self.scopes = vec![HashMap::new()];
    }

    fn params(&mut self, params: &[Param]) -> Result<Vec<Param>, String> {
        let mut out = Vec::with_capacity(params.len());
        for p in params {
            self.span = p.span;
            let mut p2 = p.clone();
            p2.ty = self.concrete_here(&p.ty)?;
            self.bind(
                &p2.name,
                Slot {
                    local: crate::closure::Local::parameter(p2.ownership),
                    ty: Some(p2.ty.clone()),
                    template: self.template_here(&p.ty),
                },
            );
            out.push(p2);
        }
        for p in &mut out {
            if let Some(r) = &mut p.refinement {
                self.refinement(r, Slot::concrete(&p.ty))?;
            }
        }
        Ok(out)
    }

    fn contracts(
        &mut self,
        ret_ty: &Type,
        requires: &mut [word_ast::Expr],
        ensures: &mut [word_ast::Expr],
        refinement: Option<&mut word_ast::Expr>,
    ) -> Result<(), String> {
        self.ret_ty = ret_ty.clone();
        for r in requires {
            *r = self.contract(r)?;
        }
        self.scopes.push(HashMap::new());
        self.declare("ret", Some(ret_ty.clone()));
        if let Some(r) = refinement {
            self.refinement(r, Slot::concrete(ret_ty))?;
        }
        for e in ensures {
            *e = self.contract(e)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn function(&mut self, f: &FnDecl) -> Result<FnDecl, String> {
        if self.closures.context.owner.is_empty() {
            self.closures.context.owner = word_hir::canonical_key(&f.crate_name, &f.name);
            self.closures.context.outer = f
                .type_params
                .iter()
                .filter_map(|p| self.subst.get(p).cloned())
                .collect();
        }
        self.in_proof = f.is_proof();
        let mut out = f.clone();
        out.params = self.params(&f.params)?;
        self.span = f.span;
        out.ret_ty = self.concrete_here(&f.ret_ty)?;
        self.contracts(
            &out.ret_ty,
            &mut out.requires,
            &mut out.ensures,
            out.ret_refinement.as_mut(),
        )?;
        if let Some(d) = &f.decreases {
            out.decreases = Some(self.proof_expr(d, None)?.expr);
        }
        out.body = self.block(&f.body, None)?;
        self.in_proof = false;
        out.type_params = Vec::new();
        Ok(out)
    }

    fn invariants(&mut self, s: &mut StructDecl) -> Result<(), String> {
        self.scopes.push(HashMap::new());
        for (i, (name, ty)) in s.fields.iter().enumerate() {
            if let Some(Some(pred)) = s.field_ranges.get_mut(i) {
                self.refinement(pred, Slot::concrete(ty))?;
            }
            self.declare(name, Some(ty.clone()));
        }
        self.in_proof = true;
        for m in &mut s.models {
            self.span = m.span;
            m.ty = self.concrete_here(&m.ty)?;
            self.declare(&m.name, Some(m.ty.clone()));
        }
        for m in &mut s.models {
            m.expr = self.rewrite(&m.expr, Some(&m.ty))?;
        }
        self.in_proof = false;
        for inv in &mut s.invariants {
            *inv = self.contract(inv)?;
        }
        self.scopes.pop();
        Ok(())
    }

    fn drop_decl(&mut self, d: &DropDecl, self_slot: Slot) -> Result<DropDecl, String> {
        let mut out = d.clone();
        self.bind(&d.self_name, self_slot);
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

    fn expand_type(&mut self, i: usize, name: &str, usage: TypeUse) -> Result<(), String> {
        let inst = self
            .instances
            .get(name)
            .cloned()
            .unwrap_or_else(|| Instance::plain(i));
        let subst = zip_subst(self.type_params(i), &inst.args);
        let origin = self.types.items[i].name.clone();
        match self.types.items[i].decl {
            TypeDecl::Struct(s) => {
                self.enter(
                    &s.crate_name,
                    s.span,
                    inst.rec_depth,
                    inst.ancestors.clone(),
                    subst.clone(),
                );
                let mut out = s.clone();
                if self.rewrite_bodies {
                    for (j, (_, ty)) in out.fields.iter_mut().enumerate() {
                        *ty = self.concrete_here(ty)?;
                        if let Some(Some(d)) = out.defaults.get_mut(j) {
                            self.span = d.span;
                            *d = self.rewrite(d, Some(ty))?;
                        }
                    }
                    self.invariants(&mut out)?;
                }
                if !inst.args.is_empty() {
                    out.name = name.to_string();
                    out.type_params.clear();
                    out.mono_origin = Some(origin.clone());
                    out.instance_args = inst.args;
                }
                self.commit(|refs| refs.struct_decl(&out, usage))?;
                self.out_structs
                    .entry(i)
                    .or_default()
                    .insert(name.to_string(), out);
            }
            TypeDecl::Enum(e) => {
                self.enter(
                    &e.crate_name,
                    e.span,
                    inst.rec_depth,
                    inst.ancestors.clone(),
                    subst.clone(),
                );
                let mut out = e.clone();
                if self.rewrite_bodies {
                    for v in &mut out.variants {
                        if let Some(p) = &v.payload {
                            v.payload = Some(self.concrete_here(p)?);
                        }
                    }
                }
                if !inst.args.is_empty() {
                    out.name = name.to_string();
                    out.type_params.clear();
                    out.mono_origin = Some(origin.clone());
                }
                self.commit(|refs| {
                    out.variants
                        .iter()
                        .filter_map(|v| v.payload.as_ref())
                        .for_each(|t| refs.type_use(t, usage));
                })?;
                self.out_enums
                    .entry(i)
                    .or_default()
                    .insert(name.to_string(), out);
            }
        }
        if usage == TypeUse::Value {
            for (slot, _) in self.drops_of(i) {
                self.enqueue(Work::Drop(slot, name.to_owned()));
            }
        }
        Ok(())
    }

    fn expand_drop(&mut self, slot: usize, name: &str) -> Result<(), String> {
        let d = &self.program.drops[slot];
        let found = self.types.find(&d.type_name, &d.crate_name);
        let inst = self
            .instances
            .get(name)
            .cloned()
            .unwrap_or_else(|| Instance::plain(found.unwrap_or_default()));
        let drop_subst = zip_subst(&d.type_params, &inst.args);
        self.enter(
            &d.crate_name,
            d.span,
            inst.rec_depth,
            inst.ancestors.clone(),
            drop_subst,
        );
        let params = found.map_or(&[][..], |i| self.type_params(i));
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
        let self_slot = Slot {
            local: Default::default(),
            ty: Some(found.map_or_else(
                || Type::Struct(name.to_owned()),
                |i| self.nominal(i, name.to_owned()),
            )),
            template: found
                .filter(|_| !inst.args.is_empty())
                .and_then(|i| parametric(self.template_pattern(i))),
        };
        let mut out = if self.rewrite_bodies {
            self.drop_decl(d, self_slot)?
        } else {
            d.clone()
        };
        if !inst.args.is_empty() {
            out.type_name = name.to_string();
            out.mono_origin = Some(d.type_name.clone());
        }
        self.commit(|refs| refs.drop_decl(&out))?;
        self.out_drops
            .entry(slot)
            .or_default()
            .insert(name.to_string(), out);
        Ok(())
    }

    fn expand_fn(&mut self, i: usize, name: &str) -> Result<(), String> {
        let (inst, site) = self.fn_instances.get(name).cloned().map_or_else(
            || (Instance::plain(i), None),
            |(inst, site)| (inst, Some(site)),
        );
        let FnRef::Fn(f) = self.fns.items[inst.template].decl else {
            return Ok(());
        };
        let subst = zip_subst(&crate::closure::ordinary_params(f), &inst.args);
        self.enter(
            &f.crate_name,
            f.span,
            inst.rec_depth,
            inst.ancestors,
            subst.clone(),
        );
        self.instantiation_site = site;
        let callbacks = self.closures.instances.get(name).cloned();
        self.check_type_bounds(
            &f.type_bounds,
            &subst,
            &f.crate_name,
            f.span,
            callbacks.as_ref().map(|s| (f.params.as_slice(), s)),
        )?;
        let mut out = if !self.rewrite_bodies {
            f.clone()
        } else if let Some(callbacks) = callbacks {
            let specialized = self.specialize_callbacks(f, callbacks)?;
            self.function(&specialized)?
        } else {
            self.function(f)?
        };
        if !f.type_params.is_empty() {
            out.name = name.to_string();
            out.type_bounds.clear();
            out.mono_origin = Some(f.name.clone());
        }
        self.commit(|refs| refs.function(&out))?;
        self.out_fns
            .entry(inst.template)
            .or_default()
            .insert(name.to_string(), out);
        Ok(())
    }

    pub(crate) fn canonical_iface_name(&self, name: &str, context_crate: &str) -> String {
        if self.program.ifaces.iter().any(|i| i.name == name) {
            return name.to_string();
        }
        if name.contains("::") {
            let mangled = name.replace("::", "__");
            if self.program.ifaces.iter().any(|i| i.name == mangled) {
                return mangled;
            }
            return mangled;
        }
        if name.contains("__") {
            return name.to_string();
        }
        if !context_crate.is_empty() {
            let local = format!("{}__{}", context_crate.replace('-', "_"), name);
            if self.program.ifaces.iter().any(|i| i.name == local) {
                return local;
            }
        }
        let matches: Vec<&str> = self
            .program
            .ifaces
            .iter()
            .filter(|i| {
                let s = i.name.rsplit("::").next().unwrap_or(&i.name);
                let short = s.rsplit_once("__").map_or(s, |(_, t)| t);
                short == name
            })
            .map(|i| i.name.as_str())
            .collect();
        if matches.len() == 1 {
            matches[0].to_string()
        } else {
            name.to_string()
        }
    }

    fn match_type_pattern(
        &self,
        pattern: &Type,
        concrete: &Type,
        imp_crate: &str,
        imp_tps: &[String],
        bindings: &mut Subst,
    ) -> bool {
        if let Type::TypeParam(tp) = pattern {
            if imp_tps.contains(tp) {
                let norm = self.normalize(concrete);
                if let Some(prev) = bindings.get(tp) {
                    return self.normalize(prev) == norm;
                }
                bindings.insert(tp.clone(), norm);
                return true;
            }
            return pattern == concrete;
        }
        match concrete {
            Type::Struct(cn) | Type::Enum(cn) => {
                if let Some(inst) = self.instance(cn) {
                    let Type::Generic {
                        name: pn,
                        args: pargs,
                    } = pattern
                    else {
                        return false;
                    };
                    if self.types.find(pn, imp_crate) != Some(inst.template)
                        || pargs.len() != inst.args.len()
                    {
                        return false;
                    }
                    return pargs.iter().zip(&inst.args).all(|(pa, ca)| {
                        self.match_type_pattern(pa, ca, imp_crate, imp_tps, bindings)
                    });
                }
                match pattern {
                    Type::Struct(pn) | Type::Enum(pn) => {
                        match (
                            self.types.find(pn, imp_crate),
                            self.types.find(cn, &self.crate_name),
                        ) {
                            (Some(a), Some(b)) => a == b,
                            _ => pn == cn,
                        }
                    }
                    _ => false,
                }
            }
            Type::Generic {
                name: cn,
                args: cargs,
            } => {
                let Type::Generic {
                    name: pn,
                    args: pargs,
                } = pattern
                else {
                    return false;
                };
                if pargs.len() != cargs.len() {
                    return false;
                }
                let same_head = match (
                    self.types.find(pn, imp_crate),
                    self.types.find(cn, &self.crate_name),
                ) {
                    (Some(a), Some(b)) => a == b,
                    _ => pn == cn,
                };
                same_head
                    && pargs.iter().zip(cargs).all(|(pa, ca)| {
                        self.match_type_pattern(pa, ca, imp_crate, imp_tps, bindings)
                    })
            }
            Type::Slice(ce) => match pattern {
                Type::Slice(pe) => self.match_type_pattern(pe, ce, imp_crate, imp_tps, bindings),
                _ => false,
            },
            Type::Array(ce, cn) => match pattern {
                Type::Array(pe, pn) if pn == cn => {
                    self.match_type_pattern(pe, ce, imp_crate, imp_tps, bindings)
                }
                Type::NamedArray(pe, pn)
                    if self.const_ints.get(pn).copied() == Some(*cn as i64) =>
                {
                    self.match_type_pattern(pe, ce, imp_crate, imp_tps, bindings)
                }
                _ => false,
            },
            Type::NamedArray(ce, cn) => match pattern {
                Type::NamedArray(pe, pn)
                    if pn == cn
                        || (self.const_ints.contains_key(pn)
                            && self.const_ints.get(pn) == self.const_ints.get(cn)) =>
                {
                    self.match_type_pattern(pe, ce, imp_crate, imp_tps, bindings)
                }
                Type::Array(pe, pn) if self.const_ints.get(cn).copied() == Some(*pn as i64) => {
                    self.match_type_pattern(pe, ce, imp_crate, imp_tps, bindings)
                }
                _ => false,
            },
            Type::Resource {
                name: cn,
                state: cs,
            } => match pattern {
                Type::Resource {
                    name: pn,
                    state: ps,
                } => pn == cn && ps == cs,
                _ => false,
            },
            other => pattern == other,
        }
    }

    pub(crate) fn find_iface_impl<'b>(
        &'b self,
        iface_name: &str,
        concrete_iface_args: &[Type],
        concrete_ty: &Type,
        context_crate: &str,
    ) -> Option<(&'b IfaceImplDecl, Subst)> {
        let want_iface = self.canonical_iface_name(iface_name, context_crate);
        for imp in &self.program.iface_impls {
            let imp_iface = self.canonical_iface_name(&imp.iface_name, &imp.crate_name);
            if imp_iface != want_iface {
                continue;
            }
            if imp.iface_args.len() != concrete_iface_args.len() {
                continue;
            }
            let mut bindings = Subst::new();
            if !self.match_type_pattern(
                &imp.target_ty,
                concrete_ty,
                &imp.crate_name,
                &imp.type_params,
                &mut bindings,
            ) {
                continue;
            }
            let args_ok = imp
                .iface_args
                .iter()
                .zip(concrete_iface_args)
                .all(|(pa, ca)| {
                    self.match_type_pattern(
                        pa,
                        ca,
                        &imp.crate_name,
                        &imp.type_params,
                        &mut bindings,
                    )
                });
            if args_ok
                && imp.type_bounds.iter().all(|(tp, bounds)| {
                    !bounds
                        .iter()
                        .filter_map(Bound::interface)
                        .any(|b| b.iface == "Copy")
                        || bindings.get(tp).is_some_and(|ty| self.is_concrete_copy(ty))
                })
            {
                return Some((imp, bindings));
            }
        }
        None
    }

    pub(crate) fn missing_bound(&self, span: Span, message: &str) -> String {
        let site = self.instantiation_site.unwrap_or(span);
        let mut chain: Vec<_> =
            std::iter::successors(Some(&self.current), |at| self.reason.get(*at))
                .take(self.reason.len())
                .take_while(|at| self.reason.contains_key(*at))
                .map(String::as_str)
                .collect();
        chain.reverse();
        Self::error(
            site,
            "E_IFACE_NOT_IMPLEMENTED",
            &format!("{message} ({})", chain.join(" -> ")),
        )
    }

    pub(crate) fn check_type_bounds(
        &mut self,
        bounds: &[(String, Vec<Bound>)],
        subst: &Subst,
        context_crate: &str,
        span: Span,
        callbacks: Option<(&[Param], &Specialization)>,
    ) -> Result<(), String> {
        for (name, constraints) in bounds {
            for bound in constraints.iter().filter_map(Bound::callable) {
                let Some((params, args)) = callbacks else {
                    return Err(Self::error(
                        span,
                        "E_CLOSURE_BOUND",
                        "missing static callback argument",
                    ));
                };
                let expected = self.concrete_signature(bound, subst, context_crate)?;
                let mut matched = false;
                for (i, callback) in args {
                    if matches!(&params[*i].ty, Type::TypeParam(t) if t == name) {
                        crate::closure::validate_signature(callback, &expected, params[*i].span)?;
                        matched = true;
                    }
                }
                if !matched {
                    return Err(Self::error(
                        span,
                        "E_CLOSURE_BOUND",
                        "unconstrained static callback argument",
                    ));
                }
            }
        }
        self.bound_levels(bounds, subst, context_crate, span, 0)
            .map(|_| ())
    }

    fn bound_recursion(span: Span) -> String {
        Self::error(
            span,
            "E_MONO_RECURSION",
            "recursive interface bound check exceeded depth limit",
        )
    }

    fn bound_levels(
        &mut self,
        bounds: &[(String, Vec<Bound>)],
        subst: &Subst,
        context_crate: &str,
        span: Span,
        depth: usize,
    ) -> Result<usize, String> {
        if bounds.is_empty() {
            return Ok(0);
        }
        if depth > MAX_DEPTH {
            return Err(Self::bound_recursion(span));
        }
        let mut nested = 0;
        for (tp, bs) in bounds {
            if bs.iter().any(|b| b.callable().is_some()) {
                if depth != 0 || bs.len() != 1 || subst.contains_key(tp) {
                    return Err(Self::error(
                        span,
                        "E_CLOSURE_BOUND",
                        "a callable must be a static function argument",
                    ));
                }
                continue;
            }
            let Some(concrete) = subst.get(tp) else {
                return Err(self.missing_bound(
                    span,
                    &format!(
                        "unconstrained type parameter `{}` cannot satisfy interface bound(s)",
                        tp
                    ),
                ));
            };
            for b in bs.iter().filter_map(Bound::interface) {
                if b.iface == "Copy" {
                    if !self.is_concrete_copy(concrete) {
                        return Err(self.missing_bound(
                            span,
                            &format!(
                                "type `{}` does not satisfy `Copy` bound required for `{}`",
                                concrete.display(),
                                tp
                            ),
                        ));
                    }
                    continue;
                }
                let mut concrete_args = Vec::with_capacity(b.args.len());
                for a in &b.args {
                    concrete_args.push(self.concretize(a, subst, context_crate)?);
                }
                let key = (
                    self.canonical_iface_name(&b.iface, context_crate),
                    concrete_args.iter().map(|a| self.normalize(a)).collect(),
                    self.normalize(concrete),
                );
                match self.proven_bounds.get(&key) {
                    Some(Some(levels)) if depth + levels <= MAX_DEPTH => {
                        nested = nested.max(*levels);
                        continue;
                    }
                    Some(_) => return Err(Self::bound_recursion(span)),
                    None => {}
                }
                let Some((imp, imp_subst)) =
                    self.find_iface_impl(&b.iface, &concrete_args, concrete, context_crate)
                else {
                    let iface_disp = if concrete_args.is_empty() {
                        b.iface.clone()
                    } else {
                        let args_s: Vec<String> = concrete_args.iter().map(Type::display).collect();
                        format!("{}<{}>", b.iface, args_s.join(", "))
                    };
                    return Err(self.missing_bound(
                        span,
                        &format!(
                            "type `{}` does not implement interface `{}` required for `{}`",
                            concrete.display(),
                            iface_disp,
                            tp
                        ),
                    ));
                };
                let imp_bounds = imp.type_bounds.clone();
                let imp_crate = imp.crate_name.clone();
                self.proven_bounds.insert(key.clone(), None);
                match self.bound_levels(&imp_bounds, &imp_subst, &imp_crate, span, depth + 1) {
                    Ok(levels) => {
                        self.proven_bounds.insert(key, Some(levels));
                        nested = nested.max(levels);
                    }
                    Err(e) => {
                        self.proven_bounds.remove(&key);
                        return Err(e);
                    }
                }
            }
        }
        Ok(nested + 1)
    }

    pub(crate) fn drop_info(&self) -> &word_ast::DropInfo {
        self.drops
            .get_or_init(|| word_ast::DropInfo::new(self.program))
    }

    pub(crate) fn is_concrete_copy(&self, ty: &Type) -> bool {
        self.declared_type(ty, 0)
            .is_some_and(|ty| !self.drop_info().is_move_only(&ty))
    }

    fn declared_type(&self, ty: &Type, depth: usize) -> Option<Type> {
        if depth > MAX_DEPTH {
            return None;
        }
        let nested = |ty: &Type| self.declared_type(ty, depth + 1);
        Some(match ty {
            Type::Array(elem, len) => Type::Array(Box::new(nested(elem)?), *len),
            Type::NamedArray(elem, len) => Type::NamedArray(Box::new(nested(elem)?), len.clone()),
            Type::Struct(name) | Type::Enum(name) => {
                let Some(inst) = self.instance(name) else {
                    return Some(ty.clone());
                };
                Type::Generic {
                    name: self.types.canonical(inst.template),
                    args: inst.args.iter().map(nested).collect::<Option<_>>()?,
                }
            }
            _ => ty.clone(),
        })
    }

    pub(crate) fn run(
        mut self,
        seeds: &MonoSeeds,
        mode: PlanMode,
        rewrite_bodies: bool,
    ) -> Result<(MonoPlan, Vec<usize>), String> {
        self.mode = mode;
        self.rewrite_bodies = rewrite_bodies;
        let program = self.program;
        let mut out = Program {
            imports: program.imports.clone(),
            dispatch_tables: program.dispatch_tables.clone(),
            uses: program.uses.clone(),
            resources: program.resources.clone(),
            ifaces: program.ifaces.clone(),
            iface_impls: program.iface_impls.clone(),
            ..Program::default()
        };
        for imp in &mut out.iface_impls {
            if !imp.type_params.is_empty() {
                imp.target_move_only = self.drop_info().is_move_only(&imp.target_ty);
            }
        }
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

        for d in &program.drops {
            let found = self.types.find(&d.type_name, &d.crate_name);
            if !d.type_params.is_empty() && !found.is_some_and(|i| !self.type_params(i).is_empty())
            {
                return Err(Self::error(
                    d.span,
                    if found.is_some() {
                        "E_MONO_ARITY"
                    } else {
                        "E_MONO_UNKNOWN"
                    },
                    &format!("generic drop for non-generic type '{}'", d.type_name),
                ));
            }
        }
        if self.rewrite_bodies {
            for c in &program.consts {
                self.enter(&c.crate_name, c.span, 0, Vec::new(), Subst::new());
                let ty = self.concrete_here(&c.ty)?;
                self.consts.insert(c.name.clone(), ty);
            }
        }
        if mode == PlanMode::Check {
            self.current = "check".into();
            for i in 0..program.consts.len() {
                self.enqueue(Work::Constant(i));
            }
            for a in &program.type_aliases {
                self.enter(&a.crate_name, a.span, 0, Vec::new(), Subst::new());
                let mut alias = a.clone();
                alias.base = self.concrete_here(&a.base)?;
                if let Some(r) = &mut alias.refinement {
                    self.declare("self", Some(alias.base.clone()));
                    self.refinement(r, Slot::concrete(&alias.base))?;
                }
                self.commit(|refs| {
                    refs.ty(&alias.base);
                    if let Some(r) = &alias.refinement {
                        refs.expr(r);
                    }
                })?;
                out.type_aliases.push(alias);
            }
            for i in 0..program.structs.len() + program.enums.len() {
                if self.type_params(i).is_empty() {
                    self.enqueue(Work::Layout(i, self.types.items[i].name.clone()));
                }
            }
            for i in 0..program.extern_fns.len() {
                self.enqueue(Work::Extern(i));
            }
            for (i, f) in program.functions.iter().enumerate() {
                if f.type_params.is_empty() {
                    self.enqueue(Work::Body(i, f.name.clone()));
                }
            }
            for (i, d) in program.drops.iter().enumerate() {
                if !self
                    .types
                    .find(&d.type_name, &d.crate_name)
                    .is_some_and(|i| !self.type_params(i).is_empty())
                {
                    self.enqueue(Work::Drop(i, d.type_name.clone()));
                }
            }
        } else {
            self.current = "root".into();
            self.crate_name.clear();
            for name in &seeds.functions {
                if !self.enqueue_fn(name) {
                    return self.fail(
                        "E_MONO_UNKNOWN",
                        &format!("missing concrete function root '{name}'"),
                    );
                }
            }
            self.current = "abi".into();
            for name in &seeds.abi_types {
                if let Some(n) = name.strip_prefix("const ") {
                    if let Some(i) = self.constants.find(n, "") {
                        self.enqueue(Work::Constant(i));
                        continue;
                    }
                } else if let Some(i) = self.types.find(name, "") {
                    if self.type_params(i).is_empty() {
                        self.enqueue(Work::Layout(i, self.types.items[i].name.clone()));
                        continue;
                    }
                }
                return self.fail(
                    "E_MONO_UNKNOWN",
                    &format!("missing concrete ABI root '{name}'"),
                );
            }
        }
        let mut constants = BTreeMap::new();
        let mut externs = BTreeMap::new();
        let mut bodies = Vec::new();
        loop {
            if let Some(body) = self.closures.pending.pop_front() {
                self.enter(
                    &body.decl.crate_name,
                    body.decl.span,
                    body.depth,
                    body.ancestors.clone(),
                    body.subst.clone(),
                );
                let key = canonical_key(&body.decl.crate_name, &body.decl.name);
                self.reason
                    .entry(key.clone())
                    .or_insert_with(|| body.context.owner.clone());
                self.current = key;
                self.closures.context = body.context.clone();
                for (name, binding) in &body.context.forwarded {
                    self.bind(name, Slot::callback(binding.clone()));
                }
                let f = self.function(&body.decl)?;
                self.commit(|refs| refs.function(&f))?;
                bodies.push(f);
                continue;
            }
            let (work, usage) = if let Some(work) = self.queue.pop_front() {
                (work, TypeUse::Value)
            } else if let Some(((i, name), parent)) = self.deferred_layouts.pop_first() {
                let work = Work::Layout(i, name);
                if self.states.contains_key(&work) {
                    continue;
                }
                self.reason.insert(self.key(&work), parent);
                (work, TypeUse::Layout)
            } else {
                break;
            };
            self.current = self.key(&work);
            self.states.insert(work.clone(), State::Expanding);
            match &work {
                Work::Layout(i, name) => self.expand_type(*i, name, usage)?,
                Work::Body(i, name) => self.expand_fn(*i, name)?,
                Work::Drop(i, name) => self.expand_drop(*i, name)?,
                Work::Constant(i) => {
                    let mut c = program.consts[*i].clone();
                    self.enter(&c.crate_name, c.span, 0, Vec::new(), Subst::new());
                    if self.rewrite_bodies {
                        c.ty = self.concrete_here(&c.ty)?;
                        c.value = self.rewrite(&c.value, Some(&c.ty))?;
                    }
                    self.commit(|refs| {
                        refs.ty(&c.ty);
                        refs.expr(&c.value);
                    })?;
                    constants.insert(*i, c);
                }
                Work::Extern(i) => {
                    let mut f = program.extern_fns[*i].clone();
                    self.enter(&f.crate_name, f.span, 0, Vec::new(), Subst::new());
                    if self.rewrite_bodies {
                        f.params = self.params(&f.params)?;
                        f.ret_ty = self.concrete_here(&f.ret_ty)?;
                        self.contracts(&f.ret_ty, &mut f.requires, &mut f.ensures, None)?;
                    }
                    self.commit(|refs| {
                        refs.params(&f.params);
                        refs.ty(&f.ret_ty);
                        for expr in f.requires.iter().chain(&f.ensures) {
                            refs.expr(expr);
                        }
                    })?;
                    externs.insert(*i, f);
                }
                Work::Trampoline(n) => {
                    if !self.enqueue_fn(n) {
                        return self.fail("E_MONO_UNKNOWN", &format!("missing thread body '{n}'"));
                    }
                }
                Work::Literal(_) => {}
            }
            self.states.insert(work, State::Done);
        }
        out.consts.extend(constants.into_values());
        out.extern_fns.extend(externs.into_values());
        let struct_count = program.structs.len();
        for i in 0..struct_count {
            out.structs.extend(
                self.out_structs
                    .remove(&i)
                    .unwrap_or_default()
                    .into_values(),
            );
        }
        let mut origins = Vec::new();
        for i in 0..program.enums.len() {
            out.enums.extend(
                self.out_enums
                    .remove(&(struct_count + i))
                    .unwrap_or_default()
                    .into_values(),
            );
            origins.resize(out.enums.len(), i);
        }
        for i in 0..program.functions.len() {
            out.functions
                .extend(self.out_fns.remove(&i).unwrap_or_default().into_values());
        }
        bodies.sort_by(|a, b| a.name.cmp(&b.name));
        out.functions.extend(bodies);
        for decl in std::mem::take(&mut self.open_calls).into_values() {
            out.dispatch_tables.insert(decl.name.clone(), Vec::new());
            out.functions.push(decl);
        }
        self.emit_owners(&mut out.functions);
        for slot in 0..program.drops.len() {
            out.drops.extend(
                self.out_drops
                    .remove(&slot)
                    .unwrap_or_default()
                    .into_values(),
            );
        }
        Ok((
            MonoPlan {
                program: out,
                reason: self.reason,
            },
            origins,
        ))
    }
}
