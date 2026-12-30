use std::cell::Cell;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Mutex;
use word_ast::ast::*;
use word_ast::NodeKey;

mod environment;
pub use environment::{Environment, Loan};
mod exits;
mod fields;
mod liveness;
pub use fields::DropPart;
mod loans;
use loans::Loans;
mod slices;
pub use exits::{BodyPlan, DropAction, ExitIndex, ExitKind, ExitPlan, ExitPlans, HirPath};
pub use slices::SliceSource;

const DEPTH_LIMIT: usize = 24;
const TYPE_NODE_LIMIT: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Walk {
    Slice,
    SliceOrTp,
    SliceOfSlice,
    DropMayFree,
}

#[derive(Clone, Copy)]
enum Memo {
    Clear { height: usize },
    FoundFrom(usize),
}

struct Found;

fn fits_budget(ty: &Type, budget: &mut usize) -> bool {
    let Some(left) = budget.checked_sub(1) else {
        return false;
    };
    *budget = left;
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => fits_budget(e, budget),
        Type::Generic { args, .. } => args.iter().all(|a| fits_budget(a, budget)),
        _ => true,
    }
}

pub fn drop_node_name(type_key: &str) -> String {
    format!("drop${}", type_key.replace("::", "$"))
}

fn qualified(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() || name.contains("::") {
        name.to_string()
    } else {
        format!("{}::{}", crate_name, name)
    }
}

pub struct OwnDiag {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
    pub hint: String,
}

#[derive(Default)]
pub struct OwnReport {
    pub exits: BodyPlan,
    pub diags: Vec<OwnDiag>,
    drop_sites: Vec<DropSite>,
    pub freed_vars: Vec<String>,
}

enum DropSite {
    TupleComponent(String, Span),
    Immediate(String, Span),
}

impl OwnReport {
    pub fn drops(&self) -> Vec<(String, Span)> {
        self.collect_drops(false)
    }

    pub fn effect_drops(&self) -> Vec<(String, Span)> {
        self.collect_drops(true)
    }

    fn collect_drops(&self, components: bool) -> Vec<(String, Span)> {
        let mut drops = Vec::new();
        for site in &self.drop_sites {
            match site {
                DropSite::TupleComponent(_, _) if !components => {}
                DropSite::TupleComponent(key, span) | DropSite::Immediate(key, span) => {
                    drops.push((key.clone(), *span))
                }
            }
        }
        drops
    }
}

#[derive(Clone)]
pub struct Sig<'a> {
    index: usize,
    owner: &'a str,
    pub params: &'a [Param],
    pub ret_ty: &'a Type,
    pub projection: Ownership,
}

fn subst_ty_own(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::TypeParam(p) => map.get(p).cloned().unwrap_or_else(|| ty.clone()),
        Type::Slice(e) => Type::Slice(Box::new(subst_ty_own(e, map))),
        Type::Array(e, n) => Type::Array(Box::new(subst_ty_own(e, map)), *n),
        Type::NamedArray(e, n) => Type::NamedArray(Box::new(subst_ty_own(e, map)), n.clone()),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| subst_ty_own(a, map)).collect(),
        },
        other => other.clone(),
    }
}

#[derive(Default)]
pub struct ProofCalls<'a> {
    local: HashMap<(&'a str, &'a str), bool>,
    unique: HashMap<&'a str, bool>,
}

impl<'a> ProofCalls<'a> {
    pub fn new(program: &'a Program) -> Self {
        let mut calls = Self::default();
        if !program
            .functions
            .iter()
            .any(|f| f.is_proof() || f.name == "assert")
            && !program.extern_fns.iter().any(|f| f.name == "assert")
        {
            return calls;
        }
        for f in &program.extern_fns {
            calls.local.insert((&f.crate_name, &f.name), false);
            calls.unique.insert(&f.name, false);
        }
        for f in &program.functions {
            calls.local.insert((&f.crate_name, &f.name), f.is_proof());
            calls
                .unique
                .entry(&f.name)
                .and_modify(|v| *v = false)
                .or_insert(f.is_proof());
        }
        calls
    }

    pub fn contains(&self, owner: &str, expr: &Expr) -> bool {
        let ExprKind::Call { callee, .. } = &expr.kind else {
            return false;
        };
        let key = callee.split_once("::").unwrap_or((owner, callee));
        self.local
            .get(&key)
            .or_else(|| self.unique.get(callee.as_str()))
            .copied()
            .unwrap_or(callee == "assert")
    }
}

pub struct TypeTable<'a> {
    pub info: DropInfo,
    pub proofs: ProofCalls<'a>,
    structs: HashMap<String, &'a StructDecl>,
    enums: HashMap<String, &'a EnumDecl>,
    sigs: HashMap<String, Sig<'a>>,
    summaries: HashMap<usize, slices::Summary>,
    iface_tps: HashMap<String, Vec<String>>,
    consts: HashMap<String, Type>,
    memo: [Mutex<HashMap<String, HashMap<Type, Memo>>>; 4],
}

impl<'a> TypeTable<'a> {
    pub fn new(p: &'a Program) -> Self {
        let mut t = TypeTable {
            info: DropInfo::new(p),
            proofs: ProofCalls::new(p),
            structs: HashMap::new(),
            enums: HashMap::new(),
            sigs: HashMap::new(),
            summaries: HashMap::new(),
            iface_tps: HashMap::new(),
            consts: HashMap::new(),
            memo: Default::default(),
        };
        for s in &p.structs {
            t.structs.insert(s.name.clone(), s);
            t.structs.insert(qualified(&s.crate_name, &s.name), s);
        }
        for e in &p.enums {
            t.enums.insert(e.name.clone(), e);
            t.enums.insert(qualified(&e.crate_name, &e.name), e);
        }
        let mut index = p.functions.len();
        for f in &p.extern_fns {
            let sig = Sig {
                index,
                owner: &f.crate_name,
                params: &f.params,
                ret_ty: &f.ret_ty,
                projection: Ownership::Copy,
            };
            t.sigs
                .insert(qualified(&f.crate_name, &f.name), sig.clone());
            t.sigs.insert(f.name.clone(), sig);
            index += 1;
        }
        for (index, f) in p.functions.iter().enumerate() {
            let sig = Sig {
                index,
                owner: &f.crate_name,
                params: &f.params,
                ret_ty: &f.ret_ty,
                projection: f.ret_ownership,
            };
            t.sigs
                .insert(qualified(&f.crate_name, &f.name), sig.clone());
            t.sigs.insert(f.name.clone(), sig);
        }
        for iface in &p.ifaces {
            for m in &iface.methods {
                let key = format!("__iface::{}::{}", iface.name, m.name);
                t.sigs.insert(
                    key.clone(),
                    Sig {
                        index,
                        owner: &iface.crate_name,
                        params: &m.params,
                        ret_ty: &m.ret_ty,
                        projection: m.ret_ownership,
                    },
                );
                index += 1;
                t.iface_tps.insert(key, iface.type_params.clone());
            }
        }
        for c in &p.consts {
            t.consts.insert(c.name.clone(), c.ty.clone());
        }
        t.summarize_slices(p);
        t
    }

    pub fn struct_decl(&self, crate_name: &str, name: &str) -> Option<&'a StructDecl> {
        self.structs
            .get(&qualified(crate_name, name))
            .or_else(|| self.structs.get(name))
            .copied()
    }

    pub fn enum_decl(&self, crate_name: &str, name: &str) -> Option<&'a EnumDecl> {
        self.enums
            .get(&qualified(crate_name, name))
            .or_else(|| self.enums.get(name))
            .copied()
    }

    pub fn sig(&self, crate_name: &str, name: &str) -> Option<&Sig<'a>> {
        self.sigs
            .get(&qualified(crate_name, name))
            .or_else(|| self.sigs.get(name))
    }

    pub fn type_key(&self, crate_name: &str, name: &str) -> String {
        if let Some(s) = self.struct_decl(crate_name, name) {
            qualified(&s.crate_name, &s.name)
        } else if let Some(e) = self.enum_decl(crate_name, name) {
            qualified(&e.crate_name, &e.name)
        } else {
            name.to_string()
        }
    }

    fn tuple_len(&self, crate_name: &str, ty: &Type) -> Option<usize> {
        let (name, args) = match ty {
            Type::Struct(name) => (name, None),
            Type::Generic { name, args } => (name, Some(args)),
            _ => return None,
        };
        let decl = self.struct_decl(crate_name, name)?;
        let origin = decl.mono_origin.as_deref().unwrap_or(name);
        let arity = tuple_arity(origin.rsplit("::").next()?)?;
        (decl.fields.len() == arity
            && args.map_or(decl.type_params.is_empty(), |args| args.len() == arity)
            && decl
                .fields
                .iter()
                .enumerate()
                .all(|(i, (field, _))| *field == i.to_string())
            && self.info.decl(name).is_none())
        .then_some(arity)
    }

    pub fn members(&self, crate_name: &str, ty: &Type) -> Vec<Type> {
        match ty {
            Type::Struct(n) | Type::Enum(n) => {
                if let Some(s) = self.struct_decl(crate_name, n) {
                    s.fields.iter().map(|(_, t)| t.clone()).collect()
                } else if let Some(e) = self.enum_decl(crate_name, n) {
                    e.variants
                        .iter()
                        .filter_map(|v| v.payload.clone())
                        .collect()
                } else {
                    Vec::new()
                }
            }
            Type::Generic { name, args } => {
                if let Some(s) = self.struct_decl(crate_name, name) {
                    let map: HashMap<String, Type> = s
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    s.fields
                        .iter()
                        .map(|(_, t)| subst_ty_own(t, &map))
                        .collect()
                } else if let Some(e) = self.enum_decl(crate_name, name) {
                    let map: HashMap<String, Type> = e
                        .type_params
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    e.variants
                        .iter()
                        .filter_map(|v| v.payload.as_ref().map(|p| subst_ty_own(p, &map)))
                        .collect()
                } else {
                    Vec::new()
                }
            }
            Type::Array(e, _) | Type::NamedArray(e, _) => vec![(**e).clone()],
            _ => Vec::new(),
        }
    }

    pub fn contains_slice(&self, crate_name: &str, ty: &Type, depth: usize) -> bool {
        self.walk(Walk::Slice, crate_name, ty, depth).is_err()
    }

    pub fn contains_slice_or_tp(&self, crate_name: &str, ty: &Type, depth: usize) -> bool {
        self.walk(Walk::SliceOrTp, crate_name, ty, depth).is_err()
    }

    pub fn contains_slice_of_slice(&self, crate_name: &str, ty: &Type, depth: usize) -> bool {
        self.walk(Walk::SliceOfSlice, crate_name, ty, depth)
            .is_err()
    }

    pub fn has_linear_field(&self, crate_name: &str, name: &str) -> bool {
        self.struct_decl(crate_name, name)
            .is_some_and(|s| s.fields.iter().any(|(_, t)| t.is_linear()))
    }

    pub fn drop_may_free(&self, crate_name: &str, ty: &Type, depth: usize) -> bool {
        self.walk(Walk::DropMayFree, crate_name, ty, depth).is_err()
    }

    fn walk(&self, walk: Walk, crate_name: &str, ty: &Type, depth: usize) -> Result<usize, Found> {
        if depth > DEPTH_LIMIT || !fits_budget(ty, &mut { TYPE_NODE_LIMIT }) {
            return Err(Found);
        }
        let memo = self.memo[walk as usize]
            .lock()
            .unwrap()
            .get(crate_name)
            .and_then(|types| types.get(ty))
            .copied();
        match memo {
            Some(Memo::Clear { height }) if depth + height > DEPTH_LIMIT => return Err(Found),
            Some(Memo::Clear { height }) => return Ok(height),
            Some(Memo::FoundFrom(from)) if depth >= from => return Err(Found),
            _ => {}
        }
        let result = self.expand(walk, crate_name, ty, depth);
        let entry = match result {
            Ok(height) => Memo::Clear { height },
            Err(Found) => Memo::FoundFrom(depth),
        };
        self.memo[walk as usize]
            .lock()
            .unwrap()
            .entry(crate_name.to_string())
            .or_default()
            .insert(ty.clone(), entry);
        result
    }

    fn expand(
        &self,
        walk: Walk,
        crate_name: &str,
        ty: &Type,
        depth: usize,
    ) -> Result<usize, Found> {
        match (walk, ty) {
            (Walk::Slice, Type::Slice(_))
            | (Walk::SliceOrTp, Type::Slice(_) | Type::TypeParam(_)) => return Err(Found),
            (Walk::SliceOfSlice, Type::Slice(inner)) => {
                return Ok(self.walk(Walk::SliceOrTp, crate_name, inner, depth + 1)? + 1);
            }
            (
                Walk::DropMayFree,
                Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. },
            ) => {
                let frees = |d: &DropDecl| d.effects.iter().any(|e| e == "mem" || e == "raw_mem");
                if self.info.decl(n).is_some_and(frees) {
                    return Err(Found);
                }
            }
            _ => {}
        }
        let mut height = 0;
        for member in self.members(crate_name, ty) {
            if walk == Walk::DropMayFree && !self.info.needs_drop(&member) {
                continue;
            }
            height = height.max(self.walk(walk, crate_name, &member, depth + 1)? + 1);
        }
        Ok(height)
    }
}

#[derive(Default)]
struct PayloadAccess {
    written: Cell<bool>,
    moved: Cell<bool>,
}

#[derive(Clone)]
struct Var {
    match_access: Option<Rc<PayloadAccess>>,
    lifetime: liveness::Lifetime,
    loans: Loans,
    binding: Option<NodeKey>,
    name: String,
    ty: Option<Type>,
    view: bool,
    inout: bool,
    borrow: bool,
    derived: bool,
    outlives: bool,
    incoming_slice: bool,
    live: bool,
    moved: bool,
    fields: fields::FieldState,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Base,
    Read,
    Move,
    Discard,
}

#[derive(Default)]
struct Val {
    loans: Loans,
    ty: Option<Type>,
    from_drop: bool,
    derived: bool,
}

impl Val {
    fn is_scalar(&self) -> bool {
        self.ty
            .as_ref()
            .is_some_and(|ty| ty.is_numeric() || *ty == Type::Bool)
    }

    fn of(ty: Option<Type>) -> Self {
        Val {
            ty,
            ..Self::default()
        }
    }
}

type Scopes = Vec<Vec<Var>>;

struct LoopCtx {
    depth: usize,
    breaks: Vec<Scopes>,
    continues: Vec<Scopes>,
}

struct Pass<'t, 'a> {
    table: &'t TypeTable<'a>,
    summary: Option<&'t mut slices::Summary>,
    excluded_instance: Option<&'t Type>,
    crate_name: String,
    copy_params: BTreeSet<String>,
    scopes: Scopes,
    uses: Vec<liveness::Uses>,
    loops: Vec<LoopCtx>,
    self_name: Option<String>,
    report: OwnReport,
    index: ExitIndex,
    transfer: Option<Vec<NodeKey>>,
    projection: bool,
    returning_borrow: bool,
    seen: BTreeSet<(&'static str, usize, usize, String)>,
}

fn merge_scopes(into: &mut Scopes, other: &Scopes) {
    for (a, b) in into.iter_mut().zip(other) {
        for (x, y) in a.iter_mut().zip(b) {
            x.fields.merge(&y.fields, x.live, y.live);
            x.live |= y.live;
            x.moved |= y.moved;
            x.derived |= y.derived;
            x.merge_loans(y);
            x.incoming_slice &= y.incoming_slice;
            x.lifetime
                .retained
                .extend(y.lifetime.retained.iter().cloned());
        }
    }
}

fn place_base(mut e: &Expr) -> &Expr {
    while let ExprKind::FieldAccess(b, _) | ExprKind::Index(b, _) = &e.kind {
        e = b;
    }
    e
}

fn is_place(e: &Expr) -> bool {
    matches!(place_base(e).kind, ExprKind::Var(_))
}

pub fn place_path(e: &Expr) -> Option<Vec<String>> {
    match &e.kind {
        ExprKind::Var(n) => Some(vec![n.clone()]),
        ExprKind::FieldAccess(b, f) => {
            let mut p = place_path(b)?;
            p.push(f.clone());
            Some(p)
        }
        ExprKind::Index(b, _) => {
            let mut p = place_path(b)?;
            p.push("[]".to_string());
            Some(p)
        }
        _ => None,
    }
}

pub fn overlaps(a: &[String], b: &[String]) -> bool {
    a.iter().zip(b).all(|(x, y)| x == y)
}

pub fn children(e: &Expr) -> Vec<&Expr> {
    match &e.kind {
        ExprKind::Quantifier {
            lower, upper, body, ..
        } => vec![lower, upper, body],
        ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => vec![l, r],
        ExprKind::UnOp(_, x)
        | ExprKind::Cast(x, _)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _) => vec![x],
        ExprKind::Call { args, .. } => args.iter().collect(),
        ExprKind::ArrayLit(es) => es.iter().collect(),
        ExprKind::StructLit { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        ExprKind::EnumVariant { payload, .. } => payload.iter().map(|p| &**p).collect(),
        ExprKind::Closure(_)
        | ExprKind::Int(_)
        | ExprKind::SpecInt(_)
        | ExprKind::RefSubject(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. }
        | ExprKind::IfExpr { .. }
        | ExprKind::MatchExpr { .. } => Vec::new(),
        ExprKind::MethodCall { receiver, args, .. } => {
            std::iter::once(&**receiver).chain(args.iter()).collect()
        }
        ExprKind::Try(x) => vec![x],
    }
}

fn roots<'e>(e: &'e Expr, out: &mut Vec<&'e str>) {
    if let ExprKind::Var(n) = &e.kind {
        out.push(n);
    }
    for c in children(e) {
        roots(c, out);
    }
}

impl<'t, 'a> Pass<'t, 'a> {
    fn diag(&mut self, code: &'static str, span: &Span, message: String, hint: &'static str) {
        if self
            .seen
            .insert((code, span.line, span.col, message.clone()))
        {
            self.report.diags.push(OwnDiag {
                code,
                span: *span,
                message,
                hint: hint.to_owned(),
            });
        }
    }

    fn needs_drop(&self, ty: Option<&Type>) -> bool {
        ty.is_some_and(|t| self.table.info.needs_drop(t))
    }

    fn has_noncopy_type_param(&self, ty: &Type) -> bool {
        match ty {
            Type::TypeParam(p) => !self.copy_params.contains(p),
            Type::Array(e, _) | Type::NamedArray(e, _) => self.has_noncopy_type_param(e),
            Type::Generic { args, .. } => args.iter().any(|a| self.has_noncopy_type_param(a)),
            _ => false,
        }
    }

    fn move_only(&self, ty: Option<&Type>) -> bool {
        ty.is_some_and(|t| self.has_noncopy_type_param(t) || self.table.info.is_move_only(t))
    }

    fn contains_slice(&self, ty: Option<&Type>) -> bool {
        ty.is_none_or(|t| self.table.contains_slice(&self.crate_name, t, 0))
    }

    fn find(&self, name: &str) -> Option<(usize, usize)> {
        for (i, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(j) = scope.iter().rposition(|v| v.name == name) {
                return Some((i, j));
            }
        }
        None
    }

    fn var(&self, name: &str) -> Option<&Var> {
        self.find(name).map(|(i, j)| &self.scopes[i][j])
    }

    fn drop_key(&self, ty: Option<&Type>) -> Option<String> {
        let ty = ty?;
        if !self.table.info.needs_drop(ty) {
            return None;
        }
        match ty {
            Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. } => {
                Some(self.table.type_key(&self.crate_name, n))
            }
            Type::Array(e, _) | Type::NamedArray(e, _) => self.drop_key(Some(e)),
            _ => None,
        }
    }

    fn tuple_components(&self, ty: Option<&Type>, span: Span) -> Vec<DropSite> {
        let mut sites = Vec::new();
        if let Some(Type::Generic { name, args }) = ty {
            if name.rsplit("::").next().and_then(tuple_arity) == Some(args.len()) {
                for field in args.iter().rev() {
                    if let Some(key) = self.drop_key(Some(field)) {
                        sites.push(DropSite::TupleComponent(key, span));
                        sites.extend(self.tuple_components(Some(field), span));
                    }
                }
            }
        }
        sites
    }

    fn record_drop(&mut self, ty: Option<&Type>, span: &Span) {
        if let Some(key) = self.drop_key(ty) {
            self.report
                .drop_sites
                .extend(self.tuple_components(ty, *span));
            self.report.drop_sites.push(DropSite::Immediate(key, *span));
        }
    }

    fn check_unpack(&mut self, name: &str, ty: Option<&Type>, span: &Span) {
        let Some(arity) = unpack_arity(name) else {
            return;
        };
        if ty.and_then(|ty| self.table.tuple_len(&self.crate_name, ty)) != Some(arity) {
            self.diag(
                "E_TYPE_MISMATCH",
                span,
                format!("expected a tuple with {arity} elements for destructuring"),
                "match the binding count to the tuple fields",
            );
        }
    }

    fn check_supported(&mut self, ty: &Type, span: &Span) {
        match ty {
            Type::Slice(e) | Type::Array(e, _) | Type::NamedArray(e, _) => {
                if self.table.info.needs_drop(e) {
                    self.diag(
                        "E_UNSUPPORTED_DROP",
                        span,
                        format!(
                            "`{}`: arrays and slices of droppable values are not supported",
                            ty.display()
                        ),
                        "hold droppable values in individual variables or struct fields",
                    );
                }
                self.check_supported(e, span);
            }
            _ => {}
        }
    }

    fn declare(
        &mut self,
        key: NodeKey,
        name: &str,
        ty: Option<Type>,
        ownership: Ownership,
        is_param: bool,
        derived: bool,
    ) {
        let view = ownership == Ownership::View;
        let inout = ownership == Ownership::Inout;
        let borrow = view || inout;
        let live = !borrow;
        let v = Var {
            match_access: None,
            lifetime: liveness::Lifetime::default(),
            loans: Loans::new(),
            binding: (live && self.needs_drop(ty.as_ref())).then_some(key),
            name: name.to_string(),
            incoming_slice: is_param
                && (view || ownership == Ownership::Copy)
                && matches!(ty, Some(Type::Slice(_))),
            ty,
            view,
            inout,
            borrow,
            derived,
            outlives: borrow && is_param,
            live: live || inout,
            moved: false,
            fields: fields::FieldState::default(),
        };
        if let Some(scope) = self.scopes.last_mut() {
            scope.push(v);
        }
    }

    /// True when every borrow inside `e` is rooted in a `view`/`inout` parameter.
    fn borrows_from_params(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Var(n) => self.var(n).is_none_or(|v| {
                v.outlives || !v.derived && v.loans.is_empty() && !self.needs_drop(v.ty.as_ref())
            }),
            ExprKind::Call { callee, args, .. } => match self.table.sig(&self.crate_name, callee) {
                Some(sig) => sig.params.iter().zip(args).enumerate().all(|(i, (p, a))| {
                    let borrowed = matches!(p.ownership, Ownership::View | Ownership::Inout)
                        || self
                            .table
                            .slice_sources(sig)
                            .is_some_and(|sources| sources.iter().any(|src| src.param == i));
                    let temporary = self.needs_drop(Some(&p.ty))
                        && place_path(a).is_none()
                        && !self.is_borrow_call(a);
                    !(borrowed && temporary) && (!borrowed || self.borrows_from_params(a))
                }),
                None => args.iter().all(|a| self.borrows_from_params(a)),
            },
            _ => children(e).into_iter().all(|c| self.borrows_from_params(c)),
        }
    }

    fn no_escape(&mut self, v: &Val, span: &Span) {
        if v.derived && (!self.returning_borrow || self.view_struct(v.ty.as_ref())) {
            self.diag(
                "E_STACK_ESCAPE",
                span,
                "cannot store or return a borrow of memory owned by a droppable value".to_string(),
                "read elements through the owner instead of keeping a slice of it",
            );
        }
    }

    fn check_moved(&mut self, name: &str, span: &Span) {
        if self.var(name).is_some_and(|v| v.moved) {
            self.diag(
                "E_USE_AFTER_MOVE",
                span,
                format!("`{}` was moved on some path and cannot be used again", name),
                "borrow with `view`/`inout`, or move the value only once",
            );
        }
    }

    fn lend(&self, e: &Expr, lent: &mut Vec<(Vec<String>, Span)>) {
        if let Some(path) = place_path(e) {
            if !self.var(&path[0]).is_some_and(|v| {
                v.moved || v.fields.missing.iter().any(|p| overlaps(p, &path[1..]))
            }) {
                lent.push((path, e.span));
            }
        } else {
            for child in children(e) {
                self.lend(child, lent);
            }
        }
    }

    fn check_lent(&mut self, lent: &[(Vec<String>, Span)]) {
        for (path, span) in lent {
            self.check_moved(&path[0], span);
            self.check_fields(path, span, false);
        }
    }

    fn move_var(&mut self, name: &str, span: &Span) {
        let Some((i, j)) = self.find(name) else {
            return;
        };
        let ty = self.scopes[i][j].ty.as_ref();
        let is_noncopy_tp = ty.is_some_and(|t| self.has_noncopy_type_param(t));
        if !self.needs_drop(ty) && !is_noncopy_tp {
            return;
        }
        if let Some(access) = &self.scopes[i][j].match_access {
            access.moved.set(true);
        }
        self.check_access(&[name.to_owned()], true, *span);
        if self.self_name.as_deref() == Some(name) {
            self.diag(
                "E_UNSUPPORTED_DROP",
                span,
                format!("cannot move `{}` out of its own drop body", name),
                "pass `self` by `view` or `inout`",
            );
        } else if self.scopes[i][j].borrow {
            self.diag(
                "E_STACK_ESCAPE",
                span,
                format!("cannot move or store the borrowed value `{}`", name),
                "take the parameter as `own` to transfer it",
            );
        } else {
            if let (Some(transfer), Some(binding)) =
                (&mut self.transfer, &self.scopes[i][j].binding)
            {
                transfer.push(binding.clone());
            }
            self.scopes[i][j].live = false;
            self.scopes[i][j].moved = true;
        }
    }

    fn linear_in_array(&mut self, span: &Span) {
        self.diag(
            "E_RESOURCE_LEAK",
            span,
            "linear resources cannot be stored in an array".to_string(),
            "hold each resource in its own variable",
        );
    }

    fn is_borrow_call(&self, e: &Expr) -> bool {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return false;
        };
        callee == PLACE
            || self
                .table
                .sig(&self.crate_name, callee)
                .is_some_and(|s| s.projection != Ownership::Copy)
    }

    fn value(&mut self, e: &Expr, mode: Use) -> Val {
        if mode != Use::Base {
            if let Some(path) = place_path(e) {
                self.check_access(&path, false, e.span);
                self.check_fields(&path, &e.span, false);
            }
        }
        let mut val = self.value_inner(e, mode);
        if let ExprKind::Call { callee, .. } = &e.kind {
            if let Some(kind) = self.slice_loan(e) {
                if (val.loans.is_empty() || callee == "slice.from_array")
                    && self.contains_slice(val.ty.as_ref())
                {
                    self.origins(e, kind == Ownership::Inout, &mut val.loans);
                }
            }
        }
        if self.is_borrow_call(e) {
            return Val {
                from_drop: true,
                ..val
            };
        }
        if val.is_scalar() {
            return Val::of(val.ty);
        }
        if matches!(mode, Use::Read | Use::Base) && !is_place(e) && self.needs_drop(val.ty.as_ref())
        {
            self.diag(
                "E_DROP_TEMP",
                &e.span,
                format!("droppable temporary `{}` cannot be borrowed", e.to_source()),
                "bind the value with `let` first",
            );
        }
        if mode == Use::Discard && !is_place(e) {
            let ty = val.ty.clone();
            self.record_drop(ty.as_ref(), &e.span);
        }
        val
    }

    fn operand(&mut self, op: BinOp, e: &Expr) -> Val {
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && matches!(&e.kind, ExprKind::EnumVariant { enum_name, payload: None, .. }
                if self.table.info.decl(enum_name).is_none())
        {
            return self.value_inner(e, Use::Read);
        }
        self.value(e, Use::Read)
    }

    fn value_inner(&mut self, e: &Expr, mode: Use) -> Val {
        match &e.kind {
            ExprKind::Int(_) => Val::of(Some(Type::I64)),
            ExprKind::SpecInt(_) => Val::of(Some(Type::U64)),
            ExprKind::RefSubject(_) => Val::of(None),
            ExprKind::Float(_) => Val::of(Some(Type::F64)),
            ExprKind::Bool(_) | ExprKind::Quantifier { .. } => Val::of(Some(Type::Bool)),
            ExprKind::Str(_) | ExprKind::Unit => Val::of(None),
            ExprKind::NewResource { name, state } => Val::of(Some(Type::Resource {
                name: name.clone(),
                state: state.clone(),
            })),
            ExprKind::Var(n) => {
                self.check_moved(n, &e.span);
                let Some(v) = self.var(n) else {
                    return Val::of(self.table.consts.get(n).cloned());
                };
                let ty = v.ty.clone();
                let loans = if v.borrow && !self.contains_slice(ty.as_ref()) {
                    Loans::new()
                } else {
                    v.loans.clone()
                };
                let var_derived = v.derived || self.view_struct(ty.as_ref());
                if mode == Use::Move
                    && v.borrow
                    && !v.loans.is_empty()
                    && !self.move_only(ty.as_ref())
                    && matches!(
                        ty,
                        Some(
                            Type::Struct(_)
                                | Type::Enum(_)
                                | Type::Array(..)
                                | Type::Generic { .. }
                        )
                    )
                {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &e.span,
                        format!("cannot move scoped borrow `{n}`"),
                        "pass by view or inout",
                    );
                }
                let droppable = self.needs_drop(ty.as_ref());
                let moving = mode == Use::Move;
                if moving {
                    self.move_var(n, &e.span);
                }
                let borrowed_read = droppable && !moving;
                Val {
                    ty,
                    loans,
                    from_drop: var_derived || borrowed_read,
                    derived: var_derived,
                }
            }
            ExprKind::FieldAccess(..) => self.field_value(e, mode),
            ExprKind::Index(a, i) => {
                let av = self.value(a, Use::Base);
                let mut lent = Vec::new();
                if av.from_drop {
                    self.lend(a, &mut lent);
                }
                self.value(i, Use::Read);
                self.check_lent(&lent);
                let ty = match av.ty {
                    Some(Type::Slice(t))
                    | Some(Type::Array(t, _))
                    | Some(Type::NamedArray(t, _)) => Some(*t),
                    _ => None,
                };
                if mode == Use::Move && self.move_only(ty.as_ref()) {
                    self.diag(
                        "E_PARTIAL_MOVE",
                        &e.span,
                        format!(
                            "cannot move non-Copy generic element `{}` out of indexed container",
                            e.to_source()
                        ),
                        "borrow the element or add a `Copy` bound on the type parameter",
                    );
                }
                let derived =
                    av.from_drop && ty.as_ref().is_some_and(|t| self.contains_slice(Some(t)));
                Val {
                    loans: if self.contains_slice(ty.as_ref()) {
                        loans::project(av.loans, &["[]".into()])
                    } else {
                        Loans::new()
                    },
                    ty,
                    from_drop: av.from_drop,
                    derived,
                }
            }
            ExprKind::BinOp(_, _, _) => {
                let mut cur = e;
                let mut chain = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    chain.push((*op, r.as_ref()));
                    cur = l;
                }
                let mut lv = self.operand(chain.last().unwrap().0, cur);
                for (op, r) in chain.into_iter().rev() {
                    if matches!(op, BinOp::And | BinOp::Or) {
                        let before = self.scopes.clone();
                        self.value(r, Use::Read);
                        merge_scopes(&mut self.scopes, &before);
                    } else {
                        self.operand(op, r);
                    }
                    let ty = match op {
                        BinOp::Eq
                        | BinOp::Ne
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Gt
                        | BinOp::Ge
                        | BinOp::And
                        | BinOp::Or => Some(Type::Bool),
                        _ => lv.ty,
                    };
                    lv = Val::of(ty);
                }
                lv
            }
            ExprKind::UnOp(_, x) => {
                let v = self.value(x, Use::Read);
                Val::of(v.ty)
            }
            ExprKind::Cast(x, ty) => {
                self.value(x, Use::Read);
                Val::of(Some(ty.clone()))
            }
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                let infer_tuple = type_args.is_empty()
                    && name.rsplit("::").next().and_then(tuple_arity) == Some(fields.len());
                let mut args = type_args.clone();
                let mut from_drop = false;
                let mut loans = Loans::new();
                let decl = self.table.struct_decl(&self.crate_name, name);
                for (field, fe) in fields {
                    let view = decl.is_some_and(|d| d.view_fields.contains(field));
                    let v = self.value(fe, if view { Use::Read } else { Use::Move });
                    if !view {
                        self.no_escape(&v, &fe.span);
                    }
                    if view || self.contains_slice(v.ty.as_ref()) || !v.loans.is_empty() {
                        let mut held = v.loans;
                        if view {
                            self.origins(fe, false, &mut held);
                        }
                        loans::embed(&mut loans, std::slice::from_ref(field), held);
                    }
                    from_drop |= v.from_drop;
                    if infer_tuple {
                        args.push(v.ty.unwrap_or(Type::I64));
                    }
                }
                let ty = if args.is_empty() {
                    Type::Struct(name.clone())
                } else {
                    Type::Generic {
                        name: name.clone(),
                        args,
                    }
                };
                if self.needs_drop(Some(&ty)) && self.table.drop_may_free(&self.crate_name, &ty, 0)
                {
                    for (_, field) in fields {
                        if let ExprKind::Var(n) = &field.kind {
                            self.report.freed_vars.push(n.clone());
                        }
                    }
                }
                Val {
                    ty: Some(ty),
                    from_drop,
                    loans,
                    derived: decl.is_some_and(|d| !d.view_fields.is_empty()),
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
                ..
            } => {
                let mut out = Val::of(Some(if type_args.is_empty() {
                    Type::Enum(enum_name.clone())
                } else {
                    Type::Generic {
                        name: enum_name.clone(),
                        args: type_args.clone(),
                    }
                }));
                if let Some(p) = payload {
                    let v = self.value(p, Use::Move);
                    self.no_escape(&v, &p.span);
                    loans::embed(&mut out.loans, &[format!("?{variant}")], v.loans);
                }
                out
            }
            ExprKind::ArrayLit(es) => {
                let mut loans = Loans::new();
                let mut elem = None;
                for x in es {
                    let v = self.value(x, Use::Move);
                    self.no_escape(&v, &x.span);
                    loans::embed(&mut loans, &["[]".into()], v.loans);
                    elem = elem.or(v.ty);
                }
                let ty = elem.map(|t| Type::Array(Box::new(t), es.len()));
                if ty
                    .as_ref()
                    .is_some_and(|t| matches!(t, Type::Array(e, _) if e.is_linear()))
                {
                    self.linear_in_array(&e.span);
                }
                if let Some(t) = &ty {
                    self.check_supported(t, &e.span);
                }
                Val {
                    loans,
                    ..Val::of(ty)
                }
            }
            ExprKind::ArrayRepeat(x, n) => {
                let v = self.value(x, Use::Move);
                self.no_escape(&v, &x.span);
                if v.ty.as_ref().is_some_and(Type::is_linear) {
                    self.linear_in_array(&e.span);
                } else if *n != 1 && self.move_only(v.ty.as_ref()) {
                    self.diag(
                        "E_USE_AFTER_MOVE",
                        &e.span,
                        format!(
                            "cannot repeat non-Copy value `{}` {} times in array literal",
                            x.to_source(),
                            n
                        ),
                        "add a `Copy` bound on the element type or construct elements separately",
                    );
                }
                let ty = v.ty.map(|t| Type::Array(Box::new(t), *n));
                if let Some(t) = &ty {
                    self.check_supported(t, &e.span);
                }
                let mut out = Val::of(ty);
                loans::embed(&mut out.loans, &["[]".into()], v.loans);
                out
            }
            ExprKind::ArrayRepeatConst(x, _) => {
                let v = self.value(x, Use::Move);
                self.no_escape(&v, &x.span);
                if v.ty.as_ref().is_some_and(Type::is_linear) {
                    self.linear_in_array(&e.span);
                } else if self.move_only(v.ty.as_ref()) {
                    self.diag(
                        "E_USE_AFTER_MOVE",
                        &e.span,
                        format!(
                            "cannot repeat non-Copy value `{}` in constant-length array literal",
                            x.to_source()
                        ),
                        "add a `Copy` bound on the element type or construct elements separately",
                    );
                }
                let ty = v.ty.map(|t| Type::Array(Box::new(t), 1));
                if let Some(t) = &ty {
                    self.check_supported(t, &e.span);
                }
                let mut out = Val::of(ty);
                loans::embed(&mut out.loans, &["[]".into()], v.loans);
                out
            }
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => self.call(e, callee, type_args, args),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                self.value(cond, Use::Read);
                let mut result = Val::default();
                self.yielding_if(then_body, else_body, &HirPath::default(), &mut result);
                result
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                self.match_common(scrutinee, arms, true, &HirPath::default())
                    .1
            }
            ExprKind::Try(x) => self.value(x, mode),
            ExprKind::Closure(_) | ExprKind::MethodCall { .. } => Val::of(None),
        }
    }

    fn independent_copy(&self, sig: &Sig, p: &Param, ty: &Type) -> bool {
        p.ownership == Ownership::Copy
            && sig.projection == Ownership::Copy
            && (matches!(ty, Type::Array(..) | Type::NamedArray(..))
                || matches!(ty, Type::Struct(n) | Type::Enum(n) | Type::Generic { name: n, .. }
                    if self.table.struct_decl(&self.crate_name, n).is_some()
                        || self.table.enum_decl(&self.crate_name, n).is_some()))
            && !self.move_only(Some(ty))
            && !self.table.contains_slice_or_tp(&self.crate_name, ty, 0)
    }

    fn call(&mut self, e: &Expr, callee: &str, type_args: &[Type], args: &[Expr]) -> Val {
        let table = self.table;
        let sig = table.sig(&self.crate_name, callee);
        let Some(sig) = sig else {
            return self.intrinsic(callee, type_args, args);
        };
        let iface_subst: Option<HashMap<String, Type>> =
            if callee.starts_with("__iface::") && !type_args.is_empty() {
                let mut m = HashMap::new();
                m.insert("Self".to_string(), type_args[0].clone());
                if let Some(tps) = table.iface_tps.get(callee) {
                    for (tp, ta) in tps.iter().zip(type_args.iter().skip(1)) {
                        m.insert(tp.clone(), ta.clone());
                    }
                }
                Some(m)
            } else {
                None
            };
        let sinks: Vec<_> = sig
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (p.ownership != Ownership::View
                    && (self.contains_slice(Some(&p.ty)) && !matches!(p.ty, Type::Slice(_))
                        || self
                            .table
                            .contains_slice_of_slice(&self.crate_name, &p.ty, 0)))
                .then_some(i)
            })
            .collect();
        let mut mutable_aggregate = false;
        let mut places: Vec<(Vec<String>, bool, Span)> = Vec::new();
        let mut any_from_drop = false;
        let mut any_derived = false;
        let mut borrowed_input = false;
        let mut loans = Loans::new();
        let sources = table.slice_sources(sig);
        let mut lent = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let Some(p) = sig.params.get(i) else {
                self.value(arg, Use::Read);
                continue;
            };
            let eff_param_ty = match &iface_subst {
                Some(s) => subst_ty_own(&p.ty, s),
                None => p.ty.clone(),
            };
            let arg_is_noncopy_tp = match &arg.kind {
                ExprKind::Var(n) => self
                    .var(n)
                    .and_then(|v| v.ty.as_ref())
                    .is_some_and(|t| self.has_noncopy_type_param(t)),
                ExprKind::Index(base, _) => {
                    if let ExprKind::Var(n) = &base.kind {
                        match self.var(n).and_then(|v| v.ty.as_ref()) {
                            Some(
                                Type::Slice(el) | Type::Array(el, _) | Type::NamedArray(el, _),
                            ) => self.has_noncopy_type_param(el),
                            _ => false,
                        }
                    } else {
                        false
                    }
                }
                _ => false,
            };
            let move_only = self.move_only(Some(&eff_param_ty)) || arg_is_noncopy_tp;
            let linear_self = self.self_name.clone().is_some_and(|s| {
                matches!(&arg.kind, ExprKind::Var(n) if *n == s)
                    && matches!(&eff_param_ty, Type::Struct(t) if table.has_linear_field(&self.crate_name, t))
            });
            if linear_self {
                self.diag(
                    "E_UNSUPPORTED_DROP",
                    &arg.span,
                    "cannot pass `self` with linear fields to a function from its drop body"
                        .to_string(),
                    "close the linear fields directly in the drop body",
                );
            }
            let mode = match p.ownership {
                Ownership::Inout | Ownership::View => Use::Read,
                Ownership::Own | Ownership::Copy if move_only => Use::Move,
                Ownership::Own | Ownership::Copy => Use::Read,
            };
            let temporary =
                p.ownership == Ownership::View && !is_place(arg) && !self.is_borrow_call(arg);
            let returned = sources.is_none_or(|inputs| inputs.iter().any(|src| src.param == i));
            let mut v = self.value(arg, if temporary { Use::Move } else { mode });
            if temporary && self.needs_drop(v.ty.as_ref()) {
                self.record_drop(v.ty.as_ref(), &arg.span);
                v.from_drop = true;
                if sig.projection != Ownership::Copy || self.contains_slice(Some(sig.ret_ty)) {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &arg.span,
                        format!(
                            "a borrow returned by `{callee}` could outlive its temporary argument"
                        ),
                        "bind the owner before borrowing it",
                    );
                }
            }
            if sinks.iter().any(|sink| *sink != i) && self.contains_slice(v.ty.as_ref()) {
                self.retain_sources(arg);
            }
            let scoped = mode != Use::Move
                && place_path(arg).is_some_and(|path| {
                    self.var(&path[0])
                        .is_some_and(|v| v.borrow && !v.loans.is_empty())
                })
                && matches!(
                    v.ty,
                    Some(Type::Struct(_) | Type::Enum(_) | Type::Generic { .. } | Type::Array(..))
                );
            if matches!(p.ownership, Ownership::Copy | Ownership::Own)
                && (scoped || v.derived || self.view_struct(v.ty.as_ref()))
                && (p.ownership == Ownership::Own || !matches!(eff_param_ty, Type::Slice(_)))
            {
                self.diag(
                    "E_STACK_ESCAPE",
                    &arg.span,
                    format!("cannot transfer a scoped borrow to `{callee}`"),
                    "use a view parameter",
                );
            }
            if mode == Use::Read
                && matches!(p.ownership, Ownership::Own | Ownership::Copy)
                && is_place(arg)
                && self.needs_drop(v.ty.as_ref())
            {
                self.value(arg, Use::Move);
            }
            self.check_lent(&lent);
            if let Some(inputs) = sources.filter(|_| returned) {
                borrowed_input |= matches!(p.ownership, Ownership::View | Ownership::Inout);
                for src in inputs.iter().filter(|src| src.param == i) {
                    let mut held = loans::project(v.loans.clone(), &src.projection);
                    if (held.is_empty() && (!src.forwarded || p.ownership == Ownership::Inout))
                        || matches!(eff_param_ty, Type::Array(..) | Type::NamedArray(..))
                    {
                        self.origins(arg, p.ownership == Ownership::Inout, &mut held);
                    }
                    loans::embed(&mut loans, &src.holder, held);
                }
            }
            if self.independent_copy(sig, p, &eff_param_ty)
                && !move_only
                && !v.derived
                && !self.move_only(v.ty.as_ref())
                && !self.is_borrow_call(place_base(arg))
            {
                continue;
            }
            if mode == Use::Read {
                any_from_drop |= v.from_drop;
            }
            any_derived |= v.derived;
            match p.ownership {
                Ownership::Inout => self.check_inout_arg(arg),
                Ownership::View => {}
                Ownership::Own | Ownership::Copy => {
                    mutable_aggregate |= matches!(
                        eff_param_ty,
                        Type::Struct(_) | Type::Generic { .. } | Type::TypeParam(_)
                    ) && !table.info.is_move_only(&eff_param_ty);
                    if matches!(eff_param_ty, Type::Struct(_) | Type::Generic { .. }) && !move_only
                    {
                        if let Some(root) = place_path(arg).and_then(|p| p.first().cloned()) {
                            if self.var(&root).is_some_and(|v| v.inout)
                                && self.contains_slice(Some(&eff_param_ty))
                            {
                                self.diag(
                                    "E_STACK_ESCAPE",
                                    &arg.span,
                                    format!("cannot pass the slice-holding `inout` value `{}` to a mutable parameter", root),
                                    "pass it as `view` or `inout`",
                                );
                            }
                        }
                    }
                }
            }
            let scalar = eff_param_ty.is_numeric() || eff_param_ty == Type::Bool;
            let mut_tp =
                p.ownership != Ownership::View && matches!(eff_param_ty, Type::TypeParam(_));
            let mutates = p.ownership == Ownership::Inout || mode == Use::Move || mut_tp;
            if !scalar
                && !matches!(p.ownership, Ownership::Inout | Ownership::View)
                && !self.independent_copy(sig, p, &eff_param_ty)
            {
                self.check_write(arg);
            }
            if mode == Use::Read && (v.derived || is_place(arg)) && (mutates || !scalar) {
                self.lend(arg, &mut lent);
            }
            if mutates || !scalar {
                if let Some(path) = place_path(arg) {
                    places.push((path, mutates, arg.span));
                } else if !v.loans.is_empty() {
                    for loan in &v.loans {
                        if let Some(owner) = self.scopes.iter().flatten().nth(loan.root) {
                            let mut path = vec![owner.name.clone()];
                            path.extend_from_slice(&loan.fields);
                            places.push((path, false, arg.span));
                        }
                    }
                } else {
                    let mut names = Vec::new();
                    roots(arg, &mut names);
                    for n in names {
                        places.push((vec![n.to_string()], false, arg.span));
                    }
                }
            }
        }
        for i in 0..places.len() {
            for j in 0..i {
                if (places[i].1 || places[j].1) && overlaps(&places[i].0, &places[j].0) {
                    let span = places[i].2;
                    let msg = format!(
                        "`{}` is mutably aliased by two arguments of `{}`",
                        places[i].0.join("."),
                        callee
                    );
                    self.diag(
                        "E_ALIAS_CONFLICT",
                        &span,
                        msg,
                        "pass disjoint places or copy first",
                    );
                }
            }
        }
        if mutable_aggregate && any_derived {
            self.diag(
                "E_STACK_ESCAPE",
                &e.span,
                format!(
                    "`{}` could store a borrow of droppable memory into a mutable argument",
                    callee
                ),
                "pass the other parameters as `view`",
            );
        }
        let ret = match &iface_subst {
            Some(s) => subst_ty_own(sig.ret_ty, s),
            None => sig.ret_ty.clone(),
        };
        let derived = match &ret {
            Type::Slice(_) => (any_from_drop || borrowed_input) && !self.incoming_slice(e),
            _ => {
                (any_from_drop && !matches!(ret, Type::Unit) && self.contains_slice(Some(&ret)))
                    || self.view_struct(Some(&ret))
            }
        };
        Val {
            ty: Some(ret),
            loans,
            from_drop: derived,
            derived,
        }
    }

    fn check_inout_arg(&mut self, arg: &Expr) {
        if self.is_borrow_call(arg) {
            if self.projected(arg) == Some(Ownership::View) {
                self.diag(
                    "E_STACK_ESCAPE",
                    &arg.span,
                    "cannot pass a view projection as inout".into(),
                    "use an inout projection",
                );
            }
            return;
        }
        let Some(path) = place_path(arg) else {
            self.diag(
                "E_TYPE_MISMATCH",
                &arg.span,
                format!(
                    "`inout` argument `{}` must be a mutable place",
                    arg.to_source()
                ),
                "pass a variable, field or element",
            );
            return;
        };
        self.check_mutation(&path, arg.span);
        let root = &path[0];
        match self.var(root) {
            None => self.diag(
                "E_TYPE_MISMATCH",
                &arg.span,
                format!("`inout` argument `{}` is not a mutable variable", root),
                "copy the constant into a local first",
            ),
            Some(v) if v.view => self.diag(
                "E_VIEW_MUTATE",
                &arg.span,
                format!("cannot pass `view` borrow `{}` as `inout`", root),
                "take the parameter as `inout`",
            ),
            Some(_) => {}
        }
    }

    fn intrinsic(&mut self, callee: &str, type_args: &[Type], args: &[Expr]) -> Val {
        let consumes = matches!(callee, "fs.close" | "net.close");
        let typed = type_args.first().cloned();
        let mut vals = Vec::with_capacity(args.len());
        let mut lent = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if callee == "thread.spawn" && i == 0 {
                continue;
            }
            if (i + 1 == args.len() && word_ast::writes_output_slice(callee))
                || i == 0
                    && matches!(
                        callee,
                        "mem.free"
                            | "mem.realloc"
                            | "mem.put"
                            | "mem.take"
                            | "mem.store_i64"
                            | "mem.store_u64"
                            | "mem.store_u8"
                            | "mem.move_bytes"
                            | "slice.set"
                            | "slice.store_u8"
                            | "slice.store_i64"
                            | "fs.close"
                            | "net.close"
                    )
            {
                self.check_write(a);
                if let Some(v) = place_path(a).and_then(|p| self.var(&p[0])) {
                    if v.view
                        || !v.loans.is_empty()
                            && matches!(
                                callee,
                                "mem.free" | "mem.realloc" | "fs.close" | "net.close"
                            )
                    {
                        self.diag(
                            "E_VIEW_MUTATE",
                            &a.span,
                            format!(
                                "cannot release or mutate `{}` through `{callee}`",
                                a.to_source()
                            ),
                            "use the owner after the loan ends",
                        );
                    }
                }
            }
            let stored = (callee == "mem.put" || callee == "slice.set") && i == 2
                || callee == "thread.spawn"
                || callee == "thread.join";
            let v = self.value(a, if stored { Use::Move } else { Use::Read });
            self.check_lent(&lent);
            if v.derived && !stored {
                self.lend(a, &mut lent);
            }
            if stored {
                self.stored(a, &v, &a.span);
            }
            if consumes
                && matches!(a.kind, ExprKind::FieldAccess(..))
                && self.move_only(v.ty.as_ref())
            {
                self.diag(
                    "E_PARTIAL_MOVE",
                    &a.span,
                    format!(
                        "cannot close the field `{}` outside its owner's drop body",
                        a.to_source()
                    ),
                    "close it inside `drop`",
                );
            }
            vals.push(v);
        }
        let first_elem = match vals.first().and_then(|v| v.ty.clone()) {
            Some(Type::Slice(t)) => Some(*t),
            _ => None,
        };
        if callee == "slice.get" && self.move_only(first_elem.as_ref()) {
            let span = args.first().map_or(Span::new(0, 0), |a| a.span);
            self.diag(
                "E_PARTIAL_MOVE",
                &span,
                "cannot move non-Copy element out of slice with `slice.get`".to_string(),
                "add a `Copy` bound on the element type or borrow the slice",
            );
        }
        let ty = match callee {
            "slice.from_buf" | "slice.from_str" => Some(Type::Slice(Box::new(Type::U8))),
            "slice.from_array" => match vals.first().and_then(|v| v.ty.as_ref()) {
                Some(Type::Array(el, _) | Type::NamedArray(el, _)) => Some(Type::Slice(el.clone())),
                _ => Some(Type::Slice(Box::new(Type::U8))),
            },
            "slice.sub" | "slice.subslice" => vals.first().and_then(|v| v.ty.clone()),
            "slice.get" => first_elem,
            "slice.len" | "slice.load_i64" => Some(Type::I64),
            "slice.load_u8" => Some(Type::U8),
            "mem.slice" => typed.map(|t| Type::Slice(Box::new(t))),
            "mem.take" | "mem.copy" | "mem.place" => typed,
            "thread.spawn" => Some(Type::Resource {
                name: "Thread".to_string(),
                state: "Running".to_string(),
            }),
            "bits_i64_to_u64" => Some(Type::U64),
            "math.sqrt_f64" => Some(Type::F64),
            "bits.popcount" | "bits.clz" | "bits.ctz" => Some(Type::I64),
            "bits_u64_to_i64" | "fmt.float_byte" | "thread.join" | "thread.wait" => Some(Type::I64),
            "os.env" => Some(Type::Slice(Box::new(Type::U8))),
            "mem.alloc" | "mem.realloc" | "mem.size_of" => Some(Type::I64),
            _ => None,
        };
        let constructs = matches!(
            callee,
            "slice.from_buf"
                | "slice.from_array"
                | "slice.from_str"
                | "slice.sub"
                | "slice.subslice"
                | "mem.slice"
        );
        let from_drop = vals.iter().any(|v| v.from_drop);
        let derived = from_drop
            && (constructs
                || (callee == "slice.get"
                    && ty.as_ref().is_some_and(|t| self.contains_slice(Some(t)))));
        let mut loans = Loans::new();
        if let Some(first) = vals.into_iter().next() {
            match callee {
                "slice.sub" | "slice.subslice" => loans = first.loans,
                "slice.get" if self.contains_slice(ty.as_ref()) => {
                    loans = loans::project(first.loans, &["[]".into()]);
                }
                "slice.from_array" => loans = first.loans,
                _ => {}
            }
        }
        Val {
            ty,
            loans,
            from_drop,
            derived,
        }
    }

    fn check_inout_position(&mut self, e: &Expr, forbid_all: bool) {
        let mut calls: Vec<(String, &Expr)> = Vec::new();
        self.collect_inout_calls(e, &mut calls);
        for (root, call) in calls {
            let mut total = Vec::new();
            roots(e, &mut total);
            let mut inside = Vec::new();
            roots(call, &mut inside);
            let count = |v: &[&str]| v.iter().filter(|n| **n == root).count();
            if forbid_all || count(&total) > count(&inside) {
                self.diag(
                    "E_ALIAS_CONFLICT",
                    &call.span,
                    format!("`inout {}` mutates a variable that this expression or loop condition also relies on", root),
                    "bind the call result with `let` in its own statement",
                );
            }
        }
    }

    fn collect_inout_calls<'e>(&self, e: &'e Expr, out: &mut Vec<(String, &'e Expr)>) {
        self.collect_mutations(e, e, out);
    }

    fn collect_mutations<'e>(
        &self,
        e: &'e Expr,
        consumer: &'e Expr,
        out: &mut Vec<(String, &'e Expr)>,
    ) {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if let Some(sig) = self.table.sig(&self.crate_name, callee) {
                for (i, a) in args.iter().enumerate() {
                    if sig
                        .params
                        .get(i)
                        .is_some_and(|p| p.ownership == Ownership::Inout)
                    {
                        if let Some(root) = place_path(a).and_then(|p| p.first().cloned()) {
                            out.push((root, consumer));
                        } else if self.projected(a) == Some(Ownership::Inout) {
                            self.collect_mutations(a, consumer, out);
                            continue;
                        }
                    }
                    self.collect_inout_calls(a, out);
                }
                return;
            }
        }
        for c in children(e) {
            self.collect_inout_calls(c, out);
        }
    }

    fn block(&mut self, stmts: &[Stmt], parent: &HirPath) -> bool {
        self.scopes.push(Vec::new());
        let diverged = self.stmts(stmts, parent);
        if let Some(last) = stmts.last().filter(|_| !diverged) {
            self.exit(
                self.index.at(&parent.child(stmts.len() - 1)),
                ExitKind::Scope,
                self.scopes.len() - 1,
                last.span,
            );
        }
        self.scopes.pop();
        diverged
    }

    fn join(&mut self, survivors: Vec<Scopes>) -> bool {
        let mut it = survivors.into_iter();
        let Some(mut first) = it.next() else {
            return true;
        };
        for other in it {
            merge_scopes(&mut first, &other);
        }
        self.scopes = first;
        false
    }

    fn yielding_body(&mut self, body: &[Stmt], parent: &HirPath, result: &mut Val) -> bool {
        let Some((last, prefix)) = body.split_last() else {
            return false;
        };
        let path = parent.child(prefix.len());
        if self.sequence(body, prefix.len(), parent, None) {
            return true;
        }
        match &last.kind {
            StmtKind::Expr(e) if self.table.proofs.contains(&self.crate_name, e) => false,
            StmtKind::Expr(e) if !diverges(e) => {
                self.check_inout_position(e, false);
                self.transfer = Some(Vec::new());
                let mut v = self.value(e, Use::Move);
                self.no_escape(&v, &e.span);
                self.check_loan_scope(&mut v.loans, self.scopes.len() - 1, e.span);
                result.derived |= v.derived;
                result.from_drop |= v.from_drop;
                result.loans.extend(v.loans);
                if result.ty.is_none() {
                    result.ty = v.ty;
                }
                false
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } if !else_body.is_empty() => {
                self.check_inout_position(cond, false);
                self.value(cond, Use::Read);
                self.yielding_if(then_body, else_body, &path, result)
            }
            _ => self.stmt(last, &path),
        }
    }

    fn yielding_if(
        &mut self,
        then_body: &[Stmt],
        else_body: &[Stmt],
        path: &HirPath,
        result: &mut Val,
    ) -> bool {
        let before = self.scopes.clone();
        let mut survivors = Vec::new();
        for (i, branch) in [then_body, else_body].into_iter().enumerate() {
            let branch_path = path.child(i);
            self.scopes = before.clone();
            self.scopes.push(Vec::new());
            let diverged = self.yielding_body(branch, &branch_path, result);
            if let Some(tail) = branch.last().filter(|_| !diverged) {
                self.exit(
                    self.index.at(&branch_path.child(branch.len() - 1)),
                    ExitKind::Scope,
                    before.len(),
                    tail.span,
                );
            }
            self.scopes.pop();
            if !diverged {
                survivors.push(self.scopes.clone());
            }
        }
        self.scopes = before;
        self.join(survivors)
    }

    fn match_common(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        bind_value: bool,
        parent: &HirPath,
    ) -> (bool, Val) {
        self.check_inout_position(scrutinee, false);
        let inout = arms.iter().any(|a| a.inout);
        if inout {
            self.check_inout_arg(scrutinee);
            if self.projection {
                self.diag(
                    "E_VIEW_MUTATE",
                    &scrutinee.span,
                    "a projection cannot match a mutable alias".into(),
                    "use a shared match",
                );
            }
            if arms.iter().any(|a| !a.inout) || !is_place(scrutinee) {
                self.diag(
                    "E_TYPE_MISMATCH",
                    &scrutinee.span,
                    "match inout needs one mutable place and consistent arms".into(),
                    "use a mutable variable",
                );
            }
        }
        let on_self = matches!(&scrutinee.kind, ExprKind::Var(n) if self.self_name.as_deref() == Some(n.as_str()));
        let peek = self.value(
            scrutinee,
            if is_place(scrutinee) {
                Use::Read
            } else {
                Use::Move
            },
        );
        let droppable = self.needs_drop(peek.ty.as_ref());
        let (enum_decl, enum_subst) = match peek.ty.as_ref() {
            Some(Type::Enum(n)) => (self.table.enum_decl(&self.crate_name, n), HashMap::new()),
            Some(Type::Generic { name, args }) => {
                let d = self.table.enum_decl(&self.crate_name, name);
                let map = d
                    .map(|decl| {
                        decl.type_params
                            .iter()
                            .cloned()
                            .zip(args.iter().cloned())
                            .collect()
                    })
                    .unwrap_or_default();
                (d, map)
            }
            _ => (None, HashMap::new()),
        };
        let payload_type = |arm: &MatchArm| {
            let variant = arm.pattern.as_ref().and_then(|p| match &p.kind {
                ExprKind::EnumVariant { variant, .. } => Some(variant.clone()),
                _ => None,
            });
            enum_decl.and_then(|d| {
                d.variants
                    .iter()
                    .find(|v| Some(&v.name) == variant.as_ref())
                    .and_then(|v| v.payload.as_ref())
                    .map(|p| {
                        if enum_subst.is_empty() {
                            p.clone()
                        } else {
                            subst_ty_own(p, &enum_subst)
                        }
                    })
            })
        };
        let custom_drop = matches!(
            peek.ty.as_ref(),
            Some(Type::Enum(n) | Type::Generic { name: n, .. }) if self.table.info.decl(n).is_some()
        );
        let inspect = (is_place(scrutinee) || self.is_borrow_call(scrutinee))
            && enum_decl.is_some()
            && arms.iter().all(|arm| {
                arm.binding.is_none()
                    || (!custom_drop && !self.move_only(payload_type(arm).as_ref()))
            });
        let match_view = self.move_only(peek.ty.as_ref())
            && !custom_drop
            && place_path(scrutinee).is_some_and(|p| self.var(&p[0]).is_some_and(|v| v.view))
            && enum_decl.is_some_and(|d| {
                d.variants
                    .iter()
                    .all(|v| !v.payload.as_ref().is_some_and(Type::is_linear))
            });
        let borrowed_payload = inout || on_self || match_view || custom_drop;
        if !inout && !on_self && !match_view && !inspect && droppable {
            if self.is_borrow_call(scrutinee) {
                self.diag(
                    "E_STACK_ESCAPE",
                    &scrutinee.span,
                    "cannot move out of a borrowed projection".to_string(),
                    "take the value as `own`",
                );
            }
            if custom_drop {
                self.diag(
                    "E_UNSUPPORTED_DROP",
                    &scrutinee.span,
                    "cannot destructure an enum that declares its own `drop`".to_string(),
                    "wrap the resource in a payload struct with its own `drop`",
                );
            }
        }
        let owned_place = !inspect
            && !inout
            && !on_self
            && !match_view
            && is_place(scrutinee)
            && self.move_only(peek.ty.as_ref());
        let match_access = (owned_place
            && droppable
            && !self.projection
            && !custom_drop
            && place_path(scrutinee).is_some_and(|path| {
                self.var(&path[0]).is_some_and(|v| v.inout)
                    && !self.readonly_field(&path[0], &path[1..])
            }))
        .then(|| Rc::new(PayloadAccess::default()));
        let first_diag = self.report.diags.len();
        let before = self.scopes.clone();
        let mut survivors = Vec::new();
        let mut result = Val::default();
        for (i, arm) in arms.iter().enumerate() {
            let arm_path = parent.child(i);
            self.scopes = before.clone();
            if owned_place && arm.pattern.is_some() {
                match &scrutinee.kind {
                    ExprKind::Var(n)
                        if droppable
                            || arm.binding.is_some()
                                && !peek.ty.as_ref().is_some_and(Type::is_linear) =>
                    {
                        self.move_var(n, &scrutinee.span)
                    }
                    ExprKind::FieldAccess(..) => self.move_field(scrutinee, peek.ty.as_ref()),
                    ExprKind::Index(..) => self.invalid_field_move(scrutinee),
                    _ => {}
                }
            }
            self.scopes.push(Vec::new());
            let payload = payload_type(arm);
            if let Some(b) = &arm.binding {
                let own = if inout {
                    Ownership::Inout
                } else if borrowed_payload {
                    Ownership::View
                } else {
                    Ownership::Copy
                };
                let derived = (peek.derived || borrowed_payload || (peek.from_drop && !droppable))
                    && payload
                        .as_ref()
                        .is_some_and(|t| self.contains_slice(Some(t)));
                self.check_unpack(b, payload.as_ref(), &scrutinee.span);
                let mut loans = if self.contains_slice(payload.as_ref()) {
                    if let Some(ExprKind::EnumVariant { variant, .. }) =
                        arm.pattern.as_ref().map(|p| &p.kind)
                    {
                        loans::project(peek.loans.clone(), &[format!("?{variant}")])
                    } else {
                        peek.loans.clone()
                    }
                } else {
                    Loans::new()
                };
                if inout || match_view || derived && loans.is_empty() {
                    self.origins(scrutinee, inout, &mut loans);
                }
                self.declare(self.index.at(&arm_path), b, payload, own, false, derived);
                self.attach_loans(loans, false);
                let payload = self.scopes.last_mut().unwrap().last_mut().unwrap();
                payload.match_access = match_access.clone();
                payload.lifetime.implicit = inout;
            } else if droppable && !borrowed_payload && !inspect {
                if arm.pattern.is_none() && !owned_place {
                    let all: Vec<Type> = enum_decl
                        .map(|d| {
                            d.variants
                                .iter()
                                .filter_map(|v| v.payload.as_ref())
                                .map(|p| {
                                    if enum_subst.is_empty() {
                                        p.clone()
                                    } else {
                                        subst_ty_own(p, &enum_subst)
                                    }
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    for t in all {
                        self.record_drop(Some(&t), &scrutinee.span);
                    }
                } else {
                    self.record_drop(payload.as_ref(), &scrutinee.span);
                }
            }
            let diverged = if bind_value {
                self.yielding_body(&arm.body, &arm_path, &mut result)
            } else {
                self.stmts(&arm.body, &arm_path)
            };
            if !diverged {
                self.exit(
                    self.index.at(&arm_path),
                    ExitKind::Arm,
                    self.scopes.len() - 1,
                    scrutinee.span,
                );
            }
            self.scopes.pop();
            if !diverged {
                survivors.push(self.scopes.clone());
            }
        }
        if match_access.is_some_and(|a| a.written.get() && !a.moved.get()) {
            for diag in &mut self.report.diags[first_diag..] {
                if diag.span == scrutinee.span
                    && matches!(diag.code, "E_STACK_ESCAPE" | "E_PARTIAL_MOVE")
                {
                    diag.hint = format!(
                        "use `match inout {}` to mutate the payload",
                        scrutinee.to_source()
                    );
                }
            }
        }
        let bool_exhaustive = peek.ty == Some(Type::Bool)
            && arms.iter().any(|a| {
                matches!(
                    a.pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::Bool(true))
                )
            })
            && arms.iter().any(|a| {
                matches!(
                    a.pattern.as_ref().map(|p| &p.kind),
                    Some(ExprKind::Bool(false))
                )
            });
        let exhaustive = arms.iter().any(|a| a.pattern.is_none())
            || bool_exhaustive
            || enum_decl.is_some_and(|d| {
                d.variants.iter().all(|v| {
                    arms.iter().any(|a| {
                        matches!(a.pattern.as_ref().map(|p| &p.kind),
                            Some(ExprKind::EnumVariant { variant, .. }) if *variant == v.name)
                    })
                })
            });
        if !exhaustive {
            survivors.push(before.clone());
        }
        self.scopes = before;
        let diverged = self.join(survivors);
        (diverged, result)
    }

    fn while_stmt(
        &mut self,
        stmt: &Stmt,
        path: &HirPath,
        prefix: &[Stmt],
        cond: &Expr,
        body: &[Stmt],
    ) -> bool {
        let depth = self.scopes.len();
        let mut header = self.scopes.clone();
        let drops = self.report.drop_sites.len();
        let freed = self.report.freed_vars.len();
        loop {
            self.loops.push(LoopCtx {
                depth,
                breaks: Vec::new(),
                continues: Vec::new(),
            });
            self.scopes.push(Vec::new());
            let prefix_exits = self.sequence(prefix, prefix.len(), &path.child(0), Some(cond));
            if !prefix_exits {
                self.check_inout_position(cond, true);
                self.value(cond, Use::Read);
                self.exit(self.index.at(path), ExitKind::Test, depth, stmt.span);
            }
            self.scopes.pop();
            let exit = self.scopes.clone();
            let diverged = prefix_exits || self.block(body, &path.child(1));
            let mut ctx = self.loops.pop().unwrap();
            let after = std::mem::replace(&mut self.scopes, exit);
            if !diverged {
                ctx.continues.push(after);
            }
            let mut changed = false;
            for after in ctx.continues {
                self.check_loop_moves(&header, &after, &stmt.span);
                for (before, back) in header.iter_mut().flatten().zip(after.iter().flatten()) {
                    changed |= before.merge_loans(back);
                    changed |= before.fields.merge(&back.fields, before.live, back.live);
                    if (before.binding.is_some() || before.inout) && !before.live && back.live {
                        before.live = true;
                        changed = true;
                    }
                    let held = &mut before.lifetime.retained;
                    let prior = held.len();
                    held.extend(back.lifetime.retained.iter().cloned());
                    changed |= held.len() != prior;
                    if back.derived && !before.derived {
                        before.derived = true;
                        changed = true;
                    }
                    if before.incoming_slice && !back.incoming_slice {
                        before.incoming_slice = false;
                        changed = true;
                    }
                }
            }
            if changed {
                self.report.drop_sites.truncate(drops);
                self.report.freed_vars.truncate(freed);
                self.scopes = header.clone();
                continue;
            }
            if prefix_exits {
                return self.join(ctx.breaks);
            }
            for b in ctx.breaks {
                self.check_loop_moves(&header, &b, &stmt.span);
                merge_scopes(&mut self.scopes, &b);
            }
            return false;
        }
    }

    fn check_loop_moves(&mut self, pre: &Scopes, post: &Scopes, span: &Span) {
        let mut moved = Vec::new();
        for (a, b) in pre.iter().zip(post) {
            for (x, y) in a.iter().zip(b) {
                if y.moved && !x.moved {
                    moved.push(x.name.clone());
                }
            }
        }
        for name in moved {
            self.diag(
                "E_USE_AFTER_MOVE",
                span,
                format!("outer value `{}` is moved inside a loop", name),
                "move it outside the loop or borrow it",
            );
        }
    }

    fn binding_type(&self, ty: &Type) -> Type {
        let mut result = ty.clone();
        if let Some(excluded) = self.excluded_instance {
            let mut current = &mut result;
            loop {
                if current == excluded {
                    *current = Type::Bool;
                    break;
                }
                match current {
                    Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => {
                        current = elem
                    }
                    _ => break,
                }
            }
        }
        result
    }

    fn stmts(&mut self, stmts: &[Stmt], parent: &HirPath) -> bool {
        self.sequence(stmts, stmts.len(), parent, None)
    }

    fn stmt(&mut self, s: &Stmt, path: &HirPath) -> bool {
        match &s.kind {
            StmtKind::GhostLet { .. } => false,
            StmtKind::Expr(e) if self.table.proofs.contains(&self.crate_name, e) => false,
            StmtKind::Let {
                name,
                ownership,
                ty,
                value,
                ..
            } => {
                self.check_inout_position(value, false);
                let ty = self.binding_type(ty);
                let projection = self.projected(value);
                if self.projection
                    && (*ownership == Ownership::Inout || projection == Some(Ownership::Inout))
                {
                    self.diag(
                        "E_VIEW_MUTATE",
                        &s.span,
                        "a projection cannot retain a writable alias".into(),
                        "return the projection directly",
                    );
                }
                let mut own = if *ownership == Ownership::Copy {
                    projection.unwrap_or(*ownership)
                } else {
                    *ownership
                };
                let borrowing = matches!(own, Ownership::View | Ownership::Inout);
                if own == Ownership::Inout && self.slice_loan(value) != Some(Ownership::Inout) {
                    self.check_inout_arg(value);
                }
                if borrowing
                    && !is_place(value)
                    && projection.is_none()
                    && self.slice_loan(value).is_none()
                    && !matches!(value.kind, ExprKind::Call {ref callee,..} if callee.starts_with("slice."))
                {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &s.span,
                        format!("cannot borrow temporary into `{name}`"),
                        "borrow a local variable",
                    );
                }
                let take = match &value.kind {
                    ExprKind::Var(source) if own == Ownership::Own => {
                        self.find(source).filter(|&(i, j)| {
                            let v = &self.scopes[i][j];
                            i == 0
                                && v.inout
                                && self.move_only(v.ty.as_ref())
                                && !self.contains_slice(v.ty.as_ref())
                        })
                    }
                    _ => None,
                };
                let mut v = if let Some((i, j)) = take {
                    let v = self.value(value, Use::Read);
                    self.check_write(value);
                    let source = &mut self.scopes[i][j];
                    source.live = false;
                    source.moved = true;
                    v
                } else if let (Some(last), ExprKind::FieldAccess(base, _)) =
                    (self.index.projection(path), &value.kind)
                {
                    let ExprKind::Var(temp) = &base.kind else {
                        unreachable!()
                    };
                    let mut projected = self.value(value, Use::Read);
                    if let Some((i, j)) = self.find(temp) {
                        let tuple = &mut self.scopes[i][j];
                        if !tuple.borrow {
                            projected.derived = tuple.derived && !projected.is_scalar();
                            if last {
                                tuple.live = false;
                                tuple.moved = true;
                            }
                        } else if own != Ownership::Inout && self.move_only(projected.ty.as_ref()) {
                            own = Ownership::View;
                            projected.derived = false;
                        }
                    }
                    projected
                } else {
                    self.value(value, if borrowing { Use::Read } else { Use::Move })
                };
                let inferred = ty == Type::Infer
                    || (ty == Type::I64
                        && (self.move_only(v.ty.as_ref()) || v.derived || borrowing));
                let ty = if inferred {
                    v.ty.clone().or_else(|| (ty != Type::Infer).then_some(ty))
                } else {
                    Some(ty)
                };
                if borrowing || v.derived {
                    if borrowing || v.loans.is_empty() {
                        self.origins(value, own == Ownership::Inout, &mut v.loans);
                    }
                    if *ownership == Ownership::Own
                        || (!borrowing
                            && !matches!(ty, Some(Type::Slice(_)))
                            && !self.view_struct(ty.as_ref()))
                    {
                        self.no_escape(&v, &s.span);
                    }
                }
                if let Some(t) = &ty {
                    self.check_supported(t, &s.span);
                }
                self.check_unpack(name, ty.as_ref(), &s.span);
                let derived = v.derived || borrowing && matches!(ty, Some(Type::Slice(_)));
                let parents = if v.loans.is_empty()
                    && ty
                        .as_ref()
                        .is_some_and(|ty| self.table.contains_slice_or_tp(&self.crate_name, ty, 0))
                    || matches!(value.kind, ExprKind::Closure(_))
                {
                    self.dependencies(value)
                } else {
                    Vec::new()
                };
                let incoming_slice =
                    matches!(ty, Some(Type::Slice(_))) && self.incoming_slice(value);
                self.declare(self.index.at(path), name, ty, own, false, derived);
                self.link_sources(parents);
                self.attach_loans(v.loans, incoming_slice);
                false
            }
            StmtKind::LetMatch {
                name,
                ownership,
                ty,
                scrutinee,
                arms,
                ..
            } => {
                let (diverged, result) = self.match_common(scrutinee, arms, true, path);
                if !diverged {
                    let ty = if *ty == Type::Infer {
                        result.ty
                    } else {
                        Some(self.binding_type(ty))
                    };
                    if let Some(t) = &ty {
                        self.check_supported(t, &s.span);
                    }
                    self.check_unpack(name, ty.as_ref(), &s.span);
                    self.declare(
                        self.index.at(path),
                        name,
                        ty,
                        *ownership,
                        false,
                        result.derived,
                    );
                    self.attach_loans(result.loans, false);
                }
                diverged
            }
            StmtKind::Assign { name, value } => {
                self.check_inout_position(value, false);
                let mut v = self.value(value, Use::Move);
                self.no_escape(&v, &s.span);
                let Some((i, j)) = self.find(name) else {
                    return false;
                };
                let target = self.scopes[i][j].clone();
                let target_depth = if i == 0 && !target.inout && self.scopes.len() > 1 {
                    2
                } else {
                    i + 1
                };
                self.check_loan_scope(&mut v.loans, target_depth, s.span);
                self.check_mutation(std::slice::from_ref(name), s.span);
                if self.self_name.as_deref() == Some(name.as_str()) {
                    self.diag(
                        "E_UNSUPPORTED_DROP",
                        &s.span,
                        "cannot reassign `self` inside its drop body".to_string(),
                        "mutate individual fields",
                    );
                }
                if target.view {
                    self.diag(
                        "E_VIEW_MUTATE",
                        &s.span,
                        format!("cannot assign through `view` borrow `{}`", name),
                        "take the parameter as `inout`",
                    );
                }
                if target.inout && self.contains_slice(target.ty.as_ref()) {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &s.span,
                        format!("cannot replace the slice-holding `inout` value `{}`", name),
                        "write through the existing slice or return a new value",
                    );
                }
                if target.live {
                    self.record_remaining(target.ty.as_ref(), &target.fields, &[], &s.span);
                }
                self.scopes[i][j].live = !target.view;
                self.scopes[i][j].moved = false;
                self.scopes[i][j].fields = fields::FieldState::default();
                self.scopes[i][j].derived = v.derived;
                self.scopes[i][j].incoming_slice = self.incoming_slice(value);
                if !target.inout {
                    self.scopes[i][j].outlives = self.outlives(&v.loans);
                    self.scopes[i][j].loans = v.loans;
                    self.scopes[i][j].lifetime.parents.clear();
                } else if !v.loans.is_empty() {
                    self.scopes[i][j].loans.extend(v.loans);
                }
                false
            }
            StmtKind::FieldAssign {
                target,
                fields,
                value,
            } => {
                self.check_inout_position(value, false);
                let mut v = self.value(value, Use::Move);
                self.no_escape(&v, &s.span);
                self.check_moved(target, &s.span);
                let Some(root) = self.var(target).cloned() else {
                    return false;
                };
                let path: Vec<_> = std::iter::once(target.clone())
                    .chain(fields.iter().cloned())
                    .collect();
                self.check_mutation(&path, s.span);
                if root.view {
                    self.diag(
                        "E_VIEW_MUTATE",
                        &s.span,
                        format!("cannot write through view `{target}`"),
                        "use an inout parameter",
                    );
                }
                self.check_fields(&path, &s.span, true);
                let ty = self.field_type(root.ty.as_ref(), fields);
                if ty.as_ref().is_some_and(Type::is_linear) {
                    self.diag(
                        "E_PARTIAL_MOVE",
                        &s.span,
                        format!(
                            "cannot overwrite the linear field `{}.{}`",
                            target,
                            fields.join(".")
                        ),
                        "replace the whole owner",
                    );
                }
                if root.inout && self.contains_slice(ty.as_ref()) {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &s.span,
                        format!("cannot replace a slice inside `inout {}`", target),
                        "write through the existing slice",
                    );
                }
                self.record_remaining(ty.as_ref(), &root.fields, fields, &s.span);
                if let Some((i, j)) = self.find(target) {
                    let target_depth = if i == 0 && !root.inout && self.scopes.len() > 1 {
                        2
                    } else {
                        i + 1
                    };
                    self.check_loan_scope(&mut v.loans, target_depth, s.span);
                    let root = &mut self.scopes[i][j];
                    root.fields.restore(fields);
                    root.loans.retain(|l| !l.holder.starts_with(fields));
                    loans::embed(&mut root.loans, fields, v.loans);
                }
                false
            }
            StmtKind::PlaceAssign { target, value } => {
                self.check_inout_position(target, false);
                self.check_inout_position(value, false);
                self.check_inout_arg(target);
                let old = self.value(target, Use::Read);
                let v = self.value(value, Use::Move);
                self.stored(value, &v, &s.span);
                if let Some(root) = place_path(target).and_then(|p| p.into_iter().next()) {
                    self.check_moved(&root, &s.span);
                    let mut calls = Vec::new();
                    self.collect_inout_calls(target, &mut calls);
                    self.collect_inout_calls(value, &mut calls);
                    for (n, call) in calls {
                        if n == root {
                            self.diag(
                                "E_ALIAS_CONFLICT",
                                &call.span,
                                format!("assignment also mutates `{root}`"),
                                "bind the call result first",
                            );
                        }
                    }
                }
                if old.ty.as_ref().is_some_and(Type::is_linear) || self.move_only(old.ty.as_ref()) {
                    self.diag(
                        "E_PARTIAL_MOVE",
                        &s.span,
                        "cannot overwrite a non-Copy indexed value".into(),
                        "replace the owner",
                    );
                }
                if self.contains_slice(old.ty.as_ref()) {
                    self.diag(
                        "E_STACK_ESCAPE",
                        &s.span,
                        "cannot replace a nested slice".into(),
                        "write through the existing slice",
                    );
                }
                false
            }
            StmtKind::IndexAssign {
                array,
                index,
                value,
                fields,
            } => {
                if !fields.is_empty() {
                    let mut calls = Vec::new();
                    self.collect_inout_calls(index, &mut calls);
                    self.collect_inout_calls(value, &mut calls);
                    for (root, call) in calls {
                        if root == *array {
                            self.diag(
                                "E_ALIAS_CONFLICT",
                                &call.span,
                                format!(
                                    "indexed field assignment also mutates `{array}` via inout"
                                ),
                                "evaluate the call in a separate binding before the assignment",
                            );
                        }
                    }
                }
                self.check_inout_position(value, false);
                self.check_inout_position(index, false);
                self.value(index, Use::Read);
                let v = self.value(value, Use::Move);
                self.stored(value, &v, &s.span);
                self.check_moved(array, &s.span);
                if self.var(array).is_none() && self.table.consts.contains_key(array) {
                    self.diag(
                        "E_VIEW_MUTATE",
                        &s.span,
                        format!("cannot write to constant array `{array}`"),
                        "copy the array into a local",
                    );
                }
                let path: Vec<_> = [array.clone(), "[]".into()]
                    .into_iter()
                    .chain(fields.iter().cloned())
                    .collect();
                self.check_mutation(&path, s.span);
                if self.var(array).is_some_and(|v| v.view) {
                    self.diag(
                        "E_VIEW_MUTATE",
                        &s.span,
                        format!("cannot write through view `{array}`"),
                        "use an inout parameter",
                    );
                }
                false
            }
            StmtKind::If {
                cond,
                then_body,
                else_body,
            } => {
                self.check_inout_position(cond, false);
                self.value(cond, Use::Read);
                let before = self.scopes.clone();
                let mut survivors = Vec::new();
                if !self.block(then_body, &path.child(0)) {
                    survivors.push(self.scopes.clone());
                }
                self.scopes = before.clone();
                if !self.block(else_body, &path.child(1)) {
                    survivors.push(self.scopes.clone());
                }
                self.scopes = before;
                self.join(survivors)
            }
            StmtKind::Match { scrutinee, arms } => {
                self.match_common(scrutinee, arms, false, path).0
            }
            StmtKind::While {
                test_prefix,
                cond,
                body,
                ..
            } => self.while_stmt(s, path, test_prefix, cond, body),
            StmtKind::Break | StmtKind::Continue => {
                if let Some(depth) = self.loops.last().map(|l| l.depth) {
                    let kind = if matches!(s.kind, StmtKind::Continue) {
                        ExitKind::Continue
                    } else {
                        ExitKind::Break
                    };
                    self.exit(self.index.at(path), kind, depth, s.span);
                    let snapshot = self.scopes[..depth].to_vec();
                    let frame = self.loops.last_mut().unwrap();
                    if kind == ExitKind::Continue {
                        frame.continues.push(snapshot);
                    } else {
                        frame.breaks.push(snapshot);
                    }
                }
                true
            }
            StmtKind::Return(e) => {
                self.check_inout_position(e, false);
                let v = if self.projection {
                    self.value(e, Use::Read)
                } else {
                    self.transfer = Some(Vec::new());
                    let v = self.value(e, Use::Move);
                    self.returning_borrow = self.borrows_from_params(e);
                    self.no_escape(&v, &s.span);
                    self.returning_borrow = false;
                    v
                };
                self.record_return(e, v);
                self.exit(self.index.at(path), ExitKind::Return, 0, s.span);
                true
            }
            StmtKind::Expr(e) => {
                self.check_inout_position(e, false);
                self.value(e, Use::Discard);
                diverges(e)
            }
            StmtKind::Transition { .. } | StmtKind::Consume { .. } => false,
        }
    }
}

pub fn analyze<'a>(table: &TypeTable<'a>, f: &FnDecl, self_name: Option<&str>) -> OwnReport {
    analyze_bindings(table, f, self_name, None, None)
}

pub fn analyze_without_instance(
    table: &TypeTable<'_>,
    f: &FnDecl,
    self_name: Option<&str>,
    instance: &Type,
) -> OwnReport {
    analyze_bindings(table, f, self_name, Some(instance), None)
}

fn analyze_bindings(
    table: &TypeTable<'_>,
    f: &FnDecl,
    self_name: Option<&str>,
    excluded_instance: Option<&Type>,
    summary: Option<&mut slices::Summary>,
) -> OwnReport {
    if f.is_proof() {
        return OwnReport::default();
    }
    let copy_params: BTreeSet<String> = f
        .type_bounds
        .iter()
        .filter(|(_, bs)| {
            bs.iter()
                .filter_map(Bound::interface)
                .any(|b| b.iface == "Copy")
        })
        .map(|(tp, _)| tp.clone())
        .collect();
    let mut pass = Pass {
        table,
        summary,
        excluded_instance,
        crate_name: f.crate_name.clone(),
        copy_params,
        scopes: vec![Vec::new()],
        uses: Vec::new(),
        loops: Vec::new(),
        self_name: self_name.map(str::to_string),
        report: OwnReport::default(),
        index: ExitIndex::new(f),
        transfer: None,
        projection: f.ret_ownership != Ownership::Copy,
        returning_borrow: false,
        seen: BTreeSet::new(),
    };
    for span in pass.index.incomplete().to_vec() {
        pass.diag(
            "E_PARTIAL_MOVE",
            &span,
            "incomplete or reordered tuple destructuring".into(),
            "bind all fields in order",
        );
    }
    for (i, p) in f.params.iter().enumerate() {
        let ty = pass.binding_type(&p.ty);
        pass.check_supported(&ty, &p.span);
        pass.declare(
            pass.index.param(i),
            &p.name,
            Some(ty),
            p.ownership,
            true,
            false,
        );
        if pass.summary.is_some() && table.contains_slice_or_tp(&f.crate_name, &p.ty, 0) {
            pass.scopes[0][i].loans.insert(loans::Origin {
                root: i,
                fields: Vec::new(),
                exclusive: false,
                holder: Vec::new(),
                symbolic: true,
            });
        }
        if self_name == Some(p.name.as_str()) {
            if let Some(v) = pass.scopes[0].last_mut() {
                v.live = false;
                v.binding = None;
            }
        }
    }
    pass.check_supported(&f.ret_ty, &f.span);
    if !pass.block(&f.body, &HirPath::default()) {
        pass.exit(pass.index.root(), ExitKind::Fallthrough, 0, f.span);
    }
    pass.report
}

pub const PLACE: &str = "mem.place";

fn diverges(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Call { callee, .. } if callee == "rt.trap" || callee == "os.exit")
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_analyze;
#[cfg(test)]
mod tests_borrows;
#[cfg(test)]
mod tests_flow;
