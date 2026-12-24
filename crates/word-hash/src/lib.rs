pub mod sha256;
pub use sha256::{sha256_bytes, sha256_hex, Sha256};

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use word_ast::ast::*;

/// Schema / verifier version baked into every v2 Merkle digest so soundness upgrades
/// cleanly invalidate stale proof certificates.
pub const SCHEMA_VERSION: &str = "word-v4.1";
/// Domain separation tag for public ABI / contract digests.
pub const DOMAIN_ABI_V2: &str = "WORD_ABI_V2";
/// Domain separation tag for full proof-unit digests.
pub const DOMAIN_PROOF_V2: &str = "WORD_PROOF_V2";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Domain-separated, length-prefixed SHA-256 structured hasher.
struct DomainHasher {
    inner: Sha256,
}

impl DomainHasher {
    fn new(domain: &str) -> Self {
        let mut h = Self {
            inner: Sha256::new(),
        };
        h.write_tag("DOMAIN");
        h.write_str(domain);
        h.write_tag("SCHEMA");
        h.write_str(SCHEMA_VERSION);
        h
    }

    fn write_tag(&mut self, tag: &str) {
        self.inner.update(&[0x01]);
        self.write_str(tag);
    }

    fn write_bytes(&mut self, data: &[u8]) {
        self.inner.update(&(data.len() as u64).to_le_bytes());
        self.inner.update(data);
    }

    fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
    }

    fn write_u64(&mut self, v: u64) {
        self.inner.update(&v.to_le_bytes());
    }

    fn write_i64(&mut self, v: i64) {
        self.inner.update(&v.to_le_bytes());
    }

    fn write_bool(&mut self, b: bool) {
        self.inner.update(&[if b { 1 } else { 0 }]);
    }

    fn finish_hex(self) -> String {
        self.inner.finalize_hex()
    }
}

/// Returns `true` iff `callee` is a built-in WORD intrinsic rather than a user-defined function.
pub fn is_builtin_callee(callee: &str) -> bool {
    callee.starts_with("io.")
        || callee.starts_with("os.")
        || callee.starts_with("mem.")
        || callee.starts_with("str.")
        || callee.starts_with("clock.")
        || callee.starts_with("hw.")
        || callee.starts_with("slice.")
        || callee.starts_with("fs.")
        || callee.starts_with("net.")
        || matches!(
            callee,
            "min" | "max" | "sat_sub" | "wrapping_add" | "wrapping_sub" | "wrapping_mul"
        )
        || matches!(
            callee,
            "old"
                | "rt.trap"
                | "atomic.load"
                | "atomic.store"
                | "atomic.cas"
                | "atomic.fetch_add"
                | "thread.spawn"
                | "thread.join"
        )
}

fn spawn_target(callee: &str, args: &[Expr]) -> Option<String> {
    if callee != "thread.spawn" {
        return None;
    }
    match &args.first()?.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(format!("{}::{}", enum_name, variant)),
        _ => None,
    }
}

fn hash_ownership(h: &mut DomainHasher, ownership: Ownership) {
    let code = match ownership {
        Ownership::Copy => 0u64,
        Ownership::Own => 1u64,
        Ownership::View => 2u64,
        Ownership::Inout => 3u64,
    };
    h.write_u64(code);
}

fn hash_type(h: &mut DomainHasher, ty: &Type) {
    match ty {
        Type::I64 => h.write_tag("ty:i64"),
        Type::U8 => h.write_tag("ty:u8"),
        Type::Bool => h.write_tag("ty:bool"),
        Type::Unit => h.write_tag("ty:unit"),
        Type::Array(elem, n) => {
            h.write_tag("ty:array");
            h.write_u64(*n as u64);
            hash_type(h, elem);
        }
        Type::NamedArray(elem, name) => {
            h.write_tag("ty:named_array");
            h.write_str(name);
            hash_type(h, elem);
        }
        Type::Slice(elem) => {
            h.write_tag("ty:slice");
            hash_type(h, elem);
        }
        Type::Struct(name) => {
            h.write_tag("ty:struct");
            h.write_str(name);
        }
        Type::Enum(name) => {
            h.write_tag("ty:enum");
            h.write_str(name);
        }
        Type::Resource { name, state } => {
            h.write_tag("ty:resource");
            h.write_str(name);
            h.write_str(state);
        }
        Type::I8 => h.write_tag("ty:i8"),
        Type::I16 => h.write_tag("ty:i16"),
        Type::I32 => h.write_tag("ty:i32"),
        Type::U16 => h.write_tag("ty:u16"),
        Type::U32 => h.write_tag("ty:u32"),
        Type::U64 => h.write_tag("ty:u64"),
        Type::Usize => h.write_tag("ty:usize"),
        Type::F32 => h.write_tag("ty:f32"),
        Type::F64 => h.write_tag("ty:f64"),
        Type::Generic { name, args } => {
            h.write_tag("ty:generic");
            h.write_str(name);
            hash_types(h, args);
        }
        Type::TypeParam(name) => {
            h.write_tag("ty:type_param");
            h.write_str(name);
        }
        Type::Infer => h.write_tag("ty:infer"),
    }
}

fn hash_types(h: &mut DomainHasher, types: &[Type]) {
    h.write_u64(types.len() as u64);
    for ty in types {
        hash_type(h, ty);
    }
}

fn hash_strs(h: &mut DomainHasher, items: &[String]) {
    h.write_u64(items.len() as u64);
    for item in items {
        h.write_str(item);
    }
}

fn hash_opt_str(h: &mut DomainHasher, value: Option<&str>) {
    h.write_bool(value.is_some());
    if let Some(v) = value {
        h.write_str(v);
    }
}

fn hash_effects(h: &mut DomainHasher, effects: &[String]) {
    let effs: BTreeSet<&str> = effects.iter().map(String::as_str).collect();
    h.write_u64(effs.len() as u64);
    for e in effs {
        h.write_str(e);
    }
}

fn hash_var_ref(h: &mut DomainHasher, name: &str, env: &HashMap<String, String>) {
    if let Some(bound) = env.get(name) {
        h.write_bool(true);
        h.write_str(bound);
    } else {
        h.write_bool(false);
        h.write_str(name);
    }
}

/// Computes the domain-separated SHA-256 contract-only Merkle hash of a function
/// (visibility + crate + signature + req + ens + eff; excludes implementation body).
/// Callers depend ONLY on the callee's contract hash, NOT its implementation body.
fn hash_type_bounds(h: &mut DomainHasher, bounds: &[(String, Vec<TypeBound>)]) {
    h.write_tag("TYPE_BOUNDS");
    h.write_u64(bounds.len() as u64);
    for (tp, bs) in bounds {
        h.write_str(tp);
        h.write_u64(bs.len() as u64);
        for b in bs {
            h.write_str(&b.iface);
            hash_types(h, &b.args);
        }
    }
}

pub fn contract_hash(f: &FnDecl) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("CONTRACT");
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(&f.name);
    hash_strs(&mut h, &f.type_params);
    hash_type_bounds(&mut h, &f.type_bounds);
    hash_opt_str(&mut h, f.mono_origin.as_deref());
    hash_opt_str(&mut h, f.method_of.as_deref());
    hash_opt_str(&mut h, f.method_name.as_deref());
    h.write_bool(f.is_extern_c);

    let env = hash_params(&mut h, &f.params);

    hash_type(&mut h, &f.ret_ty);
    hash_ownership(&mut h, f.ret_ownership);
    if let Some(r) = &f.ret_refinement {
        h.write_bool(true);
        let mut renv = env.clone();
        renv.insert("v".to_string(), "$ret".to_string());
        renv.insert("ret".to_string(), "$ret".to_string());
        hash_expr(&mut h, r, &renv);
    } else {
        h.write_bool(false);
    }

    hash_effects(&mut h, &f.effects);

    h.write_u64(f.requires.len() as u64);
    for req in &f.requires {
        hash_expr(&mut h, req, &env);
    }

    let mut ens_env = env.clone();
    ens_env.insert("ret".to_string(), "$ret".to_string());
    h.write_u64(f.ensures.len() as u64);
    for ens in &f.ensures {
        hash_expr(&mut h, ens, &ens_env);
    }

    if let Some(dec) = &f.decreases {
        h.write_bool(true);
        hash_expr(&mut h, dec, &env);
    } else {
        h.write_bool(false);
    }

    h.finish_hex()
}

fn hash_params(h: &mut DomainHasher, params: &[Param]) -> HashMap<String, String> {
    let mut env = HashMap::new();
    h.write_u64(params.len() as u64);
    for (idx, p) in params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        env.insert(p.name.clone(), sym.clone());
        hash_ownership(h, p.ownership);
        hash_type(h, &p.ty);
        if let Some(r) = &p.refinement {
            h.write_bool(true);
            let mut renv = env.clone();
            renv.insert("v".to_string(), sym);
            hash_expr(h, r, &renv);
        } else {
            h.write_bool(false);
        }
    }
    env
}

pub fn extern_contract_hash(f: &ExternFnDecl) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("EXTERN_CONTRACT");
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(&f.name);
    hash_params(&mut h, &f.params);
    hash_type(&mut h, &f.ret_ty);
    hash_effects(&mut h, &f.effects);
    h.finish_hex()
}

fn fn_body_hash(f: &FnDecl, refs: &mut SymbolRefs) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("TEMPLATE_BODY");
    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        env.insert(p.name.clone(), format!("$p{}", idx));
    }
    let mut next_local = 0usize;
    h.write_u64(f.body.len() as u64);
    for stmt in &f.body {
        hash_stmt(&mut h, stmt, &mut env, &mut next_local, refs);
    }
    h.finish_hex()
}

fn drop_decl_hash(d: &DropDecl, with_body: bool, refs: &mut SymbolRefs) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("DROP");
    h.write_str(&d.crate_name);
    h.write_str(&d.type_name);
    hash_strs(&mut h, &d.type_params);
    hash_opt_str(&mut h, d.mono_origin.as_deref());
    hash_effects(&mut h, &d.effects);
    h.write_bool(with_body);
    if with_body {
        let mut env = HashMap::from([(d.self_name.clone(), "$self".to_string())]);
        let mut next_local = 0usize;
        h.write_u64(d.body.len() as u64);
        for stmt in &d.body {
            hash_stmt(&mut h, stmt, &mut env, &mut next_local, refs);
        }
    }
    h.finish_hex()
}

fn last_segment(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// Computes the domain-separated SHA-256 hash of a capability / effect allowlist policy.
/// `None` (unrestricted) is strictly distinguished from `Some({})` (pure-only).
pub fn cap_policy_hash(allowed_effects: Option<&BTreeSet<String>>) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("CAP_POLICY");
    match allowed_effects {
        None => {
            h.write_bool(false);
        }
        Some(effects) => {
            h.write_bool(true);
            h.write_u64(effects.len() as u64);
            for eff in effects {
                h.write_str(eff);
            }
        }
    }
    h.finish_hex()
}

fn belongs_to_crate(item_crate: &str, crate_name: &str) -> bool {
    item_crate.is_empty() || item_crate == crate_name
}

fn hash_struct_decl(h: &mut DomainHasher, s: &StructDecl) {
    h.write_tag("decl:struct");
    h.write_bool(s.is_pub);
    h.write_str(&s.crate_name);
    h.write_str(&s.name);
    hash_strs(h, &s.type_params);
    hash_opt_str(h, s.mono_origin.as_deref());
    h.write_u64(s.fields.len() as u64);
    for (fname, fty) in &s.fields {
        h.write_str(fname);
        hash_type(h, fty);
    }
    let empty_env = HashMap::new();
    h.write_u64(s.defaults.len() as u64);
    for def in &s.defaults {
        if let Some(expr) = def {
            h.write_bool(true);
            hash_expr(h, expr, &empty_env);
        } else {
            h.write_bool(false);
        }
    }
    h.write_bool(s.is_opaque);
    let inv_env = field_env(s);
    h.write_u64(s.models.len() as u64);
    for m in &s.models {
        h.write_str(&m.name);
        hash_type(h, &m.ty);
        hash_expr(h, &m.expr, &inv_env);
    }
    h.write_u64(s.invariants.len() as u64);
    for inv in &s.invariants {
        hash_expr(h, inv, &inv_env);
    }
}

fn field_env(s: &StructDecl) -> HashMap<String, String> {
    let mut env: HashMap<String, String> = s
        .fields
        .iter()
        .map(|(name, _)| (name.clone(), name.clone()))
        .collect();
    for m in &s.models {
        env.insert(m.name.clone(), m.name.clone());
    }
    env
}

fn hash_enum_decl(h: &mut DomainHasher, e: &EnumDecl) {
    h.write_tag("decl:enum");
    h.write_bool(e.is_pub);
    h.write_str(&e.crate_name);
    h.write_str(&e.name);
    hash_strs(h, &e.type_params);
    hash_opt_str(h, e.mono_origin.as_deref());
    h.write_u64(e.variants.len() as u64);
    for v in &e.variants {
        h.write_str(&v.name);
        h.write_i64(v.discriminant);
        if let Some(payload_ty) = &v.payload {
            h.write_bool(true);
            hash_type(h, payload_ty);
        } else {
            h.write_bool(false);
        }
    }
}

fn hash_resource_decl(h: &mut DomainHasher, r: &ResourceDecl) {
    h.write_tag("decl:resource");
    h.write_bool(r.is_pub);
    h.write_str(&r.crate_name);
    h.write_str(&r.name);
    let states: BTreeSet<&str> = r.states.iter().map(String::as_str).collect();
    h.write_u64(states.len() as u64);
    for st in states {
        h.write_str(st);
    }
}

fn hash_const_decl(h: &mut DomainHasher, c: &ConstDecl) {
    h.write_tag("decl:const");
    h.write_bool(c.is_pub);
    h.write_str(&c.crate_name);
    h.write_str(&c.name);
    hash_type(h, &c.ty);
    let empty_env = HashMap::new();
    hash_expr(h, &c.value, &empty_env);
}

fn hash_type_alias(h: &mut DomainHasher, ta: &TypeAlias) {
    h.write_tag("decl:type_alias");
    h.write_bool(ta.is_pub);
    h.write_str(&ta.crate_name);
    h.write_str(&ta.name);
    hash_type(h, &ta.base);
    if let Some(r) = &ta.refinement {
        h.write_bool(true);
        let mut env = HashMap::new();
        env.insert("v".to_string(), "$v".to_string());
        hash_expr(h, r, &env);
    } else {
        h.write_bool(false);
    }
}

fn hash_iface_decl(h: &mut DomainHasher, iface: &IfaceDecl) {
    h.write_tag("decl:iface");
    h.write_bool(iface.is_pub);
    h.write_str(&iface.crate_name);
    h.write_str(&iface.name);
    hash_strs(h, &iface.type_params);
    h.write_u64(iface.methods.len() as u64);
    for m in &iface.methods {
        h.write_str(&m.name);
        let env = hash_params(h, &m.params);
        hash_type(h, &m.ret_ty);
        hash_ownership(h, m.ret_ownership);
        if let Some(r) = &m.ret_refinement {
            h.write_bool(true);
            let mut renv = env.clone();
            renv.insert("v".to_string(), "$ret".to_string());
            renv.insert("ret".to_string(), "$ret".to_string());
            hash_expr(h, r, &renv);
        } else {
            h.write_bool(false);
        }
        hash_effects(h, &m.effects);
        h.write_u64(m.requires.len() as u64);
        for req in &m.requires {
            hash_expr(h, req, &env);
        }
        let mut ens_env = env.clone();
        ens_env.insert("ret".to_string(), "$ret".to_string());
        h.write_u64(m.ensures.len() as u64);
        for ens in &m.ensures {
            hash_expr(h, ens, &ens_env);
        }
        if let Some(dec) = &m.decreases {
            h.write_bool(true);
            hash_expr(h, dec, &env);
        } else {
            h.write_bool(false);
        }
    }
}

fn hash_iface_impl_decl(h: &mut DomainHasher, imp: &IfaceImplDecl) {
    h.write_tag("decl:iface_impl");
    h.write_str(&imp.crate_name);
    hash_strs(h, &imp.type_params);
    hash_type_bounds(h, &imp.type_bounds);
    h.write_str(&imp.iface_name);
    hash_types(h, &imp.iface_args);
    hash_type(h, &imp.target_ty);
    h.write_str(&imp.target_base);
    h.write_u64(imp.method_fns.len() as u64);
    for (m, f) in &imp.method_fns {
        h.write_str(m);
        h.write_str(f);
    }
}

fn collect_iface_refs(iface: &IfaceDecl, refs: &mut SymbolRefs) {
    for m in &iface.methods {
        let mut env = HashMap::new();
        for (idx, p) in m.params.iter().enumerate() {
            let sym = format!("$p{}", idx);
            env.insert(p.name.clone(), sym.clone());
            collect_type_refs(&p.ty, refs);
            if let Some(r) = &p.refinement {
                let mut renv = env.clone();
                renv.insert("v".to_string(), sym);
                collect_expr_refs(r, &renv, refs);
            }
        }
        collect_type_refs(&m.ret_ty, refs);
        if let Some(r) = &m.ret_refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), "$ret".to_string());
            renv.insert("ret".to_string(), "$ret".to_string());
            collect_expr_refs(r, &renv, refs);
        }
        for req in &m.requires {
            collect_expr_refs(req, &env, refs);
        }
        if let Some(dec) = &m.decreases {
            collect_expr_refs(dec, &env, refs);
        }
        let mut ens_env = env;
        ens_env.insert("ret".to_string(), "$ret".to_string());
        for ens in &m.ensures {
            collect_expr_refs(ens, &ens_env, refs);
        }
    }
}

fn collect_type_bound_refs(bounds: &[(String, Vec<TypeBound>)], refs: &mut SymbolRefs) {
    for (_, bs) in bounds {
        for b in bs {
            if b.iface != "Copy" {
                refs.ifaces.insert(b.iface.clone());
            }
            for a in &b.args {
                collect_type_refs(a, refs);
            }
        }
    }
}

/// Computes the public ABI Merkle root for a crate in a mega-repo workspace.
///
/// Hashes ONLY:
/// - `crate_name`
/// - `cap_policy_hash(allowed_effects)`
/// - `dep_abi_hashes` in deterministic `BTreeMap` order
/// - `pub` functions' contracts (bodies only for generic templates, which downstream crates
///   instantiate), and `pub extern` signatures
/// - `DropDecl` effects of exposed types (bodies only when the drop is generic)
/// - `pub` structs (with field types & defaults), `pub` enums (with explicit discriminants),
///   `pub` resources, `pub` consts, and `pub` type aliases in deterministic `BTreeMap` order.
///
/// Editing a non-generic function body without changing its contract does not change
/// `crate_abi_hash`, unless the body belongs to a generic drop of an exposed type.
pub fn crate_abi_hash(
    crate_name: &str,
    prog: &Program,
    dep_abi_hashes: &BTreeMap<String, String>,
    allowed_effects: Option<&BTreeSet<String>>,
) -> String {
    let mut h = DomainHasher::new(DOMAIN_ABI_V2);
    h.write_tag("CRATE_ABI");
    h.write_str(crate_name);
    h.write_str(&cap_policy_hash(allowed_effects));

    h.write_tag("DEPS");
    h.write_u64(dep_abi_hashes.len() as u64);
    for (dep_name, dep_hash) in dep_abi_hashes {
        h.write_str(dep_name);
        h.write_str(dep_hash);
    }

    // Collect transitive references from ONLY the public ABI surface (never function bodies!)
    // so that any const value, enum discriminant, struct default, type alias refinement, or
    // callee contract referenced by a `pub` contract/default/refinement/const is hashed
    // transitively into `crate_abi_hash`.
    let mut abi_refs = SymbolRefs::default();
    let empty_env = HashMap::new();

    // pub functions (contracts only, never bodies)
    let mut pub_fns: BTreeMap<&str, Vec<&FnDecl>> = BTreeMap::new();
    for f in &prog.functions {
        if f.is_pub && belongs_to_crate(&f.crate_name, crate_name) {
            pub_fns.entry(f.name.as_str()).or_default().push(f);
            collect_fn_sig_refs(f, &mut abi_refs);
        }
    }
    h.write_tag("PUB_FNS");
    h.write_u64(pub_fns.len() as u64);
    for (name, fns) in pub_fns {
        h.write_str(name);
        h.write_u64(fns.len() as u64);
        for f in fns {
            h.write_str(&contract_hash(f));
            if !f.type_params.is_empty() {
                h.write_str(&fn_body_hash(f, &mut abi_refs));
            }
        }
    }

    let mut pub_externs: BTreeSet<(&str, String)> = BTreeSet::new();
    for f in &prog.extern_fns {
        if f.is_pub && belongs_to_crate(&f.crate_name, crate_name) {
            pub_externs.insert((f.name.as_str(), extern_contract_hash(f)));
            collect_extern_sig_refs(f, &mut abi_refs);
        }
    }
    h.write_tag("PUB_EXTERNS");
    h.write_u64(pub_externs.len() as u64);
    for (name, digest) in pub_externs {
        h.write_str(name);
        h.write_str(&digest);
    }

    // pub structs
    let mut pub_structs: BTreeMap<&str, Vec<&StructDecl>> = BTreeMap::new();
    for s in &prog.structs {
        if s.is_pub && belongs_to_crate(&s.crate_name, crate_name) {
            pub_structs.entry(s.name.as_str()).or_default().push(s);
            abi_refs.types.insert(s.name.clone());
            for (_, fty) in &s.fields {
                collect_type_refs(fty, &mut abi_refs);
            }
            for def in &s.defaults {
                if let Some(expr) = def {
                    collect_expr_refs(expr, &empty_env, &mut abi_refs);
                }
            }
        }
    }
    h.write_tag("PUB_STRUCTS");
    h.write_u64(pub_structs.len() as u64);
    for (name, decls) in pub_structs {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for s in decls {
            hash_struct_decl(&mut h, s);
        }
    }

    // pub enums
    let mut pub_enums: BTreeMap<&str, Vec<&EnumDecl>> = BTreeMap::new();
    for e in &prog.enums {
        if e.is_pub && belongs_to_crate(&e.crate_name, crate_name) {
            pub_enums.entry(e.name.as_str()).or_default().push(e);
            abi_refs.types.insert(e.name.clone());
            for v in &e.variants {
                if let Some(pty) = &v.payload {
                    collect_type_refs(pty, &mut abi_refs);
                }
            }
        }
    }
    h.write_tag("PUB_ENUMS");
    h.write_u64(pub_enums.len() as u64);
    for (name, decls) in pub_enums {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for e in decls {
            hash_enum_decl(&mut h, e);
        }
    }

    // pub resources
    let mut pub_resources: BTreeMap<&str, Vec<&ResourceDecl>> = BTreeMap::new();
    for r in &prog.resources {
        if r.is_pub && belongs_to_crate(&r.crate_name, crate_name) {
            pub_resources.entry(r.name.as_str()).or_default().push(r);
        }
    }
    h.write_tag("PUB_RESOURCES");
    h.write_u64(pub_resources.len() as u64);
    for (name, decls) in pub_resources {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for r in decls {
            hash_resource_decl(&mut h, r);
        }
    }

    // pub consts
    let mut pub_consts: BTreeMap<&str, Vec<&ConstDecl>> = BTreeMap::new();
    for c in &prog.consts {
        if c.is_pub && belongs_to_crate(&c.crate_name, crate_name) {
            pub_consts.entry(c.name.as_str()).or_default().push(c);
            collect_type_refs(&c.ty, &mut abi_refs);
            collect_expr_refs(&c.value, &empty_env, &mut abi_refs);
        }
    }
    h.write_tag("PUB_CONSTS");
    h.write_u64(pub_consts.len() as u64);
    for (name, decls) in pub_consts {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for c in decls {
            hash_const_decl(&mut h, c);
        }
    }

    // pub type aliases
    let mut pub_aliases: BTreeMap<&str, Vec<&TypeAlias>> = BTreeMap::new();
    for ta in &prog.type_aliases {
        if ta.is_pub && belongs_to_crate(&ta.crate_name, crate_name) {
            pub_aliases.entry(ta.name.as_str()).or_default().push(ta);
            collect_type_refs(&ta.base, &mut abi_refs);
            if let Some(r) = &ta.refinement {
                let mut renv = HashMap::new();
                renv.insert("v".to_string(), "$v".to_string());
                collect_expr_refs(r, &renv, &mut abi_refs);
            }
        }
    }
    h.write_tag("PUB_TYPE_ALIASES");
    h.write_u64(pub_aliases.len() as u64);
    for (name, decls) in pub_aliases {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for ta in decls {
            hash_type_alias(&mut h, ta);
        }
    }

    let mut pub_ifaces: BTreeMap<&str, Vec<&IfaceDecl>> = BTreeMap::new();
    for iface in &prog.ifaces {
        if iface.is_pub && belongs_to_crate(&iface.crate_name, crate_name) {
            pub_ifaces.entry(iface.name.as_str()).or_default().push(iface);
            collect_iface_refs(iface, &mut abi_refs);
        }
    }
    h.write_tag("PUB_IFACES");
    h.write_u64(pub_ifaces.len() as u64);
    for (name, decls) in pub_ifaces {
        h.write_str(name);
        h.write_u64(decls.len() as u64);
        for iface in decls {
            hash_iface_decl(&mut h, iface);
        }
    }

    let mut crate_impls: Vec<&IfaceImplDecl> = prog
        .iface_impls
        .iter()
        .filter(|imp| belongs_to_crate(&imp.crate_name, crate_name))
        .collect();
    crate_impls.sort_by(|a, b| {
        a.iface_name
            .cmp(&b.iface_name)
            .then_with(|| a.target_base.cmp(&b.target_base))
            .then_with(|| a.target_ty.display().cmp(&b.target_ty.display()))
            .then_with(|| a.method_fns.cmp(&b.method_fns))
    });
    h.write_tag("IFACE_IMPLS");
    h.write_u64(crate_impls.len() as u64);
    for imp in crate_impls {
        hash_iface_impl_decl(&mut h, imp);
        abi_refs.ifaces.insert(imp.iface_name.clone());
        collect_type_bound_refs(&imp.type_bounds, &mut abi_refs);
        collect_type_refs(&imp.target_ty, &mut abi_refs);
        for a in &imp.iface_args {
            collect_type_refs(a, &mut abi_refs);
        }
        for (_, fname) in &imp.method_fns {
            abi_refs.callees.insert(fname.clone());
        }
    }

    h.write_tag("ABI_TRANSITIVE_REFS");
    expand_and_hash_symbol_refs(prog, &mut h, &mut abi_refs, Closure::Abi);

    h.finish_hex()
}

/// Collected references from a function's signature, contracts, and body.
#[derive(Default)]
struct SymbolRefs {
    callees: BTreeSet<String>,
    types: BTreeSet<String>,
    resources: BTreeSet<String>,
    ifaces: BTreeSet<String>,
    explicit_consts: BTreeSet<String>,
    free_vars: BTreeSet<String>,
}

fn collect_type_refs(ty: &Type, refs: &mut SymbolRefs) {
    match ty {
        Type::I64
        | Type::U8
        | Type::I8
        | Type::I16
        | Type::I32
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Usize
        | Type::F32
        | Type::F64
        | Type::Bool
        | Type::Unit
        | Type::TypeParam(_)
        | Type::Infer => {}
        Type::Array(elem, _) | Type::Slice(elem) => collect_type_refs(elem, refs),
        Type::NamedArray(elem, const_name) => {
            refs.explicit_consts.insert(const_name.clone());
            collect_type_refs(elem, refs);
        }
        Type::Struct(name) | Type::Enum(name) => {
            refs.types.insert(name.clone());
        }
        Type::Generic { name, args } => {
            refs.types.insert(name.clone());
            for arg in args {
                collect_type_refs(arg, refs);
            }
        }
        Type::Resource { name, .. } => {
            refs.resources.insert(name.clone());
        }
    }
}

fn collect_expr_refs(e: &Expr, env: &HashMap<String, String>, refs: &mut SymbolRefs) {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit => {}
        ExprKind::Cast(x, ty) => {
            collect_type_refs(ty, refs);
            collect_expr_refs(x, env, refs);
        }
        ExprKind::Var(v) => {
            if !env.contains_key(v) {
                refs.free_vars.insert(v.clone());
            }
        }
        ExprKind::BinOp(_, l, r) => {
            collect_expr_refs(l, env, refs);
            collect_expr_refs(r, env, refs);
        }
        ExprKind::UnOp(_, x) | ExprKind::FieldAccess(x, _) => collect_expr_refs(x, env, refs),
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            if let Some(rest) = callee.strip_prefix("__iface::") {
                if let Some((iname, _)) = rest.rsplit_once("::") {
                    refs.ifaces.insert(iname.to_string());
                }
            }
            refs.callees.insert(callee.clone());
            refs.callees.extend(spawn_target(callee, args));
            for ty in type_args {
                collect_type_refs(ty, refs);
            }
            for a in args {
                collect_expr_refs(a, env, refs);
            }
        }
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                collect_expr_refs(x, env, refs);
            }
        }
        ExprKind::ArrayRepeat(val, _) => {
            collect_expr_refs(val, env, refs);
        }
        ExprKind::ArrayRepeatConst(val, const_name) => {
            refs.explicit_consts.insert(const_name.clone());
            collect_expr_refs(val, env, refs);
        }
        ExprKind::Index(a, i) => {
            collect_expr_refs(a, env, refs);
            collect_expr_refs(i, env, refs);
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            refs.types.insert(name.clone());
            for ty in type_args {
                collect_type_refs(ty, refs);
            }
            for (_, v) in fields {
                collect_expr_refs(v, env, refs);
            }
        }
        ExprKind::EnumVariant {
            enum_name,
            payload,
            type_args,
            ..
        } => {
            refs.types.insert(enum_name.clone());
            for ty in type_args {
                collect_type_refs(ty, refs);
            }
            if let Some(p) = payload {
                collect_expr_refs(p, env, refs);
            }
        }
        ExprKind::NewResource { name, .. } => {
            refs.resources.insert(name.clone());
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => {
            refs.callees.insert(method.clone());
            collect_expr_refs(receiver, env, refs);
            for ty in type_args {
                collect_type_refs(ty, refs);
            }
            for a in args {
                collect_expr_refs(a, env, refs);
            }
        }
        ExprKind::Try(x) => collect_expr_refs(x, env, refs),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_expr_refs(cond, env, refs);
            let mut h_dummy = DomainHasher::new("DUMMY");
            let mut env2 = env.clone();
            let mut next = 0usize;
            for s in then_body {
                hash_stmt(&mut h_dummy, s, &mut env2, &mut next, refs);
            }
            let mut env3 = env.clone();
            for s in else_body {
                hash_stmt(&mut h_dummy, s, &mut env3, &mut next, refs);
            }
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_expr_refs(scrutinee, env, refs);
            let mut h_dummy = DomainHasher::new("DUMMY");
            let mut next = 0usize;
            for a in arms {
                if let Some(p) = &a.pattern {
                    collect_expr_refs(p, env, refs);
                }
                let mut env2 = env.clone();
                for s in &a.body {
                    hash_stmt(&mut h_dummy, s, &mut env2, &mut next, refs);
                }
            }
        }
    }
}

fn collect_fn_sig_refs(f: &FnDecl, refs: &mut SymbolRefs) {
    collect_type_bound_refs(&f.type_bounds, refs);
    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        env.insert(p.name.clone(), sym.clone());
        collect_type_refs(&p.ty, refs);
        if let Some(r) = &p.refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), sym);
            collect_expr_refs(r, &renv, refs);
        }
    }
    collect_type_refs(&f.ret_ty, refs);
    if let Some(r) = &f.ret_refinement {
        let mut renv = env.clone();
        renv.insert("v".to_string(), "$ret".to_string());
        renv.insert("ret".to_string(), "$ret".to_string());
        collect_expr_refs(r, &renv, refs);
    }
    for req in &f.requires {
        collect_expr_refs(req, &env, refs);
    }
    if let Some(dec) = &f.decreases {
        collect_expr_refs(dec, &env, refs);
    }
    let mut ens_env = env;
    ens_env.insert("ret".to_string(), "$ret".to_string());
    for ens in &f.ensures {
        collect_expr_refs(ens, &ens_env, refs);
    }
}

fn collect_extern_sig_refs(f: &ExternFnDecl, refs: &mut SymbolRefs) {
    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        let sym = format!("$p{}", idx);
        env.insert(p.name.clone(), sym.clone());
        collect_type_refs(&p.ty, refs);
        if let Some(r) = &p.refinement {
            let mut renv = env.clone();
            renv.insert("v".to_string(), sym);
            collect_expr_refs(r, &renv, refs);
        }
    }
    collect_type_refs(&f.ret_ty, refs);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Closure {
    Proof,
    Abi,
}

mod sealed {
    use super::*;

    pub enum ContextRef<'a> {
        Program(&'a Program),
        HashMap(&'a HashMap<String, String>),
        BTreeMap(&'a BTreeMap<String, String>),
    }

    pub trait Sealed {
        fn as_context(&self) -> ContextRef<'_>;
    }

    impl Sealed for Program {
        fn as_context(&self) -> ContextRef<'_> {
            ContextRef::Program(self)
        }
    }

    impl Sealed for HashMap<String, String> {
        fn as_context(&self) -> ContextRef<'_> {
            ContextRef::HashMap(self)
        }
    }

    impl Sealed for BTreeMap<String, String> {
        fn as_context(&self) -> ContextRef<'_> {
            ContextRef::BTreeMap(self)
        }
    }
}

/// Context passed to [`proof_unit_hash`].
///
/// Implemented for [`Program`] (full v2 soundness: resolves callee contracts AND transitively
/// hashes referenced structs, enums, resources, consts, and type aliases in deterministic
/// `BTreeMap` order) as well as [`HashMap<String, String>`] and [`BTreeMap<String, String>`]
/// for backward compatibility with contract-map callers.
pub trait ProofUnitContext: sealed::Sealed {}

impl ProofUnitContext for Program {}
impl ProofUnitContext for HashMap<String, String> {}
impl ProofUnitContext for BTreeMap<String, String> {}

/// Target pointer/address data-model class included in v2 proof cache keys so
/// 32-bit targets (`wasm32`) can never reuse 64-bit proofs.
pub fn target_data_model(target: &str) -> &'static str {
    if target.starts_with("wasm32") {
        "ptr32"
    } else {
        "ptr64"
    }
}

/// Pre-indexed symbol table for a `Program`, built once per verification pass so
/// hashing `F` functions runs in `O(F)` instead of rebuilding all symbol maps `F` times.
pub struct ProgramIndex<'a> {
    fn_by_name: BTreeMap<String, Vec<(&'a FnDecl, String)>>,
    extern_by_name: BTreeMap<String, Vec<(&'a ExternFnDecl, String)>>,
    drop_map: BTreeMap<&'a str, Vec<&'a DropDecl>>,
    struct_map: BTreeMap<String, Vec<&'a StructDecl>>,
    enum_map: BTreeMap<String, Vec<&'a EnumDecl>>,
    resource_map: BTreeMap<String, Vec<&'a ResourceDecl>>,
    const_map: BTreeMap<String, Vec<&'a ConstDecl>>,
    alias_map: BTreeMap<String, Vec<&'a TypeAlias>>,
    iface_map: BTreeMap<String, Vec<&'a IfaceDecl>>,
    iface_impls: Vec<&'a IfaceImplDecl>,
    summaries: word_hir::SummaryStore,
}

impl<'a> ProgramIndex<'a> {
    pub fn new(prog: &'a Program) -> Self {
        let mut fn_by_name: BTreeMap<String, Vec<(&'a FnDecl, String)>> = BTreeMap::new();
        for func in &prog.functions {
            let ch = contract_hash(func);
            fn_by_name
                .entry(func.name.clone())
                .or_default()
                .push((func, ch.clone()));
            if !func.crate_name.is_empty() {
                fn_by_name
                    .entry(format!("{}::{}", func.crate_name, func.name))
                    .or_default()
                    .push((func, ch));
            }
        }
        for matches in fn_by_name.values_mut() {
            matches.sort_by(|(a, _), (b, _)| {
                a.crate_name
                    .cmp(&b.crate_name)
                    .then_with(|| a.name.cmp(&b.name))
            });
        }

        let mut extern_by_name: BTreeMap<String, Vec<(&'a ExternFnDecl, String)>> = BTreeMap::new();
        for ext in &prog.extern_fns {
            let ch = extern_contract_hash(ext);
            extern_by_name
                .entry(ext.name.clone())
                .or_default()
                .push((ext, ch.clone()));
            if !ext.crate_name.is_empty() {
                extern_by_name
                    .entry(format!("{}::{}", ext.crate_name, ext.name))
                    .or_default()
                    .push((ext, ch));
            }
        }

        let mut drop_map: BTreeMap<&'a str, Vec<&'a DropDecl>> = BTreeMap::new();
        for d in &prog.drops {
            drop_map
                .entry(last_segment(&d.type_name))
                .or_default()
                .push(d);
        }

        let mut struct_map: BTreeMap<String, Vec<&'a StructDecl>> = BTreeMap::new();
        for s in &prog.structs {
            struct_map.entry(s.name.clone()).or_default().push(s);
            if !s.crate_name.is_empty() {
                struct_map
                    .entry(format!("{}::{}", s.crate_name, s.name))
                    .or_default()
                    .push(s);
            }
        }
        for decls in struct_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut enum_map: BTreeMap<String, Vec<&'a EnumDecl>> = BTreeMap::new();
        for e in &prog.enums {
            enum_map.entry(e.name.clone()).or_default().push(e);
            if !e.crate_name.is_empty() {
                enum_map
                    .entry(format!("{}::{}", e.crate_name, e.name))
                    .or_default()
                    .push(e);
            }
        }
        for decls in enum_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut resource_map: BTreeMap<String, Vec<&'a ResourceDecl>> = BTreeMap::new();
        for r in &prog.resources {
            resource_map.entry(r.name.clone()).or_default().push(r);
            if !r.crate_name.is_empty() {
                resource_map
                    .entry(format!("{}::{}", r.crate_name, r.name))
                    .or_default()
                    .push(r);
            }
        }
        for decls in resource_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut const_map: BTreeMap<String, Vec<&'a ConstDecl>> = BTreeMap::new();
        for c in &prog.consts {
            const_map.entry(c.name.clone()).or_default().push(c);
            if !c.crate_name.is_empty() {
                const_map
                    .entry(format!("{}::{}", c.crate_name, c.name))
                    .or_default()
                    .push(c);
            }
        }
        for decls in const_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut alias_map: BTreeMap<String, Vec<&'a TypeAlias>> = BTreeMap::new();
        for ta in &prog.type_aliases {
            alias_map.entry(ta.name.clone()).or_default().push(ta);
            if !ta.crate_name.is_empty() {
                alias_map
                    .entry(format!("{}::{}", ta.crate_name, ta.name))
                    .or_default()
                    .push(ta);
            }
        }
        for decls in alias_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name));
        }

        let mut iface_map: BTreeMap<String, Vec<&'a IfaceDecl>> = BTreeMap::new();
        for iface in &prog.ifaces {
            iface_map.entry(iface.name.clone()).or_default().push(iface);
            if !iface.crate_name.is_empty() {
                iface_map
                    .entry(format!("{}::{}", iface.crate_name, iface.name))
                    .or_default()
                    .push(iface);
            }
            let short = iface
                .name
                .rsplit("::")
                .next()
                .unwrap_or(&iface.name);
            let short = short.rsplit_once("__").map_or(short, |(_, t)| t);
            if short != iface.name {
                iface_map.entry(short.to_string()).or_default().push(iface);
            }
        }
        for decls in iface_map.values_mut() {
            decls.sort_by(|a, b| a.crate_name.cmp(&b.crate_name).then_with(|| a.name.cmp(&b.name)));
            decls.dedup_by(|a, b| std::ptr::eq(*a, *b));
        }

        let mut iface_impls: Vec<&'a IfaceImplDecl> = prog.iface_impls.iter().collect();
        iface_impls.sort_by(|a, b| {
            a.crate_name
                .cmp(&b.crate_name)
                .then_with(|| a.iface_name.cmp(&b.iface_name))
                .then_with(|| a.target_base.cmp(&b.target_base))
                .then_with(|| a.target_ty.display().cmp(&b.target_ty.display()))
                .then_with(|| a.method_fns.cmp(&b.method_fns))
        });

        let summaries = word_hir::compute_summaries(prog);
        Self {
            fn_by_name,
            extern_by_name,
            drop_map,
            struct_map,
            enum_map,
            resource_map,
            const_map,
            alias_map,
            iface_map,
            iface_impls,
            summaries,
        }
    }

    fn expand_and_hash(&self, h: &mut DomainHasher, refs: &mut SymbolRefs, closure: Closure) {
        let mut visited_callees: BTreeSet<String> = BTreeSet::new();
        let mut visited_types: BTreeSet<String> = BTreeSet::new();
        let mut drop_digests: BTreeSet<(String, String)> = BTreeSet::new();
        let mut template_digests: BTreeSet<(String, String)> = BTreeSet::new();
        let mut visited_consts: BTreeSet<String> = BTreeSet::new();
        let mut visited_aliases: BTreeSet<String> = BTreeSet::new();
        let mut visited_ifaces: BTreeSet<String> = BTreeSet::new();
        let mut ref_aliases: BTreeSet<String> = BTreeSet::new();

        let mut ref_consts: BTreeSet<String> = refs.explicit_consts.clone();
        for fv in &refs.free_vars {
            if self.const_map.contains_key(fv.as_str()) {
                ref_consts.insert(fv.clone());
            }
        }

        let empty_env = HashMap::new();
        loop {
            let mut progressed = false;

            let pending_callees: Vec<String> = refs
                .callees
                .iter()
                .filter(|name| !visited_callees.contains(*name))
                .cloned()
                .collect();
            for callee in pending_callees {
                visited_callees.insert(callee.clone());
                progressed = true;
                if let Some(matches) = self.fn_by_name.get(&callee) {
                    for (cf, _) in matches {
                        collect_fn_sig_refs(cf, refs);
                        if closure == Closure::Abi && !cf.type_params.is_empty() {
                            let digest = fn_body_hash(cf, refs);
                            template_digests.insert((callee.clone(), digest));
                        }
                    }
                }
                if let Some(matches) = self.extern_by_name.get(&callee) {
                    for (ext, _) in matches {
                        collect_extern_sig_refs(ext, refs);
                    }
                }
            }

            let pending_types: Vec<String> = refs
                .types
                .iter()
                .filter(|name| !visited_types.contains(*name))
                .cloned()
                .collect();
            for tname in pending_types {
                visited_types.insert(tname.clone());
                progressed = true;
                if let Some(decls) = self.struct_map.get(tname.as_str()) {
                    for s in decls {
                        for (_, fty) in &s.fields {
                            collect_type_refs(fty, refs);
                        }
                        for expr in s.defaults.iter().flatten() {
                            collect_expr_refs(expr, &empty_env, refs);
                        }
                        let inv_env = field_env(s);
                        for m in &s.models {
                            collect_type_refs(&m.ty, refs);
                            collect_expr_refs(&m.expr, &inv_env, refs);
                        }
                        for inv in &s.invariants {
                            collect_expr_refs(inv, &inv_env, refs);
                        }
                    }
                }
                if let Some(decls) = self.enum_map.get(tname.as_str()) {
                    for e in decls {
                        for pty in e.variants.iter().filter_map(|v| v.payload.as_ref()) {
                            collect_type_refs(pty, refs);
                        }
                    }
                }
                if let Some(drops) = self.drop_map.get(last_segment(&tname)) {
                    for d in drops {
                        let with_body = closure == Closure::Proof || !d.type_params.is_empty();
                        refs.types.insert(d.type_name.clone());
                        let digest = drop_decl_hash(d, with_body, refs);
                        drop_digests.insert((d.type_name.clone(), digest));
                    }
                }
                if self.alias_map.contains_key(tname.as_str()) {
                    ref_aliases.insert(tname);
                }
            }

            for ec in &refs.explicit_consts {
                if ref_consts.insert(ec.clone()) {
                    progressed = true;
                }
            }
            for fv in &refs.free_vars {
                if self.const_map.contains_key(fv.as_str()) && ref_consts.insert(fv.clone()) {
                    progressed = true;
                }
            }

            let pending_consts: Vec<String> = ref_consts
                .iter()
                .filter(|name| !visited_consts.contains(*name))
                .cloned()
                .collect();
            for cname in pending_consts {
                visited_consts.insert(cname.clone());
                progressed = true;
                if let Some(decls) = self.const_map.get(cname.as_str()) {
                    for c in decls {
                        collect_type_refs(&c.ty, refs);
                        collect_expr_refs(&c.value, &empty_env, refs);
                    }
                }
            }

            let pending_aliases: Vec<String> = ref_aliases
                .iter()
                .filter(|name| !visited_aliases.contains(*name))
                .cloned()
                .collect();
            for aname in pending_aliases {
                visited_aliases.insert(aname.clone());
                progressed = true;
                if let Some(decls) = self.alias_map.get(aname.as_str()) {
                    for ta in decls {
                        collect_type_refs(&ta.base, refs);
                        if let Some(r) = &ta.refinement {
                            let mut renv = HashMap::new();
                            renv.insert("v".to_string(), "$v".to_string());
                            collect_expr_refs(r, &renv, refs);
                        }
                    }
                }
            }

            let pending_ifaces: Vec<String> = refs
                .ifaces
                .iter()
                .filter(|name| !visited_ifaces.contains(*name))
                .cloned()
                .collect();
            for iname in pending_ifaces {
                visited_ifaces.insert(iname.clone());
                progressed = true;
                if let Some(decls) = self.iface_map.get(iname.as_str()) {
                    for iface in decls {
                        collect_iface_refs(iface, refs);
                    }
                }
            }

            if !progressed {
                break;
            }
        }

        let tracks_buf_returns =
            refs.callees.contains("mem.alloc") || refs.callees.contains("mem.free");
        h.write_tag("CALLEES");
        h.write_u64(refs.callees.len() as u64);
        for callee in &refs.callees {
            if let Some(externs) = self.extern_by_name.get(callee) {
                h.write_tag("callee_extern");
                h.write_str(callee);
                let digests: BTreeSet<&str> = externs.iter().map(|(_, d)| d.as_str()).collect();
                h.write_u64(digests.len() as u64);
                for digest in digests {
                    h.write_str(digest);
                }
            }
            if let Some(matches) = self.fn_by_name.get(callee) {
                h.write_tag("callee_contract");
                h.write_str(callee);
                h.write_u64(matches.len() as u64);
                for (cf, ch) in matches {
                    h.write_str(ch);
                    if closure == Closure::Proof {
                        let key = word_hir::canonical_key(&cf.crate_name, &cf.name);
                        if let Some(sum) = self.summaries.by_key.get(&key) {
                            h.write_tag("callee_summary");
                            h.write_bytes(&sum.canonical_bytes());
                            if tracks_buf_returns {
                                h.write_u64(sum.returns_params.len() as u64);
                                for &pidx in &sum.returns_params {
                                    h.write_u64(pidx as u64);
                                }
                            }
                        }
                    }
                }
            } else if self.extern_by_name.contains_key(callee) {
                continue;
            } else if is_builtin_callee(callee) {
                h.write_tag("callee_builtin");
                h.write_str(callee);
            } else {
                h.write_tag("callee_unresolved");
                h.write_str(&format!("UNRESOLVED:{}", callee));
            }
        }

        h.write_tag("REF_TYPES");
        h.write_u64(refs.types.len() as u64);
        for tname in &refs.types {
            h.write_str(tname);
            let structs = self.struct_map.get(tname.as_str()).map(Vec::as_slice).unwrap_or(&[]);
            let enums = self.enum_map.get(tname.as_str()).map(Vec::as_slice).unwrap_or(&[]);
            h.write_u64(structs.len() as u64);
            for s in structs {
                hash_struct_decl(h, s);
            }
            h.write_u64(enums.len() as u64);
            for e in enums {
                hash_enum_decl(h, e);
            }
            if structs.is_empty() && enums.is_empty() {
                if self.alias_map.contains_key(tname.as_str()) {
                    h.write_str("ALIAS");
                } else {
                    h.write_str(&format!("UNRESOLVED_TYPE:{}", tname));
                }
            }
        }

        for (tag, digests) in [
            ("REF_DROPS", &drop_digests),
            ("TEMPLATE_BODIES", &template_digests),
        ] {
            h.write_tag(tag);
            h.write_u64(digests.len() as u64);
            for (name, digest) in digests {
                h.write_str(name);
                h.write_str(digest);
            }
        }

        h.write_tag("REF_RESOURCES");
        h.write_u64(refs.resources.len() as u64);
        for rname in &refs.resources {
            h.write_str(rname);
            if let Some(decls) = self.resource_map.get(rname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for r in decls {
                    hash_resource_decl(h, r);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_RESOURCE:{}", rname));
            }
        }

        h.write_tag("REF_CONSTS");
        h.write_u64(ref_consts.len() as u64);
        for cname in &ref_consts {
            h.write_str(cname);
            if let Some(decls) = self.const_map.get(cname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for c in decls {
                    hash_const_decl(h, c);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_CONST:{}", cname));
            }
        }

        h.write_tag("REF_TYPE_ALIASES");
        h.write_u64(ref_aliases.len() as u64);
        for aname in &ref_aliases {
            h.write_str(aname);
            if let Some(decls) = self.alias_map.get(aname.as_str()) {
                h.write_u64(decls.len() as u64);
                for ta in decls {
                    hash_type_alias(h, ta);
                }
            }
        }

        h.write_tag("REF_IFACES");
        h.write_u64(refs.ifaces.len() as u64);
        for iname in &refs.ifaces {
            h.write_str(iname);
            if let Some(decls) = self.iface_map.get(iname.as_str()) {
                h.write_bool(true);
                h.write_u64(decls.len() as u64);
                for iface in decls {
                    hash_iface_decl(h, iface);
                }
            } else {
                h.write_bool(false);
                h.write_str(&format!("UNRESOLVED_IFACE:{}", iname));
            }
        }

        if closure == Closure::Proof && !refs.ifaces.is_empty() {
            h.write_tag("REF_IFACE_IMPLS");
            h.write_u64(self.iface_impls.len() as u64);
            for imp in &self.iface_impls {
                hash_iface_impl_decl(h, imp);
            }
        }
    }

    pub fn proof_unit_hash(&self, f: &FnDecl) -> String {
        let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
        h.write_tag("PROOF_UNIT");
        h.write_str(&f.crate_name);
        h.write_bool(f.is_pub);
        h.write_str(&contract_hash(f));

        let mut refs = SymbolRefs::default();
        collect_fn_sig_refs(f, &mut refs);

        let mut env = HashMap::new();
        for (idx, p) in f.params.iter().enumerate() {
            env.insert(p.name.clone(), format!("$p{}", idx));
        }
        let mut next_local = 0usize;

        h.write_tag("BODY");
        h.write_u64(f.body.len() as u64);
        for stmt in &f.body {
            hash_stmt(&mut h, stmt, &mut env, &mut next_local, &mut refs);
        }

        h.write_tag("SELF_SCC");
        let self_key = word_hir::canonical_key(&f.crate_name, &f.name);
        if let Some(sum) = self.summaries.by_key.get(&self_key) {
            h.write_bool(sum.in_recursive_scc);
            h.write_u64(sum.scc_members.len() as u64);
            for m in &sum.scc_members {
                h.write_str(m);
            }
        } else {
            h.write_bool(false);
        }

        h.write_tag("context:program");
        self.expand_and_hash(&mut h, &mut refs, Closure::Proof);
        h.finish_hex()
    }

    pub fn proof_unit_hash_v2(
        &self,
        f: &FnDecl,
        target: &str,
        cap_hash: &str,
        dep_abi_hashes: &BTreeMap<String, String>,
    ) -> String {
        let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
        h.write_tag("PROOF_UNIT_V2");
        h.write_str(target);
        h.write_str(target_data_model(target));
        h.write_str(cap_hash);
        h.write_tag("DEP_ABIS");
        h.write_u64(dep_abi_hashes.len() as u64);
        for (dep_crate, abi_hash) in dep_abi_hashes {
            h.write_str(dep_crate);
            h.write_str(abi_hash);
        }
        h.write_tag("UNIT_DIGEST");
        h.write_str(&self.proof_unit_hash(f));
        h.finish_hex()
    }
}

fn expand_and_hash_symbol_refs(
    prog: &Program,
    h: &mut DomainHasher,
    refs: &mut SymbolRefs,
    closure: Closure,
) {
    ProgramIndex::new(prog).expand_and_hash(h, refs, closure);
}

fn hash_contract_map_context<'a, F>(lookup: F, h: &mut DomainHasher, refs: &SymbolRefs)
where
    F: Fn(&str) -> Option<&'a str>,
{
    h.write_tag("context:contract_map");
    h.write_tag("CALLEES");
    h.write_u64(refs.callees.len() as u64);
    for callee in &refs.callees {
        if let Some(ch) = lookup(callee.as_str()) {
            h.write_tag("callee_contract");
            h.write_str(callee);
            h.write_str(ch);
        } else if is_builtin_callee(callee) {
            h.write_tag("callee_builtin");
            h.write_str(callee);
        } else {
            h.write_tag("callee_unresolved");
            h.write_str(&format!("UNRESOLVED:{}", callee));
        }
    }
}

/// Computes the domain-separated SHA-256 proof-unit hash of a function:
/// schema version + `f.crate_name` + `f.is_pub` + contract hash + alpha-normalized body +
/// transitively referenced struct/enum/resource/const definitions + all callee contracts
/// (fail-closed with `"UNRESOLVED:<callee>"` for unknown non-builtin callees).
///
/// Accepts `&Program` (recommended v2) or `&HashMap<String, String>` (backward compatible).
pub fn proof_unit_hash<C: ProofUnitContext + ?Sized>(f: &FnDecl, prog: &C) -> String {
    if let sealed::ContextRef::Program(p) = prog.as_context() {
        return ProgramIndex::new(p).proof_unit_hash(f);
    }
    let mut h = DomainHasher::new(DOMAIN_PROOF_V2);
    h.write_tag("PROOF_UNIT");
    h.write_str(&f.crate_name);
    h.write_bool(f.is_pub);
    h.write_str(&contract_hash(f));

    let mut refs = SymbolRefs::default();
    collect_fn_sig_refs(f, &mut refs);

    let mut env = HashMap::new();
    for (idx, p) in f.params.iter().enumerate() {
        env.insert(p.name.clone(), format!("$p{}", idx));
    }
    let mut next_local = 0usize;

    h.write_tag("BODY");
    h.write_u64(f.body.len() as u64);
    for stmt in &f.body {
        hash_stmt(&mut h, stmt, &mut env, &mut next_local, &mut refs);
    }

    match prog.as_context() {
        sealed::ContextRef::Program(_) => unreachable!(),
        sealed::ContextRef::HashMap(m) => {
            hash_contract_map_context(|k| m.get(k).map(String::as_str), &mut h, &refs)
        }
        sealed::ContextRef::BTreeMap(m) => {
            hash_contract_map_context(|k| m.get(k).map(String::as_str), &mut h, &refs)
        }
    }
    h.finish_hex()
}

/// Computes the full v2 mega-repo proof-unit hash incorporating compilation `target`,
/// capability policy digest `cap_hash`, upstream `dep_abi_hashes`, and the function's
/// full sound proof-unit digest.
pub fn proof_unit_hash_v2(
    f: &FnDecl,
    prog: &Program,
    target: &str,
    cap_hash: &str,
    dep_abi_hashes: &BTreeMap<String, String>,
) -> String {
    ProgramIndex::new(prog).proof_unit_hash_v2(f, target, cap_hash, dep_abi_hashes)
}

fn hash_stmt(
    h: &mut DomainHasher,
    stmt: &Stmt,
    env: &mut HashMap<String, String>,
    next_local: &mut usize,
    refs: &mut SymbolRefs,
) {
    match &stmt.kind {
        StmtKind::Let {
            name,
            ownership,
            ty,
            refinement,
            value,
        } => {
            h.write_tag("stmt:let");
            hash_ownership(h, *ownership);
            hash_type(h, ty);
            collect_type_refs(ty, refs);
            collect_expr_refs(value, env, refs);
            hash_expr(h, value, env);
            let sym = format!("$l{}", *next_local);
            *next_local += 1;
            env.insert(name.clone(), sym.clone());
            if let Some(r) = refinement {
                h.write_bool(true);
                let mut renv = env.clone();
                renv.insert("v".to_string(), sym);
                collect_expr_refs(r, &renv, refs);
                hash_expr(h, r, &renv);
            } else {
                h.write_bool(false);
            }
        }
        StmtKind::LetMatch {
            name,
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        } => {
            h.write_tag("stmt:let_match");
            hash_ownership(h, *ownership);
            hash_type(h, ty);
            collect_type_refs(ty, refs);
            collect_expr_refs(scrutinee, env, refs);
            hash_expr(h, scrutinee, env);
            h.write_u64(arms.len() as u64);
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    h.write_bool(true);
                    collect_expr_refs(p, env, refs);
                    hash_expr(h, p, env);
                } else {
                    h.write_bool(false);
                }
                let mut env_a = env.clone();
                if let Some(bind) = &arm.binding {
                    h.write_bool(true);
                    let sym = format!("$l{}", *next_local);
                    *next_local += 1;
                    env_a.insert(bind.clone(), sym);
                } else {
                    h.write_bool(false);
                }
                h.write_u64(arm.body.len() as u64);
                for s in &arm.body {
                    hash_stmt(h, s, &mut env_a, next_local, refs);
                }
            }
            let sym = format!("$l{}", *next_local);
            *next_local += 1;
            env.insert(name.clone(), sym.clone());
            if let Some(r) = refinement {
                h.write_bool(true);
                let mut renv = env.clone();
                renv.insert("v".to_string(), sym);
                collect_expr_refs(r, &renv, refs);
                hash_expr(h, r, &renv);
            } else {
                h.write_bool(false);
            }
        }
        StmtKind::Assign { name, value } => {
            h.write_tag("stmt:assign");
            hash_var_ref(h, name, env);
            collect_expr_refs(value, env, refs);
            hash_expr(h, value, env);
        }
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } => {
            h.write_tag("stmt:field_assign");
            hash_var_ref(h, target, env);
            h.write_u64(fields.len() as u64);
            for fld in fields {
                h.write_str(fld);
            }
            collect_expr_refs(value, env, refs);
            hash_expr(h, value, env);
        }
        StmtKind::IndexAssign {
            array,
            index,
            value,
        } => {
            h.write_tag("stmt:idx_assign");
            hash_var_ref(h, array, env);
            collect_expr_refs(index, env, refs);
            collect_expr_refs(value, env, refs);
            hash_expr(h, index, env);
            hash_expr(h, value, env);
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            h.write_tag("stmt:if");
            collect_expr_refs(cond, env, refs);
            hash_expr(h, cond, env);
            h.write_u64(then_body.len() as u64);
            let mut env_t = env.clone();
            for s in then_body {
                hash_stmt(h, s, &mut env_t, next_local, refs);
            }
            h.write_tag("stmt:else");
            h.write_u64(else_body.len() as u64);
            let mut env_e = env.clone();
            for s in else_body {
                hash_stmt(h, s, &mut env_e, next_local, refs);
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            h.write_tag("stmt:match");
            collect_expr_refs(scrutinee, env, refs);
            hash_expr(h, scrutinee, env);
            h.write_u64(arms.len() as u64);
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    h.write_bool(true);
                    collect_expr_refs(p, env, refs);
                    hash_expr(h, p, env);
                } else {
                    h.write_bool(false);
                }
                let mut env_a = env.clone();
                if let Some(bind) = &arm.binding {
                    h.write_bool(true);
                    let sym = format!("$l{}", *next_local);
                    *next_local += 1;
                    env_a.insert(bind.clone(), sym);
                } else {
                    h.write_bool(false);
                }
                h.write_u64(arm.body.len() as u64);
                for s in &arm.body {
                    hash_stmt(h, s, &mut env_a, next_local, refs);
                }
            }
        }
        StmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            h.write_tag("stmt:while");
            collect_expr_refs(cond, env, refs);
            hash_expr(h, cond, env);
            h.write_u64(invariants.len() as u64);
            for inv in invariants {
                collect_expr_refs(inv, env, refs);
                hash_expr(h, inv, env);
            }
            if let Some(dec) = decreases {
                h.write_bool(true);
                collect_expr_refs(dec, env, refs);
                hash_expr(h, dec, env);
            } else {
                h.write_bool(false);
            }
            h.write_u64(body.len() as u64);
            let mut env_b = env.clone();
            for s in body {
                hash_stmt(h, s, &mut env_b, next_local, refs);
            }
        }
        StmtKind::Break => h.write_tag("stmt:break"),
        StmtKind::Return(e) => {
            h.write_tag("stmt:ret");
            collect_expr_refs(e, env, refs);
            hash_expr(h, e, env);
        }
        StmtKind::Expr(e) => {
            h.write_tag("stmt:expr");
            collect_expr_refs(e, env, refs);
            hash_expr(h, e, env);
        }
        StmtKind::Transition { var, new_state } => {
            h.write_tag("stmt:trans");
            hash_var_ref(h, var, env);
            h.write_str(new_state);
        }
        StmtKind::Consume { var } => {
            h.write_tag("stmt:consume");
            hash_var_ref(h, var, env);
        }
    }
}

fn hash_expr(h: &mut DomainHasher, e: &Expr, env: &HashMap<String, String>) {
    match &e.kind {
        ExprKind::Int(n) => {
            h.write_tag("expr:int");
            h.write_i64(*n);
        }
        ExprKind::Bool(b) => {
            h.write_tag("expr:bool");
            h.write_bool(*b);
        }
        ExprKind::Str(s) => {
            h.write_tag("expr:str");
            h.write_str(s);
        }
        ExprKind::Unit => h.write_tag("expr:unit"),
        ExprKind::Float(bits) => {
            h.write_tag("expr:float");
            h.write_u64(*bits);
        }
        ExprKind::Cast(x, ty) => {
            h.write_tag("expr:cast");
            hash_type(h, ty);
            hash_expr(h, x, env);
        }
        ExprKind::Var(v) => {
            h.write_tag("expr:var");
            hash_var_ref(h, v, env);
        }
        ExprKind::BinOp(op, l, r) => {
            h.write_tag("expr:binop");
            h.write_str(op.sym());
            hash_expr(h, l, env);
            hash_expr(h, r, env);
        }
        ExprKind::UnOp(op, x) => {
            h.write_tag("expr:unop");
            h.write_str(match op {
                UnOp::Neg => "neg",
                UnOp::Not => "not",
            });
            hash_expr(h, x, env);
        }
        ExprKind::Call {
            callee,
            args,
            type_args,
        } => {
            h.write_tag("expr:call");
            h.write_str(callee);
            hash_types(h, type_args);
            h.write_u64(args.len() as u64);
            for a in args {
                hash_expr(h, a, env);
            }
        }
        ExprKind::ArrayLit(xs) => {
            h.write_tag("expr:arr_lit");
            h.write_u64(xs.len() as u64);
            for x in xs {
                hash_expr(h, x, env);
            }
        }
        ExprKind::ArrayRepeat(val, n) => {
            h.write_tag("expr:arr_repeat");
            hash_expr(h, val, env);
            h.write_u64(*n as u64);
        }
        ExprKind::ArrayRepeatConst(val, const_name) => {
            h.write_tag("expr:arr_repeat_const");
            hash_expr(h, val, env);
            h.write_str(const_name);
        }
        ExprKind::Index(a, i) => {
            h.write_tag("expr:idx");
            hash_expr(h, a, env);
            hash_expr(h, i, env);
        }
        ExprKind::StructLit {
            name,
            fields,
            type_args,
        } => {
            h.write_tag("expr:struct_lit");
            h.write_str(name);
            hash_types(h, type_args);
            h.write_u64(fields.len() as u64);
            for (k, v) in fields {
                h.write_str(k);
                hash_expr(h, v, env);
            }
        }
        ExprKind::FieldAccess(base, field) => {
            h.write_tag("expr:field_access");
            hash_expr(h, base, env);
            h.write_str(field);
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload,
            type_args,
        } => {
            h.write_tag("expr:enum_variant");
            h.write_str(enum_name);
            hash_types(h, type_args);
            h.write_str(variant);
            if let Some(p) = payload {
                h.write_bool(true);
                hash_expr(h, p, env);
            } else {
                h.write_bool(false);
            }
        }
        ExprKind::NewResource { name, state } => {
            h.write_tag("expr:new_resource");
            h.write_str(name);
            h.write_str(state);
        }
        ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } => {
            h.write_tag("expr:method_call");
            hash_expr(h, receiver, env);
            h.write_str(method);
            hash_types(h, type_args);
            h.write_u64(args.len() as u64);
            for a in args {
                hash_expr(h, a, env);
            }
        }
        ExprKind::Try(x) => {
            h.write_tag("expr:try");
            hash_expr(h, x, env);
        }
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            h.write_tag("expr:if_expr");
            hash_expr(h, cond, env);
            let mut refs = SymbolRefs::default();
            let mut next = next_fresh_local_id(env);
            let mut env2 = env.clone();
            h.write_u64(then_body.len() as u64);
            for s in then_body {
                hash_stmt(h, s, &mut env2, &mut next, &mut refs);
            }
            let mut env3 = env.clone();
            h.write_u64(else_body.len() as u64);
            for s in else_body {
                hash_stmt(h, s, &mut env3, &mut next, &mut refs);
            }
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            h.write_tag("expr:match_expr");
            hash_expr(h, scrutinee, env);
            let mut refs = SymbolRefs::default();
            let mut next = next_fresh_local_id(env);
            h.write_u64(arms.len() as u64);
            for a in arms {
                if let Some(p) = &a.pattern {
                    h.write_bool(true);
                    hash_expr(h, p, env);
                } else {
                    h.write_bool(false);
                }
                let mut env2 = env.clone();
                if let Some(bind) = &a.binding {
                    h.write_bool(true);
                    let sym = format!("$l{}", next);
                    next += 1;
                    env2.insert(bind.clone(), sym);
                } else {
                    h.write_bool(false);
                }
                h.write_u64(a.body.len() as u64);
                for s in &a.body {
                    hash_stmt(h, s, &mut env2, &mut next, &mut refs);
                }
            }
        }
    }
}

fn next_fresh_local_id(env: &HashMap<String, String>) -> usize {
    let mut max_id = 0usize;
    for sym in env.values() {
        if let Some(rest) = sym.strip_prefix("$l") {
            if let Ok(n) = rest.parse::<usize>() {
                max_id = max_id.max(n + 1);
            }
        }
    }
    max_id
}

/// Returns the sorted, deduplicated list of callees invoked in `f`'s body.
pub fn collect_fn_callees(f: &FnDecl) -> Vec<String> {
    let mut out = BTreeSet::new();
    for s in &f.body {
        collect_stmt_callees(s, &mut out);
    }
    out.into_iter().collect()
}

fn collect_stmt_callees(s: &Stmt, out: &mut BTreeSet<String>) {
    match &s.kind {
        StmtKind::Let {
            refinement, value, ..
        } => {
            collect_callees(value, out);
            if let Some(r) = refinement {
                collect_callees(r, out);
            }
        }
        StmtKind::LetMatch {
            refinement,
            scrutinee,
            arms,
            ..
        } => {
            collect_callees(scrutinee, out);
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    collect_callees(p, out);
                }
                for st in &arm.body {
                    collect_stmt_callees(st, out);
                }
            }
            if let Some(r) = refinement {
                collect_callees(r, out);
            }
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            collect_callees(value, out);
        }
        StmtKind::IndexAssign { index, value, .. } => {
            collect_callees(index, out);
            collect_callees(value, out);
        }
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            collect_callees(cond, out);
            for st in then_body {
                collect_stmt_callees(st, out);
            }
            for st in else_body {
                collect_stmt_callees(st, out);
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            collect_callees(scrutinee, out);
            for arm in arms {
                if let Some(p) = &arm.pattern {
                    collect_callees(p, out);
                }
                for st in &arm.body {
                    collect_stmt_callees(st, out);
                }
            }
        }
        StmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            collect_callees(cond, out);
            for inv in invariants {
                collect_callees(inv, out);
            }
            if let Some(dec) = decreases {
                collect_callees(dec, out);
            }
            for st in body {
                collect_stmt_callees(st, out);
            }
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => collect_callees(e, out),
        StmtKind::Break | StmtKind::Transition { .. } | StmtKind::Consume { .. } => {}
    }
}

fn collect_callees(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            out.insert(callee.clone());
            out.extend(spawn_target(callee, args));
            for a in args {
                collect_callees(a, out);
            }
        }
        ExprKind::BinOp(_, l, r) => {
            collect_callees(l, out);
            collect_callees(r, out);
        }
        ExprKind::UnOp(_, x)
        | ExprKind::FieldAccess(x, _)
        | ExprKind::ArrayRepeat(x, _)
        | ExprKind::ArrayRepeatConst(x, _)
        | ExprKind::Cast(x, _) => collect_callees(x, out),
        ExprKind::ArrayLit(xs) => {
            for x in xs {
                collect_callees(x, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_callees(v, out);
            }
        }
        ExprKind::Index(a, i) => {
            collect_callees(a, out);
            collect_callees(i, out);
        }
        ExprKind::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_callees(p, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::Unit
        | ExprKind::Var(_)
        | ExprKind::NewResource { .. } => {}
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_callees(receiver, out);
            for a in args {
                collect_callees(a, out);
            }
        }
        ExprKind::Try(x) => collect_callees(x, out),
        ExprKind::IfExpr {
            cond,
            then_body,
            else_body,
        } => {
            collect_callees(cond, out);
            for s in then_body {
                collect_stmt_callees(s, out);
            }
            for s in else_body {
                collect_stmt_callees(s, out);
            }
        }
        ExprKind::MatchExpr { scrutinee, arms } => {
            collect_callees(scrutinee, out);
            for a in arms {
                if let Some(p) = &a.pattern {
                    collect_callees(p, out);
                }
                for s in &a.body {
                    collect_stmt_callees(s, out);
                }
            }
        }
    }
}

struct LockFileGuard {
    path: String,
}

impl Drop for LockFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Persistent proof-certificate cache stored in `.wordcache/proofs.db`.
pub struct ProofCache {
    path: String,
    verified_hashes: BTreeSet<String>,
}

impl ProofCache {
    pub fn load(cache_dir: &str) -> Self {
        let path = Path::new(cache_dir)
            .join("proofs.db")
            .to_string_lossy()
            .into_owned();
        let mut verified_hashes = BTreeSet::new();
        if let Ok(content) = fs::read_to_string(&path) {
            for line in content.lines() {
                let trimmed = line.trim();
                if !trimmed.is_empty() {
                    verified_hashes.insert(trimmed.to_string());
                }
            }
        }
        Self {
            path,
            verified_hashes,
        }
    }

    pub fn is_verified(&self, hash: &str) -> bool {
        self.verified_hashes.contains(hash)
    }

    pub fn mark_verified(&mut self, hash: String) {
        self.verified_hashes.insert(hash);
    }

    /// Saves the merged proof cache atomically while holding an exclusive lockfile.
    ///
    /// Fail-closed: if the lockfile cannot be acquired after retries, returns `Err`
    /// without touching `proofs.db`.
    pub fn save(&self) -> io::Result<()> {
        if let Some(parent) = Path::new(&self.path).parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }

        const STALE_LOCK_AGE: std::time::Duration = std::time::Duration::from_secs(30);
        let lock_path = format!("{}.lock", self.path);
        let mut acquired = false;
        for _ in 0..50 {
            match fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(_) => {
                    acquired = true;
                    break;
                }
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
                    std::thread::sleep(std::time::Duration::from_millis(2));
                }
                Err(e) => return Err(e),
            }
        }
        if !acquired {
            let is_stale = fs::metadata(&lock_path)
                .and_then(|m| m.modified())
                .ok()
                .and_then(|mtime| std::time::SystemTime::now().duration_since(mtime).ok())
                .map(|age| age > STALE_LOCK_AGE)
                .unwrap_or(false);
            if is_stale {
                let _ = fs::remove_file(&lock_path);
                match fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&lock_path)
                {
                    Ok(_) => acquired = true,
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(e) => return Err(e),
                }
            }
        }
        if !acquired {
            return Err(io::Error::new(
                io::ErrorKind::WouldBlock,
                format!("failed to acquire proof cache lock '{}'", lock_path),
            ));
        }
        let _guard = LockFileGuard { path: lock_path };

        let mut merged = self.verified_hashes.clone();
        if let Ok(existing) = fs::read_to_string(&self.path) {
            for line in existing.lines() {
                let t = line.trim();
                if !t.is_empty() {
                    merged.insert(t.to_string());
                }
            }
        }

        let data = merged.into_iter().collect::<Vec<_>>().join("\n");
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = format!("{}.tmp.{}.{}", self.path, std::process::id(), seq);
        if let Err(e) = fs::write(&tmp, data) {
            let _ = fs::remove_file(&tmp);
            return Err(e);
        }
        if let Err(e) = fs::rename(&tmp, &self.path) {
            let _ = fs::remove_file(&tmp);
            return Err(e);
        }
        Ok(())
    }
}

fn is_safe_path_segment(s: &str) -> bool {
    !s.is_empty()
        && s != "."
        && s != ".."
        && !s.contains('/')
        && !s.contains('\\')
        && !s.contains('\0')
        && !s.contains("..")
}

/// Sharded, lock-free atomic per-crate proof cache stored under
/// `<cache_dir>/crates/<crate_name>/<proof_hash>.ok`.
///
/// Each proof entry is committed via temp-file + atomic `rename` within the crate's
/// shard directory, providing zero cross-crate lock contention for parallel builds.
#[derive(Debug, Clone)]
pub struct CrateProofCache {
    crate_name: String,
    crate_dir: PathBuf,
}

impl CrateProofCache {
    pub fn new(cache_dir: impl AsRef<Path>, crate_name: impl Into<String>) -> Self {
        let crate_name = crate_name.into();
        let crate_dir = cache_dir.as_ref().join("crates").join(&crate_name);
        Self {
            crate_name,
            crate_dir,
        }
    }

    pub fn crate_name(&self) -> &str {
        &self.crate_name
    }

    pub fn cache_dir(&self) -> &Path {
        &self.crate_dir
    }

    /// Returns the `.ok` marker path for `proof_hash`, or `None` if `crate_name` or
    /// `proof_hash` is not a safe single path segment.
    pub fn entry_path(&self, proof_hash: &str) -> Option<PathBuf> {
        if !is_safe_path_segment(&self.crate_name) || !is_safe_path_segment(proof_hash) {
            return None;
        }
        Some(self.crate_dir.join(format!("{}.ok", proof_hash)))
    }

    pub fn is_verified(&self, proof_hash: &str) -> bool {
        match self.entry_path(proof_hash) {
            Some(path) => path.is_file(),
            None => false,
        }
    }

    /// Atomically persists `<cache_dir>/crates/<crate_name>/<proof_hash>.ok` via
    /// same-directory temp file + `rename`.
    pub fn mark_verified(&self, proof_hash: &str) -> io::Result<()> {
        let final_path = self.entry_path(proof_hash).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!(
                    "unsafe crate name '{}' or proof hash '{}'",
                    self.crate_name, proof_hash
                ),
            )
        })?;
        fs::create_dir_all(&self.crate_dir)?;

        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_name = format!(".tmp.{}.{}.{}", std::process::id(), seq, proof_hash);
        let tmp_path = self.crate_dir.join(tmp_name);
        if let Err(e) = fs::write(&tmp_path, format!("{}\n", SCHEMA_VERSION)) {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
        if let Err(e) = fs::rename(&tmp_path, &final_path) {
            let _ = fs::remove_file(&tmp_path);
            return Err(e);
        }
        Ok(())
    }

    /// Returns the number of persisted `.ok` proof certificates in this crate's shard.
    pub fn count_verified(&self) -> usize {
        if !is_safe_path_segment(&self.crate_name) {
            return 0;
        }
        let Ok(entries) = fs::read_dir(&self.crate_dir) else {
            return 0;
        };
        entries
            .filter_map(|e| e.ok())
            .filter(|e| {
                e.path()
                    .extension()
                    .and_then(|ext| ext.to_str())
                    .map(|ext| ext == "ok")
                    .unwrap_or(false)
            })
            .count()
    }

    /// Removes this crate's proof shard directory if present.
    pub fn clear(&self) -> io::Result<()> {
        if !is_safe_path_segment(&self.crate_name) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("unsafe crate name '{}'", self.crate_name),
            ));
        }
        if self.crate_dir.exists() {
            fs::remove_dir_all(&self.crate_dir)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sp() -> Span {
        Span::new(1, 1)
    }

    fn int_expr(n: i64) -> Expr {
        Expr {
            kind: ExprKind::Int(n),
            span: sp(),
        }
    }

    fn var_expr(name: &str) -> Expr {
        Expr {
            kind: ExprKind::Var(name.to_string()),
            span: sp(),
        }
    }

    fn binop_expr(op: BinOp, l: Expr, r: Expr) -> Expr {
        Expr {
            kind: ExprKind::BinOp(op, Box::new(l), Box::new(r)),
            span: sp(),
        }
    }

    fn empty_program() -> Program {
        Program {
            imports: Vec::new(),
            uses: Vec::new(),
            consts: Vec::new(),
            resources: Vec::new(),
            structs: Vec::new(),
            enums: Vec::new(),
            type_aliases: Vec::new(),
            ifaces: Vec::new(),
            iface_impls: Vec::new(),
            functions: Vec::new(),
            drops: Vec::new(),
            extern_fns: Vec::new(),
        }
    }

    fn sample_fn(crate_name: &str, is_pub: bool, name: &str, body: Vec<Stmt>) -> FnDecl {
        FnDecl {
            ret_ownership: Ownership::Copy,
            is_pub,
            crate_name: crate_name.to_string(),
            name: name.to_string(),
            params: vec![Param {
                name: "x".to_string(),
                ownership: Ownership::Copy,
                ty: Type::I64,
                refinement: Some(binop_expr(BinOp::Ge, var_expr("v"), int_expr(0))),
                span: sp(),
            }],
            ret_ty: Type::I64,
            ret_refinement: None,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: vec![binop_expr(BinOp::Ge, var_expr("ret"), int_expr(0))],
            decreases: None,
            body,
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_extern_c: false,
            span: sp(),
        }
    }

    fn unique_temp_dir(label: &str) -> PathBuf {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "word_hash_test_{}_{}_{}",
            label,
            std::process::id(),
            seq
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    #[test]
    fn reexported_sha256_nist_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(h.finalize(), sha256_bytes(b"abc"));
    }

    #[test]
    fn contract_hash_is_sha256_alpha_invariant_and_body_independent() {
        let f1 = sample_fn(
            "core",
            true,
            "inc",
            vec![Stmt {
                kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("x"), int_expr(1))),
                span: sp(),
            }],
        );
        let mut f2 = sample_fn(
            "core",
            true,
            "inc",
            vec![Stmt {
                kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("n"), int_expr(999))),
                span: sp(),
            }],
        );
        f2.params[0].name = "n".to_string();

        let h1 = contract_hash(&f1);
        let h2 = contract_hash(&f2);
        assert_eq!(h1.len(), 64);
        assert_eq!(h1, h2, "body/param rename must not alter contract_hash");

        // Changing visibility or crate_name MUST change contract_hash.
        let mut f3 = f1.clone();
        f3.is_pub = false;
        assert_ne!(h1, contract_hash(&f3));

        let mut f4 = f1.clone();
        f4.crate_name = "other".to_string();
        assert_ne!(h1, contract_hash(&f4));
    }

    #[test]
    fn crate_abi_hash_invariance_and_invalidation() {
        let mut prog = empty_program();
        prog.consts.push(ConstDecl {
            is_pub: true,
            crate_name: "net".to_string(),
            name: "MTU".to_string(),
            ty: Type::I64,
            value: int_expr(1500),
            span: sp(),
        });
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: true,
            crate_name: "net".to_string(),
            name: "Packet".to_string(),
            fields: vec![
                ("len".to_string(), Type::I64),
                ("tag".to_string(), Type::U8),
            ],
            defaults: vec![Some(int_expr(0)), None],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        prog.enums.push(EnumDecl {
            is_pub: true,
            crate_name: "net".to_string(),
            name: "Proto".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Tcp".to_string(),
                    discriminant: 6,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Udp".to_string(),
                    discriminant: 17,
                    payload: None,
                },
            ],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        prog.resources.push(ResourceDecl {
            is_pub: true,
            crate_name: "net".to_string(),
            name: "Socket".to_string(),
            states: vec!["Open".to_string(), "Closed".to_string()],
            span: sp(),
        });
        prog.type_aliases.push(TypeAlias {
            is_pub: true,
            crate_name: "net".to_string(),
            name: "Port".to_string(),
            base: Type::I64,
            refinement: Some(binop_expr(BinOp::Gt, var_expr("v"), int_expr(0))),
            span: sp(),
        });
        prog.functions.push(sample_fn(
            "net",
            true,
            "send",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        ));
        prog.functions.push(sample_fn(
            "net",
            false,
            "private_helper",
            vec![Stmt {
                kind: StmtKind::Return(int_expr(1)),
                span: sp(),
            }],
        ));

        let deps = BTreeMap::from([("core".to_string(), sha256_hex(b"core-abi-1"))]);
        let mut effs = BTreeSet::new();
        effs.insert("io".to_string());

        let base = crate_abi_hash("net", &prog, &deps, Some(&effs));
        assert_eq!(base.len(), 64);

        // 1. Editing private function body MUST NOT change crate_abi_hash!
        let mut p_priv_body = prog.clone();
        p_priv_body.functions[1].body = vec![Stmt {
            kind: StmtKind::Return(int_expr(42)),
            span: sp(),
        }];
        assert_eq!(
            base,
            crate_abi_hash("net", &p_priv_body, &deps, Some(&effs)),
            "private fn body edit must not invalidate crate_abi_hash"
        );

        // 2. Editing public function body (without contract change) MUST NOT change crate_abi_hash!
        let mut p_pub_body = prog.clone();
        p_pub_body.functions[0].body = vec![Stmt {
            kind: StmtKind::Return(binop_expr(BinOp::Add, var_expr("x"), int_expr(0))),
            span: sp(),
        }];
        assert_eq!(
            base,
            crate_abi_hash("net", &p_pub_body, &deps, Some(&effs)),
            "pub fn body-only edit must not invalidate crate_abi_hash"
        );

        // 3. Editing pub fn contract MUST invalidate crate_abi_hash!
        let mut p_pub_contract = prog.clone();
        p_pub_contract.functions[0].requires.push(binop_expr(
            BinOp::Lt,
            var_expr("x"),
            int_expr(100),
        ));
        assert_ne!(
            base,
            crate_abi_hash("net", &p_pub_contract, &deps, Some(&effs))
        );

        // 4. Editing pub struct default MUST invalidate crate_abi_hash!
        let mut p_struct_def = prog.clone();
        p_struct_def.structs[0].defaults[0] = Some(int_expr(64));
        assert_ne!(
            base,
            crate_abi_hash("net", &p_struct_def, &deps, Some(&effs))
        );

        // 5. Editing pub enum discriminant MUST invalidate crate_abi_hash!
        let mut p_enum_disc = prog.clone();
        p_enum_disc.enums[0].variants[1].discriminant = 18;
        assert_ne!(
            base,
            crate_abi_hash("net", &p_enum_disc, &deps, Some(&effs))
        );

        // 6. Editing pub const MUST invalidate crate_abi_hash!
        let mut p_const = prog.clone();
        p_const.consts[0].value = int_expr(9000);
        assert_ne!(base, crate_abi_hash("net", &p_const, &deps, Some(&effs)));

        // 7. Editing capability policy MUST invalidate crate_abi_hash!
        assert_ne!(base, crate_abi_hash("net", &prog, &deps, None));
        let empty_effs = BTreeSet::new();
        assert_ne!(
            cap_policy_hash(None),
            cap_policy_hash(Some(&empty_effs)),
            "unrestricted policy must differ from empty pure-only allowlist"
        );

        // 8. Editing dependency ABI MUST invalidate crate_abi_hash!
        let deps2 = BTreeMap::from([("core".to_string(), sha256_hex(b"core-abi-2"))]);
        assert_ne!(base, crate_abi_hash("net", &prog, &deps2, Some(&effs)));
    }

    #[test]
    fn proof_unit_hash_covers_referenced_defs_new_ast_and_fail_closed_callees() {
        let mut prog = empty_program();
        prog.consts.push(ConstDecl {
            is_pub: false,
            crate_name: "app".to_string(),
            name: "BUF_N".to_string(),
            ty: Type::I64,
            value: int_expr(16),
            span: sp(),
        });
        prog.enums.push(EnumDecl {
            is_pub: false,
            crate_name: "app".to_string(),
            name: "Status".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Ok".to_string(),
                    discriminant: 0,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: 1,
                    payload: None,
                },
            ],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: false,
            crate_name: "app".to_string(),
            name: "Frame".to_string(),
            fields: vec![
                (
                    "buf".to_string(),
                    Type::NamedArray(Box::new(Type::U8), "BUF_N".to_string()),
                ),
                ("status".to_string(), Type::Enum("Status".to_string())),
            ],
            defaults: vec![None, None],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });

        let helper = sample_fn(
            "app",
            false,
            "helper",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        );
        let main_fn = FnDecl {
            ret_ownership: Ownership::Copy,
            is_pub: true,
            crate_name: "app".to_string(),
            name: "process".to_string(),
            params: vec![
                Param {
                    name: "s".to_string(),
                    ownership: Ownership::View,
                    ty: Type::Slice(Box::new(Type::U8)),
                    refinement: None,
                    span: sp(),
                },
                Param {
                    name: "f".to_string(),
                    ownership: Ownership::Own,
                    ty: Type::Struct("Frame".to_string()),
                    refinement: None,
                    span: sp(),
                },
            ],
            ret_ty: Type::I64,
            ret_refinement: None,
            effects: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            decreases: None,
            body: vec![
                Stmt {
                    kind: StmtKind::Let {
                        name: "arr".to_string(),
                        ownership: Ownership::Copy,
                        ty: Type::NamedArray(Box::new(Type::U8), "BUF_N".to_string()),
                        refinement: None,
                        value: Expr {
                            kind: ExprKind::ArrayRepeatConst(
                                Box::new(int_expr(0)),
                                "BUF_N".to_string(),
                            ),
                            span: sp(),
                        },
                    },
                    span: sp(),
                },
                Stmt {
                    kind: StmtKind::FieldAssign {
                        target: "f".to_string(),
                        fields: vec!["status".to_string()],
                        value: Expr {
                            kind: ExprKind::EnumVariant {
                                enum_name: "Status".to_string(),
                                variant: "Ok".to_string(),
                                payload: None,
                                type_args: Vec::new(),
                            },
                            span: sp(),
                        },
                    },
                    span: sp(),
                },
                Stmt {
                    kind: StmtKind::Return(Expr {
                        kind: ExprKind::Call {
                            callee: "helper".to_string(),
                            args: vec![Expr {
                                kind: ExprKind::Call {
                                    callee: "min".to_string(),
                                    args: vec![int_expr(1), int_expr(2)],
                                    type_args: Vec::new(),
                                },
                                span: sp(),
                            }],
                            type_args: Vec::new(),
                        },
                        span: sp(),
                    }),
                    span: sp(),
                },
            ],
            type_params: Vec::new(),
            type_bounds: Vec::new(),
            mono_origin: None,
            method_of: None,
            method_name: None,
            is_extern_c: false,
            span: sp(),
        };
        prog.functions.push(helper);
        prog.functions.push(main_fn.clone());

        let base = proof_unit_hash(&main_fn, &prog);
        assert_eq!(base.len(), 64);

        // Transitive enum discriminant edit invalidates proof_unit_hash!
        let mut prog_enum = prog.clone();
        prog_enum.enums[0].variants[1].discriminant = 42;
        assert_ne!(base, proof_unit_hash(&main_fn, &prog_enum));

        // Transitive const edit invalidates proof_unit_hash!
        let mut prog_const = prog.clone();
        prog_const.consts[0].value = int_expr(32);
        assert_ne!(base, proof_unit_hash(&main_fn, &prog_const));

        // Unresolved callee vs resolved callee produces different digest (fail-closed!).
        let mut prog_missing_callee = prog.clone();
        prog_missing_callee.functions.retain(|f| f.name != "helper");
        let unresolved_hash = proof_unit_hash(&main_fn, &prog_missing_callee);
        assert_ne!(base, unresolved_hash);

        // Two distinct unresolved callees must not collapse to the same hash!
        let mut f_unknown_a = sample_fn(
            "app",
            false,
            "caller",
            vec![Stmt {
                kind: StmtKind::Return(Expr {
                    kind: ExprKind::Call {
                        callee: "missing_a".to_string(),
                        args: vec![],
                        type_args: Vec::new(),
                    },
                    span: sp(),
                }),
                span: sp(),
            }],
        );
        let mut f_unknown_b = f_unknown_a.clone();
        f_unknown_b.body[0].kind = StmtKind::Return(Expr {
            kind: ExprKind::Call {
                callee: "missing_b".to_string(),
                args: vec![],
                type_args: Vec::new(),
            },
            span: sp(),
        });
        assert_ne!(
            proof_unit_hash(&f_unknown_a, &empty_program()),
            proof_unit_hash(&f_unknown_b, &empty_program())
        );
        // Builtin callee vs user-defined callee of same structure is distinct too.
        f_unknown_a.body[0].kind = StmtKind::Return(Expr {
            kind: ExprKind::Call {
                callee: "min".to_string(),
                args: vec![int_expr(1), int_expr(2)],
                type_args: Vec::new(),
            },
            span: sp(),
        });
        assert_eq!(collect_fn_callees(&f_unknown_a), vec!["min".to_string()]);

        // Backward-compatible HashMap context still works.
        let mut cmap = HashMap::new();
        cmap.insert("helper".to_string(), contract_hash(&prog.functions[0]));
        assert_eq!(proof_unit_hash(&main_fn, &cmap).len(), 64);

        // proof_unit_hash_v2 incorporates target, cap_hash, and dep_abi_hashes.
        let cap1 = cap_policy_hash(None);
        let deps1 = BTreeMap::from([("core".to_string(), sha256_hex(b"v1"))]);
        let v2_linux = proof_unit_hash_v2(&main_fn, &prog, "linux-x64", &cap1, &deps1);
        let v2_wasm = proof_unit_hash_v2(&main_fn, &prog, "wasm32", &cap1, &deps1);
        let deps2 = BTreeMap::from([("core".to_string(), sha256_hex(b"v2"))]);
        let v2_dep2 = proof_unit_hash_v2(&main_fn, &prog, "linux-x64", &cap1, &deps2);
        assert_ne!(v2_linux, v2_wasm);
        assert_ne!(v2_linux, v2_dep2);
    }

    #[test]
    fn proof_cache_save_fails_closed_when_locked() {
        let dir = unique_temp_dir("proof_cache_lock");
        let dir_str = dir.to_str().expect("utf-8 temp dir");

        let mut cache = ProofCache::load(dir_str);
        cache.mark_verified("h1".to_string());
        cache.save().expect("initial save succeeds");

        let loaded = ProofCache::load(dir_str);
        assert!(loaded.is_verified("h1"));

        // Hold lockfile to simulate contention; save MUST fail closed and NOT overwrite proofs.db!
        let lock_path = dir.join("proofs.db.lock");
        fs::write(&lock_path, "held").expect("create lockfile");

        let mut cache2 = ProofCache::load(dir_str);
        cache2.mark_verified("h2_should_not_persist".to_string());
        let err = cache2
            .save()
            .expect_err("save must return Err when lockfile is held");
        assert_eq!(err.kind(), io::ErrorKind::WouldBlock);

        // Verify proofs.db was untouched and lockfile was NOT deleted by the contender!
        assert!(lock_path.exists());
        let after = ProofCache::load(dir_str);
        assert!(after.is_verified("h1"));
        assert!(!after.is_verified("h2_should_not_persist"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn crate_proof_cache_atomic_sharded_persistence() {
        let dir = unique_temp_dir("crate_proof_cache");
        let cache_a = CrateProofCache::new(&dir, "aether_core");
        let cache_b = CrateProofCache::new(&dir, "aether_http");

        let h1 = sha256_hex(b"proof-1");
        let h2 = sha256_hex(b"proof-2");

        assert!(!cache_a.is_verified(&h1));
        cache_a.mark_verified(&h1).expect("mark h1");
        assert!(cache_a.is_verified(&h1));
        assert!(!cache_b.is_verified(&h1));

        // Exact sharded path: <cache_dir>/crates/<crate_name>/<proof_hash>.ok
        let expected_path = dir
            .join("crates")
            .join("aether_core")
            .join(format!("{}.ok", h1));
        assert!(expected_path.is_file());
        assert_eq!(cache_a.count_verified(), 1);

        // Fresh handle sees persisted entry immediately.
        let reloaded = CrateProofCache::new(&dir, "aether_core");
        assert!(reloaded.is_verified(&h1));

        // Reject path traversal attempts fail-closed.
        assert!(cache_a.mark_verified("../escape").is_err());
        assert!(!cache_a.is_verified("../escape"));
        let bad_crate = CrateProofCache::new(&dir, "../evil");
        assert!(bad_crate.mark_verified(&h2).is_err());

        // Parallel writes across threads to same and different crates succeed with zero locks.
        let dir_arc = std::sync::Arc::new(dir.clone());
        let mut handles = Vec::new();
        for tid in 0..8usize {
            let d = std::sync::Arc::clone(&dir_arc);
            handles.push(std::thread::spawn(move || {
                let c = CrateProofCache::new(d.as_path(), format!("crate_{}", tid % 2));
                for i in 0..10usize {
                    let digest = sha256_hex(format!("t{}-fn{}", tid, i).as_bytes());
                    c.mark_verified(&digest).expect("parallel mark_verified");
                    assert!(c.is_verified(&digest));
                }
            }));
        }
        for handle in handles {
            handle.join().expect("thread join");
        }
        assert_eq!(CrateProofCache::new(&dir, "crate_0").count_verified(), 40);
        assert_eq!(CrateProofCache::new(&dir, "crate_1").count_verified(), 40);

        cache_a.clear().expect("clear shard");
        assert!(!cache_a.is_verified(&h1));
        assert_eq!(cache_a.count_verified(), 0);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn nested_field_assign_array_repeat_and_cyclic_defs_are_sound() {
        let mut prog = empty_program();
        // Cyclic structs and consts must terminate cleanly without infinite recursion.
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: false,
            crate_name: "cyc".to_string(),
            name: "NodeA".to_string(),
            fields: vec![("b".to_string(), Type::Struct("NodeB".to_string()))],
            defaults: vec![None],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: false,
            crate_name: "cyc".to_string(),
            name: "NodeB".to_string(),
            fields: vec![("a".to_string(), Type::Struct("NodeA".to_string()))],
            defaults: vec![None],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });

        let mut f1 = sample_fn(
            "cyc",
            false,
            "nested",
            vec![
                Stmt {
                    kind: StmtKind::FieldAssign {
                        target: "x".to_string(),
                        fields: vec!["a".to_string(), "b".to_string()],
                        value: Expr {
                            kind: ExprKind::ArrayRepeat(Box::new(int_expr(1)), 4),
                            span: sp(),
                        },
                    },
                    span: sp(),
                },
                Stmt {
                    kind: StmtKind::Return(var_expr("x")),
                    span: sp(),
                },
            ],
        );
        f1.params[0].ty = Type::Struct("NodeA".to_string());

        let mut f2 = f1.clone();
        f2.body[0].kind = StmtKind::FieldAssign {
            target: "x".to_string(),
            fields: vec!["ab".to_string()],
            value: Expr {
                kind: ExprKind::ArrayRepeat(Box::new(int_expr(1)), 4),
                span: sp(),
            },
        };

        let h1 = proof_unit_hash(&f1, &prog);
        let h2 = proof_unit_hash(&f2, &prog);
        assert_eq!(h1.len(), 64);
        assert_ne!(
            h1, h2,
            "nested field path ['a','b'] must differ from ['ab']"
        );
    }

    #[test]
    fn proof_cache_merges_concurrent_entries_cleanly() {
        let dir = unique_temp_dir("proof_cache_merge");
        let dir_str = dir.to_str().expect("utf-8 temp dir");

        let mut c1 = ProofCache::load(dir_str);
        let mut c2 = ProofCache::load(dir_str);
        c1.mark_verified("digest_alpha".to_string());
        c2.mark_verified("digest_beta".to_string());

        c1.save().expect("c1 save");
        c2.save().expect("c2 save merges c1");

        let reloaded = ProofCache::load(dir_str);
        assert!(reloaded.is_verified("digest_alpha"));
        assert!(reloaded.is_verified("digest_beta"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn let_match_hashing_alpha_invariance_and_callee_collection() {
        let mut prog = empty_program();
        let helper_a = sample_fn(
            "m",
            false,
            "helper_a",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        );
        let helper_b = sample_fn(
            "m",
            false,
            "helper_b",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        );
        prog.functions.push(helper_a);
        prog.functions.push(helper_b);

        let make_fn = |local_name: &str, arm_callee: &str| {
            sample_fn(
                "m",
                true,
                "choose",
                vec![
                    Stmt {
                        kind: StmtKind::LetMatch {
                            name: local_name.to_string(),
                            ownership: Ownership::Copy,
                            ty: Type::I64,
                            refinement: Some(binop_expr(BinOp::Ge, var_expr("v"), int_expr(0))),
                            scrutinee: var_expr("x"),
                            arms: vec![
                                MatchArm {
                                    pattern: Some(int_expr(0)),
                                    binding: None,
                                    body: vec![Stmt {
                                        kind: StmtKind::Expr(Expr {
                                            kind: ExprKind::Call {
                                                callee: arm_callee.to_string(),
                                                args: vec![int_expr(1)],
                                                type_args: Vec::new(),
                                            },
                                            span: sp(),
                                        }),
                                        span: sp(),
                                    }],
                                },
                                MatchArm {
                                    pattern: None,
                                    binding: None,
                                    body: vec![Stmt {
                                        kind: StmtKind::Expr(Expr {
                                            kind: ExprKind::Call {
                                                callee: "helper_b".to_string(),
                                                args: vec![var_expr("x")],
                                                type_args: Vec::new(),
                                            },
                                            span: sp(),
                                        }),
                                        span: sp(),
                                    }],
                                },
                            ],
                        },
                        span: sp(),
                    },
                    Stmt {
                        kind: StmtKind::Return(var_expr(local_name)),
                        span: sp(),
                    },
                ],
            )
        };

        let f1 = make_fn("res", "helper_a");
        let f2 = make_fn("renamed_res", "helper_a");
        let f3 = make_fn("res", "helper_b");

        // Alpha-renaming the LetMatch binding MUST preserve proof_unit_hash.
        assert_eq!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f2, &prog));
        // Changing an arm callee MUST invalidate proof_unit_hash.
        assert_ne!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f3, &prog));
        // collect_fn_callees MUST collect callees inside LetMatch arms.
        assert_eq!(
            collect_fn_callees(&f1),
            vec!["helper_a".to_string(), "helper_b".to_string()]
        );

        // Editing the contract of a callee invoked inside a LetMatch arm MUST invalidate hash!
        let mut prog_edited = prog.clone();
        prog_edited.functions[0].ensures.push(binop_expr(
            BinOp::Lt,
            var_expr("ret"),
            int_expr(100),
        ));
        assert_ne!(
            proof_unit_hash(&f1, &prog),
            proof_unit_hash(&f1, &prog_edited)
        );
    }

    #[test]
    fn struct_default_callee_collected_before_callees_section() {
        let mut prog = empty_program();
        let default_fn = sample_fn(
            "cfg",
            false,
            "default_port",
            vec![Stmt {
                kind: StmtKind::Return(int_expr(8080)),
                span: sp(),
            }],
        );
        prog.functions.push(default_fn);
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: true,
            crate_name: "cfg".to_string(),
            name: "Config".to_string(),
            fields: vec![("port".to_string(), Type::I64)],
            defaults: vec![Some(Expr {
                kind: ExprKind::Call {
                    callee: "default_port".to_string(),
                    args: vec![int_expr(0)],
                    type_args: Vec::new(),
                },
                span: sp(),
            })],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });

        let mut user = sample_fn(
            "cfg",
            true,
            "use_cfg",
            vec![Stmt {
                kind: StmtKind::Return(int_expr(0)),
                span: sp(),
            }],
        );
        user.params[0].ty = Type::Struct("Config".to_string());
        user.params[0].refinement = None;
        prog.functions.push(user.clone());

        let base_proof = proof_unit_hash(&user, &prog);

        // Editing ONLY `default_port`'s implementation body MUST NOT invalidate `user`'s proof hash.
        let mut prog_body_edit = prog.clone();
        prog_body_edit.functions[0].body = vec![Stmt {
            kind: StmtKind::Return(int_expr(9090)),
            span: sp(),
        }];
        assert_eq!(base_proof, proof_unit_hash(&user, &prog_body_edit));

        // Editing `default_port`'s contract (`ens`) MUST invalidate `user`'s proof hash because
        // `default_port` is called inside `Config`'s default expression!
        let mut prog_contract_edit = prog.clone();
        prog_contract_edit.functions[0].ensures.push(binop_expr(
            BinOp::Le,
            var_expr("ret"),
            int_expr(65535),
        ));
        assert_ne!(
            base_proof,
            proof_unit_hash(&user, &prog_contract_edit),
            "callee inside struct default must be collected before hashing CALLEES"
        );
    }

    #[test]
    fn crate_abi_hash_transitively_hashes_referenced_consts_enums_defaults_and_contracts() {
        let mut prog = empty_program();
        prog.consts.push(ConstDecl {
            is_pub: false,
            crate_name: "lib".to_string(),
            name: "LIMIT".to_string(),
            ty: Type::I64,
            value: int_expr(100),
            span: sp(),
        });
        prog.enums.push(EnumDecl {
            is_pub: false,
            crate_name: "lib".to_string(),
            name: "Mode".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Fast".to_string(),
                    discriminant: 1,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Safe".to_string(),
                    discriminant: 2,
                    payload: None,
                },
            ],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        let helper = sample_fn(
            "lib",
            false,
            "def_val",
            vec![Stmt {
                kind: StmtKind::Return(int_expr(5)),
                span: sp(),
            }],
        );
        prog.functions.push(helper);
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: true,
            crate_name: "lib".to_string(),
            name: "Opts".to_string(),
            fields: vec![("v".to_string(), Type::I64)],
            defaults: vec![Some(Expr {
                kind: ExprKind::Call {
                    callee: "def_val".to_string(),
                    args: vec![int_expr(0)],
                    type_args: Vec::new(),
                },
                span: sp(),
            })],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        let mut pub_fn = sample_fn(
            "lib",
            true,
            "api",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        );
        pub_fn
            .requires
            .push(binop_expr(BinOp::Lt, var_expr("x"), var_expr("LIMIT")));
        pub_fn.requires.push(binop_expr(
            BinOp::Ne,
            var_expr("x"),
            Expr {
                kind: ExprKind::EnumVariant {
                    enum_name: "Mode".to_string(),
                    variant: "Fast".to_string(),
                    payload: None,
                    type_args: Vec::new(),
                },
                span: sp(),
            },
        ));
        prog.functions.push(pub_fn);

        let deps = BTreeMap::new();
        let base = crate_abi_hash("lib", &prog, &deps, None);

        // Editing referenced const value MUST invalidate crate_abi_hash.
        let mut p_const = prog.clone();
        p_const.consts[0].value = int_expr(200);
        assert_ne!(base, crate_abi_hash("lib", &p_const, &deps, None));

        // Editing referenced enum discriminant MUST invalidate crate_abi_hash.
        let mut p_enum = prog.clone();
        p_enum.enums[0].variants[0].discriminant = 99;
        assert_ne!(base, crate_abi_hash("lib", &p_enum, &deps, None));

        // Editing body of function called by pub struct default MUST NOT invalidate crate_abi_hash.
        let mut p_helper_body = prog.clone();
        p_helper_body.functions[0].body = vec![Stmt {
            kind: StmtKind::Return(int_expr(77)),
            span: sp(),
        }];
        assert_eq!(base, crate_abi_hash("lib", &p_helper_body, &deps, None));

        // Editing contract of function called by pub struct default MUST invalidate crate_abi_hash.
        let mut p_helper_contract = prog.clone();
        p_helper_contract.functions[0].ensures.push(binop_expr(
            BinOp::Lt,
            var_expr("ret"),
            int_expr(50),
        ));
        assert_ne!(base, crate_abi_hash("lib", &p_helper_contract, &deps, None));
    }

    #[test]
    fn payload_enum_abi_hash_and_transitive_proof_unit_hash() {
        let mut prog = empty_program();
        prog.structs.push(StructDecl {
            is_opaque: false,
            models: Vec::new(),
            invariants: Vec::new(),
            is_pub: true,
            crate_name: "ev".to_string(),
            name: "Delta".to_string(),
            fields: vec![("dx".to_string(), Type::I64)],
            defaults: vec![Some(int_expr(0))],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });
        prog.enums.push(EnumDecl {
            is_pub: true,
            crate_name: "ev".to_string(),
            name: "Event".to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Idle".to_string(),
                    discriminant: 0,
                    payload: None,
                },
                EnumVariantDecl {
                    name: "Move".to_string(),
                    discriminant: 1,
                    payload: Some(Type::Struct("Delta".to_string())),
                },
            ],
            span: sp(),
            type_params: Vec::new(),
            mono_origin: None,
        });

        let deps = BTreeMap::new();
        let base_abi = crate_abi_hash("ev", &prog, &deps, None);

        // 1. Changing a variant's payload type MUST change crate_abi_hash.
        let mut prog_diff_payload = prog.clone();
        prog_diff_payload.enums[0].variants[1].payload = Some(Type::I64);
        assert_ne!(
            base_abi,
            crate_abi_hash("ev", &prog_diff_payload, &deps, None),
            "changing enum variant payload type must invalidate crate_abi_hash"
        );

        // 2. Removing a variant's payload MUST change crate_abi_hash.
        let mut prog_no_payload = prog.clone();
        prog_no_payload.enums[0].variants[1].payload = None;
        assert_ne!(
            base_abi,
            crate_abi_hash("ev", &prog_no_payload, &deps, None),
            "removing enum variant payload must invalidate crate_abi_hash"
        );

        // 3. Editing a struct transitively referenced by an enum variant payload MUST invalidate
        // BOTH crate_abi_hash and proof_unit_hash!
        let make_matcher = |bind_name: &str, callee_in_payload: &str| {
            let mut f = sample_fn(
                "ev",
                true,
                "handle",
                vec![
                    Stmt {
                        kind: StmtKind::Let {
                            name: "ev_val".to_string(),
                            ownership: Ownership::Copy,
                            ty: Type::Enum("Event".to_string()),
                            refinement: None,
                            value: Expr {
                                kind: ExprKind::EnumVariant {
                                    enum_name: "Event".to_string(),
                                    variant: "Move".to_string(),
                                    payload: Some(Box::new(Expr {
                                        kind: ExprKind::StructLit {
                                            name: "Delta".to_string(),
                                            fields: vec![(
                                                "dx".to_string(),
                                                Expr {
                                                    kind: ExprKind::Call {
                                                        callee: callee_in_payload.to_string(),
                                                        args: vec![var_expr("x")],
                                                        type_args: Vec::new(),
                                                    },
                                                    span: sp(),
                                                },
                                            )],
                                            type_args: Vec::new(),
                                        },
                                        span: sp(),
                                    })),
                                    type_args: Vec::new(),
                                },
                                span: sp(),
                            },
                        },
                        span: sp(),
                    },
                    Stmt {
                        kind: StmtKind::Match {
                            scrutinee: var_expr("ev_val"),
                            arms: vec![
                                MatchArm {
                                    pattern: Some(Expr {
                                        kind: ExprKind::EnumVariant {
                                            enum_name: "Event".to_string(),
                                            variant: "Move".to_string(),
                                            payload: None,
                                            type_args: Vec::new(),
                                        },
                                        span: sp(),
                                    }),
                                    binding: Some(bind_name.to_string()),
                                    body: vec![Stmt {
                                        kind: StmtKind::Return(Expr {
                                            kind: ExprKind::FieldAccess(
                                                Box::new(var_expr(bind_name)),
                                                "dx".to_string(),
                                            ),
                                            span: sp(),
                                        }),
                                        span: sp(),
                                    }],
                                },
                                MatchArm {
                                    pattern: None,
                                    binding: None,
                                    body: vec![Stmt {
                                        kind: StmtKind::Return(int_expr(0)),
                                        span: sp(),
                                    }],
                                },
                            ],
                        },
                        span: sp(),
                    },
                ],
            );
            f.params[0].refinement = None;
            f
        };

        let helper = sample_fn(
            "ev",
            false,
            "compute_dx",
            vec![Stmt {
                kind: StmtKind::Return(var_expr("x")),
                span: sp(),
            }],
        );
        prog.functions.push(helper);

        let f1 = make_matcher("d", "compute_dx");
        let f2 = make_matcher("renamed_delta", "compute_dx");
        let f3 = make_matcher("d", "fs.read");

        // Alpha-renaming MatchArm.binding MUST preserve proof_unit_hash!
        assert_eq!(
            proof_unit_hash(&f1, &prog),
            proof_unit_hash(&f2, &prog),
            "MatchArm.binding must be alpha-normalized"
        );
        // Changing payload expression MUST invalidate proof_unit_hash!
        assert_ne!(proof_unit_hash(&f1, &prog), proof_unit_hash(&f3, &prog));
        // collect_fn_callees MUST collect callees inside EnumVariant.payload!
        assert_eq!(collect_fn_callees(&f1), vec!["compute_dx".to_string()]);

        // Transitive edit of struct referenced ONLY via enum variant payload MUST invalidate proof_unit_hash!
        let mut only_enum_fn = sample_fn(
            "ev",
            true,
            "inspect",
            vec![Stmt {
                kind: StmtKind::Return(int_expr(0)),
                span: sp(),
            }],
        );
        only_enum_fn.params[0].ty = Type::Enum("Event".to_string());
        only_enum_fn.params[0].refinement = None;

        let h_enum_base = proof_unit_hash(&only_enum_fn, &prog);
        let mut prog_struct_edit = prog.clone();
        prog_struct_edit.structs[0].fields[0].1 = Type::U8;
        assert_ne!(
            h_enum_base,
            proof_unit_hash(&only_enum_fn, &prog_struct_edit),
            "editing struct transitively referenced by enum variant payload must invalidate proof_unit_hash"
        );
        assert_ne!(
            base_abi,
            crate_abi_hash("ev", &prog_struct_edit, &deps, None),
            "editing struct transitively referenced by pub enum payload must invalidate crate_abi_hash"
        );
    }

    #[test]
    fn fs_and_net_namespaces_recognized_as_builtins() {
        assert!(is_builtin_callee("fs.open"));
        assert!(is_builtin_callee("fs.read"));
        assert!(is_builtin_callee("fs.write"));
        assert!(is_builtin_callee("fs.close"));
        assert!(is_builtin_callee("net.socket"));
        assert!(is_builtin_callee("net.connect"));
        assert!(is_builtin_callee("net.send"));
        assert!(is_builtin_callee("net.recv"));
        assert!(is_builtin_callee("io.println"));
        assert!(is_builtin_callee("os.syscall6"));
        assert!(is_builtin_callee("mem.alloc"));
        assert!(is_builtin_callee("str.len"));
        assert!(is_builtin_callee("clock.now_ns"));
        assert!(is_builtin_callee("hw.rdtsc"));
        assert!(is_builtin_callee("slice.len"));
        assert!(is_builtin_callee("min"));
        assert!(!is_builtin_callee("user_fn"));
        assert!(!is_builtin_callee("fs_custom"));
        assert!(!is_builtin_callee("net_custom"));

        // Verify fs.* and net.* are hashed as builtins, never UNRESOLVED, and remain distinct.
        let make_call = |callee: &str| {
            sample_fn(
                "sys",
                false,
                "run",
                vec![Stmt {
                    kind: StmtKind::Return(Expr {
                        kind: ExprKind::Call {
                            callee: callee.to_string(),
                            args: vec![int_expr(1)],
                            type_args: Vec::new(),
                        },
                        span: sp(),
                    }),
                    span: sp(),
                }],
            )
        };
        let f_fs = make_call("fs.open");
        let f_net = make_call("net.connect");
        let empty = empty_program();
        assert_ne!(
            proof_unit_hash(&f_fs, &empty),
            proof_unit_hash(&f_net, &empty)
        );
    }

    #[test]
    fn crate_proof_cache_rejects_traversal_in_clear_and_count_verified() {
        let dir = unique_temp_dir("crate_cache_traversal");
        // Seed a sentinel file and `.ok` file directly in `dir` so `dir/crates/..` resolves to `dir`.
        let sentinel = dir.join("keep_me.ok");
        fs::write(&sentinel, "sentinel").expect("write sentinel");
        fs::create_dir_all(dir.join("crates")).expect("create crates dir");

        let evil = CrateProofCache::new(&dir, "..");
        assert_eq!(
            evil.count_verified(),
            0,
            "unsafe crate_name must return 0 without inspecting parent dir"
        );
        let err = evil
            .clear()
            .expect_err("clear() with '..' must fail with InvalidInput");
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
        assert!(dir.exists(), "parent dir must not be deleted");
        assert!(
            sentinel.is_file(),
            "sentinel file in parent dir must remain intact"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(unix)]
    #[test]
    fn proof_cache_save_propagates_permission_denied_instead_of_would_block() {
        use std::os::unix::fs::PermissionsExt;

        let dir = unique_temp_dir("proof_cache_ro");
        let dir_str = dir.to_str().expect("utf-8 temp dir");

        let mut cache = ProofCache::load(dir_str);
        cache.mark_verified("h_ro".to_string());

        // Make cache directory read-only so creating proofs.db.lock fails with PermissionDenied.
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o555)).expect("chmod 0555");
        let res = cache.save();
        // Restore write permission immediately before assertions so cleanup always succeeds.
        let _ = fs::set_permissions(&dir, fs::Permissions::from_mode(0o755));

        let err = res.expect_err("save in read-only directory must fail");
        assert_eq!(
            err.kind(),
            io::ErrorKind::PermissionDenied,
            "must return PermissionDenied instead of masking as WouldBlock"
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn proof_cache_save_recovers_stale_lockfile() {
        let dir = unique_temp_dir("proof_cache_stale_lock");
        let dir_str = dir.to_str().expect("utf-8 temp dir");

        let lock_path = dir.join("proofs.db.lock");
        let lock_file = fs::File::create(&lock_path).expect("create stale lockfile");
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(60);
        lock_file
            .set_modified(old_time)
            .expect("backdate stale lockfile mtime");
        drop(lock_file);

        let mut cache = ProofCache::load(dir_str);
        cache.mark_verified("h_recovered".to_string());
        cache
            .save()
            .expect("save must recover lockfile older than 30s");

        assert!(
            !lock_path.exists(),
            "lockfile guard must clean up lockfile after save"
        );
        let reloaded = ProofCache::load(dir_str);
        assert!(reloaded.is_verified("h_recovered"));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn proof_cache_load_empty_dir_does_not_target_root_proofs_db() {
        let cache = ProofCache::load("");
        assert_ne!(cache.path, "/proofs.db");
        assert_eq!(cache.path, "proofs.db");
    }

    #[test]
    fn test_fn_decreases_affects_contract_and_proof_hash() {
        let mut prog = empty_program();
        prog.consts.push(ConstDecl {
            is_pub: false,
            crate_name: "term".to_string(),
            name: "DEC_OFFSET".to_string(),
            ty: Type::I64,
            value: int_expr(1),
            span: sp(),
        });

        let make_fn = |param_name: &str, decreases: Option<Expr>| {
            let mut f = sample_fn(
                "term",
                true,
                "countdown",
                vec![Stmt {
                    kind: StmtKind::Return(var_expr(param_name)),
                    span: sp(),
                }],
            );
            f.params[0].name = param_name.to_string();
            f.decreases = decreases;
            f
        };

        let f_none = make_fn("x", None);
        let f_dec_x = make_fn("x", Some(var_expr("x")));
        let f_dec_x_plus_1 = make_fn(
            "x",
            Some(binop_expr(BinOp::Add, var_expr("x"), int_expr(1))),
        );
        let f_dec_renamed = make_fn("n", Some(var_expr("n")));
        let f_dec_const = make_fn(
            "x",
            Some(binop_expr(
                BinOp::Add,
                var_expr("x"),
                var_expr("DEC_OFFSET"),
            )),
        );

        let cap = cap_policy_hash(None);
        let deps = BTreeMap::from([("core".to_string(), sha256_hex(b"abi-v1"))]);

        assert_ne!(contract_hash(&f_none), contract_hash(&f_dec_x));
        assert_ne!(contract_hash(&f_dec_x), contract_hash(&f_dec_x_plus_1));

        assert_ne!(
            proof_unit_hash(&f_none, &prog),
            proof_unit_hash(&f_dec_x, &prog)
        );
        assert_ne!(
            proof_unit_hash_v2(&f_none, &prog, "linux-x64", &cap, &deps),
            proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps)
        );
        assert_ne!(
            proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps),
            proof_unit_hash_v2(&f_dec_x_plus_1, &prog, "linux-x64", &cap, &deps)
        );

        assert_eq!(contract_hash(&f_dec_x), contract_hash(&f_dec_renamed));
        assert_eq!(
            proof_unit_hash(&f_dec_x, &prog),
            proof_unit_hash(&f_dec_renamed, &prog)
        );
        assert_eq!(
            proof_unit_hash_v2(&f_dec_x, &prog, "linux-x64", &cap, &deps),
            proof_unit_hash_v2(&f_dec_renamed, &prog, "linux-x64", &cap, &deps)
        );

        let mut prog_base = prog.clone();
        prog_base.functions.push(f_dec_const.clone());
        let mut prog_const_changed = prog_base.clone();
        prog_const_changed.consts[0].value = int_expr(2);

        assert_ne!(
            proof_unit_hash_v2(&f_dec_const, &prog_base, "linux-x64", &cap, &deps),
            proof_unit_hash_v2(&f_dec_const, &prog_const_changed, "linux-x64", &cap, &deps)
        );
        assert_ne!(
            crate_abi_hash("term", &prog_base, &deps, None),
            crate_abi_hash("term", &prog_const_changed, &deps, None)
        );
    }
}

#[cfg(test)]
mod phase2_tests {
    use super::*;
    use word_parse::parser::Parser;

    fn parse(src: &str) -> Program {
        word_parse::lexer::tokenize(src)
            .and_then(|tokens| Parser::new(tokens).parse_program())
            .unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
    }

    fn unit(src: &str) -> String {
        let prog = parse(src);
        let f = prog
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main");
        proof_unit_hash(f, &prog)
    }

    fn abi(src: &str) -> String {
        crate_abi_hash("", &parse(src), &BTreeMap::new(), None)
    }

    fn contract(src: &str) -> String {
        contract_hash(&parse(src).functions[0])
    }

    fn assert_all_distinct(hashes: &[String]) {
        let set: BTreeSet<&String> = hashes.iter().collect();
        assert_eq!(set.len(), hashes.len(), "{hashes:?}");
    }

    #[test]
    fn ownership_and_numeric_types_are_distinct() {
        let mut hashes = vec![
            contract("fn f(x: i64) { }"),
            contract("fn f(own x: i64) { }"),
            contract("fn f(view x: i64) { }"),
            contract("fn f(inout x: i64) { }"),
        ];
        for ty in [
            "u8", "i8", "i16", "i32", "u16", "u32", "u64", "usize", "f32", "f64",
        ] {
            hashes.push(contract(&format!("fn f(x: {ty}) {{ }}")));
        }
        assert_all_distinct(&hashes);
    }

    #[test]
    fn generic_signature_parts_are_distinct() {
        assert_all_distinct(&[
            contract("fn f<T>(x: T) -> T { ret x; }"),
            contract("fn f<U>(x: U) -> U { ret x; }"),
            contract("fn f<T, U>(x: T) -> T { ret x; }"),
            contract("struct T { a: i64 } fn f(x: T) -> T { ret x; }"),
            contract("struct Pair<A, B> { a: A, b: B } fn f(x: Pair<i64, u8>) { }"),
            contract("struct Pair<A, B> { a: A, b: B } fn f(x: Pair<u8, i64>) { }"),
        ]);
        let base = parse("fn f() { }").functions.remove(0);
        let mut mono = base.clone();
        mono.mono_origin = Some("g".to_string());
        let mut exported = base.clone();
        exported.is_extern_c = true;
        assert_all_distinct(&[
            contract_hash(&base),
            contract_hash(&mono),
            contract_hash(&exported),
        ]);
    }

    #[test]
    fn float_bits_casts_and_type_args_change_unit_hash() {
        let body = |e: &str| {
            unit(&format!(
                "struct P<T> {{ a: T }} enum E<T> {{ V(T) }} fn g<T>(x: T) -> T {{ ret x; }} \
                 fn main() {{ let a = {e}; }}"
            ))
        };
        assert_all_distinct(&[
            body("1.0"),
            body("1.5"),
            body("1"),
            body("1 as i32"),
            body("1 as u32"),
            body("g(1)"),
            body("g::<i64>(1)"),
            body("g::<u8>(1)"),
            body("P { a: 1 }"),
            body("P::<i64> { a: 1 }"),
            body("E::V(1)"),
            body("E::<i64>::V(1)"),
        ]);
    }

    #[test]
    fn extern_signature_and_effects_change_caller_hash() {
        let src = |sig: &str| {
            format!("extern \"C\" fn c{sig}; fn main() eff {{ ffi }} {{ let a = 1; c(a); }}")
        };
        assert_all_distinct(&[
            unit(&src("(x: i64)")),
            unit(&src("(x: i32)")),
            unit(&src("(x: i64) -> i32")),
            unit(&src("(x: i64) eff { io }")),
            unit("fn main() eff { ffi } { let a = 1; c(a); }"),
        ]);
        assert_eq!(unit(&src("(x: i64)")), unit(&src("(renamed: i64)")));
    }

    #[test]
    fn extern_param_type_fields_change_caller_hash() {
        let src = |field: &str| {
            format!(
                "struct S {{ a: {field} }} extern \"C\" fn c(view s: S); \
                 fn main() eff {{ ffi }} {{ c(x); }}"
            )
        };
        assert_ne!(unit(&src("i64")), unit(&src("i32")));
    }

    #[test]
    fn drop_decl_and_transitive_fields_change_unit_hash() {
        let src = |inner: &str, drop: &str| {
            format!(
                "struct Inner {{ a: {inner} }} struct Outer {{ i: Inner }} {drop} \
                 fn make() -> Outer {{ ret make(); }} fn main() {{ let o = make(); }}"
            )
        };
        let drop = "drop Inner(s) { let k = s.a; }";
        assert_all_distinct(&[
            unit(&src("i64", "")),
            unit(&src("i64", drop)),
            unit(&src("u8", drop)),
            unit(&src("i64", "drop Inner(s) eff { io } { let k = s.a; }")),
            unit(&src("i64", "drop Inner(s) { let k = s.a; let j = k; }")),
        ]);
        assert_eq!(
            unit(&src("i64", drop)),
            unit(&src("i64", "drop Inner(me) { let z = me.a; }"))
        );
        assert_eq!(
            unit(&src("i64", drop)),
            unit(&src(
                "i64",
                &format!("{drop} struct Z {{ q: i64 }} drop Z(z) {{ }}")
            ))
        );
    }

    #[test]
    fn drop_body_dependencies_change_unit_hash() {
        let src = |sig: &str, field: &str| {
            format!(
                "struct Log {{ n: {field} }} struct R {{ a: i64 }} \
                 extern \"C\" fn release{sig}; \
                 drop R(s) eff {{ ffi }} {{ let l = Log {{ n: 1 }}; release(s.a); }} \
                 fn main() {{ let r = R {{ a: 1 }}; }}"
            )
        };
        assert_all_distinct(&[
            unit(&src("(x: i64)", "i64")),
            unit(&src("(x: i32)", "i64")),
            unit(&src("(x: i64)", "u8")),
        ]);
    }

    #[test]
    fn enum_payload_of_mentioned_type_changes_unit_hash() {
        let src = |payload: &str| {
            format!("enum E {{ V({payload}) }} struct W {{ e: E }} fn main(view w: W) {{ }}")
        };
        assert_ne!(unit(&src("i64")), unit(&src("u64")));
    }

    #[test]
    fn abi_covers_pub_externs_and_generic_bodies() {
        assert_all_distinct(&[
            abi("pub extern \"C\" fn c(x: i64);"),
            abi("pub extern \"C\" fn c(x: i32);"),
            abi("pub extern \"C\" fn c(x: i64) eff { io };"),
            abi(""),
        ]);
        let generic = |body: &str, helper: &str| {
            abi(&format!(
                "fn h<T>(x: T) -> T {{ {helper} }} pub fn g<T>(x: T) -> T {{ {body} }}"
            ))
        };
        let base = generic("ret h(x);", "ret x;");
        assert_ne!(base, generic("let y = x; ret h(y);", "ret x;"));
        assert_ne!(base, generic("ret h(x);", "let y = x; ret y;"));
        assert_eq!(
            abi("pub fn f(x: i64) -> i64 { ret x; }"),
            abi("pub fn f(x: i64) -> i64 { let y = x; ret y; }")
        );
    }

    #[test]
    fn abi_covers_drops_of_pub_types() {
        let concrete = |eff: &str, body: &str| {
            abi(&format!(
                "pub struct S {{ a: i64 }} drop S(s) {eff} {{ {body} }}"
            ))
        };
        assert_ne!(concrete("", ""), abi("pub struct S { a: i64 }"));
        assert_ne!(concrete("", ""), concrete("eff { io }", ""));
        assert_eq!(concrete("", ""), concrete("", "let k = s.a;"));

        let generic = |body: &str| {
            abi(&format!(
                "pub struct S<T> {{ a: T }} drop S<T>(s) {{ {body} }}"
            ))
        };
        assert_ne!(generic(""), generic("let k = s.a;"));
        assert_eq!(generic("let k = s.a;"), {
            abi("pub struct S<T> { a: T } drop S<T>(me) { let z = me.a; }")
        });
    }

    #[test]
    fn collect_fn_callees_sees_through_casts() {
        let prog = parse("fn main() { let a = g(1) as i32; }");
        assert_eq!(
            collect_fn_callees(&prog.functions[0]),
            vec!["g".to_string()]
        );
    }

    fn with_ret(src: &str, ownership: Ownership) -> Program {
        let mut prog = parse(src);
        prog.functions[0].ret_ownership = ownership;
        prog
    }

    fn main_unit(prog: &Program) -> String {
        let f = prog
            .functions
            .iter()
            .find(|f| f.name == "main")
            .expect("main");
        proof_unit_hash(f, prog)
    }

    #[test]
    fn opacity_and_invariants_change_unit_and_abi_hashes() {
        let decls = [
            "pub struct S { a: i64, b: i64 }",
            "pub opaque struct S { a: i64, b: i64 }",
            "pub opaque struct S { a: i64, b: i64 } inv a >= 0",
            "pub opaque struct S { a: i64, b: i64 } inv a >= 1",
            "pub opaque struct S { a: i64, b: i64 } inv b >= 0",
            "pub opaque struct S { a: i64, b: i64 } inv a >= 0 inv a <= b",
        ];
        let user = "fn main(view s: S) { let x = s.a; }";
        let units: Vec<String> = decls
            .iter()
            .map(|d| unit(&format!("{d} {user}")))
            .collect();
        assert_all_distinct(&units);
        let abis: Vec<String> = decls.iter().map(|d| abi(d)).collect();
        assert_all_distinct(&abis);
        assert_eq!(abi(decls[2]), abi(decls[2]));
    }

    #[test]
    fn invariants_of_nested_private_structs_reach_dependents() {
        let src = |inv: &str| {
            format!(
                "opaque struct Inner {{ n: i64 }} inv {inv} \
                 pub struct Outer {{ i: Inner }} \
                 pub fn get(view o: Outer) -> i64 {{ ret o.i.n; }} \
                 fn main(view o: Outer) {{ let x = get(o); }}"
            )
        };
        assert_ne!(unit(&src("n >= 0")), unit(&src("n >= 1")));
        assert_ne!(abi(&src("n >= 0")), abi(&src("n >= 1")));
    }

    #[test]
    fn ret_ownership_changes_contract_abi_and_caller_hashes() {
        let src = "struct S { a: i64 } \
                   pub fn at(view s: S) -> i64 { ret s.a; } \
                   fn main(view s: S) { let x = at(s); }";
        let progs = [Ownership::Copy, Ownership::View, Ownership::Inout].map(|o| with_ret(src, o));
        assert_all_distinct(&progs.each_ref().map(|p| contract_hash(&p.functions[0])));
        assert_all_distinct(&progs.each_ref().map(main_unit));
        assert_all_distinct(
            &progs
                .each_ref()
                .map(|p| crate_abi_hash("", p, &BTreeMap::new(), None)),
        );
    }

    #[test]
    fn mem_intrinsic_type_args_change_hashes() {
        let sized = |ty: &str| unit(&format!("fn main() {{ let n = mem.size_of::<{ty}>(); }}"));
        assert_all_distinct(&[sized("i64"), sized("i32"), sized("u8")]);

        let templ = |ty: &str| {
            abi(&format!(
                "pub fn f<T>(v: i64) -> i64 {{ ret mem.size_of::<{ty}>(); }}"
            ))
        };
        assert_ne!(templ("i64"), templ("i32"));

        let nested = |inv: &str| {
            unit(&format!(
                "opaque struct S {{ a: i64 }} inv {inv} \
                 fn main() {{ let n = mem.size_of::<S>(); }}"
            ))
        };
        assert_ne!(nested("a >= 0"), nested("a >= 1"));
    }

    #[test]
    fn thread_spawn_depends_on_the_spawned_function_contract() {
        let src = |req: &str, body: &str, call: &str| {
            format!(
                "fn work(a: i64) -> i64 req {req} {{ ret {body}; }} \
                 fn main() eff {{ thread, mem }} {{ let t = {call}; }}"
            )
        };
        let spawn = "thread.spawn(work, 1)";
        let prog = parse(&src("a >= 0", "a", spawn));
        let main = prog.functions.iter().find(|f| f.name == "main").unwrap();
        assert_eq!(
            collect_fn_callees(main),
            vec!["thread.spawn".to_string(), "work".to_string()]
        );
        assert_ne!(
            unit(&src("a >= 0", "a", spawn)),
            unit(&src("a >= 1", "a", spawn))
        );
        assert_eq!(
            unit(&src("a >= 0", "a", spawn)),
            unit(&src("a >= 0", "0", spawn))
        );

        let plain = "other(work)";
        assert_eq!(
            unit(&src("a >= 0", "a", plain)),
            unit(&src("a >= 1", "a", plain))
        );
    }

    #[test]
    fn thread_spawn_records_a_qualified_target() {
        let prog = parse("fn main() eff { thread, mem } { let t = thread.spawn(m::work, 1); }");
        assert_eq!(
            collect_fn_callees(&prog.functions[0]),
            vec!["m::work".to_string(), "thread.spawn".to_string()]
        );
    }

    #[test]
    fn phase3_builtins_are_recognised_exactly() {
        for name in [
            "mem.size_of",
            "mem.take",
            "mem.copy",
            "mem.put",
            "mem.place",
            "mem.slice",
            "mem.move_bytes",
            "rt.trap",
            "atomic.load",
            "atomic.store",
            "atomic.cas",
            "atomic.fetch_add",
            "thread.spawn",
            "thread.join",
            "os.exit",
            "os.env",
            "os.env_len",
            "old",
        ] {
            assert!(is_builtin_callee(name), "{name}");
        }
        for name in [
            "rt.halt",
            "atomic.swap",
            "thread.kill",
            "olden",
            "thread::spawn",
        ] {
            assert!(!is_builtin_callee(name), "{name}");
        }
    }

    #[test]
    fn program_index_matches_direct_hash_and_distinguishes_data_model() {
        let mut src = String::new();
        for i in 0..200 {
            src.push_str(&format!("fn f{i}(x: i64) -> i64 {{ ret x + {i}; }}\n"));
        }
        let prog = parse(&src);
        let idx = ProgramIndex::new(&prog);
        let deps = BTreeMap::new();
        for f in &prog.functions[..5] {
            assert_eq!(idx.proof_unit_hash(f), proof_unit_hash(f, &prog));
            assert_eq!(
                idx.proof_unit_hash_v2(f, "linux-x64", "cap", &deps),
                proof_unit_hash_v2(f, &prog, "linux-x64", "cap", &deps)
            );
            assert_ne!(
                idx.proof_unit_hash_v2(f, "linux-x64", "cap", &deps),
                idx.proof_unit_hash_v2(f, "wasm32", "cap", &deps)
            );
        }
        assert_eq!(target_data_model("wasm32"), "ptr32");
        assert_eq!(target_data_model("linux-x64"), "ptr64");
    }

    #[test]
    fn iface_bounds_and_impls_invalidate_contract_abi_and_proof_hashes() {
        let bound_src = |bound: &str| {
            format!(
                "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64; }}\n\
                 pub iface Eq {{ fn eq(view self, view o: Self) -> bool; }}\n\
                 pub fn f<T: {bound}>(view x: T) -> i64 {{ ret 0; }}"
            )
        };
        let p_ord = parse(&bound_src("Ord"));
        let p_eq = parse(&bound_src("Eq"));
        assert_ne!(contract_hash(&p_ord.functions[0]), contract_hash(&p_eq.functions[0]));
        assert_ne!(
            crate_abi_hash("", &p_ord, &BTreeMap::new(), None),
            crate_abi_hash("", &p_eq, &BTreeMap::new(), None)
        );
        assert_ne!(
            proof_unit_hash(&p_ord.functions[0], &p_ord),
            proof_unit_hash(&p_eq.functions[0], &p_eq)
        );

        let iface_src = |ens: &str| {
            format!(
                "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64 ens {ens}; }}\n\
                 pub fn main<T: Ord>(view a: T, view b: T) -> i64 {{ ret 0; }}"
            )
        };
        assert_ne!(abi(&iface_src("ret >= -1")), abi(&iface_src("ret >= 0")));
        assert_ne!(unit(&iface_src("ret >= -1")), unit(&iface_src("ret >= 0")));

        let impl_src = |extra: &str| {
            format!(
                "pub iface Ord {{ fn cmp(view self, view o: Self) -> i64; }}\n\
                 {extra}"
            )
        };
        assert_ne!(
            abi(&impl_src("")),
            abi(&impl_src("impl Ord for i64 { fn cmp(view self, view o: i64) -> i64 { ret 0; } }"))
        );
    }

    #[test]
    fn gate_v7_callee_summary_and_ifexpr_local_hash_invalidation() {
        let p_ro1 = parse(
            "fn g(a: Slice<u8>) -> Slice<u8> { ret a; }\n\
             fn main(a: Slice<u8>) -> i64 { let s = g(a); ret s.len; }",
        );
        let p_ro2 = parse(
            "fn g(a: Slice<u8>) -> Slice<u8> { ret \"abcdef\"; }\n\
             fn main(a: Slice<u8>) -> i64 { let s = g(a); ret s.len; }",
        );
        assert_ne!(
            proof_unit_hash(&p_ro1.functions[1], &p_ro1),
            proof_unit_hash(&p_ro2.functions[1], &p_ro2),
            "callee returning rodata must invalidate caller proof hash"
        );

        let p_rec1 = parse(
            "fn g(n: i64) -> i64 { ret 0; }\n\
             fn f(n: i64) -> i64 { ret g(n); }",
        );
        let p_rec2 = parse(
            "fn g(n: i64) -> i64 { ret f(n); }\n\
             fn f(n: i64) -> i64 { ret g(n); }",
        );
        assert_ne!(
            proof_unit_hash(&p_rec1.functions[1], &p_rec1),
            proof_unit_hash(&p_rec2.functions[1], &p_rec2),
            "callee forming mutual recursion SCC must invalidate caller proof hash"
        );

        let p_if1 = Parser::new(
            word_parse::lexer::tokenize("fn f(c: bool) -> i64 { let a = 1; ret if c { let y = 2; y } else { 0 }; }").unwrap(),
        )
        .parse_program_raw()
        .unwrap();
        let p_if2 = Parser::new(
            word_parse::lexer::tokenize("fn f(c: bool) -> i64 { let a = 1; ret if c { let y = 2; a } else { 0 }; }").unwrap(),
        )
        .parse_program_raw()
        .unwrap();
        assert_ne!(
            proof_unit_hash(&p_if1.functions[0], &p_if1),
            proof_unit_hash(&p_if2.functions[0], &p_if2),
            "IfExpr inner local must not collide with outer local $l0"
        );
    }

    #[test]
    fn gate_v8_hir_summary_cache_invalidation() {
        let p_drop1 = parse(
            "struct Buf { ptr: Slice<u8> }\n\
             drop Buf(b) eff { mem } { mem.free(b.ptr); }\n\
             fn mid(p: Slice<u8>) -> i64 eff { mem } { ret p.len; }\n\
             fn caller(p: Slice<u8>) -> i64 eff { mem } { let _ = mid(p); ret p.len; }",
        );
        let p_drop2 = parse(
            "struct Buf { ptr: Slice<u8> }\n\
             drop Buf(b) eff { mem } { mem.free(b.ptr); }\n\
             fn mid(p: Slice<u8>) -> i64 eff { mem } { let b = Buf { ptr: p }; ret 0; }\n\
             fn caller(p: Slice<u8>) -> i64 eff { mem } { let _ = mid(p); ret p.len; }",
        );
        assert_ne!(
            proof_unit_hash(&p_drop1.functions[1], &p_drop1),
            proof_unit_hash(&p_drop2.functions[1], &p_drop2),
            "callee freeing param via Drop must invalidate caller proof hash"
        );

        let p_ro1 = parse(
            "struct Pair { x: Slice<u8>, y: Slice<u8> }\n\
             fn poison(p: Pair) -> i64 { p.x = \"ro\"; ret 0; }\n\
             fn mid(p: Pair) -> i64 { let r = poison(p); ret r; }\n\
             fn caller(p: Pair) -> i64 { let _ = mid(p); ret 0; }",
        );
        let p_ro2 = parse(
            "struct Pair { x: Slice<u8>, y: Slice<u8> }\n\
             fn poison(p: Pair) -> i64 { p.y = \"ro\"; ret 0; }\n\
             fn mid(p: Pair) -> i64 { let r = poison(p); ret r; }\n\
             fn caller(p: Pair) -> i64 { let _ = mid(p); ret 0; }",
        );
        assert_ne!(
            proof_unit_hash(&p_ro1.functions[2], &p_ro1),
            proof_unit_hash(&p_ro2.functions[2], &p_ro2),
            "callee writing RO slice to d.x vs d.y via let-call must produce distinct caller hash"
        );
    }
}
