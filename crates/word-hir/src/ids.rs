use std::collections::{BTreeMap, HashMap};
use word_ast::ast::{builtin_os_resources, builtin_os_result_enums, Program, ResourceDecl, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CrateId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LocalId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Visibility {
    Private,
    Public,
}

impl Visibility {
    pub fn from_bool(is_pub: bool) -> Self {
        if is_pub {
            Self::Public
        } else {
            Self::Private
        }
    }

    pub fn is_pub(self) -> bool {
        matches!(self, Self::Public)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DefKind {
    Struct,
    Enum,
    Resource,
    TypeAlias,
    Const,
    Fn,
    ExternFn,
    Iface,
    IfaceMethod,
    IfaceImpl,
    Drop,
}

#[derive(Debug, Clone)]
pub struct DefEntry {
    pub id: DefId,
    pub owner_crate: CrateId,
    pub crate_name: String,
    pub name: String,
    pub vis: Visibility,
    pub kind: DefKind,
    pub span: Span,
}

#[derive(Debug, Default, Clone)]
pub struct DefTable {
    crates: Vec<String>,
    crate_ids: HashMap<String, CrateId>,
    entries: Vec<DefEntry>,
    by_kind_name: HashMap<(DefKind, String), Vec<DefId>>,
    by_kind_crate_name: HashMap<(DefKind, CrateId, String), DefId>,
    pub fn_defs: BTreeMap<String, DefId>,
    pub struct_defs: BTreeMap<String, DefId>,
    pub enum_defs: BTreeMap<String, DefId>,
    pub resource_defs: BTreeMap<String, DefId>,
    pub iface_defs: BTreeMap<String, DefId>,
}

impl DefTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern_crate(&mut self, name: &str) -> CrateId {
        if let Some(&id) = self.crate_ids.get(name) {
            return id;
        }
        let id = CrateId(self.crates.len() as u32);
        self.crates.push(name.to_string());
        self.crate_ids.insert(name.to_string(), id);
        id
    }

    pub fn crate_name(&self, id: CrateId) -> &str {
        self.crates.get(id.0 as usize).map_or("", String::as_str)
    }

    pub fn crate_id(&self, name: &str) -> Option<CrateId> {
        self.crate_ids.get(name).copied()
    }

    pub fn insert(
        &mut self,
        crate_name: &str,
        name: &str,
        vis: Visibility,
        kind: DefKind,
        span: Span,
    ) -> DefId {
        let owner_crate = self.intern_crate(crate_name);
        let id = DefId(self.entries.len() as u32);
        self.entries.push(DefEntry {
            id,
            owner_crate,
            crate_name: crate_name.to_string(),
            name: name.to_string(),
            vis,
            kind,
            span,
        });
        self.by_kind_name
            .entry((kind, name.to_string()))
            .or_default()
            .push(id);
        self.by_kind_crate_name
            .entry((kind, owner_crate, name.to_string()))
            .or_insert(id);
        let key = canonical_key(crate_name, name);
        match kind {
            DefKind::Fn | DefKind::ExternFn => {
                self.fn_defs.entry(key).or_insert(id);
                self.fn_defs.entry(name.to_string()).or_insert(id);
            }
            DefKind::Struct => {
                self.struct_defs.entry(key).or_insert(id);
                self.struct_defs.entry(name.to_string()).or_insert(id);
            }
            DefKind::Enum => {
                self.enum_defs.entry(key).or_insert(id);
                self.enum_defs.entry(name.to_string()).or_insert(id);
            }
            DefKind::Resource => {
                self.resource_defs.entry(key).or_insert(id);
                self.resource_defs.entry(name.to_string()).or_insert(id);
            }
            DefKind::Iface => {
                self.iface_defs.entry(key).or_insert(id);
                self.iface_defs.entry(name.to_string()).or_insert(id);
            }
            _ => {}
        }
        id
    }

    pub fn get(&self, id: DefId) -> &DefEntry {
        &self.entries[id.0 as usize]
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn lookup_exact(&self, kind: DefKind, context_crate: &str, name: &str) -> Option<DefId> {
        if let Some((c, short)) = name.split_once("::") {
            if let Some(cid) = self.crate_id(c) {
                if let Some(&id) = self.by_kind_crate_name.get(&(kind, cid, short.to_string())) {
                    return Some(id);
                }
            }
            let mangled = name.replace("::", "__");
            if let Some(ids) = self.by_kind_name.get(&(kind, mangled)) {
                if ids.len() == 1 {
                    return Some(ids[0]);
                }
            }
        }
        if let Some(cid) = self.crate_id(context_crate) {
            if let Some(&id) = self.by_kind_crate_name.get(&(kind, cid, name.to_string())) {
                return Some(id);
            }
        }
        if let Some(ids) = self.by_kind_name.get(&(kind, name.to_string())) {
            if ids.len() == 1 {
                return Some(ids[0]);
            }
            if let Some(&same) = ids
                .iter()
                .find(|&&id| self.get(id).crate_name == context_crate)
            {
                return Some(same);
            }
        }
        None
    }

    fn lookup_prefixed(&self, kind: DefKind, context_crate: &str, name: &str) -> Option<DefId> {
        if context_crate.is_empty() || name.contains("__") {
            return None;
        }
        let cid = self.crate_id(context_crate)?;
        let prefixed = format!("{}__{}", context_crate.replace('-', "_"), name);
        self.by_kind_crate_name.get(&(kind, cid, prefixed)).copied()
    }

    pub fn lookup(&self, kind: DefKind, context_crate: &str, name: &str) -> Option<DefId> {
        self.lookup_exact(kind, context_crate, name)
            .or_else(|| self.lookup_prefixed(kind, context_crate, name))
    }

    pub fn lookup_type(&self, context_crate: &str, name: &str) -> Option<DefId> {
        self.lookup(DefKind::Struct, context_crate, name)
            .or_else(|| self.lookup(DefKind::Enum, context_crate, name))
            .or_else(|| self.lookup(DefKind::Resource, context_crate, name))
    }

    pub fn lookup_fn(&self, context_crate: &str, name: &str) -> Option<DefId> {
        self.lookup_exact(DefKind::Fn, context_crate, name)
            .or_else(|| self.lookup_exact(DefKind::ExternFn, context_crate, name))
            .or_else(|| self.lookup_prefixed(DefKind::Fn, context_crate, name))
            .or_else(|| self.lookup_prefixed(DefKind::ExternFn, context_crate, name))
    }

    pub(crate) fn ids_of_kind(&self, kind: DefKind) -> Vec<DefId> {
        self.entries
            .iter()
            .filter(|e| e.kind == kind)
            .map(|e| e.id)
            .collect()
    }

    pub(crate) fn declares_type(program: &Program, name: &str) -> bool {
        program.structs.iter().any(|s| s.name == name)
            || program.enums.iter().any(|e| e.name == name)
            || program.resources.iter().any(|r| r.name == name)
            || program.type_aliases.iter().any(|a| a.name == name)
    }

    fn add_builtins(&mut self, program: &Program) {
        for e in builtin_os_result_enums() {
            if !Self::declares_type(program, &e.name) {
                self.insert("", &e.name, Visibility::Public, DefKind::Enum, e.span);
            }
        }
        let mut resources = builtin_os_resources();
        resources.push(builtin_thread_resource());
        for r in resources {
            if !Self::declares_type(program, &r.name) {
                self.insert("", &r.name, Visibility::Public, DefKind::Resource, r.span);
            }
        }
    }

    pub fn from_program(program: &Program) -> Self {
        let mut t = Self::new();
        for s in &program.structs {
            t.insert(
                &s.crate_name,
                &s.name,
                Visibility::from_bool(s.is_pub),
                DefKind::Struct,
                s.span,
            );
        }
        for e in &program.enums {
            t.insert(
                &e.crate_name,
                &e.name,
                Visibility::from_bool(e.is_pub),
                DefKind::Enum,
                e.span,
            );
        }
        for r in &program.resources {
            t.insert(
                &r.crate_name,
                &r.name,
                Visibility::from_bool(r.is_pub),
                DefKind::Resource,
                r.span,
            );
        }
        for a in &program.type_aliases {
            t.insert(
                &a.crate_name,
                &a.name,
                Visibility::from_bool(a.is_pub),
                DefKind::TypeAlias,
                a.span,
            );
        }
        for c in &program.consts {
            t.insert(
                &c.crate_name,
                &c.name,
                Visibility::from_bool(c.is_pub),
                DefKind::Const,
                c.span,
            );
        }
        for i in &program.ifaces {
            t.insert(
                &i.crate_name,
                &i.name,
                Visibility::from_bool(i.is_pub),
                DefKind::Iface,
                i.span,
            );
        }
        for f in &program.functions {
            t.insert(
                &f.crate_name,
                &f.name,
                Visibility::from_bool(f.is_pub),
                DefKind::Fn,
                f.span,
            );
        }
        for e in &program.extern_fns {
            t.insert(
                &e.crate_name,
                &e.name,
                Visibility::from_bool(e.is_pub),
                DefKind::ExternFn,
                e.span,
            );
        }
        for imp in &program.iface_impls {
            let label = format!("impl {} for {}", imp.iface_name, imp.target_base);
            t.insert(
                &imp.crate_name,
                &label,
                Visibility::Public,
                DefKind::IfaceImpl,
                imp.span,
            );
        }
        for d in &program.drops {
            t.insert(
                &d.crate_name,
                &d.type_name,
                Visibility::Public,
                DefKind::Drop,
                d.span,
            );
        }
        t.add_builtins(program);
        for iface in &program.ifaces {
            for method in &iface.methods {
                t.insert(
                    &iface.crate_name,
                    &format!("{}.{}", iface.name, method.name),
                    Visibility::from_bool(iface.is_pub),
                    DefKind::IfaceMethod,
                    method.span,
                );
            }
        }
        t
    }
}

pub(crate) fn builtin_thread_resource() -> ResourceDecl {
    ResourceDecl {
        is_pub: true,
        crate_name: String::new(),
        name: "Thread".to_string(),
        states: vec!["Running".to_string(), "Joined".to_string()],
        span: Span::new(0, 0),
    }
}

pub fn canonical_key(crate_name: &str, name: &str) -> String {
    if crate_name.is_empty() || name.contains("::") {
        name.to_string()
    } else {
        format!("{}::{}", crate_name, name)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HirExprId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HirStmtId(pub usize);
