use std::collections::HashSet;
use word_ast::ast::{Program, Type};

use crate::const_eval::ConstTable;
use crate::ids::{DefId, DefKind, DefTable};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum HirTy {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
    Unit,
    Array(Box<HirTy>, usize),
    Slice(Box<HirTy>),
    Seq(Box<HirTy>),
    Map(Box<HirTy>, Box<HirTy>),
    Struct(DefId, Vec<HirTy>),
    Enum(DefId, Vec<HirTy>),
    Resource { def: DefId, state: String },
    TypeParam(String),
    Unknown(String),
}

impl HirTy {
    pub fn is_scalar(&self) -> bool {
        matches!(
            self,
            HirTy::I8
                | HirTy::I16
                | HirTy::I32
                | HirTy::I64
                | HirTy::U8
                | HirTy::U16
                | HirTy::U32
                | HirTy::U64
                | HirTy::Usize
                | HirTy::F32
                | HirTy::F64
                | HirTy::Bool
                | HirTy::Unit
        )
    }

    pub fn from_ast(
        ty: &Type,
        context_crate: &str,
        defs: &DefTable,
        consts: &ConstTable,
    ) -> Result<Self, String> {
        if let Type::Generic { name, args } = ty {
            let element = |t| Self::from_decl(t, context_crate, defs, consts).map(Box::new);
            if defs.lookup_type(context_crate, name).is_none() {
                match (name.as_str(), args.as_slice()) {
                    ("Seq", [t]) => return Ok(Self::Seq(element(t)?)),
                    ("Map", [k, v]) => return Ok(Self::Map(element(k)?, element(v)?)),
                    _ => {}
                }
            }
        }
        Self::from_decl(ty, context_crate, defs, consts)
    }

    pub(crate) fn from_decl(
        ty: &Type,
        context_crate: &str,
        defs: &DefTable,
        consts: &ConstTable,
    ) -> Result<Self, String> {
        Ok(match ty {
            Type::I8 => HirTy::I8,
            Type::I16 => HirTy::I16,
            Type::I32 => HirTy::I32,
            Type::I64 => HirTy::I64,
            Type::U8 => HirTy::U8,
            Type::U16 => HirTy::U16,
            Type::U32 => HirTy::U32,
            Type::U64 => HirTy::U64,
            Type::Usize => HirTy::Usize,
            Type::F32 => HirTy::F32,
            Type::F64 => HirTy::F64,
            Type::Bool => HirTy::Bool,
            Type::Unit => HirTy::Unit,
            Type::Array(e, n) => HirTy::Array(
                Box::new(Self::from_decl(e, context_crate, defs, consts)?),
                *n,
            ),
            Type::NamedArray(e, name) => {
                let len = consts
                    .get_usize(context_crate, name)
                    .ok_or_else(|| format!("unresolved array length constant `{}`", name))?;
                HirTy::Array(
                    Box::new(Self::from_decl(e, context_crate, defs, consts)?),
                    len,
                )
            }
            Type::Slice(e) => {
                HirTy::Slice(Box::new(Self::from_decl(e, context_crate, defs, consts)?))
            }
            Type::Struct(name) => match defs.lookup(DefKind::Struct, context_crate, name) {
                Some(id) => HirTy::Struct(id, Vec::new()),
                None => match defs.lookup(DefKind::Enum, context_crate, name) {
                    Some(id) => HirTy::Enum(id, Vec::new()),
                    None => HirTy::Unknown(name.clone()),
                },
            },
            Type::Enum(name) => match defs.lookup(DefKind::Enum, context_crate, name) {
                Some(id) => HirTy::Enum(id, Vec::new()),
                None => HirTy::Unknown(name.clone()),
            },
            Type::Resource { name, state } => {
                match defs.lookup(DefKind::Resource, context_crate, name) {
                    Some(def) => HirTy::Resource {
                        def,
                        state: state.clone(),
                    },
                    None => HirTy::Unknown(format!("{}@{}", name, state)),
                }
            }
            Type::Generic { name, args } => {
                let mut hargs = Vec::with_capacity(args.len());
                for a in args {
                    hargs.push(Self::from_decl(a, context_crate, defs, consts)?);
                }
                if let Some(id) = defs.lookup(DefKind::Struct, context_crate, name) {
                    HirTy::Struct(id, hargs)
                } else if let Some(id) = defs.lookup(DefKind::Enum, context_crate, name) {
                    HirTy::Enum(id, hargs)
                } else {
                    HirTy::Unknown(name.clone())
                }
            }
            Type::TypeParam(p) => HirTy::TypeParam(p.clone()),
            Type::Infer => HirTy::Unknown("_".to_string()),
        })
    }

    pub fn to_ast(&self, defs: &DefTable) -> Type {
        self.to_ast_with_names(&|id| defs.get(id).name.clone())
    }

    pub fn to_ast_in(&self, defs: &DefTable, owner: &str) -> Type {
        self.to_ast_with_names(&|id| {
            let entry = defs.get(id);
            if entry.crate_name == owner || defs.lookup(entry.kind, owner, &entry.name) == Some(id)
            {
                entry.name.clone()
            } else {
                crate::canonical_key(&entry.crate_name, &entry.name)
            }
        })
    }

    pub(crate) fn diagnostic_name(&self, defs: &DefTable) -> String {
        self.to_ast_with_names(&|id| {
            let name = &defs.get(id).name;
            name.rsplit_once("__")
                .map_or(name.as_str(), |(_, short)| short)
                .to_owned()
        })
        .display()
    }

    fn to_ast_with_names(&self, name_of: &impl Fn(DefId) -> String) -> Type {
        let named = |id: &DefId, args: &[HirTy], nominal: fn(String) -> Type| {
            let name = name_of(*id);
            if args.is_empty() {
                nominal(name)
            } else {
                Type::Generic {
                    name,
                    args: args.iter().map(|a| a.to_ast_with_names(name_of)).collect(),
                }
            }
        };
        match self {
            HirTy::I8 => Type::I8,
            HirTy::I16 => Type::I16,
            HirTy::I32 => Type::I32,
            HirTy::I64 => Type::I64,
            HirTy::U8 => Type::U8,
            HirTy::U16 => Type::U16,
            HirTy::U32 => Type::U32,
            HirTy::U64 => Type::U64,
            HirTy::Usize => Type::Usize,
            HirTy::F32 => Type::F32,
            HirTy::F64 => Type::F64,
            HirTy::Bool => Type::Bool,
            HirTy::Unit => Type::Unit,
            HirTy::Array(e, n) => Type::Array(Box::new(e.to_ast_with_names(name_of)), *n),
            HirTy::Slice(e) => Type::Slice(Box::new(e.to_ast_with_names(name_of))),
            HirTy::Seq(e) => Type::Generic {
                name: "Seq".into(),
                args: vec![e.to_ast_with_names(name_of)],
            },
            HirTy::Map(k, v) => Type::Generic {
                name: "Map".into(),
                args: vec![k.to_ast_with_names(name_of), v.to_ast_with_names(name_of)],
            },
            HirTy::Struct(id, args) => named(id, args, Type::Struct),
            HirTy::Enum(id, args) => named(id, args, Type::Enum),
            HirTy::Resource { def, state } => Type::Resource {
                name: name_of(*def),
                state: state.clone(),
            },
            HirTy::TypeParam(p) => Type::TypeParam(p.clone()),
            HirTy::Unknown(_) => Type::Infer,
        }
    }

    pub fn is_public(&self, defs: &DefTable) -> bool {
        match self {
            HirTy::Array(e, _) | HirTy::Slice(e) => e.is_public(defs),
            HirTy::Struct(id, args) | HirTy::Enum(id, args) => {
                defs.get(*id).vis.is_pub() && args.iter().all(|a| a.is_public(defs))
            }
            HirTy::Resource { def, .. } => defs.get(*def).vis.is_pub(),
            HirTy::Unknown(_) | HirTy::Seq(_) | HirTy::Map(..) => false,
            _ => true,
        }
    }

    pub fn contains_slice_or_tp(
        &self,
        program: &Program,
        defs: &DefTable,
        consts: &ConstTable,
        visiting: &mut HashSet<DefId>,
        depth: usize,
    ) -> bool {
        if depth > 32 {
            return true;
        }
        match self {
            HirTy::Slice(_) | HirTy::TypeParam(_) => true,
            HirTy::Array(e, _) => {
                e.contains_slice_or_tp(program, defs, consts, visiting, depth + 1)
            }
            HirTy::Struct(id, args) => {
                if args
                    .iter()
                    .any(|a| a.contains_slice_or_tp(program, defs, consts, visiting, depth + 1))
                {
                    return true;
                }
                if !visiting.insert(*id) {
                    return false;
                }
                let entry = defs.get(*id);
                let hit = program
                    .structs
                    .iter()
                    .find(|s| s.name == entry.name && s.crate_name == entry.crate_name)
                    .is_some_and(|s| {
                        s.fields.iter().any(|(_, ft)| {
                            HirTy::from_ast(ft, &s.crate_name, defs, consts)
                                .map(|ht| {
                                    ht.contains_slice_or_tp(
                                        program,
                                        defs,
                                        consts,
                                        visiting,
                                        depth + 1,
                                    )
                                })
                                .unwrap_or(true)
                        })
                    });
                visiting.remove(id);
                hit
            }
            HirTy::Enum(id, args) => {
                if args
                    .iter()
                    .any(|a| a.contains_slice_or_tp(program, defs, consts, visiting, depth + 1))
                {
                    return true;
                }
                if !visiting.insert(*id) {
                    return false;
                }
                let entry = defs.get(*id);
                let hit = program
                    .enums
                    .iter()
                    .find(|e| e.name == entry.name && e.crate_name == entry.crate_name)
                    .is_some_and(|e| {
                        e.variants
                            .iter()
                            .filter_map(|v| v.payload.as_ref())
                            .any(|pt| {
                                HirTy::from_ast(pt, &e.crate_name, defs, consts)
                                    .map(|ht| {
                                        ht.contains_slice_or_tp(
                                            program,
                                            defs,
                                            consts,
                                            visiting,
                                            depth + 1,
                                        )
                                    })
                                    .unwrap_or(true)
                            })
                    });
                visiting.remove(id);
                hit
            }
            _ => false,
        }
    }
}
