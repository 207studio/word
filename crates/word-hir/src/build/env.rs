use std::collections::HashMap;

use word_ast::ast::{Bound, IfaceDecl, Program, Type};

use crate::const_eval::{ConstTable, ConstVal};
use crate::hir::{HirEnum, HirResource, HirStruct};
use crate::ids::{DefId, DefKind, DefTable};
use crate::ty::HirTy;
use crate::typeck::{self, substitute, zip_subst};

pub(crate) struct Sig<'p> {
    pub decl: Option<&'p word_ast::FnDecl>,
    pub source_params: &'p [word_ast::Param],
    pub effects: &'p [String],
    pub type_params: Vec<String>,
    pub params: Vec<HirTy>,
    pub ret: HirTy,
}

pub(crate) struct Method {
    pub def: DefId,
    pub owner: String,
}

pub(crate) struct Env<'p> {
    pub(super) proof_calls: std::cell::RefCell<Vec<(DefId, DefId, word_ast::Span)>>,
    pub(super) tries: std::cell::OnceCell<super::try_plan::TryContext>,
    pub program: &'p Program,
    pub refinements: std::cell::RefCell<crate::RefinementIndex>,
    pub defs: DefTable,
    pub consts: ConstTable,
    pub structs: Vec<HirStruct>,
    pub enums: Vec<HirEnum>,
    pub resources: Vec<HirResource>,
    pub sigs: HashMap<DefId, Sig<'p>>,
    pub const_types: HashMap<DefId, HirTy>,
    pub methods: HashMap<&'p str, Vec<Method>>,
    pub ifaces: HashMap<DefId, &'p IfaceDecl>,
}

fn by_def<T>(items: &[T], id: DefId, def: impl Fn(&T) -> DefId) -> Option<&T> {
    let index = items.binary_search_by_key(&id, def).ok()?;
    items.get(index)
}

fn mark_params(ty: &Type, params: &[String]) -> Type {
    let inner = |t: &Type| Box::new(mark_params(t, params));
    match ty {
        Type::Struct(n) | Type::Enum(n) if params.contains(n) => Type::TypeParam(n.clone()),
        Type::Array(e, n) => Type::Array(inner(e), *n),
        Type::NamedArray(e, n) => Type::NamedArray(inner(e), n.clone()),
        Type::Slice(e) => Type::Slice(inner(e)),
        Type::Generic { name, args } => Type::Generic {
            name: name.clone(),
            args: args.iter().map(|a| mark_params(a, params)).collect(),
        },
        other => other.clone(),
    }
}

impl Env<'_> {
    pub(super) fn resolve_spec(
        &self,
        ty: &Type,
        owner: &str,
        params: &[String],
    ) -> Result<HirTy, String> {
        HirTy::from_ast(&mark_params(ty, params), owner, &self.defs, &self.consts)
    }

    pub(super) fn model(&self, base: &HirTy, field: &str) -> Option<&crate::hir::HirModel> {
        let HirTy::Struct(id, _) = base else {
            return None;
        };
        self.struct_of(*id)?.models.iter().find(|m| m.name == field)
    }

    pub(crate) fn resolve(
        &self,
        ty: &Type,
        crate_name: &str,
        type_params: &[String],
    ) -> Result<HirTy, String> {
        if type_params.is_empty() {
            return HirTy::from_decl(ty, crate_name, &self.defs, &self.consts);
        }
        HirTy::from_decl(
            &mark_params(ty, type_params),
            crate_name,
            &self.defs,
            &self.consts,
        )
    }

    pub(crate) fn struct_of(&self, id: DefId) -> Option<&HirStruct> {
        by_def(&self.structs, id, |s| s.def)
    }

    pub(crate) fn enum_of(&self, id: DefId) -> Option<&HirEnum> {
        by_def(&self.enums, id, |e| e.def)
    }

    pub(crate) fn field_ty(&self, base: &HirTy, field: &str) -> Option<HirTy> {
        match base {
            HirTy::Struct(id, args) => {
                let decl = self.struct_of(*id)?;
                let ty = decl
                    .fields
                    .iter()
                    .find(|(name, _)| name == field)
                    .map(|(_, ty)| ty)
                    .or_else(|| decl.models.iter().find(|m| m.name == field).map(|m| &m.ty))?;
                Some(substitute(ty, &zip_subst(&decl.type_params, args)))
            }
            HirTy::Slice(_) if field == "len" || field == "ptr" => Some(HirTy::I64),
            HirTy::Array(..) if field == "len" => Some(HirTy::I64),
            _ => None,
        }
    }

    pub(crate) fn payload_ty(&self, scrutinee: &HirTy, variant: &str) -> Option<HirTy> {
        let HirTy::Enum(id, args) = scrutinee else {
            return None;
        };
        self.enum_of(*id)?.payload_ty(args, variant)
    }

    pub(crate) fn enum_named(&self, context: &str, name: &str) -> HirTy {
        self.defs
            .lookup(DefKind::Enum, context, name)
            .map_or_else(|| typeck::unknown(name), |id| HirTy::Enum(id, Vec::new()))
    }

    pub(crate) fn resource_named(&self, context: &str, name: &str, state: &str) -> HirTy {
        self.defs
            .lookup(DefKind::Resource, context, name)
            .map_or_else(
                || typeck::unknown(name),
                |def| HirTy::Resource {
                    def,
                    state: state.to_string(),
                },
            )
    }

    pub(crate) fn const_type(&self, id: DefId, declared: &Type, is_str: bool) -> HirTy {
        if is_str {
            return typeck::bytes();
        }
        let entry = self.defs.get(id);
        let declared = self
            .resolve(declared, &entry.crate_name, &[])
            .ok()
            .filter(|t| !typeck::is_unknown(t));
        let ty = declared.unwrap_or_else(|| {
            match self
                .consts
                .values
                .get(&crate::ids::canonical_key(&entry.crate_name, &entry.name))
            {
                Some(ConstVal::Bool(_)) => HirTy::Bool,
                Some(ConstVal::Float(_)) => HirTy::F64,
                _ => HirTy::I64,
            }
        });
        typeck::widen(ty)
    }

    pub(crate) fn bound_method<'a>(
        &self,
        context: &str,
        bounds: &'a [(String, Vec<Bound>)],
        param: &str,
        method: &str,
    ) -> Option<(DefId, &'a [Type])> {
        let (_, list) = bounds.iter().find(|(name, _)| name == param)?;
        list.iter().filter_map(Bound::interface).find_map(|bound| {
            let id = self.defs.lookup(DefKind::Iface, context, &bound.iface)?;
            let decl = self.ifaces.get(&id)?;
            decl.methods
                .iter()
                .any(|m| m.name == method)
                .then_some((id, bound.args.as_slice()))
        })
    }
}
