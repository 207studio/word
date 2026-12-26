use std::collections::BTreeMap;

use word_ast::ast::{Span, Type};
use word_ast::sourcemap::SourceMap;

use super::errors::span_error;
use super::symbols::{LocalCrateSymbols, RawSymKind, SymVis, TypeVis};
use crate::graph::CrateSpec;
use crate::{PkgError, PkgErrorCode};

#[derive(Clone, Copy)]
pub(super) struct PubItem<'a> {
    pub(super) name: &'a str,
    pub(super) kind: &'a str,
    pub(super) spec: &'a CrateSpec,
    pub(super) local: &'a LocalCrateSymbols,
    pub(super) type_vis: &'a TypeVis,
    pub(super) const_vis: &'a SymVis,
    pub(super) fn_vis: &'a SymVis,
    pub(super) source_map: &'a SourceMap,
}

impl PubItem<'_> {
    pub(super) fn check_type(&self, ty: &Type, span: Span) -> Result<(), PkgError> {
        check_type_visibility_for_pub(
            ty,
            self.name,
            self.kind,
            span,
            self.spec,
            self.type_vis,
            self.source_map,
        )
    }
}

pub(super) fn check_type_visibility_for_pub(
    ty: &Type,
    pub_item_name: &str,
    pub_item_kind: &str,
    span: Span,
    spec: &CrateSpec,
    type_vis: &BTreeMap<String, (String, String, bool, RawSymKind)>,
    source_map: &SourceMap,
) -> Result<(), PkgError> {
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
        | Type::Infer => Ok(()),
        Type::Generic { name, args } => {
            for t in args.iter().chain([&Type::Struct(name.clone())]) {
                check_type_visibility_for_pub(
                    t,
                    pub_item_name,
                    pub_item_kind,
                    span,
                    spec,
                    type_vis,
                    source_map,
                )?;
            }
            Ok(())
        }
        Type::Array(elem, _) | Type::Slice(elem) | Type::NamedArray(elem, _) => {
            check_type_visibility_for_pub(
                elem,
                pub_item_name,
                pub_item_kind,
                span,
                spec,
                type_vis,
                source_map,
            )
        }
        Type::Struct(mangled) | Type::Enum(mangled) | Type::Resource { name: mangled, .. } => {
            if let Some((owner_crate, orig_name, is_pub, _)) = type_vis.get(mangled) {
                if !is_pub {
                    return Err(span_error(
                        PkgErrorCode::PrivateInPublic,
                        format!(
                            "public {} '{}' exposes private type '{}' from crate '{}'",
                            pub_item_kind, pub_item_name, orig_name, owner_crate
                        ),
                        &spec.name,
                        span,
                        source_map,
                        &format!(
                            "mark '{}' as `pub` in crate '{}' or make '{}' private",
                            orig_name, owner_crate, pub_item_name
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}
