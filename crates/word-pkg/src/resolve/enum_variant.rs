use word_ast::ast::{is_builtin_os_result_enum, ExprKind, Span};

use super::errors::span_error;
use super::symbols::{mangle, RawSymKind};
use super::types::ResolveCtx;
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

impl<'a> ResolveCtx<'a> {
    pub(super) fn resolve_enum_path(
        &self,
        enum_name: &mut String,
        variant: &str,
        is_bare: bool,
        allow_expanded_mangled: bool,
        span: Span,
    ) -> Result<Option<ExprKind>, PkgError> {
        if enum_name.is_empty() {
            return Ok(None);
        }
        self.reject_ambiguous_path_head(enum_name, variant, span)?;
        // Case 1: 3-segment path `crate_ident::EnumName::Variant`
        if let Some((crate_part, orig_enum)) = enum_name.split_once("::") {
            let mangled = self.resolve_crate_enum_path(crate_part, orig_enum, variant, span)?;
            *enum_name = mangled;
            return Ok(None);
        }

        // Built-in OS handle Result enums (`FileResult`, `TcpListenerResult`, `TcpStreamResult`)
        if is_builtin_os_result_enum(enum_name.as_str()) {
            if variant != "Ok" && variant != "Err" {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("built-in enum '{}' has no variant '{}'", enum_name, variant),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use `Ok` or `Err`",
                ));
            }
            return Ok(None);
        }

        // Case 2a: Local enum `EnumName::Variant`
        if let Some((_, variants)) = self.local.enums.get(enum_name.as_str()) {
            if !variants.contains(variant) {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("enum '{}' has no variant '{}'", enum_name, variant),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the enum variant spelling",
                ));
            }
            *enum_name = mangle(&self.spec.ident, enum_name);
            return Ok(None);
        }

        if self.resolve_imported_enum(enum_name, variant, span)? {
            return Ok(None);
        }

        // Case 2c: Qualified cross-crate constant `crate_ident::CONST_NAME`
        // (`word-ast` parses two-segment `a::b` without `(` as `EnumVariant { enum_name: "a", variant: "b", payload: None }`).
        let norm_head = normalize_crate_ident(enum_name);
        if is_bare
            && (norm_head == self.spec.ident || self.graph.resolve_crate_name(enum_name).is_some())
        {
            return self
                .resolve_qualified_value(enum_name, variant, span)
                .map(Some);
        }

        // Private enum in wildcard-imported dep?
        if let Some(dep_crate) = self
            .find_private_in_wildcards(enum_name, |cat| cat.enums.get(enum_name.as_str()).copied())
        {
            return Err(self.vis_denied(&dep_crate, enum_name, span));
        }

        self.resolve_mangled_enum(enum_name, variant, allow_expanded_mangled, span)?;
        Ok(None)
    }

    fn resolve_crate_enum_path(
        &self,
        crate_part: &str,
        orig_enum: &str,
        variant: &str,
        span: Span,
    ) -> Result<String, PkgError> {
        let target_crate = self.resolve_target_crate(crate_part, span)?;
        if target_crate == self.spec.name {
            let Some((_, variants)) = self.local.enums.get(orig_enum) else {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!(
                        "enum '{}' not found in crate '{}'",
                        orig_enum, self.spec.name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the enum name",
                ));
            };
            if !variants.contains(variant) {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("enum '{}' has no variant '{}'", orig_enum, variant),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the enum variant spelling",
                ));
            }
            return Ok(mangle(&self.spec.ident, orig_enum));
        }
        let target_cat = &self.raw_catalogs[&target_crate];
        if let Some(&is_pub) = target_cat.enums.get(orig_enum) {
            if !is_pub {
                return Err(self.vis_denied(&target_crate, orig_enum, span));
            }
            let (mangled, variants) = &self.exports[&target_crate].pub_enums[orig_enum];
            if !variants.contains(variant) {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!(
                        "enum '{}::{}' has no variant '{}'",
                        crate_part, orig_enum, variant
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the enum variant spelling",
                ));
            }
            return Ok(mangled.clone());
        }
        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("enum '{}' not found in crate '{}'", orig_enum, target_crate),
            &self.spec.name,
            span,
            self.source_map,
            &format!("check public enums in crate '{}'", target_crate),
        ))
    }

    fn resolve_imported_enum(
        &self,
        enum_name: &mut String,
        variant: &str,
        span: Span,
    ) -> Result<bool, PkgError> {
        if let Some(entries) = self.scope.explicit.get(enum_name.as_str()) {
            if let Some((dep_crate, orig_enum, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Enum)
            {
                if dep_crate == &self.spec.name {
                    let (_, variants) = &self.local.enums[orig_enum];
                    if !variants.contains(variant) {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("enum '{}' has no variant '{}'", orig_enum, variant),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "check the enum variant spelling",
                        ));
                    }
                    *enum_name = mangle(&self.spec.ident, orig_enum);
                    return Ok(true);
                }
                let (mangled, variants) = &self.exports[dep_crate].pub_enums[orig_enum];
                if !variants.contains(variant) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("enum '{}' has no variant '{}'", orig_enum, variant),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "check the enum variant spelling",
                    ));
                }
                *enum_name = mangled.clone();
                return Ok(true);
            }
        }
        if let Some(cands) = self.scope.wildcard.get(enum_name.as_str()) {
            let enum_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Enum)
                .collect();
            if enum_cands.len() == 1 {
                let (dep_crate, orig_enum, _) = enum_cands[0];
                let (mangled, variants) = &self.exports[dep_crate].pub_enums[orig_enum];
                if !variants.contains(variant) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("enum '{}' has no variant '{}'", orig_enum, variant),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "check the enum variant spelling",
                    ));
                }
                *enum_name = mangled.clone();
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn resolve_qualified_value(
        &self,
        enum_name: &str,
        variant: &str,
        span: Span,
    ) -> Result<ExprKind, PkgError> {
        let target_crate = self.resolve_target_crate(enum_name, span)?;
        let catalog = &self.raw_catalogs[&target_crate];
        if !catalog.consts.contains_key(variant) && catalog.fns.contains_key(variant) {
            let mut name = format!("{enum_name}::{variant}");
            self.resolve_callee(&mut name, span, false)?;
            return Ok(ExprKind::Var(name));
        }
        if target_crate == self.spec.name {
            if self.local.consts.contains_key(variant) {
                let mangled = mangle(&self.spec.ident, variant);
                return Ok(ExprKind::Var(mangled));
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!(
                    "const '{}' not found in crate '{}'",
                    variant, self.spec.name
                ),
                &self.spec.name,
                span,
                self.source_map,
                "check the constant name",
            ));
        }
        if let Some(&is_pub) = catalog.consts.get(variant) {
            if !is_pub {
                return Err(self.vis_denied(&target_crate, variant, span));
            }
            let mangled = self.exports[&target_crate].pub_consts[variant].clone();
            return Ok(ExprKind::Var(mangled));
        }
        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("const '{}' not found in crate '{}'", variant, target_crate),
            &self.spec.name,
            span,
            self.source_map,
            &format!("check public constants in crate '{}'", target_crate),
        ))
    }

    fn resolve_mangled_enum(
        &self,
        enum_name: &str,
        variant: &str,
        allow_expanded_mangled: bool,
        span: Span,
    ) -> Result<(), PkgError> {
        // Anti-spoofing & expanded `pub type` refinement handling for mangled enum names.
        if let Some((owner_crate, orig_enum, is_pub, RawSymKind::Enum)) =
            self.type_vis.get(enum_name)
        {
            self.verify_mangled_crate_access(owner_crate, orig_enum, *is_pub, span)?;
            if !allow_expanded_mangled && owner_crate != &self.spec.name {
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled enum '{}' directly",
                        enum_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_enum,
                        variant,
                        self.graph.crates[owner_crate].ident,
                        orig_enum
                    ),
                ));
            }
            let variants_opt = if owner_crate == &self.spec.name {
                self.local.enums.get(orig_enum.as_str()).map(|(_, v)| v)
            } else {
                self.exports
                    .get(owner_crate.as_str())
                    .and_then(|exp| exp.pub_enums.get(orig_enum.as_str()))
                    .map(|(_, v)| v)
            };
            if let Some(variants) = variants_opt {
                if !variants.contains(variant) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("enum '{}' has no variant '{}'", orig_enum, variant),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "check the enum variant spelling",
                    ));
                }
                return Ok(());
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unresolved enum or crate path '{}::{}'", enum_name, variant),
            &self.spec.name,
            span,
            self.source_map,
            "declare the enum locally, import it via `use`, or add the crate to `deps`",
        ))
    }
}
