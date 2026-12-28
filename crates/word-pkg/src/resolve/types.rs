use std::collections::{BTreeMap, BTreeSet};

use word_ast::ast::{is_builtin_os_resource, is_builtin_os_result_enum, Bound, Span, Type};
use word_ast::sourcemap::SourceMap;

use super::errors::span_error;
use super::pub_vis::check_type_visibility_for_pub;
use super::symbols::{
    mangle, FileScope, LocalCrateSymbols, RawCatalog, RawSymKind, ResolvedExports,
};
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{PkgError, PkgErrorCode};

#[derive(Clone, Copy)]
pub(super) struct ResolveCtx<'a> {
    pub(super) proof: bool,
    pub(super) lemmas: &'a BTreeSet<String>,
    pub(super) spec: &'a CrateSpec,
    pub(super) scope: &'a FileScope,
    pub(super) file_scopes: &'a [FileScope],
    pub(super) local: &'a LocalCrateSymbols,
    pub(super) graph: &'a WorkspaceGraph,
    pub(super) raw_catalogs: &'a BTreeMap<String, RawCatalog>,
    pub(super) exports: &'a BTreeMap<String, ResolvedExports>,
    pub(super) const_values: &'a BTreeMap<String, i128>,
    pub(super) type_vis: &'a BTreeMap<String, (String, String, bool, RawSymKind)>,
    pub(super) const_vis: &'a BTreeMap<String, (String, String, bool)>,
    pub(super) fn_vis: &'a BTreeMap<String, (String, String, bool)>,
    pub(super) source_map: &'a SourceMap,
    pub(super) active_tps: &'a [String],
}

impl<'a> ResolveCtx<'a> {
    pub(super) fn in_proof(self) -> Self {
        Self {
            proof: true,
            ..self
        }
    }

    pub(super) fn resolve_type(&self, ty: &mut Type, span: Span) -> Result<(), PkgError> {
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
                for a in args {
                    self.resolve_type(a, span)?;
                }
                if word_ast::ast::stored_family(name)
                    || self.proof && matches!(name.as_str(), "Seq" | "Map")
                {
                    return Ok(());
                }
                let is_enum = !self.local.has_type_name(name.as_str())
                    && matches!(
                        self.type_vis.get(name.as_str()),
                        Some((_, _, _, RawSymKind::Enum))
                    );
                let mut head = if is_enum {
                    Type::Enum(name.clone())
                } else {
                    Type::Struct(name.clone())
                };
                self.resolve_type(&mut head, span)?;
                match head {
                    Type::Struct(canonical) | Type::Enum(canonical) => {
                        *name = canonical;
                        Ok(())
                    }
                    _ => Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("'{}' does not take type arguments", name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "apply type arguments only to a generic struct or enum",
                    )),
                }
            }
            Type::Array(elem, _) | Type::Slice(elem) => self.resolve_type(elem, span),
            Type::NamedArray(elem, const_name) => {
                self.resolve_type(elem, span)?;
                let mangled_const = self.resolve_const_name(const_name, span)?;
                let val = self.eval_const_len(&mangled_const, const_name, span)?;
                let resolved_elem = elem.clone();
                *ty = Type::Array(resolved_elem, val);
                Ok(())
            }
            Type::Struct(name) => {
                // Local declarations always take precedence over any pre-mangled alias expansion.
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Struct {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not a struct type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid struct type",
                            ));
                        }
                        return Ok(());
                    }
                }
                let resolved = self.resolve_type_name(name, span)?;
                *ty = resolved;
                Ok(())
            }
            Type::Enum(name) => {
                if is_builtin_os_result_enum(name.as_str()) {
                    return Ok(());
                }
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Enum {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not an enum type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid enum type",
                            ));
                        }
                        return Ok(());
                    }
                }
                let resolved = self.resolve_type_name(name, span)?;
                *ty = resolved;
                Ok(())
            }
            Type::Resource { name, state } => {
                if name == "Thread" && !self.local.has_type_name(name) {
                    if state != "Running" && state != "Joined" {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!("unknown state '{}' for built-in resource 'Thread'", state),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "`Thread` has the states `Running` and `Joined`",
                        ));
                    }
                    return Ok(());
                }
                if is_builtin_os_resource(name.as_str()) {
                    if state != "Open" {
                        return Err(span_error(
                            PkgErrorCode::UnresolvedSymbol,
                            format!(
                                "unknown state '{}' for built-in OS handle '{}'",
                                state, name
                            ),
                            &self.spec.name,
                            span,
                            self.source_map,
                            "built-in OS handles only have state `Open`",
                        ));
                    }
                    return Ok(());
                }
                if !self.local.has_type_name(name.as_str()) {
                    if let Some((owner_crate, orig_name, is_pub, kind)) =
                        self.type_vis.get(name.as_str())
                    {
                        self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                        if *kind != RawSymKind::Resource {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("'{}' is not a resource type", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "use a valid resource type",
                            ));
                        }
                        // ALWAYS validate that `state` is in the declared `ResourceDecl.states`!
                        let states_opt = if owner_crate == &self.spec.name {
                            self.local
                                .resources
                                .get(orig_name.as_str())
                                .map(|(_, st)| st)
                        } else {
                            self.exports
                                .get(owner_crate.as_str())
                                .and_then(|exp| exp.pub_resources.get(orig_name.as_str()))
                                .map(|(_, st)| st)
                        };
                        let Some(states) = states_opt else {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("unknown resource '{}'", name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                "declare the resource locally or import it from a declared dependency",
                            ));
                        };
                        if !states.contains(state.as_str()) {
                            return Err(span_error(
                                PkgErrorCode::UnresolvedSymbol,
                                format!("unknown state '{}' for resource '{}'", state, name),
                                &self.spec.name,
                                span,
                                self.source_map,
                                &format!(
                                    "valid states: {}",
                                    states.iter().cloned().collect::<Vec<_>>().join(", ")
                                ),
                            ));
                        }
                        return Ok(());
                    }
                }
                let (mangled, states) = self.resolve_resource_name(name, span)?;
                if !states.contains(state.as_str()) {
                    return Err(span_error(
                        PkgErrorCode::UnresolvedSymbol,
                        format!("unknown state '{}' for resource '{}'", state, name),
                        &self.spec.name,
                        span,
                        self.source_map,
                        &format!(
                            "valid states: {}",
                            states.iter().cloned().collect::<Vec<_>>().join(", ")
                        ),
                    ));
                }
                *name = mangled;
                Ok(())
            }
        }
    }

    pub(super) fn verify_mangled_crate_access(
        &self,
        owner_crate: &str,
        orig_name: &str,
        is_pub: bool,
        span: Span,
    ) -> Result<(), PkgError> {
        if owner_crate == self.spec.name {
            return Ok(());
        }
        if !self.spec.deps.contains(owner_crate) {
            return Err(self.dep_missing_for_crate(owner_crate, span));
        }
        if !is_pub {
            return Err(self.vis_denied(owner_crate, orig_name, span));
        }
        Ok(())
    }

    pub(super) fn dep_missing_for_crate(&self, target_crate: &str, span: Span) -> PkgError {
        span_error(
            PkgErrorCode::DepMissing,
            format!(
                "crate '{}' references '{}' which is not declared in its dependencies",
                self.spec.name, target_crate
            ),
            &self.spec.name,
            span,
            self.source_map,
            &format!(
                "add \"{}\" to `deps` or `[dependencies]` in {}",
                target_crate,
                self.spec.manifest_path.display()
            ),
        )
    }

    pub(super) fn resolve_type_name(&self, raw_name: &str, span: Span) -> Result<Type, PkgError> {
        if word_ast::ast::tuple_arity(raw_name).is_some() {
            return Ok(Type::Struct(raw_name.into()));
        }
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            if sym.contains("::") {
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("invalid qualified type path '{}'", raw_name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use `crate_name::TypeName`",
                ));
            }
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.structs.contains_key(sym) {
                    return Ok(Type::Struct(mangle(&self.spec.ident, sym)));
                }
                if self.local.enums.contains_key(sym) {
                    return Ok(Type::Enum(mangle(&self.spec.ident, sym)));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown type '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the type name spelling",
                ));
            }

            let target_cat = &self.raw_catalogs[&target_crate];
            let target_exp = &self.exports[&target_crate];
            if let Some(&is_pub) = target_cat.structs.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(Type::Struct(target_exp.pub_structs[sym].clone()));
            }
            if let Some(&is_pub) = target_cat.enums.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(Type::Enum(target_exp.pub_enums[sym].0.clone()));
            }
            if let Some(&is_pub) = target_cat.type_aliases.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return self.imported_type(&target_crate, sym, RawSymKind::TypeAlias, span);
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("type '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check the exported types of crate '{}'", target_crate),
            ));
        }

        // Unqualified: local crate takes precedence over wildcard imports.
        if self.local.structs.contains_key(raw_name) {
            return Ok(Type::Struct(mangle(&self.spec.ident, raw_name)));
        }
        if self.local.enums.contains_key(raw_name) {
            return Ok(Type::Enum(mangle(&self.spec.ident, raw_name)));
        }

        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, kind)) = entries.iter().find(|(_, _, k)| {
                matches!(
                    k,
                    RawSymKind::Struct | RawSymKind::Enum | RawSymKind::TypeAlias
                )
            }) {
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
            if let Some((dep_crate, orig_sym, kind)) = entries.first() {
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
        }

        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let type_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| {
                    matches!(
                        k,
                        RawSymKind::Struct | RawSymKind::Enum | RawSymKind::TypeAlias
                    )
                })
                .collect();
            if type_cands.len() == 1 {
                let (dep_crate, orig_sym, kind) = type_cands[0];
                return self.imported_type(dep_crate, orig_sym, *kind, span);
            }
            if type_cands.len() > 1 {
                return Err(span_error(
                    PkgErrorCode::DuplicateSymbol,
                    format!("ambiguous wildcard-imported type '{}'", raw_name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "qualify the type as `crate_name::TypeName`",
                ));
            }
        }

        // Check if it's a private type in a wildcard-imported dep for a helpful E_VISIBILITY_DENIED.
        if let Some(dep_crate) = self.find_private_in_wildcards(raw_name, |cat| {
            cat.structs
                .get(raw_name)
                .copied()
                .or_else(|| cat.enums.get(raw_name).copied())
        }) {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate type names.
        if let Some((owner_crate, orig_name, is_pub, _)) = self.type_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled type '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown type '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "import the type with `use dep_crate::TypeName;` or define it locally",
        ))
    }

    pub(super) fn imported_type(
        &self,
        dep_crate: &str,
        orig_sym: &str,
        kind: RawSymKind,
        span: Span,
    ) -> Result<Type, PkgError> {
        if dep_crate == self.spec.name {
            return match kind {
                RawSymKind::Struct => Ok(Type::Struct(mangle(&self.spec.ident, orig_sym))),
                RawSymKind::Enum => Ok(Type::Enum(mangle(&self.spec.ident, orig_sym))),
                _ => Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("'{}' is not a struct or enum type", orig_sym),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "use a valid type name",
                )),
            };
        }
        let exp = &self.exports[dep_crate];
        match kind {
            RawSymKind::Struct => Ok(Type::Struct(exp.pub_structs[orig_sym].clone())),
            RawSymKind::Enum => Ok(Type::Enum(exp.pub_enums[orig_sym].0.clone())),
            RawSymKind::TypeAlias => {
                let alias = &exp.pub_type_aliases[orig_sym];
                if alias.refinement.is_some() {
                    return Err(span_error(
                        PkgErrorCode::ParseError,
                        format!(
                            "cannot discard the refinement of imported type alias '{orig_sym}'"
                        ),
                        &self.spec.name,
                        span,
                        self.source_map,
                        "use a refined alias on a parameter, local binding, return type or alias",
                    ));
                }
                Ok(alias.base.clone())
            }
            _ => Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("imported symbol '{}' is not a type", orig_sym),
                &self.spec.name,
                span,
                self.source_map,
                "reference a struct, enum, or type alias",
            )),
        }
    }

    pub(super) fn resolve_iface_name(
        &self,
        raw_name: &str,
        span: Span,
    ) -> Result<String, PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.ifaces.contains_key(sym) {
                    return Ok(mangle(&self.spec.ident, sym));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown interface '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the interface name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.ifaces.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(self.exports[&target_crate].pub_ifaces[sym].clone());
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("interface '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check interface declarations in crate '{}'", target_crate),
            ));
        }

        if self.local.ifaces.contains_key(raw_name) {
            return Ok(mangle(&self.spec.ident, raw_name));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Iface)
            {
                if dep_crate == &self.spec.name {
                    return Ok(mangle(&self.spec.ident, orig_sym));
                }
                return Ok(self.exports[dep_crate].pub_ifaces[orig_sym].clone());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let iface_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Iface)
                .collect();
            if iface_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = iface_cands[0];
                return Ok(self.exports[dep_crate].pub_ifaces[orig_sym].clone());
            }
        }
        if let Some(dep_crate) =
            self.find_private_in_wildcards(raw_name, |cat| cat.ifaces.get(raw_name).copied())
        {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }
        if let Some((owner_crate, orig_name, is_pub, RawSymKind::Iface)) =
            self.type_vis.get(raw_name)
        {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled interface '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }
        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown interface '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "declare the interface in this crate or import it with `use dep::Iface;`",
        ))
    }

    pub(super) fn resolve_type_bounds(
        &self,
        bounds: &mut [(String, Vec<Bound>)],
        span: Span,
        owner_is_pub: bool,
        owner_name: &str,
        owner_kind: &str,
    ) -> Result<(), PkgError> {
        for (_, bs) in bounds {
            for bound in bs {
                let resolve = |ty: &mut Type| {
                    self.resolve_type(ty, span)?;
                    if owner_is_pub {
                        check_type_visibility_for_pub(
                            ty,
                            owner_name,
                            owner_kind,
                            span,
                            self.spec,
                            self.type_vis,
                            self.source_map,
                        )?;
                    }
                    Ok::<_, PkgError>(())
                };
                let b = match bound {
                    Bound::Callable(sig) => {
                        for input in &mut sig.inputs {
                            resolve(&mut input.ty)?;
                        }
                        resolve(&mut sig.result.ty)?;
                        continue;
                    }
                    Bound::Interface(b) => b,
                };
                if b.iface != "Copy" {
                    b.iface = self.resolve_iface_name(&b.iface, b.span)?;
                    if owner_is_pub {
                        if let Some((owner_crate, orig_name, is_pub, RawSymKind::Iface)) =
                            self.type_vis.get(&b.iface)
                        {
                            if owner_crate == &self.spec.name && !*is_pub {
                                return Err(span_error(
                                    PkgErrorCode::PrivateInPublic,
                                    format!(
                                        "private interface '{}' cannot appear in public {} '{}'",
                                        orig_name, owner_kind, owner_name
                                    ),
                                    &self.spec.name,
                                    b.span,
                                    self.source_map,
                                    &format!("mark `pub iface {}`", orig_name),
                                ));
                            }
                        }
                    }
                }
                for a in &mut b.args {
                    resolve(a)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn resolve_resource_name(
        &self,
        raw_name: &str,
        span: Span,
    ) -> Result<(String, BTreeSet<String>), PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if let Some((_, states)) = self.local.resources.get(sym) {
                    return Ok((mangle(&self.spec.ident, sym), states.clone()));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown resource '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the resource name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.resources.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                let (mangled, states) = &self.exports[&target_crate].pub_resources[sym];
                return Ok((mangled.clone(), states.clone()));
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("resource '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check resource declarations in crate '{}'", target_crate),
            ));
        }

        if let Some((_, states)) = self.local.resources.get(raw_name) {
            return Ok((mangle(&self.spec.ident, raw_name), states.clone()));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Resource)
            {
                if dep_crate == &self.spec.name {
                    let (_, states) = &self.local.resources[orig_sym];
                    return Ok((mangle(&self.spec.ident, orig_sym), states.clone()));
                }
                let (mangled, states) = &self.exports[dep_crate].pub_resources[orig_sym];
                return Ok((mangled.clone(), states.clone()));
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let res_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Resource)
                .collect();
            if res_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = res_cands[0];
                let (mangled, states) = &self.exports[dep_crate].pub_resources[orig_sym];
                return Ok((mangled.clone(), states.clone()));
            }
        }
        if let Some(dep_crate) =
            self.find_private_in_wildcards(raw_name, |cat| cat.resources.get(raw_name).copied())
        {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate resource names.
        if let Some((owner_crate, orig_name, is_pub, _)) = self.type_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled resource '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown resource '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "declare the resource locally or import it via `use dep_crate::Resource;`",
        ))
    }

    pub(super) fn resolve_const_name(
        &self,
        raw_name: &str,
        span: Span,
    ) -> Result<String, PkgError> {
        if let Some((crate_part, sym)) = raw_name.split_once("::") {
            let target_crate = self.resolve_target_crate(crate_part, span)?;
            if target_crate == self.spec.name {
                if self.local.consts.contains_key(sym) {
                    return Ok(mangle(&self.spec.ident, sym));
                }
                return Err(span_error(
                    PkgErrorCode::UnresolvedSymbol,
                    format!("unknown const '{}' in crate '{}'", sym, self.spec.name),
                    &self.spec.name,
                    span,
                    self.source_map,
                    "check the const name",
                ));
            }
            let target_cat = &self.raw_catalogs[&target_crate];
            if let Some(&is_pub) = target_cat.consts.get(sym) {
                if !is_pub {
                    return Err(self.vis_denied(&target_crate, sym, span));
                }
                return Ok(self.exports[&target_crate].pub_consts[sym].clone());
            }
            return Err(span_error(
                PkgErrorCode::UnresolvedSymbol,
                format!("const '{}' not found in crate '{}'", sym, target_crate),
                &self.spec.name,
                span,
                self.source_map,
                &format!("check const declarations in crate '{}'", target_crate),
            ));
        }

        if self.local.consts.contains_key(raw_name) {
            return Ok(mangle(&self.spec.ident, raw_name));
        }
        if let Some(entries) = self.scope.explicit.get(raw_name) {
            if let Some((dep_crate, orig_sym, _)) =
                entries.iter().find(|(_, _, k)| *k == RawSymKind::Const)
            {
                if dep_crate == &self.spec.name {
                    return Ok(mangle(&self.spec.ident, orig_sym));
                }
                return Ok(self.exports[dep_crate].pub_consts[orig_sym].clone());
            }
        }
        if let Some(cands) = self.scope.wildcard.get(raw_name) {
            let const_cands: Vec<_> = cands
                .iter()
                .filter(|(_, _, k)| *k == RawSymKind::Const)
                .collect();
            if const_cands.len() == 1 {
                let (dep_crate, orig_sym, _) = const_cands[0];
                return Ok(self.exports[dep_crate].pub_consts[orig_sym].clone());
            }
        }
        if let Some(dep_crate) =
            self.find_private_in_wildcards(raw_name, |cat| cat.consts.get(raw_name).copied())
        {
            return Err(self.vis_denied(&dep_crate, raw_name, span));
        }

        // Anti-spoofing: reject direct references to mangled cross-crate constants.
        if let Some((owner_crate, orig_name, is_pub)) = self.const_vis.get(raw_name) {
            if owner_crate != &self.spec.name {
                self.verify_mangled_crate_access(owner_crate, orig_name, *is_pub, span)?;
                return Err(span_error(
                    PkgErrorCode::VisibilityDenied,
                    format!(
                        "cannot reference internal mangled constant '{}' directly",
                        raw_name
                    ),
                    &self.spec.name,
                    span,
                    self.source_map,
                    &format!(
                        "use '{}::{}' or `use {}::{};` instead",
                        self.graph.crates[owner_crate].ident,
                        orig_name,
                        self.graph.crates[owner_crate].ident,
                        orig_name
                    ),
                ));
            }
        }

        Err(span_error(
            PkgErrorCode::UnresolvedSymbol,
            format!("unknown const '{}'", raw_name),
            &self.spec.name,
            span,
            self.source_map,
            "import the const via `use dep_crate::CONST_NAME;` or declare it locally",
        ))
    }

    pub(super) fn eval_const_len(
        &self,
        mangled_const: &str,
        display_name: &str,
        span: Span,
    ) -> Result<usize, PkgError> {
        let Some(val) = self
            .const_values
            .get(mangled_const)
            .and_then(|&v| i64::try_from(v).ok())
        else {
            return Err(span_error(
                PkgErrorCode::ConstEval,
                format!("constant '{}' is not a compile-time integer", display_name),
                &self.spec.name,
                span,
                self.source_map,
                "array length constants must evaluate to a non-negative `i64` integer",
            ));
        };
        if val < 0 {
            return Err(span_error(
                PkgErrorCode::ConstEval,
                format!(
                    "negative array length constant '{}' = {}",
                    display_name, val
                ),
                &self.spec.name,
                span,
                self.source_map,
                "array length constants must be >= 0",
            ));
        }
        usize::try_from(val).map_err(|_| {
            span_error(
                PkgErrorCode::ConstEval,
                format!(
                    "array length constant '{}' = {} overflows usize",
                    display_name, val
                ),
                &self.spec.name,
                span,
                self.source_map,
                "use a smaller non-negative constant",
            )
        })
    }
}
