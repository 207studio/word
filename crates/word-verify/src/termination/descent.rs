use crate::cap::fn_canonical_key;
use crate::UnitCx;
use std::collections::BTreeSet;
use word_ast::{FnDecl, Ownership, Type};
use word_hir::{canonical_key, DefId, HirFn, HirNodeIndex, HirProgram, HirTy};
use word_own::{ExitIndex, ExitKind};

mod evidence;

fn element_def(hir: &HirProgram, args: &[Type], ty: &HirTy) -> Option<DefId> {
    let (name, target) = match (args, ty) {
        ([Type::Struct(name)], HirTy::Struct(id, params))
        | ([Type::Enum(name)], HirTy::Enum(id, params))
            if params.is_empty() =>
        {
            (name, *id)
        }
        _ => return None,
    };
    let mut declarations = hir
        .structs
        .iter()
        .map(|s| s.def)
        .chain(hir.user_enums().iter().map(|e| e.def))
        .filter(|id| {
            let def = hir.defs.get(*id);
            name == &def.name || *name == canonical_key(&def.crate_name, &def.name)
        });
    (declarations.next()? == target && declarations.next().is_none()).then_some(target)
}

impl UnitCx<'_, '_> {
    pub(crate) fn needs_recursion_measure(&self, f: &FnDecl, key: &str) -> bool {
        self.call_graph.is_recursive(key)
            && !f.effects.iter().any(|e| e == "diverge")
            && !self.has_structural_drop(f, key)
            && !self.inferred_descent(f)
    }

    pub(crate) fn has_structural_drop(&self, f: &FnDecl, key: &str) -> bool {
        let Some(targets) = self.call_graph.implicit_drops.get(key) else {
            return false;
        };
        let Some(id) = self.drop_receiver(f, key) else {
            return false;
        };
        let hir = &self.view.program;
        if hir.drop_for_type(id).is_some_and(|d| !d.body.is_empty()) {
            return self.owned_element(id, f, key, targets).is_some();
        }
        let matches = |ty: &HirTy, target: &str| {
            let (HirTy::Struct(id, _) | HirTy::Enum(id, _)) = ty else {
                return false;
            };
            let def = hir.defs.get(*id);
            canonical_key(&def.crate_name, &def.name) == target
        };
        targets.iter().all(|target| {
            hir.struct_by_def(id).is_some_and(|s| {
                s.fields
                    .iter()
                    .any(|(field, ty)| !s.view_fields.contains(field) && matches(ty, target))
            }) || hir.enum_by_def(id).is_some_and(|e| {
                e.variants
                    .iter()
                    .filter_map(|v| v.payload.as_ref())
                    .any(|ty| matches(ty, target))
            })
        })
    }

    fn drop_receiver(&self, f: &FnDecl, key: &str) -> Option<DefId> {
        let [receiver] = f.params.as_slice() else {
            return None;
        };
        let hir = &self.view.program;
        let ty = HirTy::from_ast(&receiver.ty, &f.crate_name, &hir.defs, &hir.consts).ok()?;
        let (HirTy::Struct(id, args) | HirTy::Enum(id, args)) = ty else {
            return None;
        };
        let def = hir.defs.get(id);
        let type_key = self.items.generics.drop_types.get(key)?;
        if receiver.ownership != Ownership::Own
            || !args.is_empty()
            || def.crate_name != f.crate_name
            || canonical_key(&def.crate_name, &def.name) != *type_key
        {
            return None;
        }
        match (self.drop_info.decl(type_key), hir.drop_for_type(id)) {
            (Some(decl), Some(drop)) => {
                HirNodeIndex::for_drop(decl, drop).ok()?;
            }
            (None, None) => {}
            _ => return None,
        }
        Some(id)
    }

    fn owned_element(
        &self,
        id: DefId,
        f: &FnDecl,
        key: &str,
        targets: &BTreeSet<String>,
    ) -> Option<evidence::Element> {
        let hir = &self.view.program;
        let typed = hir.struct_by_def(id)?;
        let drop = hir.drop_for_type(id)?;
        let owner = self.types.struct_decl(&f.crate_name, &typed.name)?;
        let decl = self
            .drop_info
            .decl(self.items.generics.drop_types.get(key)?)?;
        if owner.crate_name != f.crate_name
            || owner.name != typed.name
            || !owner.is_opaque
            || !owner.view_fields.is_empty()
            || owner.mono_origin.is_none()
            || !owner.type_params.is_empty()
            || decl.crate_name != owner.crate_name
            || decl.mono_origin != owner.mono_origin
            || decl.type_name != typed.name
            || !self
                .cap_policy
                .sealed
                .get(&owner.crate_name)
                .is_some_and(|s| s.contains("raw_mem"))
            || !decl.effects.iter().any(|e| e == "raw_mem")
        {
            return None;
        }
        if typed.drop != Some(drop.def) || !typed.fields.iter().all(|(_, ty)| ty.is_scalar()) {
            return None;
        }
        let element = evidence::cleanup(typed, drop)?;
        let target = hir
            .defs
            .get(element_def(hir, &owner.instance_args, &element.ty)?);
        let target_key = canonical_key(&target.crate_name, &target.name);
        if targets.len() != 1 || !targets.contains(&target_key) {
            return None;
        }
        let report = self.items.own.get(key)?;
        let binding = ExitIndex::new(f).at(&element.binding);
        let mut actions = report
            .exits
            .values()
            .filter(|plan| plan.kind == ExitKind::Scope)
            .flat_map(|plan| &plan.cleanup_lifo);
        let action = actions.next()?;
        (report.diags.is_empty()
            && report.effect_drops().len() == 1
            && actions.next().is_none()
            && action.binding == binding
            && action.type_key == target_key)
            .then_some(element)
    }

    pub(super) fn projects_storage(&self, getter: &HirFn) -> bool {
        let Some(param) = getter.params.first() else {
            return false;
        };
        let HirTy::Struct(id, args) = &param.ty else {
            return false;
        };
        let Some(owner) = self.view.program.struct_by_def(*id) else {
            return false;
        };
        if !args.is_empty() || getter.crate_name != owner.crate_name {
            return false;
        }
        let Some(unit) = self
            .items
            .units
            .iter()
            .find(|u| u.type_name == owner.name && u.function.crate_name == owner.crate_name)
        else {
            return false;
        };
        let key = fn_canonical_key(&unit.function);
        if self.drop_receiver(&unit.function, &key) != Some(*id) {
            return false;
        }
        self.call_graph
            .implicit_drops
            .get(&key)
            .and_then(|targets| self.owned_element(*id, &unit.function, &key, targets))
            .is_some_and(|element| element.projects(owner, param.local, getter))
    }
}

impl crate::Frozen<'_> {
    pub(crate) fn indexed_extent(&self, mut id: DefId) -> Option<String> {
        use word_hir::{HirCallTarget, HirExpr, HirExprKind, HirStmt, HirStmtKind};
        let hir = &self.view.program;
        let mut path = Vec::new();
        let mut seen = BTreeSet::new();
        while seen.insert(id) {
            let getter = hir.fn_by_def(id)?;
            let [receiver, index] = getter.params.as_slice() else {
                return None;
            };
            if !matches!(getter.ret_ownership, Ownership::Inout | Ownership::View)
                || receiver.ownership != getter.ret_ownership
                || index.ty != HirTy::I64
            {
                return None;
            }
            let HirTy::Struct(owner, _) = receiver.ty else {
                return None;
            };
            let owner = hir.struct_by_def(owner)?;
            if let [HirStmt {
                kind:
                    HirStmtKind::Return(HirExpr {
                        kind:
                            HirExprKind::Call {
                                target: HirCallTarget::Direct(next, _),
                                args,
                            },
                        ..
                    }),
                ..
            }] = getter.body.as_slice()
            {
                let [base, at] = args.as_slice() else {
                    return None;
                };
                if evidence::local(at)? != index.local {
                    return None;
                }
                let mut root = base;
                let start = path.len();
                while let HirExprKind::FieldAccess(inner, field) = &root.kind {
                    path.push(field.as_str());
                    root = inner;
                }
                if evidence::local(root)? != receiver.local {
                    return None;
                }
                path[start..].reverse();
                id = *next;
                continue;
            }
            if getter.crate_name != owner.crate_name
                || !self
                    .cap_policy
                    .sealed
                    .get(&owner.crate_name)
                    .is_some_and(|effects| effects.contains("raw_mem"))
            {
                return None;
            }
            let extent = evidence::indexed_address(owner, hir.drop_for_type(owner.def)?, getter)?;
            let decl = self.types.struct_decl(&owner.crate_name, &owner.name)?;
            let storage = decl.models.iter().any(|model| {
                let Type::Generic { name, args } = &model.ty else {
                    return false;
                };
                let [element] = args.as_slice() else {
                    return false;
                };
                name == "Seq"
                    && HirTy::from_ast(element, &owner.crate_name, &hir.defs, &hir.consts)
                        .ok()
                        .as_ref()
                        == Some(&getter.ret_ty)
                    && crate::content::trusted_clause(&model.expr)
                        .and_then(crate::summary::field_path)
                        .as_deref()
                        == Some(extent)
            });
            if !decl.is_opaque || !storage {
                return None;
            }
            path.push(extent);
            return Some(path.join("."));
        }
        None
    }
}

#[test]
fn element_identity_requires_one_unambiguous_nominal_argument() {
    use word_parse::{lexer::tokenize, parser::Parser};

    let tokens = tokenize("struct slice_i64 { n: i64 }").unwrap();
    let mut program = Parser::new(tokens).parse_program().unwrap();
    program.structs[0].crate_name = "one".into();
    let hir = word_hir::build_hir(&program);
    let id = hir.structs[0].def;
    let ty = HirTy::Struct(id, Vec::new());
    let nominal = Type::Struct("slice_i64".into());
    assert_eq!(
        element_def(&hir, std::slice::from_ref(&nominal), &ty),
        Some(id)
    );
    for args in [
        vec![],
        vec![Type::Enum("slice_i64".into())],
        vec![Type::Slice(Box::new(Type::I64))],
        vec![nominal.clone(), nominal.clone()],
    ] {
        assert_eq!(element_def(&hir, &args, &ty), None);
    }

    let mut other = program.structs[0].clone();
    other.crate_name = "two".into();
    program.structs.push(other);
    let hir = word_hir::build_hir(&program);
    let id = hir.structs[0].def;
    let ty = HirTy::Struct(id, Vec::new());
    let resolve = |name: &str| element_def(&hir, &[Type::Struct(name.into())], &ty);
    assert_eq!(resolve("slice_i64"), None);
    assert_eq!(resolve("one::slice_i64"), Some(id));
    assert_eq!(resolve("two::slice_i64"), None);
}
