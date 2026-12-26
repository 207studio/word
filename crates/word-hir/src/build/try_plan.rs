use std::collections::HashMap;

use word_ast::{DropInfo, EnumDecl, Ownership, Program, Span, Type};

use super::{Builder, Env, Owner};
use crate::{eval_program_consts, typeck, DefId, DefKind, DefTable, HirError, HirTy, TryPlan};

pub struct TryPlans {
    pub defs: DefTable,
    pub functions: Vec<Vec<TryPlan>>,
}

struct Family {
    def: DefId,
    success: String,
    residual: String,
    has_error: bool,
}

impl Family {
    fn from_decl(def: DefId, decl: &EnumDecl) -> Option<Self> {
        if decl.variants.len() != 2 || decl.mono_origin.is_some() {
            return None;
        }
        let name = match decl.crate_name.as_str() {
            "" => decl.name.as_str(),
            "std-core" => decl.name.strip_prefix("std_core__").unwrap_or(&decl.name),
            _ => return None,
        };
        let (ok, err, value, error) = match (name, decl.type_params.as_slice()) {
            ("Option", [t]) => ("Some", "None", t, None),
            ("Result", [t, e]) if t != e => ("Ok", "Err", t, Some(e)),
            _ => return None,
        };
        let success = decl.variants.iter().find(|v| v.name == ok)?;
        let residual = decl.variants.iter().find(|v| v.name == err)?;
        if success.payload != Some(Type::TypeParam(value.clone()))
            || residual.payload != error.cloned().map(Type::TypeParam)
            || success.discriminant == residual.discriminant
        {
            return None;
        }
        Some(Self {
            def,
            success: success.name.clone(),
            residual: residual.name.clone(),
            has_error: error.is_some(),
        })
    }
}

pub(super) struct TryContext {
    families: HashMap<DefId, Family>,
    drops: DropInfo,
}

impl TryContext {
    pub(super) fn new(
        program: &Program,
        defs: &DefTable,
        original: &Program,
        origins: impl Iterator<Item = usize>,
    ) -> Self {
        let ids = DefTable::from_program(original).ids_of_kind(DefKind::Enum);
        let families = defs
            .ids_of_kind(DefKind::Enum)
            .into_iter()
            .zip(origins)
            .filter_map(|(id, i)| {
                let family = Family::from_decl(*ids.get(i)?, original.enums.get(i)?)?;
                Some((id, family))
            })
            .collect();
        Self {
            families,
            drops: DropInfo::new(program),
        }
    }
}

impl Builder<'_, '_> {
    pub(super) fn plan_try(&self, ty: &HirTy, origin: Span) -> Result<TryPlan, &'static str> {
        let HirTy::Enum(source_enum, _) = ty else {
            return Err("`?` requires an Option or Result operand");
        };
        let HirTy::Enum(return_enum, _) = &self.ret_ty else {
            return Err("`?` requires an enclosing function returning Option or Result");
        };
        let ctx = self.env.tries.get_or_init(|| {
            let program = self.env.program;
            TryContext::new(program, &self.env.defs, program, 0..program.enums.len())
        });
        let family = ctx
            .families
            .get(source_enum)
            .ok_or("`?` requires the original Option<T> or Result<T, E> declaration")?;
        if ctx.families.get(return_enum).map(|f| f.def) != Some(family.def) {
            return Err(
                "`?` operand and return type must use the same Option or Result declaration",
            );
        }
        let payload_ty = self
            .env
            .payload_ty(ty, &family.success)
            .filter(|t| !typeck::is_unknown(t))
            .ok_or("`?` requires a known success payload type")?;
        let residual_ty = self.env.payload_ty(ty, &family.residual);
        if residual_ty.is_some() != family.has_error
            || residual_ty.as_ref().is_some_and(typeck::is_unknown)
            || residual_ty != self.env.payload_ty(&self.ret_ty, &family.residual)
        {
            return Err(
                "`?` requires exactly the same Result error type E in the operand and return type",
            );
        }
        let mode = if ctx
            .drops
            .is_move_only(&payload_ty.to_ast_in(&self.env.defs, self.crate_name))
        {
            Ownership::Own
        } else {
            Ownership::Copy
        };
        Ok(TryPlan {
            source_enum: *source_enum,
            return_enum: *return_enum,
            family_def: family.def,
            success_variant: family.success.clone(),
            residual_variant: family.residual.clone(),
            payload_ty,
            residual_ty,
            mode,
            return_owner: self.def,
            origin,
        })
    }
}

pub fn plan_tries(
    original: &Program,
    program: &Program,
    origins: &[usize],
) -> Result<TryPlans, HirError> {
    let defs = DefTable::from_program(program);
    let mut errors = Vec::new();
    let mut env = Env::declare(program, defs, eval_program_consts(program), &mut errors);
    env.declare_functions(&mut errors);
    env.tries = TryContext::new(program, &env.defs, original, origins.iter().copied()).into();
    let mut functions = Vec::with_capacity(program.functions.len());
    let drops = std::cell::OnceCell::new();
    let summaries = std::cell::OnceCell::new();
    let templates = program.has_generics();
    for (f, def) in program
        .functions
        .iter()
        .zip(env.defs.ids_of_kind(DefKind::Fn))
    {
        let mut plans = crate::Elaboration::default();
        let mut builder = Builder::new(&env, Owner::function(f, def));
        builder.params(&f.params);
        builder.ret_ty = builder.ty(&f.ret_ty, f.span);
        if templates {
            builder.planning =
                super::closure::Planning::source(f, &mut plans, &drops, &summaries, program);
        }
        builder.block(&f.body, None);
        if let Some(error) = builder.errors.into_iter().find(|e| e.code == "E_HIR_TRY") {
            return Err(error);
        }
        functions.push(builder.try_plans);
    }
    Ok(TryPlans {
        defs: env.defs,
        functions,
    })
}
