use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use word_ast::ast::*;
use word_smt::{Formula, LinExpr};

use crate::facts::{Facts, Meaning};
use crate::prove::formula_vars;
use crate::shapes::{type_key, EXPANDED_PATH_LIMIT};
use crate::smt_bridge::formula_size;
use crate::state::{ExprInfo, VerifyState};
use crate::UnitCx;

const FACT_LIMIT: usize = 512;
const FACT_SIZE_LIMIT: usize = 4096;

pub(crate) struct DefaultValue {
    info: ExprInfo,
    facts: Vec<Formula>,
    bools: Vec<String>,
    meanings: Vec<(String, Meaning)>,
    volatile: bool,
}

#[derive(Default)]
pub(crate) struct Defaults {
    values: HashMap<String, Option<Rc<DefaultValue>>>,
    volatile: bool,
}

impl Defaults {
    pub(crate) fn clear(&mut self) {
        self.values.clear();
        self.volatile = false;
    }
}

fn exposed_names(info: &ExprInfo) -> Vec<String> {
    let mut out: Vec<String> = info.struct_field_ssas.values().cloned().collect();
    for lin in [&info.lin, &info.slice_len].into_iter().flatten() {
        out.extend(lin.coeffs.keys().cloned());
        out.extend(
            crate::enum_eq::payload_var(lin)
                .into_iter()
                .flat_map(|p| p.coeffs.into_keys()),
        );
    }
    out
}

fn keep_shallow_fields(info: &mut ExprInfo) {
    let limit = EXPANDED_PATH_LIMIT as usize;
    if info.struct_field_ssas.len() <= limit {
        return;
    }
    let mut fields: Vec<(String, String)> = std::mem::take(&mut info.struct_field_ssas)
        .into_iter()
        .collect();
    fields.sort_by_key(|(path, _)| path.matches('.').count());
    fields.truncate(limit);
    info.struct_field_ssas = fields.into_iter().collect();
}

fn reachable_facts(
    conds: &Facts,
    info: &ExprInfo,
    st: &VerifyState,
) -> (Vec<Formula>, BTreeSet<String>) {
    let mut reached: BTreeSet<String> = exposed_names(info).into_iter().collect();
    let mut kept = vec![false; conds.len()];
    let (mut count, mut size) = (0, 0);
    loop {
        let mut grown = BTreeSet::new();
        for name in &reached {
            if let Some((yes, no)) = st.bool_defs.get(name).map(|m| &**m) {
                let mut vars = Vec::new();
                formula_vars(yes, &mut vars);
                formula_vars(no, &mut vars);
                grown.extend(
                    vars.into_iter()
                        .filter(|v| !reached.contains(*v))
                        .map(str::to_string),
                );
            }
        }
        for (cond, kept) in conds.iter().zip(&mut kept) {
            if *kept || count >= FACT_LIMIT || size >= FACT_SIZE_LIMIT {
                continue;
            }
            let mut vars = Vec::new();
            formula_vars(cond, &mut vars);
            if vars.iter().any(|v| reached.contains(*v)) {
                *kept = true;
                count += 1;
                size += formula_size(cond);
                grown.extend(
                    vars.into_iter()
                        .filter(|v| !reached.contains(*v))
                        .map(str::to_string),
                );
            }
        }
        if grown.is_empty() {
            break;
        }
        reached.extend(grown);
    }
    let facts = conds
        .iter()
        .zip(kept)
        .filter(|(_, k)| *k)
        .map(|(c, _)| c.clone())
        .collect();
    (facts, reached)
}

struct Renaming<'s> {
    st: &'s mut VerifyState,
    names: HashMap<String, String>,
}

impl Renaming<'_> {
    fn name(&mut self, name: &str) -> String {
        let Some(at) = name.rfind('#') else {
            return name.to_string();
        };
        let digits = name[at + 1..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        let (stem, suffix) = name.split_at(at + 1 + digits);
        if let Some(renamed) = self.names.get(stem) {
            return format!("{}{}", renamed, suffix);
        }
        let fresh = self.st.fresh(&name[..at]);
        self.names.insert(stem.to_string(), fresh.clone());
        format!("{}{}", fresh, suffix)
    }

    fn lin(&mut self, lin: &LinExpr) -> LinExpr {
        LinExpr {
            coeffs: lin
                .coeffs
                .iter()
                .map(|(name, c)| (self.name(name), *c))
                .collect(),
            constant: lin.constant,
        }
    }

    fn formula(&mut self, f: &Formula) -> Formula {
        match f {
            Formula::Le(e) => Formula::Le(self.lin(e)),
            Formula::And(fs) => Formula::And(fs.iter().map(|g| self.formula(g)).collect()),
            Formula::Or(fs) => Formula::Or(fs.iter().map(|g| self.formula(g)).collect()),
            Formula::Not(g) => Formula::Not(Box::new(self.formula(g))),
            other => other.clone(),
        }
    }
}

fn shared_across_uses(f: &Formula) -> bool {
    let mut vars = Vec::new();
    formula_vars(f, &mut vars);
    vars.iter().any(|v| v.starts_with('?'))
}

impl DefaultValue {
    fn instantiate(&self, st: &mut VerifyState) -> ExprInfo {
        if !self.volatile {
            st.path_conds.extend(self.facts.iter().cloned());
            st.bool_ssas.extend(self.bools.iter().cloned());
            st.bool_defs.extend(self.meanings.iter().cloned());
            return self.info.clone();
        }
        let mut renaming = Renaming {
            st,
            names: HashMap::new(),
        };
        let mut info = self.info.clone();
        info.lin = info.lin.as_ref().map(|l| renaming.lin(l));
        info.slice_len = info.slice_len.as_ref().map(|l| renaming.lin(l));
        for ssa in info.struct_field_ssas.values_mut() {
            *ssa = renaming.name(ssa);
        }
        for fact in self.facts.iter().filter(|f| !shared_across_uses(f)) {
            let renamed = renaming.formula(fact);
            renaming.st.path_conds.push(renamed);
        }
        for name in &self.bools {
            let renamed = renaming.name(name);
            renaming.st.bool_ssas.insert(renamed);
        }
        for (name, meaning) in &self.meanings {
            let (yes, no) = &**meaning;
            if shared_across_uses(yes) || shared_across_uses(no) {
                continue;
            }
            let renamed = renaming.name(name);
            let meaning = (renaming.formula(yes), renaming.formula(no));
            renaming.st.bool_defs.insert(renamed, Rc::new(meaning));
        }
        info
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn default_field_value(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        (sname, type_args, field): (&str, &[Type], &str),
        ty: &Type,
        default: &Expr,
        span: &Span,
    ) -> ExprInfo {
        let key = format!("{}.{}", type_key(sname, type_args), field);
        let value = match self.defaults.values.get(&key) {
            Some(Some(value)) => Rc::clone(value),
            Some(None) => {
                self.emit_fn_diag(
                    f,
                    "E_RECURSION_NON_TOTAL",
                    span,
                    format!(
                        "default value of `{}.{}` constructs `{}` with the same default",
                        sname, field, sname
                    ),
                    Some("a default value that does not depend on itself".to_string()),
                    format!("provide `{}` explicitly inside its own default", field),
                );
                return self.unknown_default(st, ty);
            }
            None => {
                self.defaults.values.insert(key.clone(), None);
                let typed = self.facts.expr.and_then(|expr| {
                    let word_hir::HirExprKind::StructLit { def: Some(id), .. } = &expr.kind else {
                        return None;
                    };
                    let decl = self.frozen.view.program.struct_by_def(*id)?;
                    let index = decl.fields.iter().position(|(name, _)| name == field)?;
                    decl.defaults.get(index)?.as_ref()
                });
                let value = Rc::new(
                    self.with_expr(typed, |cx| cx.verify_default(f, st, ty, default, span)),
                );
                self.defaults.values.insert(key, Some(Rc::clone(&value)));
                value
            }
        };
        self.defaults.volatile |= value.volatile;
        value.instantiate(st)
    }

    fn unknown_default(&self, st: &mut VerifyState, ty: &Type) -> ExprInfo {
        let ssa = st.fresh("default");
        self.assume_range_for_type(st, ty, &ssa);
        ExprInfo::with_lin(LinExpr::var(ssa), ty.clone())
    }

    fn verify_default(
        &mut self,
        f: &FnDecl,
        st: &mut VerifyState,
        ty: &Type,
        default: &Expr,
        span: &Span,
    ) -> DefaultValue {
        let mut own = VerifyState::new();
        own.crate_name = st.crate_name.clone();
        own.fn_dec_entry = st.fn_dec_entry.clone();
        own.ssa_counter = st.ssa_counter;
        let outer = std::mem::replace(&mut self.defaults.volatile, crate::stmt::has_call(default));
        let mut info = self.verify_value(f, default, ty, &mut own);
        if let (Type::Slice(elem), ExprKind::Str(lit)) = (ty, &default.kind) {
            if **elem == Type::U8 {
                info.ty = Some(ty.clone());
                info.slice_len = Some(LinExpr::constant(lit.len() as i128));
                info.is_view = true;
            }
        }
        self.check_flow(f, &mut own, ty, &info, default, span);
        let volatile = std::mem::replace(&mut self.defaults.volatile, outer);
        st.ssa_counter = own.ssa_counter;
        st.proven_obligations += own.proven_obligations;
        st.eliminated_bounds_checks += own.eliminated_bounds_checks;
        st.eliminated_div_checks += own.eliminated_div_checks;
        keep_shallow_fields(&mut info);
        let (facts, reached) = reachable_facts(&own.path_conds, &info, &own);
        DefaultValue {
            bools: reached
                .iter()
                .filter(|n| own.bool_ssas.contains(*n))
                .cloned()
                .collect(),
            meanings: reached
                .iter()
                .filter_map(|n| Some((n.clone(), own.bool_defs.get(n)?.clone())))
                .collect(),
            info,
            facts,
            volatile,
        }
    }
}
