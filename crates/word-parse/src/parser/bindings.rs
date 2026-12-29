use super::*;

struct PendingConst {
    unit: usize,
    at: usize,
    parsed: Option<ConstDecl>,
}

#[derive(Default)]
struct Declarations {
    consts: Vec<PendingConst>,
    aliases: Vec<(usize, usize)>,
    const_names: BTreeSet<String>,
    rebound: BTreeSet<String>,
}

impl Parser {
    pub fn bound_alias(&self, name: &str) -> Option<&(Type, Option<Expr>)> {
        self.aliases.get(name)
    }

    pub fn bind_module_const_names(&mut self, names: impl IntoIterator<Item = String>) {
        self.module_const_names.extend(names);
    }

    pub fn bind_module_consts<I: IntoIterator<Item = (String, ExprKind)>>(&mut self, consts: I) {
        for (name, value) in consts {
            self.record_length_const(&name, &value);
            self.local_const_exprs.insert(name, value);
        }
    }

    pub fn bound_const(&self, name: &str) -> Option<&ExprKind> {
        self.local_const_exprs.get(name)
    }

    pub(super) fn record_length_const(&mut self, name: &str, value: &ExprKind) {
        if let Some(n) = length_const(value) {
            self.local_consts.insert(name.to_string(), n);
        }
    }

    fn shadow_bound_consts(&mut self, declared: &BTreeSet<String>) -> BTreeMap<String, ExprKind> {
        let mut shadowed = BTreeMap::new();
        for name in declared {
            self.local_consts.remove(name);
            if let Some(value) = self.local_const_exprs.remove(name) {
                shadowed.insert(name.clone(), value);
            }
        }
        shadowed
    }

    fn scan_declarations(&mut self, unit: usize, found: &mut Declarations) {
        let mut declared = HashSet::new();
        let mut variants = None;
        let mut payload_depth = 0usize;
        for (at, w) in self.tokens.windows(2).enumerate() {
            if variants.is_some() {
                match w[0].kind {
                    TokenKind::LBrace => payload_depth = 0,
                    TokenKind::LParen => payload_depth += 1,
                    TokenKind::RParen => payload_depth = payload_depth.saturating_sub(1),
                    TokenKind::RBrace => variants = None,
                    _ => {}
                }
            }
            let TokenKind::Ident(name) = &w[1].kind else {
                continue;
            };
            if w[0].kind == TokenKind::Enum {
                variants = Some(self.variant_names.entry(name.clone()).or_default());
                payload_depth = 1;
            } else if payload_depth == 0
                && matches!(w[0].kind, TokenKind::LBrace | TokenKind::Comma)
            {
                if let Some(names) = &mut variants {
                    names.insert(name.clone());
                }
            }
            if w[0].kind == TokenKind::Const {
                found.consts.push(PendingConst {
                    unit,
                    at,
                    parsed: None,
                });
                found.const_names.insert(name.clone());
                continue;
            }
            if !matches!(
                w[0].kind,
                TokenKind::Struct | TokenKind::Enum | TokenKind::Type
            ) || !declared.insert(name.clone())
            {
                continue;
            }
            if self.aliases.contains_key(name) {
                found.rebound.insert(name.clone());
                continue;
            }
            if self.struct_names.contains(name)
                || self.enum_names.contains(name)
                || Type::from_contextual_numeric(name).is_some()
                || is_builtin_os_result_enum(name)
            {
                continue;
            }
            match w[0].kind {
                TokenKind::Struct => {
                    self.struct_names.insert(name.clone());
                }
                TokenKind::Enum => {
                    self.enum_names.insert(name.clone());
                }
                _ => found.aliases.push((unit, at)),
            }
        }
    }

    fn try_fold_const(&mut self, decl: &mut PendingConst, original: &[Token]) -> bool {
        if decl.parsed.is_none() {
            self.pos = decl.at;
            decl.parsed = self.parse_const(false).ok();
            if self.tokens.len() != original.len() {
                self.tokens = original.to_vec();
            }
        }
        let Some(c) = &decl.parsed else { return false };
        let Some(value) = self.eval_const_expr_kind(&c.value, &c.ty) else {
            return false;
        };
        self.local_const_exprs.insert(c.name.clone(), value);
        true
    }

    fn try_resolve_alias(&mut self, at: usize, original: &[Token]) -> Result<bool, ParseIssue> {
        self.pos = at;
        let parsed = self.parse_type_alias(false);
        if self.tokens.len() != original.len() {
            self.tokens = original.to_vec();
        }
        let Ok(mut alias) = parsed else {
            return Ok(true);
        };
        check_type_size(&alias.base, &alias.name, alias.span)
            .map_err(|e| ParseIssue::new(alias.span, e))?;
        if has_named_array(&alias.base) {
            return Ok(true);
        }
        if let Some(pred) = &mut alias.refinement {
            check_refinement(pred, Some(&self.local_const_exprs), false)?;
        }
        self.aliases
            .insert(alias.name, (alias.base, alias.refinement));
        Ok(false)
    }

    pub(super) fn predeclare_types(&mut self) -> (Rebound, Option<ParseIssue>) {
        let mut declarations = Declarations::default();
        self.scan_declarations(0, &mut declarations);
        let rebound = Rebound {
            aliases: std::mem::take(&mut declarations.rebound),
            consts: self.shadow_bound_consts(&declarations.const_names),
        };
        self.bind_module_const_names(std::mem::take(&mut declarations.const_names));
        for refinement in self.aliases.values_mut().filter_map(|(_, r)| r.as_mut()) {
            if let Err(e) = check_refinement(refinement, Some(&self.local_const_exprs), false) {
                return (rebound, Some(e));
            }
        }
        let error = fold_declarations(std::slice::from_mut(self), declarations);
        (rebound, error)
    }

    fn settled_type(&self, ty: &Type) -> Type {
        fold_type(ty, |ty, children| {
            let settled = with_children(ty, children);
            let Type::NamedArray(elem, name) = settled else {
                return settled;
            };
            let len = self.local_const_exprs.get(&name).and_then(length_const);
            match len.and_then(|n| usize::try_from(n).ok()) {
                Some(len) => Type::Array(elem, len),
                None => Type::NamedArray(elem, name),
            }
        })
    }

    pub(super) fn check_alias_identity(&self, alias: &TypeAlias) -> Result<(), String> {
        let Some((base, refinement)) = self.aliases.get(&alias.name) else {
            return Ok(());
        };
        let known = refinement.as_ref().map(|r| r.span);
        if known == alias.refinement.as_ref().map(|r| r.span)
            && self.settled_type(base) == self.settled_type(&alias.base)
        {
            return Ok(());
        }
        Err(self.rebound_alias(&alias.name, alias.span))
    }

    fn rebound_alias(&self, name: &str, span: Span) -> String {
        let known = self
            .aliases
            .get(name)
            .and_then(|(_, refinement)| refinement.as_ref());
        let first = known.map_or("in an imported source file".to_string(), |r| {
            location(r.span, span.file_id)
        });
        duplicate_declaration("type", name, span, &first)
    }

    pub(super) fn declare_nominal(
        &mut self,
        declared: &mut Declared,
        rebound: &Rebound,
        name: &str,
        span: Span,
    ) -> Result<(), String> {
        if rebound.aliases.contains(name) {
            self.record_failure(span);
            return Err(self.rebound_alias(name, span));
        }
        Declared::add(&mut declared.types, "type", name, span)
            .inspect_err(|_| self.record_failure(span))
    }

    pub(super) fn check_literal_type(&mut self, value: &Expr, ty: &Type) -> Result<(), String> {
        if let ExprKind::SpecInt(BoundLit(n)) = value.kind {
            if !Type::U64.can_widen_to(ty)
                && !matches!(ty, Type::Struct(name) if self.is_opaque_type(name))
            {
                self.record_failure(value.span);
                return Err(format!(
                    "line {}:{}: integer literal {n} exceeds i64 range and requires u64 or usize",
                    value.span.line, value.span.col
                ));
            }
        }
        Ok(())
    }

    fn eval_const_expr_kind(&self, expr: &Expr, target_ty: &Type) -> Option<ExprKind> {
        let raw = self.eval_const_raw(expr, target_ty)?.value;
        Some(match (target_ty, raw) {
            (ty, ExprKind::SpecInt(_)) if !Type::U64.can_widen_to(ty) => return None,
            (ty, ExprKind::Int(n)) if ty.is_integer() => {
                if *ty == Type::I64 {
                    ExprKind::Int(n)
                } else {
                    ExprKind::Cast(
                        Box::new(Expr {
                            kind: ExprKind::Int(n),
                            span: expr.span,
                        }),
                        ty.clone(),
                    )
                }
            }
            (ty, ExprKind::Float(bits)) if ty.is_float() => ExprKind::Cast(
                Box::new(Expr {
                    kind: folded_float(f64::from_bits(bits), ty)?,
                    span: expr.span,
                }),
                ty.clone(),
            ),
            (_, other) => other,
        })
    }

    fn eval_const_raw(&self, expr: &Expr, owner: &Type) -> Option<Folded> {
        enum Task<'a> {
            Visit(&'a Expr),
            Unary(UnOp),
            Cast(&'a Type),
            Binary(BinOp, &'a Expr),
        }
        let mut tasks = vec![Task::Visit(expr)];
        let mut values: Vec<Folded> = Vec::new();
        while let Some(task) = tasks.pop() {
            let value = match task {
                Task::Visit(e) => match &e.kind {
                    ExprKind::Int(_)
                    | ExprKind::SpecInt(_)
                    | ExprKind::Bool(_)
                    | ExprKind::Float(_) => Folded {
                        value: e.kind.clone(),
                        float: None,
                    },
                    ExprKind::Var(_) | ExprKind::EnumVariant { payload: None, .. } => {
                        match self
                            .local_const_exprs
                            .get(const_ref_name(&e.kind)?.as_ref())?
                        {
                            ExprKind::Cast(inner, ty) => Folded {
                                value: inner.kind.clone(),
                                float: ty.is_float().then(|| ty.clone()),
                            },
                            other => Folded {
                                value: other.clone(),
                                float: None,
                            },
                        }
                    }
                    ExprKind::UnOp(op, inner) => {
                        tasks.push(Task::Unary(*op));
                        tasks.push(Task::Visit(inner));
                        continue;
                    }
                    ExprKind::Cast(inner, ty) => {
                        tasks.push(Task::Cast(ty));
                        tasks.push(Task::Visit(inner));
                        continue;
                    }
                    ExprKind::BinOp(op, l, r) => {
                        tasks.push(Task::Binary(*op, l));
                        tasks.push(Task::Visit(r));
                        tasks.push(Task::Visit(l));
                        continue;
                    }
                    _ => return None,
                },
                Task::Unary(op) => {
                    let Folded { value, float } = values.pop()?;
                    let value = match (op, value) {
                        (UnOp::Neg, ExprKind::Int(n)) => ExprKind::Int(n.checked_neg()?),
                        (UnOp::Neg, ExprKind::Float(bits)) => {
                            ExprKind::Float((-f64::from_bits(bits)).to_bits())
                        }
                        (UnOp::Not, ExprKind::Bool(b)) => ExprKind::Bool(!b),
                        _ => return None,
                    };
                    Folded { value, float }
                }
                Task::Cast(ty) => {
                    let value = match values.pop()?.value {
                        v @ ExprKind::SpecInt(_) if Type::U64.can_widen_to(ty) => v,
                        ExprKind::Int(v) if ty.is_integer() => {
                            let (lo, hi) = ty.int_bounds()?;
                            (lo..=hi)
                                .contains(&i128::from(v))
                                .then_some(ExprKind::Int(v))?
                        }
                        ExprKind::Int(v) if *ty == Type::F32 => {
                            folded_float(f64::from(v as f32), ty)?
                        }
                        ExprKind::Int(v) if ty.is_float() => folded_float(v as f64, ty)?,
                        ExprKind::Float(bits) if ty.is_float() => {
                            folded_float(f64::from_bits(bits), ty)?
                        }
                        ExprKind::Float(bits) if ty.is_integer() => {
                            let (lo, hi) = ty.int_bounds()?;
                            let n = (f64::from_bits(bits) as i128).clamp(lo, hi);
                            ExprKind::Int(i64::try_from(n).ok()?)
                        }
                        _ => return None,
                    };
                    Folded {
                        value,
                        float: ty.is_float().then(|| ty.clone()),
                    }
                }
                Task::Binary(op @ (BinOp::Shl | BinOp::Shr), lhs) => {
                    let ExprKind::Int(amount) = values.pop()?.value else {
                        return None;
                    };
                    let ExprKind::Int(value) = values.pop()?.value else {
                        return None;
                    };
                    let lookup = |name: &str| match self.bound_const(name)? {
                        ExprKind::Cast(_, ty) if ty.is_integer() => Some(ty.clone()),
                        ExprKind::Int(_) => Some(Type::I64),
                        _ => None,
                    };
                    let shifted =
                        const_shift(op, lhs, value.into(), amount.into(), owner, lookup).ok()?;
                    Folded {
                        value: ExprKind::Int(i64::try_from(shifted).ok()?),
                        float: None,
                    }
                }
                Task::Binary(op, _) => {
                    let right = values.pop()?;
                    eval_const_binary(op, values.pop()?, right)?
                }
            };
            values.push(value);
        }
        values.pop()
    }
}

pub fn fold_module_consts(
    files: &[&[Token]],
    known: &BTreeMap<String, ExprKind>,
) -> BTreeMap<String, ExprKind> {
    let mut units: Vec<Parser> = files
        .iter()
        .filter_map(|file| {
            let mut tokens = file.to_vec();
            let span = tokens.last()?.span;
            if tokens.last()?.kind != TokenKind::Eof {
                tokens.push(Token {
                    kind: TokenKind::Eof,
                    span,
                });
            }
            Some(Parser::new_with_file(tokens, span.file_id))
        })
        .collect();
    let mut declarations = Declarations::default();
    for (unit, parser) in units.iter_mut().enumerate() {
        parser.scan_declarations(unit, &mut declarations);
    }
    let Some(shared) = units.first_mut() else {
        return BTreeMap::new();
    };
    shared.bind_module_consts(known.clone());
    shared.shadow_bound_consts(&declarations.const_names);
    let const_names = std::mem::take(&mut declarations.const_names);
    fold_declarations(&mut units, declarations);
    let mut folded = std::mem::take(&mut units[0].local_const_exprs);
    folded.retain(|name, _| const_names.contains(name));
    folded
}

fn swap_declarations(units: &mut [Parser], unit: usize) {
    if let Some((first, rest)) = units.split_first_mut() {
        if let Some(other) = unit.checked_sub(1).and_then(|i| rest.get_mut(i)) {
            std::mem::swap(&mut first.aliases, &mut other.aliases);
            std::mem::swap(&mut first.local_const_exprs, &mut other.local_const_exprs);
        }
    }
}

fn fold_declarations(units: &mut [Parser], mut pending: Declarations) -> Option<ParseIssue> {
    if pending.consts.is_empty() && pending.aliases.is_empty() {
        return None;
    }
    let originals: Vec<_> = units
        .iter()
        .map(|p| {
            (
                p.tokens.clone(),
                p.pos,
                p.desugar_counter,
                p.allow_struct_lit,
            )
        })
        .collect();
    let mut binding_error;
    loop {
        let before = pending.consts.len() + pending.aliases.len();
        pending.consts.retain_mut(|decl| {
            let unit = decl.unit;
            swap_declarations(units, unit);
            let folded = units[unit].try_fold_const(decl, &originals[unit].0);
            swap_declarations(units, unit);
            !folded
        });
        binding_error = None;
        pending.aliases.retain(|&(unit, at)| {
            swap_declarations(units, unit);
            let resolved = units[unit].try_resolve_alias(at, &originals[unit].0);
            swap_declarations(units, unit);
            resolved.unwrap_or_else(|e| {
                binding_error = Some(e);
                true
            })
        });
        if pending.consts.len() + pending.aliases.len() == before {
            break;
        }
    }
    for (parser, (_, pos, counter, allow)) in units.iter_mut().zip(originals) {
        parser.pos = pos;
        parser.desugar_counter = counter;
        parser.allow_struct_lit = allow;
    }
    binding_error
}

pub(super) fn length_const(value: &ExprKind) -> Option<i64> {
    match value {
        ExprKind::Int(n) => Some(*n),
        ExprKind::Cast(inner, _) => length_const(&inner.kind),
        _ => None,
    }
}

fn folded_float(v: f64, ty: &Type) -> Option<ExprKind> {
    let value = if *ty == Type::F32 {
        (v as f32) as f64
    } else {
        v
    };
    value.is_finite().then(|| ExprKind::Float(value.to_bits()))
}

struct Folded {
    value: ExprKind,
    float: Option<Type>,
}

fn eval_float_binary(op: BinOp, a: f64, b: f64, ty: &Type) -> Option<ExprKind> {
    let arith = |wide: fn(f64, f64) -> f64, narrow: fn(f32, f32) -> f32| {
        let value = if *ty == Type::F32 {
            f64::from(narrow(a as f32, b as f32))
        } else {
            wide(a, b)
        };
        folded_float(value, ty)
    };
    match op {
        BinOp::Add => arith(|a, b| a + b, |a, b| a + b),
        BinOp::Sub => arith(|a, b| a - b, |a, b| a - b),
        BinOp::Mul => arith(|a, b| a * b, |a, b| a * b),
        BinOp::Div if b != 0.0 => arith(|a, b| a / b, |a, b| a / b),
        BinOp::Eq => Some(ExprKind::Bool(a == b)),
        BinOp::Ne => Some(ExprKind::Bool(a != b)),
        BinOp::Lt => Some(ExprKind::Bool(a < b)),
        BinOp::Le => Some(ExprKind::Bool(a <= b)),
        BinOp::Gt => Some(ExprKind::Bool(a > b)),
        BinOp::Ge => Some(ExprKind::Bool(a >= b)),
        _ => None,
    }
}

fn eval_const_binary(op: BinOp, l: Folded, r: Folded) -> Option<Folded> {
    let ty = match (l.float, r.float) {
        (Some(a), Some(b)) => Some(if a == b { a } else { Type::F64 }),
        (a, b) => a.or(b),
    };
    if let (ExprKind::Float(a), ExprKind::Float(b)) = (&l.value, &r.value) {
        let common = ty.clone().unwrap_or(Type::F64);
        let operand = |bits: u64| match folded_float(f64::from_bits(bits), &common)? {
            ExprKind::Float(bits) => Some(f64::from_bits(bits)),
            _ => None,
        };
        let value = eval_float_binary(op, operand(*a)?, operand(*b)?, &common)?;
        return Some(Folded { value, float: ty });
    }
    let value = eval_exact_binary(op, l.value, r.value)?;
    Some(Folded { value, float: None })
}

fn eval_exact_binary(op: BinOp, l: ExprKind, r: ExprKind) -> Option<ExprKind> {
    match (l, r) {
        (ExprKind::Int(lv), ExprKind::Int(rv)) => match op {
            BinOp::Add => lv.checked_add(rv).map(ExprKind::Int),
            BinOp::Sub => lv.checked_sub(rv).map(ExprKind::Int),
            BinOp::Mul => lv.checked_mul(rv).map(ExprKind::Int),
            BinOp::Div if rv != 0 => lv.checked_div(rv).map(ExprKind::Int),
            BinOp::Mod if rv != 0 => lv.checked_rem(rv).map(ExprKind::Int),
            BinOp::BitAnd => Some(ExprKind::Int(lv & rv)),
            BinOp::BitOr => Some(ExprKind::Int(lv | rv)),
            BinOp::BitXor => Some(ExprKind::Int(lv ^ rv)),
            BinOp::Eq => Some(ExprKind::Bool(lv == rv)),
            BinOp::Ne => Some(ExprKind::Bool(lv != rv)),
            BinOp::Lt => Some(ExprKind::Bool(lv < rv)),
            BinOp::Le => Some(ExprKind::Bool(lv <= rv)),
            BinOp::Gt => Some(ExprKind::Bool(lv > rv)),
            BinOp::Ge => Some(ExprKind::Bool(lv >= rv)),
            _ => None,
        },
        (ExprKind::Bool(a), ExprKind::Bool(b)) => match op {
            BinOp::And => Some(ExprKind::Bool(a && b)),
            BinOp::Or => Some(ExprKind::Bool(a || b)),
            BinOp::Eq => Some(ExprKind::Bool(a == b)),
            BinOp::Ne => Some(ExprKind::Bool(a != b)),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn const_ref_name(kind: &ExprKind) -> Option<Cow<'_, str>> {
    match kind {
        ExprKind::Var(name) => Some(Cow::Borrowed(name)),
        ExprKind::EnumVariant {
            enum_name,
            variant,
            payload: None,
            ..
        } => Some(Cow::Owned(format!("{enum_name}::{variant}"))),
        _ => None,
    }
}
