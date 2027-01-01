use super::{bool_if_arms, nominal_type_name, take_expr, LocalTypes, SurfaceResolver};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;
use word_ast::ast::*;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    depth: usize,
    root: String,
    fields: Vec<String>,
}

impl Place {
    fn is_match_subject(&self) -> bool {
        self.fields.is_empty() && self.root.starts_with("word_local_subject_")
    }

    fn beneath(&self, base: &Self) -> bool {
        self.root == base.root
            && self.fields.len() > base.fields.len()
            && self.fields.starts_with(&base.fields)
    }

    fn rebase(&mut self, base: &Self, parts: &[String]) {
        if self.beneath(base) {
            let index = self.fields[base.fields.len()].parse::<usize>().unwrap();
            self.root.clone_from(&parts[index]);
            self.fields.drain(..=base.fields.len());
        }
    }

    fn local(root: String) -> Self {
        Self {
            depth: 0,
            root,
            fields: Vec::new(),
        }
    }

    fn expr(&self, span: Span) -> Expr {
        self.fields.iter().fold(
            Expr {
                span,
                kind: ExprKind::Var(self.root.clone()),
            },
            |base, field| Expr {
                span,
                kind: ExprKind::FieldAccess(Box::new(base), field.clone()),
            },
        )
    }
}

#[derive(Clone)]
enum Test {
    Value(Expr),
    Tag {
        key: String,
        pattern: Expr,
        count: usize,
        binding: Option<String>,
    },
    Interval {
        low: i128,
        high: i128,
        domain: (i128, i128),
        span: Span,
    },
}

#[derive(Clone)]
struct Capture {
    name: String,
    place: Place,
    span: Span,
    ownership: Ownership,
    moved: bool,
}

#[derive(Clone)]
struct Product {
    span: Span,
    name: String,
    type_args: Vec<Type>,
    arity: usize,
}

#[derive(Clone)]
struct Row {
    index: usize,
    tests: BTreeMap<Place, Test>,
    captures: Vec<Capture>,
    products: BTreeMap<Place, Product>,
    restore: Vec<(Place, Expr)>,
    retry: Option<Rc<[Row]>>,
    rewind: Vec<(Place, Expr)>,
}

impl Row {
    fn needs_whole(&self, place: &Place) -> bool {
        self.captures
            .iter()
            .any(|c| &c.place == place || place.beneath(&c.place))
            || self.restore.iter().any(|(_, e)| {
                let mut names = std::collections::HashSet::new();
                super::collect_ident_names_expr(e, &mut names);
                names.contains(&place.root)
            })
    }

    fn save(&mut self, place: &Place, value: Expr) {
        if self.needs_whole(place) {
            self.restore.push((place.clone(), value));
        } else if self.retry.is_some() {
            self.rewind.push((place.clone(), value));
        }
    }

    fn split_product(&mut self, base: &Place, product: &Product, parts: &[String]) {
        self.products.remove(base);
        if self.needs_whole(base) || self.retry.is_some() {
            let fields = parts
                .iter()
                .enumerate()
                .map(|(i, part)| (i.to_string(), Place::local(part.clone()).expr(product.span)))
                .collect();
            self.save(
                base,
                Expr {
                    kind: ExprKind::StructLit {
                        name: product.name.clone(),
                        type_args: product.type_args.clone(),
                        fields,
                    },
                    span: product.span,
                },
            );
        }
        for capture in &mut self.captures {
            capture.place.rebase(base, parts);
        }
        fn remap<T>(map: &mut BTreeMap<Place, T>, base: &Place, parts: &[String]) {
            *map = std::mem::take(map)
                .into_iter()
                .map(|(mut place, value)| {
                    place.rebase(base, parts);
                    (place, value)
                })
                .collect();
        }
        remap(&mut self.tests, base, parts);
        remap(&mut self.products, base, parts);
    }
}

fn restore((place, value): (Place, Expr)) -> Stmt {
    if place.fields.is_empty() {
        return local(place.root, value, Ownership::Copy);
    }
    Stmt {
        span: value.span,
        kind: StmtKind::FieldAssign {
            target: place.root,
            fields: place.fields,
            value,
        },
    }
}

struct Case {
    span: Span,
    group: usize,
    implicit: bool,
    guard: Option<Expr>,
    body: Vec<Stmt>,
    reached: bool,
}

struct Compiler<'a> {
    types: &'a SurfaceResolver,
    cases: Vec<Case>,
    payloads: BTreeMap<(Place, String), String>,
    unpacked: usize,
    span: Span,
    value: bool,
    inout: bool,
    shared: bool,
    partial: bool,
    budget: usize,
}

fn diagnostic(span: Span, message: &str) -> String {
    format!(
        "line {}:{}: {message} [file_id={}]",
        span.line, span.col, span.file_id
    )
}

fn mismatch(span: Span, message: &str) -> String {
    diagnostic(span, &format!("E_TYPE_MISMATCH: {message}"))
}

fn local(name: String, value: Expr, ownership: Ownership) -> Stmt {
    Stmt {
        span: value.span,
        kind: StmtKind::Let {
            name,
            ownership,
            ty: Type::Infer,
            refinement: None,
            value,
        },
    }
}

fn fallback(body: Vec<Stmt>, inout: bool) -> MatchArm {
    MatchArm {
        origin: Default::default(),
        pattern: None,
        binding: None,
        inout,
        body,
    }
}

fn truth(span: Span) -> Expr {
    Expr {
        span,
        kind: ExprKind::Bool(true),
    }
}

fn switch(scrutinee: Expr, arms: Vec<MatchArm>, value: bool) -> Vec<Stmt> {
    let span = scrutinee.span;
    let kind = if value {
        StmtKind::Expr(Expr {
            span,
            kind: ExprKind::MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            },
        })
    } else {
        StmtKind::Match { scrutinee, arms }
    };
    vec![Stmt { span, kind }]
}

impl SurfaceResolver {
    pub(super) fn resolve_patterns(
        &self,
        subject: &mut Expr,
        arms: &mut Vec<MatchArm>,
        env: &LocalTypes,
        value: bool,
    ) -> Result<Option<Type>, String> {
        let ty = self.infer_subject_ty(subject, env);
        if !arms.iter().any(needs_pattern_compilation) {
            return Ok(ty);
        }
        let span = subject.span;
        let ty = ty.ok_or_else(|| mismatch(span, "cannot infer pattern subject type"))?;
        let inout = arms[0].inout;
        let mut compiler = Compiler {
            types: self,
            cases: Vec::new(),
            payloads: BTreeMap::new(),
            unpacked: 0,
            span,
            value,
            inout,
            shared: !inout && env.view_of(subject),
            partial: !value && ty.is_integer(),
            budget: 1 << 16,
        };
        let snapshot = !inout
            && !compiler.shared
            && !self.drops.is_move_only(&ty)
            && !super::ty_has_type_param(&ty)
            && arms.iter().any(|a| pattern_guard(a).is_some());
        let place = Place::local(match &subject.kind {
            ExprKind::Var(name) if !snapshot => name.clone(),
            _ => compiler.fresh("subject", 0),
        });
        let mut rows = Vec::new();
        let mut group = 0;
        for (index, mut arm) in std::mem::take(arms).into_iter().enumerate() {
            if arm.origin != ArmOrigin::Alternative {
                group = index;
            }
            let mut row = Row {
                index,
                tests: BTreeMap::new(),
                captures: Vec::new(),
                products: BTreeMap::new(),
                restore: Vec::new(),
                retry: None,
                rewind: Vec::new(),
            };
            let at = arm.pattern.as_ref().map_or(span, |p| p.span);
            let guard = if pattern_guard(&arm).is_some() {
                let StmtKind::Let { value, .. } = arm.body.remove(0).kind else {
                    unreachable!()
                };
                Some(value)
            } else {
                None
            };
            if let Some(pat) = arm.pattern.take() {
                compiler.check(&mut row, place.clone(), &ty, pat, false)?;
            } else if let Some(binding) = take_subject_binding(&mut arm, &place) {
                compiler.check(&mut row, place.clone(), &ty, binding, true)?;
            }
            compiler.cases.push(Case {
                span: at,
                group,
                implicit: arm.origin == ArmOrigin::Implicit,
                guard,
                body: arm.body,
                reached: false,
            });
            rows.push(row);
        }
        let tag = rows[0].tests.get(&place).filter(|_| !snapshot);
        let result = if let Some(Test::Tag { count, .. }) = tag {
            *arms = compiler.tag_arms(&rows, &place, *count, 0)?;
            ty
        } else {
            let mut body = compiler.compile(rows, 0)?;
            if snapshot || !matches!(subject.kind, ExprKind::Var(_)) {
                let mode = if inout {
                    Ownership::Inout
                } else if compiler.shared {
                    Ownership::View
                } else {
                    Ownership::Copy
                };
                body.insert(0, local(place.root, take_expr(subject), mode));
            }
            *subject = truth(span);
            *arms = vec![fallback(body, false)];
            Type::Bool
        };
        for case in &compiler.cases {
            if !case.reached && !case.implicit {
                return Err(diagnostic(
                    case.span,
                    "E_DUPLICATE_PATTERN: unreachable match pattern",
                ));
            }
        }
        Ok(Some(result))
    }
}

impl Compiler<'_> {
    fn fresh(&self, role: &str, index: usize) -> String {
        format!(
            "__pattern_{role}_{}_{}_{}_{index}",
            self.span.file_id, self.span.line, self.span.col
        )
    }

    fn check(
        &mut self,
        row: &mut Row,
        place: Place,
        ty: &Type,
        pat: Expr,
        nested: bool,
    ) -> Result<(), String> {
        let span = pat.span;
        let invalid = || {
            mismatch(
                span,
                &format!("pattern is incompatible with {}", ty.display()),
            )
        };
        let test = if let Some(spec) = pat.range_spec() {
            let domain = ty.int_bounds().ok_or_else(invalid)?;
            let low = spec.lower.pattern_integer().ok_or_else(invalid)?;
            let upper = spec.upper.pattern_integer().ok_or_else(invalid)?;
            let high = upper - i128::from(!spec.upper_closed);
            if low < domain.0 || upper > domain.1 || low > high {
                return Err(invalid());
            }
            Test::Interval {
                low,
                high,
                domain,
                span,
            }
        } else if let Some(n) = pat.pattern_integer() {
            let domain = ty.int_bounds().ok_or_else(invalid)?;
            if !(domain.0..=domain.1).contains(&n) {
                return Err(invalid());
            }
            Test::Interval {
                low: n,
                high: n,
                domain,
                span,
            }
        } else {
            match pat.kind {
                ExprKind::Var(name) if nested => {
                    if name != "_" {
                        let ownership = if self.inout {
                            Ownership::Inout
                        } else if self.shared
                            && (self.types.drops.is_move_only(ty) || super::ty_has_type_param(ty))
                        {
                            Ownership::View
                        } else {
                            Ownership::Copy
                        };
                        row.captures.push(Capture {
                            name,
                            place,
                            span,
                            ownership,
                            moved: !self.shared
                                && !self.inout
                                && (self.types.drops.is_move_only(ty)
                                    || super::ty_has_type_param(ty)),
                        });
                    }
                    return Ok(());
                }
                ExprKind::Var(_) | ExprKind::Cast(..) if !nested && ty.is_integer() => {
                    Test::Value(pat)
                }
                ExprKind::Bool(b) if *ty == Type::Bool => Test::Tag {
                    key: b.to_string(),
                    pattern: pat,
                    count: 2,
                    binding: None,
                },
                ExprKind::StructLit {
                    name,
                    fields,
                    type_args,
                } => {
                    let actual = nominal_type_name(ty).ok_or_else(invalid)?;
                    if name != actual || !args_match(ty, &type_args) {
                        return Err(invalid());
                    }
                    let decl = self.types.lookup_struct(actual).ok_or_else(invalid)?;
                    if !self.inout
                        && !self.shared
                        && tuple_arity(actual).is_some()
                        && (self.types.drops.is_move_only(ty) || super::ty_has_type_param(ty))
                    {
                        row.products.insert(
                            place.clone(),
                            Product {
                                span,
                                name,
                                type_args: match ty {
                                    Type::Generic { args, .. } => args.clone(),
                                    _ => type_args,
                                },
                                arity: decl.fields.len(),
                            },
                        );
                    }
                    let rest = fields.last().is_some_and(|(key, _)| key == "..");
                    if !rest && fields.len() != decl.fields.len() {
                        return Err(mismatch(
                            span,
                            "incomplete struct pattern, list all fields or add '..'",
                        ));
                    }
                    for (key, p) in fields {
                        if key == ".." {
                            continue;
                        }
                        if !decl.fields.iter().any(|(f, _)| *f == key) {
                            return Err(mismatch(
                                p.span,
                                &format!("unknown field '{key}' in pattern"),
                            ));
                        }
                        let field_ty = self.types.lookup_field_ty(ty, &key).ok_or_else(invalid)?;
                        let mut field = place.clone();
                        field.fields.push(key);
                        self.check(row, field, &field_ty, p, true)?;
                    }
                    return Ok(());
                }
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    payload,
                    type_args,
                } => {
                    let actual = nominal_type_name(ty).ok_or_else(invalid)?;
                    if (!enum_name.is_empty() && enum_name != actual) || !args_match(ty, &type_args)
                    {
                        return Err(invalid());
                    }
                    let decl = self.types.lookup_enum(actual).ok_or_else(invalid)?;
                    let variant_decl = decl
                        .variants
                        .iter()
                        .find(|v| v.name == variant)
                        .ok_or_else(|| {
                            diagnostic(
                                span,
                                &format!("E_UNKNOWN_VARIANT: unknown variant '{variant}'"),
                            )
                        })?;
                    let mut binding = None;
                    if let Some(p) = payload {
                        if variant_decl.payload.is_none() {
                            return Err(invalid());
                        }
                        if !matches!(&p.kind,ExprKind::Var(name) if name=="_") {
                            let arg = self
                                .types
                                .variant_payload_ty(actual, &variant, &type_args, Some(ty), None)
                                .ok_or_else(invalid)?;
                            let temp = self.fresh("payload", self.payloads.len());
                            let name = self
                                .payloads
                                .entry((place.clone(), variant.clone()))
                                .or_insert(temp)
                                .clone();
                            self.check(
                                row,
                                Place {
                                    depth: place.depth + 1,
                                    ..Place::local(name.clone())
                                },
                                &arg,
                                *p,
                                true,
                            )?;
                            binding = Some(name);
                        }
                    }
                    let pattern = Expr {
                        span,
                        kind: ExprKind::EnumVariant {
                            enum_name: actual.to_owned(),
                            variant: variant.clone(),
                            type_args: match ty {
                                Type::Generic { args, .. } => args.clone(),
                                _ => type_args,
                            },
                            payload: None,
                        },
                    };
                    Test::Tag {
                        key: variant,
                        pattern,
                        count: decl.variants.len(),
                        binding,
                    }
                }
                _ => return Err(invalid()),
            }
        };
        row.tests.insert(place, test);
        Ok(())
    }

    fn checkpoint(&self, rows: &[Row], place: &Place) -> Option<Rc<[Row]>> {
        rows.iter()
            .any(|row| {
                row.retry.is_none()
                    && self.cases[row.index].guard.is_some()
                    && row.needs_whole(place)
            })
            .then(|| Rc::from(rows))
    }

    fn unpack(
        &mut self,
        rows: &mut [Row],
        base: Place,
        product: Product,
    ) -> Result<Vec<Stmt>, String> {
        self.budget = self
            .budget
            .checked_sub(product.arity)
            .ok_or_else(|| diagnostic(product.span, "expanded match patterns exceed size limit"))?;
        let id = self.unpacked;
        self.unpacked += 1;
        let span = product.span;
        let temp = format!("__word_unpack{}_{id}", product.arity);
        let mut stmts = vec![local(temp.clone(), base.expr(span), Ownership::Copy)];
        let mut parts = Vec::new();
        for i in 0..product.arity {
            let name = self.fresh(&format!("item_{id}"), i);
            let value = Expr {
                kind: ExprKind::FieldAccess(
                    Box::new(Place::local(temp.clone()).expr(span)),
                    i.to_string(),
                ),
                span,
            };
            stmts.push(local(name.clone(), value, Ownership::Copy));
            parts.push(name);
        }
        let saved = self.checkpoint(rows, &base);
        for row in rows {
            if row.retry.is_none()
                && self.cases[row.index].guard.is_some()
                && row.needs_whole(&base)
            {
                row.retry.clone_from(&saved);
            }
            row.split_product(&base, &product, &parts);
        }
        Ok(stmts)
    }

    fn compile(&mut self, mut rows: Vec<Row>, depth: usize) -> Result<Vec<Stmt>, String> {
        if depth > 32 || rows.len() > self.budget {
            return Err(diagnostic(
                self.span,
                "expanded match patterns exceed size limit",
            ));
        }
        self.budget -= rows.len();
        let Some(first) = rows.first() else {
            if self.partial {
                return Ok(Vec::new());
            }
            return Err(diagnostic(
                self.span,
                "E_NON_EXHAUSTIVE_MATCH: missing match case",
            ));
        };
        if let Some((place, Test::Tag { .. })) = first.tests.first_key_value() {
            if let Some((base, product)) =
                first.products.iter().find(|(base, _)| place.beneath(base))
            {
                let source = base.clone();
                let product = product.clone();
                let mut body = self.unpack(&mut rows, source, product)?;
                body.extend(self.compile(rows, depth + 1)?);
                return Ok(body);
            }
        }
        match first.tests.first_key_value() {
            None => self.select(rows, depth),
            Some((place, Test::Value(pattern))) => {
                let miss = self.compile(rows[1..].to_vec(), depth + 1)?;
                let mut hit = rows.clone();
                hit[0].tests.remove(place);
                let body = self.select(hit, depth + 1)?;
                Ok(switch(
                    place.expr(pattern.span),
                    vec![
                        MatchArm {
                            origin: Default::default(),
                            inout: false,
                            pattern: Some(pattern.clone()),
                            binding: None,
                            body,
                        },
                        fallback(miss, false),
                    ],
                    self.value,
                ))
            }
            Some((place, Test::Tag { count, .. })) => Ok(switch(
                place.expr(self.span),
                self.tag_arms(&rows, place, *count, depth)?,
                self.value,
            )),
            Some((place, Test::Interval { domain, .. })) => {
                self.intervals(&rows, place, *domain, depth)
            }
        }
    }

    fn select(&mut self, mut rows: Vec<Row>, depth: usize) -> Result<Vec<Stmt>, String> {
        let mut row = rows.remove(0);
        let mut body = Vec::new();
        let mut selected = row.clone();
        while let Some((place, product)) = selected.products.iter().find(|(base, _)| {
            selected
                .captures
                .iter()
                .any(|c| c.moved && c.place.beneath(base))
        }) {
            let source = place.clone();
            let product = product.clone();
            body.extend(self.unpack(std::slice::from_mut(&mut selected), source, product)?);
        }
        let case = &mut self.cases[row.index];
        if case.reached {
            self.budget = self
                .budget
                .checked_sub(case.body.len() + row.captures.len())
                .ok_or_else(|| {
                    diagnostic(case.span, "expanded match patterns exceed size limit")
                })?;
        }
        case.reached = true;
        let span = case.span;
        if let Some(root) = row
            .captures
            .iter()
            .find(|c| c.place.depth == 0)
            .map(|c| c.place.root.clone())
        {
            row.captures.sort_by_key(|c| c.name == root);
            selected.captures.sort_by_key(|c| c.name == root);
        }
        let bindings = |captures: &[Capture], guard: bool| {
            captures
                .iter()
                .map(|c| {
                    let name = if guard && c.place.is_match_subject() {
                        &c.place.root
                    } else {
                        &c.name
                    };
                    local(
                        name.clone(),
                        c.place.expr(c.span),
                        if guard { Ownership::View } else { c.ownership },
                    )
                })
                .collect::<Vec<_>>()
        };
        body.extend(bindings(&selected.captures, false));
        body.extend(case.body.clone());
        let mut prefix: Vec<_> = row.restore.into_iter().rev().map(restore).collect();
        let Some(mut cond) = case.guard.clone() else {
            prefix.extend(body);
            return Ok(prefix);
        };
        if let Some(direct) = direct_guard(&cond, &row.captures) {
            cond = direct;
        } else if !row.captures.is_empty() {
            let mut guards = bindings(&row.captures, true);
            guards.push(Stmt {
                span,
                kind: StmtKind::Expr(cond),
            });
            cond = Expr {
                span,
                kind: ExprKind::MatchExpr {
                    scrutinee: Box::new(truth(span)),
                    arms: vec![fallback(guards, false)],
                },
            };
        }
        let group = case.group;
        if let Some(saved) = row.retry {
            rows = saved.to_vec();
            rows.retain(|r| {
                let other = &self.cases[r.index];
                other.group > group || (other.group < group && other.guard.is_none())
            });
        } else {
            rows.retain(|row| self.cases[row.index].group != group);
        }
        let mut otherwise: Vec<_> = row.rewind.into_iter().rev().map(restore).collect();
        otherwise.extend(self.compile(rows, depth + 1)?);
        prefix.extend(switch(
            cond,
            bool_if_arms(body, otherwise, span),
            self.value,
        ));
        Ok(prefix)
    }

    fn tag_arms(
        &mut self,
        rows: &[Row],
        place: &Place,
        count: usize,
        depth: usize,
    ) -> Result<Vec<MatchArm>, String> {
        let mut tags = BTreeMap::new();
        for row in rows {
            if let Some(Test::Tag {
                key,
                pattern,
                binding,
                ..
            }) = row.tests.get(place)
            {
                let (_, bound) = tags.entry(key.clone()).or_insert((pattern.clone(), None));
                if binding.is_some() {
                    *bound = binding.clone();
                }
            }
        }
        let restore = !self.inout
            && !self.shared
            && rows
                .iter()
                .any(|row| row.retry.is_some() || row.needs_whole(place));
        let saved = restore.then(|| self.checkpoint(rows, place)).flatten();
        let uncovered = tags.len() < count && rows.iter().all(|row| row.tests.contains_key(place));
        if restore || uncovered {
            if let Some((
                Expr {
                    kind:
                        ExprKind::EnumVariant {
                            enum_name,
                            type_args,
                            ..
                        },
                    span,
                },
                _,
            )) = tags.values().next().cloned()
            {
                let decl = self
                    .types
                    .lookup_enum(&enum_name)
                    .ok_or_else(|| mismatch(span, "unknown enum type"))?;
                if uncovered {
                    if let Some(missing) =
                        decl.variants.iter().find(|v| !tags.contains_key(&v.name))
                    {
                        return Err(diagnostic(
                            span,
                            &format!(
                                "E_NON_EXHAUSTIVE_MATCH: missing match case '.{}'",
                                missing.name
                            ),
                        ));
                    }
                }
                for variant in &decl.variants {
                    let (_, binding) = tags.entry(variant.name.clone()).or_insert_with(|| {
                        (
                            Expr {
                                span,
                                kind: ExprKind::EnumVariant {
                                    enum_name: enum_name.clone(),
                                    variant: variant.name.clone(),
                                    payload: None,
                                    type_args: type_args.clone(),
                                },
                            },
                            None,
                        )
                    });
                    if binding.is_none() && variant.payload.is_some() {
                        let name = self.fresh("payload", self.payloads.len());
                        *binding = Some(
                            self.payloads
                                .entry((place.clone(), variant.name.clone()))
                                .or_insert(name)
                                .clone(),
                        );
                    }
                }
            }
        }
        let mut arms = Vec::new();
        let complete = tags.len() == count;
        for (tag, (pattern, binding)) in tags {
            let mut group = specialize(
                rows,
                place,
                |test| matches!(test,Test::Tag{key,..} if key==&tag),
            );
            if restore {
                let mut value = pattern.clone();
                if let ExprKind::EnumVariant { payload, .. } = &mut value.kind {
                    *payload = binding
                        .as_ref()
                        .map(|name| Box::new(Place::local(name.clone()).expr(value.span)));
                    for row in &mut group {
                        if row.retry.is_none()
                            && self.cases[row.index].guard.is_some()
                            && row.needs_whole(place)
                        {
                            row.retry.clone_from(&saved);
                        }
                        row.save(place, value.clone());
                    }
                }
            }
            let body = self.compile(group, depth + 1)?;
            arms.push(MatchArm {
                origin: Default::default(),
                inout: self.inout,
                pattern: Some(pattern),
                binding,
                body,
            });
        }
        if !complete {
            let others = specialize(rows, place, |_| false);
            arms.push(fallback(self.compile(others, depth + 1)?, self.inout));
        }
        Ok(arms)
    }

    fn intervals(
        &mut self,
        rows: &[Row],
        place: &Place,
        domain: (i128, i128),
        depth: usize,
    ) -> Result<Vec<Stmt>, String> {
        if place.depth > 0 {
            let literals: Option<BTreeMap<_, _>> = rows
                .iter()
                .filter_map(|row| row.tests.get(place))
                .map(|test| match test {
                    Test::Interval {
                        low, high, span, ..
                    } if low == high => Some((*low, *span)),
                    _ => None,
                })
                .collect();
            let domain_size = domain.1 - domain.0 + 1;
            if let Some(literals) = literals.filter(|l| (l.len() as i128) < domain_size) {
                let mut arms = Vec::with_capacity(literals.len() + 1);
                for (n, span) in literals {
                    let group = specialize(
                        rows,
                        place,
                        |test| matches!(test, Test::Interval { low, .. } if *low == n),
                    );
                    arms.push(MatchArm {
                        pattern: Some(integer(n, span)),
                        ..fallback(self.compile(group, depth + 1)?, false)
                    });
                }
                let others = specialize(rows, place, |_| false);
                arms.push(fallback(self.compile(others, depth + 1)?, false));
                return Ok(switch(place.expr(self.span), arms, self.value));
            }
        }
        let mut cuts = BTreeSet::from([domain.0, domain.1 + 1]);
        let mut span = self.span;
        for row in rows {
            if let Some(Test::Interval {
                low,
                high,
                span: at,
                ..
            }) = row.tests.get(place)
            {
                cuts.extend([*low, *high + 1]);
                span = *at;
            }
        }
        let cuts = cuts.into_iter().collect::<Vec<_>>();
        self.split(rows, place, &cuts, span, depth)
    }

    fn split(
        &mut self,
        rows: &[Row],
        place: &Place,
        cuts: &[i128],
        span: Span,
        depth: usize,
    ) -> Result<Vec<Stmt>, String> {
        if cuts.len() == 2 {
            let group = specialize(
                rows,
                place,
                |test| matches!(test,Test::Interval{low,high,..} if *low<=cuts[0] && cuts[0]<=*high),
            );
            return self.compile(group, depth + 1);
        }
        let mid = cuts.len() / 2;
        let left = self.split(rows, place, &cuts[..=mid], span, depth + 1)?;
        let right = self.split(rows, place, &cuts[mid..], span, depth + 1)?;
        let cond = Expr {
            span,
            kind: ExprKind::BinOp(
                BinOp::Lt,
                Box::new(place.expr(span)),
                Box::new(integer(cuts[mid], span)),
            ),
        };
        Ok(switch(cond, bool_if_arms(left, right, span), self.value))
    }
}

fn integer(n: i128, span: Span) -> Expr {
    let kind = i64::try_from(n).map_or(ExprKind::SpecInt(BoundLit(n)), ExprKind::Int);
    Expr { span, kind }
}

fn args_match(ty: &Type, args: &[Type]) -> bool {
    args.is_empty() || matches!(ty,Type::Generic {args:actual,..} if actual==args)
}

fn specialize(rows: &[Row], place: &Place, accept: impl Fn(&Test) -> bool) -> Vec<Row> {
    rows.iter()
        .filter(|row| {
            matches!(row.tests.get(place), Some(Test::Value(_)))
                || row.tests.get(place).is_none_or(&accept)
        })
        .map(|row| {
            let mut row = row.clone();
            if !matches!(row.tests.get(place), Some(Test::Value(_))) {
                row.tests.remove(place);
            }
            row
        })
        .collect()
}

fn take_subject_binding(arm: &mut MatchArm, place: &Place) -> Option<Expr> {
    let StmtKind::Let {
        name,
        ty: Type::Infer,
        refinement: None,
        value: Expr {
            kind: ExprKind::Var(source),
            span,
        },
        ..
    } = &arm.body.first()?.kind
    else {
        return None;
    };
    if !place.is_match_subject() || source != &place.root || *span != arm.body[0].span {
        return None;
    }
    let binding = Expr {
        kind: ExprKind::Var(name.clone()),
        span: *span,
    };
    arm.body.remove(0);
    Some(binding)
}

pub(super) fn needs_pattern_compilation(arm: &MatchArm) -> bool {
    arm.needs_pattern_compilation() || pattern_guard(arm).is_some()
}

fn pattern_guard(arm: &MatchArm) -> Option<&Expr> {
    match &arm.body.first()?.kind {
        StmtKind::Let { name, value, .. } if name == PATTERN_GUARD => Some(value),
        _ => None,
    }
}

fn direct_guard(cond: &Expr, captures: &[Capture]) -> Option<Expr> {
    let mut guard = cond.clone();
    let mut pending = vec![&mut guard];
    while let Some(e) = pending.pop() {
        if let ExprKind::Var(name) = &e.kind {
            if let Some(c) = captures.iter().find(|c| &c.name == name) {
                *e = c.place.expr(e.span);
            }
            continue;
        }
        match &mut e.kind {
            ExprKind::Bool(_)
            | ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::Float(_)
            | ExprKind::Str(_)
            | ExprKind::Unit => {}
            ExprKind::FieldAccess(base, _) | ExprKind::UnOp(_, base) | ExprKind::Cast(base, _) => {
                pending.push(base)
            }
            ExprKind::BinOp(_, a, b) | ExprKind::Index(a, b) => {
                pending.extend([a.as_mut(), b.as_mut()])
            }
            _ => return None,
        }
    }
    Some(guard)
}
