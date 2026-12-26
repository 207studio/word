use super::*;

pub(super) fn string(value: &str) -> String {
    let mut text = String::with_capacity(value.len() + 2);
    text.push('"');
    for ch in value.chars() {
        match ch {
            '"' => text.push_str("\\\""),
            '\\' => text.push_str("\\\\"),
            '\n' => text.push_str("\\n"),
            '\r' => text.push_str("\\r"),
            '\t' => text.push_str("\\t"),
            '\0' => text.push_str("\\0"),
            _ => text.push(ch),
        }
    }
    text.push('"');
    text
}

fn mode(ownership: Ownership) -> &'static str {
    match ownership {
        Ownership::Copy => "",
        Ownership::Own => "own ",
        Ownership::View => "view ",
        Ownership::Inout => "inout ",
    }
}

fn signature_type(ty: &Type, range: Option<CallableRange>) -> String {
    let mut text = ty.display();
    if let Some(r) = range {
        let separator = if r.upper_closed { "..=" } else { ".." };
        text.push_str(&format!("{{{}{separator}{}}}", r.lower, r.upper));
    }
    text
}

impl ClosureExpr {
    pub fn to_source(&self) -> String {
        let prefix = if self.move_kw { "move " } else { "" };
        let params = self
            .params
            .iter()
            .map(|p| {
                let mut text = format!("{}{}", mode(p.ownership), p.name);
                if let Some(ty) = &p.ty {
                    text.push_str(": ");
                    text.push_str(&signature_type(ty, p.refinement));
                }
                text
            })
            .collect::<Vec<_>>()
            .join(", ");
        let mut text = format!("{prefix}|{params}| ");
        if let Some(hint) = &self.result_hint {
            text.push_str("-> ");
            text.push_str(&signature_type(&hint.ty, hint.refinement));
            text.push(' ');
        }
        text.push_str(&match &self.body {
            ClosureBody::Expr(expr) => expr.to_source(),
            ClosureBody::Block(body) => block(body),
        });
        text
    }
}

fn block(body: &[Stmt]) -> String {
    if body.is_empty() {
        return "{}".into();
    }
    let statements = body
        .iter()
        .map(|s| statement(&s.kind))
        .collect::<Vec<_>>()
        .join("; ");
    format!("{{ {statements} }}")
}

pub(super) fn conditional(cond: &Expr, then_body: &[Stmt], else_body: Option<&[Stmt]>) -> String {
    let mut text = format!("if {} {}", cond.to_source(), block(then_body));
    if let Some(else_body) = else_body {
        text.push_str(" else ");
        text.push_str(&block(else_body));
    }
    text
}

pub(super) fn matching(scrutinee: &Expr, arms: &[MatchArm]) -> String {
    let cases = arms
        .iter()
        .map(|arm| {
            let mut pat = arm
                .pattern
                .as_ref()
                .map_or_else(|| "_".into(), Expr::to_source);
            if let Some(name) = &arm.binding {
                pat.push_str(&format!("({name})"));
            }
            format!("{pat} => {}", block(&arm.body))
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("match {} {{ {cases} }}", scrutinee.to_source())
}

fn binding(name: &str, ownership: Ownership, ty: &Type, refinement: &Option<Expr>) -> String {
    let mut text = format!("let {}{name}", mode(ownership));
    if *ty != Type::Infer {
        text.push_str(": ");
        text.push_str(&ty.display());
        if let Some(pred) = refinement {
            text.push_str(&format!("{{{}}}", pred.to_source()));
        }
    }
    text
}

fn statement(stmt: &StmtKind) -> String {
    match stmt {
        StmtKind::Let {
            name,
            ownership,
            ty,
            refinement,
            value,
        } => format!(
            "{} = {}",
            binding(name, *ownership, ty, refinement),
            value.to_source()
        ),
        StmtKind::LetMatch {
            name,
            ownership,
            ty,
            refinement,
            scrutinee,
            arms,
        } => format!(
            "{} = {}",
            binding(name, *ownership, ty, refinement),
            matching(scrutinee, arms)
        ),
        StmtKind::Assign { name, value } => format!("{name} = {}", value.to_source()),
        StmtKind::FieldAssign {
            target,
            fields,
            value,
        } => format!("{target}.{} = {}", fields.join("."), value.to_source()),
        StmtKind::IndexAssign {
            array,
            index,
            value,
        } => format!("{array}[{}] = {}", index.to_source(), value.to_source()),
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => conditional(
            cond,
            then_body,
            (!else_body.is_empty()).then_some(else_body),
        ),
        StmtKind::Match { scrutinee, arms } => matching(scrutinee, arms),
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            let mut text = if test_prefix.is_empty() {
                format!("while {}", cond.to_source())
            } else {
                let prefix = test_prefix
                    .iter()
                    .map(|s| statement(&s.kind))
                    .collect::<Vec<_>>()
                    .join("; ");
                format!(
                    "while if true {{ {prefix}; {} }} else {{ false }}",
                    cond.to_source()
                )
            };
            for inv in invariants {
                text.push_str(&format!(" inv {}", inv.to_source()));
            }
            if let Some(dec) = decreases {
                text.push_str(&format!(" dec {}", dec.to_source()));
            }
            format!("{text} {}", block(body))
        }
        StmtKind::Break => "break".into(),
        StmtKind::Return(value) => format!("ret {}", value.to_source()),
        StmtKind::Expr(value) => value.to_source(),
        StmtKind::Transition { var, new_state } => format!("transition {var} -> {new_state}"),
        StmtKind::Consume { var } => format!("consume {var}"),
    }
}
