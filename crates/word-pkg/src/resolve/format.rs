use word_ast::ast::*;
use word_ast::sourcemap::SourceMap;
use word_surface::surface::{resolve_with_static_calls, StaticCall, StaticCallLowering};

use super::{span_error, symbols::mangle};
use crate::{PkgError, PkgErrorCode};

struct Writers {
    entry: FnDecl,
    scalars: Vec<(Type, String)>,
    text: String,
    slice_views: std::collections::BTreeSet<String>,
}

impl Writers {
    fn bind(program: &Program) -> Option<Self> {
        let export = |name: &str| {
            let symbol = mangle("std_fmt", name);
            program.functions.iter().find(|f| {
                f.crate_name == "std-fmt"
                    && f.name == symbol
                    && f.is_pub
                    && f.method_of.is_none()
                    && f.type_params.is_empty()
                    && f.ret_ty == Type::Unit
                    && f.params.len() == 2
                    && f.params[0].ownership == Ownership::Inout
                    && f.params[0].ty == Type::Struct(mangle("std_collections", "String"))
            })
        };
        let entry = export("format_into")?;
        let integer = export("write_i64")?;
        let text = export("write_text")?;
        let bytes = Type::Slice(Box::new(Type::U8));
        if entry.params[1].ty != bytes
            || entry.params[1].ownership != Ownership::View
            || text.params[1].ty != bytes
            || text.params[1].ownership != Ownership::View
            || integer.params[1].ty != Type::I64
            || integer.params[1].ownership != Ownership::Copy
        {
            return None;
        }
        let mut scalars = vec![(Type::I64, integer.name.clone())];
        for (name, ty) in [("write_f32", Type::F32), ("write_f64", Type::F64)] {
            if let Some(writer) = export(name)
                .filter(|f| f.params[1].ty == ty && f.params[1].ownership == Ownership::Copy)
            {
                scalars.push((ty, writer.name.clone()));
            }
        }
        Some(Self {
            entry: entry.clone(),
            scalars,
            text: text.name.clone(),
            slice_views: program
                .functions
                .iter()
                .filter(|f| {
                    f.crate_name == "std-collections"
                        && f.is_pub
                        && f.params.len() == 1
                        && f.params[0].ownership == Ownership::View
                        && matches!(f.ret_ty, Type::Slice(_))
                        && (f.method_name.as_deref() == Some("as_slice")
                            || f.name == mangle("std_collections", "string_as_slice")
                            || f.name == mangle("std_collections", "vec_as_slice"))
                })
                .map(|f| f.name.clone())
                .collect(),
        })
    }
}

pub(super) fn resolve(
    program: &mut Program,
    owner: &str,
    sources: &SourceMap,
) -> Result<(), PkgError> {
    let result = match Writers::bind(program) {
        Some(writers) => resolve_with_static_calls(program, Box::new(writers)),
        None => word_surface::resolve_surface(program).map_err(|e| (None, e)),
    };
    result.map_err(|(span, message)| match span {
        Some(span) => span_error(
            PkgErrorCode::ParseError,
            message,
            owner,
            span,
            sources,
            "use a literal with {}, {{ or }} and one i64, f32, f64 or Slice<u8> per placeholder",
        ),
        None => {
            let mut error = super::errors::surface_error(message, owner, sources);
            if error.fix_hint.is_none() {
                error.fix_hint = super::method_hint(program, owner, &error.message);
            }
            error
        }
    })
}

enum Part {
    Text(String),
    Argument(usize),
}

fn plan(literal: &str, supplied: usize) -> Result<Vec<Part>, String> {
    let mut parts = Vec::new();
    let mut chars = literal.chars();
    let mut text = String::new();
    let mut count = 0;
    while let Some(c) = chars.next() {
        match c {
            '{' | '}' => match (c, chars.next()) {
                ('{', Some('}')) => {
                    if !text.is_empty() {
                        parts.push(Part::Text(std::mem::take(&mut text)));
                    }
                    parts.push(Part::Argument(count));
                    count += 1;
                }
                (_, Some(next)) if c == next => text.push(c),
                _ => {
                    return Err(format!(
                        "format_into: invalid brace '{c}' in format literal"
                    ))
                }
            },
            _ => text.push(c),
        }
    }
    if !text.is_empty() {
        parts.push(Part::Text(text));
    }
    if count != supplied {
        return Err(format!(
            "format_into: expected {count} arguments for placeholders, got {supplied}"
        ));
    }
    Ok(parts)
}

fn call(callee: &str, args: Vec<Expr>, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Call {
            callee: callee.into(),
            args,
            type_args: Vec::new(),
        },
        span,
    }
}

impl StaticCallLowering for Writers {
    fn target(&self) -> &str {
        &self.entry.name
    }

    fn is_slice_view(&self, callee: &str) -> bool {
        self.slice_views.contains(callee)
    }

    fn lower(&self, site: StaticCall<'_>) -> Result<FnDecl, (Span, String)> {
        let [dst, literal, values @ ..] = site.args.as_slice() else {
            return Err((
                site.span,
                "format_into requires a destination and format literal".into(),
            ));
        };
        if !site.type_args.is_empty() {
            return Err((
                site.span,
                "format_into does not accept type arguments".into(),
            ));
        }
        let ExprKind::Str(format) = &literal.kind else {
            return Err((literal.span, "format_into requires a string literal".into()));
        };
        let parts = plan(format, values.len()).map_err(|e| (literal.span, e))?;
        let mut helper = self.entry.clone();
        helper.is_pub = false;
        helper.name = format!("__word_fmt_{}_{}", site.span.file_id, site.ordinal);
        helper.crate_name = site.crate_name.into();
        helper.span = site.span;
        helper.params.truncate(1);
        helper.params[0].span = dst.span;
        helper.body.clear();
        let mut writers = Vec::with_capacity(values.len());
        for (i, value) in values.iter().enumerate() {
            let ty = site.types[i + 2].as_ref();
            let scalar = self.scalars.iter().find(|(t, _)| Some(t) == ty);
            let (ownership, writer) = match (ty, scalar) {
                (_, Some((_, name))) => (Ownership::Copy, name),
                (Some(Type::Slice(elem)), None) if **elem == Type::U8 => {
                    (Ownership::View, &self.text)
                }
                _ => {
                    return Err((
                        value.span,
                        format!(
                            "format_into argument {}: expected i64, f32, f64 or Slice<u8>, got {}",
                            i + 1,
                            ty.map_or_else(|| "unknown".into(), Type::display)
                        ),
                    ))
                }
            };
            writers.push(writer);
            helper.params.push(Param {
                name: format!("value_{i}"),
                ownership,
                ty: ty.unwrap().clone(),
                refinement: None,
                span: value.span,
            });
        }
        for part in parts {
            let (writer, value) = match part {
                Part::Text(s) => {
                    let span = literal.span;
                    let text = Expr {
                        kind: ExprKind::Str(s),
                        span,
                    };
                    (&self.text, call("slice.from_str", vec![text], span))
                }
                Part::Argument(i) => {
                    let param = &helper.params[i + 1];
                    (
                        writers[i],
                        Expr {
                            kind: ExprKind::Var(param.name.clone()),
                            span: param.span,
                        },
                    )
                }
            };
            let span = value.span;
            let dest = Expr {
                kind: ExprKind::Var(helper.params[0].name.clone()),
                span: dst.span,
            };
            helper.body.push(Stmt {
                kind: StmtKind::Expr(call(writer, vec![dest, value], span)),
                span,
            });
        }
        site.args.remove(1);
        Ok(helper)
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use crate::{resolve::ResolvedWorkspace, test_support::TempDir, PkgError};

    fn resolve(source: &str) -> Result<ResolvedWorkspace, PkgError> {
        let dir = TempDir::new("format_into");
        dir.write("main.word", source);
        let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std/word-std");
        ResolvedWorkspace::from_single_file(&dir.path().join("main.word"), "macos-arm64", &std)
    }

    #[test]
    fn format_errors_point_to_the_original_argument() {
        for (args, reason, token) in [
            (r#""{""#, "invalid brace", "\""),
            (r#""}""#, "invalid brace", "\""),
            (r#""{0}", 1"#, "invalid brace", "\""),
            (r#""{}""#, "expected 1", "\""),
            (r#""{{}}", 1"#, "expected 0", "\""),
            ("pattern", "string literal", "pattern"),
            (
                r#""{}{}", 1, false"#,
                "expected i64, f32, f64 or Slice<u8>",
                "false",
            ),
        ] {
            let call = format!("    format_into(dst, {args});");
            let src = format!("use std_collections::*;\nuse std_fmt::*;\nfn render(inout dst: String, view pattern: Slice<u8>) eff {{ mem }} {{\n{call}\n}}");
            let err = resolve(&src).unwrap_err();
            assert!(err.message.contains(reason), "{err}");
            assert!(err.file.as_deref().unwrap().ends_with("main.word"));
            assert_eq!(err.line, Some(4), "{err}");
            assert_eq!(err.col, Some(call.find(token).unwrap() + 1), "{err}");
        }
    }

    #[test]
    fn format_into_dispatches_by_float_width_and_preserves_order() {
        use word_ast::{Expr, ExprKind, StmtKind};
        let ws = resolve(
            r#"use std_collections::*;
            use std_fmt::*;
            fn render(inout dst: String, x: f32) eff { mem } {
                format_into(dst, "{}:{}{}{}", x, -2.25, 3, "end");
            }"#,
        )
        .unwrap();
        let helper = ws.crates["root"]
            .resolved_program
            .functions
            .iter()
            .find(|f| f.name.starts_with("__word_fmt_"))
            .unwrap();
        let targets: Vec<_> = helper
            .body
            .iter()
            .map(|s| {
                let StmtKind::Expr(Expr {
                    kind: ExprKind::Call { callee, .. },
                    ..
                }) = &s.kind
                else {
                    panic!()
                };
                callee.as_str()
            })
            .collect();
        assert_eq!(
            targets,
            [
                "std_fmt__write_f32",
                "std_fmt__write_text",
                "std_fmt__write_f64",
                "std_fmt__write_i64",
                "std_fmt__write_text"
            ]
        );
    }

    #[test]
    fn local_format_into_keeps_its_ordinary_signature() {
        resolve("use std_fmt::*;\nfn format_into(x: i64) -> i64 { ret x; }\nfn main() -> i64 { ret format_into(0); }").unwrap();
    }
}
