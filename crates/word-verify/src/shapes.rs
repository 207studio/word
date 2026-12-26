use std::cell::RefCell;
use std::collections::HashMap;
use word_ast::ast::*;
use word_smt::LinExpr;

use crate::state::VerifyState;
use crate::UnitCx;

pub(crate) const EXPANDED_PATH_LIMIT: u64 = 256;
pub(crate) const SLICE_PATH_LIMIT: u64 = 4096;
const SAME_NAME_NESTING_LIMIT: usize = 8;

#[derive(Clone, Copy, Default)]
pub(crate) struct Shape {
    pub(crate) paths: u64,
    pub(crate) slice_paths: u64,
    pub(crate) invariants: bool,
}

#[derive(Default)]
pub(crate) struct Shapes(RefCell<HashMap<String, Shape>>);

pub(crate) type FieldTypes<'s> = &'s dyn Fn(&str, &[Type]) -> Option<Vec<Type>>;

pub(crate) struct ShapeSource<'s> {
    pub(crate) fields: FieldTypes<'s>,
    pub(crate) invariants: &'s dyn Fn(&str) -> bool,
}

pub(crate) fn type_key(name: &str, args: &[Type]) -> String {
    if args.is_empty() {
        name.to_string()
    } else {
        let args: Vec<String> = args.iter().map(Type::display).collect();
        format!("{}<{}>", name, args.join(","))
    }
}

impl Shapes {
    pub(crate) fn of(&self, name: &str, args: &[Type], source: &ShapeSource<'_>) -> Shape {
        self.walk(name, args, source, &mut Vec::new())
    }

    fn walk(
        &self,
        name: &str,
        args: &[Type],
        source: &ShapeSource<'_>,
        active: &mut Vec<String>,
    ) -> Shape {
        let key = type_key(name, args);
        if let Some(shape) = self.0.borrow().get(&key) {
            return *shape;
        }
        if active.iter().filter(|n| *n == name).count() >= SAME_NAME_NESTING_LIMIT {
            return Shape {
                paths: u64::MAX,
                slice_paths: 1,
                invariants: true,
            };
        }
        active.push(name.to_string());
        self.0.borrow_mut().insert(key.clone(), Shape::default());
        let mut shape = Shape {
            invariants: (source.invariants)(name),
            ..Shape::default()
        };
        for ty in (source.fields)(name, args).unwrap_or_default() {
            let field = self.field(&ty, source, active);
            shape.paths = shape.paths.saturating_add(field.paths.saturating_add(1));
            shape.slice_paths = shape.slice_paths.saturating_add(field.slice_paths);
            shape.invariants |= field.invariants;
        }
        active.pop();
        self.0.borrow_mut().insert(key, shape);
        shape
    }

    fn field(&self, ty: &Type, source: &ShapeSource<'_>, active: &mut Vec<String>) -> Shape {
        let carrier = Shape {
            slice_paths: 1,
            ..Shape::default()
        };
        match ty {
            Type::Slice(_) | Type::Enum(_) | Type::TypeParam(_) => carrier,
            Type::Array(e, _) | Type::NamedArray(e, _) => {
                let element = self.field(e, source, active);
                Shape {
                    paths: 0,
                    slice_paths: element.slice_paths.min(1),
                    invariants: element.invariants,
                }
            }
            Type::Struct(sub) => self.walk(sub, &[], source, active),
            Type::Generic { name, args } if (source.fields)(name, args).is_some() => {
                self.walk(name, args, source, active)
            }
            Type::Generic { .. } => carrier,
            _ => Shape::default(),
        }
    }
}

impl<'a> UnitCx<'_, 'a> {
    pub(crate) fn struct_shape(&self, name: &str, args: &[Type]) -> Shape {
        let fields = |n: &str, a: &[Type]| {
            self.struct_fields_substituted(n, a)
                .map(|fs| fs.into_iter().map(|(_, t, _)| t).collect())
        };
        let invariants = |n: &str| {
            self.types.struct_decl("", n).is_some_and(|d| {
                !d.invariants.is_empty() || d.field_ranges.iter().any(Option::is_some)
            })
        };
        self.shapes.of(
            name,
            args,
            &ShapeSource {
                fields: &fields,
                invariants: &invariants,
            },
        )
    }

    pub(crate) fn expands(&self, name: &str, args: &[Type]) -> bool {
        let shape = self.struct_shape(name, args);
        shape.paths <= EXPANDED_PATH_LIMIT || (1..=SLICE_PATH_LIMIT).contains(&shape.slice_paths)
    }

    pub(crate) fn expands_into(&self, st: &mut VerifyState, name: &str, args: &[Type]) -> bool {
        let expands = self.expands(name, args);
        st.derived_paths |= !expands;
        expands
    }

    pub(crate) fn mark_unexpanded(subst: &mut HashMap<String, LinExpr>, prefix: &str) {
        subst.insert(format!("{}.*", prefix), LinExpr::constant(0));
    }

    pub(crate) fn oversized_structs(&self) -> Vec<(String, String, Span)> {
        self.program
            .structs
            .iter()
            .filter(|s| {
                s.type_params.is_empty()
                    && self.struct_shape(&s.name, &[]).slice_paths > SLICE_PATH_LIMIT
            })
            .map(|s| (s.name.clone(), s.crate_name.clone(), s.span))
            .collect()
    }
}

pub(crate) fn hidden_by_truncation(subst: &HashMap<String, LinExpr>, path: &str) -> bool {
    subst.keys().any(|k| {
        k.strip_suffix('*')
            .is_some_and(|prefix| path.starts_with(prefix))
    })
}
