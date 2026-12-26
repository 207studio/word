use crate::LocalId;
use std::collections::BTreeMap;
use word_ast::{CallableBound, CallableKind, Span, Type};

pub type CallableSig = CallableBound;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ClosureKey {
    pub owner_template: String,
    pub lexical_path: Vec<u32>,
    pub outer_substitution: Vec<Type>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceId {
    pub root: LocalId,
    pub fields: Vec<usize>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CaptureMode {
    Copy,
    Shared,
    Unique,
    Move,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Capture {
    pub source: PlaceId,
    pub name: String,
    pub fields: Vec<String>,
    pub mode: CaptureMode,
    pub ty: Type,
    pub origin: Span,
    pub first_use: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClosurePlan {
    pub key: ClosureKey,
    pub signature: CallableSig,
    pub captures: Vec<Capture>,
    pub call_kind: CallableKind,
    pub effects: Vec<String>,
    pub body_definition: String,
    pub origin: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StaticArg {
    pub key: ClosureKey,
    pub signature: CallableSig,
    pub captures: Vec<(CaptureMode, Type)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InstanceKey {
    pub definition: String,
    pub concrete_type_args: Vec<Type>,
    pub ordered_static_args: Vec<StaticArg>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticApply {
    pub key: ClosureKey,
    pub origin: Span,
}

#[derive(Debug, Default, Clone)]
pub struct Elaboration {
    pub closures: BTreeMap<ClosureKey, ClosurePlan>,
    pub locals: BTreeMap<(String, LocalId), ClosureKey>,
    pub applies: Vec<StaticApply>,
}
