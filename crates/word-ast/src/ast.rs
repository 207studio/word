pub use crate::spec_read::SpecRead;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, OnceLock, RwLock};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub file_id: u32,
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub const fn new(line: usize, col: usize) -> Self {
        Self {
            file_id: 0,
            line,
            col,
        }
    }

    pub const fn with_file(file_id: u32, line: usize, col: usize) -> Self {
        Self { file_id, line, col }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    I64,
    U8,
    I8,
    I16,
    I32,
    U16,
    U32,
    U64,
    Usize,
    F32,
    F64,
    Bool,
    Unit,
    Array(Box<Type>, usize),
    NamedArray(Box<Type>, String),
    Slice(Box<Type>),
    Struct(String),
    Enum(String),
    Resource { name: String, state: String },
    Generic { name: String, args: Vec<Type> },
    TypeParam(String),
    Infer,
}

pub fn writes_output_slice(name: &str) -> bool {
    matches!(
        name,
        "io.read" | "io.read_line" | "os.cwd" | "fs.read" | "fs.read_dir" | "fs.stat" | "net.recv"
    )
}

pub fn is_spec_collection_call(name: &str) -> bool {
    !SpecRead::model_only(name) && is_proof_collection_call(name)
}

pub fn is_proof_collection_call(name: &str) -> bool {
    SpecRead::parse(name).is_some()
        || matches!(
            name,
            "seq_empty"
                | "seq_len"
                | "seq_set"
                | "seq_push"
                | "seq_pop"
                | "seq_swap"
                | "seq_view"
                | "map_empty"
                | "map_put"
                | "map_del"
                | "map_len_spec"
                | "map_put_if_absent"
                | "map_update_at"
                | "trusted_model"
                | "same_value"
                | "same_key"
                | "key_determined"
                | "perm"
        )
}

pub fn tuple_arity(name: &str) -> Option<usize> {
    let tail = name.strip_prefix("__word_tuple")?;
    let arity = match tail.split_once("__") {
        Some((_, "")) => return None,
        Some((digits, _)) => digits,
        None => tail,
    };
    let n = arity.parse::<usize>().ok()?;
    (n >= 2 && !arity.starts_with(['0', '+'])).then_some(n)
}

pub fn unpack_arity(name: &str) -> Option<usize> {
    let (arity, id) = name.strip_prefix("__word_unpack")?.split_once('_')?;
    let n = arity.parse::<usize>().ok()?;
    let id = id.parse::<usize>().ok()?;
    (n >= 2 && name == format!("__word_unpack{n}_{id}")).then_some(n)
}

pub const INVOKE_METHOD: &str = "$invoke";
pub const DISPATCH_PREFIX: &str = "$dispatch";

pub fn stored_family(name: &str) -> bool {
    name.rsplit("::")
        .next()
        .is_some_and(|base| base.starts_with("$fn"))
}

impl Type {
    pub fn stored_fn(inputs: &[(Ownership, Type)], result: Type, mut effects: Vec<String>) -> Self {
        effects.sort();
        effects.dedup();
        let modes: String = inputs
            .iter()
            .map(|(mode, _)| match mode {
                Ownership::Copy => 'c',
                Ownership::Own => 'o',
                Ownership::View => 'v',
                Ownership::Inout => 'i',
            })
            .collect();
        Type::Generic {
            name: format!("$fn{modes}${}", effects.join("$")),
            args: inputs
                .iter()
                .map(|(_, ty)| ty.clone())
                .chain([result])
                .collect(),
        }
    }

    pub fn is_stored_fn(&self) -> bool {
        matches!(self, Type::Generic { name, .. } | Type::Enum(name) if stored_family(name))
    }

    pub fn stored_signature(&self) -> Option<CallableBound> {
        let Type::Generic { name, args } = self else {
            return None;
        };
        let (modes, effects) = name
            .rsplit("::")
            .next()?
            .strip_prefix("$fn")?
            .split_once('$')?;
        let (result, inputs) = args.split_last()?;
        if inputs.len() != modes.len() {
            return None;
        }
        let inputs = inputs
            .iter()
            .zip(modes.bytes())
            .map(|(ty, mode)| {
                let ownership = match mode {
                    b'c' => Ownership::Copy,
                    b'o' => Ownership::Own,
                    b'v' => Ownership::View,
                    b'i' => Ownership::Inout,
                    _ => return None,
                };
                Some(CallableParam {
                    ownership,
                    ty: ty.clone(),
                    refinement: None,
                })
            })
            .collect::<Option<_>>()?;
        Some(CallableBound {
            kind: CallableKind::Fn,
            inputs,
            result: CallableResult {
                ty: result.clone(),
                refinement: None,
            },
            allowed_effects: effects
                .split('$')
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .collect(),
            span: Span::new(0, 0),
        })
    }

    pub fn display(&self) -> String {
        self.display_before_effects(false)
    }

    fn display_before_effects(&self, followed_by_effects: bool) -> String {
        match self {
            Type::I64 => "i64".to_string(),
            Type::U8 => "u8".to_string(),
            Type::Bool => "bool".to_string(),
            Type::Unit => "()".to_string(),
            Type::Array(elem, n) => format!("[{}; {}]", elem.display(), n),
            Type::NamedArray(elem, name) => format!("[{}; {}]", elem.display(), name),
            Type::Slice(elem) => format!("Slice<{}>", elem.display()),
            Type::Struct(name) | Type::Enum(name) => name.clone(),
            Type::Resource { name, state } => format!("{}@{}", name, state),
            Type::Generic { .. } if self.is_stored_fn() => {
                let sig = self.stored_signature().unwrap();
                let params = sig
                    .inputs
                    .iter()
                    .map(|p| format!("{}{}", source::mode(p.ownership), p.ty.display()))
                    .collect::<Vec<_>>()
                    .join(", ");
                let explicit = followed_by_effects || !sig.allowed_effects.is_empty();
                let result = sig.result.ty.display_before_effects(explicit);
                let mut text = format!("fn({params}) -> {result}");
                if !sig.allowed_effects.is_empty() {
                    text.push_str(&format!(" eff {{ {} }}", sig.allowed_effects.join(", ")));
                } else if explicit {
                    text.push_str(" eff {}");
                }
                text
            }
            Type::Generic { name, args } if tuple_arity(name) == Some(args.len()) => {
                format!("({})", display_list(args))
            }
            Type::Generic { name, args } => format!("{}<{}>", name, display_list(args)),
            Type::TypeParam(name) => name.clone(),
            Type::Infer => "_".to_string(),
            Type::I8
            | Type::I16
            | Type::I32
            | Type::U16
            | Type::U32
            | Type::U64
            | Type::Usize
            | Type::F32
            | Type::F64 => self.numeric_name().to_string(),
        }
    }

    fn numeric_name(&self) -> &'static str {
        match self {
            Type::I8 => "i8",
            Type::I16 => "i16",
            Type::I32 => "i32",
            Type::U16 => "u16",
            Type::U32 => "u32",
            Type::U64 => "u64",
            Type::Usize => "usize",
            Type::F32 => "f32",
            Type::F64 => "f64",
            _ => "",
        }
    }

    pub fn from_contextual_numeric(name: &str) -> Option<Type> {
        Some(match name {
            "i8" => Type::I8,
            "i16" => Type::I16,
            "i32" => Type::I32,
            "u16" => Type::U16,
            "u32" => Type::U32,
            "u64" => Type::U64,
            "usize" => Type::Usize,
            "f32" => Type::F32,
            "f64" => Type::F64,
            _ => return None,
        })
    }

    pub fn is_signed_int(&self) -> bool {
        matches!(self, Type::I8 | Type::I16 | Type::I32 | Type::I64)
    }

    pub fn is_unsigned_int(&self) -> bool {
        matches!(
            self,
            Type::U8 | Type::U16 | Type::U32 | Type::U64 | Type::Usize
        )
    }

    pub fn is_integer(&self) -> bool {
        self.is_signed_int() || self.is_unsigned_int()
    }

    pub fn is_float(&self) -> bool {
        matches!(self, Type::F32 | Type::F64)
    }

    pub fn is_numeric(&self) -> bool {
        self.is_integer() || self.is_float()
    }

    pub fn bit_width(&self) -> Option<u32> {
        match self {
            Type::I8 | Type::U8 => Some(8),
            Type::I16 | Type::U16 => Some(16),
            Type::I32 | Type::U32 | Type::F32 => Some(32),
            Type::I64 | Type::U64 | Type::Usize | Type::F64 => Some(64),
            _ => None,
        }
    }

    pub fn int_bounds(&self) -> Option<(i128, i128)> {
        let bits = self.bit_width()?;
        if self.is_signed_int() {
            Some((-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1))
        } else if self.is_unsigned_int() {
            Some((0, (1i128 << bits) - 1))
        } else {
            None
        }
    }

    pub fn contains_generic(&self) -> bool {
        match self {
            Type::Generic { .. } | Type::TypeParam(_) => true,
            Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => {
                elem.contains_generic()
            }
            _ => false,
        }
    }

    fn contains_generic_in(&self, proof: bool) -> bool {
        match self {
            Type::Generic { name, args } if proof && matches!(name.as_str(), "Seq" | "Map") => {
                args.iter().any(Type::contains_generic)
            }
            _ => self.contains_generic(),
        }
    }

    fn has_open_params(&self) -> bool {
        match self {
            Type::TypeParam(_) | Type::Infer => true,
            Type::Generic { args, .. } => args.iter().any(Type::has_open_params),
            Type::Array(elem, _) | Type::NamedArray(elem, _) | Type::Slice(elem) => {
                elem.has_open_params()
            }
            _ => false,
        }
    }

    pub fn can_widen_to(&self, target: &Type) -> bool {
        if self == target || (*self == Type::F32 && *target == Type::F64) {
            return true;
        }
        match (self.int_bounds(), target.int_bounds()) {
            (Some((lo, hi)), Some((to_lo, to_hi))) => to_lo <= lo && hi <= to_hi,
            _ => false,
        }
    }

    pub fn is_linear(&self) -> bool {
        match self {
            Type::Resource { .. } => true,
            Type::Enum(name) => is_builtin_os_result_enum(name),
            _ => false,
        }
    }
}

fn display_list(types: &[Type]) -> String {
    let parts: Vec<String> = types.iter().map(Type::display).collect();
    parts.join(", ")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinResource {
    File,
    TcpListener,
    TcpStream,
}

impl BuiltinResource {
    const ALL: [Self; 3] = [Self::File, Self::TcpListener, Self::TcpStream];
    const OPEN: &'static str = "Open";

    pub fn name(self) -> &'static str {
        match self {
            Self::File => "File",
            Self::TcpListener => "TcpListener",
            Self::TcpStream => "TcpStream",
        }
    }

    pub fn result_name(self) -> &'static str {
        match self {
            Self::File => "FileResult",
            Self::TcpListener => "TcpListenerResult",
            Self::TcpStream => "TcpStreamResult",
        }
    }

    pub fn ty(self) -> Type {
        Type::Resource {
            name: self.name().into(),
            state: Self::OPEN.into(),
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|kind| kind.name() == name)
    }

    pub fn from_type(ty: &Type) -> Option<Self> {
        match ty {
            Type::Resource { name, state } if state == Self::OPEN => Self::from_name(name),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum IntegerTransform {
    Binary,
    Signed,
    Unsigned,
}

impl IntegerTransform {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "wrapping_add" | "wrapping_sub" | "wrapping_mul" | "min" | "max" | "sat_sub" => {
                Some(Self::Binary)
            }
            "bits_u64_to_i64" | "bits.popcount" | "bits.clz" | "bits.ctz" => Some(Self::Signed),
            "bits_i64_to_u64" => Some(Self::Unsigned),
            _ => None,
        }
    }

    pub fn result(self, operand: Option<Type>) -> Type {
        match self {
            Self::Binary => operand.unwrap_or(Type::I64),
            Self::Signed => Type::I64,
            Self::Unsigned => Type::U64,
        }
    }
}

pub fn is_builtin_os_resource(name: &str) -> bool {
    BuiltinResource::from_name(name).is_some()
}

pub fn is_builtin_os_result_enum(name: &str) -> bool {
    BuiltinResource::ALL
        .into_iter()
        .any(|kind| kind.result_name() == name)
}

pub fn synchronization_effects(name: &str) -> Option<&'static [&'static str]> {
    Some(match name {
        "thread.spawn" => &["thread", "mem"],
        "thread.join" | "thread.wait" => &["thread"],
        "sync.wait" => &["mem", "sync", "raw_mem", "diverge"],
        "sync.wake_one" => &["mem", "sync", "raw_mem"],
        n if n.starts_with("atomic.") => &["sync", "raw_mem"],
        _ => return None,
    })
}

pub fn builtin_os_resources() -> Vec<ResourceDecl> {
    let sp = Span::new(0, 0);
    BuiltinResource::ALL
        .into_iter()
        .map(|kind| ResourceDecl {
            is_pub: true,
            crate_name: String::new(),
            name: kind.name().into(),
            states: vec![BuiltinResource::OPEN.into()],
            span: sp,
        })
        .collect()
}

pub fn builtin_os_result_enums() -> Vec<EnumDecl> {
    let sp = Span::new(0, 0);
    BuiltinResource::ALL
        .into_iter()
        .map(|kind| EnumDecl {
            is_pub: true,
            crate_name: String::new(),
            name: kind.result_name().into(),
            variants: vec![
                EnumVariantDecl {
                    name: "Ok".to_string(),
                    discriminant: 0,
                    payload: Some(kind.ty()),
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: 1,
                    payload: Some(Type::I64),
                },
            ],
            type_params: Vec::new(),
            mono_origin: None,
            span: sp,
        })
        .collect()
}

#[test]
fn builtin_os_results_carry_only_the_declared_open_handle() {
    let resources = builtin_os_resources();
    let results = builtin_os_result_enums();
    assert_eq!(resources.len(), BuiltinResource::ALL.len());
    assert_eq!(resources.len(), results.len());
    for (resource, result) in resources.iter().zip(results) {
        let kind = BuiltinResource::from_name(&resource.name).unwrap();
        assert_eq!(resource.states, ["Open"]);
        assert_eq!(result.name, format!("{}Result", resource.name));
        assert!(Type::Enum(result.name).is_linear());
        assert_eq!(result.variants[0].name, "Ok");
        let payload = result.variants[0].payload.as_ref().unwrap();
        assert_eq!(BuiltinResource::from_type(payload), Some(kind));
        assert_eq!(result.variants[1].name, "Err");
        assert_eq!(result.variants[1].payload, Some(Type::I64));
        let same_name = Type::Struct(resource.name.clone());
        assert_eq!(BuiltinResource::from_type(&same_name), None);
        let closed = Type::Resource {
            name: resource.name.clone(),
            state: "Closed".into(),
        };
        assert_eq!(BuiltinResource::from_type(&closed), None);
    }
    assert!(!is_builtin_os_resource("Handle"));
    assert!(!is_builtin_os_result_enum("HandleResult"));
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ownership {
    Copy,
    Own,
    View,
    Inout,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ownership: Ownership,
    pub ty: Type,
    pub refinement: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct UseDecl {
    pub crate_name: String,
    pub symbols: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ConstDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub ty: Type,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ResourceDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub states: Vec<String>,
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ModelField {
    pub is_ghost: bool,
    pub is_key: bool,
    pub name: String,
    pub ty: Type,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructDecl {
    pub view_fields: Vec<String>,
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub fields: Vec<(String, Type)>,
    pub defaults: Vec<Option<Expr>>,
    pub field_ranges: Vec<Option<Expr>>,
    pub is_opaque: bool,
    pub models: Vec<ModelField>,
    pub invariants: Vec<Expr>,
    pub type_params: Vec<String>,
    pub mono_origin: Option<String>,
    pub instance_args: Vec<Type>,
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CollectionKind {
    Vector,
    Map,
}

impl Type {
    pub fn collection_kind(&self) -> Option<CollectionKind> {
        match self {
            Type::Generic { name, args } if name == "Seq" && args.len() == 1 => {
                Some(CollectionKind::Vector)
            }
            Type::Generic { name, args } if name == "Map" && args.len() == 2 => {
                Some(CollectionKind::Map)
            }
            _ => None,
        }
    }
}

impl StructDecl {
    pub fn collection_kind(&self) -> Option<CollectionKind> {
        let mut kinds = self
            .models
            .iter()
            .filter_map(|model| model.ty.collection_kind());
        let kind = kinds.next()?;
        kinds.next().is_none().then_some(kind)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumVariantDecl {
    pub name: String,
    pub discriminant: i64,
    pub payload: Option<Type>,
}

#[derive(Debug, Clone)]
pub struct EnumDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub variants: Vec<EnumVariantDecl>,
    pub type_params: Vec<String>,
    pub mono_origin: Option<String>,
    pub span: Span,
}

impl EnumDecl {
    pub fn has_payloads(&self) -> bool {
        self.variants.iter().any(|v| v.payload.is_some())
    }
}

#[derive(Debug, Clone)]
pub struct TypeAlias {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub base: Type,
    pub refinement: Option<Expr>,
    #[allow(dead_code)]
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeBound {
    pub iface: String,
    pub args: Vec<Type>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Bound {
    Interface(TypeBound),
    Callable(CallableBound),
}

impl Bound {
    pub fn interface(&self) -> Option<&TypeBound> {
        match self {
            Self::Interface(bound) => Some(bound),
            Self::Callable(_) => None,
        }
    }

    pub fn callable(&self) -> Option<&CallableBound> {
        match self {
            Self::Callable(bound) => Some(bound),
            Self::Interface(_) => None,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            Self::Interface(bound) => bound.span,
            Self::Callable(bound) => bound.span,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CallableKind {
    Fn,
    FnMut,
    FnOnce,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CallableRange {
    pub lower: i128,
    pub upper: i128,
    pub upper_closed: bool,
}

impl CallableRange {
    pub fn predicate(self, subject: Subject, span: Span) -> Expr {
        let literal = |value: i128| Expr {
            span,
            kind: match i64::try_from(value) {
                Ok(n) => ExprKind::Int(n),
                Err(_) => ExprKind::SpecInt(BoundLit(value)),
            },
        };
        RangeSpec {
            lower: literal(self.lower),
            upper: literal(self.upper),
            upper_closed: self.upper_closed,
            subject,
            origin: crate::NodeKey {
                source_item: (span.file_id, u32::MAX - 2),
                lexical_child_path: vec![span.line as u32, span.col as u32],
                expansion_role: crate::ExpansionRole::Written,
            },
        }
        .into_predicate(span)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableParam {
    pub ownership: Ownership,
    pub ty: Type,
    pub refinement: Option<CallableRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableResult {
    pub ty: Type,
    pub refinement: Option<CallableRange>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct CallableBound {
    pub kind: CallableKind,
    pub inputs: Vec<CallableParam>,
    pub result: CallableResult,
    pub allowed_effects: Vec<String>,
    pub span: Span,
}

impl CallableBound {
    pub fn permits_effect(&self, effect: &str) -> bool {
        self.allowed_effects.iter().any(|allowed| {
            effect == allowed
                || matches!(
                    (effect, allowed.as_str()),
                    ("io", "io.out") | ("io.out", "io")
                )
        })
    }
}

#[derive(Debug, Clone)]
pub struct ClosureParam {
    pub name: String,
    pub ty: Option<Type>,
    pub ownership: Ownership,
    pub refinement: Option<CallableRange>,
    pub origin: Span,
}

#[derive(Debug, Clone)]
pub enum ClosureBody {
    Expr(Expr),
    Block(Vec<Stmt>),
}

#[derive(Debug, Clone)]
pub struct ClosureExpr {
    pub lexical_path: Vec<u32>,
    pub move_kw: bool,
    pub params: Vec<ClosureParam>,
    pub result_hint: Option<CallableResult>,
    pub body: ClosureBody,
    pub origin: Span,
}

mod shift;
mod source;
pub use shift::const_shift;

#[derive(Debug, Clone)]
pub struct IfaceMethodDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub ret_ownership: Ownership,
    pub ret_refinement: Option<Expr>,
    pub effects: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct IfaceDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub type_params: Vec<String>,
    pub methods: Vec<IfaceMethodDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct IfaceImplDecl {
    pub crate_name: String,
    pub type_params: Vec<String>,
    pub type_bounds: Vec<(String, Vec<Bound>)>,
    pub iface_name: String,
    pub iface_args: Vec<Type>,
    pub target_ty: Type,
    pub target_base: String,
    pub target_move_only: bool,
    pub method_fns: Vec<(String, String)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FnDecl {
    pub is_lemma: bool,
    pub is_ghost: bool,
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub ret_ownership: Ownership,
    pub ret_refinement: Option<Expr>,
    pub effects: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Vec<Stmt>,
    pub type_params: Vec<String>,
    pub type_bounds: Vec<(String, Vec<Bound>)>,
    pub mono_origin: Option<String>,
    pub method_of: Option<String>,
    pub method_name: Option<String>,
    pub is_extern_c: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct DropDecl {
    pub crate_name: String,
    pub type_name: String,
    pub type_params: Vec<String>,
    pub self_name: String,
    pub effects: Vec<String>,
    pub body: Vec<Stmt>,
    pub mono_origin: Option<String>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExternFnDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub effects: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, Default)]
pub struct Program {
    pub imports: Vec<String>,
    pub uses: Vec<UseDecl>,
    pub consts: Vec<ConstDecl>,
    pub resources: Vec<ResourceDecl>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    #[allow(dead_code)]
    pub type_aliases: Vec<TypeAlias>,
    pub ifaces: Vec<IfaceDecl>,
    pub iface_impls: Vec<IfaceImplDecl>,
    pub functions: Vec<FnDecl>,
    pub dispatch_tables: BTreeMap<String, Vec<String>>,
    pub drops: Vec<DropDecl>,
    pub extern_fns: Vec<ExternFnDecl>,
}

fn params_have_generics(params: &[Param], proof: bool) -> bool {
    params.iter().any(|p| {
        p.ty.contains_generic_in(proof) || p.refinement.as_ref().is_some_and(Expr::has_generics)
    })
}

pub fn is_static_instance_name(name: &str) -> bool {
    name.rsplit_once("__g_")
        .is_some_and(|(_, suffix)| is_closure_digest(suffix))
}

pub fn is_closure_body_name(name: &str) -> bool {
    name.strip_prefix("__closure_")
        .is_some_and(is_closure_digest)
}

fn is_closure_digest(s: &str) -> bool {
    s.len() == 16 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

impl FnDecl {
    pub fn is_proof(&self) -> bool {
        self.is_lemma || self.is_ghost
    }

    pub fn has_generics(&self) -> bool {
        !self.type_params.is_empty()
            || params_have_generics(&self.params, self.is_proof())
            || self.ret_ty.contains_generic_in(self.is_proof())
            || self.ret_refinement.as_ref().is_some_and(Expr::has_generics)
            || self.decreases.as_ref().is_some_and(Expr::has_generics)
            || self
                .requires
                .iter()
                .chain(&self.ensures)
                .any(Expr::has_generics)
            || stmts_have_generics(&self.body)
    }
}

impl Program {
    pub fn has_generics(&self) -> bool {
        let exprs = |es: &[Expr]| es.iter().any(Expr::has_generics);
        let opt = |e: &Option<Expr>| e.as_ref().is_some_and(Expr::has_generics);
        self.consts
            .iter()
            .any(|c| c.ty.contains_generic() || c.value.has_generics())
            || self
                .type_aliases
                .iter()
                .any(|a| a.base.contains_generic() || opt(&a.refinement))
            || self.structs.iter().any(|s| {
                !s.type_params.is_empty()
                    || s.fields.iter().any(|(_, t)| t.contains_generic())
                    || s.defaults.iter().any(opt)
                    || s.field_ranges.iter().any(opt)
                    || exprs(&s.invariants)
                    || s.models
                        .iter()
                        .any(|m| m.ty.contains_generic_in(true) || m.expr.has_generics())
            })
            || self.enums.iter().any(|e| {
                !e.type_params.is_empty()
                    || e.variants
                        .iter()
                        .any(|v| v.payload.as_ref().is_some_and(Type::contains_generic))
            })
            || self.functions.iter().any(FnDecl::has_generics)
            || self
                .drops
                .iter()
                .any(|d| !d.type_params.is_empty() || stmts_have_generics(&d.body))
            || self.extern_fns.iter().any(|f| {
                params_have_generics(&f.params, false)
                    || f.ret_ty.contains_generic()
                    || f.requires.iter().chain(&f.ensures).any(Expr::has_generics)
            })
    }
}

fn stmts_have_generics(stmts: &[Stmt]) -> bool {
    let arms_have = |arms: &[MatchArm]| {
        arms.iter().any(|a| {
            a.pattern.as_ref().is_some_and(Expr::has_generics) || stmts_have_generics(&a.body)
        })
    };
    stmts.iter().any(|s| match &s.kind {
        StmtKind::GhostLet { ty, value, .. } => {
            ty.contains_generic_in(true) || value.has_generics()
        }
        StmtKind::Let {
            ty,
            refinement,
            value,
            ..
        } => {
            ty.contains_generic()
                || refinement.as_ref().is_some_and(Expr::has_generics)
                || value.has_generics()
        }
        StmtKind::LetMatch {
            ty,
            refinement,
            scrutinee,
            arms,
            ..
        } => {
            ty.contains_generic()
                || refinement.as_ref().is_some_and(Expr::has_generics)
                || scrutinee.has_generics()
                || arms_have(arms)
        }
        StmtKind::Assign { value, .. } | StmtKind::FieldAssign { value, .. } => {
            value.has_generics()
        }
        StmtKind::PlaceAssign { target, value } => target.has_generics() || value.has_generics(),
        StmtKind::IndexAssign { index, value, .. } => index.has_generics() || value.has_generics(),
        StmtKind::If {
            cond,
            then_body,
            else_body,
        } => {
            cond.has_generics() || stmts_have_generics(then_body) || stmts_have_generics(else_body)
        }
        StmtKind::Match { scrutinee, arms } => scrutinee.has_generics() || arms_have(arms),
        StmtKind::While {
            test_prefix,
            cond,
            invariants,
            decreases,
            body,
        } => {
            stmts_have_generics(test_prefix)
                || cond.has_generics()
                || invariants.iter().any(Expr::has_generics)
                || decreases.as_ref().is_some_and(Expr::has_generics)
                || stmts_have_generics(body)
        }
        StmtKind::Return(e) | StmtKind::Expr(e) => e.has_generics(),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Transition { .. }
        | StmtKind::Consume { .. } => false,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn sym(&self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BoundLit(pub i128);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Subject<L = (), D = ()> {
    Param(L),
    Binding(L),
    Return(D),
    AliasParam,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RefinementKind {
    Predicate,
    Range,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RefinementLifetime {
    Once,
    Persistent,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RefinementOrigin<S = Subject> {
    pub kind: RefinementKind,
    pub subject: S,
    pub bound_nodes: Vec<crate::NodeKey>,
    pub lifetime: RefinementLifetime,
}

impl<S> RefinementOrigin<S> {
    pub fn predicate(subject: S) -> Self {
        Self {
            kind: RefinementKind::Predicate,
            subject,
            bound_nodes: Vec::new(),
            lifetime: RefinementLifetime::Once,
        }
    }

    pub fn range(subject: S, site: &crate::NodeKey) -> Self {
        let bound_nodes = (0..2)
            .map(|index| {
                let mut key = site.clone();
                key.lexical_child_path.push(index);
                key
            })
            .collect();
        Self {
            kind: RefinementKind::Range,
            subject,
            bound_nodes,
            lifetime: RefinementLifetime::Persistent,
        }
    }
}

#[derive(Debug, Clone)]
pub struct RangeSpec<E = Expr, S = Subject> {
    pub lower: E,
    pub upper: E,
    pub upper_closed: bool,
    pub subject: S,
    pub origin: crate::NodeKey,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RangeSite {
    pub subject: Subject,
    pub origin: crate::NodeKey,
}

impl RangeSpec {
    pub fn into_predicate(self, span: Span) -> Expr {
        let subject = Expr {
            span,
            kind: ExprKind::RefSubject(Arc::new(RangeSite {
                subject: self.subject,
                origin: self.origin,
            })),
        };
        let binary = |op, left, right| Expr {
            span,
            kind: ExprKind::BinOp(op, Box::new(left), Box::new(right)),
        };
        binary(
            BinOp::And,
            binary(BinOp::Le, self.lower, subject.clone()),
            binary(
                if self.upper_closed {
                    BinOp::Le
                } else {
                    BinOp::Lt
                },
                subject,
                self.upper,
            ),
        )
    }
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Quantifier {
        forall: bool,
        binder: String,
        lower: Box<Expr>,
        upper: Box<Expr>,
        inclusive: bool,
        body: Box<Expr>,
    },
    Closure(Box<ClosureExpr>),
    Int(i64),
    SpecInt(BoundLit),
    RefSubject(Arc<RangeSite>),
    Bool(bool),
    Str(String),
    Unit,
    Var(String),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    UnOp(UnOp, Box<Expr>),
    Float(u64),
    Cast(Box<Expr>, Type),
    Call {
        callee: String,
        args: Vec<Expr>,
        type_args: Vec<Type>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
        type_args: Vec<Type>,
    },
    Try(Box<Expr>),
    IfExpr {
        cond: Box<Expr>,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    MatchExpr {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    ArrayLit(Vec<Expr>),
    ArrayRepeat(Box<Expr>, usize),
    ArrayRepeatConst(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    StructLit {
        name: String,
        fields: Vec<(String, Expr)>,
        type_args: Vec<Type>,
    },
    FieldAccess(Box<Expr>, String),
    EnumVariant {
        enum_name: String,
        variant: String,
        payload: Option<Box<Expr>>,
        type_args: Vec<Type>,
    },
    NewResource {
        name: String,
        state: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TryExpansion {
    pub source_enum: String,
    pub return_enum: String,
    pub success_variant: String,
    pub residual_variant: String,
    pub payload_ty: Type,
    pub residual_ty: Option<Type>,
    pub mode: Ownership,
    pub origin: Span,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ArmOrigin {
    #[default]
    Written,
    Alternative,
    Implicit,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub origin: ArmOrigin,
    pub inout: bool,
    pub pattern: Option<Expr>,   // None = wildcard `_`
    pub binding: Option<String>, // e.g. `Event::Delta(s) => ...` binds `s`
    pub body: Vec<Stmt>,
}

pub const PATTERN_GUARD: &str = "__word_guard";

impl MatchArm {
    pub fn needs_pattern_compilation(&self) -> bool {
        let Some(pat) = &self.pattern else {
            return false;
        };
        match &pat.kind {
            ExprKind::StructLit { .. } => true,
            ExprKind::EnumVariant {
                payload: Some(arg), ..
            } => match &arg.kind {
                ExprKind::Var(_) => false,
                ExprKind::StructLit { name, fields, .. } if tuple_arity(name).is_some() => fields
                    .iter()
                    .any(|(_, e)| !matches!(e.kind, ExprKind::Var(_))),
                _ => true,
            },
            _ => pat.range_spec().is_some(),
        }
    }
}

impl Expr {
    pub fn pattern_bindings(&self) -> Vec<(&str, Span)> {
        let mut names = Vec::new();
        if matches!(self.kind, ExprKind::Var(_)) {
            return names;
        }
        let mut pending = vec![self];
        while let Some(e) = pending.pop() {
            match &e.kind {
                ExprKind::EnumVariant { payload, .. } => pending.extend(payload.as_deref()),
                ExprKind::StructLit { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|(_, e)| e))
                }
                ExprKind::Var(name) if name != "_" => names.push((name.as_str(), e.span)),
                _ => {}
            }
        }
        names
    }
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    GhostLet {
        update: bool,
        name: String,
        ty: Type,
        value: Expr,
    },
    Let {
        name: String,
        ownership: Ownership,
        ty: Type,
        refinement: Option<Expr>,
        value: Expr,
    },
    LetMatch {
        name: String,
        ownership: Ownership,
        ty: Type,
        refinement: Option<Expr>,
        scrutinee: Expr,
        arms: Vec<MatchArm>,
    },
    Assign {
        name: String,
        value: Expr,
    },
    PlaceAssign {
        target: Expr,
        value: Expr,
    },
    FieldAssign {
        target: String,
        fields: Vec<String>,
        value: Expr,
    },
    IndexAssign {
        array: String,
        fields: Vec<String>,
        index: Expr,
        value: Expr,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
    },
    While {
        test_prefix: Vec<Stmt>,
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Vec<Stmt>,
    },
    Break,
    Continue,
    Return(Expr),
    Expr(Expr),
    Transition {
        var: String,
        new_state: String,
    },
    Consume {
        var: String,
    },
}

fn turbofish(type_args: &[Type]) -> String {
    if type_args.is_empty() {
        String::new()
    } else {
        format!("::<{}>", display_list(type_args))
    }
}

fn float_source(bits: u64) -> String {
    let v = f64::from_bits(bits);
    if v.is_nan() {
        "(0.0 / 0.0)".to_string()
    } else if v.is_infinite() {
        let sign = if v < 0.0 { "-" } else { "" };
        format!("({}1.0 / 0.0)", sign)
    } else if v.is_sign_negative() {
        format!("(-{:?})", -v)
    } else {
        format!("{:?}", v)
    }
}

impl Expr {
    pub fn pattern_integer(&self) -> Option<i128> {
        match &self.kind {
            ExprKind::Int(n) => Some(i128::from(*n)),
            ExprKind::SpecInt(n) => Some(n.0),
            ExprKind::UnOp(UnOp::Neg, inner) => inner.pattern_integer()?.checked_neg(),
            _ => None,
        }
    }

    pub fn range_spec(&self) -> Option<RangeSpec<&Expr>> {
        let ExprKind::BinOp(BinOp::And, lo, hi) = &self.kind else {
            return None;
        };
        let ExprKind::BinOp(BinOp::Le, lower, left) = &lo.kind else {
            return None;
        };
        let ExprKind::BinOp(op @ (BinOp::Le | BinOp::Lt), right, upper) = &hi.kind else {
            return None;
        };
        let (ExprKind::RefSubject(a), ExprKind::RefSubject(b)) = (&left.kind, &right.kind) else {
            return None;
        };
        (a == b).then(|| RangeSpec {
            lower: lower.as_ref(),
            upper: upper.as_ref(),
            upper_closed: *op == BinOp::Le,
            subject: a.subject,
            origin: a.origin.clone(),
        })
    }

    pub fn has_range(&self) -> bool {
        let mut pending = Vec::new();
        let mut term = self;
        loop {
            if let ExprKind::BinOp(BinOp::And, left, right) = &term.kind {
                if term.range_spec().is_some() {
                    return true;
                }
                pending.push(left.as_ref());
                term = right;
            } else if let Some(next) = pending.pop() {
                term = next;
            } else {
                return false;
            }
        }
    }

    fn has_generics(&self) -> bool {
        match &self.kind {
            ExprKind::Quantifier {
                lower, upper, body, ..
            } => lower.has_generics() || upper.has_generics() || body.has_generics(),
            ExprKind::Closure(_) => true,
            ExprKind::Int(_)
            | ExprKind::SpecInt(_)
            | ExprKind::RefSubject(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Str(_)
            | ExprKind::Unit
            | ExprKind::Var(_)
            | ExprKind::NewResource { .. } => false,
            ExprKind::BinOp(_, l, r) | ExprKind::Index(l, r) => {
                l.has_generics() || r.has_generics()
            }
            ExprKind::UnOp(_, e)
            | ExprKind::ArrayRepeat(e, _)
            | ExprKind::ArrayRepeatConst(e, _)
            | ExprKind::FieldAccess(e, _) => e.has_generics(),
            ExprKind::Cast(e, ty) => ty.contains_generic() || e.has_generics(),
            ExprKind::ArrayLit(elems) => elems.iter().any(Expr::has_generics),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let type_args_are_generic = if callee.starts_with("mem.") {
                    type_args.iter().any(Type::has_open_params)
                } else {
                    !type_args.is_empty()
                };
                type_args_are_generic || args.iter().any(Expr::has_generics)
            }
            ExprKind::MethodCall {
                receiver,
                args,
                type_args,
                ..
            } => {
                !type_args.is_empty()
                    || receiver.has_generics()
                    || args.iter().any(Expr::has_generics)
            }
            ExprKind::Try(inner) => inner.has_generics(),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => {
                cond.has_generics()
                    || stmts_have_generics(then_body)
                    || stmts_have_generics(else_body)
            }
            ExprKind::MatchExpr { scrutinee, arms } => {
                scrutinee.has_generics()
                    || arms.iter().any(|a| {
                        a.pattern.as_ref().is_some_and(Expr::has_generics)
                            || stmts_have_generics(&a.body)
                    })
            }
            ExprKind::StructLit {
                fields, type_args, ..
            } => !type_args.is_empty() || fields.iter().any(|(_, v)| v.has_generics()),
            ExprKind::EnumVariant {
                payload, type_args, ..
            } => !type_args.is_empty() || payload.as_ref().is_some_and(|p| p.has_generics()),
        }
    }

    pub fn to_source(&self) -> String {
        if let Some(spec) = self.range_spec() {
            let bound = |e: &Expr| {
                e.pattern_integer()
                    .map_or_else(|| e.to_source(), |n| n.to_string())
            };
            return format!(
                "{}..{}{}",
                bound(spec.lower),
                if spec.upper_closed { "=" } else { "" },
                bound(spec.upper)
            );
        }
        match &self.kind {
            ExprKind::Quantifier {
                forall,
                binder,
                lower,
                upper,
                inclusive,
                body,
            } => format!(
                "({} {binder} in {}..{}{} => {})",
                if *forall { "forall" } else { "exists" },
                lower.to_source(),
                if *inclusive { "=" } else { "" },
                upper.to_source(),
                body.to_source()
            ),
            ExprKind::Closure(closure) => closure.to_source(),
            ExprKind::Int(n) => n.to_string(),
            ExprKind::SpecInt(n) => n.0.to_string(),
            ExprKind::RefSubject(_) => "<subject>".to_string(),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Str(s) => source::string(s),
            ExprKind::Unit => "()".to_string(),
            ExprKind::Var(s) => s.clone(),
            ExprKind::BinOp(_, _, _) => {
                let mut cur = self;
                let mut steps: Vec<(BinOp, &Expr)> = Vec::new();
                while let ExprKind::BinOp(op, l, r) = &cur.kind {
                    if cur.range_spec().is_some() {
                        break;
                    }
                    steps.push((*op, r.as_ref()));
                    cur = l.as_ref();
                }
                let mut out = cur.to_source();
                for (op, r) in steps.into_iter().rev() {
                    out = format!("({} {} {})", out, op.sym(), r.to_source());
                }
                out
            }
            ExprKind::UnOp(UnOp::Neg, e) => format!("(-{})", e.to_source()),
            ExprKind::UnOp(UnOp::Not, e) => format!("(!{})", e.to_source()),
            ExprKind::Float(bits) => float_source(*bits),
            ExprKind::Cast(e, ty) => format!("({} as {})", e.to_source(), ty.display()),
            ExprKind::Call {
                callee,
                args,
                type_args,
            } => {
                let a: Vec<String> = args.iter().map(|x| x.to_source()).collect();
                format!("{}{}({})", callee, turbofish(type_args), a.join(", "))
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } => {
                let a: Vec<String> = args.iter().map(|x| x.to_source()).collect();
                if method == INVOKE_METHOD {
                    if matches!(
                        receiver.kind,
                        ExprKind::FieldAccess(..) | ExprKind::Var(_) | ExprKind::Closure(_)
                    ) {
                        return format!("({})({})", receiver.to_source(), a.join(", "));
                    }
                    return format!("{}({})", receiver.to_source(), a.join(", "));
                }
                format!(
                    "{}.{}{}({})",
                    receiver.to_source(),
                    method,
                    turbofish(type_args),
                    a.join(", ")
                )
            }
            ExprKind::Try(inner) => format!("{}?", inner.to_source()),
            ExprKind::IfExpr {
                cond,
                then_body,
                else_body,
            } => source::conditional(cond, then_body, Some(else_body)),
            ExprKind::MatchExpr { scrutinee, arms } => source::matching(scrutinee, arms),
            ExprKind::ArrayLit(elems) => {
                let a: Vec<String> = elems.iter().map(|x| x.to_source()).collect();
                format!("[{}]", a.join(", "))
            }
            ExprKind::ArrayRepeat(val, n) => format!("[{}; {}]", val.to_source(), n),
            ExprKind::ArrayRepeatConst(val, name) => format!("[{}; {}]", val.to_source(), name),
            ExprKind::Index(arr, idx) => format!("{}[{}]", arr.to_source(), idx.to_source()),
            ExprKind::StructLit {
                name,
                fields,
                type_args,
            } => {
                if tuple_arity(name) == Some(fields.len()) {
                    return format!(
                        "({})",
                        fields
                            .iter()
                            .map(|(_, v)| v.to_source())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                }
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, v)| {
                        if k == ".." {
                            k.clone()
                        } else {
                            format!("{}: {}", k, v.to_source())
                        }
                    })
                    .collect();
                format!("{}{} {{ {} }}", name, turbofish(type_args), fs.join(", "))
            }
            ExprKind::FieldAccess(base, field) => format!("{}.{}", base.to_source(), field),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
                type_args,
            } => {
                let base = if enum_name.is_empty() {
                    format!(".{}", variant)
                } else {
                    format!("{}{}::{}", enum_name, turbofish(type_args), variant)
                };
                match payload {
                    Some(p) if matches!(&p.kind, ExprKind::StructLit { name, .. } if tuple_arity(name).is_some()) =>
                    {
                        format!("{}{}", base, p.to_source())
                    }
                    Some(p) => format!("{}({})", base, p.to_source()),
                    None => base,
                }
            }
            ExprKind::NewResource { name, state } => format!("new {}@{}", name, state),
        }
    }
}

const DROP_WALK_DEPTH: usize = 64;
const DROP_WALK_TYPE_NODES: usize = 256;

#[cfg(test)]
mod drop_tests;

fn fits_budget(ty: &Type, budget: &mut usize) -> bool {
    let Some(left) = budget.checked_sub(1) else {
        return false;
    };
    *budget = left;
    match ty {
        Type::Array(e, _) | Type::NamedArray(e, _) | Type::Slice(e) => fits_budget(e, budget),
        Type::Generic { args, .. } => args.iter().all(|a| fits_budget(a, budget)),
        _ => true,
    }
}

#[derive(Debug, Clone)]
struct TypeShape {
    type_params: Vec<String>,
    members: Vec<Type>,
}

#[derive(Debug, Clone, Default)]
struct NamedShapes {
    definitions: Vec<TypeShape>,
    struct_kind: OnceLock<DropKind>,
    enum_kind: OnceLock<DropKind>,
}

#[derive(Debug, Clone, Default)]
struct DropMemo<T>(Arc<RwLock<HashMap<Type, T>>>);

impl<T: Clone> DropMemo<T> {
    fn query(&self, ty: &Type, overflow: T, compute: impl FnOnce() -> T) -> T {
        if !fits_budget(ty, &mut { DROP_WALK_TYPE_NODES }) {
            return overflow;
        }
        if let Some(result) = self.0.read().unwrap().get(ty) {
            return result.clone();
        }
        let result = compute();
        self.0.write().unwrap().insert(ty.clone(), result.clone());
        result
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
enum DropKind {
    #[default]
    Copy,
    Linear,
    Drop,
}

#[derive(Default)]
struct DropWalk<'a> {
    seen: HashSet<Type>,
    kind: DropKind,
    effects: Option<&'a mut BTreeSet<String>>,
    caller_crate: Option<&'a str>,
    sealed: Option<&'a BTreeMap<String, BTreeSet<String>>>,
}

#[derive(Debug, Clone, Default)]
pub struct DropInfo {
    drops: HashMap<String, DropDecl>,
    shapes: HashMap<String, NamedShapes>,
    instance_kinds: DropMemo<DropKind>,
    effects: DropMemo<BTreeSet<String>>,
}

fn registry_keys(crate_name: &str, name: &str) -> Vec<String> {
    let mut keys = vec![name.to_string()];
    if !crate_name.is_empty() && !name.contains("::") {
        keys.push(format!("{}::{}", crate_name, name));
    }
    keys
}

fn substitute(ty: &Type, params: &[String], args: &[Type]) -> Type {
    let sub = |t: &Type| Box::new(substitute(t, params, args));
    match ty {
        Type::TypeParam(p) => params
            .iter()
            .position(|x| x == p)
            .and_then(|i| args.get(i))
            .unwrap_or(ty)
            .clone(),
        Type::Array(e, n) => Type::Array(sub(e), *n),
        Type::NamedArray(e, n) => Type::NamedArray(sub(e), n.clone()),
        Type::Slice(e) => Type::Slice(sub(e)),
        Type::Generic { name, args: inner } => Type::Generic {
            name: name.clone(),
            args: inner.iter().map(|t| substitute(t, params, args)).collect(),
        },
        _ => ty.clone(),
    }
}

impl DropInfo {
    pub fn new(program: &Program) -> Self {
        let mut info = DropInfo::default();
        for d in &program.drops {
            for key in registry_keys(&d.crate_name, &d.type_name) {
                info.drops.entry(key).or_insert_with(|| d.clone());
            }
        }
        for s in &program.structs {
            info.add_shape(
                &s.crate_name,
                &s.name,
                &s.type_params,
                s.fields.iter().map(|(_, t)| t.clone()).collect(),
            );
        }
        for e in program.enums.iter().chain(builtin_os_result_enums().iter()) {
            info.add_shape(
                &e.crate_name,
                &e.name,
                &e.type_params,
                e.variants
                    .iter()
                    .filter_map(|v| v.payload.clone())
                    .collect(),
            );
        }
        info
    }

    fn add_shape(&mut self, crate_name: &str, name: &str, params: &[String], members: Vec<Type>) {
        for key in registry_keys(crate_name, name) {
            let entry = self.shapes.entry(key).or_default();
            entry.definitions.push(TypeShape {
                type_params: params.to_vec(),
                members: members.clone(),
            });
        }
    }

    pub fn decl(&self, name: &str) -> Option<&DropDecl> {
        self.drops.get(name)
    }

    pub fn effects(&self, ty: &Type) -> BTreeSet<String> {
        self.effects.query(ty, BTreeSet::new(), || {
            let mut out = BTreeSet::new();
            let mut walk = DropWalk {
                effects: Some(&mut out),
                ..DropWalk::default()
            };
            self.walk(ty, 0, &mut walk);
            out
        })
    }

    pub fn visible_effects(
        &self,
        ty: &Type,
        caller_crate: &str,
        sealed: &BTreeMap<String, BTreeSet<String>>,
    ) -> BTreeSet<String> {
        if sealed.is_empty() {
            return self.effects(ty);
        }
        let mut out = BTreeSet::new();
        let mut walk = DropWalk {
            effects: Some(&mut out),
            caller_crate: Some(caller_crate),
            sealed: Some(sealed),
            ..DropWalk::default()
        };
        self.walk(ty, 0, &mut walk);
        out
    }

    pub fn needs_drop(&self, ty: &Type) -> bool {
        self.kind(ty) == DropKind::Drop
    }

    pub fn is_move_only(&self, ty: &Type) -> bool {
        self.kind(ty) != DropKind::Copy
    }

    fn kind(&self, ty: &Type) -> DropKind {
        let compute = || {
            let mut walk = DropWalk::default();
            self.walk(ty, 0, &mut walk);
            walk.kind
        };
        let named = match ty {
            Type::Struct(n) => self.shapes.get(n).map(|entry| &entry.struct_kind),
            Type::Enum(n) => self.shapes.get(n).map(|entry| &entry.enum_kind),
            Type::Array(..) | Type::NamedArray(..) | Type::Slice(_) | Type::Generic { .. } => None,
            _ if ty.is_linear() => return DropKind::Linear,
            _ => return DropKind::Copy,
        };
        match named {
            Some(kind) => *kind.get_or_init(compute),
            None => self.instance_kinds.query(ty, DropKind::Drop, compute),
        }
    }

    fn walk(&self, ty: &Type, depth: usize, walk: &mut DropWalk<'_>) {
        #[cfg(test)]
        drop_tests::VISITS.with(|n| n.set(n.get() + 1));
        if depth > DROP_WALK_DEPTH || !fits_budget(ty, &mut { DROP_WALK_TYPE_NODES }) {
            walk.kind = DropKind::Drop;
            return;
        }
        if !walk.seen.insert(ty.clone()) {
            return;
        }
        if walk.effects.is_none() && ty.is_linear() {
            walk.kind = DropKind::Linear;
        }
        let (name, args): (&str, &[Type]) = match ty {
            Type::Array(e, _) | Type::NamedArray(e, _) => return self.walk(e, depth + 1, walk),
            Type::Struct(n) | Type::Enum(n) => (n, &[]),
            Type::Generic { name, args } => (name, args),
            _ => return,
        };
        if let Some(decl) = self.drops.get(name) {
            if let Some(out) = &mut walk.effects {
                for eff in &decl.effects {
                    let hidden =
                        walk.caller_crate
                            .zip(walk.sealed)
                            .is_some_and(|(caller, sealed)| {
                                caller != decl.crate_name
                                    && sealed
                                        .get(&decl.crate_name)
                                        .is_some_and(|set| set.contains(eff))
                            });
                    if !hidden {
                        out.insert(eff.clone());
                    }
                }
            } else {
                walk.kind = DropKind::Drop;
                return;
            }
        }
        if walk.effects.is_some() {
            for arg in args {
                self.walk(arg, depth + 1, walk);
            }
        }
        let Some(entry) = self.shapes.get(name) else {
            return;
        };
        for shape in &entry.definitions {
            for member in &shape.members {
                if args.is_empty() || shape.type_params.is_empty() {
                    self.walk(member, depth + 1, walk);
                } else {
                    let member = substitute(member, &shape.type_params, args);
                    self.walk(&member, depth + 1, walk);
                }
                if walk.effects.is_none() && walk.kind == DropKind::Drop {
                    return;
                }
            }
        }
    }
}
