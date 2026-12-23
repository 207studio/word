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

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    I64,
    U8,
    Bool,
    Unit,
    Array(Box<Type>, usize),
    NamedArray(Box<Type>, String),
    Slice(Box<Type>),
    Struct(String),
    Enum(String),
    Resource { name: String, state: String },
}

impl Type {
    pub fn display(&self) -> String {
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

pub fn is_builtin_os_resource(name: &str) -> bool {
    matches!(name, "File" | "TcpListener" | "TcpStream")
}

pub fn is_builtin_os_result_enum(name: &str) -> bool {
    matches!(name, "FileResult" | "TcpListenerResult" | "TcpStreamResult")
}

pub fn builtin_os_resources() -> Vec<ResourceDecl> {
    let sp = Span::new(0, 0);
    ["File", "TcpListener", "TcpStream"]
        .iter()
        .map(|name| ResourceDecl {
            is_pub: true,
            crate_name: String::new(),
            name: (*name).to_string(),
            states: vec!["Open".to_string()],
            span: sp,
        })
        .collect()
}

pub fn builtin_os_result_enums() -> Vec<EnumDecl> {
    let sp = Span::new(0, 0);
    let specs = [
        ("FileResult", "File"),
        ("TcpListenerResult", "TcpListener"),
        ("TcpStreamResult", "TcpStream"),
    ];
    specs
        .iter()
        .map(|(ename, rname)| EnumDecl {
            is_pub: true,
            crate_name: String::new(),
            name: (*ename).to_string(),
            variants: vec![
                EnumVariantDecl {
                    name: "Ok".to_string(),
                    discriminant: 0,
                    payload: Some(Type::Resource {
                        name: (*rname).to_string(),
                        state: "Open".to_string(),
                    }),
                },
                EnumVariantDecl {
                    name: "Err".to_string(),
                    discriminant: 1,
                    payload: Some(Type::I64),
                },
            ],
            span: sp,
        })
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ownership {
    Copy,
    Own,
    View,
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
pub struct StructDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub fields: Vec<(String, Type)>,
    pub defaults: Vec<Option<Expr>>,
    #[allow(dead_code)]
    pub span: Span,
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

#[derive(Debug, Clone)]
pub struct FnDecl {
    pub is_pub: bool,
    pub crate_name: String,
    pub name: String,
    pub params: Vec<Param>,
    pub ret_ty: Type,
    pub ret_refinement: Option<Expr>,
    pub effects: Vec<String>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Program {
    pub imports: Vec<String>,
    pub uses: Vec<UseDecl>,
    pub consts: Vec<ConstDecl>,
    pub resources: Vec<ResourceDecl>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    #[allow(dead_code)]
    pub type_aliases: Vec<TypeAlias>,
    pub functions: Vec<FnDecl>,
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

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(i64),
    Bool(bool),
    Str(String),
    Unit,
    Var(String),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    UnOp(UnOp, Box<Expr>),
    Call {
        callee: String,
        args: Vec<Expr>,
    },
    ArrayLit(Vec<Expr>),
    ArrayRepeat(Box<Expr>, usize),
    ArrayRepeatConst(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    StructLit {
        name: String,
        fields: Vec<(String, Expr)>,
    },
    FieldAccess(Box<Expr>, String),
    EnumVariant {
        enum_name: String,
        variant: String,
        payload: Option<Box<Expr>>,
    },
    NewResource {
        name: String,
        state: String,
    },
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: Option<Expr>,   // None = wildcard `_`
    pub binding: Option<String>, // e.g. `Event::Delta(s) => ...` binds `s`
    pub body: Vec<Stmt>,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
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
    FieldAssign {
        target: String,
        fields: Vec<String>,
        value: Expr,
    },
    IndexAssign {
        array: String,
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
        cond: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Vec<Stmt>,
    },
    Break,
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

impl Expr {
    pub fn to_source(&self) -> String {
        match &self.kind {
            ExprKind::Int(n) => n.to_string(),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Str(s) => format!("\"{}\"", s),
            ExprKind::Unit => "()".to_string(),
            ExprKind::Var(s) => s.clone(),
            ExprKind::BinOp(op, l, r) => format!("({} {} {})", l.to_source(), op.sym(), r.to_source()),
            ExprKind::UnOp(UnOp::Neg, e) => format!("(-{})", e.to_source()),
            ExprKind::UnOp(UnOp::Not, e) => format!("(!{})", e.to_source()),
            ExprKind::Call { callee, args } => {
                let a: Vec<String> = args.iter().map(|x| x.to_source()).collect();
                format!("{}({})", callee, a.join(", "))
            }
            ExprKind::ArrayLit(elems) => {
                let a: Vec<String> = elems.iter().map(|x| x.to_source()).collect();
                format!("[{}]", a.join(", "))
            }
            ExprKind::ArrayRepeat(val, n) => format!("[{}; {}]", val.to_source(), n),
            ExprKind::ArrayRepeatConst(val, name) => format!("[{}; {}]", val.to_source(), name),
            ExprKind::Index(arr, idx) => format!("{}[{}]", arr.to_source(), idx.to_source()),
            ExprKind::StructLit { name, fields } => {
                let fs: Vec<String> = fields.iter().map(|(k, v)| format!("{}: {}", k, v.to_source())).collect();
                format!("{} {{ {} }}", name, fs.join(", "))
            }
            ExprKind::FieldAccess(base, field) => format!("{}.{}", base.to_source(), field),
            ExprKind::EnumVariant {
                enum_name,
                variant,
                payload,
            } => match payload {
                Some(p) => format!("{}::{}({})", enum_name, variant, p.to_source()),
                None => format!("{}::{}", enum_name, variant),
            },
            ExprKind::NewResource { name, state } => format!("new {}@{}", name, state),
        }
    }
}
