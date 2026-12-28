use std::fmt;
use std::ops::{Deref, DerefMut};
use word_manifest::PkgErrorCode as ManifestCode;

macro_rules! package_codes {
    ($($code:ident),+ $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum PkgErrorCode {
            $($code,)+
            TypeMismatch,
            ClosureEffect,
            AliasConflict,
        }

        impl From<ManifestCode> for PkgErrorCode {
            fn from(code: ManifestCode) -> Self {
                match code {
                    $(ManifestCode::$code => Self::$code,)+
                }
            }
        }

        impl PkgErrorCode {
            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$code => ManifestCode::$code.as_str(),)+
                    Self::TypeMismatch => "E_TYPE_MISMATCH",
                    Self::ClosureEffect => "E_CLOSURE_EFFECT",
                    Self::AliasConflict => "E_ALIAS_CONFLICT",
                }
            }
        }
    }
}

package_codes!(
    ManifestIo,
    ManifestParse,
    DepMissing,
    Cycle,
    TargetUnsupported,
    VisibilityDenied,
    PrivateInPublic,
    DuplicateCrate,
    DuplicateSymbol,
    UnresolvedSymbol,
    ConstEval,
    ParseError,
    UnknownCrate,
    InvalidEntry,
    OpaqueViolation,
    SealUntrusted,
);

impl PartialEq<PkgErrorCode> for ManifestCode {
    fn eq(&self, other: &PkgErrorCode) -> bool {
        PkgErrorCode::from(*self) == *other
    }
}

impl fmt::Display for PkgErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PkgError(Box<Details>);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Details {
    pub code: PkgErrorCode,
    pub message: String,
    pub crate_name: Option<String>,
    pub file: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub fix_hint: Option<String>,
    pub edits: Vec<word_ast::EditCandidate>,
}

impl From<word_manifest::PkgError> for PkgError {
    fn from(mut error: word_manifest::PkgError) -> Self {
        Self(Box::new(Details {
            code: error.code.into(),
            message: std::mem::take(&mut error.message),
            crate_name: error.crate_name.take(),
            file: error.file.take(),
            line: error.line,
            col: error.col,
            fix_hint: error.fix_hint.take(),
            edits: Vec::new(),
        }))
    }
}

impl Deref for PkgError {
    type Target = Details;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for PkgError {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl PkgError {
    pub fn new(code: PkgErrorCode, message: impl Into<String>) -> Self {
        Self(Box::new(Details {
            code,
            message: message.into(),
            crate_name: None,
            file: None,
            line: None,
            col: None,
            fix_hint: None,
            edits: Vec::new(),
        }))
    }

    pub fn with_crate(mut self, crate_name: impl Into<String>) -> Self {
        self.crate_name = Some(crate_name.into());
        self
    }

    pub fn with_file(mut self, file: impl Into<String>) -> Self {
        self.file = Some(file.into());
        self
    }

    pub fn with_location(mut self, file: impl Into<String>, line: usize, col: usize) -> Self {
        self.file = Some(file.into());
        self.line = Some(line);
        self.col = Some(col);
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.fix_hint = Some(hint.into());
        self
    }
}

impl fmt::Display for PkgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.code)?;
        if let Some(crate_name) = &self.crate_name {
            write!(f, " ({})", crate_name)?;
        }
        if let Some(file) = &self.file {
            write!(f, " {}", file)?;
            if let (Some(line), Some(col)) = (self.line, self.col) {
                write!(f, ":{}:{}", line, col)?;
            } else if let Some(line) = self.line {
                write!(f, ":{}", line)?;
            }
        }
        write!(f, ": {}", self.message)?;
        if let Some(hint) = &self.fix_hint {
            write!(f, " (hint: {})", hint)?;
        }
        Ok(())
    }
}

impl std::error::Error for PkgError {}
