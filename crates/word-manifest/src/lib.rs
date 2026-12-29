pub mod graph;
pub mod manifest;

use std::fmt;
use std::ops::{Deref, DerefMut};

pub use graph::{find_std_root, CrateSpec, KitRoots, WorkspaceGraph};
pub use manifest::{
    CrateKind, DepSpec, LinkManifest, ManifestFile, PackageManifest, PalManifest, WorkspaceManifest,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PkgErrorCode {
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
}

impl PkgErrorCode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            PkgErrorCode::ManifestIo => "E_MANIFEST_IO",
            PkgErrorCode::ManifestParse => "E_MANIFEST_PARSE",
            PkgErrorCode::DepMissing => "E_DEP_MISSING",
            PkgErrorCode::Cycle => "E_CYCLE",
            PkgErrorCode::TargetUnsupported => "E_TARGET_UNSUPPORTED",
            PkgErrorCode::VisibilityDenied => "E_VISIBILITY_DENIED",
            PkgErrorCode::PrivateInPublic => "E_PRIVATE_IN_PUBLIC",
            PkgErrorCode::DuplicateCrate => "E_DUPLICATE_CRATE",
            PkgErrorCode::DuplicateSymbol => "E_DUPLICATE_SYMBOL",
            PkgErrorCode::UnresolvedSymbol => "E_UNRESOLVED_SYMBOL",
            PkgErrorCode::ConstEval => "E_CONST_EVAL",
            PkgErrorCode::ParseError => "E_PARSE_ERROR",
            PkgErrorCode::UnknownCrate => "E_UNKNOWN_CRATE",
            PkgErrorCode::InvalidEntry => "E_INVALID_ENTRY",
            PkgErrorCode::OpaqueViolation => "E_OPAQUE",
            PkgErrorCode::SealUntrusted => "E_SEAL_UNTRUSTED",
        }
    }
}

impl fmt::Display for PkgErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

pub type PkgError = PackageError<()>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackageError<E> {
    details: Box<PkgErrorDetails>,
    pub edits: E,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PkgErrorDetails {
    pub code: PkgErrorCode,
    pub message: String,
    pub crate_name: Option<String>,
    pub file: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub fix_hint: Option<String>,
}

impl<T> From<PkgError> for PackageError<Vec<T>> {
    fn from(error: PkgError) -> Self {
        Self {
            details: error.details,
            edits: Vec::new(),
        }
    }
}

impl<E> Deref for PackageError<E> {
    type Target = PkgErrorDetails;

    fn deref(&self) -> &PkgErrorDetails {
        &self.details
    }
}

impl<E> DerefMut for PackageError<E> {
    fn deref_mut(&mut self) -> &mut PkgErrorDetails {
        &mut self.details
    }
}

impl<E: Default> PackageError<E> {
    pub fn new(code: PkgErrorCode, message: impl Into<String>) -> Self {
        Self {
            details: Box::new(PkgErrorDetails {
                code,
                message: message.into(),
                crate_name: None,
                file: None,
                line: None,
                col: None,
                fix_hint: None,
            }),
            edits: E::default(),
        }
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

impl<E> fmt::Display for PackageError<E> {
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

impl<E: fmt::Debug> std::error::Error for PackageError<E> {}

pub fn normalize_crate_ident(name: &str) -> String {
    name.replace('-', "_")
}

pub fn is_valid_crate_name(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !first.is_ascii_alphabetic() {
        return false;
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
        return false;
    }
    let norm = normalize_crate_ident(name);
    !norm.starts_with('_') && !norm.ends_with('_') && !norm.contains("__")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pkg_error_stays_small_and_keeps_its_display_format() {
        assert_eq!(
            std::mem::size_of::<PkgError>(),
            std::mem::size_of::<usize>()
        );

        let bare = PkgError::new(PkgErrorCode::Cycle, "loop");
        assert_eq!(bare.to_string(), "[E_CYCLE]: loop");

        let full = bare
            .clone()
            .with_crate("app")
            .with_location("src/lib.w", 3, 7)
            .with_hint("break it");
        assert_eq!(
            full.to_string(),
            "[E_CYCLE] (app) src/lib.w:3:7: loop (hint: break it)"
        );

        let mut line_only = bare.with_file("Word.toml");
        assert_eq!(line_only.to_string(), "[E_CYCLE] Word.toml: loop");
        line_only.line = Some(9);
        assert_eq!(line_only.to_string(), "[E_CYCLE] Word.toml:9: loop");
    }
}
