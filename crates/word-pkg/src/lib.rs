pub mod dce;
mod ffi;
mod opaque;
pub mod graph;
pub mod manifest;
pub mod resolve;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_p3;

use std::fmt;

pub use dce::{eliminate_dead_code, DceStats};
pub use graph::{find_std_root, CrateSpec, WorkspaceGraph};
pub use manifest::{CrateKind, DepSpec, ManifestFile, PackageManifest, WorkspaceManifest};
pub use resolve::{ResolvedCrate, ResolvedWorkspace};

/// Machine-readable diagnostic error codes for `word-pkg`.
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

/// Structured, agent-native diagnostic error produced by `word-pkg`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PkgError {
    pub code: PkgErrorCode,
    pub message: String,
    pub crate_name: Option<String>,
    pub file: Option<String>,
    pub line: Option<usize>,
    pub col: Option<usize>,
    pub fix_hint: Option<String>,
}

impl PkgError {
    pub fn new(code: PkgErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            crate_name: None,
            file: None,
            line: None,
            col: None,
            fix_hint: None,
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

    pub fn with_location(
        mut self,
        file: impl Into<String>,
        line: usize,
        col: usize,
    ) -> Self {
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

/// Normalizes a crate name into a WORD namespace identifier (`aether-core` -> `aether_core`).
pub fn normalize_crate_ident(name: &str) -> String {
    name.replace('-', "_")
}

/// Validates that a crate name is non-empty, consists of valid ASCII crate identifier characters,
/// and produces an injective normalized identifier (no leading/trailing `'_'` or `'-'`, and no
/// consecutive `'_'`/`'-'` separators that normalize to `"__"`).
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
