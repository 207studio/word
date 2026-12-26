use std::collections::{BTreeMap, HashMap};

use word_ast::ast::Span;
use word_ast::sourcemap::SourceMap;
use word_parse::lexer::{Token, TokenKind};

use super::{
    span_error, AliasDecl, FileScope, RawCatalog, RawSymKind, ResolvedExports, TokenizedFile,
};
use crate::graph::{CrateSpec, WorkspaceGraph};
use crate::{normalize_crate_ident, PkgError, PkgErrorCode};

pub(crate) const MAX_ALIAS_NODES: usize = 1 << 17;
pub(crate) const MAX_CRATE_ALIAS_NODES: usize = 1 << 20;

pub(super) struct AliasScope<'a> {
    pub spec: &'a CrateSpec,
    pub graph: &'a WorkspaceGraph,
    pub own: &'a RawCatalog,
    pub file_scopes: &'a [FileScope],
    pub exports: &'a BTreeMap<String, ResolvedExports>,
    pub source_map: &'a SourceMap,
}

#[derive(Clone, Copy)]
enum Target {
    Local(usize),
    Expanded(usize),
}

struct Path<'a> {
    segments: Vec<&'a str>,
    span: Span,
    declares: bool,
}

fn paths(tokens: &[Token]) -> Vec<Path<'_>> {
    let mut out: Vec<Path<'_>> = Vec::new();
    for (i, token) in tokens.iter().enumerate() {
        let TokenKind::Ident(word) = &token.kind else {
            continue;
        };
        let previous = i.checked_sub(1).map(|p| &tokens[p].kind);
        let continues = previous == Some(&TokenKind::ColonColon)
            && i >= 2
            && matches!(tokens[i - 2].kind, TokenKind::Ident(_));
        match out.last_mut() {
            Some(path) if continues => path.segments.push(word),
            _ => out.push(Path {
                segments: vec![word],
                span: token.span,
                declares: previous == Some(&TokenKind::Type),
            }),
        }
    }
    out
}

impl AliasScope<'_> {
    fn exported(&self, dep: &str, name: &str) -> Option<Target> {
        let nodes = self.exports.get(dep)?.alias_nodes.get(name)?;
        Some(Target::Expanded(*nodes))
    }

    fn target(&self, path: &Path<'_>, file: usize, local: &HashMap<&str, usize>) -> Option<Target> {
        let head = path.segments[0];
        let own = |name: &str| local.get(name).copied().map(Target::Local);
        if self.own.symbols.contains_key(head) {
            return own(head);
        }
        let scope = &self.file_scopes[file];
        let imported = scope
            .explicit
            .get(head)
            .or_else(|| scope.wildcard.get(head))
            .into_iter()
            .flatten()
            .filter(|(_, _, kind)| *kind == RawSymKind::TypeAlias)
            .find_map(|(dep, sym, _)| {
                if *dep == self.spec.name {
                    own(sym)
                } else {
                    self.exported(dep, sym)
                }
            });
        if imported.is_some() {
            return imported;
        }
        let name = path.segments.get(1)?;
        let ident = normalize_crate_ident(head);
        if ident == self.spec.ident {
            return own(name);
        }
        let dep = self
            .spec
            .deps
            .iter()
            .find(|dep| self.graph.crates[*dep].ident == ident)?;
        self.exported(dep, name)
    }

    fn over_budget(&self, message: String, span: Span) -> PkgError {
        span_error(
            PkgErrorCode::ParseError,
            message,
            &self.spec.name,
            span,
            self.source_map,
            "declare a struct for the repeated part so each level names it instead of copying it",
        )
    }

    pub(super) fn expanded_sizes(
        &self,
        files: &[TokenizedFile],
        decls: &[AliasDecl],
    ) -> Result<BTreeMap<String, usize>, PkgError> {
        let mut local: HashMap<&str, usize> = HashMap::new();
        for (i, decl) in decls.iter().enumerate() {
            local.entry(&decl.name).or_insert(i);
        }
        let mut written = vec![0usize; decls.len()];
        let mut inner: Vec<Vec<usize>> = vec![Vec::new(); decls.len()];
        for (i, decl) in decls.iter().enumerate() {
            let body = decl
                .tokens
                .iter()
                .position(|t| t.kind == TokenKind::Eq)
                .map_or(&[][..], |at| &decl.tokens[at + 1..]);
            written[i] = body.iter().filter(|t| is_leaf(&t.kind)).count();
            for path in paths(body) {
                match self.target(&path, decl.file, &local) {
                    Some(Target::Local(j)) => inner[i].push(j),
                    Some(Target::Expanded(nodes)) => written[i] = written[i].saturating_add(nodes),
                    None => written[i] = written[i].saturating_add(1),
                }
            }
        }

        let mut sizes: Vec<Option<usize>> = vec![None; decls.len()];
        let mut entered = vec![false; decls.len()];
        for root in 0..decls.len() {
            if entered[root] {
                continue;
            }
            entered[root] = true;
            let mut stack = vec![(root, 0usize)];
            while let Some((i, next)) = stack.last_mut() {
                let i = *i;
                if let Some(&j) = inner[i].get(*next) {
                    *next += 1;
                    if !entered[j] {
                        entered[j] = true;
                        stack.push((j, 0));
                    }
                    continue;
                }
                stack.pop();
                let size = inner[i].iter().fold(written[i], |sum, &j| {
                    sum.saturating_add(sizes[j].unwrap_or(1))
                });
                if size > MAX_ALIAS_NODES {
                    let decl = &decls[i];
                    return Err(self.over_budget(
                        format!(
                            "expanded size of type alias '{}' exceeds maximum limit ({MAX_ALIAS_NODES})",
                            decl.name
                        ),
                        decl.tokens[0].span,
                    ));
                }
                sizes[i] = Some(size);
            }
        }

        let mut copied = 0usize;
        for (file, tf) in files.iter().enumerate() {
            for path in paths(&tf.tokens).iter().filter(|p| !p.declares) {
                let nodes = match self.target(path, file, &local) {
                    Some(Target::Local(j)) => sizes[j].unwrap_or(1),
                    Some(Target::Expanded(nodes)) => nodes,
                    None => continue,
                };
                copied = copied.saturating_add(nodes.saturating_sub(1));
                if copied > MAX_CRATE_ALIAS_NODES {
                    return Err(self.over_budget(
                        format!(
                            "type aliases of crate '{}' expand past the maximum limit ({MAX_CRATE_ALIAS_NODES}) at this use of '{}'",
                            self.spec.name,
                            path.segments.join("::")
                        ),
                        path.span,
                    ));
                }
            }
        }
        Ok(decls
            .iter()
            .zip(sizes)
            .map(|(decl, size)| (decl.name.clone(), size.unwrap_or(1)))
            .collect())
    }
}

fn is_leaf(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::I64
            | TokenKind::Bool
            | TokenKind::True
            | TokenKind::False
            | TokenKind::Int(_)
            | TokenKind::IntMinMag
            | TokenKind::WideMagnitude(_)
            | TokenKind::Float(_)
            | TokenKind::Str(_)
    )
}
