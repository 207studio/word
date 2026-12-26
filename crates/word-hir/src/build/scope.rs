use std::collections::HashMap;

use word_ast::ast::Span;

use crate::hir::HirLocal;
use crate::ids::LocalId;
use crate::ty::HirTy;
use crate::typeck::unknown;

#[derive(Default)]
pub(crate) struct Locals {
    list: Vec<HirLocal>,
    visible: HashMap<String, Vec<LocalId>>,
    stack: Vec<String>,
}

impl Locals {
    pub(crate) fn reserve(&mut self, name: &str, span: Span) -> LocalId {
        let id = LocalId(self.list.len() as u32);
        self.list.push(HirLocal {
            id,
            name: name.to_string(),
            ty: unknown(name),
            span,
        });
        id
    }

    pub(crate) fn bind(&mut self, id: LocalId, ty: HirTy) {
        let Some(local) = self.list.get_mut(id.0 as usize) else {
            return;
        };
        local.ty = ty;
        self.visible.entry(local.name.clone()).or_default().push(id);
        self.stack.push(local.name.clone());
    }

    pub(crate) fn declare(&mut self, name: &str, ty: HirTy, span: Span) -> LocalId {
        let id = self.reserve(name, span);
        self.bind(id, ty);
        id
    }

    pub(crate) fn lookup(&self, name: &str) -> Option<&HirLocal> {
        let id = *self.visible.get(name)?.last()?;
        self.list.get(id.0 as usize)
    }

    pub(super) fn lookup_before(&self, name: &str, before: LocalId) -> Option<&HirLocal> {
        let id = self
            .visible
            .get(name)?
            .iter()
            .rev()
            .find(|&&id| id < before)?;
        self.list.get(id.0 as usize)
    }

    pub(super) fn next_id(&self) -> LocalId {
        LocalId(self.list.len() as u32)
    }

    pub(super) fn get(&self, id: LocalId) -> &HirLocal {
        &self.list[id.0 as usize]
    }

    pub(crate) fn mark(&self) -> usize {
        self.stack.len()
    }

    pub(crate) fn release(&mut self, mark: usize) {
        while self.stack.len() > mark {
            if let Some(name) = self.stack.pop() {
                if let Some(ids) = self.visible.get_mut(&name) {
                    ids.pop();
                }
            }
        }
    }

    pub(crate) fn finish(self) -> Vec<HirLocal> {
        self.list
    }
}
