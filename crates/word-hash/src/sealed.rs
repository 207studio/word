use std::collections::{BTreeMap, HashMap};

use word_ast::ast::Program;

pub enum ContextRef<'a> {
    Program(&'a Program),
    HashMap(&'a HashMap<String, String>),
    BTreeMap(&'a BTreeMap<String, String>),
}

pub trait Sealed {
    fn as_context(&self) -> ContextRef<'_>;
}

impl Sealed for Program {
    fn as_context(&self) -> ContextRef<'_> {
        ContextRef::Program(self)
    }
}

impl Sealed for HashMap<String, String> {
    fn as_context(&self) -> ContextRef<'_> {
        ContextRef::HashMap(self)
    }
}

impl Sealed for BTreeMap<String, String> {
    fn as_context(&self) -> ContextRef<'_> {
        ContextRef::BTreeMap(self)
    }
}
