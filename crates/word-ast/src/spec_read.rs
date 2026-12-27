use crate::{CollectionKind, Type};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SpecRead {
    Sequence,
    Membership,
    Value,
    CheckedValue,
}

impl SpecRead {
    const SEQUENCE: &'static str = "seq_get";
    const MEMBERSHIP: &'static str = "map_has";
    const VALUE: &'static str = "map_value";
    const CHECKED_VALUE: &'static str = "map_get";
    pub const LEGACY_SEQUENCE: &'static str = "vec_at";

    pub fn parse(name: &str) -> Option<Self> {
        match name {
            Self::SEQUENCE | Self::LEGACY_SEQUENCE => Some(Self::Sequence),
            Self::MEMBERSHIP => Some(Self::Membership),
            Self::VALUE => Some(Self::Value),
            Self::CHECKED_VALUE => Some(Self::CheckedValue),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Sequence => Self::SEQUENCE,
            Self::Membership => Self::MEMBERSHIP,
            Self::Value => Self::VALUE,
            Self::CheckedValue => Self::CHECKED_VALUE,
        }
    }

    pub fn collection_kind(self) -> CollectionKind {
        match self {
            Self::Sequence => CollectionKind::Vector,
            Self::Membership | Self::Value | Self::CheckedValue => CollectionKind::Map,
        }
    }

    pub fn model_only(name: &str) -> bool {
        matches!(name, Self::VALUE | Self::LEGACY_SEQUENCE)
    }

    pub fn result(self, source: Option<Type>) -> Option<Type> {
        let Some(source) = source else {
            return (self == Self::Membership).then_some(Type::Bool);
        };
        if source.collection_kind()? != self.collection_kind() {
            return None;
        }
        match source {
            _ if self == Self::Membership => Some(Type::Bool),
            Type::Generic { mut args, .. } => args.pop(),
            _ => None,
        }
    }

    pub fn runtime_alias(name: &str) -> Option<Self> {
        Self::parse(name)
            .filter(|read| *read == Self::CheckedValue || name == Self::LEGACY_SEQUENCE)
    }
}

#[cfg(test)]
mod tests {
    use super::SpecRead;

    #[test]
    fn only_exact_proof_names_resolve() {
        for (name, read) in [
            ("seq_get", SpecRead::Sequence),
            ("vec_at", SpecRead::Sequence),
            ("map_has", SpecRead::Membership),
            ("map_value", SpecRead::Value),
            ("map_get", SpecRead::CheckedValue),
        ] {
            assert_eq!(SpecRead::parse(name), Some(read));
            assert_eq!(SpecRead::parse(read.name()), Some(read));
            assert_eq!(SpecRead::parse(&format!("dep::{name}")), None);
            assert_eq!(SpecRead::parse(&format!("{name}__i64")), None);
        }
    }
}
