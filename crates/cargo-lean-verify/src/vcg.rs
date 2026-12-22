use crate::core::VerificationObligation;
use std::collections::BTreeMap;

/// Groups obligations with the same proposition so the engine checks it once.
pub fn group_compatible(obligations: Vec<VerificationObligation>) -> Vec<Vec<VerificationObligation>> {
    let mut groups: BTreeMap<String, Vec<VerificationObligation>> = BTreeMap::new();
    for obligation in obligations {
        groups.entry(obligation.proposition.clone()).or_default().push(obligation);
    }
    groups.into_values().collect()
}

#[cfg(test)]
mod tests {
    use super::group_compatible;
    use crate::core::{ObligationKind, VerificationObligation};

    #[test]
    fn groups_identical_propositions() {
        let mk = |id: &str, prop: &str| VerificationObligation {
            id: id.to_owned(),
            kind: ObligationKind::Logical,
            description: id.to_owned(),
            proposition: prop.to_owned(),
            dependencies: vec![],
            lean_preamble: None,
        };
        let groups = group_compatible(vec![mk("a", "x > 0"), mk("b", "x > 0"), mk("c", "y != 0")]);
        assert_eq!(groups.len(), 2);
        assert_eq!(groups.iter().map(Vec::len).max(), Some(2));
    }
}
