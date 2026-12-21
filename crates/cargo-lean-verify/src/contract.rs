use crate::core::{ObligationKind, VerificationObligation};

pub fn normalize(obligation: VerificationObligation) -> VerificationObligation {
    let kind = if matches!(obligation.kind, ObligationKind::Arithmetic | ObligationKind::Logical) {
        if obligation.proposition.contains("+") || obligation.proposition.contains("-") || obligation.proposition.contains("*") || obligation.proposition.contains("/") {
            ObligationKind::Arithmetic
        } else {
            ObligationKind::Logical
        }
    } else {
        obligation.kind.clone()
    };
    VerificationObligation {
        kind,
        proposition: obligation.proposition.trim().to_owned(),
        ..obligation
    }
}

#[cfg(test)]
mod tests {
    use super::normalize;
    use crate::core::{ObligationKind, VerificationObligation};

    #[test]
    fn classifies_and_trims_proposition() {
        let obl = VerificationObligation {
            id: "test:1".to_owned(),
            kind: ObligationKind::Logical,
            description: "test".to_owned(),
            proposition: "  x + 1 > 0  ".to_owned(),
            dependencies: vec![],
            lean_preamble: None,
        };
        let norm = normalize(obl);
        assert_eq!(norm.kind, ObligationKind::Arithmetic);
        assert_eq!(norm.proposition, "x + 1 > 0");
    }
}
