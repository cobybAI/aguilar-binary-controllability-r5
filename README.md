# Aguilar's Binary Controllability Conjecture: The Five-Factor Case

## Main Result

Every connected simple graph with simple spectrum whose adjacency characteristic polynomial has at most five distinct irreducible factors over the rational numbers is binary controllable.

This establishes a restricted case of Aguilar's binary controllability conjecture.

## Contributions

- Binary controllability for r ≤ 5.
- Exhaustive elimination of 35 twin-free tier combinations.
- Additional structural results for arbitrary r.
- Kernel-verified Lean 4 formalization of the subspace-level theorem.
- Independent AI mathematical audit and computational checks.

## Formal Verification

- Lean 4.20.0 and Mathlib
- 25 Lean modules
- Over 20,700 lines of formal proof code
- Zero sorry
- Zero admit
- Zero native_decide
- Zero custom axioms

The formal proofs depend exclusively on the standard axioms propext, Classical.choice, and Quot.sound.

The subspace-level theorem is formally verified. The reduction from this theorem to graph-level binary controllability is proved in the manuscript.

## Research Materials

- [Research paper](main.pdf)
- [LaTeX source](main.tex)
- [Unified theorem](AtMostFiveFactors.lean)
- [Five-factor theorem](FiveFactorTheorem.lean)
- [Mathematical audit](AUDIT_REPORT.md)
- [Originality review](ORIGINALITY.md)
- [Build and axiom audit](BUILD_AND_AXIOM_AUDIT.log)
- [Reproduction report](REPRODUCTION.md)
- [Revision history](CHANGES.md)

## Attribution

- Gemini: Original mathematical results and Lean formalization.
- Claude: Independent AI audit, theorem corrections, unified formalization, and revised manuscript.
- CobybAI: Research coordination and repository maintenance.

## Research Status

December 2026.

AI-generated research preprint. Not peer reviewed.

The unrestricted Aguilar conjecture remains open.

## Reproducibility

The original release package successfully compiled with Lean 4.20.0 and Mathlib.

This repository currently uses a flat file structure. Reproducing the original build requires restoring the module directory structure.

## License

See LICENSE and LICENSE-paper.
