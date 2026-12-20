# Unconditional Five-Factor Binary Controllability (Aguilar Conjecture for r <= 5) & General-r Mechanisms

This repository contains the complete, kernel-verified Lean 4 (`v4.20.0` + Mathlib) formalization of:
1. **Unconditional Five-Factor Binary Controllability (`Aguilar.FiveFactorTheorem.aguilar_five_factors_controllable`)**:
   Every connected simple graph whose adjacency characteristic polynomial has at most five irreducible rational factors (`r <= 5`) is binary controllable. Matches the exact subspace-level interface of `aguilar_four_factors_controllable` with zero auxiliary hypotheses.
2. **Exhaustive 35-Tuple Regime C Audit**:
   All 35 unordered twin-free tier combinations (`t = 0`) are eliminated unconditionally across `NoTwinR5`, `NoTwinR5Family2G`, `NoTwinR5Star`, and `NoTwinR5Family1` (with `NoTwinR5Family1A` and `NoTwinR5Family1B`), alongside Regimes A (`DoubleTwinR5`) and B (`SingleTwinR5`).
3. **General-r Mechanisms (`Aguilar.HigherFactorMechanisms`)**:
   - `twin_eigenvalue_zero_or_neg_one`: Global spectral cap `lambda in {0, -1}` (at most 2 twin factors for arbitrary `r`).
   - `equal_mag_eigenvalue_int_range`, `tierA_eigenvalue_in_four_ints`, `odd_unbalanced_eigenvalue_even`: Global integer eigenvalue range and odd-support parity obstruction (`lambda in 2Z` for `(2k+1, k)` eigenvectors; at most 4 Twin/Tier A factors for arbitrary `r`).
   - `arbitrary_r_kraft_controllable`: Sharp arbitrary-`r` Spectral Kraft theorem with common-zero bonus.
   - `common_support_vertex_controllable`, `boolean_mobius_nonvanishing_controllable`: Boolean polynomial Möbius / permanent non-vanishing criteria bypassing hyperplane density estimates.

## Verification & Axiom Audit
- **24 Lean 4 modules**, 20,700+ lines of code, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**.
- `#print axioms AguilarBinaryControllability.aguilar_five_factors_controllable` reports exclusively `[propext, Classical.choice, Quot.sound]` (see `BUILD_AND_AXIOM_AUDIT.log`).
- Run `python3 verify_aguilar_r5.py` for the 100% exhaustive, zero-sampling combinatorial verification suite.
