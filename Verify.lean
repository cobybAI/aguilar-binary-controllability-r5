import Aguilar

/-!
# Verification entry point

`lake env lean Verify.lean` (or `lake build Verify`) prints the exact statements of the
headline theorems and the axioms each one depends on. Expected output for every theorem:
`[propext, Classical.choice, Quot.sound]` (the three standard axioms of Lean + Mathlib).
-/

open AguilarBinaryControllability

-- Definitions used in the statements (inspect that they mean what the paper says).
#print IsSimpleAdj
#print dot
#print matVec
#print boolCubeOn

-- Headline: one theorem covering every r ≤ 5 (k = r - 1 ≤ 4 non-Perron subspaces).
-- NOTE: this is the subspace-level Theorem A. "controllable" in Lean identifiers refers to
-- that conclusion; the graph-level Theorem B is proved on paper only (paper, Section 2).
#check @aguilar_at_most_five_factors
#print axioms aguilar_at_most_five_factors

-- Components.
#check @aguilar_five_factors_controllable
#print axioms aguilar_five_factors_controllable
#print axioms aguilar_five_factors_eigenvectors_controllable
#print axioms aguilar_four_factors_controllable
#print axioms aguilar_three_factors_controllable

-- Auxiliary spectral lemmas (elementary; see paper Section 5).
#print axioms twin_eigenvalue_zero_or_neg_one
#print axioms equal_mag_eigenvalue_int_range
#print axioms tierA_eigenvalue_in_four_ints
#print axioms odd_unbalanced_eigenvalue_even
#print axioms arbitrary_r_kraft_controllable
#print axioms common_support_vertex_controllable
#print axioms boolean_mobius_nonvanishing_controllable
