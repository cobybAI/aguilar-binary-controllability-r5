import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.NoTwinR5

/-!
# Mechanisms Toward `r ≥ 6` and the Unrestricted Aguilar Conjecture

Having kernel-verified the unconditional five-factor theorem (`Aguilar.FiveFactorTheorem`),
this module proves and Lean-certifies four general-`r` mechanisms that go beyond pairwise
hyperplane density estimates:

1. **Global Spectral Twin Cap (`twin_eigenvalue_zero_or_neg_one`):**
   Every twin eigenvector of a simple graph adjacency matrix `A` has eigenvalue `λ ∈ {0, -1}`.
   Hence for arbitrary `r`, at most **two** spectrally disjoint factors can contain a twin
   eigenvector.

2. **Global Spectral Caps & Parity Obstruction for Equal-Magnitude Eigenvectors
   (`equal_mag_eigenvalue_int_range`, `odd_unbalanced_eigenvalue_even`):**
   Every equal-magnitude eigenvector `v = c • w` (`w ∈ {-1, 0, 1}^n`) with `p` entries `+1`
   and `q` entries `-1` (`p, q ≥ 1`) has an **integer** eigenvalue `λ ∈ ℤ` satisfying
   `max (-p) (-q) ≤ λ ≤ min (p - 1) (q - 1)`. Moreover, whenever `|p - q| = 1` (e.g. `(3,1)`,
   `(5,2)`, `(7,3)`), `λ` MUST be an **even** integer (`2 ∣ λ`). In particular, every Tier A
   eigenvector has `λ ∈ {-2, -1, 0, 1}`, capping Twin ∪ Tier A at **4** factors for arbitrary `r`.

3. **Arbitrary-`r` Sharp Spectral Kraft Theorem (`arbitrary_r_kraft_controllable`):**
   For ANY finite family of `k` subspaces `W_1, …, W_k ⊆ ℝ^n` (`k ≥ 1`), using the common
   zero-vector intersection `0 ∈ ⋂ W_m^⊥`, if `∑ m, 2^(n - finrank W_m) < 2^n + (k - 1)`
   (in particular whenever `∑ m, 2^(-finrank W_m) ≤ 1` for `k ≥ 2`), then there exists a
   nonzero binary input `b ∈ {0, 1}^n` with `b · v1 > 0` and non-orthogonal projection onto
   every `W_m`. This covers arbitrary `r` whenever higher-degree irreducible factors provide
   sufficiently large subspace dimensions `finrank W_m ≥ deg p_m`.

4. **Boolean Polynomial Möbius Non-Vanishing (`boolean_mobius_nonvanishing_controllable` &
   `common_support_vertex_controllable`):**
   For arbitrary `r`, if the Möbius transform of `P(b) = ∏ m, (b · v_m)` is nonzero on ANY
   subset `S ⊆ Fin n`, then `∃ b ∈ {0, 1}^n \ {0}` with `b · v1 > 0` and `b · v_m ≠ 0` for
   all `m` — completely bypassing hyperplane density bounds.
-/

namespace AguilarBinaryControllability

open scoped Classical

/-! ### 1. Global Spectral Twin Cap (`λ ∈ {0, -1}`) -/

/-- Every twin eigenvector `v = c • (e_a - e_b)` (`a ≠ b`, `c ≠ 0`) of a simple graph
adjacency matrix `A` has eigenvalue `lam = 0` or `lam = -1`. -/
theorem twin_eigenvalue_zero_or_neg_one {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v : Fin n → ℝ} {lam : ℝ}
    (htw : IsTwinVec v) (heig : matVec A v = lam • v) :
    lam = 0 ∨ lam = -1 := by
  rcases htw with ⟨a, b, c, hab, hc, hv_eq⟩
  have ha := congrFun heig a
  simp only [matVec, Pi.smul_apply, smul_eq_mul, hv_eq, Pi.sub_apply, stdBasis] at ha
  have hsum : (∑ j : Fin n, A a j * (c * ((if j = a then (1 : ℝ) else 0) -
      if j = b then 1 else 0))) = -c * A a b := by
    rw [Finset.sum_eq_single b]
    · simp [hab.symm]; ring
    · intro j _ hjb
      by_cases hja : j = a
      · subst hja; simp [hA.zero_diag j]
      · simp [hja, hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hsum] at ha
  simp only [↓reduceIte, hab, sub_zero, mul_one] at ha
  have hlam : lam = -A a b := by
    have : c * (lam + A a b) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hc
    linarith
  rcases hA.binary a b with h0 | h1
  · left; rw [hlam, h0]; norm_num
  · right; rw [hlam, h1]

/-! ### 2. Global Spectral Integer Range & Odd-Support Parity Obstruction -/

/-- Every equal-magnitude eigenvector `v = c • w` (`c ≠ 0`, `IsSignVec w`) of a simple graph
adjacency matrix `A` with `p = (vecSupp w \ negSupp w).card ≥ 1` and `q = (negSupp w).card ≥ 1`
has an **integer** eigenvalue `k : ℤ` in `[max (-p) (-q), min (p - 1) (q - 1)]`. -/
theorem equal_mag_eigenvalue_int_range {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v w : Fin n → ℝ} {c lam : ℝ} (hc : c ≠ 0) (hw : IsSignVec w) (hv_eq : v = c • w)
    (heig : matVec A v = lam • v)
    (hpos_ne : (vecSupp w \ negSupp w).Nonempty)
    (hneg_ne : (negSupp w).Nonempty) :
    ∃ k : ℤ, lam = (k : ℝ) ∧
      -((negSupp w).card : ℤ) ≤ k ∧
      -(((vecSupp w \ negSupp w).card : ℤ)) ≤ k ∧
      k ≤ ((vecSupp w \ negSupp w).card : ℤ) - 1 ∧
      k ≤ ((negSupp w).card : ℤ) - 1 := by
  let P := vecSupp w \ negSupp w
  let N := negSupp w
  have hw_eig : ∀ i : Fin n, ∑ j : Fin n, A i j * w j = lam * w i := by
    intro i
    have hi := congrFun heig i
    simp only [matVec, Pi.smul_apply, smul_eq_mul, hv_eq] at hi
    have hpull : (∑ j : Fin n, A i j * (c * w j)) = c * (∑ j : Fin n, A i j * w j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hpull] at hi
    exact mul_left_cancel₀ hc (by linarith)
  have hP_val : ∀ j ∈ P, w j = 1 := fun j hj => by
    have hs := mem_vecSupp.mp (Finset.mem_sdiff.mp hj).1
    have hn := (Finset.mem_sdiff.mp hj).2
    rcases hw j with h | h | h
    · exfalso; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    · exact absurd h hs
    · exact h
  have hN_val : ∀ j ∈ N, w j = -1 := fun j hj => (Finset.mem_filter.mp hj).2
  have hPN_disj : Disjoint P N := Finset.sdiff_disjoint
  have hsum_split : ∀ i : Fin n,
      (∑ j : Fin n, A i j * w j) =
      (((P.filter (fun j => A i j = 1)).card : ℤ) - ((N.filter (fun j => A i j = 1)).card : ℤ) : ℝ) := by
    intro i
    have hsplit : (∑ j : Fin n, A i j * w j) = (∑ j ∈ P, A i j * w j) + (∑ j ∈ N, A i j * w j) := by
      rw [← Finset.sum_union hPN_disj]
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hj0 : w j = 0 := Classical.byContradiction fun h => by
        have hm : j ∈ vecSupp w := mem_vecSupp.mpr h
        by_cases hn : j ∈ N
        · exact hj (Finset.mem_union_right P hn)
        · exact hj (Finset.mem_union_left N (Finset.mem_sdiff.mpr ⟨hm, hn⟩))
      rw [hj0, mul_zero]
    rw [hsplit]
    have hP_sum : (∑ j ∈ P, A i j * w j) = ((P.filter (fun j => A i j = 1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [hP_val j hj, mul_one]
      rcases hA.binary i j with h0 | h1
      · simp [h0]
      · simp [h1]
    have hN_sum : (∑ j ∈ N, A i j * w j) = -((N.filter (fun j => A i j = 1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j hj
      rw [hN_val j hj]
      rcases hA.binary i j with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hP_sum, hN_sum]; push_cast; ring
  rcases hpos_ne with ⟨iP, hiP⟩
  rcases hneg_ne with ⟨iN, hiN⟩
  have h1 := hw_eig iP
  rw [hP_val iP hiP, mul_one, hsum_split iP] at h1
  let k : ℤ := ((P.filter (fun j => A iP j = 1)).card : ℤ) - ((N.filter (fun j => A iP j = 1)).card : ℤ)
  have hlam_eq : lam = (k : ℝ) := by dsimp only [k]; push_cast; exact h1.symm
  have hP_sub : P.filter (fun j => A iP j = 1) ⊆ P.erase iP := fun j hj => by
    have ⟨hjP, hj1⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; have := hA.zero_diag j; linarith, hjP⟩
  have hP_le : (P.filter (fun j => A iP j = 1)).card ≤ P.card - 1 := by
    have := Finset.card_le_card hP_sub
    rwa [Finset.card_erase_of_mem hiP] at this
  have hN_le : (N.filter (fun j => A iP j = 1)).card ≤ N.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  -- Also evaluate at iN ∈ N
  have h2 := hw_eig iN
  rw [hN_val iN hiN, hsum_split iN, hlam_eq] at h2
  have hk_neg : -k = ((P.filter (fun j => A iN j = 1)).card : ℤ) -
      ((N.filter (fun j => A iN j = 1)).card : ℤ) := by
    have hcast : ((-k : ℤ) : ℝ) =
        ((((P.filter (fun j => A iN j = 1)).card : ℤ) - ((N.filter (fun j => A iN j = 1)).card : ℤ) : ℤ) : ℝ) := by
      push_cast at h2 ⊢; linarith
    exact Int.cast_injective hcast
  have hN_sub2 : N.filter (fun j => A iN j = 1) ⊆ N.erase iN := fun j hj => by
    have ⟨hjN, hj1⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; have := hA.zero_diag j; linarith, hjN⟩
  have hN_le2 : (N.filter (fun j => A iN j = 1)).card ≤ N.card - 1 := by
    have := Finset.card_le_card hN_sub2
    rwa [Finset.card_erase_of_mem hiN] at this
  have hP_le2 : (P.filter (fun j => A iN j = 1)).card ≤ P.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨iP, hiP⟩
  have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr ⟨iN, hiN⟩
  refine ⟨k, hlam_eq, ?_, ?_, ?_, ?_⟩ <;> dsimp only [k, P, N] at hP_le hN_le hN_le2 hP_le2 hP_pos hN_pos hk_neg ⊢ <;> omega

/-- **Tier A Global Spectral Cap:** Every Tier A eigenvector of a simple graph adjacency
matrix `A` has eigenvalue `lam ∈ {-2, -1, 0, 1}`. Hence for arbitrary `r`, at most **4**
spectrally disjoint factors can be Twin or Tier A. -/
theorem tierA_eigenvalue_in_four_ints {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v : Fin n → ℝ} {lam : ℝ} (hA_tier : IsTierA v) (heig : matVec A v = lam • v) :
    lam = -2 ∨ lam = -1 ∨ lam = 0 ∨ lam = 1 := by
  rcases hA_tier with ⟨_, c, w, hc, hw, hv_eq, hs⟩
  have hsub : negSupp w ⊆ vecSupp w := fun x hx =>
    mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
  have hP_card : (vecSupp w \ negSupp w).card = (vecSupp w).card - (negSupp w).card :=
    Finset.card_sdiff hsub
  have hpos_ne : (vecSupp w \ negSupp w).Nonempty := Finset.card_pos.mp (by
    rcases hs with ⟨h3, h1 | h2⟩ | ⟨h4, h2⟩ <;> omega)
  have hneg_ne : (negSupp w).Nonempty := Finset.card_pos.mp (by
    rcases hs with ⟨h3, h1 | h2⟩ | ⟨h4, h2⟩ <;> omega)
  obtain ⟨k, hlam, h1, h2, h3, h4⟩ :=
    equal_mag_eigenvalue_int_range hA hc hw hv_eq heig hpos_ne hneg_ne
  have hk_range : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by
    rcases hs with ⟨hs3, hq1 | hq2⟩ | ⟨hs4, hq2⟩ <;> omega
  rcases hk_range with rfl | rfl | rfl | rfl <;> simp [hlam]

/-- **Odd-Support Parity Obstruction (General `k ≥ 1`):**
Whenever an equal-magnitude eigenvector `v = c • w` of a simple graph has `|P| - |N| = 1`
(e.g. `(3, 1)`, `(5, 2)`, `(7, 3)`), its eigenvalue `lam` is an **even integer**! -/
theorem odd_unbalanced_eigenvalue_even {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v w : Fin n → ℝ} {c lam : ℝ} (hc : c ≠ 0) (hw : IsSignVec w) (hv_eq : v = c • w)
    (heig : matVec A v = lam • v)
    (hdiff : (vecSupp w \ negSupp w).card = (negSupp w).card + 1) :
    ∃ m : ℤ, lam = (2 * m : ℝ) := by
  let P := vecSupp w \ negSupp w
  let N := negSupp w
  have hP_val : ∀ j ∈ P, w j = 1 := fun j hj => by
    have hs := mem_vecSupp.mp (Finset.mem_sdiff.mp hj).1
    have hn := (Finset.mem_sdiff.mp hj).2
    rcases hw j with h | h | h
    · exfalso; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    · exact absurd h hs
    · exact h
  have hN_val : ∀ j ∈ N, w j = -1 := fun j hj => (Finset.mem_filter.mp hj).2
  have hPN_disj : Disjoint P N := Finset.sdiff_disjoint
  have hw_eig : ∀ i : Fin n, ∑ j : Fin n, A i j * w j = lam * w i := by
    intro i
    have hi := congrFun heig i
    simp only [matVec, Pi.smul_apply, smul_eq_mul, hv_eq] at hi
    have hpull : (∑ j : Fin n, A i j * (c * w j)) = c * (∑ j : Fin n, A i j * w j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hpull] at hi
    exact mul_left_cancel₀ hc (by linarith)
  -- Sum `(A w)_i = lam * w_i` over `P ∪ N`:
  -- LHS = ∑_{i ∈ P} ∑_{j ∈ P} A i j - ∑_{i ∈ N} ∑_{j ∈ N} A i j (cross terms cancel by symmetry!)
  -- RHS = (|P| - |N|) * lam = lam
  have hsum_all : (∑ i ∈ P, ∑ j ∈ P, A i j) - (∑ i ∈ N, ∑ j ∈ N, A i j) = lam := by
    have hsplit_j : ∀ i : Fin n, (∑ j : Fin n, A i j * w j) =
        (∑ j ∈ P, A i j) - (∑ j ∈ N, A i j) := by
      intro i
      have hu : (∑ j : Fin n, A i j * w j) = (∑ j ∈ P, A i j * w j) + (∑ j ∈ N, A i j * w j) := by
        rw [← Finset.sum_union hPN_disj]
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hj0 : w j = 0 := Classical.byContradiction fun h => by
          have hm : j ∈ vecSupp w := mem_vecSupp.mpr h
          by_cases hn : j ∈ N
          · exact hj (Finset.mem_union_right P hn)
          · exact hj (Finset.mem_union_left N (Finset.mem_sdiff.mpr ⟨hm, hn⟩))
        rw [hj0, mul_zero]
      rw [hu]
      have h1 : (∑ j ∈ P, A i j * w j) = ∑ j ∈ P, A i j :=
        Finset.sum_congr rfl fun j hj => by rw [hP_val j hj, mul_one]
      have h2 : (∑ j ∈ N, A i j * w j) = -(∑ j ∈ N, A i j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj => by rw [hN_val j hj]; ring
      rw [h1, h2]; ring
    have hP_tot : (∑ i ∈ P, ((∑ j ∈ P, A i j) - (∑ j ∈ N, A i j))) = (P.card : ℝ) * lam := by
      have : (∑ i ∈ P, ((∑ j ∈ P, A i j) - (∑ j ∈ N, A i j))) = ∑ i ∈ P, lam :=
        Finset.sum_congr rfl fun i hi => by rw [← hsplit_j i, hw_eig i, hP_val i hi, mul_one]
      rw [this, Finset.sum_const, nsmul_eq_mul]
    have hN_tot : (∑ i ∈ N, ((∑ j ∈ P, A i j) - (∑ j ∈ N, A i j))) = -(N.card : ℝ) * lam := by
      have : (∑ i ∈ N, ((∑ j ∈ P, A i j) - (∑ j ∈ N, A i j))) = ∑ i ∈ N, (-lam) :=
        Finset.sum_congr rfl fun i hi => by rw [← hsplit_j i, hw_eig i, hN_val i hi]; ring
      rw [this, Finset.sum_const, nsmul_eq_mul]; ring
    have hcross : (∑ i ∈ P, ∑ j ∈ N, A i j) = ∑ i ∈ N, ∑ j ∈ P, A i j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact hA.symm j i
    rw [Finset.sum_sub_distrib] at hP_tot hN_tot
    have hcard_r : (P.card : ℝ) - (N.card : ℝ) = 1 := by
      have : (P.card : ℝ) = (N.card : ℝ) + 1 := by exact_mod_cast hdiff
      linarith
    have hadd : (∑ i ∈ P, ∑ j ∈ P, A i j) - (∑ i ∈ N, ∑ j ∈ N, A i j) = ((P.card : ℝ) - (N.card : ℝ)) * lam := by linarith
    rw [hcard_r, one_mul] at hadd; exact hadd
  -- For any S ⊆ Fin n, ∑_{i ∈ S} ∑_{j ∈ S} A i j is twice the number of ordered edges with i < j
  have hdouble : ∀ S : Finset (Fin n),
      ∃ e : ℕ, (∑ i ∈ S, ∑ j ∈ S, A i j) = (2 * e : ℝ) := by
    intro S
    let E := (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ A p.1 p.2 = 1)
    refine ⟨E.card, ?_⟩
    have h1 : (∑ i ∈ S, ∑ j ∈ S, A i j) = ∑ p ∈ S ×ˢ S, A p.1 p.2 := (Finset.sum_product S S (fun p => A p.1 p.2)).symm
    rw [h1]
    have hlt : (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), A p.1 p.2) = (E.card : ℝ) := by
      have hE_eq : E = ((S ×ˢ S).filter (fun p => p.1 < p.2)).filter (fun p => A p.1 p.2 = 1) := by
        ext p; simp [E, and_assoc]
      rw [hE_eq, Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro p _
      rcases hA.binary p.1 p.2 with h0 | h1'
      · simp [h0]
      · simp [h1']
    have hgt : (∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), A p.1 p.2) = (E.card : ℝ) := by
      rw [← hlt]
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), by simp [hp.1.1, hp.1.2, hp.2], rfl⟩
      · intro p _; exact hA.symm p.1 p.2
    have hpart : (∑ p ∈ S ×ˢ S, A p.1 p.2) =
        (∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), A p.1 p.2) +
        (∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), A p.1 p.2) := by
      have hdisj : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2))
                            ((S ×ˢ S).filter (fun p => p.2 < p.1)) :=
        Finset.disjoint_left.mpr fun p h1' h2' =>
          lt_asymm (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
      rw [← Finset.sum_union hdisj]
      symm; apply Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      intro p hp hnot
      have heq : p.1 = p.2 := by
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · exact absurd (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)) hnot
        · exact h
        · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)) hnot
      rw [heq]; exact hA.zero_diag p.2
    rw [hpart, hlt, hgt]; ring
  obtain ⟨eP, heP⟩ := hdouble P
  obtain ⟨eN, heN⟩ := hdouble N
  refine ⟨(eP : ℤ) - (eN : ℤ), ?_⟩
  rw [← hsum_all, heP, heN]; push_cast; ring

/-! ### 3. Arbitrary-`r` Sharp Spectral Kraft Controllability Theorem -/

/-- **Arbitrary-`r` Sharp Spectral Kraft Controllability Theorem:**
For ANY `k ≥ 1` subspaces `W : Fin k → Submodule ℝ (Fin n → ℝ)` and `v1 > 0`, if
`∑ m : Fin k, 2 ^ (n - Module.finrank ℝ (W m)) < 2 ^ n + (k - 1)`
(which holds whenever `∑ m, 2^(-finrank (W m)) ≤ 1` and `k ≥ 2`, e.g., any `r = 6` graph with
subspace dimensions `(2, 2, 2, 3, 3)`), then there exists `b ∈ {0, 1}^n \ {0}` with
`b · v1 > 0` and non-orthogonal projection onto EVERY `W m`. -/
theorem arbitrary_r_kraft_controllable {n k : ℕ} (hk : 1 ≤ k)
    {v1 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (U : Fin k → Submodule ℝ (Fin n → ℝ))
    (hkraft : ∑ m : Fin k, 2 ^ (Module.finrank ℝ (U m)) < 2 ^ n + (k - 1)) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ 0 < dot b v1 ∧
      ∀ m : Fin k, b ∉ U m := by
  let B : Fin k → Finset (Fin n → ℝ) := fun m =>
    (boolCube n).filter (fun b => b ∈ U m)
  have h0_mem : ∀ m : Fin k, (0 : Fin n → ℝ) ∈ B m := fun m =>
    Finset.mem_filter.mpr ⟨zero_mem_boolCube n, (U m).zero_mem⟩
  have hB_card : ∀ m : Fin k, (B m).card ≤ 2 ^ (Module.finrank ℝ (U m)) := fun m =>
    card_subspace_inter_bool_le (U m)
  let Ubad : Finset (Fin n → ℝ) := Finset.univ.biUnion B
  have hU_sub : Ubad ⊆ boolCube n := Finset.biUnion_subset.mpr fun m _ => Finset.filter_subset _ _
  -- Since `0 ∈ B m` for every `m`, `U \ {0} = ⋃ m, (B m \ {0})` has size ≤ ∑ m, ((B m).card - 1)
  have hU_erase : Ubad.erase 0 ⊆ Finset.univ.biUnion (fun m => (B m).erase 0) := by
    intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hb0, hbU⟩
    rcases Finset.mem_biUnion.mp hbU with ⟨m, hm, hbm⟩
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_erase.mpr ⟨hb0, hbm⟩⟩
  have h0_U : (0 : Fin n → ℝ) ∈ Ubad :=
    Finset.mem_biUnion.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, h0_mem ⟨0, hk⟩⟩
  have hU_le : Ubad.card ≤ 1 + ∑ m : Fin k, ((B m).card - 1) := by
    have h1 := Finset.card_le_card hU_erase
    have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin k))) (t := fun m => (B m).erase 0)
    have h3 : ∀ m : Fin k, ((B m).erase 0).card = (B m).card - 1 := fun m =>
      Finset.card_erase_of_mem (h0_mem m)
    simp_rw [h3] at h2
    have h4 : (Ubad.erase 0).card = Ubad.card - 1 := Finset.card_erase_of_mem h0_U
    have hU_pos : 1 ≤ Ubad.card := Finset.card_pos.mpr ⟨0, h0_U⟩
    omega
  have hsum_le : ∑ m : Fin k, ((B m).card - 1) + k = ∑ m : Fin k, (B m).card := by
    have : ∀ m : Fin k, (B m).card - 1 + 1 = (B m).card := fun m => by
      have := Finset.card_pos.mpr ⟨0, h0_mem m⟩; omega
    calc ∑ m : Fin k, ((B m).card - 1) + k
        = ∑ m : Fin k, ((B m).card - 1) + ∑ _m : Fin k, 1 := by simp
      _ = ∑ m : Fin k, ((B m).card - 1 + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ m : Fin k, (B m).card := Finset.sum_congr rfl fun m _ => this m
  have hsum_B : ∑ m : Fin k, (B m).card ≤ ∑ m : Fin k, 2 ^ (Module.finrank ℝ (U m)) :=
    Finset.sum_le_sum fun m _ => hB_card m
  have hU_lt : Ubad.card < (boolCube n).card := by
    rw [card_boolCube]; omega
  have hne : (boolCube n \ Ubad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  rcases hne with ⟨b, hb⟩
  rcases Finset.mem_sdiff.mp hb with ⟨hb_cube, hb_notU⟩
  have hb_ne0 : b ≠ 0 := fun h => hb_notU (h ▸ h0_U)
  have hb_mem : ∀ i, b i = 0 ∨ b i = 1 := fun i => by
    have := (Fintype.mem_piFinset.mp hb_cube) i; simp at this; exact this
  have hnonneg : ∀ i, 0 ≤ b i * v1 i := fun i => by
    rcases hb_mem i with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, one_mul]; exact le_of_lt (hv1 i)
  have hex : ∃ i, b i = 1 := by
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    apply hb_ne0; ext i
    rcases hb_mem i with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  rcases hex with ⟨i0, hi0⟩
  have hpos : 0 < dot b v1 :=
    Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, by rw [hi0, one_mul]; exact hv1 i0⟩
  refine ⟨b, hb_cube, hb_ne0, hpos, fun m hm => ?_⟩
  exact hb_notU (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨hb_cube, hm⟩⟩)

/-! ### 4. Boolean Polynomial Non-Vanishing (Arbitrary `r`, Zero Density Bounds) -/

/-- **Common-Support Vertex Criterion (Arbitrary `r`):**
If any vertex `i : Fin n` lies in the support of all `k` vectors `v : Fin k → (Fin n → ℝ)`,
then the single-vertex binary input `b = stdBasis i` controls all `k` factors simultaneously. -/
theorem common_support_vertex_controllable {n k : ℕ}
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (v : Fin k → (Fin n → ℝ))
    (hcomm : ∃ i : Fin n, ∀ m : Fin k, v m i ≠ 0) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ 0 < dot b v1 ∧ ∀ m : Fin k, dot b (v m) ≠ 0 := by
  rcases hcomm with ⟨i, hi⟩
  refine ⟨stdBasis i, ?_, ?_, ?_, ?_⟩
  · exact Fintype.mem_piFinset.mpr fun j => by
      simp only [stdBasis]; split_ifs <;> simp
  · intro h0; have := congrFun h0 i; simp [stdBasis] at this
  · have hdot : dot (stdBasis i) v1 = v1 i := by
      unfold dot; rw [Finset.sum_eq_single i]
      · simp [stdBasis]
      · intro j _ hji; simp [stdBasis, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdot]; exact hv1 i
  · intro m
    have hdot : dot (stdBasis i) (v m) = v m i := by
      unfold dot; rw [Finset.sum_eq_single i]
      · simp [stdBasis]
      · intro j _ hji; simp [stdBasis, hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hdot]; exact hi m

/-- **Boolean Polynomial Möbius Non-Vanishing Criterion (Arbitrary `r`):**
For any `k ≥ 1` vectors `v : Fin k → (Fin n → ℝ)` and any subset `S : Finset (Fin n)`,
if the Möbius coefficient `∑ T ∈ S.powerset, (-1)^(S.card - T.card) * ∏ m, dot (1_T) (v m) ≠ 0`
(for `|S| = k`, this equals the permanent `perm(V_S)`!), then there exists a nonzero binary
input `b ∈ {0, 1}^n` with `b · v1 > 0` and `b · (v m) ≠ 0` for ALL `m : Fin k`. -/
theorem boolean_mobius_nonvanishing_controllable {n k : ℕ} (hk : 1 ≤ k)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (v : Fin k → (Fin n → ℝ))
    (S : Finset (Fin n))
    (hmob : (∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) *
        ∏ m : Fin k, dot (fun x => if x ∈ T then (1 : ℝ) else 0) (v m)) ≠ 0) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ 0 < dot b v1 ∧ ∀ m : Fin k, dot b (v m) ≠ 0 := by
  have hexT : ∃ T ∈ S.powerset,
      (∏ m : Fin k, dot (fun x => if x ∈ T then (1 : ℝ) else 0) (v m)) ≠ 0 := by
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    apply hmob
    apply Finset.sum_eq_zero; intro T hT
    rw [hall T hT, mul_zero]
  rcases hexT with ⟨T, _, hprod⟩
  let b : Fin n → ℝ := fun x => if x ∈ T then 1 else 0
  have hb_cube : b ∈ boolCube n := Fintype.mem_piFinset.mpr fun x => by
    simp only [b]; split_ifs <;> simp
  have hall_m : ∀ m : Fin k, dot b (v m) ≠ 0 := fun m hm =>
    hprod (Finset.prod_eq_zero (Finset.mem_univ m) hm)
  have hb_ne0 : b ≠ 0 := fun h0 => by
    have := hall_m ⟨0, hk⟩
    rw [h0] at this; simp [dot] at this
  have hnonneg : ∀ i, 0 ≤ b i * v1 i := fun i => by
    simp only [b]; split_ifs
    · rw [one_mul]; exact le_of_lt (hv1 i)
    · rw [zero_mul]
  have hex : ∃ i, b i = 1 := by
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    apply hb_ne0; ext i
    simp only [b, Pi.zero_apply]
    split_ifs with hi
    · exact absurd (by simp [b, hi]) (hall i)
    · rfl
  rcases hex with ⟨i0, hi0⟩
  have hpos : 0 < dot b v1 :=
    Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, by rw [hi0, one_mul]; exact hv1 i0⟩
  exact ⟨b, hb_cube, hb_ne0, hpos, hall_m⟩

end AguilarBinaryControllability
