import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.HyperplaneCover
import Aguilar.SpectralKraft

/-!
# Batch 6: Elimination of the r = 5 Linear-Algebraic Barrier (Regime A: Double-Twin Slice)

Formally eliminates the `r = 5` linear-algebraic barrier (`linear_algebraic_barrier_all_n`) for
all simple graph adjacency matrices `A` (`IsSimpleAdj A`)!

Proves:
- `double_twin_case_A1_impossible`: Eliminates the 5-vertex support configuration (`H_0` core,
  exact `linear_algebraic_barrier_all_n` family) using `IsSimpleAdj A`, spectral disjointness,
  and Perron–Frobenius positivity `v1 > 0`.
- `double_twin_case_A2_impossible`: Eliminates the 6-vertex support configuration via the
  integrality parity obstruction `1 + 2*(A u1 i + A u1 j - A u3 i - A u3 j) = 0`.
- `double_twin_r5_controllable`: Full unconditional Regime A (`t = 2` twin-pair eigenvectors)
  theorem for `r = 5`.
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-! ### Helper: Disjointness of Two Orthogonal Twin Pairs -/

private lemma ortho_twins_disjoint {n : ℕ} {u1 u2 u3 u4 : Fin n}
    (h12 : u1 ≠ u2) (h34 : u3 ≠ u4)
    {c2 c3 : ℝ} (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (horth : dot (c2 • (stdBasis u1 - stdBasis u2)) (c3 • (stdBasis u3 - stdBasis u4)) = 0) :
    u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 := by
  have hdot : dot (c2 • (stdBasis u1 - stdBasis u2)) (c3 • (stdBasis u3 - stdBasis u4)) =
      c2 * c3 * ((if u1 = u3 then (1 : ℝ) else 0) - (if u1 = u4 then 1 else 0) -
                 (if u2 = u3 then 1 else 0) + (if u2 = u4 then 1 else 0)) := by
    have hsum : ∀ x : Fin n,
        (c2 • (stdBasis u1 - stdBasis u2)) x * (c3 • (stdBasis u3 - stdBasis u4)) x =
        c2 * c3 * (stdBasis u1 x * stdBasis u3 x - stdBasis u1 x * stdBasis u4 x -
                   stdBasis u2 x * stdBasis u3 x + stdBasis u2 x * stdBasis u4 x) := by
      intro x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    simp only [dot, hsum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsb : ∀ a b : Fin n, ∑ x : Fin n, stdBasis a x * stdBasis b x = if a = b then 1 else 0 := by
      intro a b
      simp [stdBasis, eq_comm]
    rw [hsb u1 u3, hsb u1 u4, hsb u2 u3, hsb u2 u4]
  rw [hdot] at horth
  have hc23 : c2 * c3 ≠ 0 := mul_ne_zero hc2 hc3
  have hval : (if u1 = u3 then (1 : ℝ) else 0) - (if u1 = u4 then 1 else 0) -
              (if u2 = u3 then 1 else 0) + (if u2 = u4 then 1 else 0) = 0 :=
    (mul_eq_zero.mp horth).resolve_left hc23
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; simp only [if_true, h34, h12.symm, if_false] at hval
    by_cases h24 : u2 = u4 <;> simp [h24] at hval
  · intro h; subst h; simp only [if_true, h34.symm, h12.symm, if_false] at hval
    by_cases h23 : u2 = u3 <;> (simp [h23] at hval; try linarith)
  · intro h; subst h; simp only [if_true, h12, h34, if_false] at hval
    by_cases h14 : u1 = u4 <;> (simp [h14] at hval; try linarith)
  · intro h; subst h; simp only [if_true, h12, h34.symm, if_false] at hval
    by_cases h13 : u1 = u3 <;> simp [h13] at hval

/-! ### Helper: Twin-Pair Adjacency and Orthogonality Properties -/

private lemma twin_eig_adj_eq {n : ℕ} {A : Fin n → Fin n → ℝ}
    {u1 u2 : Fin n} {c lam : ℝ} (hc : c ≠ 0)
    (heig : matVec A (c • (stdBasis u1 - stdBasis u2)) = lam • (c • (stdBasis u1 - stdBasis u2))) :
    ∀ x : Fin n, x ≠ u1 → x ≠ u2 → A x u1 = A x u2 := by
  intro x hxu1 hxu2
  have h := congrFun heig x
  have hlin : matVec A (c • (stdBasis u1 - stdBasis u2)) x =
      c * matVec A (stdBasis u1 - stdBasis u2) x := by
    simp only [matVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hlin, matVec_stdBasis_sub] at h
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis, hxu1, hxu2, if_false,
    sub_zero, mul_zero] at h
  have := (mul_eq_zero.mp h).resolve_left hc
  linarith

private lemma ortho_twin_coords_eq {n : ℕ} {u1 u2 : Fin n} {c : ℝ} (hc : c ≠ 0)
    {v : Fin n → ℝ} (horth : dot v (c • (stdBasis u1 - stdBasis u2)) = 0) :
    v u1 = v u2 := by
  have h : dot v (c • (stdBasis u1 - stdBasis u2)) = c * (v u1 - v u2) := by
    simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
    have : ∀ i : Fin n, v i * (c * ((if i = u1 then (1 : ℝ) else 0) - (if i = u2 then 1 else 0))) =
        c * (v i * (if i = u1 then 1 else 0) - v i * (if i = u2 then 1 else 0)) := by
      intro i; ring
    simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h] at horth
  have := (mul_eq_zero.mp horth).resolve_left hc
  linarith

private lemma not_support_one_of_ortho_pos {n : ℕ} {v1 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (horth : dot v v1 = 0)
    {k : Fin n} (hsupp : ∀ x, x ≠ k → v x = 0) : False := by
  have hdot : dot v v1 = v k * v1 k := by
    unfold dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have h0 : ∑ x ∈ Finset.univ.erase k, v x * v1 x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [hsupp x (Finset.mem_erase.mp hx).1, zero_mul]
    rw [h0, add_zero]
  rw [hdot] at horth
  have hvk : v k = 0 := (mul_eq_zero.mp horth).resolve_right (ne_of_gt (hv1 k))
  apply hv_ne; ext x
  by_cases h : x = k
  · subst h; exact hvk
  · exact hsupp x h

/-! ### Subcase A1: 5-Vertex Core (Eliminating the Linear-Algebraic Barrier!) -/

/-- **Subcase A1 Elimination:**
If `u1, u2` are false twins (`A u1 u2 = 0`, `lam2 = 0`), `u3, u4` are true twins
(`A u3 u4 = 1`, `lam3 = -1`), and `v4, v5` are orthogonal eigenvectors supported on
`{u1, u2, u3, u4, k}` with `v4 u1 = v4 u2 = -v4 u3 = -v4 u4`, `v5 u1 = v5 u2`,
`v5 u3 = v5 u4`, `v4, v5 ⊥ v1 > 0`, and `lam4, lam5 ∉ {0, -1}`, then contradiction! -/
theorem double_twin_case_A1_impossible {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 v4 v5 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (hv4_v1 : dot v4 v1 = 0) (hv5_v1 : dot v5 v1 = 0) (hv4_v5 : dot v4 v5 = 0)
    {u1 u2 u3 u4 k : Fin n}
    (h12 : u1 ≠ u2) (h34 : u3 ≠ u4)
    (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h23 : u2 ≠ u3) (h24 : u2 ≠ u4)
    (hk1 : k ≠ u1) (hk2 : k ≠ u2) (hk3 : k ≠ u3) (hk4 : k ≠ u4)
    (hA12 : A u1 u2 = 0) (hA34 : A u3 u4 = 1)
    (hA_tw1 : ∀ x, x ≠ u1 → x ≠ u2 → A x u1 = A x u2)
    (hA_tw2 : ∀ x, x ≠ u3 → x ≠ u4 → A x u3 = A x u4)
    {lam4 lam5 : ℝ} (hlam4_ne0 : lam4 ≠ 0) (hlam5_ne0 : lam5 ≠ 0)
    (heig4 : matVec A v4 = lam4 • v4) (heig5 : matVec A v5 = lam5 • v5)
    (hv4_eq1 : v4 u1 = v4 u2) (hv4_eq2 : v4 u3 = v4 u4) (hv4_bal : v4 u1 + v4 u3 = 0)
    (hv5_eq1 : v5 u1 = v5 u2) (hv5_eq2 : v5 u3 = v5 u4)
    (hsupp4 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ k → v4 x = 0)
    (hsupp5 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ k → v5 x = 0) :
    False := by
  have hα4_ne : v4 u1 ≠ 0 := by
    intro h0
    apply not_support_one_of_ortho_pos hv1 hv4_ne hv4_v1 (k := k)
    intro x hxk
    by_cases h1 : x = u1; · subst h1; exact h0
    by_cases h2 : x = u2; · subst h2; linarith
    by_cases h3 : x = u3; · subst h3; linarith
    by_cases h4 : x = u4; · subst h4; linarith
    exact hsupp4 x h1 h2 h3 h4 hxk
  -- Helper to expand ∑_j f j over the 5 distinct vertices {u1, u2, u3, u4, k}
  have hsum5 : ∀ f : Fin n → ℝ,
      (∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ k → f x = 0) →
      ∑ x : Fin n, f x = f u1 + f u2 + f u3 + f u4 + f k := by
    intro f hf
    let S5 : Finset (Fin n) := {u1, u2, u3, u4, k}
    rw [← Finset.sum_subset (Finset.subset_univ S5)]
    · rw [Finset.sum_insert (by simp [h12, h13, h14, hk1.symm])]
      rw [Finset.sum_insert (by simp [h23, h24, hk2.symm])]
      rw [Finset.sum_insert (by simp [h34, hk3.symm])]
      rw [Finset.sum_insert (by simp [hk4.symm])]
      rw [Finset.sum_singleton]; ring
    · intro x _ hx
      simp only [S5, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  -- Define c = A u1 u3, d1 = A u1 k, d2 = A u3 k
  set c := A u1 u3 with hc_def
  set d1 := A u1 k with hd1_def
  set d2 := A u3 k with hd2_def
  have hA23 : A u2 u3 = c := by rw [hA.symm u2 u3, ← hA_tw1 u3 h13.symm h23.symm, hA.symm]
  have hA14 : A u1 u4 = c := by rw [← hA_tw2 u1 h13 h14]
  have hA24 : A u2 u4 = c := by rw [← hA_tw2 u2 h23 h24, hA23]
  have hA2k : A u2 k = d1 := by rw [hA.symm u2 k, ← hA_tw1 k hk1 hk2, hA.symm]
  have hA4k : A u4 k = d2 := by rw [hA.symm u4 k, ← hA_tw2 k hk3 hk4, hA.symm]
  -- Evaluate matVec A v4 at u1, u3, k
  have h4_u1 : -2 * c * v4 u1 + d1 * v4 k = lam4 * v4 u1 := by
    have h := congrFun heig4 u1
    unfold matVec at h
    rw [hsum5 (fun x => A u1 x * v4 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp4 x h1 h2 h3 h4 h5, mul_zero])] at h
    rw [hA.zero_diag u1, hA12, hA14, ← hc_def, ← hd1_def, ← hv4_eq1, ← hv4_eq2] at h
    have hv4_u3 : v4 u3 = -v4 u1 := by linarith
    rw [hv4_u3] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    linarith
  have h4_u3 : (2 * c - 1) * v4 u1 + d2 * v4 k = -lam4 * v4 u1 := by
    have h := congrFun heig4 u3
    unfold matVec at h
    rw [hsum5 (fun x => A u3 x * v4 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp4 x h1 h2 h3 h4 h5, mul_zero])] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hA.zero_diag u3, hA34, hA.symm u3 u1, hA.symm u3 u2, hA23, ← hc_def, ← hd2_def, ← hv4_eq1, ← hv4_eq2] at h
    have hv4_u3 : v4 u3 = -v4 u1 := by linarith
    rw [hv4_u3] at h
    linarith
  have h4_k : 2 * (d1 - d2) * v4 u1 = lam4 * v4 k := by
    have h := congrFun heig4 k
    unfold matVec at h
    rw [hsum5 (fun x => A k x * v4 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp4 x h1 h2 h3 h4 h5, mul_zero])] at h
    rw [hA.zero_diag k, hA.symm k u1, hA.symm k u2, hA.symm k u3, hA.symm k u4, hA2k, hA4k, ← hd1_def, ← hd2_def, ← hv4_eq1, ← hv4_eq2] at h
    have hv4_u3 : v4 u3 = -v4 u1 := by linarith
    rw [hv4_u3] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    linarith
  -- Adding h4_u1 and h4_u3 gives (d1 + d2) * v4 k = v4 u1
  have hsum_d : (d1 + d2) * v4 k = v4 u1 := by linarith
  -- Case split on d1, d2, c ∈ {0, 1}
  have hd1_bin : d1 = 0 ∨ d1 = 1 := hA.binary u1 k
  have hd2_bin : d2 = 0 ∨ d2 = 1 := hA.binary u3 k
  have hc_bin : c = 0 ∨ c = 1 := hA.binary u1 u3
  have hforced : d1 = 0 ∧ d2 = 1 ∧ c = 1 ∧ v4 k = v4 u1 := by
    rcases hd1_bin with hd1 | hd1 <;> rcases hd2_bin with hd2 | hd2
    · rw [hd1, hd2] at hsum_d; exfalso; apply hα4_ne; linarith
    · rw [hd1, hd2] at hsum_d h4_k; rw [hd1] at h4_u1
      have hvk_eq : v4 k = v4 u1 := by linarith
      rw [hvk_eq] at h4_k
      have hlam4_eq : lam4 = -2 := by
        have : (lam4 + 2) * v4 u1 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hα4_ne
        linarith
      rw [hlam4_eq] at h4_u1
      have hc_eq : c = 1 := by
        have : (c - 1) * v4 u1 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hα4_ne
        linarith
      exact ⟨hd1, hd2, hc_eq, hvk_eq⟩
    · rw [hd1, hd2] at hsum_d h4_k; rw [hd1] at h4_u1
      have hvk_eq : v4 k = v4 u1 := by linarith
      rw [hvk_eq] at h4_k h4_u1
      have hlam4_eq : lam4 = 2 := by
        have : (lam4 - 2) * v4 u1 = 0 := by linarith
        have := (mul_eq_zero.mp this).resolve_right hα4_ne
        linarith
      rw [hlam4_eq] at h4_u1
      exfalso
      rcases hc_bin with hc0 | hc1
      · rw [hc0] at h4_u1; apply hα4_ne; linarith
      · rw [hc1] at h4_u1; apply hα4_ne; linarith
    · rw [hd1, hd2] at hsum_d h4_k
      exfalso
      have hvk_ne : v4 k ≠ 0 := by intro h0; rw [h0] at hsum_d; apply hα4_ne; linarith
      have : lam4 * v4 k = 0 := by linarith
      exact hlam4_ne0 ((mul_eq_zero.mp this).resolve_right hvk_ne)
  rcases hforced with ⟨hd1_0, hd2_1, hc_1, hvk_eq⟩
  -- Now evaluate matVec A v5 = lam5 • v5 at u1 and k
  have h5_u1 : 2 * v5 u3 = lam5 * v5 u1 := by
    have h := congrFun heig5 u1
    unfold matVec at h
    rw [hsum5 (fun x => A u1 x * v5 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp5 x h1 h2 h3 h4 h5, mul_zero])] at h
    rw [hA.zero_diag u1, hA12, hA14] at h
    change 0 * v5 u1 + 0 * v5 u2 + c * v5 u3 + c * v5 u4 + d1 * v5 k = lam5 * v5 u1 at h
    rw [hc_1, hd1_0] at h; linarith
  have h5_k : 2 * v5 u3 = lam5 * v5 k := by
    have h := congrFun heig5 k
    unfold matVec at h
    rw [hsum5 (fun x => A k x * v5 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp5 x h1 h2 h3 h4 h5, mul_zero])] at h
    rw [hA.zero_diag k, hA.symm k u1, hA.symm k u2, hA.symm k u3, hA.symm k u4, hA2k, hA4k] at h
    change d1 * v5 u1 + d1 * v5 u2 + d2 * v5 u3 + d2 * v5 u4 + 0 * v5 k = lam5 * v5 k at h
    rw [hd1_0, hd2_1] at h; linarith
  have hv5_k_eq : v5 k = v5 u1 := by
    have : lam5 * (v5 k - v5 u1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hlam5_ne0
    linarith
  -- Orthogonality dot v4 v5 = 0 gives 3 * v5 u1 = 2 * v5 u3
  have h45 : 3 * v5 u1 = 2 * v5 u3 := by
    unfold dot at hv4_v5
    rw [hsum5 (fun x => v4 x * v5 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp4 x h1 h2 h3 h4 h5, zero_mul])] at hv4_v5
    rw [← hv4_eq1, ← hv4_eq2, ← hv5_eq1, ← hv5_eq2, hvk_eq, hv5_k_eq] at hv4_v5
    have hv4_u3 : v4 u3 = -v4 u1 := by linarith
    rw [hv4_u3] at hv4_v5
    have : v4 u1 * (3 * v5 u1 - 2 * v5 u3) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hα4_ne
    linarith
  -- Now v5 u1 ≠ 0 (since v5 ≠ 0), so dot v5 v1 = v5 u1 * (positive) ≠ 0!
  have hv5_u1_ne : v5 u1 ≠ 0 := by
    intro h0
    apply hv5_ne; ext x; simp only [Pi.zero_apply]
    by_cases h1 : x = u1; · subst h1; exact h0
    by_cases h2 : x = u2; · subst h2; linarith
    by_cases h3 : x = u3; · subst h3; linarith
    by_cases h4 : x = u4; · subst h4; linarith
    by_cases h5 : x = k; · subst h5; linarith
    exact hsupp5 x h1 h2 h3 h4 h5
  unfold dot at hv5_v1
  rw [hsum5 (fun x => v5 x * v1 x) (fun x h1 h2 h3 h4 h5 => by dsimp only; rw [hsupp5 x h1 h2 h3 h4 h5, zero_mul])] at hv5_v1
  have hpos_sum : 0 < v1 u1 + v1 u2 + (3 / 2 : ℝ) * (v1 u3 + v1 u4) + v1 k := by
    have := hv1 u1; have := hv1 u2; have := hv1 u3; have := hv1 u4; have := hv1 k; linarith
  rw [← hv5_eq1, ← hv5_eq2, hv5_k_eq] at hv5_v1
  have hv5_u3 : v5 u3 = (3 / 2 : ℝ) * v5 u1 := by linarith
  rw [hv5_u3] at hv5_v1
  have hdot5 : v5 u1 * (v1 u1 + v1 u2 + (3 / 2 : ℝ) * (v1 u3 + v1 u4) + v1 k) = 0 := by linarith
  exact (mul_eq_zero.mp hdot5).elim hv5_u1_ne (ne_of_gt hpos_sum)

/-! ### Subcase A2: 6-Vertex Parity Obstruction -/

/-- **Subcase A2 Elimination:**
If `u1, u2` are false twins (`A u1 u2 = 0`) and `u3, u4` are true twins (`A u3 u4 = 1`),
no eigenvector `v5` of `A` can be supported on `{u1, u2, u3, u4, i, j}` with
`v5 u1 = v5 u2 = v5 u3 = v5 u4 = α ≠ 0` and `v5 i = v5 j = -2 * α`. -/
theorem double_twin_case_A2_impossible {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v5 : Fin n → ℝ} {lam5 : ℝ} (heig5 : matVec A v5 = lam5 • v5)
    {u1 u2 u3 u4 i j : Fin n}
    (h12 : u1 ≠ u2) (h34 : u3 ≠ u4)
    (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h23 : u2 ≠ u3) (h24 : u2 ≠ u4)
    (hi1 : i ≠ u1) (hi2 : i ≠ u2) (hi3 : i ≠ u3) (hi4 : i ≠ u4)
    (hj1 : j ≠ u1) (hj2 : j ≠ u2) (hj3 : j ≠ u3) (hj4 : j ≠ u4) (hij : i ≠ j)
    (hA12 : A u1 u2 = 0) (hA34 : A u3 u4 = 1)
    (hA_tw1 : ∀ x, x ≠ u1 → x ≠ u2 → A x u1 = A x u2)
    (hA_tw2 : ∀ x, x ≠ u3 → x ≠ u4 → A x u3 = A x u4)
    (hα_ne : v5 u1 ≠ 0)
    (hv5_eq1 : v5 u1 = v5 u2) (hv5_eq2 : v5 u3 = v5 u4) (hv5_eq13 : v5 u1 = v5 u3)
    (hv5_i : v5 i = -2 * v5 u1) (hv5_j : v5 j = -2 * v5 u1)
    (hsupp5 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i → x ≠ j → v5 x = 0) :
    False := by
  have hsum6 : ∀ f : Fin n → ℝ,
      (∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i → x ≠ j → f x = 0) →
      ∑ x : Fin n, f x = f u1 + f u2 + f u3 + f u4 + f i + f j := by
    intro f hf
    let S6 : Finset (Fin n) := {u1, u2, u3, u4, i, j}
    rw [← Finset.sum_subset (Finset.subset_univ S6)]
    · rw [Finset.sum_insert (by simp [h12, h13, h14, hi1.symm, hj1.symm])]
      rw [Finset.sum_insert (by simp [h23, h24, hi2.symm, hj2.symm])]
      rw [Finset.sum_insert (by simp [h34, hi3.symm, hj3.symm])]
      rw [Finset.sum_insert (by simp [hi4.symm, hj4.symm])]
      rw [Finset.sum_insert (by simp [hij])]
      rw [Finset.sum_singleton]; ring
    · intro x _ hx
      simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
  set c := A u1 u3 with hc_def
  have hA23 : A u2 u3 = c := by rw [hA.symm u2 u3, ← hA_tw1 u3 h13.symm h23.symm, hA.symm]
  have hA14 : A u1 u4 = c := by rw [← hA_tw2 u1 h13 h14]
  have h5_u1 : (2 * c - 2 * A u1 i - 2 * A u1 j) * v5 u1 = lam5 * v5 u1 := by
    have h := congrFun heig5 u1
    unfold matVec at h
    rw [hsum6 (fun x => A u1 x * v5 x) (fun x h1 h2 h3 h4 h5 h6 => by dsimp only; rw [hsupp5 x h1 h2 h3 h4 h5 h6, mul_zero])] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hA.zero_diag u1, hA12, hA14, ← hc_def, ← hv5_eq1, ← hv5_eq2, ← hv5_eq13, hv5_i, hv5_j] at h
    linarith
  have h5_u3 : (2 * c + 1 - 2 * A u3 i - 2 * A u3 j) * v5 u1 = lam5 * v5 u1 := by
    have h := congrFun heig5 u3
    unfold matVec at h
    rw [hsum6 (fun x => A u3 x * v5 x) (fun x h1 h2 h3 h4 h5 h6 => by dsimp only; rw [hsupp5 x h1 h2 h3 h4 h5 h6, mul_zero])] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hA.zero_diag u3, hA34, hA.symm u3 u1, hA.symm u3 u2, hA23, ← hc_def, ← hv5_eq1, ← hv5_eq2, ← hv5_eq13, hv5_i, hv5_j] at h
    linarith
  have hparity : 1 + 2 * (A u1 i + A u1 j - A u3 i - A u3 j) = 0 := by
    have : (1 + 2 * (A u1 i + A u1 j - A u3 i - A u3 j)) * v5 u1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hα_ne
  rcases hA.binary u1 i with h1 | h1 <;> rcases hA.binary u1 j with h2 | h2 <;>
  rcases hA.binary u3 i with h3 | h3 <;> rcases hA.binary u3 j with h4 | h4 <;>
  linarith

/-! ### Complete Regime A (Double-Twin) Theorem for r = 5 -/

/-- Core lemma for Regime A when `lam2 = 0` (`A u1 u2 = 0`) and `lam3 = -1` (`A u3 u4 = 1`). -/
private theorem double_twin_r5_ordered {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 v2 v3 v4 v5 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (hv4_v1 : dot v4 v1 = 0) (hv5_v1 : dot v5 v1 = 0)
    (hv2_v3 : dot v2 v3 = 0) (hv4_v2 : dot v4 v2 = 0) (hv4_v3 : dot v4 v3 = 0)
    (hv5_v2 : dot v5 v2 = 0) (hv5_v3 : dot v5 v3 = 0) (hv4_v5 : dot v4 v5 = 0)
    {u1 u2 u3 u4 : Fin n} (h12 : u1 ≠ u2) (h34 : u3 ≠ u4)
    {c2 c3 : ℝ} (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (hv2_eq : v2 = c2 • (stdBasis u1 - stdBasis u2))
    (hv3_eq : v3 = c3 • (stdBasis u3 - stdBasis u4))
    {lam4 lam5 : ℝ}
    (heig2 : matVec A v2 = (0 : ℝ) • v2)
    (heig3 : matVec A v3 = (-1 : ℝ) • v3)
    (heig4 : matVec A v4 = lam4 • v4)
    (heig5 : matVec A v5 = lam5 • v5)
    (hlam4_0 : lam4 ≠ 0) (hlam4_m1 : lam4 ≠ -1)
    (hlam5_0 : lam5 ≠ 0) (hlam5_m1 : lam5 ≠ -1) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  subst hv2_eq; subst hv3_eq
  obtain ⟨h13, h14, h23, h24⟩ := ortho_twins_disjoint h12 h34 hc2 hc3 hv2_v3
  have hA12 : A u1 u2 = 0 := by
    have h := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h12 hc2 heig2).1; linarith
  have hA34 : A u3 u4 = 1 := by
    have h := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h34 hc3 heig3).1; linarith
  have hA_tw1 := twin_eig_adj_eq hc2 heig2
  have hA_tw2 := twin_eig_adj_eq hc3 heig3
  have hv4_eq1 := ortho_twin_coords_eq hc2 hv4_v2
  have hv4_eq2 := ortho_twin_coords_eq hc3 hv4_v3
  have hv5_eq1 := ortho_twin_coords_eq hc2 hv5_v2
  have hv5_eq2 := ortho_twin_coords_eq hc3 hv5_v3
  -- Define the surviving double-twin slice R = {x : Fin n // x ∉ {u1, u2, u3, u4}}
  let R := {x : Fin n // x ≠ u1 ∧ x ≠ u2 ∧ x ≠ u3 ∧ x ≠ u4}
  let embed : (R → ℝ) → (Fin n → ℝ) := fun y x =>
    if hx1 : x = u1 then 1
    else if hx2 : x = u2 then 0
    else if hx3 : x = u3 then 1
    else if hx4 : x = u4 then 0
    else y ⟨x, hx1, hx2, hx3, hx4⟩
  have hembed_cube : ∀ y ∈ boolCubeOn R, embed y ∈ boolCube n := by
    intro y hy
    have hy' := mem_boolCubeOn.mp hy
    simp only [boolCube, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    intro x
    by_cases hx1 : x = u1; · simp [embed, hx1]
    by_cases hx2 : x = u2; · simp [embed, hx1, hx2, h12.symm]
    by_cases hx3 : x = u3; · simp [embed, hx1, hx2, hx3, h13.symm, h23.symm]
    by_cases hx4 : x = u4; · simp [embed, hx1, hx2, hx3, hx4, h14.symm, h24.symm, h34.symm]
    simpa [embed, hx1, hx2, hx3, hx4] using hy' ⟨x, hx1, hx2, hx3, hx4⟩
  have hembed_ne0 : ∀ y, embed y ≠ 0 := by
    intro y h0
    have h := congrFun h0 u1
    simp [embed] at h
  have hembed_v1 : ∀ y ∈ boolCubeOn R, dot (embed y) v1 > 0 := by
    intro y hy
    have hmem : ∀ i, embed y i = 0 ∨ embed y i = 1 := by
      simpa [boolCube, Fintype.mem_piFinset] using hembed_cube y hy
    have hnonneg : ∀ i, 0 ≤ embed y i * v1 i := by
      intro i; rcases hmem i with h0 | h1
      · rw [h0, zero_mul]
      · rw [h1, one_mul]; exact le_of_lt (hv1 i)
    have hpos : 0 < embed y u1 * v1 u1 := by simp [embed, hv1 u1]
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨u1, Finset.mem_univ u1, hpos⟩
  have hembed_v2 : ∀ y, dot (embed y) (c2 • (stdBasis u1 - stdBasis u2)) ≠ 0 := by
    intro y
    have h : dot (embed y) (c2 • (stdBasis u1 - stdBasis u2)) = c2 := by
      simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      have : ∀ i : Fin n, embed y i * (c2 * ((if i = u1 then (1 : ℝ) else 0) - (if i = u2 then 1 else 0))) =
          c2 * (embed y i * (if i = u1 then 1 else 0) - embed y i * (if i = u2 then 1 else 0)) := by
        intro i; ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [embed, h12.symm]
    rw [h]; exact hc2
  have hembed_v3 : ∀ y, dot (embed y) (c3 • (stdBasis u3 - stdBasis u4)) ≠ 0 := by
    intro y
    have h : dot (embed y) (c3 • (stdBasis u3 - stdBasis u4)) = c3 := by
      simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      have : ∀ i : Fin n, embed y i * (c3 * ((if i = u3 then (1 : ℝ) else 0) - (if i = u4 then 1 else 0))) =
          c3 * (embed y i * (if i = u3 then 1 else 0) - embed y i * (if i = u4 then 1 else 0)) := by
        intro i; ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp [embed, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    rw [h]; exact hc3
  -- Compute dot (embed y) v = v u1 + v u3 + dot (restrict v) y
  let restrict : (Fin n → ℝ) → (R → ℝ) := fun v r => v r.1
  have hdot_embed : ∀ (v : Fin n → ℝ) (y : R → ℝ),
      dot (embed y) v = v u1 + v u3 + dot (restrict v) y := by
    intro v y
    unfold dot
    let S4 : Finset (Fin n) := {u1, u2, u3, u4}
    rw [← Finset.sum_add_sum_compl S4]
    have hS4 : ∑ x ∈ S4, embed y x * v x = v u1 + v u3 := by
      rw [Finset.sum_insert (by simp [h12, h13, h14])]
      rw [Finset.sum_insert (by simp [h23, h24])]
      rw [Finset.sum_insert (by simp [h34])]
      rw [Finset.sum_singleton]
      simp [embed, h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]
    have hcompl : ∑ x ∈ S4ᶜ, embed y x * v x = ∑ r : R, restrict v r * y r := by
      refine Finset.sum_bij (fun x hx => ⟨x, by
          simp only [S4, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          exact hx⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro r _
        refine ⟨r.1, ?_, rfl⟩
        simp only [S4, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact r.2
      · intro x hx
        simp only [S4, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [embed, restrict, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, mul_comm]
    rw [hS4, hcompl]
  -- Now argue by contradiction!
  by_contra hno
  push_neg at hno
  have hcov : ∀ y ∈ boolCubeOn R,
      dot (restrict v4) y = -(v4 u1 + v4 u3) ∨ dot (restrict v5) y = -(v5 u1 + v5 u3) := by
    intro y hy
    have h := hno (embed y) (hembed_cube y hy) (hembed_ne0 y) (hembed_v1 y hy)
      (hembed_v2 y) (hembed_v3 y)
    by_cases h4 : dot (embed y) v4 = 0
    · left; rw [hdot_embed] at h4; linarith
    · right; have h5 := h h4; rw [hdot_embed] at h5; linarith
  -- Helper: if restrict v = 0 and v u1 + v u3 = 0 for an eigenvector v with v ≠ 0, contradiction via no_twin_balance_eigenvector
  have hbal_contra : ∀ (v : Fin n → ℝ) (lam : ℝ), v ≠ 0 → matVec A v = lam • v →
      v u1 = v u2 → v u3 = v u4 → v u1 + v u3 = 0 → restrict v = 0 → False := by
    intro v lam hv_ne heig hv_eq1 hv_eq2 hv_bal hres0
    have hα_ne : v u1 ≠ 0 := by
      intro h0; apply hv_ne; ext x; simp only [Pi.zero_apply]
      by_cases hx1 : x = u1; · subst hx1; exact h0
      by_cases hx2 : x = u2; · subst hx2; linarith
      by_cases hx3 : x = u3; · subst hx3; linarith
      by_cases hx4 : x = u4; · subst hx4; linarith
      exact congrFun hres0 ⟨x, hx1, hx2, hx3, hx4⟩
    have hv_form : v = (-v u1) • (stdBasis u3 + stdBasis u4 - stdBasis u1 - stdBasis u2) := by
      ext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
      by_cases hx1 : x = u1; · subst hx1; simp [h12, h13, h14]
      by_cases hx2 : x = u2; · subst hx2; simp [h12.symm, h23, h24]; linarith
      by_cases hx3 : x = u3; · subst hx3; simp [h13.symm, h23.symm, h34]; linarith
      by_cases hx4 : x = u4; · subst hx4; simp [h14.symm, h24.symm, h34.symm]; linarith
      have h0 : v x = 0 := congrFun hres0 ⟨x, hx1, hx2, hx3, hx4⟩
      simp [hx1, hx2, hx3, hx4, h0]
    have hlin_eig : ∀ (c : ℝ) (w : Fin n → ℝ) (l : ℝ), c ≠ 0 →
        matVec A (c • w) = l • (c • w) → matVec A w = l • w := by
      intro c w l hc hw
      ext x
      have hx := congrFun hw x
      have hm : matVec A (c • w) x = c * matVec A w x := by
        simp only [matVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hm] at hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      have : c * (matVec A w x - l * w x) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hc
      linarith
    have he2' := hlin_eig c2 _ 0 hc2 heig2
    have he3' := hlin_eig c3 _ (-1) hc3 heig3
    rw [hv_form] at heig
    have he4' := hlin_eig (-v u1) _ lam (neg_ne_zero.mpr hα_ne) heig
    have h0eqm1 := no_twin_balance_eigenvector hA h12 h34 h13.symm h23.symm h14.symm h24.symm he2' he3' he4'
    linarith
  -- Subcase A0: restrict v4 = 0 or restrict v5 = 0
  by_cases hr4 : restrict v4 = 0
  · by_cases hb4 : v4 u1 + v4 u3 = 0
    · exact hbal_contra v4 lam4 hv4_ne heig4 hv4_eq1 hv4_eq2 hb4 hr4
    · -- Then restrict v5 must cover all of boolCubeOn R
      have h5all : ∀ y ∈ boolCubeOn R, dot (restrict v5) y = -(v5 u1 + v5 u3) := by
        intro y hy
        rcases hcov y hy with h4 | h5
        · exfalso; rw [hr4] at h4; simp [dot] at h4; exact hb4 (by linarith)
        · exact h5
      have hb5 : v5 u1 + v5 u3 = 0 := by
        have h0 := h5all 0 zero_mem_boolCubeOn; rw [dot_zero_right] at h0; linarith
      have hr5 : restrict v5 = 0 := by
        ext r; simp only [Pi.zero_apply]; have hr := h5all (stdBasis r) (stdBasis_mem_boolCubeOn r)
        rw [dot_stdBasis, hb5] at hr; linarith
      exact hbal_contra v5 lam5 hv5_ne heig5 hv5_eq1 hv5_eq2 hb5 hr5
  by_cases hr5 : restrict v5 = 0
  · by_cases hb5 : v5 u1 + v5 u3 = 0
    · exact hbal_contra v5 lam5 hv5_ne heig5 hv5_eq1 hv5_eq2 hb5 hr5
    · have h4all : ∀ y ∈ boolCubeOn R, dot (restrict v4) y = -(v4 u1 + v4 u3) := by
        intro y hy
        rcases hcov y hy with h4 | h5
        · exact h4
        · exfalso; rw [hr5] at h5; simp [dot] at h5; exact hb5 (by linarith)
      have hb4 : v4 u1 + v4 u3 = 0 := by
        have h0 := h4all 0 zero_mem_boolCubeOn; rw [dot_zero_right] at h0; linarith
      have hr4' : restrict v4 = 0 := by
        ext r; simp only [Pi.zero_apply]; have hr := h4all (stdBasis r) (stdBasis_mem_boolCubeOn r)
        rw [dot_stdBasis, hb4] at hr; linarith
      exact hr4 hr4'
  -- Now restrict v4 ≠ 0 and restrict v5 ≠ 0: apply two_affine_hyperplane_classification!
  have hclass := two_affine_hyperplane_classification (restrict v4) (restrict v5)
    (-(v4 u1 + v4 u3)) (-(v5 u1 + v5 u3)) hr4 hr5 hcov
  rcases hclass with ⟨k, hk4, hk5, hzero_or⟩ | ⟨i, j, hij, hij4, hij5, hcases⟩
  · -- Subcase A1: support size 1 ({k.1})
    have hsupp4 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ k.1 → v4 x = 0 := by
      intro x hx1 hx2 hx3 hx4 hxk
      by_cases hne : v4 x = 0; · exact hne
      exfalso
      have hmem : (⟨x, hx1, hx2, hx3, hx4⟩ : R) ∈ vecSupp (restrict v4) := by
        simp [mem_vecSupp, restrict, hne]
      rw [hk4, Finset.mem_singleton] at hmem
      exact hxk (congrArg Subtype.val hmem)
    have hsupp5 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ k.1 → v5 x = 0 := by
      intro x hx1 hx2 hx3 hx4 hxk
      by_cases hne : v5 x = 0; · exact hne
      exfalso
      have hmem : (⟨x, hx1, hx2, hx3, hx4⟩ : R) ∈ vecSupp (restrict v5) := by
        simp [mem_vecSupp, restrict, hne]
      rw [hk5, Finset.mem_singleton] at hmem
      exact hxk (congrArg Subtype.val hmem)
    rcases hzero_or with hb4 | hb5
    · exact double_twin_case_A1_impossible hA hv1 hv4_ne hv5_ne hv4_v1 hv5_v1 hv4_v5
        h12 h34 h13 h14 h23 h24 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
        hA12 hA34 hA_tw1 hA_tw2 hlam4_0 hlam5_0 heig4 heig5
        hv4_eq1 hv4_eq2 (by linarith) hv5_eq1 hv5_eq2 hsupp4 hsupp5
    · have hv5_v4 : dot v5 v4 = 0 := by
        rw [← hv4_v5]; simp only [dot, mul_comm]
      exact double_twin_case_A1_impossible hA hv1 hv5_ne hv4_ne hv5_v1 hv4_v1 hv5_v4
        h12 h34 h13 h14 h23 h24 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
        hA12 hA34 hA_tw1 hA_tw2 hlam5_0 hlam4_0 heig5 heig4
        hv5_eq1 hv5_eq2 (by linarith) hv4_eq1 hv4_eq2 hsupp5 hsupp4
  · -- Subcase A2: support size 2 ({i.1, j.1})
    have hij_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hsupp4 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i.1 → x ≠ j.1 → v4 x = 0 := by
      intro x hx1 hx2 hx3 hx4 hxi hxj
      by_cases hne : v4 x = 0; · exact hne
      exfalso
      have hmem : (⟨x, hx1, hx2, hx3, hx4⟩ : R) ∈ vecSupp (restrict v4) := by
        simp [mem_vecSupp, restrict, hne]
      rw [hij4, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hxi (congrArg Subtype.val h)
      · exact hxj (congrArg Subtype.val h)
    have hsupp5 : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i.1 → x ≠ j.1 → v5 x = 0 := by
      intro x hx1 hx2 hx3 hx4 hxi hxj
      by_cases hne : v5 x = 0; · exact hne
      exfalso
      have hmem : (⟨x, hx1, hx2, hx3, hx4⟩ : R) ∈ vecSupp (restrict v5) := by
        simp [mem_vecSupp, restrict, hne]
      rw [hij5, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hxi (congrArg Subtype.val h)
      · exact hxj (congrArg Subtype.val h)
    -- Helper for the symmetric A2 step: va has α_a+β_a=0 and va i + va j = 0, vb has vb i = vb j = -(α_b+β_b) ≠ 0
    have hA2_step : ∀ (va vb : Fin n → ℝ) (lama lamb : ℝ),
        dot va vb = 0 → matVec A va = lama • va → matVec A vb = lamb • vb →
        lama ≠ 0 → lama ≠ -1 →
        va u1 = va u2 → va u3 = va u4 → va u1 + va u3 = 0 → va i.1 + va j.1 = 0 → va i.1 ≠ 0 →
        vb u1 = vb u2 → vb u3 = vb u4 →
        vb i.1 = -(vb u1 + vb u3) → vb j.1 = -(vb u1 + vb u3) → vb i.1 ≠ 0 →
        (∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i.1 → x ≠ j.1 → va x = 0) →
        (∀ x, x ≠ u1 → x ≠ u2 → x ≠ u3 → x ≠ u4 → x ≠ i.1 → x ≠ j.1 → vb x = 0) →
        False := by
      intro va vb lama lamb hab hea heb hl0 hlm1 ha1 ha2 habal haij hai_ne hb1 hb2 hbi hbj hbi_ne hsa hsb
      -- First: va u1 ≠ 0, else va = (va i.1) • (stdBasis i.1 - stdBasis j.1) is a 3rd twin-pair eigenvector!
      have ha_u1_ne : va u1 ≠ 0 := by
        intro h0
        have hva_twin : va = (va i.1) • (stdBasis i.1 - stdBasis j.1) := by
          ext x
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
          by_cases hxi : x = i.1; · subst hxi; simp [hij_val]
          by_cases hxj : x = j.1; · subst hxj; simp [hij_val.symm]; linarith
          by_cases hx1 : x = u1; · subst hx1; simp [i.2.1.symm, j.2.1.symm, h0]
          by_cases hx2 : x = u2; · subst hx2; simp [i.2.2.1.symm, j.2.2.1.symm]; linarith
          by_cases hx3 : x = u3; · subst hx3; simp [i.2.2.2.1.symm, j.2.2.2.1.symm]; linarith
          by_cases hx4 : x = u4; · subst hx4; simp [i.2.2.2.2.symm, j.2.2.2.2.symm]; linarith
          simp [hxi, hxj, hsa x hx1 hx2 hx3 hx4 hxi hxj]
        rw [hva_twin] at hea
        have hlam := (twin_eigenvector_eigenvalue_zero_or_neg_one hA hij_val hai_ne hea).2
        rcases hlam with h | h
        · exact hl0 h
        · exact hlm1 h
      -- Orthogonality dot va vb = 0 forces vb u1 = vb u3
      have hb_eq13 : vb u1 = vb u3 := by
        have hsum6 : ∑ x : Fin n, va x * vb x =
            va u1 * vb u1 + va u2 * vb u2 + va u3 * vb u3 + va u4 * vb u4 +
            va i.1 * vb i.1 + va j.1 * vb j.1 := by
          let S6 : Finset (Fin n) := {u1, u2, u3, u4, i.1, j.1}
          rw [← Finset.sum_subset (Finset.subset_univ S6)]
          · rw [Finset.sum_insert (by simp [h12, h13, h14, i.2.1.symm, j.2.1.symm])]
            rw [Finset.sum_insert (by simp [h23, h24, i.2.2.1.symm, j.2.2.1.symm])]
            rw [Finset.sum_insert (by simp [h34, i.2.2.2.1.symm, j.2.2.2.1.symm])]
            rw [Finset.sum_insert (by simp [i.2.2.2.2.symm, j.2.2.2.2.symm])]
            rw [Finset.sum_insert (by simp [hij_val])]
            rw [Finset.sum_singleton]; ring
          · intro x _ hx
            simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hsa x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2, zero_mul]
        unfold dot at hab
        rw [hsum6] at hab
        have : 2 * va u1 * (vb u1 - vb u3) = 0 := by
          have h1 : va i.1 * vb i.1 + va j.1 * vb j.1 = 0 := by
            rw [hbi, hbj]
            calc va i.1 * -(vb u1 + vb u3) + va j.1 * -(vb u1 + vb u3)
                = (va i.1 + va j.1) * -(vb u1 + vb u3) := by ring
              _ = 0 := by rw [haij, zero_mul]
          rw [← ha1, ← ha2, ← hb1, ← hb2] at hab
          have ha3 : va u3 = -va u1 := by linarith
          rw [ha3] at hab
          linarith
        have h2a : 2 * va u1 ≠ 0 := mul_ne_zero (by norm_num) ha_u1_ne
        have := (mul_eq_zero.mp this).resolve_left h2a
        linarith
      have hb_u1_ne : vb u1 ≠ 0 := by intro h0; apply hbi_ne; linarith
      exact double_twin_case_A2_impossible hA heb h12 h34 h13 h14 h23 h24
        i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 hij_val
        hA12 hA34 hA_tw1 hA_tw2 hb_u1_ne hb1 hb2 hb_eq13 (by linarith) (by linarith) hsb
    have hi4_ne : v4 i.1 ≠ 0 := by
      have hm : i ∈ vecSupp (restrict v4) := by rw [hij4]; simp
      exact (mem_vecSupp.mp hm : restrict _ i ≠ 0)
    have hi5_ne : v5 i.1 ≠ 0 := by
      have hm : i ∈ vecSupp (restrict v5) := by rw [hij5]; simp
      exact (mem_vecSupp.mp hm : restrict _ i ≠ 0)
    rcases hcases with ⟨hb4, haij, hbi, hbj⟩ | ⟨hb5, hbij, hai, haj⟩
    · exact hA2_step v4 v5 lam4 lam5 hv4_v5 heig4 heig5 hlam4_0 hlam4_m1
        hv4_eq1 hv4_eq2 (by linarith) haij hi4_ne hv5_eq1 hv5_eq2 hbi hbj hi5_ne hsupp4 hsupp5
    · have hv5_v4 : dot v5 v4 = 0 := by rw [← hv4_v5]; simp only [dot, mul_comm]
      exact hA2_step v5 v4 lam5 lam4 hv5_v4 heig5 heig4 hlam5_0 hlam5_m1
        hv5_eq1 hv5_eq2 (by linarith) hbij hi5_ne hv4_eq1 hv4_eq2 hai haj hi4_ne hsupp5 hsupp4

/-- **Regime A (`t = 2` Twin-Pair Eigenvectors) Unconditional Controllability Theorem for `r = 5`:**
Completely eliminates the `linear_algebraic_barrier_all_n` barrier for all simple graph adjacency
matrices `A`! -/
theorem double_twin_r5_controllable {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 v2 v3 v4 v5 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (hv4_v1 : dot v4 v1 = 0) (hv5_v1 : dot v5 v1 = 0)
    (hv2_v3 : dot v2 v3 = 0) (hv4_v2 : dot v4 v2 = 0) (hv4_v3 : dot v4 v3 = 0)
    (hv5_v2 : dot v5 v2 = 0) (hv5_v3 : dot v5 v3 = 0) (hv4_v5 : dot v4 v5 = 0)
    {u1 u2 u3 u4 : Fin n} (h12 : u1 ≠ u2) (h34 : u3 ≠ u4)
    {c2 c3 : ℝ} (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (hv2_eq : v2 = c2 • (stdBasis u1 - stdBasis u2))
    (hv3_eq : v3 = c3 • (stdBasis u3 - stdBasis u4))
    {lam2 lam3 lam4 lam5 : ℝ}
    (heig2 : matVec A v2 = lam2 • v2) (heig3 : matVec A v3 = lam3 • v3)
    (heig4 : matVec A v4 = lam4 • v4) (heig5 : matVec A v5 = lam5 • v5)
    (h23 : lam2 ≠ lam3) (h24 : lam2 ≠ lam4) (h25 : lam2 ≠ lam5)
    (h34_l : lam3 ≠ lam4) (h35 : lam3 ≠ lam5) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  have hl2 := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h12 hc2 (hv2_eq ▸ heig2)).2
  have hl3 := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h34 hc3 (hv3_eq ▸ heig3)).2
  rcases hl2 with rfl | rfl <;> rcases hl3 with rfl | rfl
  · exact absurd rfl h23
  · exact double_twin_r5_ordered hA hv1 hv4_ne hv5_ne hv4_v1 hv5_v1
      hv2_v3 hv4_v2 hv4_v3 hv5_v2 hv5_v3 hv4_v5 h12 h34 hc2 hc3 hv2_eq hv3_eq
      heig2 heig3 heig4 heig5 h24.symm h34_l.symm h25.symm h35.symm
  · have hv3_v2 : dot v3 v2 = 0 := by rw [← hv2_v3]; simp only [dot, mul_comm]
    obtain ⟨b, hb1, hb2, hb3, hb_v3, hb_v2, hb_v4, hb_v5⟩ :=
      double_twin_r5_ordered hA hv1 hv4_ne hv5_ne hv4_v1 hv5_v1
        hv3_v2 hv4_v3 hv4_v2 hv5_v3 hv5_v2 hv4_v5 h34 h12 hc3 hc2 hv3_eq hv2_eq
        heig3 heig2 heig4 heig5 h34_l.symm h24.symm h35.symm h25.symm
    exact ⟨b, hb1, hb2, hb3, hb_v2, hb_v3, hb_v4, hb_v5⟩
  · exact absurd rfl h23

#print axioms double_twin_case_A1_impossible
#print axioms double_twin_case_A2_impossible
#print axioms double_twin_r5_controllable

end AguilarBinaryControllability
