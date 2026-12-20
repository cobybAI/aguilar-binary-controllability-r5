import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.HyperplaneCover

/-!
# Batch 5: Equal-Magnitude Dichotomy, Eigenvalue-Support Bound, and Arbitrary-r Spectral-Kraft Theorem

Proves:
1. `unequal_mag_affine_le_quarter`: Five-line Equal-Magnitude Dichotomy for affine hyperplanes
   on `{0, 1}^ι`: if `v` has two nonzero coordinates `a ≠ b` with `|v a| ≠ |v b|`, then
   `4 * |{y ∈ {0, 1}^ι : v · y = c}| ≤ 2^|ι|`.
2. `equal_mag_eigenvector_support_ge`: For any simple graph adjacency matrix `A` (`IsSimpleAdj A`)
   and any `{-1, 0, +1}` eigenvector `v` with eigenvalue `lam` having both `+1` and `-1` entries,
   `|S^+| ≥ max (lam + 1) (-lam)` and `|S^-| ≥ max (lam + 1) (-lam)`, hence
   `|supp(v)| ≥ 2 * max (lam + 1) (-lam)`.
3. `twin_eigenvector_eigenvalue_zero_or_neg_one`: Any twin-pair eigenvector `c • (e_{u1} - e_{u2})`
   of `IsSimpleAdj A` has eigenvalue `lam = -A u1 u2 ∈ {0, -1}`.
4. `at_most_two_twin_eigenvectors`: No three spectrally disjoint eigenvectors of `IsSimpleAdj A`
   can all be twin-pair eigenvectors.
5. `sharp_spectral_kraft_controllable`: Unconditional arbitrary-`r` binary controllability theorem
   whenever the sum of subspace covering densities satisfies `∑_{k} |W_k^⊥ ∩ {0,1}^n| ≤ 2^n` (for `m ≥ 2`
   non-Perron blocks, or `< 2^n` for `m = 1`).
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-! ### 1. Five-Line Equal-Magnitude Dichotomy for Affine Hyperplanes -/

lemma card_boolCubeOn (ι : Type*) [Fintype ι] :
    (boolCubeOn ι).card = 2 ^ Fintype.card ι := by
  simp only [boolCubeOn, Fintype.card_piFinset]
  have h2 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by
    rw [Finset.card_pair]; norm_num
  simp [h2]

/-- **Equal-Magnitude Dichotomy for Affine Hyperplanes:**
If `v : ι → ℝ` has two distinct nonzero coordinates `a ≠ b` with `v a ≠ v b` and `v a + v b ≠ 0`
(equivalently `|v a| ≠ |v b|`), then for every `c : ℝ`,
`4 * |{y ∈ {0, 1}^ι : v · y = c}| ≤ 2 ^ |ι|`. -/
theorem unequal_mag_affine_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (c : ℝ) {a b : ι} (hab : a ≠ b)
    (ha : v a ≠ 0) (hb : v b ≠ 0) (hne : v a ≠ v b) (hadd : v a + v b ≠ 0) :
    4 * ((boolCubeOn ι).filter (fun y => dot v y = c)).card ≤ 2 ^ Fintype.card ι := by
  let R := {x : ι // x ≠ a ∧ x ≠ b}
  let S := (boolCubeOn ι).filter (fun y => dot v y = c)
  let proj : (ι → ℝ) → (R → ℝ) := fun y r => y r.1
  -- proj maps S into boolCubeOn R
  have hmaps : ∀ y ∈ S, proj y ∈ boolCubeOn R := by
    intro y hy
    rw [mem_boolCubeOn]
    intro r
    exact (mem_boolCubeOn.mp (Finset.mem_filter.mp hy).1) r.1
  -- proj is injective on S!
  have hinj : Set.InjOn proj (S : Set (ι → ℝ)) := by
    intro y1 hy1 y2 hy2 hproj
    have hy1_cube := mem_boolCubeOn.mp (Finset.mem_filter.mp hy1).1
    have hy2_cube := mem_boolCubeOn.mp (Finset.mem_filter.mp hy2).1
    have hy1_eq : dot v y1 = c := (Finset.mem_filter.mp hy1).2
    have hy2_eq : dot v y2 = c := (Finset.mem_filter.mp hy2).2
    have hrest : ∀ x : ι, x ≠ a → x ≠ b → y1 x = y2 x := by
      intro x hxa hxb
      exact congrFun hproj ⟨x, hxa, hxb⟩
    -- Compute dot v y1 - dot v y2 = v a * (y1 a - y2 a) + v b * (y1 b - y2 b) = 0
    have hdiff : v a * (y1 a - y2 a) + v b * (y1 b - y2 b) = 0 := by
      have h0 : ∑ x : ι, v x * (y1 x - y2 x) = 0 := by
        have : ∑ x : ι, v x * (y1 x - y2 x) = dot v y1 - dot v y2 := by
          simp only [dot, mul_sub, Finset.sum_sub_distrib]
        linarith
      have hsplit : ∑ x : ι, v x * (y1 x - y2 x) =
          v a * (y1 a - y2 a) + v b * (y1 b - y2 b) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ (Finset.univ : Finset ι).erase a :=
          Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have hzero : ∑ x ∈ ((Finset.univ : Finset ι).erase a).erase b, v x * (y1 x - y2 x) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [hrest x hxa hxb, sub_self, mul_zero]
        rw [hzero, add_zero]
      linarith
    -- Since y1 a, y2 a, y1 b, y2 b ∈ {0, 1}, all 4 values 0, v a, v b, v a + v b are distinct
    have ha_eq : y1 a = y2 a := by
      rcases hy1_cube a with h1a | h1a <;> rcases hy2_cube a with h2a | h2a <;>
      rcases hy1_cube b with h1b | h1b <;> rcases hy2_cube b with h2b | h2b <;>
      simp only [h1a, h2a, h1b, h2b] at hdiff ⊢ <;>
      first | rfl | (exfalso; apply ha; linarith) | (exfalso; apply hb; linarith)
            | (exfalso; apply hne; linarith) | (exfalso; apply hadd; linarith)
    have hb_eq : y1 b = y2 b := by
      rw [ha_eq, sub_self, mul_zero, zero_add] at hdiff
      have := (mul_eq_zero.mp hdiff).resolve_left hb
      linarith
    ext x
    by_cases hxa : x = a
    · subst hxa; exact ha_eq
    · by_cases hxb : x = b
      · subst hxb; exact hb_eq
      · exact hrest x hxa hxb
  -- Therefore S.card ≤ (boolCubeOn R).card = 2 ^ Fintype.card R
  have hcard_le : S.card ≤ (boolCubeOn R).card :=
    Finset.card_le_card_of_injOn proj hmaps hinj
  rw [card_boolCubeOn] at hcard_le
  -- And Fintype.card R + 2 = Fintype.card ι
  have hcardR : Fintype.card R + 2 = Fintype.card ι := by
    have h1 : Fintype.card R = ((Finset.univ : Finset ι).filter (fun x => x ≠ a ∧ x ≠ b)).card := by
      rw [Fintype.card_subtype]
    have h2 : (Finset.univ : Finset ι).filter (fun x => x ≠ a ∧ x ≠ b) =
        ((Finset.univ : Finset ι).erase a).erase b := by
      ext x; simp [and_comm]
    rw [h1, h2]
    have hb_mem : b ∈ (Finset.univ : Finset ι).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have h3 : (((Finset.univ : Finset ι).erase a).erase b).card + 1 =
        ((Finset.univ : Finset ι).erase a).card :=
      Finset.card_erase_add_one hb_mem
    have h4 : ((Finset.univ : Finset ι).erase a).card + 1 = (Finset.univ : Finset ι).card :=
      Finset.card_erase_add_one (Finset.mem_univ a)
    rw [Finset.card_univ] at h4
    omega
  have hpow : 4 * 2 ^ Fintype.card R = 2 ^ Fintype.card ι := by
    rw [← hcardR, pow_add]
    ring
  calc 4 * S.card ≤ 4 * 2 ^ Fintype.card R := Nat.mul_le_mul_left 4 hcard_le
    _ = 2 ^ Fintype.card ι := hpow

/-! ### 2. Eigenvalue-Support Bound for Simple Graph Adjacency Eigenvectors -/

/-- **Adjacency Eigenvalue-Support Bound:**
For any simple graph adjacency matrix `A` (`IsSimpleAdj A`) and any `{-1, 0, +1}` eigenvector `v`
of `A` with eigenvalue `lam` having both `+1` and `-1` coordinates, both `|S^+|` and `|S^-|` are
at least `max (lam + 1) (-lam)`, so `|supp(v)| ≥ 2 * max (lam + 1) (-lam)`. -/
theorem equal_mag_eigenvector_support_ge {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v : Fin n → ℝ} {lam : ℝ} (heig : matVec A v = lam • v)
    (hpm : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1)
    (hpos : ∃ i, v i = 1) (hneg : ∃ j, v j = -1) :
    let Sp := (Finset.univ : Finset (Fin n)).filter (fun i => v i = 1)
    let Sm := (Finset.univ : Finset (Fin n)).filter (fun i => v i = -1)
    (lam + 1 ≤ (Sp.card : ℝ) ∧ -lam ≤ (Sp.card : ℝ)) ∧
    (lam + 1 ≤ (Sm.card : ℝ) ∧ -lam ≤ (Sm.card : ℝ)) ∧
    2 * max (lam + 1) (-lam) ≤ ((vecSupp v).card : ℝ) := by
  intro Sp Sm
  have hA01 : ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1 := by
    intro x y
    rcases hA.binary x y with h | h <;> rw [h] <;> constructor <;> norm_num
  -- Helper: expand matVec A v x = ∑_{j ∈ Sp} A x j - ∑_{k ∈ Sm} A x k
  have hexpand : ∀ x : Fin n, matVec A v x = (∑ j ∈ Sp, A x j) - (∑ k ∈ Sm, A x k) := by
    intro x
    have hdisj : Disjoint Sp Sm := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith
    have hunion : ∀ j : Fin n, j ∉ Sp ∪ Sm → A x j * v j = 0 := by
      intro j hj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sp, Sm,
        not_or] at hj
      rcases hpm j with h0 | h1 | h2
      · rw [h0, mul_zero]
      · exact absurd h1 hj.1
      · exact absurd h2 hj.2
    unfold matVec
    rw [← Finset.sum_subset (Finset.subset_univ (Sp ∪ Sm)) (fun j _ hj => hunion j hj)]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ j ∈ Sp, A x j * v j = ∑ j ∈ Sp, A x j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [(Finset.mem_filter.mp hj).2, mul_one]
    have h2 : ∑ k ∈ Sm, A x k * v k = -(∑ k ∈ Sm, A x k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k hk
      rw [(Finset.mem_filter.mp hk).2]; ring
    rw [h1, h2]; ring
  -- Evaluate at i ∈ Sp
  rcases hpos with ⟨i, hi⟩
  have hi_mem : i ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hlam_i : lam = (∑ j ∈ Sp.erase i, A i j) - (∑ k ∈ Sm, A i k) := by
    have h := congrFun heig i
    rw [hexpand i] at h
    simp only [Pi.smul_apply, smul_eq_mul, hi, mul_one] at h
    rw [← Finset.add_sum_erase _ _ hi_mem, hA.zero_diag i, zero_add] at h
    linarith
  have hSp_sum_le : ∑ j ∈ Sp.erase i, A i j ≤ ((Sp.erase i).card : ℝ) := by
    calc ∑ j ∈ Sp.erase i, A i j ≤ ∑ _j ∈ Sp.erase i, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => (hA01 i j).2)
      _ = ((Sp.erase i).card : ℝ) := by simp
  have hSp_sum_nonneg : 0 ≤ ∑ j ∈ Sp.erase i, A i j :=
    Finset.sum_nonneg (fun j _ => (hA01 i j).1)
  have hSm_sum_le : ∑ k ∈ Sm, A i k ≤ (Sm.card : ℝ) := by
    calc ∑ k ∈ Sm, A i k ≤ ∑ _k ∈ Sm, (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => (hA01 i k).2)
      _ = (Sm.card : ℝ) := by simp
  have hSm_sum_nonneg : 0 ≤ ∑ k ∈ Sm, A i k :=
    Finset.sum_nonneg (fun k _ => (hA01 i k).1)
  have hcard_Sp_erase : ((Sp.erase i).card : ℝ) + 1 = (Sp.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hi_mem
  have hSp_ge_lam1 : lam + 1 ≤ (Sp.card : ℝ) := by linarith
  have hSm_ge_neg : -lam ≤ (Sm.card : ℝ) := by linarith
  -- Evaluate at k ∈ Sm
  rcases hneg with ⟨k, hk⟩
  have hk_mem : k ∈ Sm := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hlam_k : -lam = (∑ j ∈ Sp, A k j) - (∑ l ∈ Sm.erase k, A k l) := by
    have h := congrFun heig k
    rw [hexpand k] at h
    simp only [Pi.smul_apply, smul_eq_mul, hk, mul_neg_one] at h
    rw [← Finset.add_sum_erase _ _ hk_mem, hA.zero_diag k, zero_add] at h
    linarith
  have hSp_sum_le_k : ∑ j ∈ Sp, A k j ≤ (Sp.card : ℝ) := by
    calc ∑ j ∈ Sp, A k j ≤ ∑ _j ∈ Sp, (1 : ℝ) :=
          Finset.sum_le_sum (fun j _ => (hA01 k j).2)
      _ = (Sp.card : ℝ) := by simp
  have hSp_sum_nonneg_k : 0 ≤ ∑ j ∈ Sp, A k j :=
    Finset.sum_nonneg (fun j _ => (hA01 k j).1)
  have hSm_sum_le_k : ∑ l ∈ Sm.erase k, A k l ≤ ((Sm.erase k).card : ℝ) := by
    calc ∑ l ∈ Sm.erase k, A k l ≤ ∑ _l ∈ Sm.erase k, (1 : ℝ) :=
          Finset.sum_le_sum (fun l _ => (hA01 k l).2)
      _ = ((Sm.erase k).card : ℝ) := by simp
  have hSm_sum_nonneg_k : 0 ≤ ∑ l ∈ Sm.erase k, A k l :=
    Finset.sum_nonneg (fun l _ => (hA01 k l).1)
  have hcard_Sm_erase : ((Sm.erase k).card : ℝ) + 1 = (Sm.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hk_mem
  have hSp_ge_neg : -lam ≤ (Sp.card : ℝ) := by linarith
  have hSm_ge_lam1 : lam + 1 ≤ (Sm.card : ℝ) := by linarith
  -- Combine into vecSupp v = Sp ∪ Sm
  have hsupp_eq : vecSupp v = Sp ∪ Sm := by
    ext x
    simp only [mem_vecSupp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sp, Sm]
    constructor
    · intro hx; rcases hpm x with h0 | h1 | h2
      · exact absurd h0 hx
      · exact Or.inl h1
      · exact Or.inr h2
    · intro hx; rcases hx with h1 | h2 <;> linarith
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; linarith
  have hcard_supp : ((vecSupp v).card : ℝ) = (Sp.card : ℝ) + (Sm.card : ℝ) := by
    rw [hsupp_eq, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
  refine ⟨⟨hSp_ge_lam1, hSp_ge_neg⟩, ⟨hSm_ge_lam1, hSm_ge_neg⟩, ?_⟩
  rw [hcard_supp]
  have h1 : max (lam + 1) (-lam) ≤ (Sp.card : ℝ) := max_le hSp_ge_lam1 hSp_ge_neg
  have h2 : max (lam + 1) (-lam) ≤ (Sm.card : ℝ) := max_le hSm_ge_lam1 hSm_ge_neg
  linarith

/-! ### 3. Twin-Pair Eigenvalue Classification and Two-Twin-Pair Bound -/

/-- Any twin-pair eigenvector `c • (e_{u1} - e_{u2})` of a simple graph adjacency matrix `A`
has eigenvalue `lam = -A u1 u2 ∈ {0, -1}`. -/
theorem twin_eigenvector_eigenvalue_zero_or_neg_one {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hA : IsSimpleAdj A) {u1 u2 : Fin n} (hu : u1 ≠ u2) {c lam : ℝ} (hc : c ≠ 0)
    (heig : matVec A (c • (stdBasis u1 - stdBasis u2)) = lam • (c • (stdBasis u1 - stdBasis u2))) :
    lam = -A u1 u2 ∧ (lam = 0 ∨ lam = -1) := by
  have h1 := congrFun heig u1
  have hlin : matVec A (c • (stdBasis u1 - stdBasis u2)) u1 =
      c * matVec A (stdBasis u1 - stdBasis u2) u1 := by
    simp only [matVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hlin, matVec_stdBasis_sub, hA.zero_diag u1] at h1
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis, if_true, hu, if_false,
    sub_zero, mul_one, zero_sub] at h1
  have hlam : lam = -A u1 u2 := by
    have : c * (lam + A u1 u2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hc
    linarith
  refine ⟨hlam, ?_⟩
  rcases hA.binary u1 u2 with h0 | h1'
  · left; linarith
  · right; linarith

/-- No three spectrally disjoint eigenvectors of `IsSimpleAdj A` can all be twin-pair vectors. -/
theorem at_most_two_twin_eigenvectors {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {u1 u2 u3 u4 u5 u6 : Fin n} (h12 : u1 ≠ u2) (h34 : u3 ≠ u4) (h56 : u5 ≠ u6)
    {c1 c2 c3 lam1 lam2 lam3 : ℝ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (he1 : matVec A (c1 • (stdBasis u1 - stdBasis u2)) = lam1 • (c1 • (stdBasis u1 - stdBasis u2)))
    (he2 : matVec A (c2 • (stdBasis u3 - stdBasis u4)) = lam2 • (c2 • (stdBasis u3 - stdBasis u4)))
    (he3 : matVec A (c3 • (stdBasis u5 - stdBasis u6)) = lam3 • (c3 • (stdBasis u5 - stdBasis u6))) :
    lam1 = lam2 ∨ lam1 = lam3 ∨ lam2 = lam3 := by
  have h1 := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h12 hc1 he1).2
  have h2 := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h34 hc2 he2).2
  have h3 := (twin_eigenvector_eigenvalue_zero_or_neg_one hA h56 hc3 he3).2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h1, h2, h3]

/-! ### 4. Arbitrary-r Sharp Spectral-Kraft Controllability Theorem -/

/-- **Unconditional Arbitrary-`r` Spectral-Kraft Controllability Theorem:**
Let `v1 > 0` and let `W : Fin m → Submodule ℝ (Fin n → ℝ)` be any finite family of `m ≥ 1`
subspaces. If either `m = 1` and `|W_0^⊥ ∩ {0,1}^n| < 2^n`, or `m ≥ 2` and
`∑_{k} |W_k^⊥ ∩ {0,1}^n| ≤ 2^n`, then there exists `b ∈ {0, 1}^n \ {0}` such that
`b · v1 > 0` and `b ∉ W_k^⊥` for every `k : Fin m`. -/
theorem sharp_spectral_kraft_controllable {n m : ℕ}
    (v1 : Fin n → ℝ) (hv1_pos : ∀ i, 0 < v1 i)
    (W : Fin m → Submodule ℝ (Fin n → ℝ))
    (hsum : (m ≥ 2 ∧ ∑ k : Fin m, ((boolCube n).filter (fun b => ∀ w ∈ W k, dot b w = 0)).card ≤ 2 ^ n) ∨
            (m = 1 ∧ ∑ k : Fin m, ((boolCube n).filter (fun b => ∀ w ∈ W k, dot b w = 0)).card < 2 ^ n)) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧ ∀ k : Fin m, ∃ w ∈ W k, dot b w ≠ 0 := by
  let S : Fin m → Finset (Fin n → ℝ) := fun k =>
    (boolCube n).filter (fun b => ∀ w ∈ W k, dot b w = 0)
  have h0_mem : ∀ k : Fin m, (0 : Fin n → ℝ) ∈ S k := by
    intro k
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp [boolCube]
    · intro w _; simp [dot]
  -- Bound the cardinality of the union of S k by ∑ (S k).card - (m - 1)
  have hunion_lt : (Finset.univ.biUnion S).card < (boolCube n).card := by
    have hcube_card : (boolCube n).card = 2 ^ n := by
      have h1 : boolCube n = boolCubeOn (Fin n) := by
        ext b; simp [boolCube, boolCubeOn, Fintype.mem_piFinset]
      rw [h1, card_boolCubeOn, Fintype.card_fin]
    rw [hcube_card]
    rcases hsum with ⟨hm2, hle⟩ | ⟨hm1, hlt⟩
    · -- For m ≥ 2, remove 0 from each S k: (⋃ S k) \ {0} = ⋃ (S k \ {0})
      let S' : Fin m → Finset (Fin n → ℝ) := fun k => (S k).erase 0
      have h0_in_union : (0 : Fin n → ℝ) ∈ Finset.univ.biUnion S := by
        exact Finset.mem_biUnion.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h0_mem _⟩
      have herase_eq : (Finset.univ.biUnion S).erase 0 = Finset.univ.biUnion S' := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and, S']
        constructor
        · rintro ⟨hb0, k, hbk⟩; exact ⟨k, hb0, hbk⟩
        · rintro ⟨k, hb0, hbk⟩; exact ⟨hb0, k, hbk⟩
      have hcard_union : (Finset.univ.biUnion S).card = (Finset.univ.biUnion S').card + 1 := by
        rw [← herase_eq, Finset.card_erase_add_one h0_in_union]
      have hcard_S' : ∀ k : Fin m, (S' k).card + 1 = (S k).card :=
        fun k => Finset.card_erase_add_one (h0_mem k)
      have hsum_S' : (∑ k : Fin m, (S' k).card) + m = ∑ k : Fin m, (S k).card := by
        have h := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin m)))
          (f := fun k => (S' k).card) (g := fun _ => 1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
        rw [← h]
        exact Finset.sum_congr rfl (fun k _ => hcard_S' k)
      have hbi : (Finset.univ.biUnion S').card ≤ ∑ k : Fin m, (S' k).card :=
        Finset.card_biUnion_le
      have hle' : ∑ k : Fin m, (S k).card ≤ 2 ^ n := hle
      omega
    · have hbi : (Finset.univ.biUnion S).card ≤ ∑ k : Fin m, (S k).card :=
        Finset.card_biUnion_le
      have hlt' : ∑ k : Fin m, (S k).card < 2 ^ n := hlt
      omega
  have hsub : Finset.univ.biUnion S ⊆ boolCube n := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨k, _, hbk⟩
    exact (Finset.mem_filter.mp hbk).1
  obtain ⟨b, hb_cube, hb_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
  have hb_ne0 : b ≠ 0 := by
    intro hb0; subst hb0
    apply hb_not
    have hm_pos : 0 < m := by rcases hsum with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    exact Finset.mem_biUnion.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, h0_mem _⟩
  have hbv1 : dot b v1 > 0 := by
    have hmem : ∀ i, b i = 0 ∨ b i = 1 := by
      simpa [boolCube, Fintype.mem_piFinset] using hb_cube
    have hnonneg : ∀ i, 0 ≤ b i * v1 i := by
      intro i; rcases hmem i with h0 | h1
      · rw [h0, zero_mul]
      · rw [h1, one_mul]; exact le_of_lt (hv1_pos i)
    have hex : ∃ i, b i ≠ 0 := by
      by_contra h; push_neg at h; exact hb_ne0 (funext h)
    rcases hex with ⟨i0, hi0⟩
    have hi0_one : b i0 = 1 := (hmem i0).resolve_left hi0
    have hpos_i0 : 0 < b i0 * v1 i0 := by rw [hi0_one, one_mul]; exact hv1_pos i0
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, hpos_i0⟩
  refine ⟨b, hb_cube, hb_ne0, hbv1, ?_⟩
  intro k
  by_contra h
  push_neg at h
  apply hb_not
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hb_cube, h⟩⟩

#print axioms unequal_mag_affine_le_quarter
#print axioms equal_mag_eigenvector_support_ge
#print axioms twin_eigenvector_eigenvalue_zero_or_neg_one
#print axioms at_most_two_twin_eigenvectors
#print axioms sharp_spectral_kraft_controllable

end AguilarBinaryControllability
