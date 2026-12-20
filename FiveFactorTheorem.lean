import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Aguilar.DoubleTwinR5
import Aguilar.SingleTwinR5
import Aguilar.NoTwinR5
import Aguilar.NoTwinR5Family2G
import Aguilar.NoTwinR5Star
import Aguilar.NoTwinR5Family1

/-!
# Unconditional Five-Factor Binary Controllability Theorem (Aguilar Conjecture for `r ≤ 5`)

This module unifies all three spectral regimes into the complete, unconditional five-factor
binary controllability theorem for simple graphs:

- **Regime A (`t ≥ 2` twin eigenvectors):** Closed unconditionally by `double_twin_r5_controllable`
  (`Aguilar.DoubleTwinR5`).
- **Regime B (`t = 1` twin eigenvector):** Closed unconditionally by `single_twin_r5_controllable`
  (`Aguilar.SingleTwinR5`).
- **Regime C (`t = 0` twin eigenvectors, all 35 tier combinations):**
  - `(D, D, D, D)` (1 tuple): `no_twin_all_tierD_controllable` (`Aguilar.NoTwinR5`).
  - All 24 non-all-`D` tuples with `≤ 1` Tier A eigenvector (including the 3 three-`D` tuples
    also independently certified in `Aguilar.NoTwinR5Family2G`): `no_twin_star_controllable`
    (`Aguilar.NoTwinR5Star`).
  - All 10 tuples with `≥ 2` Tier A eigenvectors (`(A, A, *, *)`): `no_twin_family1_controllable`
    (`Aguilar.NoTwinR5Family1`).

The final theorem `aguilar_five_factors_controllable` matches the exact subspace-level
interface of `aguilar_four_factors_controllable`, with zero auxiliary hypotheses.
-/

namespace AguilarBinaryControllability

open scoped Classical

/-! ### 1. Spectral Theorem Helper & Cube Normalization -/

/-- Every nonzero `A`-invariant real subspace `W ⊆ ℝ^n` for a symmetric matrix `A`
contains a nonzero real eigenvector of `A`. -/
private theorem exists_eigenvector_of_symm_invariant_r5 {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hSymm : ∀ i j, A i j = A j i)
    (W : Submodule ℝ (Fin n → ℝ))
    (hW_ne : ∃ w ∈ W, w ≠ 0)
    (hinv : ∀ w ∈ W, matVec A w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ lam : ℝ, matVec A v = lam • v := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  let TA : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x => e (matVec A (e.symm x))
      map_add' := fun x y => by
        ext i
        change matVec A (fun j => x j + y j) i = matVec A (fun j => x j) i + matVec A (fun j => y j) i
        simp [matVec, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        change matVec A (fun j => c * x j) i = c * matVec A (fun j => x j) i
        simp only [matVec, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring }
  have hTA_inv : ∀ x ∈ WE, TA x ∈ WE := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
    refine Submodule.mem_map.mpr ⟨matVec A w, hinv w hw, ?_⟩
    ext i; rfl
  let T : WE →ₗ[ℝ] WE := TA.restrict hTA_inv
  have hT_symm : T.IsSymmetric := by
    intro x y
    change @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (TA x.1) y.1 =
           @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x.1 (TA y.1)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i : Fin n, y.1 i * (∑ j : Fin n, A i j * x.1 j) =
           ∑ i : Fin n, (∑ j : Fin n, A i j * y.1 j) * x.1 i
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hSymm j i]; ring
  have hWE_pos : 0 < Module.finrank ℝ WE := by
    rcases hW_ne with ⟨w, hw, hw0⟩
    have hx_ne : (⟨e w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩ : WE) ≠ 0 := by
      intro h0
      apply hw0
      have h1 : e w = 0 := congrArg Subtype.val h0
      exact e.injective (by simpa using h1)
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨e w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩, 0, hx_ne⟩⟩
  haveI : FiniteDimensional ℝ WE := inferInstance
  let b := hT_symm.eigenvectorBasis (n := Module.finrank ℝ WE) rfl
  let idx : Fin (Module.finrank ℝ WE) := ⟨0, hWE_pos⟩
  let u : WE := b idx
  have hu_ne : u ≠ 0 := b.toBasis.ne_zero idx
  have hu_eig : T u = (hT_symm.eigenvalues rfl idx) • u :=
    hT_symm.apply_eigenvectorBasis rfl idx
  rcases Submodule.mem_map.mp u.2 with ⟨v, hvW, hveq⟩
  refine ⟨v, hvW, ?_, hT_symm.eigenvalues rfl idx, ?_⟩
  · intro hv0
    apply hu_ne
    apply Subtype.ext
    rw [← hveq, hv0, map_zero]
    rfl
  · have hval : TA u.1 = (hT_symm.eigenvalues rfl idx) • u.1 := congrArg Subtype.val hu_eig
    rw [← hveq] at hval
    have h1 : e (matVec A v) = e ((hT_symm.eigenvalues rfl idx) • v) := by
      simpa [TA, e] using hval
    exact e.injective h1

private lemma dot_comm_r5 {n : ℕ} (u v : Fin n → ℝ) : dot u v = dot v u := by
  unfold dot; apply Finset.sum_congr rfl; intro i _; ring

private lemma boolCube_eq_boolCubeOn_r5 (n : ℕ) : boolCube n = boolCubeOn (Fin n) := by
  ext b; simp [boolCube, boolCubeOn, Fintype.mem_piFinset]

private lemma upgrade_cube_witness {n : ℕ} {v1 v2 v3 v4 v5 : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i)
    (h : ∃ b ∈ boolCubeOn (Fin n),
      dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧ 0 < dot b v1 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  rcases h with ⟨b, hb_cube, h2, h3, h4, h5⟩
  have hb_ne0 : b ≠ 0 := by
    intro h0; subst h0; apply h2; simp [dot]
  have hb_mem := mem_boolCubeOn.mp hb_cube
  have hnonneg : ∀ i, 0 ≤ b i * v1 i := by
    intro i
    rcases hb_mem i with h0 | h1
    · rw [h0, zero_mul]
    · rw [h1, one_mul]; exact le_of_lt (hv1 i)
  have hex : ∃ i, b i = 1 := by
    by_contra hall; push_neg at hall
    apply hb_ne0; ext i
    rcases hb_mem i with h0 | h1
    · exact h0
    · exact absurd h1 (hall i)
  rcases hex with ⟨i0, hi0⟩
  have hpos : 0 < dot b v1 :=
    Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, by rw [hi0, one_mul]; exact hv1 i0⟩
  refine ⟨b, hb_cube, hb_ne0, hpos, ?_, ?_, ?_, ?_⟩
  · rwa [dot_comm_r5]
  · rwa [dot_comm_r5]
  · rwa [dot_comm_r5]
  · rwa [dot_comm_r5]

private lemma from_boolCube_witness {n : ℕ} {v1 v2 v3 v4 v5 : Fin n → ℝ}
    (h : ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧ 0 < dot b v1 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  rcases h with ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  exact ⟨b, by rwa [← boolCube_eq_boolCubeOn_r5], hne, h1, h2, h3, h4, h5⟩

/-! ### 2. Unconditional Eigenvector-Level Five-Factor Theorem -/

/-- **Unconditional Five-Factor Binary Controllability Theorem (Eigenvector Form):**
Let `A` be the adjacency matrix of a simple graph on `n` vertices with a strictly positive
eigenvector `v1 > 0`, and let `v2, v3, v4, v5` be four nonzero pairwise orthogonal eigenvectors
of `A` orthogonal to `v1` with pairwise distinct eigenvalues `lam2, lam3, lam4, lam5`.
Then there exists a nonzero binary input `b ∈ {0, 1}^n` with `b · v1 > 0` and
`b · v_m ≠ 0` for all `m ∈ {2, 3, 4, 5}`. -/
theorem aguilar_five_factors_eigenvectors_controllable {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hA : IsSimpleAdj A)
    {v1 v2 v3 v4 v5 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hv2_ne : v2 ≠ 0) (hv3_ne : v3 ≠ 0) (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (h12 : dot v2 v1 = 0) (h13 : dot v3 v1 = 0) (h14 : dot v4 v1 = 0) (h15 : dot v5 v1 = 0)
    (h23 : dot v2 v3 = 0) (h24 : dot v2 v4 = 0) (h25 : dot v2 v5 = 0)
    (h34 : dot v3 v4 = 0) (h35 : dot v3 v5 = 0) (h45 : dot v4 v5 = 0)
    {lam2 lam3 lam4 lam5 : ℝ}
    (heig2 : matVec A v2 = lam2 • v2) (heig3 : matVec A v3 = lam3 • v3)
    (heig4 : matVec A v4 = lam4 • v4) (heig5 : matVec A v5 = lam5 • v5)
    (hμ23 : lam2 ≠ lam3) (hμ24 : lam2 ≠ lam4) (hμ25 : lam2 ≠ lam5)
    (hμ34 : lam3 ≠ lam4) (hμ35 : lam3 ≠ lam5) (hμ45 : lam4 ≠ lam5) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧ 0 < dot b v1 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  -- Helper for Regime A (any two twin eigenvectors among v2, v3, v4, v5)
  have hRegimeA : ∀ (a b c d : Fin n → ℝ) (la lb lc ld : ℝ),
      c ≠ 0 → d ≠ 0 →
      dot c v1 = 0 → dot d v1 = 0 →
      dot a b = 0 → dot c a = 0 → dot c b = 0 → dot d a = 0 → dot d b = 0 → dot c d = 0 →
      IsTwinVec a → IsTwinVec b →
      matVec A a = la • a → matVec A b = lb • b → matVec A c = lc • c → matVec A d = ld • d →
      la ≠ lb → la ≠ lc → la ≠ ld → lb ≠ lc → lb ≠ ld →
      ∃ x ∈ boolCubeOn (Fin n), x ≠ 0 ∧ 0 < dot x v1 ∧
        dot x a ≠ 0 ∧ dot x b ≠ 0 ∧ dot x c ≠ 0 ∧ dot x d ≠ 0 := by
    intro a b c d la lb lc ld hc_ne hd_ne hc1 hd1 hab hca hcb hda hdb hcd
      ⟨u1, u2, ca, h12u, hca0, ha_eq⟩ ⟨u3, u4, cb, h34u, hcb0, hb_eq⟩
      hea heb hec hed hlab hlac hlad hlbc hlbd
    exact from_boolCube_witness (double_twin_r5_controllable hA hv1 hc_ne hd_ne hc1 hd1
      hab hca hcb hda hdb hcd h12u h34u hca0 hcb0 ha_eq hb_eq hea heb hec hed hlab hlac hlad hlbc hlbd)
  -- Helper for Regime B (exactly one twin eigenvector and three non-twin eigenvectors)
  have hRegimeB : ∀ (a b c d : Fin n → ℝ),
      b ≠ 0 → c ≠ 0 → d ≠ 0 →
      dot b v1 = 0 → dot c v1 = 0 → dot d v1 = 0 →
      dot b a = 0 → dot c a = 0 → dot d a = 0 →
      dot b c = 0 → dot b d = 0 → dot c d = 0 →
      IsTwinVec a → ¬ IsTwinVec b → ¬ IsTwinVec c → ¬ IsTwinVec d →
      ∃ x ∈ boolCubeOn (Fin n), x ≠ 0 ∧ 0 < dot x v1 ∧
        dot x a ≠ 0 ∧ dot x b ≠ 0 ∧ dot x c ≠ 0 ∧ dot x d ≠ 0 := by
    intro a b c d hb_ne hc_ne hd_ne hb1 hc1 hd1 hba hca hda hbc hbd hcd
      ⟨u1, u2, ca, h12u, hca0, ha_eq⟩ hntb hntc hntd
    exact from_boolCube_witness (single_twin_r5_controllable hv1 hb_ne hc_ne hd_ne hb1 hc1 hd1
      hba hca hda hbc hbd hcd h12u hca0 ha_eq hntb hntc hntd)
  -- Helper for Regime C Family 1 (any two Tier A eigenvectors among four non-twin eigenvectors)
  have hFamily1 : ∀ (a b c d : Fin n → ℝ) (la lb lc ld : ℝ),
      c ≠ 0 → d ≠ 0 →
      dot c v1 = 0 → dot d v1 = 0 →
      ¬ IsTwinVec c → ¬ IsTwinVec d →
      matVec A a = la • a → matVec A b = lb • b → matVec A c = lc • c → matVec A d = ld • d →
      la ≠ lb → lc ≠ la → lc ≠ lb → ld ≠ la → ld ≠ lb →
      IsTierA a → IsTierA b →
      dot a b = 0 → dot a c = 0 → dot b c = 0 → dot a d = 0 → dot b d = 0 →
      ∃ x ∈ boolCubeOn (Fin n), x ≠ 0 ∧ 0 < dot x v1 ∧
        dot x a ≠ 0 ∧ dot x b ≠ 0 ∧ dot x c ≠ 0 ∧ dot x d ≠ 0 := by
    intro a b c d la lb lc ld hc_ne hd_ne hc1 hd1 hntc hntd hea heb hec hed hlab hlca hlcb hlda hldb
      hAa hAb hab hac hbc had hbd
    exact upgrade_cube_witness hv1 (no_twin_family1_controllable hA hv1 hc_ne hd_ne hc1 hd1 hntc hntd
      (fun i => congrFun hea i) (fun i => congrFun heb i) (fun i => congrFun hec i) (fun i => congrFun hed i)
      hlab hlca hlcb hlda hldb hAa hAb hab hac hbc had hbd)
  -- Helper for Regime C Star (one anchor in A/B/C with three remaining in B/C/D or C/D)
  have hStar : ∀ (a b c d : Fin n → ℝ),
      dot a b = 0 → dot a c = 0 → dot a d = 0 →
      ((IsTierA a ∧ (IsTierB b ∨ IsTierC b ∨ IsTierD b) ∧
                    (IsTierB c ∨ IsTierC c ∨ IsTierD c) ∧
                    (IsTierB d ∨ IsTierC d ∨ IsTierD d)) ∨
       (IsTierB a ∧ (IsTierB b ∨ IsTierC b ∨ IsTierD b) ∧
                    (IsTierB c ∨ IsTierC c ∨ IsTierD c) ∧
                    (IsTierB d ∨ IsTierC d ∨ IsTierD d)) ∨
       (IsTierC a ∧ (IsTierC b ∨ IsTierD b) ∧
                    (IsTierC c ∨ IsTierD c) ∧
                    (IsTierC d ∨ IsTierD d))) →
      ∃ x ∈ boolCubeOn (Fin n), x ≠ 0 ∧ 0 < dot x v1 ∧
        dot x a ≠ 0 ∧ dot x b ≠ 0 ∧ dot x c ≠ 0 ∧ dot x d ≠ 0 := by
    intro a b c d hab hac had htier
    exact upgrade_cube_witness hv1 (no_twin_star_controllable a b c d hab hac had htier)
  -- Split on twin status of v2, v3, v4, v5
  by_cases ht2 : IsTwinVec v2 <;> by_cases ht3 : IsTwinVec v3 <;>
    by_cases ht4 : IsTwinVec v4 <;> by_cases ht5 : IsTwinVec v5
  -- Regime A: at least 2 twins (11 combinations)
  · exact hRegimeA v2 v3 v4 v5 lam2 lam3 lam4 lam5 hv4_ne hv5_ne h14 h15
      h23 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34)
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35) h45
      ht2 ht3 heig2 heig3 heig4 heig5 hμ23 hμ24 hμ25 hμ34 hμ35
  · exact hRegimeA v2 v3 v4 v5 lam2 lam3 lam4 lam5 hv4_ne hv5_ne h14 h15
      h23 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34)
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35) h45
      ht2 ht3 heig2 heig3 heig4 heig5 hμ23 hμ24 hμ25 hμ34 hμ35
  · exact hRegimeA v2 v3 v4 v5 lam2 lam3 lam4 lam5 hv4_ne hv5_ne h14 h15
      h23 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34)
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35) h45
      ht2 ht3 heig2 heig3 heig4 heig5 hμ23 hμ24 hμ25 hμ34 hμ35
  · exact hRegimeA v2 v3 v4 v5 lam2 lam3 lam4 lam5 hv4_ne hv5_ne h14 h15
      h23 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34)
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35) h45
      ht2 ht3 heig2 heig3 heig4 heig5 hμ23 hμ24 hμ25 hμ34 hμ35
  · rcases hRegimeA v2 v4 v3 v5 lam2 lam4 lam3 lam5 hv3_ne hv5_ne h13 h15
      h24 (dot_comm_r5 v2 v3 ▸ h23) h34
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v4 v5 ▸ h45) h35
      ht2 ht4 heig2 heig4 heig3 heig5 hμ24 hμ23 hμ25 hμ34.symm hμ45 with
      ⟨b, hb, hne, h1, h2, h4, h3, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  · rcases hRegimeA v2 v4 v3 v5 lam2 lam4 lam3 lam5 hv3_ne hv5_ne h13 h15
      h24 (dot_comm_r5 v2 v3 ▸ h23) h34
      (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v4 v5 ▸ h45) h35
      ht2 ht4 heig2 heig4 heig3 heig5 hμ24 hμ23 hμ25 hμ34.symm hμ45 with
      ⟨b, hb, hne, h1, h2, h4, h3, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  · rcases hRegimeA v2 v5 v3 v4 lam2 lam5 lam3 lam4 hv3_ne hv4_ne h13 h14
      h25 (dot_comm_r5 v2 v3 ▸ h23) h35
      (dot_comm_r5 v2 v4 ▸ h24) h45 h34
      ht2 ht5 heig2 heig5 heig3 heig4 hμ25 hμ23 hμ24 hμ35.symm hμ45.symm with
      ⟨b, hb, hne, h1, h2, h5, h3, h4⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime B: only v2 is twin
  · exact hRegimeB v2 v3 v4 v5 hv3_ne hv4_ne hv5_ne h13 h14 h15
      (dot_comm_r5 v2 v3 ▸ h23) (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v2 v5 ▸ h25)
      h34 h35 h45 ht2 ht3 ht4 ht5
  -- Regime A: v3, v4 (and possibly v5) are twin
  · rcases hRegimeA v3 v4 v2 v5 lam3 lam4 lam2 lam5 hv2_ne hv5_ne h12 h15
      h34 h23 h24 (dot_comm_r5 v3 v5 ▸ h35) (dot_comm_r5 v4 v5 ▸ h45) h25
      ht3 ht4 heig3 heig4 heig2 heig5 hμ34 hμ23.symm hμ35 hμ24.symm hμ45 with
      ⟨b, hb, hne, h1, h3, h4, h2, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  · rcases hRegimeA v3 v4 v2 v5 lam3 lam4 lam2 lam5 hv2_ne hv5_ne h12 h15
      h34 h23 h24 (dot_comm_r5 v3 v5 ▸ h35) (dot_comm_r5 v4 v5 ▸ h45) h25
      ht3 ht4 heig3 heig4 heig2 heig5 hμ34 hμ23.symm hμ35 hμ24.symm hμ45 with
      ⟨b, hb, hne, h1, h3, h4, h2, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime A: v3, v5 are twin
  · rcases hRegimeA v3 v5 v2 v4 lam3 lam5 lam2 lam4 hv2_ne hv4_ne h12 h14
      h35 h23 h25 (dot_comm_r5 v3 v4 ▸ h34) h45 h24
      ht3 ht5 heig3 heig5 heig2 heig4 hμ35 hμ23.symm hμ34 hμ25.symm hμ45.symm with
      ⟨b, hb, hne, h1, h3, h5, h2, h4⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime B: only v3 is twin
  · rcases hRegimeB v3 v2 v4 v5 hv2_ne hv4_ne hv5_ne h12 h14 h15
      h23 (dot_comm_r5 v3 v4 ▸ h34) (dot_comm_r5 v3 v5 ▸ h35)
      h24 h25 h45 ht3 ht2 ht4 ht5 with ⟨b, hb, hne, h1, h3, h2, h4, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime A: v4, v5 are twin
  · rcases hRegimeA v4 v5 v2 v3 lam4 lam5 lam2 lam3 hv2_ne hv3_ne h12 h13
      h45 h24 h25 h34 h35 h23
      ht4 ht5 heig4 heig5 heig2 heig3 hμ45 hμ24.symm hμ34.symm hμ25.symm hμ35.symm with
      ⟨b, hb, hne, h1, h4, h5, h2, h3⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime B: only v4 is twin
  · rcases hRegimeB v4 v2 v3 v5 hv2_ne hv3_ne hv5_ne h12 h13 h15
      h24 h34 (dot_comm_r5 v4 v5 ▸ h45)
      h23 h25 h35 ht4 ht2 ht3 ht5 with ⟨b, hb, hne, h1, h4, h2, h3, h5⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime B: only v5 is twin
  · rcases hRegimeB v5 v2 v3 v4 hv2_ne hv3_ne hv4_ne h12 h13 h14
      h25 h35 h45 h23 h24 h34 ht5 ht2 ht3 ht4 with ⟨b, hb, hne, h1, h5, h2, h3, h4⟩
    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  -- Regime C: zero twins (all 35 tier combinations)
  · have hc2 := no_twin_tier_classification hv1 hv2_ne h12 ht2
    have hc3 := no_twin_tier_classification hv1 hv3_ne h13 ht3
    have hc4 := no_twin_tier_classification hv1 hv4_ne h14 ht4
    have hc5 := no_twin_tier_classification hv1 hv5_ne h15 ht5
    -- First dispatch all pairs of Tier A eigenvectors via Family 1 (covers all 10 (A,A,*,*) tuples)
    by_cases hA2 : IsTierA v2
    · by_cases hA3 : IsTierA v3
      · exact hFamily1 v2 v3 v4 v5 lam2 lam3 lam4 lam5 hv4_ne hv5_ne h14 h15 ht4 ht5
          heig2 heig3 heig4 heig5 hμ23 hμ24.symm hμ34.symm hμ25.symm hμ35.symm
          hA2 hA3 h23 h24 h34 h25 h35
      · by_cases hA4 : IsTierA v4
        · rcases hFamily1 v2 v4 v3 v5 lam2 lam4 lam3 lam5 hv3_ne hv5_ne h13 h15 ht3 ht5
            heig2 heig4 heig3 heig5 hμ24 hμ23.symm hμ34 hμ25.symm hμ45.symm
            hA2 hA4 h24 h23 (dot_comm_r5 v3 v4 ▸ h34) h25 h45 with ⟨b, hb, hne, h1, h2, h4, h3, h5⟩
          exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
        · by_cases hA5 : IsTierA v5
          · rcases hFamily1 v2 v5 v3 v4 lam2 lam5 lam3 lam4 hv3_ne hv4_ne h13 h14 ht3 ht4
              heig2 heig5 heig3 heig4 hμ25 hμ23.symm hμ35 hμ24.symm hμ45
              hA2 hA5 h25 h23 (dot_comm_r5 v3 v5 ▸ h35) h24 (dot_comm_r5 v4 v5 ▸ h45) with
              ⟨b, hb, hne, h1, h2, h5, h3, h4⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
          · -- Only v2 is Tier A; v3, v4, v5 ∈ B ∨ C ∨ D
            exact hStar v2 v3 v4 v5 h23 h24 h25
              (Or.inl ⟨hA2, hc3.resolve_left hA3, hc4.resolve_left hA4, hc5.resolve_left hA5⟩)
    · by_cases hA3 : IsTierA v3
      · by_cases hA4 : IsTierA v4
        · rcases hFamily1 v3 v4 v2 v5 lam3 lam4 lam2 lam5 hv2_ne hv5_ne h12 h15 ht2 ht5
            heig3 heig4 heig2 heig5 hμ34 hμ23 hμ24 hμ35.symm hμ45.symm
            hA3 hA4 h34 (dot_comm_r5 v2 v3 ▸ h23) (dot_comm_r5 v2 v4 ▸ h24) h35 h45 with
            ⟨b, hb, hne, h1, h3, h4, h2, h5⟩
          exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
        · by_cases hA5 : IsTierA v5
          · rcases hFamily1 v3 v5 v2 v4 lam3 lam5 lam2 lam4 hv2_ne hv4_ne h12 h14 ht2 ht4
              heig3 heig5 heig2 heig4 hμ35 hμ23 hμ25 hμ34.symm hμ45
              hA3 hA5 h35 (dot_comm_r5 v2 v3 ▸ h23) (dot_comm_r5 v2 v5 ▸ h25) h34 (dot_comm_r5 v4 v5 ▸ h45) with
              ⟨b, hb, hne, h1, h3, h5, h2, h4⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
          · rcases hStar v3 v2 v4 v5 (dot_comm_r5 v2 v3 ▸ h23) h34 h35
              (Or.inl ⟨hA3, hc2.resolve_left hA2, hc4.resolve_left hA4, hc5.resolve_left hA5⟩) with
              ⟨b, hb, hne, h1, h3, h2, h4, h5⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
      · by_cases hA4 : IsTierA v4
        · by_cases hA5 : IsTierA v5
          · rcases hFamily1 v4 v5 v2 v3 lam4 lam5 lam2 lam3 hv2_ne hv3_ne h12 h13 ht2 ht3
              heig4 heig5 heig2 heig3 hμ45 hμ24 hμ25 hμ34 hμ35
              hA4 hA5 h45 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v2 v5 ▸ h25)
              (dot_comm_r5 v3 v4 ▸ h34) (dot_comm_r5 v3 v5 ▸ h35) with ⟨b, hb, hne, h1, h4, h5, h2, h3⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
          · rcases hStar v4 v2 v3 v5 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34) h45
              (Or.inl ⟨hA4, hc2.resolve_left hA2, hc3.resolve_left hA3, hc5.resolve_left hA5⟩) with
              ⟨b, hb, hne, h1, h4, h2, h3, h5⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
        · by_cases hA5 : IsTierA v5
          · rcases hStar v5 v2 v3 v4 (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35) (dot_comm_r5 v4 v5 ▸ h45)
              (Or.inl ⟨hA5, hc2.resolve_left hA2, hc3.resolve_left hA3, hc4.resolve_left hA4⟩) with
              ⟨b, hb, hne, h1, h5, h2, h3, h4⟩
            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
          · -- Zero Tier A eigenvectors: all four are in B ∨ C ∨ D
            have hb2 := hc2.resolve_left hA2
            have hb3 := hc3.resolve_left hA3
            have hb4 := hc4.resolve_left hA4
            have hb5 := hc5.resolve_left hA5
            by_cases hB2 : IsTierB v2
            · exact hStar v2 v3 v4 v5 h23 h24 h25 (Or.inr (Or.inl ⟨hB2, hb3, hb4, hb5⟩))
            · by_cases hB3 : IsTierB v3
              · rcases hStar v3 v2 v4 v5 (dot_comm_r5 v2 v3 ▸ h23) h34 h35
                  (Or.inr (Or.inl ⟨hB3, hb2, hb4, hb5⟩)) with ⟨b, hb, hne, h1, h3, h2, h4, h5⟩
                exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
              · by_cases hB4 : IsTierB v4
                · rcases hStar v4 v2 v3 v5 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34) h45
                    (Or.inr (Or.inl ⟨hB4, hb2, hb3, hb5⟩)) with ⟨b, hb, hne, h1, h4, h2, h3, h5⟩
                  exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
                · by_cases hB5 : IsTierB v5
                  · rcases hStar v5 v2 v3 v4 (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35)
                      (dot_comm_r5 v4 v5 ▸ h45) (Or.inr (Or.inl ⟨hB5, hb2, hb3, hb4⟩)) with
                      ⟨b, hb, hne, h1, h5, h2, h3, h4⟩
                    exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
                  · -- Zero Tier A or B: all four are in C ∨ D
                    have hcd2 := hb2.resolve_left hB2
                    have hcd3 := hb3.resolve_left hB3
                    have hcd4 := hb4.resolve_left hB4
                    have hcd5 := hb5.resolve_left hB5
                    by_cases hC2 : IsTierC v2
                    · exact hStar v2 v3 v4 v5 h23 h24 h25 (Or.inr (Or.inr ⟨hC2, hcd3, hcd4, hcd5⟩))
                    · by_cases hC3 : IsTierC v3
                      · rcases hStar v3 v2 v4 v5 (dot_comm_r5 v2 v3 ▸ h23) h34 h35
                          (Or.inr (Or.inr ⟨hC3, hcd2, hcd4, hcd5⟩)) with ⟨b, hb, hne, h1, h3, h2, h4, h5⟩
                        exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
                      · by_cases hC4 : IsTierC v4
                        · rcases hStar v4 v2 v3 v5 (dot_comm_r5 v2 v4 ▸ h24) (dot_comm_r5 v3 v4 ▸ h34) h45
                            (Or.inr (Or.inr ⟨hC4, hcd2, hcd3, hcd5⟩)) with ⟨b, hb, hne, h1, h4, h2, h3, h5⟩
                          exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
                        · by_cases hC5 : IsTierC v5
                          · rcases hStar v5 v2 v3 v4 (dot_comm_r5 v2 v5 ▸ h25) (dot_comm_r5 v3 v5 ▸ h35)
                              (dot_comm_r5 v4 v5 ▸ h45) (Or.inr (Or.inr ⟨hC5, hcd2, hcd3, hcd4⟩)) with
                              ⟨b, hb, hne, h1, h5, h2, h3, h4⟩
                            exact ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
                          · -- All four are Tier D: (D, D, D, D)
                            exact from_boolCube_witness (no_twin_all_tierD_controllable hv1
                              (hcd2.resolve_left hC2) (hcd3.resolve_left hC3)
                              (hcd4.resolve_left hC4) (hcd5.resolve_left hC5))

/-! ### 3. Main Subspace-Level Five-Factor Binary Controllability Theorem -/

/-- **Unconditional Five-Factor Binary Controllability Theorem (Aguilar Conjecture for `r ≤ 5`):**
Let `A` be the adjacency matrix of a simple graph on `n` vertices, `v1 > 0` a strictly positive
eigenvector (the Perron eigenvector of a connected graph), and `W2, W3, W4, W5 ⊆ ℝ^n` four
nonzero `A`-invariant real subspaces that are pairwise orthogonal, orthogonal to `v1`, and
pairwise spectrally disjoint (as arises from the remaining four irreducible rational factors of
the characteristic polynomial of `A`).

Then there exists a nonzero binary input `b ∈ {0, 1}^n` with `b · v1 > 0` and non-orthogonal
projection onto each of `W2, W3, W4, W5`. -/
theorem aguilar_five_factors_controllable {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (W2 W3 W4 W5 : Submodule ℝ (Fin n → ℝ))
    (hW2_ne : ∃ w2 ∈ W2, w2 ≠ 0)
    (hW3_ne : ∃ w3 ∈ W3, w3 ≠ 0)
    (hW4_ne : ∃ w4 ∈ W4, w4 ≠ 0)
    (hW5_ne : ∃ w5 ∈ W5, w5 ≠ 0)
    (hinv2 : ∀ w ∈ W2, matVec A w ∈ W2)
    (hinv3 : ∀ w ∈ W3, matVec A w ∈ W3)
    (hinv4 : ∀ w ∈ W4, matVec A w ∈ W4)
    (hinv5 : ∀ w ∈ W5, matVec A w ∈ W5)
    (h12 : ∀ w ∈ W2, dot w v1 = 0)
    (h13 : ∀ w ∈ W3, dot w v1 = 0)
    (h14 : ∀ w ∈ W4, dot w v1 = 0)
    (h15 : ∀ w ∈ W5, dot w v1 = 0)
    (h23 : ∀ w2 ∈ W2, ∀ w3 ∈ W3, dot w2 w3 = 0)
    (h24 : ∀ w2 ∈ W2, ∀ w4 ∈ W4, dot w2 w4 = 0)
    (h25 : ∀ w2 ∈ W2, ∀ w5 ∈ W5, dot w2 w5 = 0)
    (h34 : ∀ w3 ∈ W3, ∀ w4 ∈ W4, dot w3 w4 = 0)
    (h35 : ∀ w3 ∈ W3, ∀ w5 ∈ W5, dot w3 w5 = 0)
    (h45 : ∀ w4 ∈ W4, ∀ w5 ∈ W5, dot w4 w5 = 0)
    (hspec23 : ∀ lam : ℝ, ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 = lam • w2 →
        ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 ≠ lam • w3)
    (hspec24 : ∀ lam : ℝ, ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 = lam • w2 →
        ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 ≠ lam • w4)
    (hspec25 : ∀ lam : ℝ, ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 = lam • w2 →
        ∀ w5 ∈ W5, w5 ≠ 0 → matVec A w5 ≠ lam • w5)
    (hspec34 : ∀ lam : ℝ, ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 = lam • w3 →
        ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 ≠ lam • w4)
    (hspec35 : ∀ lam : ℝ, ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 = lam • w3 →
        ∀ w5 ∈ W5, w5 ≠ 0 → matVec A w5 ≠ lam • w5)
    (hspec45 : ∀ lam : ℝ, ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 = lam • w4 →
        ∀ w5 ∈ W5, w5 ≠ 0 → matVec A w5 ≠ lam • w5) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧
      0 < dot b v1 ∧
      (∃ w2 ∈ W2, dot b w2 ≠ 0) ∧
      (∃ w3 ∈ W3, dot b w3 ≠ 0) ∧
      (∃ w4 ∈ W4, dot b w4 ≠ 0) ∧
      (∃ w5 ∈ W5, dot b w5 ≠ 0) := by
  rcases exists_eigenvector_of_symm_invariant_r5 hA.symm W2 hW2_ne hinv2 with
    ⟨v2, hv2W, hv2_ne, lam2, hv2_eig⟩
  rcases exists_eigenvector_of_symm_invariant_r5 hA.symm W3 hW3_ne hinv3 with
    ⟨v3, hv3W, hv3_ne, lam3, hv3_eig⟩
  rcases exists_eigenvector_of_symm_invariant_r5 hA.symm W4 hW4_ne hinv4 with
    ⟨v4, hv4W, hv4_ne, lam4, hv4_eig⟩
  rcases exists_eigenvector_of_symm_invariant_r5 hA.symm W5 hW5_ne hinv5 with
    ⟨v5, hv5W, hv5_ne, lam5, hv5_eig⟩
  have hμ23 : lam2 ≠ lam3 := fun h => hspec23 lam2 v2 hv2W hv2_ne hv2_eig v3 hv3W hv3_ne (h ▸ hv3_eig)
  have hμ24 : lam2 ≠ lam4 := fun h => hspec24 lam2 v2 hv2W hv2_ne hv2_eig v4 hv4W hv4_ne (h ▸ hv4_eig)
  have hμ25 : lam2 ≠ lam5 := fun h => hspec25 lam2 v2 hv2W hv2_ne hv2_eig v5 hv5W hv5_ne (h ▸ hv5_eig)
  have hμ34 : lam3 ≠ lam4 := fun h => hspec34 lam3 v3 hv3W hv3_ne hv3_eig v4 hv4W hv4_ne (h ▸ hv4_eig)
  have hμ35 : lam3 ≠ lam5 := fun h => hspec35 lam3 v3 hv3W hv3_ne hv3_eig v5 hv5W hv5_ne (h ▸ hv5_eig)
  have hμ45 : lam4 ≠ lam5 := fun h => hspec45 lam4 v4 hv4W hv4_ne hv4_eig v5 hv5W hv5_ne (h ▸ hv5_eig)
  rcases aguilar_five_factors_eigenvectors_controllable hA hv1
      hv2_ne hv3_ne hv4_ne hv5_ne
      (h12 v2 hv2W) (h13 v3 hv3W) (h14 v4 hv4W) (h15 v5 hv5W)
      (h23 v2 hv2W v3 hv3W) (h24 v2 hv2W v4 hv4W) (h25 v2 hv2W v5 hv5W)
      (h34 v3 hv3W v4 hv4W) (h35 v3 hv3W v5 hv5W) (h45 v4 hv4W v5 hv5W)
      hv2_eig hv3_eig hv4_eig hv5_eig
      hμ23 hμ24 hμ25 hμ34 hμ35 hμ45 with
    ⟨b, hb, hne, h1, h2, h3, h4, h5⟩
  exact ⟨b, hb, hne, h1, ⟨v2, hv2W, h2⟩, ⟨v3, hv3W, h3⟩, ⟨v4, hv4W, h4⟩, ⟨v5, hv5W, h5⟩⟩

end AguilarBinaryControllability
