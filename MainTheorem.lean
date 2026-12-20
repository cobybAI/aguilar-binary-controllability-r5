import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Aguilar.SubspaceCube
import Aguilar.HyperplaneCover
import Aguilar.LittlewoodOffordOverlap

open Finset BigOperators

namespace AguilarBinaryControllability

/-!
# Aguilar's Binary Controllability Theorem for ≤ 4 Irreducible Rational Factors

This module assembles the principal theorem from the verified auxiliary modules:
- `Aguilar.SubspaceCube` (Batch 1): Subspace-cube bound, Galois–Kraft obstruction, and the `r ≤ 3` theorem.
- `Aguilar.HyperplaneCover` (Batch 2): Bilinear classification of two-affine-hyperplane covers,
  graph-theoretic impossibility of twin-balance eigenvectors, and the twin-pair slice contradiction.
- `Aguilar.LittlewoodOffordOverlap` (Batch 3): Sperner/LYM Littlewood–Offord classification,
  orthogonal overlap lower bound (`≥ 1/8`), and the twin-free three-hyperplane non-covering theorem.

It also formally certifies:
1. `exists_eigenvector_of_symm_invariant`: Every nonzero `A`-invariant subspace of a real symmetric
   matrix `A` contains a nonzero real eigenvector of `A`.
2. `aguilar_three_factors_controllable`: Complete unconditional theorem for `r ≤ 3`.
3. `aguilar_four_factors_controllable` (**Principal Theorem**): Complete unconditional theorem for `r ≤ 4`.
4. `linear_algebraic_barrier_all_n`: Formal proof that for all `n ≥ 5`, pure linear algebra
   (orthogonality + Perron–Frobenius positivity + at most 2 twin pairs) cannot rule out a 4-hyperplane
   cover of `{0, 1}^n` (`r = 5`), proving that any extension to `r ≥ 5` must use additional
   graph-theoretic / spectral structure.
-/

/-! ### Real Spectral Theorem on Invariant Subspaces -/

/-- Every nonzero `A`-invariant subspace `W ⊆ (Fin n → ℝ)` of a real symmetric matrix `A`
contains a nonzero real eigenvector of `A`. -/
theorem exists_eigenvector_of_symm_invariant {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hSymm : ∀ i j, A i j = A j i)
    (W : Submodule ℝ (Fin n → ℝ))
    (hW_ne : ∃ w ∈ W, w ≠ 0)
    (hinv : ∀ w ∈ W, matVec A w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ lam : ℝ, matVec A v = lam • v := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  -- Map W into EuclideanSpace ℝ (Fin n)
  let WE : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W.map e.toLinearMap
  -- Linear operator T_A on EuclideanSpace
  have he_apply : ∀ (v : Fin n → ℝ) (i : Fin n), e v i = v i := fun _ _ => rfl
  have hes_apply : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n), e.symm x i = x i := fun _ _ => rfl
  -- Linear operator T_A on EuclideanSpace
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
  -- TA maps WE into WE
  have hTA_inv : ∀ x ∈ WE, TA x ∈ WE := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨w, hw, rfl⟩
    refine Submodule.mem_map.mpr ⟨matVec A w, hinv w hw, ?_⟩
    ext i; rfl
  -- Restrict TA to WE
  let T : WE →ₗ[ℝ] WE := TA.restrict hTA_inv
  -- Show T is symmetric on WE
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
  -- WE has positive finrank
  have hWE_pos : 0 < Module.finrank ℝ WE := by
    rcases hW_ne with ⟨w, hw, hw0⟩
    have hx_ne : (⟨e w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩ : WE) ≠ 0 := by
      intro h0
      apply hw0
      have h1 : e w = 0 := congrArg Subtype.val h0
      exact e.injective (by simpa using h1)
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨e w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩⟩, 0, hx_ne⟩⟩
  -- Apply the spectral theorem to T on WE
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

/-! ### Helper: `boolCube n` and `boolCubeOn (Fin n)` agree -/

lemma boolCube_eq_boolCubeOn (n : ℕ) : boolCube n = boolCubeOn (Fin n) := by
  ext b; simp [boolCube, boolCubeOn, Fintype.mem_piFinset]

private lemma dot_comm_local {ι : Type*} [Fintype ι] (u v : ι → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

/-! ### Complete Theorem for `r ≤ 3` Irreducible Factors -/

/-- **Aguilar's Binary Controllability Theorem for `r ≤ 3` Factors:**
For any `n ≥ 2`, strictly positive vector `v1 > 0`, and two nonzero subspaces `W2, W3 ⊆ ℝ^n`,
there exists a nonzero binary vector `b ∈ {0, 1}^n` with `b · v1 > 0`, `b ∉ W2⊥`, and `b ∉ W3⊥`.
(In fact, for any `v2 ∈ W2 \ {0}` and `v3 ∈ W3 \ {0}`, there exists `b ∈ {0, 1}^n \ {0}`
with `b · v2 ≠ 0` and `b · v3 ≠ 0`.) -/
theorem aguilar_three_factors_controllable {n : ℕ} (hn : 1 ≤ n)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (W2 W3 : Submodule ℝ (Fin n → ℝ))
    (hW2_ne : ∃ w2 ∈ W2, w2 ≠ 0) (hW3_ne : ∃ w3 ∈ W3, w3 ≠ 0) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧
      0 < dot b v1 ∧
      (∃ w2 ∈ W2, dot b w2 ≠ 0) ∧
      (∃ w3 ∈ W3, dot b w3 ≠ 0) := by
  rcases hW2_ne with ⟨v2, hv2W, hv2_ne⟩
  rcases hW3_ne with ⟨v3, hv3W, hv3_ne⟩
  -- Define the two hyperplanes U2 = v2⊥ and U3 = v3⊥
  let f2 : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun b => dot b v2
      map_add' := fun x y => by simp [dot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  let f3 : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun b => dot b v3
      map_add' := fun x y => by simp [dot, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  have hf2_ne : f2 ≠ 0 := by
    intro h0
    apply hv2_ne; ext i
    have := LinearMap.congr_fun h0 (stdBasis i)
    simpa [f2, dot, stdBasis] using this
  have hf3_ne : f3 ≠ 0 := by
    intro h0
    apply hv3_ne; ext i
    have := LinearMap.congr_fun h0 (stdBasis i)
    simpa [f3, dot, stdBasis] using this
  have hker_dim : ∀ (f : (Fin n → ℝ) →ₗ[ℝ] ℝ), f ≠ 0 →
      Module.finrank ℝ (LinearMap.ker f) ≤ n - 1 := by
    intro f hf
    have hrank := LinearMap.finrank_range_add_finrank_ker f
    have htot : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    have hr_pos : 1 ≤ Module.finrank ℝ (LinearMap.range f) := by
      have hne : ∃ x, f x ≠ 0 := by
        by_contra hall; push_neg at hall; apply hf; exact LinearMap.ext hall
      rcases hne with ⟨x, hx⟩
      have hpos : 0 < Module.finrank ℝ (LinearMap.range f) :=
        Module.finrank_pos_iff.mpr ⟨⟨⟨f x, ⟨x, rfl⟩⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
      omega
    omega
  have h2_le := hker_dim f2 hf2_ne
  have h3_le := hker_dim f3 hf3_ne
  rcases no_binary_cover_two_proper_subspaces hn (LinearMap.ker f2) (LinearMap.ker f3) h2_le h3_le with
    ⟨b, hb_cube, hb_ne0, hnot2, hnot3⟩
  rw [boolCube_eq_boolCubeOn] at hb_cube
  have hbv1 : 0 < dot b v1 := by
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
    have hpos_i0 : 0 < b i0 * v1 i0 := by rw [hi0, one_mul]; exact hv1 i0
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, hpos_i0⟩
  exact ⟨b, hb_cube, hb_ne0, hbv1, ⟨v2, hv2W, hnot2⟩, ⟨v3, hv3W, hnot3⟩⟩

/-! ### PRINCIPAL THEOREM: Unconditional Binary Controllability for `r ≤ 4` Factors -/

/-- **PRINCIPAL THEOREM (Aguilar Binary Controllability for `r ≤ 4` Irreducible Rational Factors):**
Let `A` be the adjacency matrix of a simple undirected graph on `n` vertices, let `v1 > 0` be a
strictly positive vector (the Perron–Frobenius eigenvector of a connected graph), and let
`W2, W3, W4 ⊆ ℝ^n` be three nonzero `A`-invariant subspaces that are pairwise orthogonal,
orthogonal to `v1`, and have pairwise disjoint real spectra (no common eigenvalue between distinct
blocks, as holds for distinct irreducible rational factors of the characteristic polynomial of `A`).

Then there exists a nonzero binary vector `b ∈ {0, 1}^n` that is not orthogonal to any of
`span{v1}, W2, W3, W4` (with `b · v1 > 0` and `∃ w_m ∈ W_m, b · w_m ≠ 0` for `m = 2, 3, 4`). -/
theorem aguilar_four_factors_controllable {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (W2 W3 W4 : Submodule ℝ (Fin n → ℝ))
    (hW2_ne : ∃ w2 ∈ W2, w2 ≠ 0)
    (hW3_ne : ∃ w3 ∈ W3, w3 ≠ 0)
    (hW4_ne : ∃ w4 ∈ W4, w4 ≠ 0)
    (hinv2 : ∀ w ∈ W2, matVec A w ∈ W2)
    (hinv3 : ∀ w ∈ W3, matVec A w ∈ W3)
    (hinv4 : ∀ w ∈ W4, matVec A w ∈ W4)
    (h12 : ∀ w ∈ W2, dot w v1 = 0)
    (h13 : ∀ w ∈ W3, dot w v1 = 0)
    (h14 : ∀ w ∈ W4, dot w v1 = 0)
    (h23 : ∀ w2 ∈ W2, ∀ w3 ∈ W3, dot w2 w3 = 0)
    (h24 : ∀ w2 ∈ W2, ∀ w4 ∈ W4, dot w2 w4 = 0)
    (h34 : ∀ w3 ∈ W3, ∀ w4 ∈ W4, dot w3 w4 = 0)
    (hspec23 : ∀ lam : ℝ, ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 = lam • w2 →
        ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 ≠ lam • w3)
    (hspec24 : ∀ lam : ℝ, ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 = lam • w2 →
        ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 ≠ lam • w4)
    (hspec34 : ∀ lam : ℝ, ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 = lam • w3 →
        ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 ≠ lam • w4) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧
      0 < dot b v1 ∧
      (∃ w2 ∈ W2, dot b w2 ≠ 0) ∧
      (∃ w3 ∈ W3, dot b w3 ≠ 0) ∧
      (∃ w4 ∈ W4, dot b w4 ≠ 0) := by
  -- Helper: any nonzero b ∈ {0,1}^n automatically has b · v1 > 0
  have hpos_v1 : ∀ b ∈ boolCubeOn (Fin n), b ≠ 0 → 0 < dot b v1 := by
    intro b hb_cube hb_ne0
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
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨i0, Finset.mem_univ i0, by rw [hi0, one_mul]; exact hv1 i0⟩
  -- Step 1: Extract a nonzero real eigenvector v_m ∈ W_m for each m ∈ {2, 3, 4}
  rcases exists_eigenvector_of_symm_invariant hA.symm W2 hW2_ne hinv2 with ⟨v2, hv2W, hv2_ne, lam2, hv2_eig⟩
  rcases exists_eigenvector_of_symm_invariant hA.symm W3 hW3_ne hinv3 with ⟨v3, hv3W, hv3_ne, lam3, hv3_eig⟩
  rcases exists_eigenvector_of_symm_invariant hA.symm W4 hW4_ne hinv4 with ⟨v4, hv4W, hv4_ne, lam4, hv4_eig⟩
  -- Helper for twin-pair eigenvector case: given a twin-pair eigenvector in Va and the other two blocks Vb, Vc
  have htwin_case :
      ∀ (Va Vb Vc : Submodule ℝ (Fin n → ℝ)),
        (∃ wb ∈ Vb, wb ≠ 0) → (∃ wc ∈ Vc, wc ≠ 0) →
        (∀ w ∈ Vb, matVec A w ∈ Vb) → (∀ w ∈ Vc, matVec A w ∈ Vc) →
        (∀ w ∈ Vb, dot w v1 = 0) → (∀ w ∈ Vc, dot w v1 = 0) →
        (∀ wa ∈ Va, ∀ wb ∈ Vb, dot wa wb = 0) →
        (∀ wa ∈ Va, ∀ wc ∈ Vc, dot wa wc = 0) →
        (∀ lam : ℝ, ∀ wa ∈ Va, wa ≠ 0 → matVec A wa = lam • wa →
            ∀ wb ∈ Vb, wb ≠ 0 → matVec A wb ≠ lam • wb) →
        (∀ lam : ℝ, ∀ wa ∈ Va, wa ≠ 0 → matVec A wa = lam • wa →
            ∀ wc ∈ Vc, wc ≠ 0 → matVec A wc ≠ lam • wc) →
        ∀ va ∈ Va, va ≠ 0 → (∃ lam : ℝ, matVec A va = lam • va) → IsTwinVecLO va →
        ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧
          (∃ wa ∈ Va, dot b wa ≠ 0) ∧ (∃ wb ∈ Vb, dot b wb ≠ 0) ∧ (∃ wc ∈ Vc, dot b wc ≠ 0) := by
    intro Va Vb Vc hVb_ne hVc_ne hinvb hinvc h1b h1c hab hac hsab hsac va hvaW hva_ne ⟨lama, hva_eig⟩ htw
    rcases htw with ⟨u1, u2, hu, c, hc, rfl⟩
    -- Unscale va = c • (e_{u1} - e_{u2}) to get e_{u1} - e_{u2} as an eigenvector with eigenvalue lama
    have heig_tw : matVec A (stdBasis u1 - stdBasis u2) = lama • (stdBasis u1 - stdBasis u2) := by
      have hsmul : matVec A (c • (stdBasis u1 - stdBasis u2)) = c • matVec A (stdBasis u1 - stdBasis u2) := by
        ext i; simp only [matVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsmul] at hva_eig
      ext i
      have hi := congrFun hva_eig i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hmul : c * matVec A (stdBasis u1 - stdBasis u2) i = c * (lama * (stdBasis u1 - stdBasis u2) i) := by
        linarith
      exact mul_left_cancel₀ hc hmul
    have hbtw : ∀ w ∈ Vb, w u1 = w u2 := by
      intro w hw
      have hd := hab (c • (stdBasis u1 - stdBasis u2)) hvaW w hw
      have hcalc : dot (c • (stdBasis u1 - stdBasis u2)) w = c * (w u1 - w u2) := by
        simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        have : ∀ i : Fin n, c * ((if i = u1 then (1 : ℝ) else 0) - (if i = u2 then 1 else 0)) * w i =
            c * ((if i = u1 then w i else 0) - (if i = u2 then w i else 0)) := by
          intro i; split_ifs <;> ring
        simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [hcalc] at hd
      have hsub0 : w u1 - w u2 = 0 := (mul_eq_zero.mp hd).resolve_left hc
      linarith
    have hctw : ∀ w ∈ Vc, w u1 = w u2 := by
      intro w hw
      have hd := hac (c • (stdBasis u1 - stdBasis u2)) hvaW w hw
      have hcalc : dot (c • (stdBasis u1 - stdBasis u2)) w = c * (w u1 - w u2) := by
        simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        have : ∀ i : Fin n, c * ((if i = u1 then (1 : ℝ) else 0) - (if i = u2 then 1 else 0)) * w i =
            c * ((if i = u1 then w i else 0) - (if i = u2 then w i else 0)) := by
          intro i; split_ifs <;> ring
        simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [hcalc] at hd
      have hsub0 : w u1 - w u2 = 0 := (mul_eq_zero.mp hd).resolve_left hc
      linarith
    have hno_b : ∀ w ∈ Vb, w ≠ 0 → matVec A w ≠ lama • w :=
      hsab lama (c • (stdBasis u1 - stdBasis u2)) hvaW hva_ne hva_eig
    have hno_c : ∀ w ∈ Vc, w ≠ 0 → matVec A w ≠ lama • w :=
      hsac lama (c • (stdBasis u1 - stdBasis u2)) hvaW hva_ne hva_eig
    by_contra hnone
    push_neg at hnone
    have hcov : ∀ b ∈ boolCubeOn (Fin n), b ≠ 0 →
        dot b (stdBasis u1 - stdBasis u2) = 0 ∨ (∀ w ∈ Vb, dot b w = 0) ∨ (∀ w ∈ Vc, dot b w = 0) := by
      intro b hb_cube hb_ne0
      by_cases hbu : b u1 = b u2
      · left
        have hcalc : dot b (stdBasis u1 - stdBasis u2) = b u1 - b u2 := by
          simp only [dot, Pi.sub_apply, stdBasis, mul_sub, mul_ite, mul_one, mul_zero,
            Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [hcalc, hbu, sub_self]
      · right
        have hba : ∃ wa ∈ Va, dot b wa ≠ 0 := by
          refine ⟨c • (stdBasis u1 - stdBasis u2), hvaW, ?_⟩
          have hcalc : dot b (c • (stdBasis u1 - stdBasis u2)) = c * (b u1 - b u2) := by
            simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
            have : ∀ i : Fin n, b i * (c * ((if i = u1 then (1 : ℝ) else 0) - (if i = u2 then 1 else 0))) =
                c * ((if i = u1 then b i else 0) - (if i = u2 then b i else 0)) := by
              intro i; split_ifs <;> ring
            simp_rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, if_true]
          rw [hcalc]
          exact mul_ne_zero hc (sub_ne_zero.mpr hbu)
        by_cases hbb : ∃ wb ∈ Vb, dot b wb ≠ 0
        · right; exact hnone b hb_cube hb_ne0 hba hbb
        · left; push_neg at hbb; exact hbb
    exact twin_slice_r_le_4_contradiction hA hv1 hu heig_tw Vb Vc hVb_ne hVc_ne
      hinvb hinvc h1b h1c hbtw hctw hno_b hno_c hcov
  -- Step 2: Case split on whether any of v2, v3, v4 is a twin-pair vector
  by_cases htw2 : IsTwinVecLO v2
  · rcases htwin_case W2 W3 W4 hW3_ne hW4_ne hinv3 hinv4 h13 h14 h23 h24 hspec23 hspec24
        v2 hv2W hv2_ne ⟨lam2, hv2_eig⟩ htw2 with ⟨b, hb, hb0, hw2, hw3, hw4⟩
    exact ⟨b, hb, hb0, hpos_v1 b hb hb0, hw2, hw3, hw4⟩
  · by_cases htw3 : IsTwinVecLO v3
    · have h32 : ∀ w3 ∈ W3, ∀ w2 ∈ W2, dot w3 w2 = 0 := fun w3 hw3 w2 hw2 => by
        rw [dot_comm_local]; exact h23 w2 hw2 w3 hw3
      have hspec32 : ∀ lam : ℝ, ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 = lam • w3 →
          ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 ≠ lam • w2 := fun lam w3 hw3 h30 h3e w2 hw2 h20 h2e =>
        hspec23 lam w2 hw2 h20 h2e w3 hw3 h30 h3e
      rcases htwin_case W3 W2 W4 hW2_ne hW4_ne hinv2 hinv4 h12 h14 h32 h34 hspec32 hspec34
          v3 hv3W hv3_ne ⟨lam3, hv3_eig⟩ htw3 with ⟨b, hb, hb0, hw3, hw2, hw4⟩
      exact ⟨b, hb, hb0, hpos_v1 b hb hb0, hw2, hw3, hw4⟩
    · by_cases htw4 : IsTwinVecLO v4
      · have h42 : ∀ w4 ∈ W4, ∀ w2 ∈ W2, dot w4 w2 = 0 := fun w4 hw4 w2 hw2 => by
          rw [dot_comm_local]; exact h24 w2 hw2 w4 hw4
        have h43 : ∀ w4 ∈ W4, ∀ w3 ∈ W3, dot w4 w3 = 0 := fun w4 hw4 w3 hw3 => by
          rw [dot_comm_local]; exact h34 w3 hw3 w4 hw4
        have hspec42 : ∀ lam : ℝ, ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 = lam • w4 →
            ∀ w2 ∈ W2, w2 ≠ 0 → matVec A w2 ≠ lam • w2 := fun lam w4 hw4 h40 h4e w2 hw2 h20 h2e =>
          hspec24 lam w2 hw2 h20 h2e w4 hw4 h40 h4e
        have hspec43 : ∀ lam : ℝ, ∀ w4 ∈ W4, w4 ≠ 0 → matVec A w4 = lam • w4 →
            ∀ w3 ∈ W3, w3 ≠ 0 → matVec A w3 ≠ lam • w3 := fun lam w4 hw4 h40 h4e w3 hw3 h30 h3e =>
          hspec34 lam w3 hw3 h30 h3e w4 hw4 h40 h4e
        rcases htwin_case W4 W2 W3 hW2_ne hW3_ne hinv2 hinv3 h12 h13 h42 h43 hspec42 hspec43
            v4 hv4W hv4_ne ⟨lam4, hv4_eig⟩ htw4 with ⟨b, hb, hb0, hw4, hw2, hw3⟩
        exact ⟨b, hb, hb0, hpos_v1 b hb hb0, hw2, hw3, hw4⟩
      · -- Twin-free branch: invoke Batch 3's Littlewood–Offord + overlap non-covering theorem!
        rcases no_twin_three_hyperplane_uncovered hv1 hv2_ne hv3_ne hv4_ne
            (h12 v2 hv2W) (h13 v3 hv3W) (h14 v4 hv4W)
            (h23 v2 hv2W v3 hv3W) (h24 v2 hv2W v4 hv4W) (h34 v3 hv3W v4 hv4W)
            htw2 htw3 htw4 with ⟨b, hb, hb0, hne2, hne3, hne4⟩
        exact ⟨b, hb, hb0, hpos_v1 b hb hb0,
          ⟨v2, hv2W, hne2⟩, ⟨v3, hv3W, hne3⟩, ⟨v4, hv4W, hne4⟩⟩

/-! ### Linear-Algebraic Barrier for `r = 5` (All `n ≥ 5`) -/

/-- Explicit 5-vector orthogonal family on `ℝ^n` (`n ≥ 5`):
- `v1 = (3, 3, 7, 7, 8, 1, ..., 1) > 0` (Perron–Frobenius positive)
- `v2 = (1, -1, 0, ..., 0)` (twin pair 1)
- `v3 = (0, 0, 1, -1, 0, ..., 0)` (twin pair 2)
- `v4 = (1, 1, -1, -1, 1, 0, ..., 0)` (support 5)
- `v5 = (-3, -3, -1, -1, 4, 0, ..., 0)` (support 5)
Together `{v2, v3, v4, v5}` cover 100% of `{0, 1}^n` while having only 2 twin pairs! -/
def barrierV1 (n : ℕ) : Fin n → ℝ := fun i =>
  if i.1 = 0 then 3 else if i.1 = 1 then 3 else if i.1 = 2 then 7
  else if i.1 = 3 then 7 else if i.1 = 4 then 8 else 1

def barrierV2 (n : ℕ) : Fin n → ℝ := fun i =>
  if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0

def barrierV3 (n : ℕ) : Fin n → ℝ := fun i =>
  if i.1 = 2 then 1 else if i.1 = 3 then -1 else 0

def barrierV4 (n : ℕ) : Fin n → ℝ := fun i =>
  if i.1 = 0 then 1 else if i.1 = 1 then 1 else if i.1 = 2 then -1
  else if i.1 = 3 then -1 else if i.1 = 4 then 1 else 0

def barrierV5 (n : ℕ) : Fin n → ℝ := fun i =>
  if i.1 = 0 then -3 else if i.1 = 1 then -3 else if i.1 = 2 then -1
  else if i.1 = 3 then -1 else if i.1 = 4 then 4 else 0

private lemma sum_first5 {n : ℕ} (hn : 5 ≤ n) (f : Fin n → ℝ)
    (hzero : ∀ i : Fin n, 5 ≤ i.1 → f i = 0) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, by omega⟩ := by
  let S : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩}
  have hsub : ∑ i : Fin n, f i = ∑ i ∈ S, f i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    apply hzero i
    by_contra hlt
    push_neg at hlt
    apply hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsub]
  simp only [S]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_insert (by simp [Fin.ext_iff]),
      Finset.sum_pair (by simp [Fin.ext_iff])]
  ring

/-- **Linear-Algebraic Barrier Theorem (All `n ≥ 5`):**
For every `n ≥ 5`, there exist 5 nonzero pairwise orthogonal vectors `v1, v2, v3, v4, v5 ∈ ℝ^n`
with `v1 > 0` and only two support-2 vectors (`v2, v3`), such that `v2⊥ ∪ v3⊥ ∪ v4⊥ ∪ v5⊥`
covers the entire binary cube `{0, 1}^n`. -/
theorem linear_algebraic_barrier_all_n {n : ℕ} (hn : 5 ≤ n) :
    (∀ i : Fin n, 0 < barrierV1 n i) ∧
    barrierV2 n ≠ 0 ∧ barrierV3 n ≠ 0 ∧ barrierV4 n ≠ 0 ∧ barrierV5 n ≠ 0 ∧
    dot (barrierV1 n) (barrierV2 n) = 0 ∧
    dot (barrierV1 n) (barrierV3 n) = 0 ∧
    dot (barrierV1 n) (barrierV4 n) = 0 ∧
    dot (barrierV1 n) (barrierV5 n) = 0 ∧
    dot (barrierV2 n) (barrierV3 n) = 0 ∧
    dot (barrierV2 n) (barrierV4 n) = 0 ∧
    dot (barrierV2 n) (barrierV5 n) = 0 ∧
    dot (barrierV3 n) (barrierV4 n) = 0 ∧
    dot (barrierV3 n) (barrierV5 n) = 0 ∧
    dot (barrierV4 n) (barrierV5 n) = 0 ∧
    (∀ b ∈ boolCubeOn (Fin n),
      dot b (barrierV2 n) = 0 ∨ dot b (barrierV3 n) = 0 ∨
      dot b (barrierV4 n) = 0 ∨ dot b (barrierV5 n) = 0) := by
  have hpos : ∀ i : Fin n, 0 < barrierV1 n i := by
    intro i; simp only [barrierV1]; split_ifs <;> norm_num
  have hne2 : barrierV2 n ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [barrierV2] at this
  have hne3 : barrierV3 n ≠ 0 := fun h => by
    have := congrFun h ⟨2, by omega⟩; simp [barrierV3] at this
  have hne4 : barrierV4 n ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [barrierV4] at this
  have hne5 : barrierV5 n ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [barrierV5] at this
  have hdot12 : dot (barrierV1 n) (barrierV2 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV2]; split_ifs <;> first | omega | simp)]
    simp [barrierV1, barrierV2]
  have hdot13 : dot (barrierV1 n) (barrierV3 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV3]; split_ifs <;> first | omega | simp)]
    simp [barrierV1, barrierV3]
  have hdot14 : dot (barrierV1 n) (barrierV4 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV4]; split_ifs <;> first | omega | simp)]
    simp [barrierV1, barrierV4]; norm_num
  have hdot15 : dot (barrierV1 n) (barrierV5 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV5]; split_ifs <;> first | omega | simp)]
    simp [barrierV1, barrierV5]; norm_num
  have hdot23 : dot (barrierV2 n) (barrierV3 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV3]; split_ifs <;> first | omega | simp)]
    simp [barrierV2, barrierV3]
  have hdot24 : dot (barrierV2 n) (barrierV4 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV4]; split_ifs <;> first | omega | simp)]
    simp [barrierV2, barrierV4]
  have hdot25 : dot (barrierV2 n) (barrierV5 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV5]; split_ifs <;> first | omega | simp)]
    simp [barrierV2, barrierV5]
  have hdot34 : dot (barrierV3 n) (barrierV4 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV4]; split_ifs <;> first | omega | simp)]
    simp [barrierV3, barrierV4]
  have hdot35 : dot (barrierV3 n) (barrierV5 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV5]; split_ifs <;> first | omega | simp)]
    simp [barrierV3, barrierV5]
  have hdot45 : dot (barrierV4 n) (barrierV5 n) = 0 := by
    unfold dot
    rw [sum_first5 hn _ (fun i hi => by simp only [barrierV5]; split_ifs <;> first | omega | simp)]
    simp [barrierV4, barrierV5]; norm_num
  have hcov : ∀ b ∈ boolCubeOn (Fin n),
      dot b (barrierV2 n) = 0 ∨ dot b (barrierV3 n) = 0 ∨
      dot b (barrierV4 n) = 0 ∨ dot b (barrierV5 n) = 0 := by
    intro b hb
    have hbm := mem_boolCubeOn.mp hb
    have hb0 := hbm ⟨0, by omega⟩
    have hb1 := hbm ⟨1, by omega⟩
    have hb2 := hbm ⟨2, by omega⟩
    have hb3 := hbm ⟨3, by omega⟩
    have hb4 := hbm ⟨4, by omega⟩
    have hd2 : dot b (barrierV2 n) = b ⟨0, by omega⟩ - b ⟨1, by omega⟩ := by
      unfold dot
      rw [sum_first5 hn _ (fun i hi => by simp only [barrierV2]; split_ifs <;> first | omega | simp)]
      simp [barrierV2]; ring
    have hd3 : dot b (barrierV3 n) = b ⟨2, by omega⟩ - b ⟨3, by omega⟩ := by
      unfold dot
      rw [sum_first5 hn _ (fun i hi => by simp only [barrierV3]; split_ifs <;> first | omega | simp)]
      simp [barrierV3]; ring
    have hd4 : dot b (barrierV4 n) =
        b ⟨0, by omega⟩ + b ⟨1, by omega⟩ - b ⟨2, by omega⟩ - b ⟨3, by omega⟩ + b ⟨4, by omega⟩ := by
      unfold dot
      rw [sum_first5 hn _ (fun i hi => by simp only [barrierV4]; split_ifs <;> first | omega | simp)]
      simp [barrierV4]; ring
    have hd5 : dot b (barrierV5 n) =
        -3 * b ⟨0, by omega⟩ - 3 * b ⟨1, by omega⟩ - b ⟨2, by omega⟩ - b ⟨3, by omega⟩ + 4 * b ⟨4, by omega⟩ := by
      unfold dot
      rw [sum_first5 hn _ (fun i hi => by simp only [barrierV5]; split_ifs <;> first | omega | simp)]
      simp [barrierV5]; ring
    rw [hd2, hd3, hd4, hd5]
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
      rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
      rcases hb4 with h4 | h4 <;>
      simp [h0, h1, h2, h3, h4] <;> try norm_num
  exact ⟨hpos, hne2, hne3, hne4, hne5,
    hdot12, hdot13, hdot14, hdot15, hdot23, hdot24, hdot25, hdot34, hdot35, hdot45, hcov⟩

/-! ### Explicit Axiom Audit: Auxiliary Lemmas vs. Principal Theorem -/

-- Auxiliary Lemmas (Batches 1–3 + Spectral Helper):
#print axioms card_subspace_inter_bool_le
#print axioms galois_kraft_obstruction
#print axioms no_binary_cover_two_proper_subspaces
#print axioms two_affine_hyperplane_classification
#print axioms no_twin_balance_eigenvector
#print axioms no_support3_mixed_nonzero_eig
#print axioms twin_slice_r_le_4_contradiction
#print axioms littlewood_offord_classification
#print axioms orthogonal_overlap_ge_one_eighth
#print axioms no_twin_three_hyperplane_uncovered
#print axioms exists_eigenvector_of_symm_invariant

-- Principal Theorems & Barrier Theorem (Batch 4):
#print axioms aguilar_three_factors_controllable
#print axioms aguilar_four_factors_controllable
#print axioms linear_algebraic_barrier_all_n

end AguilarBinaryControllability
