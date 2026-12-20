import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Batch 2: Two-Affine-Hyperplane Cover Classification and Twin-Pair Slice Reduction

Proves:
- `two_affine_hyperplane_bilinear`: Bilinear orthogonality identity `a i * b j + a j * b i = 0`
  for any two affine hyperplanes covering `{0, 1}^ι`.
- `two_affine_hyperplane_support_eq`: Nonzero covering normals have identical supports.
- `two_affine_hyperplane_support_le_two`: Their common support has cardinality at most `2`.
- `two_affine_hyperplane_classification`: Complete classification of all two-affine-hyperplane
  covers of `{0, 1}^ι` (support 1 and support 2 exact forms).
- `no_twin_balance_eigenvector`: In any simple graph adjacency matrix `A`, if `e_{u1} - e_{u2}`,
  `e_i - e_j`, and `e_i + e_j - e_{u1} - e_{u2}` (with `u1, u2, i, j` pairwise distinct) are
  eigenvectors of `A` with eigenvalues `lam2, lam3, lam4`, then `lam2 = lam3`.
- `no_support3_mixed_nonzero_eig`: Any adjacency eigenvector proportional to `e_i + e_j - e_k`
  (`i, j, k` pairwise distinct) has eigenvalue `0`.
- `twin_slice_r_le_4_contradiction`: Complete twin-pair slice reduction for arbitrary
  dimensions `d_3, d_4 ≥ 1`, eliminating all twin-pair cases for `r ≤ 4`.
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-- Standard inner product on `ι → ℝ`. -/
def dot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i : ι, u i * v i

/-- Boolean cube `{0, 1}^ι` for any finite index type `ι`. -/
noncomputable def boolCubeOn (ι : Type*) [Fintype ι] : Finset (ι → ℝ) :=
  Fintype.piFinset (fun _ : ι => ({(0 : ℝ), 1} : Finset ℝ))

lemma mem_boolCubeOn {ι : Type*} [Fintype ι] {y : ι → ℝ} :
    y ∈ boolCubeOn ι ↔ ∀ i : ι, y i = 0 ∨ y i = 1 := by
  simp [boolCubeOn, Fintype.mem_piFinset]

/-- Standard basis vector `e_i` on `ι → ℝ`. -/
def stdBasis {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ :=
  fun k => if k = i then 1 else 0

lemma dot_stdBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    dot a (stdBasis i) = a i := by
  simp [dot, stdBasis]

lemma dot_zero_right {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    dot a 0 = 0 := by
  simp [dot]

lemma dot_add_right {ι : Type*} [Fintype ι] (a x y : ι → ℝ) :
    dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma zero_mem_boolCubeOn {ι : Type*} [Fintype ι] : (0 : ι → ℝ) ∈ boolCubeOn ι := by
  rw [mem_boolCubeOn]; intro _; left; rfl

lemma stdBasis_mem_boolCubeOn {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    stdBasis i ∈ boolCubeOn ι := by
  rw [mem_boolCubeOn]; intro k; by_cases h : k = i <;> simp [stdBasis, h]

lemma stdBasis_add_mem_boolCubeOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) :
    stdBasis i + stdBasis j ∈ boolCubeOn ι := by
  rw [mem_boolCubeOn]
  intro k
  by_cases hki : k = i
  · subst hki; right; simp [stdBasis, hij]
  · by_cases hkj : k = j
    · subst hkj; right; simp [stdBasis, hij.symm]
    · left; simp [stdBasis, hki, hkj]

/-- Support of a vector `a : ι → ℝ`. -/
noncomputable def vecSupp {ι : Type*} [Fintype ι] (a : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun i => a i ≠ 0)

lemma mem_vecSupp {ι : Type*} [Fintype ι] {a : ι → ℝ} {i : ι} :
    i ∈ vecSupp a ↔ a i ≠ 0 := by
  simp [vecSupp]

/-- **Bilinear Identity for 2-Affine-Hyperplane Covers:**
If `{y ∈ {0, 1}^ι : a·y = α}` and `{y ∈ {0, 1}^ι : b·y = β}` cover `{0, 1}^ι`,
then `a i * b j + a j * b i = 0` for all `i ≠ j`. -/
theorem two_affine_hyperplane_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (α β : ℝ)
    (hcov : ∀ y ∈ boolCubeOn ι, dot a y = α ∨ dot b y = β) :
    ∀ i j : ι, i ≠ j → a i * b j + a j * b i = 0 := by
  intro i j hij
  have hprod : ∀ y ∈ boolCubeOn ι, (dot a y - α) * (dot b y - β) = 0 := by
    intro y hy
    rcases hcov y hy with h1 | h2
    · rw [h1, sub_self, zero_mul]
    · rw [h2, sub_self, mul_zero]
  have h0 := hprod 0 zero_mem_boolCubeOn
  have hi := hprod (stdBasis i) (stdBasis_mem_boolCubeOn i)
  have hj := hprod (stdBasis j) (stdBasis_mem_boolCubeOn j)
  have hij_mem := hprod (stdBasis i + stdBasis j) (stdBasis_add_mem_boolCubeOn hij)
  rw [dot_zero_right, dot_zero_right] at h0
  rw [dot_stdBasis, dot_stdBasis] at hi hj
  rw [dot_add_right, dot_add_right, dot_stdBasis, dot_stdBasis, dot_stdBasis, dot_stdBasis] at hij_mem
  linarith

/-- Nonzero normals satisfying the bilinear identity have identical supports. -/
theorem two_affine_hyperplane_support_eq {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbil : ∀ i j : ι, i ≠ j → a i * b j + a j * b i = 0) :
    vecSupp a = vecSupp b := by
  ext i
  simp only [mem_vecSupp]
  constructor
  · intro hai hbi
    apply hb
    ext j
    by_cases hji : j = i
    · subst hji; exact hbi
    · have h := hbil i j (Ne.symm hji)
      rw [hbi, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hai
  · intro hbi hai
    apply ha
    ext j
    by_cases hji : j = i
    · subst hji; exact hai
    · have h := hbil i j (Ne.symm hji)
      rw [hai, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hbi

/-- Nonzero normals satisfying the bilinear identity have support size at most `2`. -/
theorem two_affine_hyperplane_support_le_two {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hbil : ∀ i j : ι, i ≠ j → a i * b j + a j * b i = 0) :
    (vecSupp a).card ≤ 2 := by
  have hseq := two_affine_hyperplane_support_eq a b ha hb hbil
  by_contra hgt
  push_neg at hgt
  have h3 : 2 < (vecSupp a).card := hgt
  rcases Finset.two_lt_card.mp h3 with ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩
  have hai : a i ≠ 0 := (mem_vecSupp.mp hi)
  have haj : a j ≠ 0 := (mem_vecSupp.mp hj)
  have hak : a k ≠ 0 := (mem_vecSupp.mp hk)
  have hbi : b i ≠ 0 := (mem_vecSupp.mp (hseq ▸ hi))
  have hbj : b j ≠ 0 := (mem_vecSupp.mp (hseq ▸ hj))
  have hbk : b k ≠ 0 := (mem_vecSupp.mp (hseq ▸ hk))
  have h1 : a i * b j = -(a j * b i) := by linarith [hbil i j hij]
  have h2 : a j * b k = -(a k * b j) := by linarith [hbil j k hjk]
  have h3' : a k * b i = -(a i * b k) := by linarith [hbil k i hik.symm]
  have hprod : (a i * a j * a k) * (b i * b j * b k) =
      -((a i * a j * a k) * (b i * b j * b k)) := by
    calc (a i * a j * a k) * (b i * b j * b k)
        = (a i * b j) * (a j * b k) * (a k * b i) := by ring
      _ = (-(a j * b i)) * (-(a k * b j)) * (-(a i * b k)) := by rw [h1, h2, h3']
      _ = -((a i * a j * a k) * (b i * b j * b k)) := by ring
  have hzero : (a i * a j * a k) * (b i * b j * b k) = 0 := by linarith
  have hne : (a i * a j * a k) * (b i * b j * b k) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (mul_ne_zero hai haj) hak
    · exact mul_ne_zero (mul_ne_zero hbi hbj) hbk
  exact hne hzero

/-- **Complete Classification of 2-Affine-Hyperplane Covers of `{0, 1}^ι`:**
If `a ≠ 0`, `b ≠ 0`, and `{a·y = α} ∪ {b·y = β}` covers `{0, 1}^ι`, then either:
1. Both supports are the same singleton `{k}`, with `α = 0 ∨ β = 0`; or
2. Both supports are the same pair `{i, j}` (`i ≠ j`), and (up to swapping `(a, α)` and `(b, β)`)
   `α = 0`, `a i + a j = 0`, and `b i = b j = β`. -/
theorem two_affine_hyperplane_classification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (α β : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcov : ∀ y ∈ boolCubeOn ι, dot a y = α ∨ dot b y = β) :
    (∃ k : ι, vecSupp a = {k} ∧ vecSupp b = {k} ∧ (α = 0 ∨ β = 0)) ∨
    (∃ i j : ι, i ≠ j ∧ vecSupp a = {i, j} ∧ vecSupp b = {i, j} ∧
      ((α = 0 ∧ a i + a j = 0 ∧ b i = β ∧ b j = β) ∨
       (β = 0 ∧ b i + b j = 0 ∧ a i = α ∧ a j = α))) := by
  have hbil := two_affine_hyperplane_bilinear a b α β hcov
  have hseq := two_affine_hyperplane_support_eq a b ha hb hbil
  have hle2 := two_affine_hyperplane_support_le_two a b ha hb hbil
  have hne_supp : (vecSupp a).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply ha
    ext k
    have hk : k ∉ vecSupp a := by simp [hemp]
    simpa [mem_vecSupp] using hk
  have hpos : 1 ≤ (vecSupp a).card := Finset.card_pos.mpr hne_supp
  have h0 : α = 0 ∨ β = 0 := by
    have := hcov 0 zero_mem_boolCubeOn
    simpa [dot_zero_right, eq_comm] using this
  have hcases : (vecSupp a).card = 1 ∨ (vecSupp a).card = 2 := by omega
  rcases hcases with hcard1 | hcard2
  · left
    rcases Finset.card_eq_one.mp hcard1 with ⟨k, hk⟩
    exact ⟨k, hk, hseq ▸ hk, h0⟩
  · right
    rcases Finset.card_eq_two.mp hcard2 with ⟨i, j, hij, hij_eq⟩
    refine ⟨i, j, hij, hij_eq, hseq ▸ hij_eq, ?_⟩
    have hai : a i ≠ 0 := mem_vecSupp.mp (by rw [hij_eq]; simp)
    have haj : a j ≠ 0 := mem_vecSupp.mp (by rw [hij_eq]; simp)
    have hbi : b i ≠ 0 := mem_vecSupp.mp (by rw [← hseq, hij_eq]; simp)
    have hbj : b j ≠ 0 := mem_vecSupp.mp (by rw [← hseq, hij_eq]; simp)
    rcases h0 with hα0 | hβ0
    · left
      have hbi_eq : b i = β := by
        have := hcov (stdBasis i) (stdBasis_mem_boolCubeOn i)
        rw [dot_stdBasis, dot_stdBasis, hα0] at this
        exact this.resolve_left hai
      have hbj_eq : b j = β := by
        have := hcov (stdBasis j) (stdBasis_mem_boolCubeOn j)
        rw [dot_stdBasis, dot_stdBasis, hα0] at this
        exact this.resolve_left haj
      have hsum : a i + a j = 0 := by
        have h := hbil i j hij
        rw [hbi_eq, hbj_eq] at h
        have hβne : β ≠ 0 := hbi_eq ▸ hbi
        have : (a i + a j) * β = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hβne
      exact ⟨hα0, hsum, hbi_eq, hbj_eq⟩
    · right
      have hai_eq : a i = α := by
        have := hcov (stdBasis i) (stdBasis_mem_boolCubeOn i)
        rw [dot_stdBasis, dot_stdBasis, hβ0] at this
        exact this.resolve_right hbi
      have haj_eq : a j = α := by
        have := hcov (stdBasis j) (stdBasis_mem_boolCubeOn j)
        rw [dot_stdBasis, dot_stdBasis, hβ0] at this
        exact this.resolve_right hbj
      have hsum : b i + b j = 0 := by
        have h := hbil i j hij
        rw [hai_eq, haj_eq] at h
        have hαne : α ≠ 0 := hai_eq ▸ hai
        have : α * (b i + b j) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hαne
      exact ⟨hβ0, hsum, hai_eq, haj_eq⟩

/-! ### Simple Graph Adjacency Matrix Obstructions -/

/-- Matrix-vector multiplication `(A v)_i = ∑_j A i j * v j`. -/
def matVec {n : ℕ} (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

/-- Predicate for a simple undirected graph adjacency matrix on `Fin n`. -/
structure IsSimpleAdj {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  zero_diag : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1

lemma matVec_stdBasis_sub {n : ℕ} (A : Fin n → Fin n → ℝ) (a b : Fin n) (x : Fin n) :
    matVec A (stdBasis a - stdBasis b) x = A x a - A x b := by
  simp [matVec, stdBasis, mul_sub, Finset.sum_sub_distrib]

lemma matVec_balance {n : ℕ} (A : Fin n → Fin n → ℝ) (i j u1 u2 x : Fin n) :
    matVec A (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2) x =
      A x i + A x j - A x u1 - A x u2 := by
  simp only [matVec, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, stdBasis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Twin-Balance Eigenvector Obstruction:**
In any simple graph adjacency matrix `A`, if `e_{u1} - e_{u2}`, `e_i - e_j`, and
`e_i + e_j - e_{u1} - e_{u2}` (with `u1, u2, i, j` pairwise distinct) are eigenvectors of `A`
with eigenvalues `lam2, lam3, lam4`, then necessarily `lam2 = lam3` (impossible for distinct eigenspaces). -/
theorem no_twin_balance_eigenvector {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {u1 u2 i j : Fin n}
    (hu : u1 ≠ u2) (hij : i ≠ j) (hiu1 : i ≠ u1) (hiu2 : i ≠ u2)
    (hju1 : j ≠ u1) (_hju2 : j ≠ u2)
    {lam2 lam3 lam4 : ℝ}
    (hv2 : matVec A (stdBasis u1 - stdBasis u2) = lam2 • (stdBasis u1 - stdBasis u2))
    (hw3 : matVec A (stdBasis i - stdBasis j) = lam3 • (stdBasis i - stdBasis j))
    (hw4 : matVec A (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2) =
           lam4 • (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2)) :
    lam2 = lam3 := by
  have h2_u1 := congrFun hv2 u1
  have h2_i := congrFun hv2 i
  have h3_i := congrFun hw3 i
  have h3_u1 := congrFun hw3 u1
  have h4_i := congrFun hw4 i
  have h4_u1 := congrFun hw4 u1
  rw [matVec_stdBasis_sub] at h2_u1 h2_i h3_i h3_u1
  rw [matVec_balance] at h4_i h4_u1
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
    if_true, hu, hij, hiu1, hiu2, hiu1.symm, hju1.symm, if_false] at h2_u1 h2_i h3_i h3_u1 h4_i h4_u1
  rw [hA.zero_diag u1] at h2_u1 h4_u1
  rw [hA.zero_diag i] at h3_i h4_i
  have hsym_iu1 : A u1 i = A i u1 := hA.symm u1 i
  linarith

/-- **Support-3 Mixed Eigenvector Eigenvalue Forcing:**
In any simple graph adjacency matrix `A`, if `e_i + e_j - e_k` (`i, j, k` pairwise distinct)
is an eigenvector with eigenvalue `λ`, then `lam = 0`. -/
theorem no_support3_mixed_nonzero_eig {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {lam : ℝ}
    (hv : matVec A (stdBasis i + stdBasis j - stdBasis k) =
          lam • (stdBasis i + stdBasis j - stdBasis k)) :
    lam = 0 := by
  have hcalc : ∀ x, matVec A (stdBasis i + stdBasis j - stdBasis k) x =
      A x i + A x j - A x k := by
    intro x
    simp only [matVec, Pi.sub_apply, Pi.add_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, stdBasis, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hi := congrFun hv i
  have hj := congrFun hv j
  have hk := congrFun hv k
  rw [hcalc] at hi hj hk
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
    if_true, hij, hij.symm, hik, hik.symm, hjk, hjk.symm, if_false] at hi hj hk
  rw [hA.zero_diag i] at hi
  rw [hA.zero_diag j] at hj
  rw [hA.zero_diag k] at hk
  have hs1 : A j i = A i j := hA.symm j i
  have hs2 : A k i = A i k := hA.symm k i
  have hs3 : A k j = A j k := hA.symm k j
  have hbin1 : 0 ≤ A i j := by rcases hA.binary i j with h | h <;> linarith
  have hbin2 : 0 ≤ A i k := by rcases hA.binary i k with h | h <;> linarith
  linarith

/-! ### Complete Twin-Pair Slice Reduction (Arbitrary `d_3, d_4 ≥ 1`) -/

/-- Embed `{0, 1}^{n-2}` (indexed by `ι = {k : Fin n // k ≠ u1 ∧ k ≠ u2}`) into the twin slice
`{b ∈ {0, 1}^n : b u1 = 1, b u2 = 0}`. -/
def twinSliceEmbed {n : ℕ} {u1 u2 : Fin n} (y : {k : Fin n // k ≠ u1 ∧ k ≠ u2} → ℝ) :
    Fin n → ℝ :=
  fun k =>
    if h1 : k = u1 then 1
    else if h2 : k = u2 then 0
    else y ⟨k, h1, h2⟩

lemma twinSliceEmbed_mem_boolCube {n : ℕ} {u1 u2 : Fin n}
    {y : {k : Fin n // k ≠ u1 ∧ k ≠ u2} → ℝ}
    (hy : y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2}) :
    twinSliceEmbed (u1 := u1) (u2 := u2) y ∈ boolCubeOn (Fin n) := by
  rw [mem_boolCubeOn] at hy ⊢
  intro k
  by_cases h1 : k = u1
  · right; simp [twinSliceEmbed, h1]
  · by_cases h2 : k = u2
    · subst h2; left; simp [twinSliceEmbed, h1]
    · simpa [twinSliceEmbed, h1, h2] using hy ⟨k, h1, h2⟩

lemma twinSliceEmbed_ne_zero {n : ℕ} {u1 u2 : Fin n}
    (y : {k : Fin n // k ≠ u1 ∧ k ≠ u2} → ℝ) :
    twinSliceEmbed (u1 := u1) (u2 := u2) y ≠ 0 := by
  intro h
  have h1 := congrFun h u1
  simp [twinSliceEmbed] at h1

lemma twinSliceEmbed_dot_twin {n : ℕ} {u1 u2 : Fin n} (hu : u1 ≠ u2)
    (y : {k : Fin n // k ≠ u1 ∧ k ≠ u2} → ℝ) :
    dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) (stdBasis u1 - stdBasis u2) = 1 := by
  have h1 : dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) (stdBasis u1 - stdBasis u2) =
      twinSliceEmbed (u1 := u1) (u2 := u2) y u1 -
      twinSliceEmbed (u1 := u1) (u2 := u2) y u2 := by
    simp [dot, stdBasis, mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  simp [twinSliceEmbed, hu.symm]

lemma dot_twinSliceEmbed {n : ℕ} {u1 u2 : Fin n} (hu : u1 ≠ u2)
    (w : Fin n → ℝ) (y : {k : Fin n // k ≠ u1 ∧ k ≠ u2} → ℝ) :
    dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w =
      w u1 + dot (fun k : {k : Fin n // k ≠ u1 ∧ k ≠ u2} => w k.val) y := by
  unfold dot
  have hsplit :
      ∑ k : Fin n, twinSliceEmbed (u1 := u1) (u2 := u2) y k * w k =
        (twinSliceEmbed (u1 := u1) (u2 := u2) y u1 * w u1) +
        (twinSliceEmbed (u1 := u1) (u2 := u2) y u2 * w u2) +
        ∑ k ∈ (Finset.univ.erase u1).erase u2,
          twinSliceEmbed (u1 := u1) (u2 := u2) y k * w k := by
    have hu1_mem : u1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u1
    have hu2_mem : u2 ∈ (Finset.univ : Finset (Fin n)).erase u1 :=
      Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ u2⟩
    rw [← Finset.add_sum_erase _ _ hu1_mem, ← Finset.add_sum_erase _ _ hu2_mem]
    ring
  rw [hsplit]
  have h1 : twinSliceEmbed (u1 := u1) (u2 := u2) y u1 = 1 := by simp [twinSliceEmbed]
  have h2 : twinSliceEmbed (u1 := u1) (u2 := u2) y u2 = 0 := by simp [twinSliceEmbed, hu.symm]
  rw [h1, h2, one_mul, zero_mul, add_zero]
  congr 1
  symm
  refine Finset.sum_bij (fun (k : {k : Fin n // k ≠ u1 ∧ k ≠ u2}) _ => k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩
  · intro k1 _ k2 _ h; exact Subtype.ext h
  · intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact ⟨⟨k, hk.2.1, hk.1⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    simp [twinSliceEmbed, k.2.1, k.2.2, mul_comm]

/-- Any nonzero vector orthogonal to `v1 > 0` and `e_{u1} - e_{u2}` has nonzero restriction
to `{k : Fin n // k ≠ u1 ∧ k ≠ u2}`. -/
lemma restrict_ne_zero_of_orth_pos {n : ℕ} {u1 u2 : Fin n} (hu : u1 ≠ u2)
    {v1 w : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x) (hw : w ≠ 0)
    (h1 : dot w v1 = 0) (h2 : w u1 = w u2) :
    (fun k : {k : Fin n // k ≠ u1 ∧ k ≠ u2} => w k.val) ≠ 0 := by
  intro hres
  have hzero : ∀ k, k ≠ u1 → k ≠ u2 → w k = 0 := fun k hk1 hk2 =>
    congrFun hres ⟨k, hk1, hk2⟩
  have hdot : dot w v1 = w u1 * (v1 u1 + v1 u2) := by
    unfold dot
    have hu1_mem : u1 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u1
    have hu2_mem : u2 ∈ (Finset.univ : Finset (Fin n)).erase u1 :=
      Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ u2⟩
    rw [← Finset.add_sum_erase _ _ hu1_mem, ← Finset.add_sum_erase _ _ hu2_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase u1).erase u2, w k * v1 k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [hzero k hk.2.1 hk.1, zero_mul]
    rw [hrest, add_zero, h2]
    ring
  rw [hdot] at h1
  have hpos : 0 < v1 u1 + v1 u2 := add_pos (hv1 u1) (hv1 u2)
  have hwu1 : w u1 = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hpos)
  apply hw
  ext k
  by_cases hk1 : k = u1
  · subst hk1; exact hwu1
  · by_cases hk2 : k = u2
    · subst hk2; simp [← h2, hwu1]
    · exact hzero k hk1 hk2

/-- Pairwise structure forced on any two nonzero vectors `(w3, w4)` orthogonal to `v1 > 0`
and `e_{u1} - e_{u2}` whose union of orthogonal hyperplanes covers the twin slice `S_2`. -/
lemma twin_slice_pair_structure {n : ℕ} {u1 u2 : Fin n} (hu : u1 ≠ u2)
    {v1 w3 w4 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (hw3 : w3 ≠ 0) (hw4 : w4 ≠ 0)
    (h3v1 : dot w3 v1 = 0) (h4v1 : dot w4 v1 = 0)
    (h3tw : w3 u1 = w3 u2) (h4tw : w4 u1 = w4 u2)
    (hcov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
      dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3 = 0 ∨
      dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4 = 0) :
    ∃ i j : Fin n, i ≠ j ∧ i ≠ u1 ∧ i ≠ u2 ∧ j ≠ u1 ∧ j ≠ u2 ∧
      ((w3 = w3 i • (stdBasis i - stdBasis j) ∧ w3 i ≠ 0 ∧
        w4 = w4 i • (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2) ∧ w4 i ≠ 0) ∨
       (w4 = w4 i • (stdBasis i - stdBasis j) ∧ w4 i ≠ 0 ∧
        w3 = w3 i • (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2) ∧ w3 i ≠ 0)) := by
  let ι := {k : Fin n // k ≠ u1 ∧ k ≠ u2}
  let a : ι → ℝ := fun k => w3 k.val
  let b : ι → ℝ := fun k => w4 k.val
  have ha : a ≠ 0 := restrict_ne_zero_of_orth_pos hu hv1 hw3 h3v1 h3tw
  have hb : b ≠ 0 := restrict_ne_zero_of_orth_pos hu hv1 hw4 h4v1 h4tw
  have hcov_aff : ∀ y ∈ boolCubeOn ι, dot a y = -w3 u1 ∨ dot b y = -w4 u1 := by
    intro y hy
    rcases hcov y hy with h3 | h4
    · left; rw [dot_twinSliceEmbed hu] at h3; linarith
    · right; rw [dot_twinSliceEmbed hu] at h4; linarith
  have hclass := two_affine_hyperplane_classification a b (-w3 u1) (-w4 u1) ha hb hcov_aff
  rcases hclass with ⟨k, hka, hkb, hαβ⟩ | ⟨i, j, hij, hija, hijb, hbr⟩
  · -- Support-1 case contradicts orthogonality to v1 > 0
    exfalso
    rcases hαβ with hα0 | hβ0
    · have hwu1 : w3 u1 = 0 := by linarith
      have hwu2 : w3 u2 = 0 := h3tw ▸ hwu1
      have hwk : w3 k.val ≠ 0 := by
        have : a k ≠ 0 := mem_vecSupp.mp (by rw [hka]; simp)
        exact this
      have hdot : dot w3 v1 = w3 k.val * v1 k.val := by
        unfold dot
        rw [Finset.sum_eq_single k.val]
        · intro x _ hxk
          by_cases hx1 : x = u1
          · subst hx1; simp [hwu1]
          · by_cases hx2 : x = u2
            · subst hx2; simp [hwu2]
            · have hx_not : (⟨x, hx1, hx2⟩ : ι) ∉ vecSupp a := by
                rw [hka, Finset.mem_singleton]
                intro heq; exact hxk (congrArg Subtype.val heq)
              have hwx0 : w3 x = 0 := by simpa [mem_vecSupp, a] using hx_not
              simp [hwx0]
        · intro hk_abs; exact absurd (Finset.mem_univ _) hk_abs
      rw [hdot] at h3v1
      exact mul_ne_zero hwk (ne_of_gt (hv1 k.val)) h3v1
    · have hwu1 : w4 u1 = 0 := by linarith
      have hwu2 : w4 u2 = 0 := h4tw ▸ hwu1
      have hwk : w4 k.val ≠ 0 := by
        have : b k ≠ 0 := mem_vecSupp.mp (by rw [hkb]; simp)
        exact this
      have hdot : dot w4 v1 = w4 k.val * v1 k.val := by
        unfold dot
        rw [Finset.sum_eq_single k.val]
        · intro x _ hxk
          by_cases hx1 : x = u1
          · subst hx1; simp [hwu1]
          · by_cases hx2 : x = u2
            · subst hx2; simp [hwu2]
            · have hx_not : (⟨x, hx1, hx2⟩ : ι) ∉ vecSupp b := by
                rw [hkb, Finset.mem_singleton]
                intro heq; exact hxk (congrArg Subtype.val heq)
              have hwx0 : w4 x = 0 := by simpa [mem_vecSupp, b] using hx_not
              simp [hwx0]
        · intro hk_abs; exact absurd (Finset.mem_univ _) hk_abs
      rw [hdot] at h4v1
      exact mul_ne_zero hwk (ne_of_gt (hv1 k.val)) h4v1
  · -- Support-2 case: exact form of (w3, w4)
    have hij_val : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    refine ⟨i.val, j.val, hij_val, i.2.1, i.2.2, j.2.1, j.2.2, ?_⟩
    have hw3i : w3 i.val ≠ 0 := by
      have : a i ≠ 0 := mem_vecSupp.mp (by rw [hija]; simp)
      exact this
    have hw4i : w4 i.val ≠ 0 := by
      have : b i ≠ 0 := mem_vecSupp.mp (by rw [hijb]; simp)
      exact this
    have hother3 : ∀ x : Fin n, x ≠ u1 → x ≠ u2 → x ≠ i.val → x ≠ j.val → w3 x = 0 := by
      intro x hx1 hx2 hxi hxj
      have hx_not : (⟨x, hx1, hx2⟩ : ι) ∉ vecSupp a := by
        rw [hija, Finset.mem_insert, Finset.mem_singleton]
        push_neg
        exact ⟨fun h => hxi (congrArg Subtype.val h), fun h => hxj (congrArg Subtype.val h)⟩
      simpa [mem_vecSupp, a] using hx_not
    have hother4 : ∀ x : Fin n, x ≠ u1 → x ≠ u2 → x ≠ i.val → x ≠ j.val → w4 x = 0 := by
      intro x hx1 hx2 hxi hxj
      have hx_not : (⟨x, hx1, hx2⟩ : ι) ∉ vecSupp b := by
        rw [hijb, Finset.mem_insert, Finset.mem_singleton]
        push_neg
        exact ⟨fun h => hxi (congrArg Subtype.val h), fun h => hxj (congrArg Subtype.val h)⟩
      simpa [mem_vecSupp, b] using hx_not
    rcases hbr with ⟨hα0, hasum, hbi, hbj⟩ | ⟨hβ0, hbsum, hai, haj⟩
    · left
      have h3u1 : w3 u1 = 0 := by linarith
      have h3u2 : w3 u2 = 0 := h3tw ▸ h3u1
      have h3j : w3 j.val = -w3 i.val := by
        have : w3 i.val + w3 j.val = 0 := hasum
        linarith
      have h4u1 : w4 u1 = -w4 i.val := by
        have : w4 i.val = -w4 u1 := hbi
        linarith
      have h4u2 : w4 u2 = -w4 i.val := h4tw ▸ h4u1
      have h4j : w4 j.val = w4 i.val := by
        have h1 : w4 i.val = -w4 u1 := hbi
        have h2 : w4 j.val = -w4 u1 := hbj
        linarith
      refine ⟨?_, hw3i, ?_, hw4i⟩
      · ext x
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        by_cases hxi : x = i.val
        · subst hxi; simp [hij_val]
        · by_cases hxj : x = j.val
          · subst hxj; simp [hxi, h3j]
          · by_cases hxu1 : x = u1
            · subst hxu1; simp [hxi, hxj, h3u1]
            · by_cases hxu2 : x = u2
              · subst hxu2; simp [hxi, hxj, h3u2]
              · simp [hxi, hxj, hother3 x hxu1 hxu2 hxi hxj]
      · ext x
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
        by_cases hxi : x = i.val
        · subst hxi; simp [hij_val, i.2.1, i.2.2]
        · by_cases hxj : x = j.val
          · subst hxj; simp [hxi, j.2.1, j.2.2, h4j]
          · by_cases hxu1 : x = u1
            · subst hxu1; simp [hxi, hxj, hu, h4u1]
            · by_cases hxu2 : x = u2
              · subst hxu2; simp [hxi, hxj, hu.symm, h4u2]
              · simp [hxi, hxj, hxu1, hxu2, hother4 x hxu1 hxu2 hxi hxj]
    · right
      have h4u1 : w4 u1 = 0 := by linarith
      have h4u2 : w4 u2 = 0 := h4tw ▸ h4u1
      have h4j : w4 j.val = -w4 i.val := by
        have : w4 i.val + w4 j.val = 0 := hbsum
        linarith
      have h3u1 : w3 u1 = -w3 i.val := by
        have : w3 i.val = -w3 u1 := hai
        linarith
      have h3u2 : w3 u2 = -w3 i.val := h3tw ▸ h3u1
      have h3j : w3 j.val = w3 i.val := by
        have h1 : w3 i.val = -w3 u1 := hai
        have h2 : w3 j.val = -w3 u1 := haj
        linarith
      refine ⟨?_, hw4i, ?_, hw3i⟩
      · ext x
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        by_cases hxi : x = i.val
        · subst hxi; simp [hij_val]
        · by_cases hxj : x = j.val
          · subst hxj; simp [hxi, h4j]
          · by_cases hxu1 : x = u1
            · subst hxu1; simp [hxi, hxj, h4u1]
            · by_cases hxu2 : x = u2
              · subst hxu2; simp [hxi, hxj, h4u2]
              · simp [hxi, hxj, hother4 x hxu1 hxu2 hxi hxj]
      · ext x
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
        by_cases hxi : x = i.val
        · subst hxi; simp [hij_val, i.2.1, i.2.2]
        · by_cases hxj : x = j.val
          · subst hxj; simp [hxi, j.2.1, j.2.2, h3j]
          · by_cases hxu1 : x = u1
            · subst hxu1; simp [hxi, hxj, hu, h3u1]
            · by_cases hxu2 : x = u2
              · subst hxu2; simp [hxi, hxj, hu.symm, h3u2]
              · simp [hxi, hxj, hxu1, hxu2, hother3 x hxu1 hxu2 hxi hxj]

/-- Helper for one branch of `twin_slice_r_le_4_contradiction`: given witnesses
`w3₀ = c3 • (e_i - e_j) ∈ W3` and `w4₀ = c4 • (e_i + e_j - e_{u1} - e_{u2}) ∈ W4`,
forces `W3 = span{e_i - e_j}` and `W4 = span{e_i + e_j - e_{u1} - e_{u2}}`, yielding
a contradiction with `no_twin_balance_eigenvector`. -/
private lemma twin_slice_branch_contradiction {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    {u1 u2 i j : Fin n} (hu : u1 ≠ u2) (hij : i ≠ j)
    (hiu1 : i ≠ u1) (hiu2 : i ≠ u2) (hju1 : j ≠ u1) (hju2 : j ≠ u2)
    {lam2 : ℝ} (hv2 : matVec A (stdBasis u1 - stdBasis u2) = lam2 • (stdBasis u1 - stdBasis u2))
    (W3 W4 : Submodule ℝ (Fin n → ℝ))
    (hinv3 : ∀ w ∈ W3, matVec A w ∈ W3) (hinv4 : ∀ w ∈ W4, matVec A w ∈ W4)
    (h3v1 : ∀ w ∈ W3, dot w v1 = 0) (h4v1 : ∀ w ∈ W4, dot w v1 = 0)
    (h3tw : ∀ w ∈ W3, w u1 = w u2) (h4tw : ∀ w ∈ W4, w u1 = w u2)
    (hno_eig3 : ∀ w ∈ W3, w ≠ 0 → matVec A w ≠ lam2 • w)
    (hcov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
      (∀ w3 ∈ W3, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3 = 0) ∨
      (∀ w4 ∈ W4, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4 = 0))
    {w3₀ w4₀ : Fin n → ℝ} (hw3₀_mem : w3₀ ∈ W3) (hw4₀_mem : w4₀ ∈ W4)
    (hw3₀_eq : w3₀ = w3₀ i • (stdBasis i - stdBasis j)) (hc3 : w3₀ i ≠ 0)
    (hw4₀_eq : w4₀ = w4₀ i • (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2))
    (hc4 : w4₀ i ≠ 0) :
    False := by
  have he3_mem : stdBasis i - stdBasis j ∈ W3 := by
    have h : (w3₀ i)⁻¹ • w3₀ ∈ W3 := W3.smul_mem _ hw3₀_mem
    have heq : (w3₀ i)⁻¹ • w3₀ = stdBasis i - stdBasis j := by
      nth_rw 2 [hw3₀_eq]
      rw [smul_smul, inv_mul_cancel₀ hc3, one_smul]
    exact heq ▸ h
  have he4_mem : stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2 ∈ W4 := by
    have h : (w4₀ i)⁻¹ • w4₀ ∈ W4 := W4.smul_mem _ hw4₀_mem
    have heq : (w4₀ i)⁻¹ • w4₀ = stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2 := by
      nth_rw 2 [hw4₀_eq]
      rw [smul_smul, inv_mul_cancel₀ hc4, one_smul]
    exact heq ▸ h
  have hw4₀_ne : w4₀ ≠ 0 := by
    intro h; exact hc4 (congrFun h i)
  have hw3₀_ne : w3₀ ≠ 0 := by
    intro h; exact hc3 (congrFun h i)
  -- Step 1: Every w3 ∈ W3 is a scalar multiple of e_i - e_j
  have hW3_span : ∀ w3 ∈ W3, ∃ c : ℝ, w3 = c • (stdBasis i - stdBasis j) := by
    intro w3 hw3_mem
    by_cases hw3_0 : w3 = 0
    · exact ⟨0, by simp [hw3_0]⟩
    · have hpair_cov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
          dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3 = 0 ∨
          dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4₀ = 0 := by
        intro y hy
        rcases hcov y hy with h3 | h4
        · exact Or.inl (h3 w3 hw3_mem)
        · exact Or.inr (h4 w4₀ hw4₀_mem)
      rcases twin_slice_pair_structure hu hv1 hw3_0 hw4₀_ne
        (h3v1 w3 hw3_mem) (h4v1 w4₀ hw4₀_mem) (h3tw w3 hw3_mem) (h4tw w4₀ hw4₀_mem) hpair_cov
        with ⟨i', j', hij', hi'u1, hi'u2, hj'u1, hj'u2, hbr⟩
      rcases hbr with ⟨hw3_eq', _, hw4_eq', hc4'⟩ | ⟨hw4_eq', _, _, _⟩
      · -- Identify {i', j'} = {i, j} from w4₀'s value at i'
        have hi'_in : i' = i ∨ i' = j := by
          by_contra hnot
          push_neg at hnot
          rcases hnot with ⟨hni, hnj⟩
          have h1 := congrFun hw4₀_eq i'
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
            hni, hnj, hi'u1, hi'u2, if_false] at h1
          ring_nf at h1
          exact hc4' h1
        have hj'_in : j' = i ∨ j' = j := by
          by_contra hnot
          push_neg at hnot
          rcases hnot with ⟨hni, hnj⟩
          have h1 := congrFun hw4₀_eq j'
          have h2 := congrFun hw4_eq' j'
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
            hni, hnj, hj'u1, hj'u2, if_false] at h1
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
            hij'.symm, hj'u1, hj'u2, if_true, if_false] at h2
          ring_nf at h1 h2
          exact hc4' (by linarith)
        rcases hi'_in with hi_eq | hi_eq <;> rcases hj'_in with hj_eq | hj_eq
        · exact absurd (hi_eq.trans hj_eq.symm) hij'
        · subst hi_eq; subst hj_eq; exact ⟨w3 i', hw3_eq'⟩
        · subst hi_eq; subst hj_eq
          refine ⟨-w3 i', ?_⟩
          nth_rw 1 [hw3_eq']
          ext x; simp [Pi.smul_apply, Pi.sub_apply]; ring
        · exact absurd (hi_eq.trans hj_eq.symm) hij'
      · -- Impossible: w4₀ u1 = -w4₀ i ≠ 0, whereas c • (e_{i'} - e_{j'}) vanishes at u1
        exfalso
        have h1 := congrFun hw4₀_eq u1
        have h2 := congrFun hw4_eq' u1
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
          hiu1.symm, hju1.symm, hu, hi'u1.symm, hj'u1.symm, if_true, if_false] at h1 h2
        ring_nf at h1 h2
        exact hc4 (by linarith)
  -- Step 2: Every w4 ∈ W4 is a scalar multiple of e_i + e_j - e_{u1} - e_{u2}
  have hW4_span : ∀ w4 ∈ W4, ∃ c : ℝ,
      w4 = c • (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2) := by
    intro w4 hw4_mem
    by_cases hw4_0 : w4 = 0
    · exact ⟨0, by simp [hw4_0]⟩
    · have hpair_cov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
          dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3₀ = 0 ∨
          dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4 = 0 := by
        intro y hy
        rcases hcov y hy with h3 | h4
        · exact Or.inl (h3 w3₀ hw3₀_mem)
        · exact Or.inr (h4 w4 hw4_mem)
      rcases twin_slice_pair_structure hu hv1 hw3₀_ne hw4_0
        (h3v1 w3₀ hw3₀_mem) (h4v1 w4 hw4_mem) (h3tw w3₀ hw3₀_mem) (h4tw w4 hw4_mem) hpair_cov
        with ⟨i', j', hij', hi'u1, hi'u2, hj'u1, hj'u2, hbr⟩
      rcases hbr with ⟨hw3_eq', hc3', hw4_eq', _⟩ | ⟨_, _, hw3_eq', hc3'⟩
      · -- Identify {i', j'} = {i, j} from w3₀
        have hi'_in : i' = i ∨ i' = j := by
          by_contra hnot
          push_neg at hnot
          rcases hnot with ⟨hni, hnj⟩
          have h1 := congrFun hw3₀_eq i'
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis,
            hni, hnj, if_false] at h1
          ring_nf at h1
          exact hc3' h1
        have hj'_in : j' = i ∨ j' = j := by
          by_contra hnot
          push_neg at hnot
          rcases hnot with ⟨hni, hnj⟩
          have h1 := congrFun hw3₀_eq j'
          have h2 := congrFun hw3_eq' j'
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis,
            hni, hnj, if_false] at h1
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis,
            hij'.symm, if_true, if_false] at h2
          ring_nf at h1 h2
          exact hc3' (by linarith)
        rcases hi'_in with hi_eq | hi_eq <;> rcases hj'_in with hj_eq | hj_eq
        · exact absurd (hi_eq.trans hj_eq.symm) hij'
        · subst hi_eq; subst hj_eq; exact ⟨w4 i', hw4_eq'⟩
        · subst hi_eq; subst hj_eq
          refine ⟨w4 i', ?_⟩
          nth_rw 1 [hw4_eq']
          ext x; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
        · exact absurd (hi_eq.trans hj_eq.symm) hij'
      · -- Impossible: w3₀ u1 = 0, whereas c • (e_{i'} + e_{j'} - e_{u1} - e_{u2}) is -c ≠ 0 at u1
        exfalso
        have h1 := congrFun hw3₀_eq u1
        have h2 := congrFun hw3_eq' u1
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis,
          hiu1.symm, hju1.symm, hu, hi'u1.symm, hj'u1.symm, if_true, if_false] at h1 h2
        ring_nf at h1 h2
        exact hc3' (by linarith)
  -- Step 3: Both e_i - e_j and e_i + e_j - e_{u1} - e_{u2} are genuine eigenvectors of A
  rcases hW3_span (matVec A (stdBasis i - stdBasis j)) (hinv3 _ he3_mem) with ⟨lam3, hlam3⟩
  rcases hW4_span (matVec A (stdBasis i + stdBasis j - stdBasis u1 - stdBasis u2))
    (hinv4 _ he4_mem) with ⟨lam4, hlam4⟩
  have hlam_eq := no_twin_balance_eigenvector hA hu hij hiu1 hiu2 hju1 hju2 hv2 hlam3 hlam4
  have he3_ne : stdBasis i - stdBasis j ≠ 0 := by
    intro h
    have := congrFun h i
    simp [stdBasis, hij] at this
  exact hno_eig3 _ he3_mem he3_ne (hlam_eq ▸ hlam3)

/-- **Complete Twin-Pair Slice Reduction for `r ≤ 4` (Arbitrary `d_3, d_4 ≥ 1`):**
If a simple graph adjacency matrix `A` has a positive vector `v1 > 0`, a twin-pair
eigenvector `e_{u1} - e_{u2}` with eigenvalue `lam2`, and two nonzero `A`-invariant
subspaces `W3, W4` orthogonal to `v1` and `e_{u1} - e_{u2}` with no `lam2`-eigenvectors,
then `{b ∈ {0,1}^n \ {0}}` CANNOT be covered by `(e_{u1} - e_{u2})^\perp ∪ W3^\perp ∪ W4^\perp`. -/
theorem twin_slice_r_le_4_contradiction {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    {u1 u2 : Fin n} (hu : u1 ≠ u2)
    {lam2 : ℝ} (hv2 : matVec A (stdBasis u1 - stdBasis u2) = lam2 • (stdBasis u1 - stdBasis u2))
    (W3 W4 : Submodule ℝ (Fin n → ℝ))
    (hW3_ne : ∃ w3 ∈ W3, w3 ≠ 0) (hW4_ne : ∃ w4 ∈ W4, w4 ≠ 0)
    (hinv3 : ∀ w ∈ W3, matVec A w ∈ W3) (hinv4 : ∀ w ∈ W4, matVec A w ∈ W4)
    (h3v1 : ∀ w ∈ W3, dot w v1 = 0) (h4v1 : ∀ w ∈ W4, dot w v1 = 0)
    (h3tw : ∀ w ∈ W3, w u1 = w u2) (h4tw : ∀ w ∈ W4, w u1 = w u2)
    (hno_eig3 : ∀ w ∈ W3, w ≠ 0 → matVec A w ≠ lam2 • w)
    (hno_eig4 : ∀ w ∈ W4, w ≠ 0 → matVec A w ≠ lam2 • w)
    (hcov : ∀ b ∈ boolCubeOn (Fin n), b ≠ 0 →
      dot b (stdBasis u1 - stdBasis u2) = 0 ∨
      (∀ w3 ∈ W3, dot b w3 = 0) ∨
      (∀ w4 ∈ W4, dot b w4 = 0)) :
    False := by
  have hslice_cov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
      (∀ w3 ∈ W3, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3 = 0) ∨
      (∀ w4 ∈ W4, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4 = 0) := by
    intro y hy
    have h1 := hcov (twinSliceEmbed (u1 := u1) (u2 := u2) y)
      (twinSliceEmbed_mem_boolCube hy) (twinSliceEmbed_ne_zero y)
    rw [twinSliceEmbed_dot_twin hu y] at h1
    rcases h1 with hzero | hrest
    · norm_num at hzero
    · exact hrest
  rcases hW3_ne with ⟨w3₀, hw3₀_mem, hw3₀_ne⟩
  rcases hW4_ne with ⟨w4₀, hw4₀_mem, hw4₀_ne⟩
  have hpair_cov : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
      dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3₀ = 0 ∨
      dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4₀ = 0 := by
    intro y hy
    rcases hslice_cov y hy with h3 | h4
    · exact Or.inl (h3 w3₀ hw3₀_mem)
    · exact Or.inr (h4 w4₀ hw4₀_mem)
  rcases twin_slice_pair_structure hu hv1 hw3₀_ne hw4₀_ne
    (h3v1 w3₀ hw3₀_mem) (h4v1 w4₀ hw4₀_mem) (h3tw w3₀ hw3₀_mem) (h4tw w4₀ hw4₀_mem) hpair_cov
    with ⟨i, j, hij, hiu1, hiu2, hju1, hju2, hbr⟩
  rcases hbr with ⟨hw3₀_eq, hc3, hw4₀_eq, hc4⟩ | ⟨hw4₀_eq, hc4, hw3₀_eq, hc3⟩
  · exact twin_slice_branch_contradiction hA hv1 hu hij hiu1 hiu2 hju1 hju2 hv2
      W3 W4 hinv3 hinv4 h3v1 h4v1 h3tw h4tw hno_eig3 hslice_cov
      hw3₀_mem hw4₀_mem hw3₀_eq hc3 hw4₀_eq hc4
  · have hslice_cov_sym : ∀ y ∈ boolCubeOn {k : Fin n // k ≠ u1 ∧ k ≠ u2},
        (∀ w4 ∈ W4, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w4 = 0) ∨
        (∀ w3 ∈ W3, dot (twinSliceEmbed (u1 := u1) (u2 := u2) y) w3 = 0) :=
      fun y hy => (hslice_cov y hy).symm
    exact twin_slice_branch_contradiction hA hv1 hu hij hiu1 hiu2 hju1 hju2 hv2
      W4 W3 hinv4 hinv3 h4v1 h3v1 h4tw h3tw hno_eig4 hslice_cov_sym
      hw4₀_mem hw3₀_mem hw4₀_eq hc4 hw3₀_eq hc3

#print axioms two_affine_hyperplane_bilinear
#print axioms two_affine_hyperplane_support_le_two
#print axioms two_affine_hyperplane_classification
#print axioms no_twin_balance_eigenvector
#print axioms no_support3_mixed_nonzero_eig
#print axioms twin_slice_r_le_4_contradiction

end AguilarBinaryControllability
