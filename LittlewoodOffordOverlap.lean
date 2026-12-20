import Aguilar.HyperplaneCover
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Batch 3: Littlewood–Offord Equality Classification, Orthogonal Overlaps, and 3-Subspace Counting

Proves:
- `card_hyperplane_eq_subset_count`: Exact factorization of `|{b ∈ {0,1}^n : b·v = 0}|`
  into `|{T ⊆ supp(v) : ∑_{x ∈ T} v x = 0}| * 2^(n - |supp(v)|)`.
- `card_subset_sum_zero_le_choose`: Sperner/Littlewood–Offord bound
  `|{T ⊆ supp(v) : ∑_{x ∈ T} v x = 0}| ≤ C(|supp(v)|, |supp(v)| / 2)`.
- `choose_middle_le_five_sixteenths`: For all `s ≥ 5`, `16 * C(s, s / 2) ≤ 5 * 2^s`.
- `littlewood_offord_classification`: For any nonzero `v ⊥ v1` (`v1 > 0`) that is not a twin
  vector (`c • (e_i - e_j)`), either `16 * |v^⊥ ∩ {0,1}^n| ≤ 5 * 2^n`, OR
  (`8 * |v^⊥ ∩ {0,1}^n| = 3 * 2^n` and `v` is either `IsType4Balanced` or `IsType3Mixed`).
- `orthogonal_overlap_ge_one_eighth`: For any two orthogonal vectors `v2, v3` each of type
  `IsType4Balanced` or `IsType3Mixed`, `8 * |v2^⊥ ∩ v3^⊥ ∩ {0,1}^n| ≥ 2^n`.
- `no_twin_three_subspace_uncovered`: Strict 3-subspace counting theorem proving that in the
  no-twin case, `W2^⊥ ∪ W3^⊥ ∪ W4^⊥` never covers `{0, 1}^n \ {0}`.
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-- A vector proportional to `e_i + e_j - e_k - e_l` for pairwise distinct `i, j, k, l`. -/
def IsType4Balanced {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i j k l : Fin n,
    i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
    ∃ c : ℝ, c ≠ 0 ∧ v = c • (stdBasis i + stdBasis j - stdBasis k - stdBasis l)

/-- A vector proportional to `e_i + e_j - e_k` for pairwise distinct `i, j, k`. -/
def IsType3Mixed {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i j k : Fin n,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ c : ℝ, c ≠ 0 ∧ v = c • (stdBasis i + stdBasis j - stdBasis k)

/-- A twin-pair vector proportional to `e_i - e_j` for `i ≠ j`. -/
def IsTwinVecLO {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ c : ℝ, c ≠ 0 ∧ v = c • (stdBasis i - stdBasis j)

/-! ### Exact Factorization of Hyperplane Sections on `{0, 1}^n` -/

/-- Exact bijection between `{b ∈ {0, 1}^n : P(b|_U)}` (when `P` only depends on coordinates in `U`)
and `{T ⊆ U : P(1_T)} × Powerset(Uᶜ)`. Here specialized to `dot b v = 0`. -/
lemma dot_bool_eq_sum_filter {n : ℕ} {b : Fin n → ℝ} (hb : b ∈ boolCubeOn (Fin n))
    (v : Fin n → ℝ) (U : Finset (Fin n)) (hU : vecSupp v ⊆ U) :
    dot b v = ∑ x ∈ U.filter (fun i => b i = 1), v x := by
  unfold dot
  rw [← Finset.sum_subset (Finset.subset_univ U)]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rcases (mem_boolCubeOn.mp hb) x with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro x _ hxU
    have hxnot : x ∉ vecSupp v := fun h => hxU (hU h)
    have hv0 : v x = 0 := by simpa [mem_vecSupp] using hxnot
    simp [hv0]

/-- General factorization: for any `U : Finset (Fin n)` and predicate `Q : Finset (Fin n) → Prop`,
`|{b ∈ {0,1}^n : Q(U.filter (b · = 1))}| = |{T ∈ U.powerset : Q T}| * 2^(n - U.card)`. -/
lemma card_boolCube_filter_on_subset {n : ℕ} (U : Finset (Fin n)) (Q : Finset (Fin n) → Prop) :
    ((boolCubeOn (Fin n)).filter (fun b => Q (U.filter (fun i => b i = 1)))).card =
      (U.powerset.filter Q).card * 2 ^ (n - U.card) := by
  let f : (Fin n → ℝ) → Finset (Fin n) × Finset (Fin n) :=
    fun b => (U.filter (fun i => b i = 1), Uᶜ.filter (fun i => b i = 1))
  have hinj : Set.InjOn f
      (↑((boolCubeOn (Fin n)).filter (fun b => Q (U.filter (fun i => b i = 1)))) :
        Set (Fin n → ℝ)) := by
    intro b1 hb1 b2 hb2 hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
    have h1 : U.filter (fun i => b1 i = 1) = U.filter (fun i => b2 i = 1) := congrArg Prod.fst hEq
    have h2 : Uᶜ.filter (fun i => b1 i = 1) = Uᶜ.filter (fun i => b2 i = 1) := congrArg Prod.snd hEq
    ext i
    by_cases hiU : i ∈ U
    · have hiff : b1 i = 1 ↔ b2 i = 1 := by
        have := Finset.ext_iff.mp h1 i
        simpa [Finset.mem_filter, hiU] using this
      rcases (mem_boolCubeOn.mp hb1.1) i with hb1_0 | hb1_1 <;>
      rcases (mem_boolCubeOn.mp hb2.1) i with hb2_0 | hb2_1
      · rw [hb1_0, hb2_0]
      · exfalso; have := hiff.mpr hb2_1; linarith
      · exfalso; have := hiff.mp hb1_1; linarith
      · rw [hb1_1, hb2_1]
    · have hiUc : i ∈ Uᶜ := Finset.mem_compl.mpr hiU
      have hiff : b1 i = 1 ↔ b2 i = 1 := by
        have := Finset.ext_iff.mp h2 i
        simpa [Finset.mem_filter, hiUc] using this
      rcases (mem_boolCubeOn.mp hb1.1) i with hb1_0 | hb1_1 <;>
      rcases (mem_boolCubeOn.mp hb2.1) i with hb2_0 | hb2_1
      · rw [hb1_0, hb2_0]
      · exfalso; have := hiff.mpr hb2_1; linarith
      · exfalso; have := hiff.mp hb1_1; linarith
      · rw [hb1_1, hb2_1]
  have himg : ((boolCubeOn (Fin n)).filter (fun b => Q (U.filter (fun i => b i = 1)))).image f =
      (U.powerset.filter Q) ×ˢ Uᶜ.powerset := by
    ext ⟨T1, T2⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨b, ⟨_, hQb⟩, hfb⟩
      have hT1 : T1 = U.filter (fun i => b i = 1) := (congrArg Prod.fst hfb).symm
      have hT2 : T2 = Uᶜ.filter (fun i => b i = 1) := (congrArg Prod.snd hfb).symm
      subst hT1; subst hT2
      exact ⟨⟨Finset.filter_subset _ _, hQb⟩, Finset.filter_subset _ _⟩
    · rintro ⟨⟨hT1U, hQT1⟩, hT2Uc⟩
      let b : Fin n → ℝ := fun i => if i ∈ T1 ∪ T2 then 1 else 0
      have hb_cube : b ∈ boolCubeOn (Fin n) := by
        rw [mem_boolCubeOn]; intro i; by_cases h : i ∈ T1 ∪ T2
        · right; simp only [b, h, if_true]
        · left; simp only [b, h, if_false]
      have hU_eq : U.filter (fun i => b i = 1) = T1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union, b, ite_eq_left_iff,
          zero_ne_one, imp_false, not_not]
        constructor
        · rintro ⟨hiU, hi1 | hi2⟩
          · exact hi1
          · exact absurd hiU (Finset.mem_compl.mp (hT2Uc hi2))
        · intro hi1
          exact ⟨hT1U hi1, Or.inl hi1⟩
      have hUc_eq : Uᶜ.filter (fun i => b i = 1) = T2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union, b, ite_eq_left_iff,
          zero_ne_one, imp_false, not_not]
        constructor
        · rintro ⟨hiUc, hi1 | hi2⟩
          · exact absurd (hT1U hi1) (Finset.mem_compl.mp hiUc)
          · exact hi2
        · intro hi2
          exact ⟨hT2Uc hi2, Or.inr hi2⟩
      exact ⟨b, ⟨hb_cube, hU_eq ▸ hQT1⟩, Prod.ext hU_eq hUc_eq⟩
  calc ((boolCubeOn (Fin n)).filter (fun b => Q (U.filter (fun i => b i = 1)))).card
      = (((boolCubeOn (Fin n)).filter (fun b => Q (U.filter (fun i => b i = 1)))).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ = ((U.powerset.filter Q) ×ˢ Uᶜ.powerset).card := by rw [himg]
    _ = (U.powerset.filter Q).card * Uᶜ.powerset.card := Finset.card_product _ _
    _ = (U.powerset.filter Q).card * 2 ^ (n - U.card) := by
        rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

theorem card_hyperplane_eq_subset_count {n : ℕ} (v : Fin n → ℝ) :
    ((boolCubeOn (Fin n)).filter (fun b => dot b v = 0)).card =
      ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card *
        2 ^ (n - (vecSupp v).card) := by
  have hfilt : (boolCubeOn (Fin n)).filter (fun b => dot b v = 0) =
      (boolCubeOn (Fin n)).filter
        (fun b => ∑ x ∈ (vecSupp v).filter (fun i => b i = 1), v x = 0) := by
    apply Finset.filter_congr
    intro b hb
    rw [dot_bool_eq_sum_filter hb v (vecSupp v) (Subset.refl _)]
  rw [hfilt]
  exact card_boolCube_filter_on_subset (vecSupp v) (fun T => ∑ x ∈ T, v x = 0)

/-! ### Sperner / Littlewood–Offord and LYM Bound -/

/-- Sign-flip map taking `T ⊆ S` to an element of `Finset {x // x ∈ S}`:
includes `x` iff `(0 < v x ∧ x ∈ T) ∨ (v x < 0 ∧ x ∉ T)`. -/
noncomputable def signFlipSet {n : ℕ} (v : Fin n → ℝ) (S : Finset (Fin n)) (T : Finset (Fin n)) :
    Finset {x // x ∈ S} :=
  Finset.univ.filter (fun x => (0 < v x.val ∧ x.val ∈ T) ∨ (v x.val < 0 ∧ x.val ∉ T))

lemma signFlipSet_sum_abs {n : ℕ} (v : Fin n → ℝ) (T : Finset (Fin n)) (hT : T ⊆ vecSupp v) :
    ∑ x ∈ signFlipSet v (vecSupp v) T, |v x.val| =
      (∑ x ∈ T, v x) + ∑ x ∈ (vecSupp v).filter (fun i => v i < 0), |v x| := by
  have h1 : ∀ x : {x // x ∈ vecSupp v},
      (if x ∈ signFlipSet v (vecSupp v) T then |v x.val| else 0) =
      (if x.val ∈ T then v x.val else 0) + (if v x.val < 0 then |v x.val| else 0) := by
    intro x
    have hvne : v x.val ≠ 0 := mem_vecSupp.mp x.2
    simp only [signFlipSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne hvne with hneg | hpos
    · have hnotpos : ¬ (0 < v x.val) := not_lt.mpr (le_of_lt hneg)
      by_cases hxT : x.val ∈ T
      · simp [hneg, hnotpos, hxT, abs_of_neg hneg]
      · simp [hneg, hnotpos, hxT, abs_of_neg hneg]
    · have hnotneg : ¬ (v x.val < 0) := not_lt.mpr (le_of_lt hpos)
      by_cases hxT : x.val ∈ T
      · simp [hpos, hnotneg, hxT, abs_of_pos hpos]
      · simp [hpos, hnotneg, hxT]
  have hsum_ite : ∑ x ∈ signFlipSet v (vecSupp v) T, |v x.val| =
      ∑ x : {x // x ∈ vecSupp v}, if x ∈ signFlipSet v (vecSupp v) T then |v x.val| else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum_ite]
  calc ∑ x : {x // x ∈ vecSupp v}, (if x ∈ signFlipSet v (vecSupp v) T then |v x.val| else 0)
      = ∑ x : {x // x ∈ vecSupp v},
          ((if x.val ∈ T then v x.val else 0) + (if v x.val < 0 then |v x.val| else 0)) :=
          Finset.sum_congr rfl (fun x _ => h1 x)
    _ = (∑ x : {x // x ∈ vecSupp v}, if x.val ∈ T then v x.val else 0) +
        (∑ x : {x // x ∈ vecSupp v}, if v x.val < 0 then |v x.val| else 0) :=
          Finset.sum_add_distrib
    _ = (∑ x ∈ vecSupp v, if x ∈ T then v x else 0) +
        (∑ x ∈ vecSupp v, if v x < 0 then |v x| else 0) := by
          rw [Finset.sum_coe_sort (vecSupp v) (fun x => if x ∈ T then v x else 0), Finset.sum_coe_sort (vecSupp v) (fun x => if v x < 0 then |v x| else 0)]
    _ = (∑ x ∈ T, v x) + ∑ x ∈ (vecSupp v).filter (fun i => v i < 0), |v x| := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          congr 1
          have : (vecSupp v).filter (fun x => x ∈ T) = T := by
            ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩
          rw [this]

lemma signFlipSet_injOn {n : ℕ} (v : Fin n → ℝ) :
    Set.InjOn (signFlipSet v (vecSupp v)) (↑(vecSupp v).powerset : Set (Finset (Fin n))) := by
  intro T1 hT1 T2 hT2 hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hT1 hT2
  ext i
  by_cases hi : i ∈ vecSupp v
  · have hmem := Finset.ext_iff.mp hEq ⟨i, hi⟩
    simp only [signFlipSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hvne : v i ≠ 0 := mem_vecSupp.mp hi
    rcases lt_or_gt_of_ne hvne with hneg | hpos
    · have hnotpos : ¬ (0 < v i) := not_lt.mpr (le_of_lt hneg)
      simp only [hneg, hnotpos, false_and, true_and, false_or] at hmem
      tauto
    · have hnotneg : ¬ (v i < 0) := not_lt.mpr (le_of_lt hpos)
      simp only [hpos, hnotneg, false_and, true_and, or_false] at hmem
      exact hmem
  · exact ⟨fun h => absurd (hT1 h) hi, fun h => absurd (hT2 h) hi⟩

lemma signFlipSet_isAntichain {n : ℕ} (v : Fin n → ℝ) :
    IsAntichain (· ⊆ ·)
      (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).image
        (signFlipSet v (vecSupp v)) : Set (Finset {x // x ∈ vecSupp v})) := by
  intro A1 hA1 A2 hA2 hne hsub
  rw [Finset.mem_coe, Finset.mem_image] at hA1 hA2
  rcases hA1 with ⟨T1, hT1, rfl⟩
  rcases hA2 with ⟨T2, hT2, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
  have hs1 := signFlipSet_sum_abs v T1 hT1.1
  have hs2 := signFlipSet_sum_abs v T2 hT2.1
  rw [hT1.2, zero_add] at hs1
  rw [hT2.2, zero_add] at hs2
  have hsum_eq : ∑ x ∈ signFlipSet v (vecSupp v) T2, |v x.val| =
      ∑ x ∈ signFlipSet v (vecSupp v) T1, |v x.val| := hs2.trans hs1.symm
  have hdiff_zero :
      ∑ x ∈ signFlipSet v (vecSupp v) T2 \ signFlipSet v (vecSupp v) T1, |v x.val| = 0 := by
    have hsplit := Finset.sum_sdiff hsub (f := fun x : {x // x ∈ vecSupp v} => |v x.val|)
    linarith
  have hdiff_empty : signFlipSet v (vecSupp v) T2 \ signFlipSet v (vecSupp v) T1 = ∅ := by
    by_contra hne_diff
    rcases Finset.nonempty_iff_ne_empty.mpr hne_diff with ⟨x, hx⟩
    have hpos : 0 < |v x.val| := abs_pos.mpr (mem_vecSupp.mp x.2)
    have hle : |v x.val| ≤
        ∑ y ∈ signFlipSet v (vecSupp v) T2 \ signFlipSet v (vecSupp v) T1, |v y.val| :=
      Finset.single_le_sum (fun y _ => abs_nonneg (v y.val)) hx
    linarith
  have hEq : signFlipSet v (vecSupp v) T1 = signFlipSet v (vecSupp v) T2 :=
    Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff_empty)
  exact hne hEq

theorem card_subset_sum_zero_le_choose {n : ℕ} (v : Fin n → ℝ) :
    ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card ≤
      (vecSupp v).card.choose ((vecSupp v).card / 2) := by
  let 𝒜 := ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).image
    (signFlipSet v (vecSupp v))
  have hinj : Set.InjOn (signFlipSet v (vecSupp v))
      (↑((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)) : Set (Finset (Fin n))) :=
    (signFlipSet_injOn v).mono (by intro T hT; exact (Finset.mem_filter.mp hT).1)
  have hcard : 𝒜.card = ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card :=
    Finset.card_image_of_injOn hinj
  have hsp := (signFlipSet_isAntichain v).sperner
  rw [Fintype.card_coe] at hsp
  exact hcard ▸ hsp

/-- Monotonicity of `C(s, s/2) / 2^s`: `C(s + 1, (s + 1) / 2) ≤ 2 * C(s, s / 2)`. -/
lemma choose_middle_succ_le (s : ℕ) :
    (s + 1).choose ((s + 1) / 2) ≤ 2 * s.choose (s / 2) := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    rw [h1, h2]
    rcases k with _ | k
    · norm_num
    · rw [Nat.choose_succ_succ]
      have hle : (k + 1 + (k + 1)).choose k ≤ (k + 1 + (k + 1)).choose ((k + 1 + (k + 1)) / 2) :=
        Nat.choose_le_middle k _
      have hdiv : (k + 1 + (k + 1)) / 2 = k + 1 := by omega
      rw [hdiv] at hle
      have hsucc : (k + 1 + (k + 1)).choose k.succ = (k + 1 + (k + 1)).choose (k + 1) := rfl
      rw [hsucc]
      omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub] at this
      exact this
    rw [hsym]
    omega

/-- For all `s ≥ 5`, `16 * C(s, s / 2) ≤ 5 * 2^s`. -/
theorem choose_middle_le_five_sixteenths : ∀ s : ℕ, 5 ≤ s → 16 * s.choose (s / 2) ≤ 5 * 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep := choose_middle_succ_le m
    calc 16 * (m + 1).choose ((m + 1) / 2)
        ≤ 16 * (2 * m.choose (m / 2)) := Nat.mul_le_mul_left 16 hstep
      _ = 2 * (16 * m.choose (m / 2)) := by ring
      _ ≤ 2 * (5 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 5 * 2 ^ (m + 1) := by rw [pow_succ]; ring

/-! ### Exact Classification of Littlewood–Offord Equality Cases (`s ≤ 4`) -/

/-- Support-3 classification: if `|supp v| = 3`, either `|{T ⊆ supp v : sum = 0}| ≤ 2`
or `IsType3Mixed v` (with count `= 3`). -/
lemma support3_classification {n : ℕ} (v : Fin n → ℝ) (hs3 : (vecSupp v).card = 3) :
    ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card ≤ 2 ∨
    (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card = 3 ∧ IsType3Mixed v) := by
  rcases Finset.card_eq_three.mp hs3 with ⟨i, j, k, hij, hik, hjk, hS⟩
  have hvi : v i ≠ 0 := mem_vecSupp.mp (by rw [hS]; simp)
  have hvj : v j ≠ 0 := mem_vecSupp.mp (by rw [hS]; simp)
  have hvk : v k ≠ 0 := mem_vecSupp.mp (by rw [hS]; simp)
  -- Enumerate the 8 subsets of {i, j, k}
  let Z := (vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)
  have hsub : Z ⊆ {∅, {i, j}, {i, k}, {j, k}, {i, j, k}} := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset, hS] at hT
    have hTsub := hT.1
    have hTsum := hT.2
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> by_cases hk : k ∈ T
    · have hTeq : T = {i, j, k} := by
        ext x; constructor
        · exact fun hx => hTsub hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
      simp [hTeq]
    · have hTeq : T = {i, j} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { left; rfl }; { right; rfl }; { exact absurd hx hk }
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      simp [hTeq]
    · have hTeq : T = {i, k} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { left; rfl }; { exact absurd hx hj }; { right; rfl }
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      simp [hTeq]
    · exfalso
      have hTeq : T = {i} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { rfl }; { exact absurd hx hj }; { exact absurd hx hk }
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hi
      rw [hTeq, Finset.sum_singleton] at hTsum; exact hvi hTsum
    · have hTeq : T = {j, k} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { exact absurd hx hi }; { left; rfl }; { right; rfl }
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      simp [hTeq]
    · exfalso
      have hTeq : T = {j} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { exact absurd hx hi }; { rfl }; { exact absurd hx hk }
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hj
      rw [hTeq, Finset.sum_singleton] at hTsum; exact hvj hTsum
    · exfalso
      have hTeq : T = {k} := by
        ext x; constructor
        · intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl; { exact absurd hx hi }; { exact absurd hx hj }; { rfl }
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hk
      rw [hTeq, Finset.sum_singleton] at hTsum; exact hvk hTsum
    · have hTeq : T = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := hTsub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> contradiction
      simp [hTeq]
  have hle3 : Z.card ≤ 3 := by
    have := card_subset_sum_zero_le_choose v
    rw [hs3] at this
    simpa using this
  by_cases hle2 : Z.card ≤ 2
  · left; exact hle2
  · right
    have hcard3 : Z.card = 3 := by omega
    refine ⟨hcard3, ?_⟩
    -- If {i,j,k} ∈ Z, then none of {i,j}, {i,k}, {j,k} can be in Z, so Z ⊆ {∅, {i,j,k}}, card ≤ 2
    have hnot_all : ({i, j, k} : Finset (Fin n)) ∉ Z := by
      intro hall
      have hsum_all : v i + v j + v k = 0 := by
        have h := (Finset.mem_filter.mp hall).2
        rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at h
        linarith
      have hsub2 : Z ⊆ {∅, {i, j, k}} := by
        intro T hT
        have hmem5 := hsub hT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5 ⊢
        rcases hmem5 with rfl | rfl | rfl | rfl | rfl
        · left; rfl
        · exfalso; have h := (Finset.mem_filter.mp hT).2; rw [Finset.sum_pair hij] at h; exact hvk (by linarith)
        · exfalso; have h := (Finset.mem_filter.mp hT).2; rw [Finset.sum_pair hik] at h; exact hvj (by linarith)
        · exfalso; have h := (Finset.mem_filter.mp hT).2; rw [Finset.sum_pair hjk] at h; exact hvi (by linarith)
        · right; rfl
      have hle := (Finset.card_le_card hsub2).trans (Finset.card_le_two)
      omega
    -- Hence Z ⊆ {∅, {i,j}, {i,k}, {j,k}} has card 3, so at least 2 pairs are in Z
    have hsub4 : Z ⊆ {∅, {i, j}, {i, k}, {j, k}} := by
      intro T hT
      have hmem5 := hsub hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5 ⊢
      rcases hmem5 with rfl | rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
      · exact absurd hT hnot_all
    -- Helper: given a ≠ b ≠ c with {a,b,c} = supp v and v a = v b = - v c, build IsType3Mixed v
    have hbuild : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
        vecSupp v = {a, b, c} → v a = v b → v c = -v a → IsType3Mixed v := by
      intro a b c hab hac hbc hSabc hveq hvneg
      have hva : v a ≠ 0 := mem_vecSupp.mp (by rw [hSabc]; simp)
      refine ⟨a, b, c, hab, hac, hbc, v a, hva, ?_⟩
      ext x
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
      by_cases hxa : x = a
      · subst hxa; simp [hab, hac]
      · by_cases hxb : x = b
        · subst hxb; simp [hxa, hbc, hveq]
        · by_cases hxc : x = c
          · subst hxc; simp [hxa, hxb, hvneg]
          · have hxnot : x ∉ vecSupp v := by rw [hSabc]; simp [hxa, hxb, hxc]
            have hvx0 : v x = 0 := by simpa [mem_vecSupp] using hxnot
            simp [hxa, hxb, hxc, hvx0]
    by_cases h1 : ({i, j} : Finset (Fin n)) ∈ Z
    · by_cases h2 : ({i, k} : Finset (Fin n)) ∈ Z
      · have hs1 : v i + v j = 0 := by
          have := (Finset.mem_filter.mp h1).2; rwa [Finset.sum_pair hij] at this
        have hs2 : v i + v k = 0 := by
          have := (Finset.mem_filter.mp h2).2; rwa [Finset.sum_pair hik] at this
        have hS' : vecSupp v = {j, k, i} := by rw [hS]; ext x; simp; tauto
        exact hbuild j k i hjk hij.symm hik.symm hS' (by linarith) (by linarith)
      · by_cases h3 : ({j, k} : Finset (Fin n)) ∈ Z
        · have hs1 : v i + v j = 0 := by
            have := (Finset.mem_filter.mp h1).2; rwa [Finset.sum_pair hij] at this
          have hs3' : v j + v k = 0 := by
            have := (Finset.mem_filter.mp h3).2; rwa [Finset.sum_pair hjk] at this
          have hS' : vecSupp v = {i, k, j} := by rw [hS]; ext x; simp; tauto
          exact hbuild i k j hik hij hjk.symm hS' (by linarith) (by linarith)
        · exfalso
          have hsub2 : Z ⊆ {∅, {i, j}} := by
            intro T hT; have := hsub4 hT
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exact absurd hT h2
            · exact absurd hT h3
          have := (Finset.card_le_card hsub2).trans Finset.card_le_two
          omega
    · have h2 : ({i, k} : Finset (Fin n)) ∈ Z := by
        by_contra h2'
        have hsub2 : Z ⊆ {∅, {j, k}} := by
          intro T hT; have := hsub4 hT
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hT h1
          · exact absurd hT h2'
          · right; rfl
        have := (Finset.card_le_card hsub2).trans Finset.card_le_two
        omega
      have h3 : ({j, k} : Finset (Fin n)) ∈ Z := by
        by_contra h3'
        have hsub2 : Z ⊆ {∅, {i, k}} := by
          intro T hT; have := hsub4 hT
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl
          · left; rfl
          · exact absurd hT h1
          · right; rfl
          · exact absurd hT h3'
        have := (Finset.card_le_card hsub2).trans Finset.card_le_two
        omega
      have hs2 : v i + v k = 0 := by
        have := (Finset.mem_filter.mp h2).2; rwa [Finset.sum_pair hik] at this
      have hs3' : v j + v k = 0 := by
        have := (Finset.mem_filter.mp h3).2; rwa [Finset.sum_pair hjk] at this
      exact hbuild i j k hij hik hjk hS (by linarith) (by linarith)

/-- Support-4 classification via LYM inequality: if `|supp v| = 4`, either
`|{T ⊆ supp v : sum = 0}| ≤ 5` or `IsType4Balanced v` (with count `= 6`). -/
lemma support4_classification {n : ℕ} (v : Fin n → ℝ) (hs4 : (vecSupp v).card = 4) :
    ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card ≤ 5 ∨
    (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card = 6 ∧ IsType4Balanced v) := by
  let Z := (vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)
  have hle6 : Z.card ≤ 6 := by
    have := card_subset_sum_zero_le_choose v
    rw [hs4] at this
    simpa using this
  by_cases hle5 : Z.card ≤ 5
  · left; exact hle5
  · right
    have hcard6 : Z.card = 6 := by omega
    refine ⟨hcard6, ?_⟩
    let 𝒜 := Z.image (signFlipSet v (vecSupp v))
    have hinj : Set.InjOn (signFlipSet v (vecSupp v)) (↑Z : Set (Finset (Fin n))) :=
      (signFlipSet_injOn v).mono (by intro T hT; exact (Finset.mem_filter.mp hT).1)
    have h𝒜_card : 𝒜.card = 6 := (Finset.card_image_of_injOn hinj).trans hcard6
    have hlym : ∑ A ∈ 𝒜, ((Fintype.card {x // x ∈ vecSupp v}).choose A.card : ℚ)⁻¹ ≤ (1 : ℚ) := by
      have h : ∑ A ∈ 𝒜, ((Fintype.card {x // x ∈ vecSupp v}).choose A.card : NNRat)⁻¹ ≤ (1 : NNRat) :=
        Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (signFlipSet_isAntichain v)
      have h' : ((∑ A ∈ 𝒜, ((Fintype.card {x // x ∈ vecSupp v}).choose A.card : NNRat)⁻¹ : NNRat) : ℚ) ≤ ((1 : NNRat) : ℚ) :=
        NNRat.cast_le.mpr h
      rw [show ((∑ A ∈ 𝒜, ((Fintype.card {x // x ∈ vecSupp v}).choose A.card : NNRat)⁻¹ : NNRat) : ℚ) =
            NNRat.castHom ℚ (∑ A ∈ 𝒜, ((Fintype.card {x // x ∈ vecSupp v}).choose A.card : NNRat)⁻¹) from rfl,
          map_sum, NNRat.cast_one] at h'
      change ∑ A ∈ 𝒜, ((((Fintype.card {x // x ∈ vecSupp v}).choose A.card : NNRat)⁻¹ : NNRat) : ℚ) ≤ (1 : ℚ) at h'
      simpa only [NNRat.cast_inv, NNRat.cast_natCast] using h'
    have hFcard : Fintype.card {x // x ∈ vecSupp v} = 4 := by rw [Fintype.card_coe, hs4]
    rw [hFcard] at hlym
    -- Every A ∈ 𝒜 must have A.card = 2 (otherwise LYM sum ≥ 1/4 + 5/6 = 13/12 > 1)
    have hall2 : ∀ A ∈ 𝒜, A.card = 2 := by
      intro A hA
      by_contra hne2
      have hA_le4 : A.card ≤ 4 := by
        have := Finset.card_le_univ A; rwa [hFcard] at this
      have hA_term : (1 / 4 : ℚ) ≤ ((4 : ℕ).choose A.card : ℚ)⁻¹ := by
        have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 3 ∨ A.card = 4 := by
          rcases hA_eq : A.card with _ | _ | _ | _ | _ | k
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hA_eq hne2
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
          · omega
        rcases hc with h | h | h | h <;> rw [h] <;> norm_num [Nat.choose]
      have hrest : ∑ B ∈ 𝒜.erase A, ((4 : ℕ).choose B.card : ℚ)⁻¹ ≥
          (𝒜.erase A).card • (1 / 6 : ℚ) := by
        rw [← Finset.sum_const]
        apply Finset.sum_le_sum
        intro B _
        have hBle : (4 : ℕ).choose B.card ≤ 6 := by
          have := Nat.choose_le_middle B.card 4
          simpa using this
        have hBpos : (0 : ℚ) < ((4 : ℕ).choose B.card : ℚ) := by
          have hB4 : B.card ≤ 4 := by have := Finset.card_le_univ B; rwa [hFcard] at this
          exact_mod_cast Nat.choose_pos hB4
        rw [one_div]
        exact (inv_le_inv₀ (by norm_num) hBpos).mpr (by exact_mod_cast hBle)
      have hsplit : ∑ B ∈ 𝒜, ((4 : ℕ).choose B.card : ℚ)⁻¹ =
          ((4 : ℕ).choose A.card : ℚ)⁻¹ + ∑ B ∈ 𝒜.erase A, ((4 : ℕ).choose B.card : ℚ)⁻¹ :=
        (Finset.add_sum_erase _ _ hA).symm
      have herase_card : (𝒜.erase A).card = 5 := by
        rw [Finset.card_erase_of_mem hA, h𝒜_card]
      rw [herase_card] at hrest
      simp only [nsmul_eq_mul] at hrest
      linarith
    -- Hence 𝒜 = powersetCard 2 univ (both have card 6)
    have h𝒜_eq : 𝒜 = Finset.powersetCard 2 (Finset.univ : Finset {x // x ∈ vecSupp v}) := by
      apply Finset.eq_of_subset_of_card_le
      · intro A hA
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hall2 A hA⟩
      · rw [Finset.card_powersetCard, Finset.card_univ, hFcard, h𝒜_card]
        decide
    -- Every pair {a, b} in {x // x ∈ vecSupp v} has the SAME |v a| + |v b|
    have hconst_sum : ∀ A ∈ 𝒜,
        ∑ x ∈ A, |v x.val| = ∑ x ∈ (vecSupp v).filter (fun i => v i < 0), |v x| := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨T, hT, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hs := signFlipSet_sum_abs v T hT.1
      rw [hT.2, zero_add] at hs
      exact hs
    -- In particular, N = signFlipSet v (vecSupp v) ∅ ∈ 𝒜 has card 2!
    let N := signFlipSet v (vecSupp v) ∅
    have hN_mem : N ∈ 𝒜 := Finset.mem_image.mpr
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty⟩, rfl⟩
    have hN_card : N.card = 2 := hall2 N hN_mem
    have hNc_card : Nᶜ.card = 2 := by
      rw [Finset.card_compl, hFcard, hN_card]
    rcases Finset.card_eq_two.mp hNc_card with ⟨i, j, hij, hNc_eq⟩
    rcases Finset.card_eq_two.mp hN_card with ⟨k, l, hkl, hN_eq⟩
    have hi_notN : i ∉ N := Finset.mem_compl.mp (by rw [hNc_eq]; simp)
    have hj_notN : j ∉ N := Finset.mem_compl.mp (by rw [hNc_eq]; simp)
    have hk_inN : k ∈ N := by rw [hN_eq]; simp
    have hl_inN : l ∈ N := by rw [hN_eq]; simp
    have hik : i ≠ k := fun h => hi_notN (h ▸ hk_inN)
    have hil : i ≠ l := fun h => hi_notN (h ▸ hl_inN)
    have hjk : j ≠ k := fun h => hj_notN (h ▸ hk_inN)
    have hjl : j ≠ l := fun h => hj_notN (h ▸ hl_inN)
    -- Signs of v i, v j, v k, v l
    have hvi_pos : 0 < v i.val := by
      have hvne : v i.val ≠ 0 := mem_vecSupp.mp i.2
      have hnotneg : ¬ (v i.val < 0) := by
        intro hneg; exact hi_notN (by simp [N, signFlipSet, hneg])
      exact lt_of_le_of_ne (not_lt.mp hnotneg) hvne.symm
    have hvj_pos : 0 < v j.val := by
      have hvne : v j.val ≠ 0 := mem_vecSupp.mp j.2
      have hnotneg : ¬ (v j.val < 0) := by
        intro hneg; exact hj_notN (by simp [N, signFlipSet, hneg])
      exact lt_of_le_of_ne (not_lt.mp hnotneg) hvne.symm
    have hvk_neg : v k.val < 0 := by simpa [N, signFlipSet] using hk_inN
    have hvl_neg : v l.val < 0 := by simpa [N, signFlipSet] using hl_inN
    -- Equal absolute values from all pairs having the same sum
    have hpair_eq : ∀ a b : {x // x ∈ vecSupp v}, a ≠ b →
        |v a.val| + |v b.val| = ∑ x ∈ (vecSupp v).filter (fun r => v r < 0), |v x| := by
      intro a b hab
      have hmem : ({a, b} : Finset {x // x ∈ vecSupp v}) ∈ 𝒜 := by
        rw [h𝒜_eq, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hab⟩
      have := hconst_sum {a, b} hmem
      rwa [Finset.sum_pair hab] at this
    have hkl_s := hpair_eq k l hkl
    have hik_s := hpair_eq i k hik
    have hil_s := hpair_eq i l hil
    have hjk_s := hpair_eq j k hjk
    have habs_il : |v i.val| = |v l.val| := by linarith
    have habs_ik : |v i.val| = |v k.val| := by linarith
    have habs_jl : |v j.val| = |v l.val| := by linarith
    rw [abs_of_pos hvi_pos, abs_of_neg hvl_neg] at habs_il
    rw [abs_of_pos hvi_pos, abs_of_neg hvk_neg] at habs_ik
    rw [abs_of_pos hvj_pos, abs_of_neg hvl_neg] at habs_jl
    -- Assemble IsType4Balanced v
    have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hik' : i.val ≠ k.val := fun h => hik (Subtype.ext h)
    have hil' : i.val ≠ l.val := fun h => hil (Subtype.ext h)
    have hjk' : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
    have hjl' : j.val ≠ l.val := fun h => hjl (Subtype.ext h)
    have hkl' : k.val ≠ l.val := fun h => hkl (Subtype.ext h)
    refine ⟨i.val, j.val, k.val, l.val, hij', hik', hil', hjk', hjl', hkl',
      v i.val, ne_of_gt hvi_pos, ?_⟩
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, stdBasis]
    by_cases hxi : x = i.val
    · subst hxi; simp [hij', hik', hil']
    · by_cases hxj : x = j.val
      · subst hxj; simp [hxi, hjk', hjl']; linarith
      · by_cases hxk : x = k.val
        · subst hxk; simp [hxi, hxj, hkl']; linarith
        · by_cases hxl : x = l.val
          · subst hxl; simp [hxi, hxj, hxk]
            linarith
          · have hxnot : x ∉ vecSupp v := by
              intro hxin
              let y : {r // r ∈ vecSupp v} := ⟨x, hxin⟩
              by_cases hyN : y ∈ N
              · rw [hN_eq, Finset.mem_insert, Finset.mem_singleton] at hyN
                rcases hyN with hyk | hyl
                · exact hxk (congrArg Subtype.val hyk)
                · exact hxl (congrArg Subtype.val hyl)
              · have hyNc : y ∈ Nᶜ := Finset.mem_compl.mpr hyN
                rw [hNc_eq, Finset.mem_insert, Finset.mem_singleton] at hyNc
                rcases hyNc with hyi | hyj
                · exact hxi (congrArg Subtype.val hyi)
                · exact hxj (congrArg Subtype.val hyj)
            have hvx0 : v x = 0 := by simpa [mem_vecSupp] using hxnot
            simp [hxi, hxj, hxk, hxl, hvx0]

/-- **Complete Littlewood–Offord Classification (No Twin Vector):**
For any nonzero `v : Fin n → ℝ` orthogonal to `v1 > 0` that is not a twin vector,
either `16 * |v^⊥ ∩ {0,1}^n| ≤ 5 * 2^n`, OR
(`8 * |v^⊥ ∩ {0,1}^n| = 3 * 2^n` and `IsType4Balanced v ∨ IsType3Mixed v`). -/
theorem littlewood_offord_classification {n : ℕ} {v1 v : Fin n → ℝ}
    (hv1 : ∀ x, 0 < v1 x) (hv : v ≠ 0) (horth : dot v v1 = 0) (hnot_twin : ¬ IsTwinVecLO v) :
    16 * ((boolCubeOn (Fin n)).filter (fun b => dot b v = 0)).card ≤ 5 * 2 ^ n ∨
    (8 * ((boolCubeOn (Fin n)).filter (fun b => dot b v = 0)).card = 3 * 2 ^ n ∧
      (IsType4Balanced v ∨ IsType3Mixed v)) := by
  rw [card_hyperplane_eq_subset_count v]
  set s := (vecSupp v).card with hs_def
  have hs_le_n : s ≤ n := by
    calc s ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have h2split : 2 ^ s * 2 ^ (n - s) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hs_le_n]
  by_cases hs5 : 5 ≤ s
  · left
    have hsp := card_subset_sum_zero_le_choose v
    have h516 := choose_middle_le_five_sixteenths s hs5
    calc 16 * (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card * 2 ^ (n - s))
        = (16 * ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card) * 2 ^ (n - s) := by ring
      _ ≤ (16 * s.choose (s / 2)) * 2 ^ (n - s) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hsp)
      _ ≤ (5 * 2 ^ s) * 2 ^ (n - s) := Nat.mul_le_mul_right _ h516
      _ = 5 * (2 ^ s * 2 ^ (n - s)) := by ring
      _ = 5 * 2 ^ n := by rw [h2split]
  · have hcases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with hs0 | hs1 | hs2 | hs3 | hs4
    · exfalso
      have hemp : vecSupp v = ∅ := Finset.card_eq_zero.mp hs0
      apply hv; ext x
      have hx : x ∉ vecSupp v := by simp [hemp]
      simpa [mem_vecSupp] using hx
    · exfalso
      rcases Finset.card_eq_one.mp hs1 with ⟨k, hk⟩
      have hvk : v k ≠ 0 := mem_vecSupp.mp (by rw [hk]; simp)
      have hdot : dot v v1 = v k * v1 k := by
        unfold dot
        rw [Finset.sum_eq_single k]
        · intro x _ hxk
          have hxnot : x ∉ vecSupp v := by rw [hk]; simp [hxk]
          have hvx0 : v x = 0 := by simpa [mem_vecSupp] using hxnot
          simp [hvx0]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hdot] at horth
      exact mul_ne_zero hvk (ne_of_gt (hv1 k)) horth
    · left
      rcases Finset.card_eq_two.mp hs2 with ⟨i, j, hij, hS⟩
      have hvi : v i ≠ 0 := mem_vecSupp.mp (by rw [hS]; simp)
      have hvj : v j ≠ 0 := mem_vecSupp.mp (by rw [hS]; simp)
      have hsum_ne : v i + v j ≠ 0 := by
        intro hsum
        apply hnot_twin
        refine ⟨i, j, hij, v i, hvi, ?_⟩
        ext x
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        by_cases hxi : x = i
        · subst hxi; simp [hij]
        · by_cases hxj : x = j
          · subst hxj; simp [hxi]; linarith
          · have hxnot : x ∉ vecSupp v := by rw [hS]; simp [hxi, hxj]
            have hvx0 : v x = 0 := by simpa [mem_vecSupp] using hxnot
            simp [hxi, hxj, hvx0]
      have hsub1 : (vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0) ⊆ {∅} := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset, hS] at hT
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
        · exfalso
          have hTeq : T = {i, j} := by
            ext x; constructor
            · exact fun hx => hT.1 hx
            · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
          rw [hTeq, Finset.sum_pair hij] at hT; exact hsum_ne hT.2
        · exfalso
          have hTeq : T = {i} := by
            ext x; constructor
            · intro hx; have := hT.1 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl; { rfl }; { exact absurd hx hj }
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact hi
          rw [hTeq, Finset.sum_singleton] at hT; exact hvi hT.2
        · exfalso
          have hTeq : T = {j} := by
            ext x; constructor
            · intro hx; have := hT.1 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl; { exact absurd hx hi }; { rfl }
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact hj
          rw [hTeq, Finset.sum_singleton] at hT; exact hvj hT.2
        · have hTeq : T = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx; have := hT.1 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl <;> contradiction
          simp [hTeq]
      have hcard_le1 : ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card ≤ 1 := by
        exact (Finset.card_le_card hsub1).trans (by simp)
      have h2n : 2 ^ n = 4 * 2 ^ (n - 2) := by
        rw [← h2split, hs2]; norm_num
      rw [hs2, h2n]
      calc 16 * (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card * 2 ^ (n - 2))
          = (16 * ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card) * 2 ^ (n - 2) := by ring
        _ ≤ (16 * 1) * 2 ^ (n - 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hcard_le1)
        _ ≤ (5 * 4) * 2 ^ (n - 2) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 5 * (4 * 2 ^ (n - 2)) := by ring
    · rcases support3_classification v hs3 with hle2 | ⟨heq3, htype3⟩
      · left
        have h2n : 2 ^ n = 8 * 2 ^ (n - 3) := by rw [← h2split, hs3]; norm_num
        rw [hs3, h2n]
        calc 16 * (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card * 2 ^ (n - 3))
            = (16 * ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card) * 2 ^ (n - 3) := by ring
          _ ≤ (16 * 2) * 2 ^ (n - 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hle2)
          _ ≤ (5 * 8) * 2 ^ (n - 3) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 5 * (8 * 2 ^ (n - 3)) := by ring
      · right
        have h2n : 2 ^ n = 8 * 2 ^ (n - 3) := by rw [← h2split, hs3]; norm_num
        refine ⟨?_, Or.inr htype3⟩
        rw [heq3, hs3, h2n]; ring
    · rcases support4_classification v hs4 with hle5 | ⟨heq6, htype4⟩
      · left
        have h2n : 2 ^ n = 16 * 2 ^ (n - 4) := by rw [← h2split, hs4]; norm_num
        rw [hs4, h2n]
        calc 16 * (((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card * 2 ^ (n - 4))
            = (16 * ((vecSupp v).powerset.filter (fun T => ∑ x ∈ T, v x = 0)).card) * 2 ^ (n - 4) := by ring
          _ ≤ (16 * 5) * 2 ^ (n - 4) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hle5)
          _ = 5 * (16 * 2 ^ (n - 4)) := by ring
      · right
        have h2n : 2 ^ n = 16 * 2 ^ (n - 4) := by rw [← h2split, hs4]; norm_num
        refine ⟨?_, Or.inl htype4⟩
        rw [heq6, hs4, h2n]; ring

/-! ### Orthogonal Overlap Lower Bound (All `(4,4)`, `(3,4)`, `(4,3)`, `(3,3)` Patterns) -/

/-- Canonical `{-1, 0, 1}` representation of a Type-4 balanced or Type-3 mixed vector:
its nonzero entries are `±1`, with `2` `+1`s and `1` or `2` `-1`s. -/
private structure IsCanonical34 {n : ℕ} (u : Fin n → ℝ) : Type where
  pos_set : Finset (Fin n)
  neg_set : Finset (Fin n)
  disj : Disjoint pos_set neg_set
  pos_card : pos_set.card = 2
  neg_card : neg_set.card = 1 ∨ neg_set.card = 2
  val_eq : ∀ x, u x = if x ∈ pos_set then 1 else if x ∈ neg_set then -1 else 0

private lemma isCanonical34_of_type4_or_type3 {n : ℕ} {v : Fin n → ℝ}
    (hv : IsType4Balanced v ∨ IsType3Mixed v) :
    ∃ (u : Fin n → ℝ) (c : ℝ), c ≠ 0 ∧ v = c • u ∧ Nonempty (IsCanonical34 u) := by
  rcases hv with ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hkl, c, hc, rfl⟩ |
                 ⟨i, j, k, hij, hik, hjk, c, hc, rfl⟩
  · refine ⟨stdBasis i + stdBasis j - stdBasis k - stdBasis l, c, hc, rfl,
      ⟨⟨{i, j}, {k, l}, ?_, Finset.card_pair hij, Or.inr (Finset.card_pair hkl), ?_⟩⟩⟩
    · rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption
    · intro x
      simp only [Pi.sub_apply, Pi.add_apply, stdBasis, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hij, hik, hil]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi, hjk, hjl]
        · by_cases hxk : x = k
          · subst hxk; simp [hxi, hxj, hkl]
          · by_cases hxl : x = l
            · subst hxl; simp [hxi, hxj, hxk]
            · simp [hxi, hxj, hxk, hxl]
  · refine ⟨stdBasis i + stdBasis j - stdBasis k, c, hc, rfl,
      ⟨⟨{i, j}, {k}, ?_, Finset.card_pair hij, Or.inl (Finset.card_singleton k), ?_⟩⟩⟩
    · rw [Finset.disjoint_iff_ne]
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl <;> assumption
    · intro x
      simp only [Pi.sub_apply, Pi.add_apply, stdBasis, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxi : x = i
      · subst hxi; simp [hij, hik]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi, hjk]
        · by_cases hxk : x = k
          · subst hxk; simp [hxi, hxj]
          · simp [hxi, hxj, hxk]

private lemma canonical_supp {n : ℕ} {u : Fin n → ℝ} (hu : IsCanonical34 u) :
    vecSupp u = hu.pos_set ∪ hu.neg_set := by
  ext x
  simp only [mem_vecSupp, Finset.mem_union, hu.val_eq x]
  by_cases hp : x ∈ hu.pos_set
  · simp [hp]
  · by_cases hn : x ∈ hu.neg_set
    · simp [hp, hn]
    · simp [hp, hn]

private lemma canonical_abs_one {n : ℕ} {u : Fin n → ℝ} (hu : IsCanonical34 u) {x : Fin n}
    (hx : x ∈ vecSupp u) : u x = 1 ∨ u x = -1 := by
  rw [canonical_supp hu, Finset.mem_union] at hx
  rw [hu.val_eq x]
  by_cases hp : x ∈ hu.pos_set
  · left; simp [hp]
  · right; simp [hp, hx.resolve_left hp]

private lemma canonical_zero_count {n : ℕ} {u : Fin n → ℝ} (hu : IsCanonical34 u) :
    ((vecSupp u).powerset.filter (fun T => ∑ x ∈ T, u x = 0)).card =
      if hu.neg_set.card = 1 then 3 else 6 := by
  have hS := canonical_supp hu
  have hScard : (vecSupp u).card = hu.pos_set.card + hu.neg_set.card := by
    rw [hS, Finset.card_union_of_disjoint hu.disj]
  rcases Finset.card_eq_two.mp hu.pos_card with ⟨i, j, hij, hP⟩
  rcases hu.neg_card with hn1 | hn2
  · rw [if_pos hn1]
    rcases Finset.card_eq_one.mp hn1 with ⟨k, hN⟩
    have hik : i ≠ k := fun h => (Finset.disjoint_left.mp hu.disj) (a := i) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hjk : j ≠ k := fun h => (Finset.disjoint_left.mp hu.disj) (a := j) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hSeq : vecSupp u = {i, j, k} := by rw [hS, hP, hN]; ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hui : u i = 1 := by rw [hu.val_eq, hP]; simp
    have huj : u j = 1 := by rw [hu.val_eq, hP]; simp
    have huk : u k = -1 := by
      have hi' : k ∉ hu.pos_set := by rw [hP]; simp [hik.symm, hjk.symm]
      rw [hu.val_eq, hN]; simp [hi']
    have hZeq : (vecSupp u).powerset.filter (fun T => ∑ x ∈ T, u x = 0) = {∅, {i, k}, {j, k}} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, hSeq, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hTsub, hTsum⟩
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> by_cases hk : k ∈ T
        · have : T = {i, j, k} := by ext x; constructor; exact fun hx => hTsub hx; intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
          rw [this, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, hui, huj, huk] at hTsum; norm_num at hTsum
        · have : T = {i, j} := by ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; left; rfl; right; rfl; exact absurd hx hk; intro hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          rw [this, Finset.sum_pair hij, hui, huj] at hTsum; norm_num at hTsum
        · right; left; ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; left; rfl; exact absurd hx hj; right; rfl; intro hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · have : T = {i} := by ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; rfl; exact absurd hx hj; exact absurd hx hk; intro hx; simp at hx; subst hx; exact hi
          rw [this, Finset.sum_singleton, hui] at hTsum; norm_num at hTsum
        · right; right; ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; exact absurd hx hi; left; rfl; right; rfl; intro hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · have : T = {j} := by ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; exact absurd hx hi; rfl; exact absurd hx hk; intro hx; simp at hx; subst hx; exact hj
          rw [this, Finset.sum_singleton, huj] at hTsum; norm_num at hTsum
        · have : T = {k} := by ext x; constructor; intro hx; have := hTsub hx; simp at this ⊢; rcases this with rfl | rfl | rfl; exact absurd hx hi; exact absurd hx hj; rfl; intro hx; simp at hx; subst hx; exact hk
          rw [this, Finset.sum_singleton, huk] at hTsum; norm_num at hTsum
        · left; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx; have := hTsub hx; simp at this; rcases this with rfl | rfl | rfl <;> contradiction
      · rintro (rfl | rfl | rfl)
        · exact ⟨Finset.empty_subset _, Finset.sum_empty⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hik, hui, huk]; norm_num⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hjk, huj, huk]; norm_num⟩
    rw [hZeq]
    have h1 : (∅ : Finset (Fin n)) ≠ {i, k} := fun h => by
      have hm : i ∈ (∅ : Finset (Fin n)) := h ▸ (by simp)
      exact Finset.notMem_empty i hm
    have h2 : (∅ : Finset (Fin n)) ≠ {j, k} := fun h => by
      have hm : j ∈ (∅ : Finset (Fin n)) := h ▸ (by simp)
      exact Finset.notMem_empty j hm
    have h3 : ({i, k} : Finset (Fin n)) ≠ {j, k} := by
      intro h; have : i ∈ ({j, k} : Finset (Fin n)) := h ▸ by simp
      simp [hij, hik] at this
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  · rw [if_neg (by omega)]
    rcases Finset.card_eq_two.mp hn2 with ⟨k, l, hkl, hN⟩
    have hik : i ≠ k := fun h => (Finset.disjoint_left.mp hu.disj) (a := i) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hil : i ≠ l := fun h => (Finset.disjoint_left.mp hu.disj) (a := i) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hjk : j ≠ k := fun h => (Finset.disjoint_left.mp hu.disj) (a := j) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hjl : j ≠ l := fun h => (Finset.disjoint_left.mp hu.disj) (a := j) (by rw [hP]; simp) (by rw [hN, h]; simp)
    have hSeq : vecSupp u = {i, j, k, l} := by rw [hS, hP, hN]; ext x; simp; tauto
    have hui : u i = 1 := by rw [hu.val_eq, hP]; simp
    have huj : u j = 1 := by rw [hu.val_eq, hP]; simp
    have huk : u k = -1 := by
      have : k ∉ hu.pos_set := by rw [hP]; simp [hik.symm, hjk.symm]
      rw [hu.val_eq, hN]; simp [this]
    have hul : u l = -1 := by
      have : l ∉ hu.pos_set := by rw [hP]; simp [hil.symm, hjl.symm]
      rw [hu.val_eq, hN]; simp [this]
    have hle6 : ((vecSupp u).powerset.filter (fun T => ∑ x ∈ T, u x = 0)).card ≤ 6 := by
      have := card_subset_sum_zero_le_choose u
      rw [hScard, hu.pos_card, hn2] at this
      simpa using this
    let W : Finset (Finset (Fin n)) := {∅, {i, k}, {i, l}, {j, k}, {j, l}, {i, j, k, l}}
    have hWsub : W ⊆ (vecSupp u).powerset.filter (fun T => ∑ x ∈ T, u x = 0) := by
      intro T hT
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hT
      rw [Finset.mem_filter, Finset.mem_powerset, hSeq]
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Finset.empty_subset _, Finset.sum_empty⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hik, hui, huk]; norm_num⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hil, hui, hul]; norm_num⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hjk, huj, huk]; norm_num⟩
      · exact ⟨by intro x hx; simp at hx ⊢; tauto, by rw [Finset.sum_pair hjl, huj, hul]; norm_num⟩
      · refine ⟨Subset.refl _, ?_⟩
        rw [Finset.sum_insert (by simp [hij, hik, hil]),
            Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl,
            hui, huj, huk, hul]
        norm_num
    have hWcard : W.card = 6 := by
      have hne : ∀ A B : Finset (Fin n), (∃ x, x ∈ A ∧ x ∉ B) → A ≠ B := fun A B ⟨x, hxA, hxB⟩ h => hxB (h ▸ hxA)
      have hne' : ∀ A B : Finset (Fin n), (∃ x, x ∈ B ∧ x ∉ A) → A ≠ B := fun A B ⟨x, hxB, hxA⟩ h => hxA (h ▸ hxB)
      simp only [W]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_pair]
      · exact hne' _ _ ⟨i, by simp, by simp [hij, hil]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne _ _ ⟨k, by simp, by simp [hjk.symm, hkl]⟩,
               hne' _ _ ⟨i, by simp, by simp [hij, hik]⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne _ _ ⟨i, by simp, by simp [hij, hik]⟩,
               hne _ _ ⟨i, by simp, by simp [hij, hil]⟩,
               hne' _ _ ⟨j, by simp, by simp [hij.symm, hjl]⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne _ _ ⟨k, by simp, by simp [hik.symm, hkl]⟩,
               hne _ _ ⟨i, by simp, by simp [hij, hik]⟩,
               hne _ _ ⟨i, by simp, by simp [hij, hil]⟩,
               hne' _ _ ⟨j, by simp, by simp [hij.symm, hjk]⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ ⟨i, by simp, by simp⟩,
               hne' _ _ ⟨i, by simp, by simp⟩,
               hne' _ _ ⟨j, by simp, by simp⟩,
               hne' _ _ ⟨j, by simp, by simp⟩,
               hne' _ _ ⟨i, by simp, by simp⟩⟩
    exact le_antisymm hle6 (hWcard ▸ Finset.card_le_card hWsub)

set_option maxHeartbeats 2000000 in
/-- Core overlap bound on the union `U = supp u2 ∪ supp u3` for canonical Type-3/4 vectors. -/
private lemma canonical_overlap_on_union {n : ℕ} {u2 u3 : Fin n → ℝ}
    (hu2 : IsCanonical34 u2) (hu3 : IsCanonical34 u3) (horth : dot u2 u3 = 0) :
    8 * ((vecSupp u2 ∪ vecSupp u3).powerset.filter
          (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))).card ≥
      2 ^ (vecSupp u2 ∪ vecSupp u3).card := by
  let S2 := vecSupp u2
  let S3 := vecSupp u3
  let I := S2 ∩ S3
  let U := S2 ∪ S3
  let Z := U.powerset.filter (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))
  have hS2card : S2.card = 3 ∨ S2.card = 4 := by
    have h := canonical_supp hu2
    have hc : S2.card = hu2.pos_set.card + hu2.neg_set.card := by
      simp only [S2, h, Finset.card_union_of_disjoint hu2.disj]
    have hp := hu2.pos_card
    rcases hu2.neg_card with h1 | h2 <;> [left; right] <;> omega
  have hS3card : S3.card = 3 ∨ S3.card = 4 := by
    have h := canonical_supp hu3
    have hc : S3.card = hu3.pos_set.card + hu3.neg_set.card := by
      simp only [S3, h, Finset.card_union_of_disjoint hu3.disj]
    have hp := hu3.pos_card
    rcases hu3.neg_card with h1 | h2 <;> [left; right] <;> omega
  -- Split I into matching-sign and opposite-sign elements; orthogonality forces equal counts!
  let Ip := I.filter (fun x => u2 x * u3 x = 1)
  let Im := I.filter (fun x => u2 x * u3 x = -1)
  have hIp_disj : Disjoint Ip Im := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; linarith
  have hI_union : Ip ∪ Im = I := by
    ext x; simp only [Ip, Im, Finset.mem_union, Finset.mem_filter, I, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases canonical_abs_one hu2 hx.1 with h2 | h2 <;>
      rcases canonical_abs_one hu3 hx.2 with h3 | h3
      · left; exact ⟨hx, by rw [h2, h3]; norm_num⟩
      · right; exact ⟨hx, by rw [h2, h3]; norm_num⟩
      · right; exact ⟨hx, by rw [h2, h3]; norm_num⟩
      · left; exact ⟨hx, by rw [h2, h3]; norm_num⟩
  have hdot_I : ∑ x ∈ I, u2 x * u3 x = (Ip.card : ℝ) - (Im.card : ℝ) := by
    rw [← hI_union, Finset.sum_union hIp_disj]
    have h1 : ∑ x ∈ Ip, u2 x * u3 x = (Ip.card : ℝ) := by
      calc ∑ x ∈ Ip, u2 x * u3 x = ∑ _x ∈ Ip, (1 : ℝ) :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = (Ip.card : ℝ) := by simp
    have h2 : ∑ x ∈ Im, u2 x * u3 x = -(Im.card : ℝ) := by
      calc ∑ x ∈ Im, u2 x * u3 x = ∑ _x ∈ Im, (-1 : ℝ) :=
            Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = -(Im.card : ℝ) := by simp
    rw [h1, h2]; ring
  have hdot_eq : dot u2 u3 = ∑ x ∈ I, u2 x * u3 x := by
    unfold dot
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro x _ hxI
    simp only [I, Finset.mem_inter, not_and_or] at hxI
    rcases hxI with h2 | h3
    · have : u2 x = 0 := by simpa [S2, mem_vecSupp] using h2
      simp [this]
    · have : u3 x = 0 := by simpa [S3, mem_vecSupp] using h3
      simp [this]
  have hIp_eq_Im : Ip.card = Im.card := by
    have hR : (Ip.card : ℝ) = (Im.card : ℝ) := by linarith [hdot_eq, hdot_I, horth]
    exact_mod_cast hR
  have hI_card : I.card = 2 * Ip.card := by
    rw [← hI_union, Finset.card_union_of_disjoint hIp_disj, hIp_eq_Im]; ring
  have hI_le4 : I.card ≤ 4 := by
    have : I.card ≤ S2.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hIp_cases : Ip.card = 0 ∨ Ip.card = 1 ∨ Ip.card = 2 := by omega
  rcases hIp_cases with hIp0 | hIp1 | hIp2
  · -- Case 1: Disjoint supports (|I| = 0)
    have hI0 : I.card = 0 := by omega
    have hdisj : Disjoint S2 S3 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hI0)
    let Z2 := S2.powerset.filter (fun T => ∑ x ∈ T, u2 x = 0)
    let Z3 := S3.powerset.filter (fun T => ∑ x ∈ T, u3 x = 0)
    have hprod_inj : Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2)
        (↑(Z2 ×ˢ Z3) : Set (Finset (Fin n) × Finset (Fin n))) := by
      intro p1 hp1 p2 hp2 hEq
      dsimp only at hEq
      rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
      have hp1_1 : p1.1 ⊆ S2 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hp1.1).1)
      have hp1_2 : p1.2 ⊆ S3 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hp1.2).1)
      have hp2_1 : p2.1 ⊆ S2 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2.1).1)
      have hp2_2 : p2.2 ⊆ S3 := (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2.2).1)
      apply Prod.ext
      · ext x; constructor
        · intro hx
          have hmem : x ∈ p2.1 ∪ p2.2 := hEq ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hp2_2 h) (Finset.disjoint_left.mp hdisj (hp1_1 hx))
        · intro hx
          have hmem : x ∈ p1.1 ∪ p1.2 := hEq.symm ▸ Finset.mem_union_left _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (hp1_2 h) (Finset.disjoint_left.mp hdisj (hp2_1 hx))
      · ext x; constructor
        · intro hx
          have hmem : x ∈ p2.1 ∪ p2.2 := hEq ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hp1_2 hx) (Finset.disjoint_left.mp hdisj (hp2_1 h))
          · exact h
        · intro hx
          have hmem : x ∈ p1.1 ∪ p1.2 := hEq.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (hp2_2 hx) (Finset.disjoint_left.mp hdisj (hp1_1 h))
          · exact h
    have hprod_sub : (Z2 ×ˢ Z3).image (fun p => p.1 ∪ p.2) ⊆ Z := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨⟨T2, T3⟩, hmem, rfl⟩
      rw [Finset.mem_product] at hmem
      have hT2 := Finset.mem_filter.mp hmem.1
      have hT3 := Finset.mem_filter.mp hmem.2
      have hT2S2 : T2 ⊆ S2 := Finset.mem_powerset.mp hT2.1
      have hT3S3 : T3 ⊆ S3 := Finset.mem_powerset.mp hT3.1
      have hTdisj : Disjoint T2 T3 := hdisj.mono hT2S2 hT3S3
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.union_subset_union hT2S2 hT3S3, ?_, ?_⟩
      · rw [Finset.sum_union hTdisj, hT2.2, zero_add]
        apply Finset.sum_eq_zero; intro x hx
        have : x ∉ S2 := Finset.disjoint_right.mp hdisj (hT3S3 hx)
        simpa [S2, mem_vecSupp] using this
      · rw [Finset.sum_union hTdisj, hT3.2, add_zero]
        apply Finset.sum_eq_zero; intro x hx
        have : x ∉ S3 := Finset.disjoint_left.mp hdisj (hT2S2 hx)
        simpa [S3, mem_vecSupp] using this
    have hZ_ge : Z2.card * Z3.card ≤ Z.card := by
      calc Z2.card * Z3.card = (Z2 ×ˢ Z3).card := (Finset.card_product _ _).symm
        _ = ((Z2 ×ˢ Z3).image (fun p => p.1 ∪ p.2)).card := (Finset.card_image_of_injOn hprod_inj).symm
        _ ≤ Z.card := Finset.card_le_card hprod_sub
    have hUcard : U.card = S2.card + S3.card := Finset.card_union_of_disjoint hdisj
    have hZ2c := canonical_zero_count hu2
    have hZ3c := canonical_zero_count hu3
    have hS2_eq : S2.card = 2 + hu2.neg_set.card := by
      have := canonical_supp hu2; simp only [S2, this, Finset.card_union_of_disjoint hu2.disj, hu2.pos_card]
    have hS3_eq : S3.card = 2 + hu3.neg_set.card := by
      have := canonical_supp hu3; simp only [S3, this, Finset.card_union_of_disjoint hu3.disj, hu3.pos_card]
    change Z2.card = _ at hZ2c
    change Z3.card = _ at hZ3c
    change 8 * Z.card ≥ 2 ^ U.card
    rcases hu2.neg_card with hn2_1 | hn2_2 <;> rcases hu3.neg_card with hn3_1 | hn3_2
    · rw [if_pos hn2_1] at hZ2c; rw [if_pos hn3_1] at hZ3c
      rw [hZ2c, hZ3c] at hZ_ge; rw [hUcard, hS2_eq, hS3_eq, hn2_1, hn3_1]; omega
    · rw [if_pos hn2_1] at hZ2c; rw [if_neg (by omega)] at hZ3c
      rw [hZ2c, hZ3c] at hZ_ge; rw [hUcard, hS2_eq, hS3_eq, hn2_1, hn3_2]; omega
    · rw [if_neg (by omega)] at hZ2c; rw [if_pos hn3_1] at hZ3c
      rw [hZ2c, hZ3c] at hZ_ge; rw [hUcard, hS2_eq, hS3_eq, hn2_2, hn3_1]; omega
    · rw [if_neg (by omega)] at hZ2c; rw [if_neg (by omega)] at hZ3c
      rw [hZ2c, hZ3c] at hZ_ge; rw [hUcard, hS2_eq, hS3_eq, hn2_2, hn3_2]; omega
  · -- Case 2: Overlap |I| = 2 (unified across (4,4), (3,4), (4,3), (3,3))
    have hI2 : I.card = 2 := by omega
    rcases Finset.card_eq_one.mp hIp1 with ⟨p, hIp_eq⟩
    have hIm1 : Im.card = 1 := by omega
    rcases Finset.card_eq_one.mp hIm1 with ⟨q, hIm_eq⟩
    have hpq : p ≠ q := fun h => (Finset.disjoint_left.mp hIp_disj) (a := p) (by rw [hIp_eq]; simp) (by rw [hIm_eq, h]; simp)
    have hpI : p ∈ I := hI_union ▸ Finset.mem_union_left _ (by rw [hIp_eq]; simp)
    have hqI : q ∈ I := hI_union ▸ Finset.mem_union_right _ (by rw [hIm_eq]; simp)
    have hI_eq : I = {p, q} := by rw [← hI_union, hIp_eq, hIm_eq]; ext x; simp
    have hp_prod : u2 p * u3 p = 1 := (Finset.mem_filter.mp (by rw [hIp_eq]; simp : p ∈ Ip)).2
    have hq_prod : u2 q * u3 q = -1 := (Finset.mem_filter.mp (by rw [hIm_eq]; simp : q ∈ Im)).2
    -- Helper: for any canonical u with {p, q} ⊆ supp u, count completions on R = supp u \ {p, q}
    -- We construct the exact witness sets directly via a symmetric helper!
    have hhelper : ∀ (ua ub : Fin n → ℝ) (hua : IsCanonical34 ua) (hub : IsCanonical34 ub),
        vecSupp ua ∩ vecSupp ub = {p, q} →
        ua p = ua q → ub p = -ub q →
        8 * ((vecSupp ua ∪ vecSupp ub).powerset.filter
              (fun T => (∑ x ∈ T, ua x = 0) ∧ (∑ x ∈ T, ub x = 0))).card ≥
          2 ^ (vecSupp ua ∪ vecSupp ub).card := by
      intro ua ub hua hub hIab hua_eq hub_neg
      let Sa := vecSupp ua
      let Sb := vecSupp ub
      let Ra := Sa \ {p, q}
      let Rb := Sb \ {p, q}
      have hpSa : p ∈ Sa := (Finset.mem_inter.mp (hIab ▸ by simp : p ∈ Sa ∩ Sb)).1
      have hqSa : q ∈ Sa := (Finset.mem_inter.mp (hIab ▸ by simp : q ∈ Sa ∩ Sb)).1
      have hpSb : p ∈ Sb := (Finset.mem_inter.mp (hIab ▸ by simp : p ∈ Sa ∩ Sb)).2
      have hqSb : q ∈ Sb := (Finset.mem_inter.mp (hIab ▸ by simp : q ∈ Sa ∩ Sb)).2
      have hRa_sub : Ra ⊆ Sa := Finset.sdiff_subset
      have hRb_sub : Rb ⊆ Sb := Finset.sdiff_subset
      have hRa_disj_Sb : Disjoint Ra Sb := by
        rw [Finset.disjoint_left]; intro x hxRa hxSb
        have hxSa : x ∈ Sa := hRa_sub hxRa
        have hxI : x ∈ ({p, q} : Finset (Fin n)) := hIab ▸ Finset.mem_inter.mpr ⟨hxSa, hxSb⟩
        exact (Finset.mem_sdiff.mp hxRa).2 hxI
      have hRb_disj_Sa : Disjoint Rb Sa := by
        rw [Finset.disjoint_left]; intro x hxRb hxSa
        have hxSb : x ∈ Sb := hRb_sub hxRb
        have hxI : x ∈ ({p, q} : Finset (Fin n)) := hIab ▸ Finset.mem_inter.mpr ⟨hxSa, hxSb⟩
        exact (Finset.mem_sdiff.mp hxRb).2 hxI
      -- For any subset A ⊆ {p, q}, B ⊆ Ra, C ⊆ Rb, A ∪ B ∪ C are pairwise disjoint!
      -- Define completion sets for target sum t on Ra (for ua) and Rb (for ub):
      let Ca (t : ℝ) := Ra.powerset.filter (fun B => ∑ x ∈ B, ua x = t)
      let Cb (t : ℝ) := Rb.powerset.filter (fun C => ∑ x ∈ C, ub x = t)
      let Zab := (Sa ∪ Sb).powerset.filter (fun T => (∑ x ∈ T, ua x = 0) ∧ (∑ x ∈ T, ub x = 0))
      -- Sum over A ∈ {∅, {p}, {q}, {p, q}}: each (A, B, C) gives distinct T = A ∪ B ∪ C ∈ Zab!
      let piece (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
        (Ca (-(∑ x ∈ A, ua x)) ×ˢ Cb (-(∑ x ∈ A, ub x))).image (fun bc => A ∪ bc.1 ∪ bc.2)
      have hpiece_card : ∀ A : Finset (Fin n), A ⊆ {p, q} →
          (piece A).card = (Ca (-(∑ x ∈ A, ua x))).card * (Cb (-(∑ x ∈ A, ub x))).card := by
        intro A hA
        rw [Finset.card_image_of_injOn, Finset.card_product]
        intro bc1 hbc1 bc2 hbc2 hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_product] at hbc1 hbc2
        have hB1 : bc1.1 ⊆ Ra := Finset.mem_powerset.mp (Finset.mem_filter.mp hbc1.1).1
        have hC1 : bc1.2 ⊆ Rb := Finset.mem_powerset.mp (Finset.mem_filter.mp hbc1.2).1
        have hB2 : bc2.1 ⊆ Ra := Finset.mem_powerset.mp (Finset.mem_filter.mp hbc2.1).1
        have hC2 : bc2.2 ⊆ Rb := Finset.mem_powerset.mp (Finset.mem_filter.mp hbc2.2).1
        have hRaRb : Disjoint Ra Rb := hRa_disj_Sb.mono_right hRb_sub
        have hARa : Disjoint A Ra := Finset.disjoint_sdiff.mono_left hA
        have hARb : Disjoint A Rb := Finset.disjoint_sdiff.mono_left hA
        apply Prod.ext
        · ext x; constructor
          · intro hx
            have hmem : x ∈ A ∪ bc2.1 ∪ bc2.2 := hEq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx)
            simp only [Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact absurd (hB1 hx) (Finset.disjoint_left.mp hARa h1)
            · exact h2
            · exact absurd (hC2 h3) (Finset.disjoint_left.mp hRaRb (hB1 hx))
          · intro hx
            have hmem : x ∈ A ∪ bc1.1 ∪ bc1.2 := hEq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hx)
            simp only [Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact absurd (hB2 hx) (Finset.disjoint_left.mp hARa h1)
            · exact h2
            · exact absurd (hC1 h3) (Finset.disjoint_left.mp hRaRb (hB2 hx))
        · ext x; constructor
          · intro hx
            have hmem : x ∈ A ∪ bc2.1 ∪ bc2.2 := hEq ▸ Finset.mem_union_right _ hx
            simp only [Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact absurd (hC1 hx) (Finset.disjoint_left.mp hARb h1)
            · exact absurd (hC1 hx) (Finset.disjoint_left.mp hRaRb (hB2 h2))
            · exact h3
          · intro hx
            have hmem : x ∈ A ∪ bc1.1 ∪ bc1.2 := hEq.symm ▸ Finset.mem_union_right _ hx
            simp only [Finset.mem_union] at hmem
            rcases hmem with (h1 | h2) | h3
            · exact absurd (hC2 hx) (Finset.disjoint_left.mp hARb h1)
            · exact absurd (hC2 hx) (Finset.disjoint_left.mp hRaRb (hB1 h2))
            · exact h3
      have hpiece_sub : ∀ A : Finset (Fin n), A ⊆ {p, q} → piece A ⊆ Zab := by
        intro A hA T hT
        rcases Finset.mem_image.mp hT with ⟨⟨B, C⟩, hBC, rfl⟩
        rw [Finset.mem_product] at hBC
        have hB := Finset.mem_filter.mp hBC.1
        have hC := Finset.mem_filter.mp hBC.2
        have hBRa : B ⊆ Ra := Finset.mem_powerset.mp hB.1
        have hCRb : C ⊆ Rb := Finset.mem_powerset.mp hC.1
        have hASa : A ⊆ Sa := hA.trans (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        have hASb : A ⊆ Sb := hA.trans (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        have hRaRb : Disjoint Ra Rb := hRa_disj_Sb.mono_right hRb_sub
        have hAB : Disjoint A B := (Finset.disjoint_sdiff.mono_left hA).mono_right hBRa
        have hABC : Disjoint (A ∪ B) C :=
          Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_sdiff.mono_left hA).mono_right hCRb,
            hRaRb.mono hBRa hCRb⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.union_subset (Finset.union_subset (hASa.trans Finset.subset_union_left)
            ((hBRa.trans hRa_sub).trans Finset.subset_union_left))
            ((hCRb.trans hRb_sub).trans Finset.subset_union_right), ?_, ?_⟩
        · rw [Finset.sum_union hABC, Finset.sum_union hAB, hB.2]
          have hC0 : ∑ x ∈ C, ua x = 0 := Finset.sum_eq_zero (fun x hx => by
            have : x ∉ Sa := Finset.disjoint_left.mp hRb_disj_Sa (hCRb hx)
            simpa [Sa, mem_vecSupp] using this)
          linarith
        · rw [Finset.sum_union hABC, Finset.sum_union hAB, hC.2]
          have hB0 : ∑ x ∈ B, ub x = 0 := Finset.sum_eq_zero (fun x hx => by
            have : x ∉ Sb := Finset.disjoint_left.mp hRa_disj_Sb (hBRa hx)
            simpa [Sb, mem_vecSupp] using this)
          linarith
      have hpiece_disj : ∀ A1 A2 : Finset (Fin n), A1 ⊆ {p, q} → A2 ⊆ {p, q} → A1 ≠ A2 →
          Disjoint (piece A1) (piece A2) := by
        intro A1 A2 hA1 hA2 hne
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rcases Finset.mem_image.mp hT1 with ⟨⟨B1, C1⟩, hBC1, rfl⟩
        rcases Finset.mem_image.mp hT2 with ⟨⟨B2, C2⟩, hBC2, hEq⟩
        rw [Finset.mem_product] at hBC1 hBC2
        have hB1 : B1 ⊆ Ra := Finset.mem_powerset.mp (Finset.mem_filter.mp hBC1.1).1
        have hC1 : C1 ⊆ Rb := Finset.mem_powerset.mp (Finset.mem_filter.mp hBC1.2).1
        have hB2 : B2 ⊆ Ra := Finset.mem_powerset.mp (Finset.mem_filter.mp hBC2.1).1
        have hC2 : C2 ⊆ Rb := Finset.mem_powerset.mp (Finset.mem_filter.mp hBC2.2).1
        apply hne
        ext x
        have h1 : x ∈ (A1 ∪ B1 ∪ C1) ∩ {p, q} ↔ x ∈ A1 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(hx1 | hxB) | hxC, hxI⟩
            · exact hx1
            · exact absurd hxI (Finset.mem_sdiff.mp (hB1 hxB)).2
            · exact absurd hxI (Finset.mem_sdiff.mp (hC1 hxC)).2
          · intro hx1; exact ⟨Or.inl (Or.inl hx1), hA1 hx1⟩
        have h2 : x ∈ (A2 ∪ B2 ∪ C2) ∩ {p, q} ↔ x ∈ A2 := by
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨(hx2 | hxB) | hxC, hxI⟩
            · exact hx2
            · exact absurd hxI (Finset.mem_sdiff.mp (hB2 hxB)).2
            · exact absurd hxI (Finset.mem_sdiff.mp (hC2 hxC)).2
          · intro hx2; exact ⟨Or.inl (Or.inl hx2), hA2 hx2⟩
        rw [← h1, ← h2, hEq]
      -- Combine the 4 pieces: ∅, {p}, {q}, {p, q}
      have hZab_ge : (piece ∅).card + (piece {p}).card + (piece {q}).card + (piece {p, q}).card ≤
          Zab.card := by
        have hsub : piece ∅ ∪ piece {p} ∪ piece {q} ∪ piece {p, q} ⊆ Zab :=
          Finset.union_subset (Finset.union_subset (Finset.union_subset
            (hpiece_sub ∅ (Finset.empty_subset _))
            (hpiece_sub {p} (by simp)))
            (hpiece_sub {q} (by simp)))
            (hpiece_sub {p, q} (Subset.refl _))
        have hne_s : ∀ {A B : Finset (Fin n)} {x : Fin n}, x ∈ B → x ∉ A → A ≠ B := fun hxB hxA h => hxA (h ▸ hxB)
        have hd0p : Disjoint (piece ∅) (piece {p}) := hpiece_disj _ _ (by simp) (by simp) (hne_s (x := p) (by simp) (by simp))
        have hd0q : Disjoint (piece ∅) (piece {q}) := hpiece_disj _ _ (by simp) (by simp) (hne_s (x := q) (by simp) (by simp))
        have hd0pq : Disjoint (piece ∅) (piece {p, q}) := hpiece_disj _ _ (by simp) (Subset.refl _) (hne_s (x := p) (by simp) (by simp))
        have hdpq : Disjoint (piece {p}) (piece {q}) := hpiece_disj _ _ (by simp) (by simp) (hne_s (x := q) (by simp) (by simp [hpq.symm]))
        have hdppq : Disjoint (piece {p}) (piece {p, q}) := hpiece_disj _ _ (by simp) (Subset.refl _) (hne_s (x := q) (by simp) (by simp [hpq.symm]))
        have hdqpq : Disjoint (piece {q}) (piece {p, q}) := hpiece_disj _ _ (by simp) (Subset.refl _) (hne_s (x := p) (by simp) (by simp [hpq]))
        calc (piece ∅).card + (piece {p}).card + (piece {q}).card + (piece {p, q}).card
            = (piece ∅ ∪ piece {p} ∪ piece {q} ∪ piece {p, q}).card := by
              rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
              · exact hd0p
              · exact Finset.disjoint_union_left.mpr ⟨hd0q, hdpq⟩
              · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd0pq, hdppq⟩, hdqpq⟩
          _ ≤ Zab.card := Finset.card_le_card hsub
      rw [hpiece_card ∅ (by simp), hpiece_card {p} (by simp),
          hpiece_card {q} (by simp), hpiece_card {p, q} (Subset.refl _)] at hZab_ge
      simp only [Finset.sum_empty, neg_zero, Finset.sum_singleton, Finset.sum_pair hpq,
        ← hua_eq, hub_neg, neg_add_cancel, add_neg_cancel] at hZab_ge
      have hneg_ubq : -ub q = ub p := by linarith
      have hnn_ubq : - -ub q = -ub p := by linarith
      rw [hnn_ubq, hneg_ubq] at hZab_ge
      change 8 * Zab.card ≥ 2 ^ (Sa ∪ Sb).card
      -- Lower-bound Ca and Cb!
      have hCa0 : 1 ≤ (Ca 0).card := Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty⟩⟩
      have hCb0_1 : 1 ≤ (Cb 0).card := Finset.card_pos.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty⟩⟩
      -- Every element of Ra has value -ua p (because ua p = ua q fills the entire same-sign class of size 2!)
      have hRa_val : ∀ x ∈ Ra, ua x = -ua p := by
        intro x hx
        have hxSa : x ∈ Sa := hRa_sub hx
        have hxne : x ≠ p ∧ x ≠ q := by
          have := (Finset.mem_sdiff.mp hx).2; simpa using this
        rcases canonical_abs_one hua hpSa with hp1 | hp_1
        · -- ua p = ua q = 1, so {p, q} = hua.pos_set; thus x ∈ hua.neg_set and ua x = -1 = -ua p
          have hsub : {p, q} ⊆ hua.pos_set := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            have huz : ua z = 1 := by rcases hz with rfl | rfl; exact hp1; exact hua_eq.symm.trans hp1
            by_contra hnot
            have hv := hua.val_eq z
            simp only [hnot, if_false] at hv
            split_ifs at hv <;> first | contradiction | linarith
          have hPeq : hua.pos_set = {p, q} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [hua.pos_card, Finset.card_pair hpq])).symm
          have hxnotP : x ∉ hua.pos_set := by rw [hPeq]; simp [hxne.1, hxne.2]
          have hxN : x ∈ hua.neg_set := by
            have hxU : x ∈ hua.pos_set ∪ hua.neg_set := by
              have hsupp := canonical_supp hua
              exact hsupp ▸ hxSa
            exact (Finset.mem_union.mp hxU).resolve_left hxnotP
          rw [hua.val_eq x, hp1]; simp [hxnotP, hxN]
        · -- ua p = ua q = -1, so {p, q} = hua.neg_set; thus x ∈ hua.pos_set and ua x = 1 = -ua p
          have hsub : {p, q} ⊆ hua.neg_set := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            have huz : ua z = -1 := by rcases hz with rfl | rfl; exact hp_1; exact hua_eq.symm.trans hp_1
            by_contra hnot
            have hv := hua.val_eq z
            simp only [hnot, if_false] at hv
            split_ifs at hv <;> first | contradiction | linarith
          have hle2 : hua.neg_set.card ≤ 2 := by rcases hua.neg_card with h | h <;> omega
          have hNeq : hua.neg_set = {p, q} :=
            (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpq]; exact hle2)).symm
          have hxnotN : x ∉ hua.neg_set := by rw [hNeq]; simp [hxne.1, hxne.2]
          have hxP : x ∈ hua.pos_set := by
            have hxU : x ∈ hua.pos_set ∪ hua.neg_set := by
              have hsupp := canonical_supp hua
              exact hsupp ▸ hxSa
            exact (Finset.mem_union.mp hxU).resolve_right hxnotN
          rw [hua.val_eq x, hp_1]; simp [hxP]
      have hRa_card : Ra.card = Sa.card - 2 := by
        have hsub : {p, q} ⊆ Sa := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff hsub, Finset.card_pair hpq]
      have hRb_card : Rb.card = Sb.card - 2 := by
        have hsub : {p, q} ⊆ Sb := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff hsub, Finset.card_pair hpq]
      have hUab_card : (Sa ∪ Sb).card = 2 + Ra.card + Rb.card := by
        have h1 := Finset.card_union_add_card_inter Sa Sb
        rw [hIab, Finset.card_pair hpq] at h1
        have hSa2 : 2 ≤ Sa.card := by
          have : ({p, q} : Finset (Fin n)) ⊆ Sa := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact (Finset.card_pair hpq) ▸ Finset.card_le_card this
        have hSb2 : 2 ≤ Sb.card := by
          have : ({p, q} : Finset (Fin n)) ⊆ Sb := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          exact (Finset.card_pair hpq) ▸ Finset.card_le_card this
        omega
      -- Ca (-ua p) contains every singleton {x} for x ∈ Ra, so (Ca (-ua p)).card ≥ Ra.card!
      have hCa1 : Ra.card ≤ (Ca (-ua p)).card := by
        have hsub : Ra.image (fun x => ({x} : Finset (Fin n))) ⊆ Ca (-ua p) := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨x, hx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
            by rw [Finset.sum_singleton, hRa_val x hx]⟩
        calc Ra.card = (Ra.image (fun x => ({x} : Finset (Fin n)))).card :=
              (Finset.card_image_of_injective _ Finset.singleton_injective).symm
          _ ≤ (Ca (-ua p)).card := Finset.card_le_card hsub
      -- If Ra.card = 2, Ca (-(ua p + ua p)) contains Ra itself!
      have hCa2 : Ra.card = 2 → 1 ≤ (Ca (-(ua p + ua p))).card := by
        intro h2
        apply Finset.card_pos.mpr
        refine ⟨Ra, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), ?_⟩⟩
        calc ∑ x ∈ Ra, ua x = ∑ _x ∈ Ra, (-ua p) := Finset.sum_congr rfl (fun x hx => hRa_val x hx)
          _ = (Ra.card : ℝ) * (-ua p) := by simp
          _ = -(ua p + ua p) := by rw [h2]; push_cast; ring
      -- For ub: ub p = -ub q, so one of {p, q} is in pos_set and one is in neg_set!
      -- Thus Rb has 1 element in pos_set (if |Sb|=3) or 1 in pos_set and 1 in neg_set (if |Sb|=4).
      have hSb_cases : Sb.card = 3 ∨ Sb.card = 4 := by
        have h := canonical_supp hub
        have hc : Sb.card = hub.pos_set.card + hub.neg_set.card := by
          simp only [Sb, h, Finset.card_union_of_disjoint hub.disj]
        have hp := hub.pos_card
        rcases hub.neg_card with h1 | h2 <;> [left; right] <;> omega
      have hSa_cases : Sa.card = 3 ∨ Sa.card = 4 := by
        have h := canonical_supp hua
        have hc : Sa.card = hua.pos_set.card + hua.neg_set.card := by
          simp only [Sa, h, Finset.card_union_of_disjoint hua.disj]
        have hp := hua.pos_card
        rcases hua.neg_card with h1 | h2 <;> [left; right] <;> omega
      rcases hSb_cases with hSb3 | hSb4
      · -- |Rb| = 1, say Rb = {r}, with ub r = 1 (since {p,q} already used the unique -1 in neg_set!)
        have hRb1 : Rb.card = 1 := by omega
        rcases Finset.card_eq_one.mp hRb1 with ⟨r, hRb_eq⟩
        have hr_in : r ∈ Rb := by rw [hRb_eq]; simp
        have hsum_neg : (Cb (-ub p)).card + (Cb (ub p)).card ≥ 1 := by
          have hr_abs : ub r = 1 ∨ ub r = -1 := canonical_abs_one hub (hRb_sub hr_in)
          have hp_abs : ub p = 1 ∨ ub p = -1 := canonical_abs_one hub hpSb
          rcases hr_abs with hr1 | hr_1 <;> rcases hp_abs with hp1 | hp_1
          · have hmem : ({r} : Finset (Fin n)) ∈ Cb (ub p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr_in),
                by rw [Finset.sum_singleton, hr1, hp1]⟩
            have := Finset.card_pos.mpr ⟨{r}, hmem⟩; omega
          · have hmem : ({r} : Finset (Fin n)) ∈ Cb (-ub p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr_in),
                by rw [Finset.sum_singleton, hr1, hp_1]; norm_num⟩
            have := Finset.card_pos.mpr ⟨{r}, hmem⟩; omega
          · have hmem : ({r} : Finset (Fin n)) ∈ Cb (-ub p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr_in),
                by rw [Finset.sum_singleton, hr_1, hp1]⟩
            have := Finset.card_pos.mpr ⟨{r}, hmem⟩; omega
          · have hmem : ({r} : Finset (Fin n)) ∈ Cb (ub p) :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr_in),
                by rw [Finset.sum_singleton, hr_1, hp_1]⟩
            have := Finset.card_pos.mpr ⟨{r}, hmem⟩; omega
        rcases hSa_cases with hSa3 | hSa4
        · have hRa1 : Ra.card = 1 := by omega
          rw [hUab_card, hRa1, hRb1]
          have h00 : 1 ≤ (Ca 0).card * (Cb 0).card := Nat.mul_le_mul hCa0 hCb0_1
          have hCa1' : 1 ≤ (Ca (-ua p)).card := by omega
          have hprod_ge : 1 ≤ (Ca (-ua p)).card * (Cb (-ub p)).card + (Ca (-ua p)).card * (Cb (ub p)).card := by
            rw [← mul_add]; exact Nat.mul_le_mul hCa1' hsum_neg
          omega
        · have hRa2 : Ra.card = 2 := by omega
          have hCa2' := hCa2 hRa2
          rw [hUab_card, hRa2, hRb1]
          have h00 : 1 ≤ (Ca 0).card * (Cb 0).card := Nat.mul_le_mul hCa0 hCb0_1
          have h20 : 1 ≤ (Ca (-(ua p + ua p))).card * (Cb 0).card := Nat.mul_le_mul hCa2' hCb0_1
          have hCa1' : 2 ≤ (Ca (-ua p)).card := by omega
          have hprod_ge : 2 ≤ (Ca (-ua p)).card * (Cb (-ub p)).card + (Ca (-ua p)).card * (Cb (ub p)).card := by
            rw [← mul_add]; exact Nat.mul_le_mul hCa1' hsum_neg
          omega
      · -- |Rb| = 2, with one +1 and one -1!
        have hRb2 : Rb.card = 2 := by omega
        rcases Finset.card_eq_two.mp hRb2 with ⟨r1, r2, hr12, hRb_eq⟩
        have hr1_in : r1 ∈ Rb := by rw [hRb_eq]; simp
        have hr2_in : r2 ∈ Rb := by rw [hRb_eq]; simp
        -- Show ub r1 + ub r2 = 0 (since sum of ub over Sb is 0, and ub p + ub q = 0!)
        have hSb_sum0 : ∑ x ∈ Sb, ub x = 0 := by
          dsimp only [Sb]; rw [canonical_supp hub, Finset.sum_union hub.disj]
          have hPsum : ∑ x ∈ hub.pos_set, ub x = 2 := by
            calc ∑ x ∈ hub.pos_set, ub x = ∑ _x ∈ hub.pos_set, (1 : ℝ) :=
                  Finset.sum_congr rfl (fun x hx => by rw [hub.val_eq x]; simp [hx])
              _ = 2 := by simp [hub.pos_card]
          have hNsum : ∑ x ∈ hub.neg_set, ub x = -2 := by
            have hn2 : hub.neg_set.card = 2 := by
              have h := canonical_supp hub
              have hp := hub.pos_card
              have hc : Sb.card = hub.pos_set.card + hub.neg_set.card := by
                simp only [Sb, h, Finset.card_union_of_disjoint hub.disj]
              omega
            calc ∑ x ∈ hub.neg_set, ub x = ∑ _x ∈ hub.neg_set, (-1 : ℝ) :=
                  Finset.sum_congr rfl (fun x hx => by
                    have hnotP : x ∉ hub.pos_set := Finset.disjoint_right.mp hub.disj hx
                    rw [hub.val_eq x]; simp [hnotP, hx])
              _ = -2 := by simp [hn2]
          linarith
        have hRb_sum0 : ub r1 + ub r2 = 0 := by
          have hsub : {p, q} ⊆ Sb := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          have hsplit := Finset.sum_sdiff hsub (f := ub)
          change (∑ x ∈ Rb, ub x) + ∑ x ∈ {p, q}, ub x = ∑ x ∈ Sb, ub x at hsplit
          rw [hRb_eq, Finset.sum_pair hr12, Finset.sum_pair hpq, hSb_sum0] at hsplit
          linarith
        have hCb0_2 : 2 ≤ (Cb 0).card := by
          have hmem1 : (∅ : Finset (Fin n)) ∈ Cb 0 :=
            Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty⟩
          have hmem2 : ({r1, r2} : Finset (Fin n)) ∈ Cb 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rw [hRb_eq]),
              by rw [Finset.sum_pair hr12, hRb_sum0]⟩
          have hsub : ({∅, {r1, r2}} : Finset (Finset (Fin n))) ⊆ Cb 0 := by
            intro T hT; simp at hT; rcases hT with rfl | rfl <;> assumption
          calc 2 = ({∅, {r1, r2}} : Finset (Finset (Fin n))).card :=
                (Finset.card_pair (Finset.insert_ne_empty r1 {r2}).symm).symm
            _ ≤ (Cb 0).card := Finset.card_le_card hsub
        have hCb_pos : 1 ≤ (Cb (ub p)).card ∧ 1 ≤ (Cb (-ub p)).card := by
          have hr1_abs := canonical_abs_one hub (hRb_sub hr1_in)
          have hp_abs := canonical_abs_one hub hpSb
          rcases hr1_abs with hr1_1 | hr1_m1 <;> rcases hp_abs with hp1 | hp_m1
          · exact ⟨Finset.card_pos.mpr ⟨{r1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr1_in), by rw [Finset.sum_singleton, hr1_1, hp1]⟩⟩,
                   Finset.card_pos.mpr ⟨{r2}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr2_in), by rw [Finset.sum_singleton]; linarith⟩⟩⟩
          · exact ⟨Finset.card_pos.mpr ⟨{r2}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr2_in), by rw [Finset.sum_singleton]; linarith⟩⟩,
                   Finset.card_pos.mpr ⟨{r1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr1_in), by rw [Finset.sum_singleton, hr1_1, hp_m1]; norm_num⟩⟩⟩
          · exact ⟨Finset.card_pos.mpr ⟨{r2}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr2_in), by rw [Finset.sum_singleton]; linarith⟩⟩,
                   Finset.card_pos.mpr ⟨{r1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr1_in), by rw [Finset.sum_singleton, hr1_m1, hp1]⟩⟩⟩
          · exact ⟨Finset.card_pos.mpr ⟨{r1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr1_in), by rw [Finset.sum_singleton, hr1_m1, hp_m1]⟩⟩,
                   Finset.card_pos.mpr ⟨{r2}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hr2_in), by rw [Finset.sum_singleton]; linarith⟩⟩⟩
        rcases hSa_cases with hSa3 | hSa4
        · have hRa1 : Ra.card = 1 := by omega
          rw [hUab_card, hRa1, hRb2]
          have h00 : 2 ≤ (Ca 0).card * (Cb 0).card := Nat.mul_le_mul hCa0 hCb0_2
          have hCa1' : 1 ≤ (Ca (-ua p)).card := by omega
          have h11 : 1 ≤ (Ca (-ua p)).card * (Cb (-ub p)).card := Nat.mul_le_mul hCa1' hCb_pos.2
          have h12 : 1 ≤ (Ca (-ua p)).card * (Cb (ub p)).card := Nat.mul_le_mul hCa1' hCb_pos.1
          omega
        · have hRa2 : Ra.card = 2 := by omega
          have hCa2' := hCa2 hRa2
          rw [hUab_card, hRa2, hRb2]
          have h00 : 2 ≤ (Ca 0).card * (Cb 0).card := Nat.mul_le_mul hCa0 hCb0_2
          have h20 : 2 ≤ (Ca (-(ua p + ua p))).card * (Cb 0).card := Nat.mul_le_mul hCa2' hCb0_2
          have hCa1' : 2 ≤ (Ca (-ua p)).card := by omega
          have h11 : 2 ≤ (Ca (-ua p)).card * (Cb (-ub p)).card := Nat.mul_le_mul hCa1' hCb_pos.2
          have h12 : 2 ≤ (Ca (-ua p)).card * (Cb (ub p)).card := Nat.mul_le_mul hCa1' hCb_pos.1
          omega
    -- Now dispatch on whether u2 p = u2 q or u2 p = -u2 q!
    have h2p := canonical_abs_one hu2 (Finset.mem_inter.mp hpI).1
    have h2q := canonical_abs_one hu2 (Finset.mem_inter.mp hqI).1
    have h3p := canonical_abs_one hu3 (Finset.mem_inter.mp hpI).2
    have h3q := canonical_abs_one hu3 (Finset.mem_inter.mp hqI).2
    by_cases h2eq : u2 p = u2 q
    · have h3neg : u3 p = -u3 q := by
        rcases h2p with h | h <;> rcases h3p with h' | h' <;> rcases h3q with h'' | h'' <;> nlinarith
      exact hhelper u2 u3 hu2 hu3 hI_eq h2eq h3neg
    · have h2neg : u2 p = -u2 q := by
        rcases h2p with h | h <;> rcases h2q with h' | h'
        · exact absurd (h.trans h'.symm) h2eq
        · linarith
        · linarith
        · exact absurd (h.trans h'.symm) h2eq
      have h3eq : u3 p = u3 q := by
        rcases h2p with h | h <;> rcases h3p with h' | h' <;> rcases h3q with h'' | h'' <;> nlinarith
      have hI_sym : S3 ∩ S2 = {p, q} := by rw [Finset.inter_comm]; exact hI_eq
      have hres := hhelper u3 u2 hu3 hu2 hI_sym h3eq h2neg
      have hUcomm : S3 ∪ S2 = S2 ∪ S3 := Finset.union_comm S3 S2
      have hZcomm : (S3 ∪ S2).powerset.filter (fun T => (∑ x ∈ T, u3 x = 0) ∧ (∑ x ∈ T, u2 x = 0)) = Z := by
        rw [hUcomm]; apply Finset.filter_congr; intro T _; exact and_comm
      rwa [hZcomm, hUcomm] at hres
  · -- Case 3: Overlap |I| = 4 (both S2 = S3 = I of size 4)
    have hI4 : I.card = 4 := by omega
    have hS2_4 : S2.card = 4 := by
      have : I.card ≤ S2.card := Finset.card_le_card Finset.inter_subset_left; omega
    have hS3_4 : S3.card = 4 := by
      have : I.card ≤ S3.card := Finset.card_le_card Finset.inter_subset_right; omega
    have hIS2 : I = S2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hIS3 : I = S3 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hUeq : U = S2 := by simp only [U, ← hIS2, ← hIS3, Finset.union_idempotent]
    have hU4 : U.card = 4 := by rw [hUeq, hS2_4]
    -- Split S2 = hu2.pos_set ∪ hu2.neg_set; on each pair, u3 must have one +1 and one -1!
    have hP2 : hu2.pos_set.card = 2 := hu2.pos_card
    have hN2 : hu2.neg_set.card = 2 := by
      have h := canonical_supp hu2
      have hc : S2.card = hu2.pos_set.card + hu2.neg_set.card := by
        simp only [S2, h, Finset.card_union_of_disjoint hu2.disj]
      omega
    rcases Finset.card_eq_two.mp hP2 with ⟨a, b, hab, hP2_eq⟩
    rcases Finset.card_eq_two.mp hN2 with ⟨c, d, hcd, hN2_eq⟩
    have ha_in : a ∈ S2 := by dsimp only [S2]; rw [canonical_supp hu2, hP2_eq]; simp
    have hb_in : b ∈ S2 := by dsimp only [S2]; rw [canonical_supp hu2, hP2_eq]; simp
    have hc_in : c ∈ S2 := by dsimp only [S2]; rw [canonical_supp hu2, hN2_eq]; simp
    have hd_in : d ∈ S2 := by dsimp only [S2]; rw [canonical_supp hu2, hN2_eq]; simp
    have hac : a ≠ c := fun h => (Finset.disjoint_left.mp hu2.disj) (a := a) (by rw [hP2_eq]; simp) (by rw [hN2_eq, h]; simp)
    have had : a ≠ d := fun h => (Finset.disjoint_left.mp hu2.disj) (a := a) (by rw [hP2_eq]; simp) (by rw [hN2_eq, h]; simp)
    have hbc : b ≠ c := fun h => (Finset.disjoint_left.mp hu2.disj) (a := b) (by rw [hP2_eq]; simp) (by rw [hN2_eq, h]; simp)
    have hbd : b ≠ d := fun h => (Finset.disjoint_left.mp hu2.disj) (a := b) (by rw [hP2_eq]; simp) (by rw [hN2_eq, h]; simp)
    have hS2_eq : S2 = {a, b, c, d} := by dsimp only [S2]; rw [canonical_supp hu2, hP2_eq, hN2_eq]; ext x; simp; tauto
    have h2a : u2 a = 1 := by rw [hu2.val_eq, hP2_eq]; simp
    have h2b : u2 b = 1 := by rw [hu2.val_eq, hP2_eq]; simp
    have h2c : u2 c = -1 := by
      have : c ∉ hu2.pos_set := by rw [hP2_eq]; simp [hac.symm, hbc.symm]
      rw [hu2.val_eq, hN2_eq]; simp [this]
    have h2d : u2 d = -1 := by
      have : d ∉ hu2.pos_set := by rw [hP2_eq]; simp [had.symm, hbd.symm]
      rw [hu2.val_eq, hN2_eq]; simp [this]
    -- u3 has sum 0 on S3 = S2 = {a,b,c,d}, and dot u2 u3 = u3 a + u3 b - u3 c - u3 d = 0
    have hS3_eq : S3 = {a, b, c, d} := by rw [← hIS3, hIS2, hS2_eq]
    have h3sum0 : u3 a + u3 b + u3 c + u3 d = 0 := by
      have hN3 : hu3.neg_set.card = 2 := by
        have h := canonical_supp hu3
        have hp3 := hu3.pos_card
        have hc : S3.card = hu3.pos_set.card + hu3.neg_set.card := by
          simp only [S3, h, Finset.card_union_of_disjoint hu3.disj]
        omega
      have htot : ∑ x ∈ S3, u3 x = 0 := by
        dsimp only [S3]; rw [canonical_supp hu3, Finset.sum_union hu3.disj]
        have hP : ∑ x ∈ hu3.pos_set, u3 x = 2 := by
          calc ∑ x ∈ hu3.pos_set, u3 x = ∑ _x ∈ hu3.pos_set, (1 : ℝ) :=
                Finset.sum_congr rfl (fun x hx => by rw [hu3.val_eq]; simp [hx])
            _ = 2 := by simp [hu3.pos_card]
        have hN : ∑ x ∈ hu3.neg_set, u3 x = -2 := by
          calc ∑ x ∈ hu3.neg_set, u3 x = ∑ _x ∈ hu3.neg_set, (-1 : ℝ) :=
                Finset.sum_congr rfl (fun x hx => by
                  have hnotP : x ∉ hu3.pos_set := Finset.disjoint_right.mp hu3.disj hx
                  rw [hu3.val_eq]; simp [hnotP, hx])
            _ = -2 := by simp [hN3]
        linarith
      rw [hS3_eq, Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd] at htot
      linarith
    have hdot_abcd : u3 a + u3 b - u3 c - u3 d = 0 := by
      rw [hdot_eq, hIS2, hS2_eq,
          Finset.sum_insert (by simp [hab, hac, had]),
          Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd,
          h2a, h2b, h2c, h2d] at horth
      linarith
    have h3ab : u3 a + u3 b = 0 := by linarith
    have h3cd : u3 c + u3 d = 0 := by linarith
    have h3a := canonical_abs_one hu3 (x := a) (by dsimp only [S3] at hS3_eq; rw [hS3_eq]; simp)
    have h3c := canonical_abs_one hu3 (x := c) (by dsimp only [S3] at hS3_eq; rw [hS3_eq]; simp)
    -- Exhibit 4 distinct elements of Z: ∅, {a,b,c,d}, and the two matching pairs!
    have hZ_ge4 : 4 ≤ Z.card := by
      have hcard4_from : ∀ (p1 p2 : Finset (Fin n)),
          p1 ∈ Z → p2 ∈ Z → p1 ≠ ∅ → p2 ≠ ∅ →
          p1 ≠ {a, b, c, d} → p2 ≠ {a, b, c, d} → p1 ≠ p2 → 4 ≤ Z.card := by
        intro p1 p2 hp1 hp2 hp10 hp20 hp14 hp24 hp12
        have h0 : (∅ : Finset (Fin n)) ∈ Z :=
          Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, Finset.sum_empty, Finset.sum_empty⟩
        have hall : ({a, b, c, d} : Finset (Fin n)) ∈ Z := by
          rw [Finset.mem_filter, Finset.mem_powerset, hUeq, hS2_eq]
          refine ⟨Subset.refl _, ?_, ?_⟩
          · rw [Finset.sum_insert (by simp [hab, hac, had]),
                Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd,
                h2a, h2b, h2c, h2d]; norm_num
          · rw [Finset.sum_insert (by simp [hab, hac, had]),
                Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; linarith
        have hsub : ({∅, {a, b, c, d}, p1, p2} : Finset (Finset (Fin n))) ⊆ Z := by
          intro T hT; simp only [Finset.mem_insert, Finset.mem_singleton] at hT
          rcases hT with rfl | rfl | rfl | rfl <;> assumption
        have hc4 : ({∅, {a, b, c, d}, p1, p2} : Finset (Finset (Fin n))).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hp12]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hp14.symm, hp24.symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(Finset.insert_ne_empty a {b, c, d}).symm, hp10.symm, hp20.symm⟩
        exact hc4 ▸ Finset.card_le_card hsub
      by_cases h3ac : u3 a + u3 c = 0
      · have h3bd : u3 b + u3 d = 0 := by linarith
        apply hcard4_from {a, c} {b, d}
        · rw [Finset.mem_filter, Finset.mem_powerset, hUeq, hS2_eq]
          exact ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp,
            by rw [Finset.sum_pair hac, h2a, h2c]; norm_num,
            by rw [Finset.sum_pair hac]; linarith⟩
        · rw [Finset.mem_filter, Finset.mem_powerset, hUeq, hS2_eq]
          exact ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp,
            by rw [Finset.sum_pair hbd, h2b, h2d]; norm_num,
            by rw [Finset.sum_pair hbd]; linarith⟩
        · exact Finset.insert_ne_empty a {c}
        · exact Finset.insert_ne_empty b {d}
        · intro h
          have hb_mem : b ∈ ({a, c} : Finset (Fin n)) := h.symm ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
          rcases hb_mem with h1 | h2
          · exact hab h1.symm
          · exact hbc h2
        · intro h
          have ha_mem : a ∈ ({b, d} : Finset (Fin n)) := h.symm ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with h1 | h2
          · exact hab h1
          · exact had h2
        · intro h
          have ha_mem : a ∈ ({b, d} : Finset (Fin n)) := h ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with h1 | h2
          · exact hab h1
          · exact had h2
      · have h3ad : u3 a + u3 d = 0 := by
          rcases h3a with h | h <;> rcases h3c with h' | h'
          · linarith
          · exact absurd (by linarith) h3ac
          · exact absurd (by linarith) h3ac
          · linarith
        have h3bc : u3 b + u3 c = 0 := by linarith
        apply hcard4_from {a, d} {b, c}
        · rw [Finset.mem_filter, Finset.mem_powerset, hUeq, hS2_eq]
          exact ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp,
            by rw [Finset.sum_pair had, h2a, h2d]; norm_num,
            by rw [Finset.sum_pair had]; linarith⟩
        · rw [Finset.mem_filter, Finset.mem_powerset, hUeq, hS2_eq]
          exact ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp,
            by rw [Finset.sum_pair hbc, h2b, h2c]; norm_num,
            by rw [Finset.sum_pair hbc]; linarith⟩
        · exact Finset.insert_ne_empty a {d}
        · exact Finset.insert_ne_empty b {c}
        · intro h
          have hb_mem : b ∈ ({a, d} : Finset (Fin n)) := h.symm ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
          rcases hb_mem with h1 | h2
          · exact hab h1.symm
          · exact hbd h2
        · intro h
          have ha_mem : a ∈ ({b, c} : Finset (Fin n)) := h.symm ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with h1 | h2
          · exact hab h1
          · exact hac h2
        · intro h
          have ha_mem : a ∈ ({b, c} : Finset (Fin n)) := h ▸ (by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with h1 | h2
          · exact hab h1
          · exact hac h2
    change 8 * Z.card ≥ 2 ^ U.card; rw [hU4]; omega

/-- **Orthogonal Overlap Lower Bound (Complete for All Type-3/4 Pairs):**
For any two orthogonal vectors `v2, v3` each of type `IsType4Balanced` or `IsType3Mixed`,
`8 * |{b ∈ {0,1}^n : b·v2 = 0 ∧ b·v3 = 0}| ≥ 2^n`. -/
theorem orthogonal_overlap_ge_one_eighth {n : ℕ} {v2 v3 : Fin n → ℝ}
    (hv2 : IsType4Balanced v2 ∨ IsType3Mixed v2)
    (hv3 : IsType4Balanced v3 ∨ IsType3Mixed v3)
    (horth : dot v2 v3 = 0) :
    2 ^ n ≤ 8 * ((boolCubeOn (Fin n)).filter (fun b => dot b v2 = 0 ∧ dot b v3 = 0)).card := by
  rcases isCanonical34_of_type4_or_type3 hv2 with ⟨u2, c2, hc2, rfl, ⟨hu2⟩⟩
  rcases isCanonical34_of_type4_or_type3 hv3 with ⟨u3, c3, hc3, rfl, ⟨hu3⟩⟩
  have horth_u : dot u2 u3 = 0 := by
    have hdot_smul : dot (c2 • u2) (c3 • u3) = c2 * c3 * dot u2 u3 := by
      simp only [dot, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hdot_smul] at horth
    exact (mul_eq_zero.mp horth).resolve_left (mul_ne_zero hc2 hc3)
  let U := vecSupp u2 ∪ vecSupp u3
  have hfilt : (boolCubeOn (Fin n)).filter (fun b => dot b (c2 • u2) = 0 ∧ dot b (c3 • u3) = 0) =
      (boolCubeOn (Fin n)).filter (fun b =>
        (∑ x ∈ U.filter (fun i => b i = 1), u2 x = 0) ∧
        (∑ x ∈ U.filter (fun i => b i = 1), u3 x = 0)) := by
    apply Finset.filter_congr
    intro b hb
    have h1 : dot b (c2 • u2) = c2 * dot b u2 := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 : dot b (c3 • u3) = c3 * dot b u3 := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2, mul_eq_zero, mul_eq_zero]
    simp only [hc2, hc3, false_or]
    rw [dot_bool_eq_sum_filter hb u2 U Finset.subset_union_left,
        dot_bool_eq_sum_filter hb u3 U Finset.subset_union_right]
  have hcard_eq : ((boolCubeOn (Fin n)).filter (fun b =>
      (∑ x ∈ U.filter (fun i => b i = 1), u2 x = 0) ∧
      (∑ x ∈ U.filter (fun i => b i = 1), u3 x = 0))).card =
      (U.powerset.filter (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))).card *
        2 ^ (n - U.card) := by
    convert card_boolCube_filter_on_subset U (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))
  rw [hfilt, hcard_eq]
  have hU_le_n : U.card ≤ n := by
    calc U.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have h2split : 2 ^ U.card * 2 ^ (n - U.card) = 2 ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hU_le_n]
  have hcore := canonical_overlap_on_union hu2 hu3 horth_u
  calc 2 ^ n = 2 ^ U.card * 2 ^ (n - U.card) := h2split.symm
    _ ≤ (8 * (U.powerset.filter (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))).card) *
          2 ^ (n - U.card) := Nat.mul_le_mul_right _ hcore
    _ = 8 * ((U.powerset.filter (fun T => (∑ x ∈ T, u2 x = 0) ∧ (∑ x ∈ T, u3 x = 0))).card *
          2 ^ (n - U.card)) := by ring

/-! ### Three-Hyperplane Coverage Strict Counting (No-Twin Case) -/

/-- **Three-Subspace Strict Counting Theorem (No-Twin Case):**
If `v2, v3, v4` are pairwise orthogonal nonzero vectors, all orthogonal to `v1 > 0`, and
none of `v2, v3, v4` is a twin vector (`c • (e_i - e_j)`), then there exists a nonzero binary
vector `b ∈ {0, 1}^n \ {0}` not orthogonal to any of `v2, v3, v4`. -/
theorem no_twin_three_hyperplane_uncovered {n : ℕ} {v1 v2 v3 v4 : Fin n → ℝ}
    (hv1 : ∀ x, 0 < v1 x)
    (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0) (hv4 : v4 ≠ 0)
    (h12 : dot v2 v1 = 0) (h13 : dot v3 v1 = 0) (h14 : dot v4 v1 = 0)
    (h23 : dot v2 v3 = 0) (h24 : dot v2 v4 = 0) (h34 : dot v3 v4 = 0)
    (hnt2 : ¬ IsTwinVecLO v2) (hnt3 : ¬ IsTwinVecLO v3) (hnt4 : ¬ IsTwinVecLO v4) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧ dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 := by
  let A2 := (boolCubeOn (Fin n)).filter (fun b => dot b v2 = 0)
  let A3 := (boolCubeOn (Fin n)).filter (fun b => dot b v3 = 0)
  let A4 := (boolCubeOn (Fin n)).filter (fun b => dot b v4 = 0)
  have h02 : (0 : Fin n → ℝ) ∈ A2 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h03 : (0 : Fin n → ℝ) ∈ A3 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h04 : (0 : Fin n → ℝ) ∈ A4 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have hcard_cube : (boolCubeOn (Fin n)).card = 2 ^ n := by
    simp [boolCubeOn, Fintype.card_piFinset]
  -- Show (A2 ∪ A3 ∪ A4).card < 2^n
  have hlt : (A2 ∪ A3 ∪ A4).card < 2 ^ n := by
    have hlo2 := littlewood_offord_classification hv1 hv2 h12 hnt2
    have hlo3 := littlewood_offord_classification hv1 hv3 h13 hnt3
    have hlo4 := littlewood_offord_classification hv1 hv4 h14 hnt4
    change 16 * A2.card ≤ 5 * 2 ^ n ∨ (8 * A2.card = 3 * 2 ^ n ∧ _) at hlo2
    change 16 * A3.card ≤ 5 * 2 ^ n ∨ (8 * A3.card = 3 * 2 ^ n ∧ _) at hlo3
    change 16 * A4.card ≤ 5 * 2 ^ n ∨ (8 * A4.card = 3 * 2 ^ n ∧ _) at hlo4
    -- Helper when two of the three are big (say X, Y) and Z is the third
    have htwo_big : ∀ (X Y Z : Finset (Fin n → ℝ)),
        (0 : Fin n → ℝ) ∈ X → (0 : Fin n → ℝ) ∈ Y → (0 : Fin n → ℝ) ∈ Z →
        8 * X.card ≤ 3 * 2 ^ n → 8 * Y.card ≤ 3 * 2 ^ n → 8 * Z.card ≤ 3 * 2 ^ n →
        2 ^ n ≤ 8 * (X ∩ Y).card →
        (X ∪ Y ∪ Z).card < 2 ^ n := by
      intro X Y Z h0X _ h0Z hX hY hZ hXY
      have h1 : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card :=
        Finset.card_union_add_card_inter X Y
      have h2 : (X ∪ Y ∪ Z).card + ((X ∪ Y) ∩ Z).card = (X ∪ Y).card + Z.card :=
        Finset.card_union_add_card_inter (X ∪ Y) Z
      have h0in : 1 ≤ ((X ∪ Y) ∩ Z).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h0X, h0Z⟩⟩
      omega
    -- Helper when at most one is big (two have ≤ 5/16, one has ≤ 3/8 = 6/16)
    have hat_most_one : ∀ (X Y Z : Finset (Fin n → ℝ)),
        (0 : Fin n → ℝ) ∈ X → (0 : Fin n → ℝ) ∈ Y → (0 : Fin n → ℝ) ∈ Z →
        16 * X.card ≤ 6 * 2 ^ n → 16 * Y.card ≤ 5 * 2 ^ n → 16 * Z.card ≤ 5 * 2 ^ n →
        (X ∪ Y ∪ Z).card < 2 ^ n := by
      intro X Y Z h0X h0Y h0Z hX hY hZ
      have h1 : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card :=
        Finset.card_union_add_card_inter X Y
      have h2 : (X ∪ Y ∪ Z).card + ((X ∪ Y) ∩ Z).card = (X ∪ Y).card + Z.card :=
        Finset.card_union_add_card_inter (X ∪ Y) Z
      have h0XY : 1 ≤ (X ∩ Y).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0X, h0Y⟩⟩
      have h0XYZ : 1 ≤ ((X ∪ Y) ∩ Z).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h0X, h0Z⟩⟩
      omega
    have h23_inter : A2 ∩ A3 = (boolCubeOn (Fin n)).filter (fun b => dot b v2 = 0 ∧ dot b v3 = 0) := by
      dsimp only [A2, A3]; rw [Finset.filter_and]
    have h24_inter : A2 ∩ A4 = (boolCubeOn (Fin n)).filter (fun b => dot b v2 = 0 ∧ dot b v4 = 0) := by
      dsimp only [A2, A4]; rw [Finset.filter_and]
    have h34_inter : A3 ∩ A4 = (boolCubeOn (Fin n)).filter (fun b => dot b v3 = 0 ∧ dot b v4 = 0) := by
      dsimp only [A3, A4]; rw [Finset.filter_and]
    have hle38 : ∀ {c : ℕ}, (16 * c ≤ 5 * 2 ^ n ∨ 8 * c = 3 * 2 ^ n) → 8 * c ≤ 3 * 2 ^ n := by
      intro c h; rcases h with h | h <;> omega
    rcases hlo2 with h2s | ⟨h2b, ht2⟩ <;> rcases hlo3 with h3s | ⟨h3b, ht3⟩ <;> rcases hlo4 with h4s | ⟨h4b, ht4⟩
    · exact hat_most_one A2 A3 A4 h02 h03 h04 (by omega) h3s h4s
    · have hperm : A2 ∪ A3 ∪ A4 = A4 ∪ A2 ∪ A3 := by rw [Finset.union_comm (A2 ∪ A3) A4, Finset.union_assoc]
      rw [hperm]; exact hat_most_one A4 A2 A3 h04 h02 h03 (by omega) h2s h3s
    · have hperm : A2 ∪ A3 ∪ A4 = A3 ∪ A2 ∪ A4 := by rw [Finset.union_comm A2 A3]
      rw [hperm]; exact hat_most_one A3 A2 A4 h03 h02 h04 (by omega) h2s h4s
    · have hperm : A2 ∪ A3 ∪ A4 = A3 ∪ A4 ∪ A2 := by rw [Finset.union_assoc, Finset.union_comm A2 (A3 ∪ A4)]
      rw [hperm]
      have hov := orthogonal_overlap_ge_one_eighth ht3 ht4 h34
      rw [← h34_inter] at hov
      exact htwo_big A3 A4 A2 h03 h04 h02 (by omega) (by omega) (by omega) hov
    · exact hat_most_one A2 A3 A4 h02 h03 h04 (by omega) h3s h4s
    · have hperm : A2 ∪ A3 ∪ A4 = A2 ∪ A4 ∪ A3 := by rw [Finset.union_right_comm]
      rw [hperm]
      have hov := orthogonal_overlap_ge_one_eighth ht2 ht4 h24
      rw [← h24_inter] at hov
      exact htwo_big A2 A4 A3 h02 h04 h03 (by omega) (by omega) (by omega) hov
    · have hov := orthogonal_overlap_ge_one_eighth ht2 ht3 h23
      rw [← h23_inter] at hov
      exact htwo_big A2 A3 A4 h02 h03 h04 (by omega) (by omega) (by omega) hov
    · have hov := orthogonal_overlap_ge_one_eighth ht2 ht3 h23
      rw [← h23_inter] at hov
      exact htwo_big A2 A3 A4 h02 h03 h04 (by omega) (by omega) (by omega) hov
  have hdiff_ne : (boolCubeOn (Fin n) \ (A2 ∪ A3 ∪ A4)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : boolCubeOn (Fin n) ⊆ A2 ∪ A3 ∪ A4 := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [hcard_cube] at this
    omega
  rcases hdiff_ne with ⟨b, hb⟩
  rw [Finset.mem_sdiff] at hb
  have hb_cube := hb.1
  have hb_not := hb.2
  simp only [A2, A3, A4, Finset.mem_union, Finset.mem_filter, not_or] at hb_not
  have hne2 : dot b v2 ≠ 0 := fun h => hb_not.1.1 ⟨hb_cube, h⟩
  have hne3 : dot b v3 ≠ 0 := fun h => hb_not.1.2 ⟨hb_cube, h⟩
  have hne4 : dot b v4 ≠ 0 := fun h => hb_not.2 ⟨hb_cube, h⟩
  have hb_ne0 : b ≠ 0 := fun h => hne2 (by simp [h, dot])
  exact ⟨b, hb_cube, hb_ne0, hne2, hne3, hne4⟩

#print axioms card_hyperplane_eq_subset_count
#print axioms card_subset_sum_zero_le_choose
#print axioms choose_middle_le_five_sixteenths
#print axioms littlewood_offord_classification
#print axioms orthogonal_overlap_ge_one_eighth
#print axioms no_twin_three_hyperplane_uncovered

end AguilarBinaryControllability
