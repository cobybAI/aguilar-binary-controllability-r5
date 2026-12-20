import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.HyperplaneCover
import Aguilar.SpectralKraft
import Aguilar.EqualMagSlice

/-!
# Batch 7: Complete Proof of Regime B (t = 1 Twin Pair) for r = 5

Proves `single_twin_r5_controllable`: if `v1 > 0`, `v2` is a twin-pair vector, and `v3, v4, v5`
are nonzero pairwise orthogonal vectors all orthogonal to `v1, v2` with none of `v3, v4, v5`
being a twin-pair vector, then there exists a nonzero binary vector `b ∈ {0,1}^n` avoiding all
five hyperplanes (`b · v1 > 0` and `b · v_m ≠ 0` for `m = 2, 3, 4, 5`).
-/

namespace AguilarBinaryControllability

open Finset BigOperators

/-- Predicate that `v` is a twin-pair vector `c • (e_a - e_b)` with `a ≠ b` and `c ≠ 0`. -/
def IsTwinVec {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ (a b : Fin n) (c : ℝ), a ≠ b ∧ c ≠ 0 ∧ v = c • (stdBasis a - stdBasis b)

/-! ### Finite Combinatorial Overlap Certificates (Checked by `decide`) -/

/-- For all `3/8 × 5/16` equal-magnitude slice configurations, `overlapNum ≥ 1` (never disjoint!). -/
private lemma overlapNum_3_8_5_16_pos :
    ∀ s1 ∈ ([3, 4] : List ℕ), ∀ k1 ∈ ([1, 2] : List ℕ),
      (s1 = 3 → k1 = 1 ∨ k1 = 2) → (s1 = 4 → k1 = 2) →
    ∀ s2 ∈ ([5, 6] : List ℕ), ∀ k2 ∈ ([2, 3] : List ℕ),
      (s2 = 5 → k2 = 2 ∨ k2 = 3) → (s2 = 6 → k2 = 3) →
    ∀ e ∈ List.range (s1 + 1), ∀ d ∈ List.range (s1 + 1 - e),
      1 ≤ overlapNum s1 k1 s2 k2 e d := by
  decide

/-- For all `3/8 × 3/8` equal-magnitude slice configurations, either `8 * overlapNum ≥ 2^(s1+s2-e-d)`,
or `s1 = s2 = 3 ∧ e + d = 3`, or `s1 = s2 = 4 ∧ k1 = k2 = 2 ∧ e + d = 4 ∧ (d = 1 ∨ d = 3)`. -/
private lemma overlapNum_3_8_3_8_dichotomy :
    ∀ p1 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 + 1), ∀ d ∈ List.range (min p1.1 p2.1 + 1 - e),
      2 ^ (p1.1 + p2.1 - (e + d)) ≤ 8 * overlapNum p1.1 p1.2 p2.1 p2.2 e d ∨
      (p1.1 = 3 ∧ p2.1 = 3 ∧ e + d = 3) ∨
      (p1.1 = 4 ∧ p2.1 = 4 ∧ p1.2 = 2 ∧ p2.2 = 2 ∧ e + d = 4 ∧ (d = 1 ∨ d = 3)) := by
  decide

open scoped Classical

/-! ### Helper Lemmas on the Single-Twin Slice -/

private lemma ortho_twin_eq {n : ℕ} {u1 u2 : Fin n} {c : ℝ} (hc : c ≠ 0)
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

private lemma dot_split_twin {n : ℕ} {u1 u2 : Fin n} (h12 : u1 ≠ u2)
    (va vb : Fin n → ℝ) (ha : va u1 = va u2) (hb : vb u1 = vb u2) :
    let R := {x : Fin n // x ≠ u1 ∧ x ≠ u2}
    dot va vb = 2 * va u1 * vb u1 + dot (fun r : R => va r.1) (fun r : R => vb r.1) := by
  intro R
  unfold dot
  let S2 : Finset (Fin n) := {u1, u2}
  rw [← Finset.sum_add_sum_compl S2]
  have hS2 : ∑ x ∈ S2, va x * vb x = 2 * va u1 * vb u1 := by
    rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton, ← ha, ← hb]; ring
  have hcompl : ∑ x ∈ S2ᶜ, va x * vb x = ∑ r : R, va r.1 * vb r.1 := by
    refine Finset.sum_bij (fun x hx => ⟨x, by
        simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact hx⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h; exact congrArg Subtype.val h
    · intro r _
      exact ⟨r.1, by simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]; exact r.2, rfl⟩
    · intro _ _; rfl
  rw [hS2, hcompl]

/-- If `w1, w2 : ι → {-1, 0, 1}` have the same support `S1 = S2`, then
`negSupp w1 + negSupp w2 ≡ D.card (mod 2)` where `D = {r ∈ S1 ∩ S2 | w1 r = -w2 r}`. -/
private lemma negSupp_parity_of_same_supp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w1 w2 : ι → ℝ} (hw1 : IsSignVec w1) (hw2 : IsSignVec w2)
    (hS : vecSupp w1 = vecSupp w2) :
    let D := (vecSupp w1 ∩ vecSupp w2).filter (fun r => w1 r = -w2 r)
    ((negSupp w1).card + (negSupp w2).card) % 2 = D.card % 2 := by
  intro D
  let Q1 := negSupp w1
  let Q2 := negSupp w2
  have hD_symm : D = (Q1 \ Q2) ∪ (Q2 \ Q1) := by
    ext r
    simp only [D, Q1, Q2, negSupp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hr1, hr2⟩, hneg⟩
      have h1ne : w1 r ≠ 0 := mem_vecSupp.mp hr1
      have h2ne : w2 r ≠ 0 := mem_vecSupp.mp hr2
      rcases hw1 r with hm1 | h0 | hp1 <;> rcases hw2 r with hm2 | h0' | hp2
      · exfalso; linarith
      · exact absurd h0' h2ne
      · left; exact ⟨hm1, by linarith⟩
      · exact absurd h0 h1ne
      · exact absurd h0 h1ne
      · exact absurd h0 h1ne
      · right; exact ⟨hm2, by linarith⟩
      · exact absurd h0' h2ne
      · exfalso; linarith
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · have hr1 : r ∈ vecSupp w1 := mem_vecSupp.mpr (by linarith)
        have hr2 : r ∈ vecSupp w2 := by rw [← hS]; exact hr1
        have h2ne : w2 r ≠ 0 := mem_vecSupp.mp hr2
        rcases hw2 r with hm2 | h0 | hp2
        · exact absurd hm2 h2
        · exact absurd h0 h2ne
        · exact ⟨⟨hr1, hr2⟩, by linarith⟩
      · have hr2 : r ∈ vecSupp w2 := mem_vecSupp.mpr (by linarith)
        have hr1 : r ∈ vecSupp w1 := by rw [hS]; exact hr2
        have h1ne : w1 r ≠ 0 := mem_vecSupp.mp hr1
        rcases hw1 r with hm1 | h0 | hp1
        · exact absurd hm1 h1
        · exact absurd h0 h1ne
        · exact ⟨⟨hr1, hr2⟩, by linarith⟩
  have hdisj : Disjoint (Q1 \ Q2) (Q2 \ Q1) := by
    rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hD_card : D.card = (Q1 \ Q2).card + (Q2 \ Q1).card := by
    rw [hD_symm, Finset.card_union_of_disjoint hdisj]
  have h1 : Q1.card = (Q1 \ Q2).card + (Q1 ∩ Q2).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Q1 Q2), Finset.sdiff_union_inter]
  have h2 : Q2.card = (Q2 \ Q1).card + (Q1 ∩ Q2).card := by
    have hcomm : Q2 ∩ Q1 = Q1 ∩ Q2 := Finset.inter_comm Q2 Q1
    rw [← hcomm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Q2 Q1), Finset.sdiff_union_inter]
  dsimp only [Q1, Q2] at hD_card h1 h2
  omega

/-- Dot product of two `{-1, 0, 1}` vectors equals `E.card - D.card`. -/
private lemma dot_signVec_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w1 w2 : ι → ℝ} (hw1 : IsSignVec w1) (hw2 : IsSignVec w2) :
    let E := (vecSupp w1 ∩ vecSupp w2).filter (fun r => w1 r = w2 r)
    let D := (vecSupp w1 ∩ vecSupp w2).filter (fun r => w1 r = -w2 r)
    dot w1 w2 = (E.card : ℝ) - (D.card : ℝ) := by
  intro E D
  let I := vecSupp w1 ∩ vecSupp w2
  have hED_disj : Disjoint E D := by
    rw [Finset.disjoint_left]; intro r hE hD
    simp only [E, D, Finset.mem_filter, Finset.mem_inter] at hE hD
    have hne : w1 r ≠ 0 := mem_vecSupp.mp hE.1.1
    exact hne (by linarith [hE.2, hD.2])
  have hED_union : E ∪ D = I := by
    ext r; simp only [E, D, I, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      rcases hw1 r with hm1 | h0 | hp1 <;> rcases hw2 r with hm2 | h0' | hp2
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
  unfold dot
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← hED_union, Finset.sum_union hED_disj]
    have hE : ∑ r ∈ E, w1 r * w2 r = (E.card : ℝ) := by
      have : (E.card : ℝ) = ∑ _r ∈ E, (1 : ℝ) := by simp
      rw [this]
      apply Finset.sum_congr rfl; intro r hr
      simp only [E, Finset.mem_filter, Finset.mem_inter] at hr
      rcases hw1 r with hm1 | h0 | hp1
      · rw [← hr.2, hm1]; ring
      · exact absurd h0 (mem_vecSupp.mp hr.1.1)
      · rw [← hr.2, hp1]; ring
    have hD : ∑ r ∈ D, w1 r * w2 r = -(D.card : ℝ) := by
      have : -(D.card : ℝ) = ∑ _r ∈ D, (-1 : ℝ) := by simp
      rw [this]
      apply Finset.sum_congr rfl; intro r hr
      simp only [D, Finset.mem_filter, Finset.mem_inter] at hr
      rcases hw2 r with hm2 | h0 | hp2
      · rw [hr.2, hm2]; ring
      · exact absurd h0 (mem_vecSupp.mp hr.1.2)
      · rw [hr.2, hp2]; ring
    rw [hE, hD]; ring
  · intro r _ hr
    simp only [I, Finset.mem_inter, mem_vecSupp, not_and_or, not_not] at hr
    rcases hr with h1 | h2
    · rw [h1, zero_mul]
    · rw [h2, mul_zero]

/-- **3/8 × 3/8 Overlap Bound on the Twin Slice:**
If `va, vb` are orthogonal on `Fin n`, orthogonal to the twin pair `u1, u2`, and their restrictions
to `R = {x ≠ u1, u2}` both achieve density `3/8`, then `8 * (Ha ∩ Hb).card ≥ 2 ^ Fintype.card R`. -/
private lemma twin_slice_overlap_3_8_3_8 {n : ℕ} {u1 u2 : Fin n} (h12 : u1 ≠ u2)
    {va vb : Fin n → ℝ} (ha_eq : va u1 = va u2) (hb_eq : vb u1 = vb u2)
    (horth : dot va vb = 0)
    {ca cb : ℝ} (hca : ca ≠ 0) (hcb : cb ≠ 0)
    {wa wb : {x : Fin n // x ≠ u1 ∧ x ≠ u2} → ℝ}
    (hwa : IsSignVec wa) (hwb : IsSignVec wb)
    {ka kb : ℕ}
    (hva_res : (fun r => va r.1) = ca • wa)
    (hvb_res : (fun r => vb r.1) = cb • wb)
    (hta : -va u1 = ca * ((ka : ℝ) - ((negSupp wa).card : ℝ)))
    (htb : -vb u1 = cb * ((kb : ℝ) - ((negSupp wb).card : ℝ)))
    (hsa : ((vecSupp wa).card = 3 ∧ (ka = 1 ∨ ka = 2)) ∨ ((vecSupp wa).card = 4 ∧ ka = 2))
    (hsb : ((vecSupp wb).card = 3 ∧ (kb = 1 ∨ kb = 2)) ∨ ((vecSupp wb).card = 4 ∧ kb = 2)) :
    let R := {x : Fin n // x ≠ u1 ∧ x ≠ u2}
    let Ha := (boolCubeOn R).filter (fun y => dot (fun r : R => va r.1) y = -va u1)
    let Hb := (boolCubeOn R).filter (fun y => dot (fun r : R => vb r.1) y = -vb u1)
    2 ^ Fintype.card R ≤ 8 * (Ha ∩ Hb).card := by
  intro R Ha Hb
  have hHa : Ha = (boolCubeOn R).filter (fun y => dot wa y = (ka : ℝ) - ((negSupp wa).card : ℝ)) := by
    ext y; simp only [Ha, Finset.mem_filter]; rw [hva_res, hta]
    constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
    · have hlin : dot (ca • wa) y = ca * dot wa y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin] at hd; exact mul_left_cancel₀ hca hd
    · have hlin : dot (ca • wa) y = ca * dot wa y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin, hd]
  have hHb : Hb = (boolCubeOn R).filter (fun y => dot wb y = (kb : ℝ) - ((negSupp wb).card : ℝ)) := by
    ext y; simp only [Hb, Finset.mem_filter]; rw [hvb_res, htb]
    constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
    · have hlin : dot (cb • wb) y = cb * dot wb y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin] at hd; exact mul_left_cancel₀ hcb hd
    · have hlin : dot (cb • wb) y = cb * dot wb y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin, hd]
  rw [hHa, hHb, equal_mag_overlap_card_eq hwa hwb ka kb]
  set S1 := vecSupp wa
  set S2 := vecSupp wb
  set E := (S1 ∩ S2).filter (fun r => wa r = wb r)
  set D := (S1 ∩ S2).filter (fun r => wa r = -wb r)
  have hED_union : E ∪ D = S1 ∩ S2 := by
    ext r; simp only [E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      rcases hwa r with hm1 | h0 | hp1 <;> rcases hwb r with hm2 | h0' | hp2
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
  have hED_disj : Disjoint E D := by
    rw [Finset.disjoint_left]; intro r hE hD
    simp only [E, D, Finset.mem_filter, Finset.mem_inter] at hE hD
    have hne : wa r ≠ 0 := mem_vecSupp.mp hE.1.1
    exact hne (by linarith [hE.2, hD.2])
  have hI_card : (S1 ∩ S2).card = E.card + D.card := by
    rw [← hED_union, Finset.card_union_of_disjoint hED_disj]
  have hED_le1 : E.card + D.card ≤ S1.card := by
    rw [← hI_card]; exact Finset.card_le_card Finset.inter_subset_left
  have hED_le2 : E.card + D.card ≤ S2.card := by
    rw [← hI_card]; exact Finset.card_le_card Finset.inter_subset_right
  have hU_le : S1.card + S2.card - (E.card + D.card) ≤ Fintype.card R := by
    rw [← hI_card, ← Finset.card_union]; exact Finset.card_le_univ _
  -- Extract the integer orthogonality equation: 2 * (q1 - ka) * (q2 - kb) + (E.card - D.card) = 0
  have horth_int : (2 : ℤ) * (((negSupp wa).card : ℤ) - (ka : ℤ)) *
      (((negSupp wb).card : ℤ) - (kb : ℤ)) + ((E.card : ℤ) - (D.card : ℤ)) = 0 := by
    have hsp := dot_split_twin h12 va vb ha_eq hb_eq
    dsimp only at hsp
    rw [horth, hva_res, hvb_res] at hsp
    have hdot_sc : dot (ca • wa) (cb • wb) = ca * cb * dot wa wb := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hdot_sc, dot_signVec_eq_sub hwa hwb] at hsp
    have hva_u1 : va u1 = ca * (((negSupp wa).card : ℝ) - (ka : ℝ)) := by linarith
    have hvb_u1 : vb u1 = cb * (((negSupp wb).card : ℝ) - (kb : ℝ)) := by linarith
    rw [hva_u1, hvb_u1] at hsp
    have hfac : ca * cb * (2 * (((negSupp wa).card : ℝ) - (ka : ℝ)) *
        (((negSupp wb).card : ℝ) - (kb : ℝ)) + ((E.card : ℝ) - (D.card : ℝ))) = 0 := by
      have hsp' : 2 * (ca * (((negSupp wa).card : ℝ) - (ka : ℝ))) *
          (cb * (((negSupp wb).card : ℝ) - (kb : ℝ))) +
          ca * cb * ((E.card : ℝ) - (D.card : ℝ)) = 0 := by
        have hEf : E = (vecSupp wa ∩ vecSupp wb).filter (fun r => wa r = wb r) := by
          ext r; simp [E, S1, S2]
        have hDf : D = (vecSupp wa ∩ vecSupp wb).filter (fun r => wa r = -wb r) := by
          ext r; simp [D, S1, S2]
        rw [hEf, hDf]; exact hsp.symm
      linear_combination hsp'
    have hreal : 2 * (((negSupp wa).card : ℝ) - (ka : ℝ)) *
        (((negSupp wb).card : ℝ) - (kb : ℝ)) + ((E.card : ℝ) - (D.card : ℝ)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hca hcb)
    exact_mod_cast hreal
  -- Apply the finite dichotomy lemma!
  have hp1 : (S1.card, ka) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
    rcases hsa with ⟨h, h1 | h1⟩ | ⟨h, h1⟩ <;> simp [h, h1]
  have hp2 : (S2.card, kb) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
    rcases hsb with ⟨h, h1 | h1⟩ | ⟨h, h1⟩ <;> simp [h, h1]
  have hdich := overlapNum_3_8_3_8_dichotomy (S1.card, ka) hp1 (S2.card, kb) hp2
    E.card (List.mem_range.mpr (by omega))
    D.card (List.mem_range.mpr (by omega))
  dsimp only at hdich
  generalize hov : overlapNum S1.card ka S2.card kb E.card D.card = ov at hdich ⊢
  rcases hdich with hgood | ⟨hs1, hs2, hed3⟩ | ⟨hs1, hs2, hk1, hk2, hed4, hd13⟩
  · have hpow : 2 ^ Fintype.card R = 2 ^ (S1.card + S2.card - (E.card + D.card)) *
        2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card))) := by
      rw [← pow_add, Nat.add_sub_of_le hU_le]
    rw [hpow]
    have hstep : 2 ^ (S1.card + S2.card - (E.card + D.card)) *
            2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card))) ≤
          8 * (ov * 2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card)))) := by
      calc 2 ^ (S1.card + S2.card - (E.card + D.card)) *
              2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card)))
          ≤ (8 * ov) *
              2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card))) :=
            Nat.mul_le_mul_right _ hgood
        _ = 8 * (ov *
              2 ^ (Fintype.card R - (S1.card + S2.card - (E.card + D.card)))) := by ring
    have hE_eq : ∀ (inst : DecidableEq R) (p : DecidablePred (fun r => wa r = wb r)),
        (@Finset.filter R (fun r => wa r = wb r) p (@Inter.inter (Finset R) (@Finset.instInter R inst) S1 S2)).card = E.card := by
      intro inst p; congr 1; ext r; simp only [E, Finset.mem_filter, Finset.mem_inter]
    have hD_eq : ∀ (inst : DecidableEq R) (p : DecidablePred (fun r => wa r = -wb r)),
        (@Finset.filter R (fun r => wa r = -wb r) p (@Inter.inter (Finset R) (@Finset.instInter R inst) S1 S2)).card = D.card := by
      intro inst p; congr 1; ext r; simp only [D, Finset.mem_filter, Finset.mem_inter]
    rw [hE_eq (Classical.decEq _) (Classical.decPred _), hD_eq (Classical.decEq _) (Classical.decPred _), hov]
    exact hstep
  · -- s1 = s2 = 3, e + d = 3: e - d is odd, contradicting 2*(...) + (e - d) = 0!
    exfalso
    set m : ℤ := (((negSupp wa).card : ℤ) - (ka : ℤ)) * (((negSupp wb).card : ℤ) - (kb : ℤ))
    have hm : 2 * m + ((E.card : ℤ) - (D.card : ℤ)) = 0 := by
      have : (2 : ℤ) * (((negSupp wa).card : ℤ) - (ka : ℤ)) * (((negSupp wb).card : ℤ) - (kb : ℤ)) = 2 * m := by
        dsimp only [m]; ring
      linarith
    omega
  · -- s1 = s2 = 4, k1 = k2 = 2, e + d = 4, d ∈ {1, 3}: S1 = S2, parity mod 4 contradiction!
    exfalso
    have hS_eq : S1 = S2 := by
      have h1 : S1 ∩ S2 = S1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S1 ∩ S2 = S2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    have hpar := negSupp_parity_of_same_supp hwa hwb hS_eq
    dsimp only at hpar
    have hDf : (vecSupp wa ∩ vecSupp wb).filter (fun r => wa r = -wb r) = D := by
      ext r; simp [D, S1, S2]
    have hD_odd : D.card % 2 = 1 := by rcases hd13 with h | h <;> omega
    rw [hDf, hD_odd] at hpar
    have h4 : (4 : ℤ) ∣ 2 * (((negSupp wa).card : ℤ) - (ka : ℤ)) *
        (((negSupp wb).card : ℤ) - (kb : ℤ)) := by
      rw [hk1, hk2]; simp only [Nat.cast_ofNat]
      by_cases hq1 : (negSupp wa).card % 2 = 0
      · obtain ⟨m, hm⟩ : ∃ m : ℤ, ((negSupp wa).card : ℤ) - 2 = 2 * m := ⟨((negSupp wa).card / 2 : ℕ) - 1, by omega⟩
        rw [hm]; exact ⟨m * (((negSupp wb).card : ℤ) - 2), by ring⟩
      · have hq2 : (negSupp wb).card % 2 = 0 := by omega
        obtain ⟨m, hm⟩ : ∃ m : ℤ, ((negSupp wb).card : ℤ) - 2 = 2 * m := ⟨((negSupp wb).card / 2 : ℕ) - 1, by omega⟩
        rw [hm]; exact ⟨(((negSupp wa).card : ℤ) - 2) * m, by ring⟩
    obtain ⟨t, ht⟩ := h4
    have h4eq : 4 * t + ((E.card : ℤ) - (D.card : ℤ)) = 0 := by linarith
    rcases hd13 with hd1 | hd3 <;> omega

/-- **3/8 × 5/16 Nonemptiness on the Twin Slice:**
Any `3/8` slice and any `5/16` slice on `R` always intersect in at least 1 point! -/
private lemma twin_slice_3_8_5_16_pos {ι : Type*} [Fintype ι]
    {va vb : ι → ℝ} {ta tb : ℝ}
    {ca cb : ℝ} (hca : ca ≠ 0) (hcb : cb ≠ 0)
    {wa wb : ι → ℝ} (hwa : IsSignVec wa) (hwb : IsSignVec wb)
    {ka kb : ℕ}
    (hva : va = ca • wa) (hvb : vb = cb • wb)
    (hta : ta = ca * ((ka : ℝ) - ((negSupp wa).card : ℝ)))
    (htb : tb = cb * ((kb : ℝ) - ((negSupp wb).card : ℝ)))
    (hsa : ((vecSupp wa).card = 3 ∧ (ka = 1 ∨ ka = 2)) ∨ ((vecSupp wa).card = 4 ∧ ka = 2))
    (hsb : ((vecSupp wb).card = 5 ∧ (kb = 2 ∨ kb = 3)) ∨ ((vecSupp wb).card = 6 ∧ kb = 3)) :
    1 ≤ (((boolCubeOn ι).filter (fun y => dot va y = ta)) ∩
         ((boolCubeOn ι).filter (fun y => dot vb y = tb))).card := by
  have hHa : (boolCubeOn ι).filter (fun y => dot va y = ta) =
      (boolCubeOn ι).filter (fun y => dot wa y = (ka : ℝ) - ((negSupp wa).card : ℝ)) := by
    ext y; simp only [Finset.mem_filter, hva, hta]
    constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
    · have hlin : dot (ca • wa) y = ca * dot wa y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin] at hd; exact mul_left_cancel₀ hca hd
    · have hlin : dot (ca • wa) y = ca * dot wa y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin, hd]
  have hHb : (boolCubeOn ι).filter (fun y => dot vb y = tb) =
      (boolCubeOn ι).filter (fun y => dot wb y = (kb : ℝ) - ((negSupp wb).card : ℝ)) := by
    ext y; simp only [Finset.mem_filter, hvb, htb]
    constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
    · have hlin : dot (cb • wb) y = cb * dot wb y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin] at hd; exact mul_left_cancel₀ hcb hd
    · have hlin : dot (cb • wb) y = cb * dot wb y := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hlin, hd]
  rw [hHa, hHb, equal_mag_overlap_card_eq hwa hwb ka kb]
  set S1 := vecSupp wa
  set S2 := vecSupp wb
  set E := (S1 ∩ S2).filter (fun r => wa r = wb r)
  set D := (S1 ∩ S2).filter (fun r => wa r = -wb r)
  have hED_disj : Disjoint E D := by
    rw [Finset.disjoint_left]; intro r hE hD
    simp only [E, D, Finset.mem_filter, Finset.mem_inter] at hE hD
    have hne : wa r ≠ 0 := mem_vecSupp.mp hE.1.1
    exact hne (by linarith [hE.2, hD.2])
  have hED_union : E ∪ D = S1 ∩ S2 := by
    ext r; simp only [E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      rcases hwa r with hm1 | h0 | hp1 <;> rcases hwb r with hm2 | h0' | hp2
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
  have hED_le1 : E.card + D.card ≤ S1.card := by
    rw [← Finset.card_union_of_disjoint hED_disj, hED_union]
    exact Finset.card_le_card Finset.inter_subset_left
  have hpos := overlapNum_3_8_5_16_pos S1.card (by rcases hsa with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
    ka (by rcases hsa with ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp [h])
    (by intro h; rcases hsa with ⟨_, hk⟩ | ⟨h4, _⟩ <;> [exact hk; omega])
    (by intro h; rcases hsa with ⟨h3, _⟩ | ⟨_, hk⟩ <;> [omega; exact hk])
    S2.card (by rcases hsb with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h])
    kb (by rcases hsb with ⟨_, h | h⟩ | ⟨_, h⟩ <;> simp [h])
    (by intro h; rcases hsb with ⟨_, hk⟩ | ⟨h4, _⟩ <;> [exact hk; omega])
    (by intro h; rcases hsb with ⟨h3, _⟩ | ⟨_, hk⟩ <;> [omega; exact hk])
    E.card (List.mem_range.mpr (by omega))
    D.card (List.mem_range.mpr (by omega))
  exact Nat.mul_pos hpos (Nat.pos_of_ne_zero (by positivity))

/-! ### Subcases B1 & B2: Density 1/2 on the Twin Slice is Impossible -/

set_option maxHeartbeats 800000 in
/-- Support-1 or support-2 on the twin slice with density `1/2` cannot participate in a 3-hyperplane
cover of `boolCubeOn R` by orthogonal vectors `va, vb, vc ⊥ v1 > 0` with no second twin pair. -/
private lemma single_twin_density_half_impossible {n : ℕ} {u1 u2 : Fin n} (h12 : u1 ≠ u2)
    {v1 va vb vc : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hva_ne : va ≠ 0) (hvb_ne : vb ≠ 0) (hvc_ne : vc ≠ 0)
    (hva_v1 : dot va v1 = 0) (hvb_v1 : dot vb v1 = 0) (hvc_v1 : dot vc v1 = 0)
    (hva_eq : va u1 = va u2) (hvb_eq : vb u1 = vb u2) (hvc_eq : vc u1 = vc u2)
    (hab : dot va vb = 0) (hac : dot va vc = 0)
    (hnt_a : ¬ IsTwinVec va) (hnt_b : ¬ IsTwinVec vb) (hnt_c : ¬ IsTwinVec vc)
    (hcov : ∀ y ∈ boolCubeOn {x : Fin n // x ≠ u1 ∧ x ≠ u2},
      dot (fun r => va r.1) y = -va u1 ∨
      dot (fun r => vb r.1) y = -vb u1 ∨
      dot (fun r => vc r.1) y = -vc u1)
    (hsupp_a : (vecSupp (fun r : {x : Fin n // x ≠ u1 ∧ x ≠ u2} => va r.1)).card = 1 ∨
               (vecSupp (fun r : {x : Fin n // x ≠ u1 ∧ x ≠ u2} => va r.1)).card = 2)
    (hhalf : 2 * ((boolCubeOn {x : Fin n // x ≠ u1 ∧ x ≠ u2}).filter
      (fun y => dot (fun r => va r.1) y = -va u1)).card =
      2 ^ Fintype.card {x : Fin n // x ≠ u1 ∧ x ≠ u2}) :
    False := by
  let R := {x : Fin n // x ≠ u1 ∧ x ≠ u2}
  let res : (Fin n → ℝ) → (R → ℝ) := fun v r => v r.1
  -- Helper: no nonzero v ⊥ v1 > 0 can have support ≤ 1
  have hno_s1 : ∀ (v : Fin n → ℝ) (k : Fin n), v ≠ 0 → dot v v1 = 0 →
      (∀ x, x ≠ k → v x = 0) → False := by
    intro v k hv hv1d hs
    have hdot : dot v v1 = v k * v1 k := by
      unfold dot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have h0 : ∑ x ∈ Finset.univ.erase k, v x * v1 x = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hs x (Finset.mem_erase.mp hx).1, zero_mul]
      rw [h0, add_zero]
    rw [hdot] at hv1d
    have hvk : v k = 0 := (mul_eq_zero.mp hv1d).resolve_right (ne_of_gt (hv1 k))
    apply hv; ext x; simp only [Pi.zero_apply]
    by_cases hx : x = k; · subst hx; exact hvk
    · exact hs x hx
  -- Helper: if v u1 = 0 and res v has support {i, j} with v i + v j = 0, then IsTwinVec v
  have hmk_twin : ∀ (v : Fin n → ℝ) (i j : R), i ≠ j → v u1 = v u2 → v u1 = 0 →
      vecSupp (res v) = {i, j} → v i.1 + v j.1 = 0 → IsTwinVec v := by
    intro v i j hij hveq hv0 hsupp hsum
    have hi_ne : v i.1 ≠ 0 := (mem_vecSupp.mp (by rw [hsupp]; simp : i ∈ vecSupp (res v)) : res v i ≠ 0)
    have hij_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    refine ⟨i.1, j.1, v i.1, hij_val, hi_ne, ?_⟩
    ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
    by_cases hxi : x = i.1; · subst hxi; simp [hij_val]
    by_cases hxj : x = j.1; · subst hxj; simp [hij_val.symm]; linarith
    by_cases hx1 : x = u1; · subst hx1; simp [i.2.1.symm, j.2.1.symm, hv0]
    by_cases hx2 : x = u2; · subst hx2; simp [i.2.2.symm, j.2.2.symm]; linarith
    simp only [hxi, hxj, if_false, sub_self, mul_zero]
    by_cases h0 : v x = 0; · exact h0
    exfalso
    have hm : (⟨x, hx1, hx2⟩ : R) ∈ vecSupp (res v) := mem_vecSupp.mpr h0
    rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hxi (congrArg Subtype.val h)
    · exact hxj (congrArg Subtype.val h)
  rcases hsupp_a with hs1 | hs2
  · -- SUBCASE B1: |vecSupp (res va)| = 1, say {k}
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hs1
    have hka_ne : va k.1 ≠ 0 := (mem_vecSupp.mp (by rw [hk]; simp : k ∈ vecSupp (res va)) : res va k ≠ 0)
    have hva_supp : ∀ r : R, r ≠ k → va r.1 = 0 := by
      intro r hr; by_cases h0 : va r.1 = 0; · exact h0
      exfalso; have hm : r ∈ vecSupp (res va) := mem_vecSupp.mpr h0
      rw [hk, Finset.mem_singleton] at hm; exact hr hm
    -- va u1 ≠ 0 (else va has support {k.1}, contradicting va ⊥ v1 > 0)
    have hva_u1_ne : va u1 ≠ 0 := by
      intro h0
      apply hno_s1 va k.1 hva_ne hva_v1
      intro x hxk
      by_cases hx1 : x = u1; · subst hx1; exact h0
      by_cases hx2 : x = u2; · subst hx2; linarith
      exact hva_supp ⟨x, hx1, hx2⟩ (fun h => hxk (congrArg Subtype.val h))
    -- dot (res va) y = va k.1 * y k. Since Ha is nonempty and va u1 ≠ 0, va k.1 = -va u1!
    have hva_k_eq : va k.1 = -va u1 := by
      have hne_Ha : ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).Nonempty := by
        rw [← Finset.card_pos]
        have hpos : 0 < 2 ^ Fintype.card R := by positivity
        change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
        omega
      obtain ⟨y, hy⟩ := hne_Ha
      simp only [Finset.mem_filter] at hy
      have hyc := mem_boolCubeOn.mp hy.1
      have hdot : dot (res va) y = va k.1 * y k := by
        unfold dot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h0 : ∑ r ∈ Finset.univ.erase k, res va r * y r = 0 :=
          Finset.sum_eq_zero fun r hr => by rw [show res va r = 0 from hva_supp r (Finset.mem_erase.mp hr).1, zero_mul]
        rw [h0, add_zero]
      rw [hdot] at hy
      rcases hyc k with h0 | h1
      · rw [h0, mul_zero] at hy; exact absurd (by linarith) hva_u1_ne
      · rw [h1, mul_one] at hy; exact hy.2
    -- Orthogonality va ⊥ vb and va ⊥ vc gives vb k = 2 * vb u1 and vc k = 2 * vc u1
    have hdot_k : ∀ v : Fin n → ℝ, v u1 = v u2 → dot va v = 0 → v k.1 = 2 * v u1 := by
      intro v hveq hdv
      have hsp := dot_split_twin h12 va v hva_eq hveq
      dsimp only at hsp
      rw [hdv] at hsp
      have hdr : dot (res va) (res v) = va k.1 * v k.1 := by
        unfold dot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h0 : ∑ r ∈ Finset.univ.erase k, res va r * res v r = 0 :=
          Finset.sum_eq_zero fun r hr => by rw [show res va r = 0 from hva_supp r (Finset.mem_erase.mp hr).1, zero_mul]
        rw [h0, add_zero]
      rw [hdr, hva_k_eq] at hsp
      have : va u1 * (2 * v u1 - v k.1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hva_u1_ne
      linarith
    have hvb_k : vb k.1 = 2 * vb u1 := hdot_k vb hvb_eq hab
    have hvc_k : vc k.1 = 2 * vc u1 := hdot_k vc hvc_eq hac
    -- Restrict to R' = {r : R // r ≠ k} with y k = 0
    let R' := {r : R // r ≠ k}
    let lift : (R' → ℝ) → (R → ℝ) := fun z r => if hr : r = k then 0 else z ⟨r, hr⟩
    have hcov' : ∀ z ∈ boolCubeOn R',
        dot (fun r : R' => vb r.1.1) z = -vb u1 ∨ dot (fun r : R' => vc r.1.1) z = -vc u1 := by
      intro z hz
      have hzc := mem_boolCubeOn.mp hz
      have hlc : lift z ∈ boolCubeOn R := by
        rw [mem_boolCubeOn]; intro r; by_cases hr : r = k
        · left; simp [lift, hr]
        · simpa [lift, hr] using hzc ⟨r, hr⟩
      have hdot_lift : ∀ v : Fin n → ℝ, dot (res v) (lift z) = dot (fun r : R' => v r.1.1) z := by
        intro v; unfold dot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [lift, dite_true, mul_zero, zero_add]
        refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r1 _ r2 _ h; exact congrArg Subtype.val h
        · intro r' _; exact ⟨r'.1, Finset.mem_erase.mpr ⟨r'.2, Finset.mem_univ _⟩, rfl⟩
        · intro r hr; simp [(Finset.mem_erase.mp hr).1, res]
      rcases hcov (lift z) hlc with ha | hb | hc
      · exfalso
        have hda : dot (res va) (lift z) = 0 := by
          unfold dot; apply Finset.sum_eq_zero; intro r _
          by_cases hr : r = k; · simp [lift, hr]
          · rw [show res va r = 0 from hva_supp r hr, zero_mul]
        rw [hda] at ha; exact hva_u1_ne (by linarith)
      · left; rw [← hdot_lift]; exact hb
      · right; rw [← hdot_lift]; exact hc
    -- Neither vb nor vc can vanish on R'
    have hne_R' : ∀ v : Fin n → ℝ, v ≠ 0 → dot v v1 = 0 → v u1 = v u2 → v k.1 = 2 * v u1 →
        (fun r : R' => v r.1.1) ≠ 0 := by
      intro v hvne hv1d hveq hvk h0
      have hv_supp : ∀ x, x ≠ u1 → x ≠ u2 → x ≠ k.1 → v x = 0 := by
        intro x hx1 hx2 hxk
        exact congrFun h0 ⟨⟨x, hx1, hx2⟩, fun h => hxk (congrArg Subtype.val h)⟩
      by_cases hu : v u1 = 0
      · apply hvne; ext x; simp only [Pi.zero_apply]
        by_cases hx1 : x = u1; · subst hx1; exact hu
        by_cases hx2 : x = u2; · subst hx2; linarith
        by_cases hxk : x = k.1; · subst hxk; linarith
        exact hv_supp x hx1 hx2 hxk
      · -- Single-sign vector v u1 • (e_u1 + e_u2 + 2 e_k), contradicting dot v v1 = 0!
        let S3 : Finset (Fin n) := {u1, u2, k.1}
        have hdot3 : dot v v1 = v u1 * (v1 u1 + v1 u2 + 2 * v1 k.1) := by
          unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S3)]
          · rw [Finset.sum_insert (by simp [h12, k.2.1.symm])]
            rw [Finset.sum_insert (by simp [k.2.2.symm])]
            rw [Finset.sum_singleton, ← hveq, hvk]; ring
          · intro x _ hx
            simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hv_supp x hx.1 hx.2.1 hx.2.2, zero_mul]
        rw [hdot3] at hv1d
        have hpos : 0 < v1 u1 + v1 u2 + 2 * v1 k.1 := by
          have := hv1 u1; have := hv1 u2; have := hv1 k.1; linarith
        exact (mul_eq_zero.mp hv1d).elim hu (ne_of_gt hpos)
    have hvb_R' := hne_R' vb hvb_ne hvb_v1 hvb_eq hvb_k
    have hvc_R' := hne_R' vc hvc_ne hvc_v1 hvc_eq hvc_k
    -- Apply two_affine_hyperplane_classification on R'!
    have hcl := two_affine_hyperplane_classification (fun r : R' => vb r.1.1)
      (fun r : R' => vc r.1.1) (-vb u1) (-vc u1) hvb_R' hvc_R' hcov'
    -- Helper: if v u1 = 0 and v k = 2 * v u1 = 0, and vecSupp on R' is {m} or {i, j} with sum 0, contradiction!
    have hkill_zero : ∀ v : Fin n → ℝ, v ≠ 0 → dot v v1 = 0 → v u1 = v u2 → v k.1 = 2 * v u1 →
        ¬ IsTwinVec v → v u1 = 0 →
        ((∃ m : R', vecSupp (fun r : R' => v r.1.1) = {m}) ∨
         (∃ i j : R', i ≠ j ∧ vecSupp (fun r : R' => v r.1.1) = {i, j} ∧ v i.1.1 + v j.1.1 = 0)) →
        False := by
      intro v hvne hv1d hveq hvk hnt hv0 hcases
      rcases hcases with ⟨m, hm⟩ | ⟨i, j, hij, hij_s, hij_sum⟩
      · apply hno_s1 v m.1.1 hvne hv1d
        intro x hxm
        by_cases hx1 : x = u1; · subst hx1; exact hv0
        by_cases hx2 : x = u2; · subst hx2; linarith
        by_cases hxk : x = k.1; · subst hxk; linarith
        by_cases h0 : v x = 0; · exact h0
        exfalso
        have hmem : (⟨⟨x, hx1, hx2⟩, fun h => hxk (congrArg Subtype.val h)⟩ : R') ∈
            vecSupp (fun r : R' => v r.1.1) := mem_vecSupp.mpr h0
        rw [hm, Finset.mem_singleton] at hmem
        exact hxm (congrArg (fun r => r.1.1) hmem)
      · apply hnt
        have hsupp_R : vecSupp (res v) = {i.1, j.1} := by
          ext r; simp only [mem_vecSupp, res, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hne
            have hrk : r ≠ k := fun h => hne (by subst h; linarith)
            have hmem : (⟨r, hrk⟩ : R') ∈ vecSupp (fun r : R' => v r.1.1) := mem_vecSupp.mpr hne
            rw [hij_s, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · left; exact congrArg Subtype.val h
            · right; exact congrArg Subtype.val h
          · rintro (rfl | rfl)
            · exact (@mem_vecSupp _ _ (fun r : R' => v r.1.1) i).mp (by rw [hij_s]; simp)
            · exact (@mem_vecSupp _ _ (fun r : R' => v r.1.1) j).mp (by rw [hij_s]; simp)
        exact hmk_twin v i.1 j.1 (fun h => hij (Subtype.ext h)) hveq hv0 hsupp_R hij_sum
    rcases hcl with ⟨m, hmb, hmc, hb0 | hc0⟩ | ⟨i, j, hij, hijb, hijc, ⟨hb0, hsum, _⟩ | ⟨hc0, hsum, _⟩⟩
    · exact hkill_zero vb hvb_ne hvb_v1 hvb_eq hvb_k hnt_b (by linarith) (Or.inl ⟨m, hmb⟩)
    · exact hkill_zero vc hvc_ne hvc_v1 hvc_eq hvc_k hnt_c (by linarith) (Or.inl ⟨m, hmc⟩)
    · exact hkill_zero vb hvb_ne hvb_v1 hvb_eq hvb_k hnt_b (by linarith) (Or.inr ⟨i, j, hij, hijb, hsum⟩)
    · exact hkill_zero vc hvc_ne hvc_v1 hvc_eq hvc_k hnt_c (by linarith) (Or.inr ⟨i, j, hij, hijc, hsum⟩)
  · -- SUBCASE B2: |vecSupp (res va)| = 2, say {i, j} with i ≠ j
    obtain ⟨i, j, hij, hij_s⟩ := Finset.card_eq_two.mp hs2
    have hi_ne : va i.1 ≠ 0 := (mem_vecSupp.mp (by rw [hij_s]; simp : i ∈ vecSupp (res va)) : res va i ≠ 0)
    have hj_ne : va j.1 ≠ 0 := (mem_vecSupp.mp (by rw [hij_s]; simp : j ∈ vecSupp (res va)) : res va j ≠ 0)
    have hva_supp : ∀ r : R, r ≠ i → r ≠ j → va r.1 = 0 := by
      intro r hri hrj; by_cases h0 : va r.1 = 0; · exact h0
      exfalso; have hm : r ∈ vecSupp (res va) := mem_vecSupp.mpr h0
      rw [hij_s, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h; · exact hri h
      · exact hrj h
    -- Since density is 1/2, res va cannot have unequal magnitudes on {i, j}
    have heq_mag : va i.1 = va j.1 ∨ va i.1 + va j.1 = 0 := by
      refine Classical.byContradiction fun h => ?_
      push_neg at h
      have hq := unequal_mag_affine_le_quarter (res va) (-va u1) hij hi_ne hj_ne h.1 h.2
      have hpos : 0 < 2 ^ Fintype.card R := by positivity
      change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
      omega
    -- Also show va u1 ≠ 0 and va i.1 = -va u1 and va j.1 = -va u1!
    have hva_ij : va u1 ≠ 0 ∧ va i.1 = -va u1 ∧ va j.1 = -va u1 := by
      rcases heq_mag with heq | hsum
      · -- va i = va j: the 4 values of dot (res va) y are 0, va i, va i, 2 * va i.
        -- Only target = va i achieves density 1/2!
        have ht_eq : -va u1 = va i.1 := by
          refine Classical.byContradiction fun hne => ?_
          -- Then at most 1 of the 4 assignments (y i, y j) hits -va u1, so density ≤ 1/4!
          -- Equivalently, Ha = {y | va i * (y i + y j) = -va u1} has card = choose 2 k * 2^(|R|-2) with k ∈ {0, 2} or 0
          let w : R → ℝ := fun r => res va r / va i.1
          have hw : IsSignVec w := by
            intro r; by_cases hri : r = i
            · right; right; subst hri; simp [w, res, div_self hi_ne]
            · by_cases hrj : r = j
              · right; right; subst hrj; simp [w, res, ← heq, div_self hi_ne]
              · right; left; simp [w, res, hva_supp r hri hrj]
          have hHa_eq : ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)) =
              ((boolCubeOn R).filter (fun y => dot w y = -va u1 / va i.1)) := by
            ext y; simp only [Finset.mem_filter]
            constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
            · have hlin : dot (res va) y = va i.1 * dot w y := by
                simp only [dot, w, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; field_simp [hi_ne]
              rw [hlin] at hd; rw [eq_div_iff hi_ne, mul_comm]; exact hd
            · have hlin : dot (res va) y = va i.1 * dot w y := by
                simp only [dot, w, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; field_simp [hi_ne]
              rw [hlin, hd]; field_simp [hi_ne]; ring
          have hcard := equal_mag_slice_card hw (-va u1 / va i.1)
          rw [← hHa_eq] at hcard
          have hsupp_w : (vecSupp w).card = 2 := by
            have : vecSupp w = vecSupp (res va) := by
              ext r; simp [mem_vecSupp, w, div_ne_zero_iff, hi_ne]
            rw [this, hs2]
          have hq_w : (negSupp w).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro r hr; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, w, res] at hr
            by_cases hri : r = i; · subst hri; rw [div_self hi_ne] at hr; norm_num at hr
            · by_cases hrj : r = j; · subst hrj; rw [← heq, div_self hi_ne] at hr; norm_num at hr
              · rw [hva_supp r hri hrj, zero_div] at hr; norm_num at hr
          split_ifs at hcard with hk
          · set k := Classical.choose hk
            have hk_spec : -va u1 / va i.1 + ((negSupp w).card : ℝ) = (k : ℝ) := Classical.choose_spec hk
            rw [hq_w, Nat.cast_zero, add_zero] at hk_spec
            have hk_ne1 : k ≠ 1 := by
              intro h1; rw [h1, Nat.cast_one] at hk_spec
              exact hne (by have := (div_eq_iff hi_ne).mp hk_spec; linarith)
            rw [hsupp_w] at hcard
            have hpow : 2 ^ Fintype.card R = 4 * 2 ^ (Fintype.card R - 2) := by
              have hle : 2 ≤ Fintype.card R := by rw [← hs2]; exact Finset.card_le_univ _
              have : 2 ^ Fintype.card R = 2 ^ 2 * 2 ^ (Fintype.card R - 2) := by rw [← pow_add, Nat.add_sub_of_le hle]
              linarith
            have hch_le : Nat.choose 2 k ≤ 1 := by
              by_cases hk2 : k ≤ 2
              · interval_cases k
                · simp [Nat.choose]
                · exact absurd rfl hk_ne1
                · simp [Nat.choose]
              · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
            have hpos : 0 < 2 ^ (Fintype.card R - 2) := by positivity
            change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
            nlinarith
          · have hpos : 0 < 2 ^ Fintype.card R := by positivity
            change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
            omega
        exact ⟨by intro h0; apply hi_ne; linarith, by linarith, by linarith⟩
      · -- va i + va j = 0: only target 0 achieves density 1/2, which makes va a twin-pair vector!
        exfalso
        have hu1_0 : va u1 = 0 := by
          refine Classical.byContradiction fun hne => ?_
          let w : R → ℝ := fun r => res va r / va i.1
          have hw : IsSignVec w := by
            intro r; by_cases hri : r = i
            · right; right; subst hri; simp [w, res, div_self hi_ne]
            · by_cases hrj : r = j
              · left; rw [hrj]
                have hjv : va j.1 = -va i.1 := by linarith
                simp [w, res, hjv, neg_div, div_self hi_ne]
              · right; left; simp [w, res, hva_supp r hri hrj]
          have hHa_eq : ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)) =
              ((boolCubeOn R).filter (fun y => dot w y = -va u1 / va i.1)) := by
            ext y; simp only [Finset.mem_filter]
            constructor <;> (rintro ⟨hy, hd⟩; refine ⟨hy, ?_⟩)
            · have hlin : dot (res va) y = va i.1 * dot w y := by
                simp only [dot, w, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; field_simp [hi_ne]
              rw [hlin] at hd; rw [eq_div_iff hi_ne, mul_comm]; exact hd
            · have hlin : dot (res va) y = va i.1 * dot w y := by
                simp only [dot, w, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; field_simp [hi_ne]
              rw [hlin, hd]; field_simp [hi_ne]; ring
          have hcard := equal_mag_slice_card hw (-va u1 / va i.1)
          rw [← hHa_eq] at hcard
          have hsupp_w : (vecSupp w).card = 2 := by
            have : vecSupp w = vecSupp (res va) := by
              ext r; simp [mem_vecSupp, w, div_ne_zero_iff, hi_ne]
            rw [this, hs2]
          have hq_w : (negSupp w).card = 1 := by
            have : negSupp w = {j} := by
              ext r; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w, res]
              constructor
              · intro hr
                by_cases hrj : r = j; · exact hrj
                · by_cases hri : r = i
                  · subst hri; rw [div_self hi_ne] at hr; norm_num at hr
                  · rw [hva_supp r hri hrj, zero_div] at hr; norm_num at hr
              · intro hr; rw [hr]; have hjv : va j.1 = -va i.1 := by linarith
                rw [hjv, neg_div, div_self hi_ne]
            rw [this, Finset.card_singleton]
          split_ifs at hcard with hk
          · set k := Classical.choose hk
            have hk_spec : -va u1 / va i.1 + ((negSupp w).card : ℝ) = (k : ℝ) := Classical.choose_spec hk
            rw [hq_w, Nat.cast_one] at hk_spec
            have hk_ne1 : k ≠ 1 := by
              intro h1; rw [h1, Nat.cast_one] at hk_spec
              have hdiv0 : -va u1 / va i.1 = 0 := by linarith
              have := (div_eq_zero_iff.mp hdiv0).resolve_right hi_ne
              exact hne (by linarith)
            rw [hsupp_w] at hcard
            have hpow : 2 ^ Fintype.card R = 4 * 2 ^ (Fintype.card R - 2) := by
              have hle : 2 ≤ Fintype.card R := by rw [← hs2]; exact Finset.card_le_univ _
              have : 2 ^ Fintype.card R = 2 ^ 2 * 2 ^ (Fintype.card R - 2) := by rw [← pow_add, Nat.add_sub_of_le hle]
              linarith
            have hch_le : Nat.choose 2 k ≤ 1 := by
              by_cases hk2 : k ≤ 2
              · interval_cases k
                · simp [Nat.choose]
                · exact absurd rfl hk_ne1
                · simp [Nat.choose]
              · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
            have hpos : 0 < 2 ^ (Fintype.card R - 2) := by positivity
            change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
            nlinarith
          · have hpos : 0 < 2 ^ Fintype.card R := by positivity
            change 2 * ((boolCubeOn R).filter (fun y => dot (res va) y = -va u1)).card = 2 ^ Fintype.card R at hhalf
            omega
        exact hnt_a (hmk_twin va i j hij hva_eq hu1_0 hij_s hsum)
    rcases hva_ij with ⟨hva_u1_ne, hva_i, hva_j⟩
    -- Orthogonality va ⊥ vb and va ⊥ vc gives vb i + vb j = 2 * vb u1 and vc i + vc j = 2 * vc u1
    have hdot_ij : ∀ v : Fin n → ℝ, v u1 = v u2 → dot va v = 0 → v i.1 + v j.1 = 2 * v u1 := by
      intro v hveq hdv
      have hsp := dot_split_twin h12 va v hva_eq hveq
      dsimp only at hsp
      rw [hdv] at hsp
      have hdr : dot (res va) (res v) = va i.1 * v i.1 + va j.1 * v j.1 := by
        unfold dot
        let S2 : Finset R := {i, j}
        rw [← Finset.sum_subset (Finset.subset_univ S2)]
        · rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
        · intro r _ hr
          simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          rw [show res va r = 0 from hva_supp r hr.1 hr.2, zero_mul]
      rw [hdr, hva_i, hva_j] at hsp
      have : va u1 * (2 * v u1 - v i.1 - v j.1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hva_u1_ne
      linarith
    have hvb_ij : vb i.1 + vb j.1 = 2 * vb u1 := hdot_ij vb hvb_eq hab
    have hvc_ij : vc i.1 + vc j.1 = 2 * vc u1 := hdot_ij vc hvc_eq hac
    -- Restrict to R'' = {r : R // r ≠ i ∧ r ≠ j} on BOTH S00 (yi=yj=0) and S11 (yi=yj=1)
    let R'' := {r : R // r ≠ i ∧ r ≠ j}
    let lift00 : (R'' → ℝ) → (R → ℝ) := fun z r => if hri : r = i then 0 else if hrj : r = j then 0 else z ⟨r, hri, hrj⟩
    let lift11 : (R'' → ℝ) → (R → ℝ) := fun z r => if hri : r = i then 1 else if hrj : r = j then 1 else z ⟨r, hri, hrj⟩
    have hdot_00 : ∀ (v : Fin n → ℝ) (z : R'' → ℝ), dot (res v) (lift00 z) = dot (fun r : R'' => v r.1.1) z := by
      intro v z; unfold dot
      let S2 : Finset R := {i, j}
      rw [← Finset.sum_add_sum_compl S2]
      have hS2 : ∑ r ∈ S2, res v r * lift00 z r = 0 := by
        rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
        simp [lift00, hij.symm]
      have hC : ∑ r ∈ S2ᶜ, res v r * lift00 z r = ∑ r : R'', v r.1.1 * z r := by
        refine Finset.sum_bij (fun r hr => ⟨r, by
            simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hr⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r1 _ r2 _ h; exact congrArg Subtype.val h
        · intro r'' _; exact ⟨r''.1, by simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]; exact r''.2, rfl⟩
        · intro r hr
          simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [lift00, res, hr.1, hr.2]
      rw [hS2, zero_add, hC]
    have hdot_11 : ∀ (v : Fin n → ℝ) (z : R'' → ℝ), dot (res v) (lift11 z) = v i.1 + v j.1 + dot (fun r : R'' => v r.1.1) z := by
      intro v z; unfold dot
      let S2 : Finset R := {i, j}
      rw [← Finset.sum_add_sum_compl S2]
      have hS2 : ∑ r ∈ S2, res v r * lift11 z r = v i.1 + v j.1 := by
        rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
        simp [lift11, res, hij.symm]
      have hC : ∑ r ∈ S2ᶜ, res v r * lift11 z r = ∑ r : R'', v r.1.1 * z r := by
        refine Finset.sum_bij (fun r hr => ⟨r, by
            simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr; exact hr⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro r1 _ r2 _ h; exact congrArg Subtype.val h
        · intro r'' _; exact ⟨r''.1, by simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]; exact r''.2, rfl⟩
        · intro r hr
          simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [lift11, res, hr.1, hr.2]
      rw [hS2, hC]
    have hcov00 : ∀ z ∈ boolCubeOn R'',
        dot (fun r : R'' => vb r.1.1) z = -vb u1 ∨ dot (fun r : R'' => vc r.1.1) z = -vc u1 := by
      intro z hz
      have hzc := mem_boolCubeOn.mp hz
      have hlc : lift00 z ∈ boolCubeOn R := by
        rw [mem_boolCubeOn]; intro r
        by_cases hri : r = i; · left; simp [lift00, hri]
        by_cases hrj : r = j; · left; simp [lift00, hri, hrj]
        simpa [lift00, hri, hrj] using hzc ⟨r, hri, hrj⟩
      rcases hcov (lift00 z) hlc with ha | hb | hc
      · exfalso; rw [hdot_00] at ha
        have h0 : dot (fun r : R'' => va r.1.1) z = 0 := by
          unfold dot; apply Finset.sum_eq_zero; intro r _; dsimp only; rw [hva_supp r.1 r.2.1 r.2.2, zero_mul]
        rw [h0] at ha; exact hva_u1_ne (by linarith)
      · left; rw [← hdot_00]; exact hb
      · right; rw [← hdot_00]; exact hc
    have hcov11 : ∀ z ∈ boolCubeOn R'',
        dot (fun r : R'' => vb r.1.1) z = -3 * vb u1 ∨ dot (fun r : R'' => vc r.1.1) z = -3 * vc u1 := by
      intro z hz
      have hzc := mem_boolCubeOn.mp hz
      have hlc : lift11 z ∈ boolCubeOn R := by
        rw [mem_boolCubeOn]; intro r
        by_cases hri : r = i; · right; simp [lift11, hri]
        by_cases hrj : r = j; · right; simp [lift11, hri, hrj]
        simpa [lift11, hri, hrj] using hzc ⟨r, hri, hrj⟩
      rcases hcov (lift11 z) hlc with ha | hb | hc
      · exfalso; rw [hdot_11] at ha
        have h0 : dot (fun r : R'' => va r.1.1) z = 0 := by
          unfold dot; apply Finset.sum_eq_zero; intro r _; dsimp only; rw [hva_supp r.1 r.2.1 r.2.2, zero_mul]
        rw [h0, hva_i, hva_j] at ha; exact hva_u1_ne (by linarith)
      · left; rw [hdot_11, hvb_ij] at hb; linarith
      · right; rw [hdot_11, hvc_ij] at hc; linarith
    -- Helper: if v vanishes on R'' and v u1 = 0, then v is a twin-pair vector on {i, j}!
    have hkill_R'' : ∀ v : Fin n → ℝ, v ≠ 0 → v u1 = v u2 → v i.1 + v j.1 = 2 * v u1 →
        ¬ IsTwinVec v → (fun r : R'' => v r.1.1) = 0 → v u1 = 0 → False := by
      intro v hvne hveq hvij hnt hr0 hv0
      apply hnt
      have hvi_ne : v i.1 ≠ 0 := by
        intro hi0; apply hvne; ext x; simp only [Pi.zero_apply]
        by_cases hx1 : x = u1; · subst hx1; exact hv0
        by_cases hx2 : x = u2; · subst hx2; linarith
        by_cases hxi : x = i.1; · subst hxi; exact hi0
        by_cases hxj : x = j.1; · subst hxj; linarith
        exact congrFun hr0 ⟨⟨x, hx1, hx2⟩, fun h => hxi (congrArg Subtype.val h), fun h => hxj (congrArg Subtype.val h)⟩
      have hsupp_R : vecSupp (res v) = {i, j} := by
        ext r; simp only [mem_vecSupp, res, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hne
          by_cases hri : r = i; · exact Or.inl hri
          by_cases hrj : r = j; · exact Or.inr hrj
          exact absurd (congrFun hr0 ⟨r, hri, hrj⟩) hne
        · rintro (rfl | rfl); · exact hvi_ne
          · intro h0; apply hvi_ne; linarith
      exact hmk_twin v i j hij hveq hv0 hsupp_R (by linarith)
    -- Neither vb nor vc can vanish on R''
    have hvb_R'' : (fun r : R'' => vb r.1.1) ≠ 0 := by
      intro hb0
      by_cases hbu : vb u1 = 0
      · exact hkill_R'' vb hvb_ne hvb_eq hvb_ij hnt_b hb0 hbu
      · have hcall : ∀ z ∈ boolCubeOn R'', dot (fun r : R'' => vc r.1.1) z = -vc u1 := by
          intro z hz; rcases hcov00 z hz with hb | hc
          · exfalso; rw [hb0] at hb; simp [dot] at hb; exact hbu (by linarith)
          · exact hc
        have hcu : vc u1 = 0 := by
          have h0 := hcall 0 zero_mem_boolCubeOn; rw [dot_zero_right] at h0; linarith
        have hc0 : (fun r : R'' => vc r.1.1) = 0 := by
          ext r; simp only [Pi.zero_apply]
          have hr := hcall (stdBasis r) (stdBasis_mem_boolCubeOn r)
          rw [dot_stdBasis, hcu] at hr; linarith
        exact hkill_R'' vc hvc_ne hvc_eq hvc_ij hnt_c hc0 hcu
    have hvc_R'' : (fun r : R'' => vc r.1.1) ≠ 0 := by
      intro hc0
      by_cases hcu : vc u1 = 0
      · exact hkill_R'' vc hvc_ne hvc_eq hvc_ij hnt_c hc0 hcu
      · have hball : ∀ z ∈ boolCubeOn R'', dot (fun r : R'' => vb r.1.1) z = -vb u1 := by
          intro z hz; rcases hcov00 z hz with hb | hc
          · exact hb
          · exfalso; rw [hc0] at hc; simp [dot] at hc; exact hcu (by linarith)
        have hbu : vb u1 = 0 := by
          have h0 := hball 0 zero_mem_boolCubeOn; rw [dot_zero_right] at h0; linarith
        have hb0 : (fun r : R'' => vb r.1.1) = 0 := by
          ext r; simp only [Pi.zero_apply]
          have hr := hball (stdBasis r) (stdBasis_mem_boolCubeOn r)
          rw [dot_stdBasis, hbu] at hr; linarith
        exact hvb_R'' hb0
    -- Apply two_affine_hyperplane_classification on S00!
    have hcl := two_affine_hyperplane_classification (fun r : R'' => vb r.1.1)
      (fun r : R'' => vc r.1.1) (-vb u1) (-vc u1) hvb_R'' hvc_R'' hcov00
    -- On S00 AND S11, the hyperplane with u1-entry 0 has the SAME target 0, so the OTHER hyperplane
    -- must hit BOTH -u1 and -3*u1 at the same point z = stdBasis m (or stdBasis a)!
    have hcontra_double : ∀ (vp vq : Fin n → ℝ),
        (∀ z ∈ boolCubeOn R'', dot (fun r : R'' => vp r.1.1) z = -vp u1 ∨ dot (fun r : R'' => vq r.1.1) z = -vq u1) →
        (∀ z ∈ boolCubeOn R'', dot (fun r : R'' => vp r.1.1) z = -3 * vp u1 ∨ dot (fun r : R'' => vq r.1.1) z = -3 * vq u1) →
        vp u1 = 0 →
        ∀ m : R'', vp m.1.1 ≠ 0 → vq m.1.1 ≠ 0 → False := by
      intro vp vq hc00 hc11 hpu m hpm hqm
      have h00 := hc00 (stdBasis m) (stdBasis_mem_boolCubeOn m)
      have h11 := hc11 (stdBasis m) (stdBasis_mem_boolCubeOn m)
      rw [dot_stdBasis, dot_stdBasis] at h00 h11
      have hq1 : vq m.1.1 = -vq u1 := h00.resolve_left (by intro h; apply hpm; linarith)
      have hq2 : vq m.1.1 = -3 * vq u1 := h11.resolve_left (by intro h; apply hpm; linarith)
      apply hqm; linarith
    have hcov00_swap : ∀ z ∈ boolCubeOn R'',
        dot (fun r : R'' => vc r.1.1) z = -vc u1 ∨ dot (fun r : R'' => vb r.1.1) z = -vb u1 :=
      fun z hz => (hcov00 z hz).symm
    have hcov11_swap : ∀ z ∈ boolCubeOn R'',
        dot (fun r : R'' => vc r.1.1) z = -3 * vc u1 ∨ dot (fun r : R'' => vb r.1.1) z = -3 * vb u1 :=
      fun z hz => (hcov11 z hz).symm
    rcases hcl with ⟨m, hmb, hmc, hb0 | hc0⟩ | ⟨a, b, _, hab_b, hab_c, ⟨hb0, _⟩ | ⟨hc0, _⟩⟩
    · exact hcontra_double vb vc hcov00 hcov11 (by linarith) m
        ((@mem_vecSupp _ _ (fun r : R'' => vb r.1.1) m).mp (by rw [hmb]; simp))
        ((@mem_vecSupp _ _ (fun r : R'' => vc r.1.1) m).mp (by rw [hmc]; simp))
    · exact hcontra_double vc vb hcov00_swap hcov11_swap (by linarith) m
        ((@mem_vecSupp _ _ (fun r : R'' => vc r.1.1) m).mp (by rw [hmc]; simp))
        ((@mem_vecSupp _ _ (fun r : R'' => vb r.1.1) m).mp (by rw [hmb]; simp))
    · exact hcontra_double vb vc hcov00 hcov11 (by linarith) a
        ((@mem_vecSupp _ _ (fun r : R'' => vb r.1.1) a).mp (by rw [hab_b]; simp))
        ((@mem_vecSupp _ _ (fun r : R'' => vc r.1.1) a).mp (by rw [hab_c]; simp))
    · exact hcontra_double vc vb hcov00_swap hcov11_swap (by linarith) a
        ((@mem_vecSupp _ _ (fun r : R'' => vc r.1.1) a).mp (by rw [hab_c]; simp))
        ((@mem_vecSupp _ _ (fun r : R'' => vb r.1.1) a).mp (by rw [hab_b]; simp))

/-! ### Main Theorem: Regime B (`t = 1` Twin Pair) for `r = 5` -/

/-- **Regime B (`t = 1` Twin Pair) Unconditional Controllability Theorem for `r = 5`:**
If `v1 > 0`, `v2` is a twin-pair vector, and `v3, v4, v5` are nonzero pairwise orthogonal
vectors orthogonal to `v1` and `v2`, none of which is a twin-pair vector, then there exists
`b ∈ {0,1}^n \ {0}` with `b · v1 > 0` and `b · v_m ≠ 0` for `m = 2, 3, 4, 5`. -/
theorem single_twin_r5_controllable {n : ℕ}
    {v1 v2 v3 v4 v5 : Fin n → ℝ} (hv1 : ∀ i, 0 < v1 i)
    (hv3_ne : v3 ≠ 0) (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (hv3_v1 : dot v3 v1 = 0) (hv4_v1 : dot v4 v1 = 0) (hv5_v1 : dot v5 v1 = 0)
    (hv3_v2 : dot v3 v2 = 0) (hv4_v2 : dot v4 v2 = 0) (hv5_v2 : dot v5 v2 = 0)
    (hv3_v4 : dot v3 v4 = 0) (hv3_v5 : dot v3 v5 = 0) (hv4_v5 : dot v4 v5 = 0)
    {u1 u2 : Fin n} (h12 : u1 ≠ u2) {c2 : ℝ} (hc2 : c2 ≠ 0)
    (hv2_eq : v2 = c2 • (stdBasis u1 - stdBasis u2))
    (hnt3 : ¬ IsTwinVec v3) (hnt4 : ¬ IsTwinVec v4) (hnt5 : ¬ IsTwinVec v5) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  subst hv2_eq
  have hv3_eq := ortho_twin_eq hc2 hv3_v2
  have hv4_eq := ortho_twin_eq hc2 hv4_v2
  have hv5_eq := ortho_twin_eq hc2 hv5_v2
  let R := {x : Fin n // x ≠ u1 ∧ x ≠ u2}
  let embed : (R → ℝ) → (Fin n → ℝ) := fun y x =>
    if hx1 : x = u1 then 1 else if hx2 : x = u2 then 0 else y ⟨x, hx1, hx2⟩
  have hembed_cube : ∀ y ∈ boolCubeOn R, embed y ∈ boolCube n := by
    intro y hy
    have hy' := mem_boolCubeOn.mp hy
    simp only [boolCube, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
    intro x
    by_cases hx1 : x = u1; · simp [embed, hx1]
    by_cases hx2 : x = u2; · simp [embed, hx1, hx2, h12.symm]
    simpa [embed, hx1, hx2] using hy' ⟨x, hx1, hx2⟩
  have hembed_ne0 : ∀ y, embed y ≠ 0 := by
    intro y h0; have h := congrFun h0 u1; simp [embed] at h
  have hembed_v1 : ∀ y ∈ boolCubeOn R, dot (embed y) v1 > 0 := by
    intro y hy
    have hmem : ∀ i, embed y i = 0 ∨ embed y i = 1 := by
      simpa [boolCube, Fintype.mem_piFinset] using hembed_cube y hy
    have hnonneg : ∀ i, 0 ≤ embed y i * v1 i := by
      intro i; rcases hmem i with h0 | h1
      · rw [h0, zero_mul]
      · rw [h1, one_mul]; exact le_of_lt (hv1 i)
    exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨u1, Finset.mem_univ u1, by simp [embed, hv1 u1]⟩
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
  let res : (Fin n → ℝ) → (R → ℝ) := fun v r => v r.1
  have hdot_embed : ∀ (v : Fin n → ℝ) (y : R → ℝ), dot (embed y) v = v u1 + dot (res v) y := by
    intro v y; unfold dot
    let S2 : Finset (Fin n) := {u1, u2}
    rw [← Finset.sum_add_sum_compl S2]
    have hS2 : ∑ x ∈ S2, embed y x * v x = v u1 := by
      rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
      simp [embed, h12.symm]
    have hC : ∑ x ∈ S2ᶜ, embed y x * v x = ∑ r : R, res v r * y r := by
      refine Finset.sum_bij (fun x hx => ⟨x, by
          simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx; exact hx⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro r _; exact ⟨r.1, by simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]; exact r.2, rfl⟩
      · intro x hx
        simp only [S2, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [embed, res, hx.1, hx.2, mul_comm]
    rw [hS2, hC]
  -- Each res v_m is nonzero (else v_m is supported on {u1, u2} with equal values, contradicting ⊥ v1 > 0)
  have hres_ne : ∀ v : Fin n → ℝ, v ≠ 0 → dot v v1 = 0 → v u1 = v u2 → res v ≠ 0 := by
    intro v hvne hv1d hveq hr0
    have hvu1 : v u1 ≠ 0 := by
      intro h0; apply hvne; ext x; simp only [Pi.zero_apply]
      by_cases hx1 : x = u1; · subst hx1; exact h0
      by_cases hx2 : x = u2; · subst hx2; linarith
      exact congrFun hr0 ⟨x, hx1, hx2⟩
    let S2 : Finset (Fin n) := {u1, u2}
    have hdot2 : dot v v1 = v u1 * (v1 u1 + v1 u2) := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2)]
      · rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton, ← hveq]; ring
      · intro x _ hx
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        have hx0 : v x = 0 := congrFun hr0 ⟨x, hx.1, hx.2⟩
        rw [hx0, zero_mul]
    rw [hdot2] at hv1d
    exact (mul_eq_zero.mp hv1d).elim hvu1 (ne_of_gt (add_pos (hv1 u1) (hv1 u2)))
  have hr3 := hres_ne v3 hv3_ne hv3_v1 hv3_eq
  have hr4 := hres_ne v4 hv4_ne hv4_v1 hv4_eq
  have hr5 := hres_ne v5 hv5_ne hv5_v1 hv5_eq
  -- Argue by contradiction: boolCubeOn R ⊆ H3 ∪ H4 ∪ H5
  by_contra hno
  push_neg at hno
  let H3 := (boolCubeOn R).filter (fun y => dot (res v3) y = -v3 u1)
  let H4 := (boolCubeOn R).filter (fun y => dot (res v4) y = -v4 u1)
  let H5 := (boolCubeOn R).filter (fun y => dot (res v5) y = -v5 u1)
  have hcov : ∀ y ∈ boolCubeOn R, dot (res v3) y = -v3 u1 ∨ dot (res v4) y = -v4 u1 ∨ dot (res v5) y = -v5 u1 := by
    intro y hy
    have h := hno (embed y) (hembed_cube y hy) (hembed_ne0 y) (hembed_v1 y hy) (hembed_v2 y)
    by_cases h3 : dot (embed y) v3 = 0
    · left; rw [hdot_embed] at h3; linarith
    · by_cases h4 : dot (embed y) v4 = 0
      · right; left; rw [hdot_embed] at h4; linarith
      · right; right; have h5 := h h3 h4; rw [hdot_embed] at h5; linarith
  have hsub : boolCubeOn R ⊆ H3 ∪ H4 ∪ H5 := by
    intro y hy; simp only [H3, H4, H5, Finset.mem_union, Finset.mem_filter]
    rcases hcov y hy with h3 | h4 | h5
    · exact Or.inl (Or.inl ⟨hy, h3⟩)
    · exact Or.inl (Or.inr ⟨hy, h4⟩)
    · exact Or.inr ⟨hy, h5⟩
  have hcov_card : 2 ^ Fintype.card R ≤ (H3 ∪ H4 ∪ H5).card := by
    rw [← card_boolCubeOn]; exact Finset.card_le_card hsub
  -- Classify H3, H4, H5 via affine_slice_density_classification!
  have hcl3 := affine_slice_density_classification (res v3) hr3 (-v3 u1)
  have hcl4 := affine_slice_density_classification (res v4) hr4 (-v4 u1)
  have hcl5 := affine_slice_density_classification (res v5) hr5 (-v5 u1)
  -- Eliminate density 1/2 for each of v3, v4, v5
  have hcov4 : ∀ y ∈ boolCubeOn R, dot (res v4) y = -v4 u1 ∨ dot (res v3) y = -v3 u1 ∨ dot (res v5) y = -v5 u1 :=
    fun y hy => by rcases hcov y hy with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)
  have hcov5 : ∀ y ∈ boolCubeOn R, dot (res v5) y = -v5 u1 ∨ dot (res v3) y = -v3 u1 ∨ dot (res v4) y = -v4 u1 :=
    fun y hy => by rcases hcov y hy with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h
  have hv4_v3 : dot v4 v3 = 0 := by rw [← hv3_v4]; simp only [dot, mul_comm]
  have hv5_v3 : dot v5 v3 = 0 := by rw [← hv3_v5]; simp only [dot, mul_comm]
  have hv5_v4 : dot v5 v4 = 0 := by rw [← hv4_v5]; simp only [dot, mul_comm]
  have h3_nohalf : ¬ (2 * H3.card = 2 ^ Fintype.card R ∧ ((vecSupp (res v3)).card = 1 ∨ (vecSupp (res v3)).card = 2)) :=
    fun ⟨hh, hs⟩ => single_twin_density_half_impossible h12 hv1 hv3_ne hv4_ne hv5_ne hv3_v1 hv4_v1 hv5_v1
      hv3_eq hv4_eq hv5_eq hv3_v4 hv3_v5 hnt3 hnt4 hnt5 hcov hs hh
  have h4_nohalf : ¬ (2 * H4.card = 2 ^ Fintype.card R ∧ ((vecSupp (res v4)).card = 1 ∨ (vecSupp (res v4)).card = 2)) :=
    fun ⟨hh, hs⟩ => single_twin_density_half_impossible h12 hv1 hv4_ne hv3_ne hv5_ne hv4_v1 hv3_v1 hv5_v1
      hv4_eq hv3_eq hv5_eq hv4_v3 hv4_v5 hnt4 hnt3 hnt5 hcov4 hs hh
  have h5_nohalf : ¬ (2 * H5.card = 2 ^ Fintype.card R ∧ ((vecSupp (res v5)).card = 1 ∨ (vecSupp (res v5)).card = 2)) :=
    fun ⟨hh, hs⟩ => single_twin_density_half_impossible h12 hv1 hv5_ne hv3_ne hv4_ne hv5_v1 hv3_v1 hv4_v1
      hv5_eq hv3_eq hv4_eq hv5_v3 hv5_v4 hnt5 hnt3 hnt4 hcov5 hs hh
  have hc3 := hcl3.resolve_left h3_nohalf
  have hc4 := hcl4.resolve_left h4_nohalf
  have hc5 := hcl5.resolve_left h5_nohalf
  -- Helper union-card inequalities
  have hunion2 : ∀ A B C : Finset (R → ℝ), (A ∪ B ∪ C).card + (A ∩ B).card ≤ A.card + B.card + C.card := by
    intro A B C
    have h1 := Finset.card_union_le (A ∪ B) C
    have h2 := Finset.card_union_add_card_inter A B
    omega
  have hunion3 : ∀ A B C : Finset (R → ℝ),
      (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card ≤ A.card + B.card + C.card := by
    intro A B C
    have h1 := Finset.card_union_add_card_inter (A ∪ B) C
    have h2 := Finset.card_union_add_card_inter A B
    have h3 : (A ∩ C).card ≤ ((A ∪ B) ∩ C).card :=
      Finset.card_le_card (fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_union_left B (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
    omega
  have hpow_pos : 0 < 2 ^ Fintype.card R := by positivity
  set N := 2 ^ Fintype.card R
  set n3 := H3.card
  set n4 := H4.card
  set n5 := H5.card
  have hcov_le : N ≤ (H3 ∪ H4 ∪ H5).card := hcov_card
  -- Case split on the 3 remaining tiers (3/8, 5/16, ≤ 35/128) for H3, H4, H5!
  rcases hc3 with ⟨h3c, c3, w3, k3, hc3_ne, hw3, hr3_eq, ht3, hs3⟩ |
                  ⟨h3c, c3, w3, k3, hc3_ne, hw3, hr3_eq, ht3, hs3⟩ | h3c <;>
  rcases hc4 with ⟨h4c, c4, w4, k4, hc4_ne, hw4, hr4_eq, ht4, hs4⟩ |
                  ⟨h4c, c4, w4, k4, hc4_ne, hw4, hr4_eq, ht4, hs4⟩ | h4c <;>
  rcases hc5 with ⟨h5c, c5, w5, k5, hc5_ne, hw5, hr5_eq, ht5, hs5⟩ |
                  ⟨h5c, c5, w5, k5, hc5_ne, hw5, hr5_eq, ht5, hs5⟩ | h5c
  · -- 3/8, 3/8, 3/8
    have h34 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H4).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv4_eq hv3_v4 hc3_ne hc4_ne hw3 hw4 hr3_eq hr4_eq ht3 ht4 hs3 hs4
    have h35 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H5).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv5_eq hv3_v5 hc3_ne hc5_ne hw3 hw5 hr3_eq hr5_eq ht3 ht5 hs3 hs5
    have hu := hunion3 H3 H4 H5; omega
  · -- 3/8, 3/8, 5/16
    have h34 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H4).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv4_eq hv3_v4 hc3_ne hc4_ne hw3 hw4 hr3_eq hr4_eq ht3 ht4 hs3 hs4
    have hu := hunion2 H3 H4 H5; omega
  · -- 3/8, 3/8, ≤ 35/128
    have h34 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H4).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv4_eq hv3_v4 hc3_ne hc4_ne hw3 hw4 hr3_eq hr4_eq ht3 ht4 hs3 hs4
    have hu := hunion2 H3 H4 H5; omega
  · -- 3/8, 5/16, 3/8
    have h35 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H5).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv5_eq hv3_v5 hc3_ne hc5_ne hw3 hw5 hr3_eq hr5_eq ht3 ht5 hs3 hs5
    have hperm : H3 ∪ H4 ∪ H5 = H3 ∪ H5 ∪ H4 := Finset.union_right_comm H3 H4 H5
    rw [hperm] at hcov_card
    have hu := hunion2 H3 H5 H4; omega
  · -- 3/8, 5/16, 5/16
    have h34 : 1 ≤ (H3 ∩ H4).card := twin_slice_3_8_5_16_pos hc3_ne hc4_ne hw3 hw4 hr3_eq hr4_eq ht3 ht4 hs3 hs4
    have hu := hunion2 H3 H4 H5; omega
  · -- 3/8, 5/16, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- 3/8, ≤ 35/128, 3/8
    have h35 : 2 ^ Fintype.card R ≤ 8 * (H3 ∩ H5).card := twin_slice_overlap_3_8_3_8 h12 hv3_eq hv5_eq hv3_v5 hc3_ne hc5_ne hw3 hw5 hr3_eq hr5_eq ht3 ht5 hs3 hs5
    have hperm : H3 ∪ H4 ∪ H5 = H3 ∪ H5 ∪ H4 := Finset.union_right_comm H3 H4 H5
    rw [hperm] at hcov_card
    have hu := hunion2 H3 H5 H4; omega
  · -- 3/8, ≤ 35/128, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- 3/8, ≤ 35/128, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, 3/8, 3/8
    have h45 : 2 ^ Fintype.card R ≤ 8 * (H4 ∩ H5).card := twin_slice_overlap_3_8_3_8 h12 hv4_eq hv5_eq hv4_v5 hc4_ne hc5_ne hw4 hw5 hr4_eq hr5_eq ht4 ht5 hs4 hs5
    have hperm : H3 ∪ H4 ∪ H5 = H4 ∪ H5 ∪ H3 := by rw [Finset.union_comm H3 H4, Finset.union_right_comm]
    rw [hperm] at hcov_card
    have hu := hunion2 H4 H5 H3; omega
  · -- 5/16, 3/8, 5/16
    have h43 : 1 ≤ (H4 ∩ H3).card := twin_slice_3_8_5_16_pos hc4_ne hc3_ne hw4 hw3 hr4_eq hr3_eq ht4 ht3 hs4 hs3
    have hperm : H3 ∪ H4 ∪ H5 = H4 ∪ H3 ∪ H5 := by rw [Finset.union_comm H3 H4]
    rw [hperm] at hcov_card
    have hu := hunion2 H4 H3 H5; omega
  · -- 5/16, 3/8, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, 5/16, 3/8
    have h53 : 1 ≤ (H5 ∩ H3).card := twin_slice_3_8_5_16_pos hc5_ne hc3_ne hw5 hw3 hr5_eq hr3_eq ht5 ht3 hs5 hs3
    have hperm : H3 ∪ H4 ∪ H5 = H5 ∪ H3 ∪ H4 := by rw [Finset.union_comm (H3 ∪ H4) H5, ← Finset.union_assoc]
    rw [hperm] at hcov_card
    have hu := hunion2 H5 H3 H4; omega
  · -- 5/16, 5/16, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, 5/16, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, ≤ 35/128, 3/8
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, ≤ 35/128, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- 5/16, ≤ 35/128, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, 3/8, 3/8
    have h45 : 2 ^ Fintype.card R ≤ 8 * (H4 ∩ H5).card := twin_slice_overlap_3_8_3_8 h12 hv4_eq hv5_eq hv4_v5 hc4_ne hc5_ne hw4 hw5 hr4_eq hr5_eq ht4 ht5 hs4 hs5
    have hperm : H3 ∪ H4 ∪ H5 = H4 ∪ H5 ∪ H3 := by rw [Finset.union_comm H3 H4, Finset.union_right_comm]
    rw [hperm] at hcov_card
    have hu := hunion2 H4 H5 H3; omega
  · -- ≤ 35/128, 3/8, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, 3/8, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, 5/16, 3/8
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, 5/16, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, 5/16, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, ≤ 35/128, 3/8
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, ≤ 35/128, 5/16
    have hu := hunion2 H3 H4 H5; omega
  · -- ≤ 35/128, ≤ 35/128, ≤ 35/128
    have hu := hunion2 H3 H4 H5; omega

#print axioms single_twin_r5_controllable

end AguilarBinaryControllability
