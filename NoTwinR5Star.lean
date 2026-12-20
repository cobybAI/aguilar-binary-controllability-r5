import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.NoTwinR5
import Aguilar.NoTwinR5Family2G

/-!
# Batch 14: Star-Bound Closure of All 12 Non-`(A, A, *, D)` Mixed Tier-D Tuples

Using `cond_density_tierD_lt_one_third` (from `NoTwinR5Family2G.lean`) and the exact
pairwise overlaps `overlap_AB`, `overlap_AC`, `overlap_BB`, `overlap_BC`, `overlap_CC`
(from `NoTwinR5.lean`), every vector `v` in `{B, C, D}` orthogonal to a hub `v2 ∈ {A, B, C}`
(with `v ∈ {C, D}` when `v2 ∈ C`, `v ∈ {B, C, D}` when `v2 ∈ {A, B}`) satisfies the
strict conditional density bound `3 * |H_v ∩ G_{v2}| < |G_{v2}|`.

Consequently, all 12 mixed Tier-D tuples with at most one Tier A vector (plus the 3
`(X, D, D, D)` tuples) are unconditionally controllable, bringing kernel-verified
Regime C coverage to 31 / 35 tuples (leaving only `(A, A, A, D)`, `(A, A, B, D)`,
`(A, A, C, D)`, `(A, A, D, D)`).
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

private lemma card_compl_inter_add_inter_eq {n : ℕ} (v2 v : Fin n → ℝ) :
    ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card +
    (((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)) ∩
     ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0))).card =
    ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card := by
  have h1 := Finset.filter_card_add_filter_neg_card_eq_card
    (s := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0))
    (p := fun b => dot v2 b = 0)
  have hA : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).filter (fun b => dot v2 b = 0) =
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)) ∩
      ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
  have hB : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).filter (fun b => ¬ dot v2 b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0) := by
    ext b; simp only [Finset.mem_filter, ne_eq]; tauto
  rw [hA, hB] at h1
  omega

private lemma card_G_of_H {n : ℕ} (v2 : Fin n → ℝ) :
    ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card +
    ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)).card = 2 ^ n := by
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
  rw [card_boolCubeOn, Fintype.card_fin] at h
  have hne : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by
    ext b; simp only [Finset.mem_filter, ne_eq]
  rw [hne] at h
  omega

/-- Strict `< 1/3` conditional density on `G_{v2}` for `v ∈ {B, C, D}` when `v2` is Tier A. -/
theorem cond_density_BCD_given_A_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2) (hv : IsTierB v ∨ IsTierC v ∨ IsTierD v) (hdv : dot v2 v = 0) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  have hG := card_G_of_H v2
  have hH2 := h2.1
  have hsplit := card_compl_inter_add_inter_eq v2 v
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  rcases hv with hB | hC | hD
  · have hHB := hB.1
    have hov := overlap_AB h2 hB hdv
    omega
  · have hHC := hC.1
    have hov := overlap_AC h2 hC hdv
    omega
  · exact cond_density_tierD_lt_one_third (Or.inl h2) hD hdv

/-- Strict `< 1/3` conditional density on `G_{v2}` for `v ∈ {B, C, D}` when `v2` is Tier B. -/
theorem cond_density_BCD_given_B_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierB v2) (hv : IsTierB v ∨ IsTierC v ∨ IsTierD v) (hdv : dot v2 v = 0) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  have hG := card_G_of_H v2
  have hH2 := h2.1
  have hsplit := card_compl_inter_add_inter_eq v2 v
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  rcases hv with hB | hC | hD
  · have hHB := hB.1
    have hov := overlap_BB h2 hB hdv
    omega
  · have hHC := hC.1
    have hov := overlap_BC h2 hC hdv
    omega
  · exact cond_density_tierD_lt_one_third (Or.inr (Or.inl h2)) hD hdv

/-- Strict `< 1/3` conditional density on `G_{v2}` for `v ∈ {C, D}` when `v2` is Tier C. -/
theorem cond_density_CD_given_C_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierC v2) (hv : IsTierC v ∨ IsTierD v) (hdv : dot v2 v = 0) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  have hG := card_G_of_H v2
  have hH2 := h2.1
  have hsplit := card_compl_inter_add_inter_eq v2 v
  have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
  rcases hv with hC | hD
  · have hHC := hC.1
    have hov := overlap_CC h2 hC hdv
    omega
  · exact cond_density_tierD_lt_one_third (Or.inr (Or.inr h2)) hD hdv

/-- **Unified Star-Bound Controllability (15/35 Regime C tuples: all 12 mixed Tier-D tuples
with at most one Tier A vector, plus the 3 `(X, D, D, D)` tuples):**
If `v2` is the highest-tier hub and `v3, v4, v5` are orthogonal to `v2` in the eligible
lower-or-equal tiers (with at most one Tier A total), then `∃ b ∈ {0, 1}^n` avoiding all four. -/
theorem no_twin_star_controllable {n : ℕ}
    (v2 v3 v4 v5 : Fin n → ℝ)
    (hd23 : dot v2 v3 = 0) (hd24 : dot v2 v4 = 0) (hd25 : dot v2 v5 = 0)
    (htier :
      (IsTierA v2 ∧ (IsTierB v3 ∨ IsTierC v3 ∨ IsTierD v3) ∧
                    (IsTierB v4 ∨ IsTierC v4 ∨ IsTierD v4) ∧
                    (IsTierB v5 ∨ IsTierC v5 ∨ IsTierD v5)) ∨
      (IsTierB v2 ∧ (IsTierB v3 ∨ IsTierC v3 ∨ IsTierD v3) ∧
                    (IsTierB v4 ∨ IsTierC v4 ∨ IsTierD v4) ∧
                    (IsTierB v5 ∨ IsTierC v5 ∨ IsTierD v5)) ∨
      (IsTierC v2 ∧ (IsTierC v3 ∨ IsTierD v3) ∧
                    (IsTierC v4 ∨ IsTierD v4) ∧
                    (IsTierC v5 ∨ IsTierD v5))) :
    ∃ b ∈ boolCubeOn (Fin n),
      dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0 := by
  have hbounds :
      3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card ∧
      3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v4 b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card ∧
      3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v5 b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
    rcases htier with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩
    · exact ⟨cond_density_BCD_given_A_lt_one_third h2 h3 hd23,
             cond_density_BCD_given_A_lt_one_third h2 h4 hd24,
             cond_density_BCD_given_A_lt_one_third h2 h5 hd25⟩
    · exact ⟨cond_density_BCD_given_B_lt_one_third h2 h3 hd23,
             cond_density_BCD_given_B_lt_one_third h2 h4 hd24,
             cond_density_BCD_given_B_lt_one_third h2 h5 hd25⟩
    · exact ⟨cond_density_CD_given_C_lt_one_third h2 h3 hd23,
             cond_density_CD_given_C_lt_one_third h2 h4 hd24,
             cond_density_CD_given_C_lt_one_third h2 h5 hd25⟩
  rcases hbounds with ⟨hb3, hb4, hb5⟩
  let G2 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)
  let B3 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b = 0)
  let B4 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v4 b = 0)
  let B5 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v5 b = 0)
  have hlt : (B3 ∪ B4 ∪ B5).card < G2.card := by
    have h1 := Finset.card_union_le (B3 ∪ B4) B5
    have h2' := Finset.card_union_le B3 B4
    change 3 * B3.card < G2.card at hb3
    change 3 * B4.card < G2.card at hb4
    change 3 * B5.card < G2.card at hb5
    omega
  obtain ⟨b, hbG2, hbNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_filter] at hbG2
  simp only [Finset.mem_union, B3, B4, B5, Finset.mem_filter, not_or, not_and] at hbNot
  exact ⟨b, hbG2.1, hbG2.2, hbNot.1.1 hbG2.1 hbG2.2, hbNot.1.2 hbG2.1 hbG2.2, hbNot.2 hbG2.1 hbG2.2⟩

end AguilarBinaryControllability
