import Aguilar.NoTwinR5Family1A
import Aguilar.NoTwinR5Family1B

/-!
# Regime C (`t = 0`), Family 1: Conditional Density `< 1/2` on `G23` for Overlapping Tier A Pairs

This module completes the unconditional closure of the final 4 twin-free tier combinations
`(A, A, A, D)`, `(A, A, B, D)`, `(A, A, C, D)`, `(A, A, D, D)` (and in fact all `(A, A, *, *)`
combinations of pairwise orthogonal non-twin eigenvectors of a simple graph adjacency matrix `A`
with pairwise distinct eigenvalues).

Combining the disjoint-support (`e = 0`) closure in `NoTwinR5Family1B` with the overlapping-support
closures (`e = 4` and `e = 2`) proved here yields `2 * |H_v ∩ G23| < |G23|` for every non-twin
eigenvector `v` orthogonal to `v1, v2, v3`, hence `|H_{v4} ∩ G23| + |H_{v5} ∩ G23| < |G23|`.
-/

namespace AguilarBinaryControllability

open scoped Classical

/-! ### 1. Basic Support, Complement, and Sign-Extraction Helpers -/

/-- If `v` is non-twin, orthogonal to `v1 > 0`, and `v|_{U^c} = c_u • wu` has equal-mag
support of size `1` or `2`, then `v` cannot vanish identically on `U`. -/
private lemma exists_nonzero_on_U_of_s1_s2 {n : ℕ} (U : Finset (Fin n)) {v1 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (c_u : ℝ) (wu : {x : Fin n // x ∉ U} → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu)
    (hs : (vecSupp wu).card = 1 ∨ (vecSupp wu).card = 2) :
    ∃ x ∈ U, v x ≠ 0 := by
  by_contra hzero
  push_neg at hzero
  rcases hs with hs1 | hs2
  · obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hs1
    have hwi : wu i ≠ 0 := mem_vecSupp.mp (by rw [hi_eq]; simp)
    have hvi : v i.1 ≠ 0 := by
      have := congrFun hu_eq i; simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]; exact mul_ne_zero hcu hwi
    have hsum : dot v v1 = v i.1 * v1 i.1 := by
      unfold dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1)]
      have h0 : ∑ x ∈ Finset.univ.erase i.1, v x * v1 x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        by_cases hxU : x ∈ U
        · rw [hzero x hxU, zero_mul]
        · have hne : (⟨x, hxU⟩ : {y : Fin n // y ∉ U}) ≠ i := fun h =>
            (Finset.mem_erase.mp hx).1 (congrArg Subtype.val h)
          have hwx : wu ⟨x, hxU⟩ = 0 := Classical.byContradiction fun h => by
            have hm : (⟨x, hxU⟩ : {y : Fin n // y ∉ U}) ∈ vecSupp wu := mem_vecSupp.mpr h
            rw [hi_eq, Finset.mem_singleton] at hm; exact hne hm
          have hvx : v x = 0 := by
            have := congrFun hu_eq ⟨x, hxU⟩; simp only [Pi.smul_apply, smul_eq_mul, hwx, mul_zero] at this
            exact this
          rw [hvx, zero_mul]
      rw [h0, add_zero]
    rw [hsum] at hd1
    exact mul_ne_zero hvi (ne_of_gt (hv1 i.1)) hd1
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp hs2
    have hwi : wu i ≠ 0 := mem_vecSupp.mp (by rw [hij_eq]; simp)
    have hwj : wu j ≠ 0 := mem_vecSupp.mp (by rw [hij_eq]; simp)
    have hvi : v i.1 = c_u * wu i := by
      have := congrFun hu_eq i; simpa [Pi.smul_apply, smul_eq_mul] using this
    have hvj : v j.1 = c_u * wu j := by
      have := congrFun hu_eq j; simpa [Pi.smul_apply, smul_eq_mul] using this
    have hij_val : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    have hother : ∀ x : Fin n, x ≠ i.1 → x ≠ j.1 → v x = 0 := by
      intro x hxi hxj
      by_cases hxU : x ∈ U
      · exact hzero x hxU
      · have hwx : wu ⟨x, hxU⟩ = 0 := Classical.byContradiction fun h => by
          have hm : (⟨x, hxU⟩ : {y : Fin n // y ∉ U}) ∈ vecSupp wu := mem_vecSupp.mpr h
          rw [hij_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h1 | h2
          · exact hxi (congrArg Subtype.val h1)
          · exact hxj (congrArg Subtype.val h2)
        have := congrFun hu_eq ⟨x, hxU⟩; simp only [Pi.smul_apply, smul_eq_mul, hwx, mul_zero] at this
        exact this
    have hsum : dot v v1 = v i.1 * v1 i.1 + v j.1 * v1 j.1 := by
      unfold dot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.1)]
      have hjmem : j.1 ∈ Finset.univ.erase i.1 := Finset.mem_erase.mpr ⟨hij_val.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      have h0 : ∑ x ∈ (Finset.univ.erase i.1).erase j.1, v x * v1 x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hxj : x ≠ j.1 := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        rw [hother x hxi hxj, zero_mul]
      rw [h0, add_zero]
    rcases hwu i with hi1 | hi0 | hi1 <;> rcases hwu j with hj1 | hj0 | hj1
    all_goals try exact hwi hi0
    all_goals try exact hwj hj0
    · -- both -1: same sign, contradicts dot v v1 = 0
      rw [hsum, hvi, hvj, hi1, hj1] at hd1
      have hpos : 0 < v1 i.1 + v1 j.1 := add_pos (hv1 i.1) (hv1 j.1)
      have : -c_u * (v1 i.1 + v1 j.1) = 0 := by linarith
      exact mul_ne_zero (neg_ne_zero.mpr hcu) (ne_of_gt hpos) this
    · -- -1 and +1: twin vector!
      apply hnt
      refine ⟨i.1, j.1, v i.1, hij_val, by rw [hvi, hi1]; exact mul_ne_zero hcu (by norm_num), ?_⟩
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      by_cases hxi : x = i.1
      · subst hxi; simp [hij_val]
      · by_cases hxj : x = j.1
        · subst hxj; simp [hij_val.symm]; rw [hvi, hvj, hi1, hj1]; ring
        · simp [hxi, hxj, hother x hxi hxj]
    · -- +1 and -1: twin vector!
      apply hnt
      refine ⟨i.1, j.1, v i.1, hij_val, by rw [hvi, hi1]; exact mul_ne_zero hcu (by norm_num), ?_⟩
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      by_cases hxi : x = i.1
      · subst hxi; simp [hij_val]
      · by_cases hxj : x = j.1
        · subst hxj; simp [hij_val.symm]; rw [hvi, hvj, hi1, hj1]; ring
        · simp [hxi, hxj, hother x hxi hxj]
    · -- both +1: same sign
      rw [hsum, hvi, hvj, hi1, hj1] at hd1
      have hpos : 0 < v1 i.1 + v1 j.1 := add_pos (hv1 i.1) (hv1 j.1)
      have : c_u * (v1 i.1 + v1 j.1) = 0 := by linarith
      exact mul_ne_zero hcu (ne_of_gt hpos) this

/-- Sign extraction from `{0, t}`: if `x = 0 ∨ x = t`, then `x = (z : ℝ) * t` for some `z ∈ signVals`. -/
private lemma sign_of_mem_pair {x t : ℝ} (h : x = 0 ∨ x = t) :
    ∃ z : Int, z ∈ signVals ∧ x = (z : ℝ) * t := by
  rcases h with rfl | rfl
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨1, by decide, by simp⟩

/-- Sign extraction from a difference of two elements of `{0, t}`. -/
private lemma sign_of_sub_mem_pair {x y t : ℝ} (hx : x = 0 ∨ x = t) (hy : y = 0 ∨ y = t) :
    ∃ z : Int, z ∈ signVals ∧ y - x = (z : ℝ) * t := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨0, by decide, by ring⟩
  · exact ⟨1, by decide, by ring⟩
  · exact ⟨-1, by decide, by ring⟩
  · exact ⟨0, by decide, by ring⟩

/-- Orthogonality of two sign vectors forces their support intersection to have even cardinality. -/
private lemma sign_orth_inter_even {n : ℕ} {w2 w3 : Fin n → ℝ}
    (hw2 : IsSignVec w2) (hw3 : IsSignVec w3) (horth : dot w2 w3 = 0) :
    Even (vecSupp w2 ∩ vecSupp w3).card := by
  let I := vecSupp w2 ∩ vecSupp w3
  let Ipos := I.filter (fun x => w2 x * w3 x = 1)
  let Ineg := I.filter (fun x => w2 x * w3 x = -1)
  have hpart : ∀ x ∈ I, w2 x * w3 x = 1 ∨ w2 x * w3 x = -1 := by
    intro x hx
    rw [Finset.mem_inter, mem_vecSupp, mem_vecSupp] at hx
    rcases hw2 x with h2 | h2 | h2 <;> rcases hw3 x with h3 | h3 | h3
    all_goals try exact absurd h2 hx.1
    all_goals try exact absurd h3 hx.2
    all_goals rw [h2, h3]; norm_num
  have hsum : dot w2 w3 = (Ipos.card : ℝ) - (Ineg.card : ℝ) := by
    have hsub : dot w2 w3 = ∑ x ∈ I, w2 x * w3 x := by
      unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxI
      by_cases h2 : w2 x = 0
      · rw [h2, zero_mul]
      · have h3 : w3 x = 0 := Classical.byContradiction fun h3 =>
          hxI (Finset.mem_inter.mpr ⟨mem_vecSupp.mpr h2, mem_vecSupp.mpr h3⟩)
        rw [h3, mul_zero]
    rw [hsub, ← Finset.sum_filter_add_sum_filter_not I (fun x => w2 x * w3 x = 1)]
    have h1 : ∑ x ∈ Ipos, w2 x * w3 x = (Ipos.card : ℝ) := by
      calc ∑ x ∈ Ipos, w2 x * w3 x = ∑ _x ∈ Ipos, (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = (Ipos.card : ℝ) := by simp
    have hneg_eq : I.filter (fun x => ¬ w2 x * w3 x = 1) = Ineg := by
      ext x; simp only [Ineg, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hne⟩; exact ⟨hx, (hpart x hx).resolve_left hne⟩
      · rintro ⟨hx, hneg⟩; exact ⟨hx, by linarith⟩
    have h2 : ∑ x ∈ Ineg, w2 x * w3 x = -(Ineg.card : ℝ) := by
      calc ∑ x ∈ Ineg, w2 x * w3 x = ∑ _x ∈ Ineg, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
        _ = -(Ineg.card : ℝ) := by simp
    rw [hneg_eq, h1, h2]; ring
  rw [hsum] at horth
  have hcard_eq : Ipos.card = Ineg.card := by
    have : (Ipos.card : ℝ) = (Ineg.card : ℝ) := by linarith
    exact Nat.cast_injective this
  have hcard_sum : I.card = Ipos.card + Ineg.card := by
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_left.mpr fun x h1 h2 => by
      have hp := (Finset.mem_filter.mp h1).2
      have hn := (Finset.mem_filter.mp h2).2
      linarith
    have hunion : I = Ipos ∪ Ineg := by
      ext x; simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; rcases hpart x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  dsimp only [I] at hcard_sum
  exact ⟨Ipos.card, by omega⟩

/-! ### 2. Full Overlap `e = 4`: `(4, 2) × (4, 2)` on the Same 4-Vertex Support -/

set_option maxHeartbeats 600000 in
/-- Complete closure for `e = 4`: `w2, w3` are orthogonal `(4, 2)` sign vectors with the
same 4-vertex support `U = vecSupp w2 = vecSupp w3`. -/
private lemma cond_density_G23_e4 {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hw2 : IsSignVec w2) (hw3 : IsSignVec w3)
    (hs2 : (vecSupp w2).card = 4 ∧ (negSupp w2).card = 2)
    (hs3 : (vecSupp w3).card = 4 ∧ (negSupp w3).card = 2)
    (hsupp_eq : vecSupp w2 = vecSupp w3)
    (h23 : dot w2 w3 = 0) (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let U := vecSupp w2
  have h2U : ∀ x ∉ U, w2 x = 0 := fun x hx => Classical.byContradiction fun h => hx (mem_vecSupp.mpr h)
  have h3U : ∀ x ∉ U, w3 x = 0 := fun x hx => Classical.byContradiction fun h =>
    hx (by rw [show U = vecSupp w3 from hsupp_eq]; exact mem_vecSupp.mpr h)
  -- Partition U into pos2 = U \ negSupp w2 (card 2) and neg2 = negSupp w2 (card 2)
  have hneg2_sub : negSupp w2 ⊆ U := fun x hx => mem_vecSupp.mpr (by
    have := (Finset.mem_filter.mp hx).2; linarith)
  have hpos2_card : (U \ negSupp w2).card = 2 := by rw [Finset.card_sdiff hneg2_sub, hs2.1, hs2.2]
  obtain ⟨p0, p1, hp01, hpos2_eq⟩ := Finset.card_eq_two.mp hpos2_card
  obtain ⟨m0, m1, hm01, hneg2_eq⟩ := Finset.card_eq_two.mp hs2.2
  have hU_eq : U = {p0, p1, m0, m1} := by
    have hu := Finset.sdiff_union_of_subset hneg2_sub
    rw [hpos2_eq, hneg2_eq] at hu
    ext x; rw [← hu]; simp; tauto
  have hpm : ∀ x ∈ ({p0, p1} : Finset (Fin n)), x ∉ ({m0, m1} : Finset (Fin n)) := by
    intro x hx; rw [← hpos2_eq, Finset.mem_sdiff] at hx; rw [← hneg2_eq]; exact hx.2
  have hp0m0 : p0 ≠ m0 := fun h => hpm p0 (by simp) (by simp [h])
  have hp0m1 : p0 ≠ m1 := fun h => hpm p0 (by simp) (by simp [h])
  have hp1m0 : p1 ≠ m0 := fun h => hpm p1 (by simp) (by simp [h])
  have hp1m1 : p1 ≠ m1 := fun h => hpm p1 (by simp) (by simp [h])
  have hw2_pos : ∀ x ∈ ({p0, p1} : Finset (Fin n)), w2 x = 1 := by
    intro x hx; rw [← hpos2_eq, Finset.mem_sdiff] at hx
    rcases hw2 x with h | h | h
    · exact absurd (by simp [negSupp, h]) hx.2
    · exact absurd h (mem_vecSupp.mp hx.1)
    · exact h
  have hw2_neg : ∀ x ∈ ({m0, m1} : Finset (Fin n)), w2 x = -1 := by
    intro x hx; rw [← hneg2_eq, negSupp, Finset.mem_filter] at hx; exact hx.2
  -- w3 is ±1 on each of p0, p1, m0, m1; sum of w3 = 0 and sum of w2*w3 = 0
  -- forces w3 p0 + w3 p1 = 0 AND w3 m0 + w3 m1 = 0!
  have hw3_nz : ∀ x ∈ U, w3 x = 1 ∨ w3 x = -1 := by
    intro x hx; rw [show U = vecSupp w3 from hsupp_eq] at hx
    rcases hw3 x with h | h | h
    · exact Or.inr h
    · exact absurd h (mem_vecSupp.mp hx)
    · exact Or.inl h
  have hsum_U : ∀ f : Fin n → ℝ, (∀ x ∉ U, f x = 0) →
      ∑ x : Fin n, f x = f p0 + f p1 + f m0 + f m1 := by
    intro f hf
    have hsub : ∑ x : Fin n, f x = ∑ x ∈ U, f x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact hf x hx
    rw [hsub, hU_eq]
    rw [Finset.sum_insert (by simp [hp01, hp0m0, hp0m1] : p0 ∉ ({p1, m0, m1} : Finset _)),
        Finset.sum_insert (by simp [hp1m0, hp1m1] : p1 ∉ ({m0, m1} : Finset _)),
        Finset.sum_insert (by simp [hm01] : m0 ∉ ({m1} : Finset _)), Finset.sum_singleton]
    ring
  have h23_eq : w3 p0 + w3 p1 - w3 m0 - w3 m1 = 0 := by
    have := hsum_U (fun x => w2 x * w3 x) (fun x hx => by dsimp only; rw [h2U x hx, zero_mul])
    have hw2p0 := hw2_pos p0 (by simp); have hw2p1 := hw2_pos p1 (by simp)
    have hw2m0 := hw2_neg m0 (by simp); have hw2m1 := hw2_neg m1 (by simp)
    unfold dot at h23; rw [this] at h23; dsimp only at h23; rw [hw2p0, hw2p1, hw2m0, hw2m1] at h23; linarith
  have h3_sum0 : w3 p0 + w3 p1 + w3 m0 + w3 m1 = 0 := by
    have hneg3_sub : negSupp w3 ⊆ U := fun x hx => by
      rw [show U = vecSupp w3 from hsupp_eq]
      exact mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
    have hpos3_card : (U \ negSupp w3).card = 2 := by
      rw [Finset.card_sdiff hneg3_sub, show U.card = 4 from hs2.1, hs3.2]
    have hs : ∑ x ∈ U, w3 x = ((U \ negSupp w3).card : ℝ) - ((negSupp w3).card : ℝ) := by
      rw [← Finset.sum_sdiff hneg3_sub]
      have h1 : ∑ x ∈ negSupp w3, w3 x = -((negSupp w3).card : ℝ) := by
        calc ∑ x ∈ negSupp w3, w3 x = ∑ _x ∈ negSupp w3, (-1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          _ = -((negSupp w3).card : ℝ) := by simp
      have h2 : ∑ x ∈ U \ negSupp w3, w3 x = ((U \ negSupp w3).card : ℝ) := by
        calc ∑ x ∈ U \ negSupp w3, w3 x = ∑ _x ∈ U \ negSupp w3, (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => by
                rw [Finset.mem_sdiff] at hx
                rcases hw3_nz x hx.1 with h | h
                · exact h
                · exact absurd (by simp [negSupp, h]) hx.2
          _ = ((U \ negSupp w3).card : ℝ) := by simp
      rw [h1, h2]; ring
    have hsub : ∑ x : Fin n, w3 x = ∑ x ∈ U, w3 x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact h3U x hx
    rw [hsum_U w3 h3U] at hsub
    rw [hsub, hs, hpos3_card, hs3.2]; norm_num
  -- Order (i0, i1) ∈ {p0, p1} so w3 i0 = 1, w3 i1 = -1; and (i2, i3) ∈ {m0, m1} so w3 i2 = 1, w3 i3 = -1!
  have hp_opp : (w3 p0 = 1 ∧ w3 p1 = -1) ∨ (w3 p0 = -1 ∧ w3 p1 = 1) := by
    rcases hw3_nz p0 (by rw [hU_eq]; simp) with h | h <;>
    rcases hw3_nz p1 (by rw [hU_eq]; simp) with h' | h' <;>
    first | exact Or.inl ⟨h, h'⟩ | exact Or.inr ⟨h, h'⟩ | linarith
  have hm_opp : (w3 m0 = 1 ∧ w3 m1 = -1) ∨ (w3 m0 = -1 ∧ w3 m1 = 1) := by
    rcases hw3_nz m0 (by rw [hU_eq]; simp) with h | h <;>
    rcases hw3_nz m1 (by rw [hU_eq]; simp) with h' | h' <;>
    first | exact Or.inl ⟨h, h'⟩ | exact Or.inr ⟨h, h'⟩ | linarith
  obtain ⟨i0, i1, hi01, hU_p, hw2_0, hw2_1, hw3_0, hw3_1⟩ :
      ∃ i0 i1 : Fin n, i0 ≠ i1 ∧ ({i0, i1} : Finset (Fin n)) = {p0, p1} ∧
        w2 i0 = 1 ∧ w2 i1 = 1 ∧ w3 i0 = 1 ∧ w3 i1 = -1 := by
    rcases hp_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨p0, p1, hp01, rfl, hw2_pos p0 (by simp), hw2_pos p1 (by simp), h0, h1⟩
    · exact ⟨p1, p0, hp01.symm, Finset.pair_comm p1 p0, hw2_pos p1 (by simp), hw2_pos p0 (by simp), h1, h0⟩
  obtain ⟨i2, i3, hi23, hU_m, hw2_2, hw2_3, hw3_2, hw3_3⟩ :
      ∃ i2 i3 : Fin n, i2 ≠ i3 ∧ ({i2, i3} : Finset (Fin n)) = {m0, m1} ∧
        w2 i2 = -1 ∧ w2 i3 = -1 ∧ w3 i2 = 1 ∧ w3 i3 = -1 := by
    rcases hm_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨m0, m1, hm01, rfl, hw2_neg m0 (by simp), hw2_neg m1 (by simp), h0, h1⟩
    · exact ⟨m1, m0, hm01.symm, Finset.pair_comm m1 m0, hw2_neg m1 (by simp), hw2_neg m0 (by simp), h1, h0⟩
  have hU_i : U = {i0, i1, i2, i3} := by
    ext x; rw [hU_eq]
    have hp : x ∈ ({i0, i1} : Finset (Fin n)) ↔ x ∈ ({p0, p1} : Finset (Fin n)) := by rw [hU_p]
    have hm : x ∈ ({i2, i3} : Finset (Fin n)) ↔ x ∈ ({m0, m1} : Finset (Fin n)) := by rw [hU_m]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hm ⊢
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hp.mpr (Or.inl rfl) with h | h <;> simp [h]
      · rcases hp.mpr (Or.inr rfl) with h | h <;> simp [h]
      · rcases hm.mpr (Or.inl rfl) with h | h <;> simp [h]
      · rcases hm.mpr (Or.inr rfl) with h | h <;> simp [h]
    · rintro (rfl | rfl | rfl | rfl)
      · rcases hp.mp (Or.inl rfl) with h | h <;> simp [h]
      · rcases hp.mp (Or.inr rfl) with h | h <;> simp [h]
      · rcases hm.mp (Or.inl rfl) with h | h <;> simp [h]
      · rcases hm.mp (Or.inr rfl) with h | h <;> simp [h]
  have h02 : i0 ≠ i2 := fun h => hpm i0 (by rw [← hU_p]; simp) (by rw [← hU_m]; simp [h])
  have h03 : i0 ≠ i3 := fun h => hpm i0 (by rw [← hU_p]; simp) (by rw [← hU_m]; simp [h])
  have h12 : i1 ≠ i2 := fun h => hpm i1 (by rw [← hU_p]; simp) (by rw [← hU_m]; simp [h])
  have h13 : i1 ≠ i3 := fun h => hpm i1 (by rw [← hU_p]; simp) (by rw [← hU_m]; simp [h])
  have hi0U : i0 ∈ U := by rw [hU_i]; simp
  have hi1U : i1 ∈ U := by rw [hU_i]; simp
  have hi2U : i2 ∈ U := by rw [hU_i]; simp
  have hi3U : i3 ∈ U := by rw [hU_i]; simp
  -- Orthogonality of v with w2, w3 gives v i3 = v i0 and v i2 = v i1!
  have hsum_Ui : ∀ f : Fin n → ℝ, (∀ x ∉ U, f x = 0) →
      ∑ x : Fin n, f x = f i0 + f i1 + f i2 + f i3 := by
    intro f hf
    have hsub : ∑ x : Fin n, f x = ∑ x ∈ U, f x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact hf x hx
    rw [hsub, hU_i]
    rw [Finset.sum_insert (by simp [hi01, h02, h03] : i0 ∉ ({i1, i2, i3} : Finset _)),
        Finset.sum_insert (by simp [h12, h13] : i1 ∉ ({i2, i3} : Finset _)),
        Finset.sum_insert (by simp [hi23] : i2 ∉ ({i3} : Finset _)), Finset.sum_singleton]
    ring
  have hv_orth2 : v i0 + v i1 - v i2 - v i3 = 0 := by
    have := hsum_Ui (fun x => w2 x * v x) (fun x hx => by dsimp only; rw [h2U x hx, zero_mul])
    unfold dot at hd2; rw [this] at hd2; dsimp only at hd2; rw [hw2_0, hw2_1, hw2_2, hw2_3] at hd2; linarith
  have hv_orth3 : v i0 - v i1 + v i2 - v i3 = 0 := by
    have := hsum_Ui (fun x => w3 x * v x) (fun x hx => by dsimp only; rw [h3U x hx, zero_mul])
    unfold dot at hd3; rw [this] at hd3; dsimp only at hd3; rw [hw3_0, hw3_1, hw3_2, hw3_3] at hd3; linarith
  have hv30 : v i3 = v i0 := by linarith
  have hv21 : v i2 = v i1 := by linarith
  -- Build mkB and explicit 8-element enumeration φ of G_U!
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let mkB (b0 b1 b2 b3 : ℝ) : {x : Fin n // x ∈ U} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2 else b3
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ U} → ℝ),
      ∑ x : {x : Fin n // x ∈ U}, f x.1 * b x =
        f i0 * b ⟨i0, hi0U⟩ + f i1 * b ⟨i1, hi1U⟩ + f i2 * b ⟨i2, hi2U⟩ + f i3 * b ⟨i3, hi3U⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ U}) =
        {⟨i0, hi0U⟩, ⟨i1, hi1U⟩, ⟨i2, hi2U⟩, ⟨i3, hi3U⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hU_i] at hx; simpa using hx
    rw [huniv]
    rw [Finset.sum_insert (by simp [hi01, h02, h03] : (⟨i0, hi0U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h12, h13] : (⟨i1, hi1U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [hi23] : (⟨i2, hi2U⟩ : {x // x ∈ U}) ∉ _), Finset.sum_singleton]
    ring
  have hmkB_vals : ∀ b0 b1 b2 b3 : ℝ,
      mkB b0 b1 b2 b3 ⟨i0, hi0U⟩ = b0 ∧ mkB b0 b1 b2 b3 ⟨i1, hi1U⟩ = b1 ∧
      mkB b0 b1 b2 b3 ⟨i2, hi2U⟩ = b2 ∧ mkB b0 b1 b2 b3 ⟨i3, hi3U⟩ = b3 := by
    intro b0 b1 b2 b3; refine ⟨by simp [mkB], by simp [mkB, hi01.symm],
      by simp [mkB, h02.symm, h12.symm], by simp [mkB, h03.symm, h13.symm, hi23.symm]⟩
  have hmkB_mem : ∀ b0 b1 b2 b3 : ℝ, (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) → (b3 = 0 ∨ b3 = 1) →
      b0 + b1 - b2 - b3 ≠ 0 → b0 - b1 + b2 - b3 ≠ 0 → mkB b0 b1 b2 b3 ∈ G_U := by
    intro b0 b1 b2 b3 h0 h1 h2 h3 hne2 hne3
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_, ?_⟩
    · rw [hsum_sub, (hmkB_vals _ _ _ _).1, (hmkB_vals _ _ _ _).2.1, (hmkB_vals _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _).2.2.2, hw2_0, hw2_1, hw2_2, hw2_3]; intro hz; exact hne2 (by linarith)
    · rw [hsum_sub, (hmkB_vals _ _ _ _).1, (hmkB_vals _ _ _ _).2.1, (hmkB_vals _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _).2.2.2, hw3_0, hw3_1, hw3_2, hw3_3]; intro hz; exact hne3 (by linarith)
  have hGU_pos : 0 < G_U.card := Finset.card_pos.mpr
    ⟨mkB 1 0 0 0, hmkB_mem 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  -- 4 key witnesses in G_U with values α, β, α + 2β, 2α + β
  let bA := mkB 1 0 0 0
  let bB := mkB 0 1 0 0
  let bC := mkB 1 1 1 0
  let bD := mkB 1 1 0 1
  have hbA : bA ∈ G_U := hmkB_mem 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbB : bB ∈ G_U := hmkB_mem 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbC : bC ∈ G_U := hmkB_mem 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbD : bD ∈ G_U := hmkB_mem 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvA : ∑ x : {x : Fin n // x ∈ U}, v x.1 * bA x = v i0 := by
    rw [hsum_sub]; simp [bA, hmkB_vals]
  have hvB : ∑ x : {x : Fin n // x ∈ U}, v x.1 * bB x = v i1 := by
    rw [hsum_sub]; simp [bB, hmkB_vals]
  have hvC : ∑ x : {x : Fin n // x ∈ U}, v x.1 * bC x = v i0 + 2 * v i1 := by
    rw [hsum_sub]; simp [bC, hmkB_vals]; linarith
  have hvD : ∑ x : {x : Fin n // x ∈ U}, v x.1 * bD x = 2 * v i0 + v i1 := by
    rw [hsum_sub]; simp [bD, hmkB_vals]; linarith
  -- Split on complement dichotomy!
  rcases compl_dichotomy U v with hzU | ⟨c_u, wu, hcu, hwu, hu_eq, hs1⟩ | ⟨c_u, wu, hcu, hwu, hu_eq, hs2'⟩ | hlarge
  · -- s' = 0: enumerate G_U (card 8) and apply geom_e4_s0!
    apply cond_density_G23_s0 U w2 w3 v h2U h3U hzU
    have hα : v i0 ≠ 0 := by
      intro h0
      have hv1_ne : v i1 ≠ 0 := by
        intro h1; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · rw [hU_i] at hxU; simp only [Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      have hd := hsum_Ui (fun x => v x * v1 x) (fun x hx => by dsimp only; rw [hzU x hx, zero_mul])
      unfold dot at hd1; rw [hd] at hd1; dsimp only at hd1; rw [h0, show v i3 = 0 by linarith, hv21] at hd1
      have : v i1 * (v1 i1 + v1 i2) = 0 := by linarith
      exact mul_ne_zero hv1_ne (ne_of_gt (add_pos (hv1 i1) (hv1 i2))) this
    have hβ : v i1 ≠ 0 := by
      intro h1
      have hd := hsum_Ui (fun x => v x * v1 x) (fun x hx => by dsimp only; rw [hzU x hx, zero_mul])
      unfold dot at hd1; rw [hd] at hd1; dsimp only at hd1; rw [h1, show v i2 = 0 by linarith, hv30] at hd1
      have : v i0 * (v1 i0 + v1 i3) = 0 := by linarith
      exact mul_ne_zero hα (ne_of_gt (add_pos (hv1 i0) (hv1 i3))) this
    let φ : Fin 8 → ({x : Fin n // x ∈ U} → ℝ) :=
      ![mkB 1 0 0 0, mkB 0 0 0 1, mkB 0 1 0 0, mkB 0 0 1 0,
        mkB 1 1 1 0, mkB 0 1 1 1, mkB 1 1 0 1, mkB 1 0 1 1]
    have hφ_mem : ∀ k : Fin 8, φ k ∈ G_U := by
      intro k; fin_cases k <;> exact hmkB_mem _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hφ_inj : Function.Injective φ := by
      let code : Fin 8 → ℕ × ℕ × ℕ × ℕ :=
        ![(1,0,0,0), (0,0,0,1), (0,1,0,0), (0,0,1,0), (1,1,1,0), (0,1,1,1), (1,1,0,1), (1,0,1,1)]
      have hce : ∀ k : Fin 8, (φ k ⟨i0, hi0U⟩, φ k ⟨i1, hi1U⟩, φ k ⟨i2, hi2U⟩, φ k ⟨i3, hi3U⟩) =
          (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2.1 : ℝ), ((code k).2.2.2 : ℝ)) := by
        intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
      have hci : Function.Injective code := by decide
      intro k1 k2 heq; apply hci
      have h1 := hce k1; have h2 := hce k2; rw [heq] at h1
      have ht := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.cast_inj] at ht
      exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 ht.2.2.2))
    have hφ_surj : ∀ b ∈ G_U, ∃ k : Fin 8, φ k = b := by
      intro b hb; rw [Finset.mem_filter] at hb
      have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0U⟩
      have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1U⟩
      have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2U⟩
      have hb3 := mem_boolCubeOn.mp hb.1 ⟨i3, hi3U⟩
      have hn2 := hb.2.1; have hn3 := hb.2.2
      rw [hsum_sub, hw2_0, hw2_1, hw2_2, hw2_3] at hn2
      rw [hsum_sub, hw3_0, hw3_1, hw3_2, hw3_3] at hn3
      have hmk : b = mkB (b ⟨i0, hi0U⟩) (b ⟨i1, hi1U⟩) (b ⟨i2, hi2U⟩) (b ⟨i3, hi3U⟩) := by
        ext ⟨x, hx⟩; simp only [mkB]; rw [hU_i] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · simp [hi01.symm]
        · simp [h02.symm, h12.symm]
        · simp [h03.symm, h13.symm, hi23.symm]
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
      all_goals try (rw [h0, h1, h2, h3] at hn2; norm_num at hn2)
      all_goals try (rw [h0, h1, h2, h3] at hn3; norm_num at hn3)
      · exact ⟨1, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨3, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨2, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨5, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨0, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨7, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨6, by rw [hmk, h0, h1, h2, h3]; rfl⟩
      · exact ⟨4, by rw [hmk, h0, h1, h2, h3]; rfl⟩
    have hcard8 : G_U.card = 8 := by
      have := Finset.card_bij (s := (Finset.univ : Finset (Fin 8))) (t := G_U)
        (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
        (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
      simpa using this.symm
    have hcard_filt : ((boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
        (if v i0 = 0 then 2 else 0) + (if v i1 = 0 then 2 else 0) +
        (if v i0 + 2 * v i1 = 0 then 2 else 0) + (if 2 * v i0 + v i1 = 0 then 2 else 0) := by
      have hbij : ((boolCubeOn {x : Fin n // x ∈ U}).filter
          (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
          (Finset.univ.filter (fun k : Fin 8 => ∑ x : {x : Fin n // x ∈ U}, v x.1 * φ k x = 0)).card := by
        symm; refine Finset.card_bij (fun k _ => φ k) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
        · intro k hk; rw [Finset.mem_filter] at hk ⊢
          have hm := Finset.mem_filter.mp (hφ_mem k)
          exact ⟨hm.1, hm.2.1, hm.2.2, hk.2⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          obtain ⟨k, hk⟩ := hφ_surj b (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]; exact hb.2.2.2⟩, hk⟩
      rw [hbij, Finset.card_filter, Fin.sum_univ_eight]
      have hv_vals :
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 0 x) = v i0 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 1 x) = v i0 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 2 x) = v i1 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 3 x) = v i1 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 4 x) = v i0 + 2 * v i1 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 5 x) = v i0 + 2 * v i1 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 6 x) = 2 * v i0 + v i1 ∧
          (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ 7 x) = 2 * v i0 + v i1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hsum_sub]; simp [φ, hmkB_vals]; try linarith)
      rw [hv_vals.1, hv_vals.2.1, hv_vals.2.2.1, hv_vals.2.2.2.1,
          hv_vals.2.2.2.2.1, hv_vals.2.2.2.2.2.1, hv_vals.2.2.2.2.2.2.1, hv_vals.2.2.2.2.2.2.2]
      split_ifs <;> omega
    have hlt := geom_e4_s0 (v i0) (v i1) hα hβ
    change 2 * _ < G_U.card
    rw [hcard_filt, hcard8]; omega
  · -- s' = 1
    apply cond_density_G23_s1 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs1
    intro t ht
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inl hs1)
    have hne : v i0 ≠ 0 ∨ v i1 ≠ 0 := by
      rw [hU_i] at hx0U; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0U
      rcases hx0U with rfl | rfl | rfl | rfl
      · exact Or.inl hvx0
      · exact Or.inr hvx0
      · exact Or.inr (by rw [← hv21]; exact hvx0)
      · exact Or.inl (by rw [← hv30]; exact hvx0)
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have h1 : v i0 = 0 ∨ v i0 = t := by
      have := hall bA hbA; rw [hvA] at this; by_cases h : v i0 = 0; exact Or.inl h; exact Or.inr (this h)
    have h2 : v i1 = 0 ∨ v i1 = t := by
      have := hall bB hbB; rw [hvB] at this; by_cases h : v i1 = 0; exact Or.inl h; exact Or.inr (this h)
    have h3 : v i0 + 2 * v i1 = 0 ∨ v i0 + 2 * v i1 = t := by
      have := hall bC hbC; rw [hvC] at this; by_cases h : v i0 + 2 * v i1 = 0; exact Or.inl h; exact Or.inr (this h)
    have h4 : 2 * v i0 + v i1 = 0 ∨ 2 * v i0 + v i1 = t := by
      have := hall bD hbD; rw [hvD] at this; by_cases h : 2 * v i0 + v i1 = 0; exact Or.inl h; exact Or.inr (this h)
    exact geom_e4_s1 (v i0) (v i1) t hne ht ⟨h1, h2, h3, h4⟩
  · -- s' = 2
    apply cond_density_G23_s2 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs2'
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inr hs2')
    have hne : v i0 ≠ 0 ∨ v i1 ≠ 0 := by
      rw [hU_i] at hx0U; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0U
      rcases hx0U with rfl | rfl | rfl | rfl
      · exact Or.inl hvx0
      · exact Or.inr hvx0
      · exact Or.inr (by rw [← hv21]; exact hvx0)
      · exact Or.inl (by rw [← hv30]; exact hvx0)
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have h1 := hall bA bB hbA hbB; rw [hvA, hvB] at h1
    have h2 := hall bA bC hbA hbC; rw [hvA, hvC] at h2
    have h3 := hall bA bD hbA hbD; rw [hvA, hvD] at h3
    exact geom_e4_s2 (v i0) (v i1) (v i0) hne ⟨rfl, h1.symm, h2.symm, h3.symm⟩
  · -- large complement
    exact cond_density_G23_large_compl U w2 w3 v h2U h3U hGU_pos hlarge

/-! ### 3. Overlap `e = 2`: `(4, 2) × (4, 2)` (`|U| = 6`, `|G_U| = 24`) -/

set_option maxHeartbeats 1600000 in
/-- Canonical `(4, 2) × (4, 2), e = 2` closure:
`w2 = (1, 1, -1, -1, 0, 0)` and `w3 = (1, -1, 0, 0, 1, -1)` on `{i0, i1, i2, i3, i4, i5}`. -/
private lemma cond_density_G23_42_42_e2_canon {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (i0 i1 i2 i3 i4 i5 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4) (h05 : i0 ≠ i5)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4) (h15 : i1 ≠ i5)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h25 : i2 ≠ i5)
    (h34 : i3 ≠ i4) (h35 : i3 ≠ i5) (h45 : i4 ≠ i5)
    (hw2_vals : w2 i0 = 1 ∧ w2 i1 = 1 ∧ w2 i2 = -1 ∧ w2 i3 = -1 ∧ w2 i4 = 0 ∧ w2 i5 = 0)
    (hw3_vals : w3 i0 = 1 ∧ w3 i1 = -1 ∧ w3 i2 = 0 ∧ w3 i3 = 0 ∧ w3 i4 = 1 ∧ w3 i5 = -1)
    (h2U : ∀ x ∉ ({i0, i1, i2, i3, i4, i5} : Finset (Fin n)), w2 x = 0)
    (h3U : ∀ x ∉ ({i0, i1, i2, i3, i4, i5} : Finset (Fin n)), w3 x = 0)
    (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let U : Finset (Fin n) := {i0, i1, i2, i3, i4, i5}
  have hi0U : i0 ∈ U := by simp [U]
  have hi1U : i1 ∈ U := by simp [U]
  have hi2U : i2 ∈ U := by simp [U]
  have hi3U : i3 ∈ U := by simp [U]
  have hi4U : i4 ∈ U := by simp [U]
  have hi5U : i5 ∈ U := by simp [U]
  have hsum_U : ∀ f : Fin n → ℝ, (∀ x ∉ U, f x = 0) →
      ∑ x : Fin n, f x = f i0 + f i1 + f i2 + f i3 + f i4 + f i5 := by
    intro f hf
    have hsub : ∑ x : Fin n, f x = ∑ x ∈ U, f x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact hf x hx
    rw [hsub]
    dsimp only [U]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05] : i0 ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14, h15] : i1 ∉ _),
        Finset.sum_insert (by simp [h23, h24, h25] : i2 ∉ _),
        Finset.sum_insert (by simp [h34, h35] : i3 ∉ _),
        Finset.sum_insert (by simp [h45] : i4 ∉ _), Finset.sum_singleton]
    ring
  have ho2 : v i0 + v i1 = v i2 + v i3 := by
    have := hsum_U (fun x => w2 x * v x) (fun x hx => by dsimp only; rw [h2U x hx, zero_mul])
    unfold dot at hd2; rw [this] at hd2; dsimp only at hd2; rw [hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1,
      hw2_vals.2.2.2.2.1, hw2_vals.2.2.2.2.2] at hd2; linarith
  have ho3 : v i4 - v i5 = v i1 - v i0 := by
    have := hsum_U (fun x => w3 x * v x) (fun x hx => by dsimp only; rw [h3U x hx, zero_mul])
    unfold dot at hd3; rw [this] at hd3; dsimp only at hd3; rw [hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1,
      hw3_vals.2.2.2.2.1, hw3_vals.2.2.2.2.2] at hd3; linarith
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let mkB (b0 b1 b2 b3 b4 b5 : ℝ) : {x : Fin n // x ∈ U} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2
    else if x.1 = i3 then b3 else if x.1 = i4 then b4 else b5
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ U} → ℝ),
      ∑ x : {x : Fin n // x ∈ U}, f x.1 * b x =
        f i0 * b ⟨i0, hi0U⟩ + f i1 * b ⟨i1, hi1U⟩ + f i2 * b ⟨i2, hi2U⟩ +
        f i3 * b ⟨i3, hi3U⟩ + f i4 * b ⟨i4, hi4U⟩ + f i5 * b ⟨i5, hi5U⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ U}) =
        {⟨i0, hi0U⟩, ⟨i1, hi1U⟩, ⟨i2, hi2U⟩, ⟨i3, hi3U⟩, ⟨i4, hi4U⟩, ⟨i5, hi5U⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa [U] using hx
    rw [huniv]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04, h05] : (⟨i0, hi0U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14, h15] : (⟨i1, hi1U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h23, h24, h25] : (⟨i2, hi2U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h34, h35] : (⟨i3, hi3U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h45] : (⟨i4, hi4U⟩ : {x // x ∈ U}) ∉ _), Finset.sum_singleton]
    ring
  have hmkB_vals : ∀ b0 b1 b2 b3 b4 b5 : ℝ,
      mkB b0 b1 b2 b3 b4 b5 ⟨i0, hi0U⟩ = b0 ∧ mkB b0 b1 b2 b3 b4 b5 ⟨i1, hi1U⟩ = b1 ∧
      mkB b0 b1 b2 b3 b4 b5 ⟨i2, hi2U⟩ = b2 ∧ mkB b0 b1 b2 b3 b4 b5 ⟨i3, hi3U⟩ = b3 ∧
      mkB b0 b1 b2 b3 b4 b5 ⟨i4, hi4U⟩ = b4 ∧ mkB b0 b1 b2 b3 b4 b5 ⟨i5, hi5U⟩ = b5 := by
    intro b0 b1 b2 b3 b4 b5
    refine ⟨by simp [mkB], by simp [mkB, h01.symm], by simp [mkB, h02.symm, h12.symm],
      by simp [mkB, h03.symm, h13.symm, h23.symm],
      by simp [mkB, h04.symm, h14.symm, h24.symm, h34.symm],
      by simp [mkB, h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]⟩
  have hmkB_mem : ∀ b0 b1 b2 b3 b4 b5 : ℝ,
      (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) →
      (b3 = 0 ∨ b3 = 1) → (b4 = 0 ∨ b4 = 1) → (b5 = 0 ∨ b5 = 1) →
      b0 + b1 - b2 - b3 ≠ 0 → b0 - b1 + b4 - b5 ≠ 0 → mkB b0 b1 b2 b3 b4 b5 ∈ G_U := by
    intro b0 b1 b2 b3 b4 b5 h0 h1 h2 h3 h4 h5 hn2 hn3
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_, ?_⟩
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _ _).1, (hmkB_vals _ _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _ _).2.2.2.2.1, (hmkB_vals _ _ _ _ _ _).2.2.2.2.2,
          hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2.1, hw2_vals.2.2.2.2.2]
      intro hz; exact hn2 (by linarith)
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _ _).1, (hmkB_vals _ _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _ _).2.2.2.2.1, (hmkB_vals _ _ _ _ _ _).2.2.2.2.2,
          hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2.1, hw3_vals.2.2.2.2.2]
      intro hz; exact hn3 (by linarith)
  have hGU_pos : 0 < G_U.card := Finset.card_pos.mpr
    ⟨mkB 1 0 0 0 0 0, hmkB_mem 1 0 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  -- Explicit 24-element enumeration of G_U matching the exact order in geom_42_42_e2_s0 & s1_sign!
  let φ : Fin 24 → ({x : Fin n // x ∈ U} → ℝ) :=
    ![mkB 0 0 0 1 1 0, mkB 0 0 0 1 0 1, mkB 0 0 1 0 1 0, mkB 0 0 1 0 0 1, mkB 0 0 1 1 1 0, mkB 0 0 1 1 0 1,
      mkB 1 1 0 0 1 0, mkB 1 1 0 0 0 1, mkB 1 1 0 1 1 0, mkB 1 1 0 1 0 1, mkB 1 1 1 0 1 0, mkB 1 1 1 0 0 1,
      mkB 1 0 0 0 0 0, mkB 1 0 1 1 0 0, mkB 1 0 0 0 1 0, mkB 1 0 1 1 1 0, mkB 1 0 0 0 1 1, mkB 1 0 1 1 1 1,
      mkB 0 1 0 0 0 0, mkB 0 1 1 1 0 0, mkB 0 1 0 0 0 1, mkB 0 1 1 1 0 1, mkB 0 1 0 0 1 1, mkB 0 1 1 1 1 1]
  have hφ_mem : ∀ k : Fin 24, φ k ∈ G_U := by
    intro k; fin_cases k <;> exact hmkB_mem _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let vals24 : Fin 24 → ℝ :=
    ![v i3 + v i4, v i3 + v i5, v i2 + v i4, v i2 + v i5, v i2 + v i3 + v i4, v i2 + v i3 + v i5,
      v i0 + v i1 + v i4, v i0 + v i1 + v i5, v i0 + v i1 + v i3 + v i4, v i0 + v i1 + v i3 + v i5,
      v i0 + v i1 + v i2 + v i4, v i0 + v i1 + v i2 + v i5,
      v i0, v i0 + v i2 + v i3, v i0 + v i4, v i0 + v i2 + v i3 + v i4, v i0 + v i4 + v i5, v i0 + v i2 + v i3 + v i4 + v i5,
      v i1, v i1 + v i2 + v i3, v i1 + v i5, v i1 + v i2 + v i3 + v i5, v i1 + v i4 + v i5, v i1 + v i2 + v i3 + v i4 + v i5]
  have hφ_val : ∀ k : Fin 24, (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ k x) = vals24 k := by
    intro k; fin_cases k <;> (rw [hsum_sub]; simp [φ, vals24, hmkB_vals]; try ring)
  -- Split on complement dichotomy!
  rcases compl_dichotomy U v with hzU | ⟨c_u, wu, hcu, hwu, hu_eq, hs1⟩ | ⟨c_u, wu, hcu, hwu, hu_eq, hs2'⟩ | hlarge
  · -- s' = 0
    apply cond_density_G23_s0 U w2 w3 v h2U h3U hzU
    have hnot_twin : ¬ (v i0 = 0 ∧ v i1 = 0 ∧ v i4 = 0 ∧ v i5 = 0) := by
      rintro ⟨h0, h1, h4, h5⟩
      have h23z : v i2 + v i3 = 0 := by linarith
      have hv2_ne : v i2 ≠ 0 := by
        intro h2; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      apply hnt
      refine ⟨i2, i3, v i2, h23, hv2_ne, ?_⟩
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      by_cases hx2 : x = i2
      · subst hx2; simp [h23]
      · by_cases hx3 : x = i3
        · subst hx3; simp [h23.symm]; linarith
        · simp only [hx2, hx3, ↓reduceIte, sub_self, mul_zero]
          by_cases hxU : x ∈ U
          · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
            rcases hxU with rfl | rfl | rfl | rfl | rfl | rfl
            · exact h0
            · exact h1
            · exact absurd rfl hx2
            · exact absurd rfl hx3
            · exact h4
            · exact h5
          · exact hzU x hxU
    have hnot_pos : ¬ (v i0 = 0 ∧ v i1 = 0 ∧ v i2 = 0 ∧ v i3 = 0 ∧ v i4 = v i5) := by
      rintro ⟨h0, h1, h2, h3, h45eq⟩
      have hv4_ne : v i4 ≠ 0 := by
        intro h4; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      have hd := hsum_U (fun x => v x * v1 x) (fun x hx => by dsimp only; rw [hzU x hx, zero_mul])
      unfold dot at hd1; rw [hd] at hd1; dsimp only at hd1; rw [h0, h1, h2, h3, ← h45eq] at hd1
      have : v i4 * (v1 i4 + v1 i5) = 0 := by linarith
      exact mul_ne_zero hv4_ne (ne_of_gt (add_pos (hv1 i4) (hv1 i5))) this
    have hφ_inj : Function.Injective φ := by
      let code : Fin 24 → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
        ![(0,0,0,1,1,0), (0,0,0,1,0,1), (0,0,1,0,1,0), (0,0,1,0,0,1), (0,0,1,1,1,0), (0,0,1,1,0,1),
          (1,1,0,0,1,0), (1,1,0,0,0,1), (1,1,0,1,1,0), (1,1,0,1,0,1), (1,1,1,0,1,0), (1,1,1,0,0,1),
          (1,0,0,0,0,0), (1,0,1,1,0,0), (1,0,0,0,1,0), (1,0,1,1,1,0), (1,0,0,0,1,1), (1,0,1,1,1,1),
          (0,1,0,0,0,0), (0,1,1,1,0,0), (0,1,0,0,0,1), (0,1,1,1,0,1), (0,1,0,0,1,1), (0,1,1,1,1,1)]
      have hce : ∀ k : Fin 24,
          (φ k ⟨i0, hi0U⟩, φ k ⟨i1, hi1U⟩, φ k ⟨i2, hi2U⟩, φ k ⟨i3, hi3U⟩, φ k ⟨i4, hi4U⟩, φ k ⟨i5, hi5U⟩) =
          (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2.1 : ℝ),
           ((code k).2.2.2.1 : ℝ), ((code k).2.2.2.2.1 : ℝ), ((code k).2.2.2.2.2 : ℝ)) := by
        intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
      have hci : Function.Injective code := by decide
      intro k1 k2 heq; apply hci
      have h1 := hce k1; have h2 := hce k2; rw [heq] at h1
      have ht := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.cast_inj] at ht
      exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 (Prod.ext ht.2.2.2.1 (Prod.ext ht.2.2.2.2.1 ht.2.2.2.2.2))))
    have hφ_surj : ∀ b ∈ G_U, ∃ k : Fin 24, φ k = b := by
      intro b hb; rw [Finset.mem_filter] at hb
      have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0U⟩
      have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1U⟩
      have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2U⟩
      have hb3 := mem_boolCubeOn.mp hb.1 ⟨i3, hi3U⟩
      have hb4 := mem_boolCubeOn.mp hb.1 ⟨i4, hi4U⟩
      have hb5 := mem_boolCubeOn.mp hb.1 ⟨i5, hi5U⟩
      have hn2 := hb.2.1; have hn3 := hb.2.2
      rw [hsum_sub, hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1,
          hw2_vals.2.2.2.2.1, hw2_vals.2.2.2.2.2] at hn2
      rw [hsum_sub, hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1,
          hw3_vals.2.2.2.2.1, hw3_vals.2.2.2.2.2] at hn3
      have hmk : b = mkB (b ⟨i0, hi0U⟩) (b ⟨i1, hi1U⟩) (b ⟨i2, hi2U⟩) (b ⟨i3, hi3U⟩) (b ⟨i4, hi4U⟩) (b ⟨i5, hi5U⟩) := by
        ext ⟨x, hx⟩; simp only [mkB]; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm]
        · simp [h03.symm, h13.symm, h23.symm]
        · simp [h04.symm, h14.symm, h24.symm, h34.symm]
        · simp [h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      rcases hb3 with h3 | h3 <;> rcases hb4 with h4 | h4 <;> rcases hb5 with h5 | h5
      all_goals try (rw [h0, h1, h2, h3, h4, h5] at hn2; norm_num at hn2)
      all_goals try (rw [h0, h1, h2, h3, h4, h5] at hn3; norm_num at hn3)
      · exact ⟨1, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨0, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨3, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨2, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨5, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨4, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨18, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨20, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨22, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨19, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨21, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨23, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨12, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨14, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨16, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨13, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨15, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨17, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨7, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨6, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨9, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨8, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨11, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
      · exact ⟨10, by rw [hmk, h0, h1, h2, h3, h4, h5]; rfl⟩
    have hcard24 : G_U.card = 24 := by
      have := Finset.card_bij (s := (Finset.univ : Finset (Fin 24))) (t := G_U)
        (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
        (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
      simpa using this.symm
    have hbij : ((boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
        ∑ k : Fin 24, if vals24 k = 0 then 1 else 0 := by
      have h1 : ((boolCubeOn {x : Fin n // x ∈ U}).filter
          (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
          (Finset.univ.filter (fun k : Fin 24 => vals24 k = 0)).card := by
        symm; refine Finset.card_bij (fun k _ => φ k) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
        · intro k hk; rw [Finset.mem_filter] at hk ⊢
          have hm := Finset.mem_filter.mp (hφ_mem k)
          exact ⟨hm.1, hm.2.1, hm.2.2, by rw [hφ_val k]; exact hk.2⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          obtain ⟨k, hk⟩ := hφ_surj b (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hφ_val k, hk]; exact hb.2.2.2⟩, hk⟩
      rw [h1, Finset.card_filter]
    have hlt := geom_42_42_e2_s0 (v i0) (v i1) (v i2) (v i3) (v i4) (v i5) ho2 ho3 hnot_twin hnot_pos
    have hsum24 : (∑ k : Fin 24, if vals24 k = 0 then 1 else 0) < 12 := by
      have hexp : (∑ k : Fin 24, if vals24 k = 0 then 1 else 0) =
          ((if v i3 + v i4 = 0 then 1 else 0) + (if v i3 + v i5 = 0 then 1 else 0) +
           (if v i2 + v i4 = 0 then 1 else 0) + (if v i2 + v i5 = 0 then 1 else 0) +
           (if v i2 + v i3 + v i4 = 0 then 1 else 0) + (if v i2 + v i3 + v i5 = 0 then 1 else 0)) +
          ((if v i0 + v i1 + v i4 = 0 then 1 else 0) + (if v i0 + v i1 + v i5 = 0 then 1 else 0) +
           (if v i0 + v i1 + v i3 + v i4 = 0 then 1 else 0) + (if v i0 + v i1 + v i3 + v i5 = 0 then 1 else 0) +
           (if v i0 + v i1 + v i2 + v i4 = 0 then 1 else 0) + (if v i0 + v i1 + v i2 + v i5 = 0 then 1 else 0)) +
          ((if v i0 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 = 0 then 1 else 0) +
           (if v i0 + v i4 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 + v i4 = 0 then 1 else 0) +
           (if v i0 + v i4 + v i5 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 + v i4 + v i5 = 0 then 1 else 0)) +
          ((if v i1 = 0 then 1 else 0) + (if v i1 + v i2 + v i3 = 0 then 1 else 0) +
           (if v i1 + v i5 = 0 then 1 else 0) + (if v i1 + v i2 + v i3 + v i5 = 0 then 1 else 0) +
           (if v i1 + v i4 + v i5 = 0 then 1 else 0) + (if v i1 + v i2 + v i3 + v i4 + v i5 = 0 then 1 else 0)) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, vals24, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, add_zero]; omega
      rw [hexp]; exact hlt
    change 2 * _ < G_U.card
    rw [hbij, hcard24]; omega
  · -- s' = 1: reduce to sign values via differences and invoke geom_42_42_e2_s1_sign!
    apply cond_density_G23_s1 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs1
    intro t ht
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inl hs1)
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have hall_k : ∀ k : Fin 24, vals24 k = 0 ∨ vals24 k = t := by
      intro k; have := hall (φ k) (hφ_mem k); rw [hφ_val k] at this
      by_cases h : vals24 k = 0; exact Or.inl h; exact Or.inr (this h)
    have h0_pair : v i0 = 0 ∨ v i0 = t := by simpa [vals24] using hall_k 12
    have h1_pair : v i1 = 0 ∨ v i1 = t := by simpa [vals24] using hall_k 18
    have h04_pair : v i0 + v i4 = 0 ∨ v i0 + v i4 = t := by simpa [vals24] using hall_k 14
    have h15_pair : v i1 + v i5 = 0 ∨ v i1 + v i5 = t := by simpa [vals24] using hall_k 20
    have h34_pair : v i3 + v i4 = 0 ∨ v i3 + v i4 = t := by simpa [vals24] using hall_k 0
    have h24_pair : v i2 + v i4 = 0 ∨ v i2 + v i4 = t := by simpa [vals24] using hall_k 2
    have h234_pair : v i2 + v i3 + v i4 = 0 ∨ v i2 + v i3 + v i4 = t := by simpa [vals24] using hall_k 4
    obtain ⟨z0, hz0, he0⟩ := sign_of_mem_pair h0_pair
    obtain ⟨z1, hz1, he1⟩ := sign_of_mem_pair h1_pair
    obtain ⟨z4, hz4, he4'⟩ := sign_of_sub_mem_pair h0_pair h04_pair
    obtain ⟨z5, hz5, he5'⟩ := sign_of_sub_mem_pair h1_pair h15_pair
    obtain ⟨z2, hz2, he2'⟩ := sign_of_sub_mem_pair h34_pair h234_pair
    obtain ⟨z3, hz3, he3'⟩ := sign_of_sub_mem_pair h24_pair h234_pair
    have he4 : v i4 = (z4 : ℝ) * t := by linarith
    have he5 : v i5 = (z5 : ℝ) * t := by linarith
    have he2 : v i2 = (z2 : ℝ) * t := by linarith
    have he3 : v i3 = (z3 : ℝ) * t := by linarith
    have hzo2 : z0 + z1 = z2 + z3 := by
      have : ((z0 + z1 : Int) : ℝ) * t = ((z2 + z3 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzo3 : z4 - z5 = z1 - z0 := by
      have : ((z4 - z5 : Int) : ℝ) * t = ((z1 - z0 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzne : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 ∨ z4 ≠ 0 ∨ z5 ≠ 0 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
      rcases hx0U with rfl | rfl | rfl | rfl | rfl | rfl
      · left; intro h; rw [h] at he0; simp at he0; exact hvx0 he0
      · right; left; intro h; rw [h] at he1; simp at he1; exact hvx0 he1
      · right; right; left; intro h; rw [h] at he2; simp at he2; exact hvx0 he2
      · right; right; right; left; intro h; rw [h] at he3; simp at he3; exact hvx0 he3
      · right; right; right; right; left; intro h; rw [h] at he4; simp at he4; exact hvx0 he4
      · right; right; right; right; right; intro h; rw [h] at he5; simp at he5; exact hvx0 he5
    have hcert := geom_42_42_e2_s1_sign
    simp only [List.all_eq_true] at hcert
    have hrow := hcert z0 hz0 z1 hz1 z2 hz2 z3 hz3 z4 hz4 z5 hz5
    have hcond : (z0 + z1 == z2 + z3 && z4 - z5 == z1 - z0 &&
        (z0 != 0 || z1 != 0 || z2 != 0 || z3 != 0 || z4 != 0 || z5 != 0)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨hzo2, hzo3⟩, ?_⟩
      rcases hzne with h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [hcond, if_pos rfl, List.any_eq_true] at hrow
    rcases hrow with ⟨val, hmem, hbad⟩
    simp only [Bool.and_eq_true, bne_iff_ne] at hbad
    have hbad_real : (val : ℝ) * t ≠ 0 ∧ (val : ℝ) * t ≠ t := by
      refine ⟨mul_ne_zero (Int.cast_ne_zero.mpr hbad.1) ht, fun h => hbad.2 ?_⟩
      have : (val : ℝ) * t = ((1 : Int) : ℝ) * t := by simpa using h
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hall_k 0 with h | h <;> simp only [vals24, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons] at h
      · exact hbad_real.1 (by push_cast; linarith)
      · exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 1 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 2 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 3 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 4 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 5 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 6 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 7 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 8 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 9 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 10 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 11 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 12 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 13 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 14 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 15 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 16 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 17 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 18 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 19 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 20 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 21 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 22 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 23 with h | h <;> simp [vals24] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
  · -- s' = 2: values cannot be constant on G_U when v|_U ≠ 0!
    apply cond_density_G23_s2 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs2'
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inr hs2')
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have heq_k : ∀ k1 k2 : Fin 24, vals24 k1 = vals24 k2 := fun k1 k2 => by
      have := hall (φ k1) (φ k2) (hφ_mem k1) (hφ_mem k2); rwa [hφ_val k1, hφ_val k2] at this
    have e1 := heq_k 12 14; simp [vals24] at e1 -- v i4 = 0
    have e2 := heq_k 14 16; simp [vals24] at e2 -- v i5 = 0
    have e3 := heq_k 12 13; simp [vals24] at e3 -- v i2 + v i3 = 0
    have e4 := heq_k 12 0; simp [vals24] at e4  -- v i0 = v i3 + v i4
    have e5 := heq_k 12 2; simp [vals24] at e5  -- v i0 = v i2 + v i4
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
    rcases hx0U with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hvx0 (by linarith)
  · -- large complement
    exact cond_density_G23_large_compl U w2 w3 v h2U h3U hGU_pos hlarge

/-! ### 4. Overlap `e = 2`: `(4, 2) × (3, 1)` (`|U| = 5`, `|G_U| = 12`) -/

set_option maxHeartbeats 1600000 in
/-- Canonical `(4, 2) × (3, 1), e = 2 same` closure:
`w2 = (1, 1, -1, -1, 0)` and `w3 = (1, -1, 0, 0, 1)` on `{i0, i1, i2, i3, i4}`. -/
private lemma cond_density_G23_42_31_e2_same {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hnot_s3 : ¬ ∃ c : ℝ, ∃ w : Fin n → ℝ, c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
      (vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2))
    (i0 i1 i2 i3 i4 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    (hw2_vals : w2 i0 = 1 ∧ w2 i1 = 1 ∧ w2 i2 = -1 ∧ w2 i3 = -1 ∧ w2 i4 = 0)
    (hw3_vals : w3 i0 = 1 ∧ w3 i1 = -1 ∧ w3 i2 = 0 ∧ w3 i3 = 0 ∧ w3 i4 = 1)
    (h2U : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), w2 x = 0)
    (h3U : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), w3 x = 0)
    (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let U : Finset (Fin n) := {i0, i1, i2, i3, i4}
  have hi0U : i0 ∈ U := by simp [U]
  have hi1U : i1 ∈ U := by simp [U]
  have hi2U : i2 ∈ U := by simp [U]
  have hi3U : i3 ∈ U := by simp [U]
  have hi4U : i4 ∈ U := by simp [U]
  have hsum_U : ∀ f : Fin n → ℝ, (∀ x ∉ U, f x = 0) →
      ∑ x : Fin n, f x = f i0 + f i1 + f i2 + f i3 + f i4 := by
    intro f hf
    have hsub : ∑ x : Fin n, f x = ∑ x ∈ U, f x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact hf x hx
    rw [hsub]; dsimp only [U]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04] : i0 ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14] : i1 ∉ _),
        Finset.sum_insert (by simp [h23, h24] : i2 ∉ _),
        Finset.sum_insert (by simp [h34] : i3 ∉ _), Finset.sum_singleton]
    ring
  have ho2 : v i0 + v i1 = v i2 + v i3 := by
    have := hsum_U (fun x => w2 x * v x) (fun x hx => by dsimp only; rw [h2U x hx, zero_mul])
    unfold dot at hd2; rw [this] at hd2; dsimp only at hd2; rw [hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2] at hd2
    linarith
  have ho3 : v i4 = v i1 - v i0 := by
    have := hsum_U (fun x => w3 x * v x) (fun x hx => by dsimp only; rw [h3U x hx, zero_mul])
    unfold dot at hd3; rw [this] at hd3; dsimp only at hd3; rw [hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2] at hd3
    linarith
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let mkB (b0 b1 b2 b3 b4 : ℝ) : {x : Fin n // x ∈ U} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2
    else if x.1 = i3 then b3 else b4
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ U} → ℝ),
      ∑ x : {x : Fin n // x ∈ U}, f x.1 * b x =
        f i0 * b ⟨i0, hi0U⟩ + f i1 * b ⟨i1, hi1U⟩ + f i2 * b ⟨i2, hi2U⟩ +
        f i3 * b ⟨i3, hi3U⟩ + f i4 * b ⟨i4, hi4U⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ U}) =
        {⟨i0, hi0U⟩, ⟨i1, hi1U⟩, ⟨i2, hi2U⟩, ⟨i3, hi3U⟩, ⟨i4, hi4U⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa [U] using hx
    rw [huniv]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04] : (⟨i0, hi0U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14] : (⟨i1, hi1U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h23, h24] : (⟨i2, hi2U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h34] : (⟨i3, hi3U⟩ : {x // x ∈ U}) ∉ _), Finset.sum_singleton]
    ring
  have hmkB_vals : ∀ b0 b1 b2 b3 b4 : ℝ,
      mkB b0 b1 b2 b3 b4 ⟨i0, hi0U⟩ = b0 ∧ mkB b0 b1 b2 b3 b4 ⟨i1, hi1U⟩ = b1 ∧
      mkB b0 b1 b2 b3 b4 ⟨i2, hi2U⟩ = b2 ∧ mkB b0 b1 b2 b3 b4 ⟨i3, hi3U⟩ = b3 ∧
      mkB b0 b1 b2 b3 b4 ⟨i4, hi4U⟩ = b4 := by
    intro b0 b1 b2 b3 b4
    refine ⟨by simp [mkB], by simp [mkB, h01.symm], by simp [mkB, h02.symm, h12.symm],
      by simp [mkB, h03.symm, h13.symm, h23.symm],
      by simp [mkB, h04.symm, h14.symm, h24.symm, h34.symm]⟩
  have hmkB_mem : ∀ b0 b1 b2 b3 b4 : ℝ,
      (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) →
      (b3 = 0 ∨ b3 = 1) → (b4 = 0 ∨ b4 = 1) →
      b0 + b1 - b2 - b3 ≠ 0 → b0 - b1 + b4 ≠ 0 → mkB b0 b1 b2 b3 b4 ∈ G_U := by
    intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4 hn2 hn3
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_, ?_⟩
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _).1, (hmkB_vals _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _).2.2.2.2,
          hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2]
      intro hz; exact hn2 (by linarith)
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _).1, (hmkB_vals _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _).2.2.2.2,
          hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2]
      intro hz; exact hn3 (by linarith)
  have hGU_pos : 0 < G_U.card := Finset.card_pos.mpr
    ⟨mkB 1 0 0 0 0, hmkB_mem 1 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let φ : Fin 12 → ({x : Fin n // x ∈ U} → ℝ) :=
    ![mkB 0 0 0 1 1, mkB 0 0 1 0 1, mkB 0 0 1 1 1,
      mkB 1 1 0 0 1, mkB 1 1 0 1 1, mkB 1 1 1 0 1,
      mkB 1 0 0 0 0, mkB 1 0 1 1 0, mkB 1 0 0 0 1, mkB 1 0 1 1 1,
      mkB 0 1 0 0 0, mkB 0 1 1 1 0]
  have hφ_mem : ∀ k : Fin 12, φ k ∈ G_U := by
    intro k; fin_cases k <;> exact hmkB_mem _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let vals12 : Fin 12 → ℝ :=
    ![v i3 + v i4, v i2 + v i4, v i2 + v i3 + v i4,
      v i0 + v i1 + v i4, v i0 + v i1 + v i3 + v i4, v i0 + v i1 + v i2 + v i4,
      v i0, v i0 + v i2 + v i3, v i0 + v i4, v i0 + v i2 + v i3 + v i4,
      v i1, v i1 + v i2 + v i3]
  have hφ_val : ∀ k : Fin 12, (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ k x) = vals12 k := by
    intro k; fin_cases k <;> (rw [hsum_sub]; simp [φ, vals12, hmkB_vals]; try ring)
  rcases compl_dichotomy U v with hzU | ⟨c_u, wu, hcu, hwu, hu_eq, hs1⟩ | ⟨c_u, wu, hcu, hwu, hu_eq, hs2'⟩ | hlarge
  · -- s' = 0
    apply cond_density_G23_s0 U w2 w3 v h2U h3U hzU
    have hnot_twin : ¬ (v i0 = 0 ∧ v i1 = 0 ∧ v i4 = 0) := by
      rintro ⟨h0, h1, h4⟩
      have hv2_ne : v i2 ≠ 0 := by
        intro h2; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      apply hnt
      refine ⟨i2, i3, v i2, h23, hv2_ne, ?_⟩
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
      by_cases hx2 : x = i2
      · subst hx2; simp [h23]
      · by_cases hx3 : x = i3
        · subst hx3; simp [h23.symm]; linarith
        · simp only [hx2, hx3, ↓reduceIte, sub_self, mul_zero]
          by_cases hxU : x ∈ U
          · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
            rcases hxU with rfl | rfl | rfl | rfl | rfl
            · exact h0
            · exact h1
            · exact absurd rfl hx2
            · exact absurd rfl hx3
            · exact h4
          · exact hzU x hxU
    have hnot_s3_aux : ∀ (j0 j1 j2 : Fin n), j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
        v j0 ≠ 0 → v j1 = v j0 → v j2 = -v j0 →
        (∀ x : Fin n, x ≠ j0 → x ≠ j1 → x ≠ j2 → v x = 0) → False := by
      intro j0 j1 j2 hj01 hj02 hj12 hvj0 hvj1 hvj2 hoth
      apply hnot_s3
      let w : Fin n → ℝ := fun x => if x = j0 ∨ x = j1 then 1 else if x = j2 then -1 else 0
      refine ⟨v j0, w, hvj0, fun x => by dsimp [w]; split_ifs <;> simp, ?_, ?_, Or.inl ?_⟩
      · ext x; simp only [Pi.smul_apply, smul_eq_mul, w]
        by_cases hx0 : x = j0; · subst hx0; simp
        by_cases hx1 : x = j1; · subst hx1; simp [hvj1]
        by_cases hx2 : x = j2; · subst hx2; simp [hx0, hx1, hvj2]
        simp [hx0, hx1, hx2, hoth x hx0 hx1 hx2]
      · have hws : vecSupp w = {j0, j1, j2} := by
          ext x; simp only [mem_vecSupp, w, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx0 : x = j0; · subst hx0; simp
          by_cases hx1 : x = j1; · subst hx1; simp
          by_cases hx2 : x = j2; · subst hx2; simp [hx0, hx1]
          simp [hx0, hx1, hx2]
        rw [hws, Finset.card_insert_of_notMem (by simp [hj01, hj02]),
            Finset.card_insert_of_notMem (by simp [hj12]), Finset.card_singleton]
      · have hwn : negSupp w = {j2} := by
          ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, w, Finset.mem_singleton]
          by_cases hx0 : x = j0; · subst hx0; simp [hj02]; norm_num
          by_cases hx1 : x = j1; · subst hx1; simp [hj12]; norm_num
          by_cases hx2 : x = j2; · subst hx2; simp [hx0, hx1]
          simp [hx0, hx1, hx2]
        rw [hwn, Finset.card_singleton]
    have hnot_s3a : ¬ (v i1 = 0 ∧ v i2 = 0 ∧ v i3 = v i0 ∧ v i4 = -v i0) := by
      rintro ⟨h1, h2, h3, h4⟩
      have hv0_ne : v i0 ≠ 0 := by
        intro h0; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      exact hnot_s3_aux i0 i3 i4 h03 h04 h34 hv0_ne h3 h4 fun x hx0 hx3 hx4 => by
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact h1
          · exact h2
          · exact absurd rfl hx3
          · exact absurd rfl hx4
        · exact hzU x hxU
    have hnot_s3b : ¬ (v i1 = 0 ∧ v i3 = 0 ∧ v i2 = v i0 ∧ v i4 = -v i0) := by
      rintro ⟨h1, h3, h2, h4⟩
      have hv0_ne : v i0 ≠ 0 := by
        intro h0; apply hv_ne; ext x; simp only [Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl <;> linarith
        · exact hzU x hxU
      exact hnot_s3_aux i0 i2 i4 h02 h04 h24 hv0_ne h2 h4 fun x hx0 hx2 hx4 => by
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact h1
          · exact absurd rfl hx2
          · exact h3
          · exact absurd rfl hx4
        · exact hzU x hxU
    have hφ_inj : Function.Injective φ := by
      let code : Fin 12 → ℕ × ℕ × ℕ × ℕ × ℕ :=
        ![(0,0,0,1,1), (0,0,1,0,1), (0,0,1,1,1), (1,1,0,0,1), (1,1,0,1,1), (1,1,1,0,1),
          (1,0,0,0,0), (1,0,1,1,0), (1,0,0,0,1), (1,0,1,1,1), (0,1,0,0,0), (0,1,1,1,0)]
      have hce : ∀ k : Fin 12,
          (φ k ⟨i0, hi0U⟩, φ k ⟨i1, hi1U⟩, φ k ⟨i2, hi2U⟩, φ k ⟨i3, hi3U⟩, φ k ⟨i4, hi4U⟩) =
          (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2.1 : ℝ),
           ((code k).2.2.2.1 : ℝ), ((code k).2.2.2.2 : ℝ)) := by
        intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
      have hci : Function.Injective code := by decide
      intro k1 k2 heq; apply hci
      have h1 := hce k1; have h2 := hce k2; rw [heq] at h1
      have ht := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.cast_inj] at ht
      exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 (Prod.ext ht.2.2.2.1 ht.2.2.2.2)))
    have hφ_surj : ∀ b ∈ G_U, ∃ k : Fin 12, φ k = b := by
      intro b hb; rw [Finset.mem_filter] at hb
      have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0U⟩
      have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1U⟩
      have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2U⟩
      have hb3 := mem_boolCubeOn.mp hb.1 ⟨i3, hi3U⟩
      have hb4 := mem_boolCubeOn.mp hb.1 ⟨i4, hi4U⟩
      have hn2 := hb.2.1; have hn3 := hb.2.2
      rw [hsum_sub, hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2] at hn2
      rw [hsum_sub, hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2] at hn3
      have hmk : b = mkB (b ⟨i0, hi0U⟩) (b ⟨i1, hi1U⟩) (b ⟨i2, hi2U⟩) (b ⟨i3, hi3U⟩) (b ⟨i4, hi4U⟩) := by
        ext ⟨x, hx⟩; simp only [mkB]; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm]
        · simp [h03.symm, h13.symm, h23.symm]
        · simp [h04.symm, h14.symm, h24.symm, h34.symm]
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      rcases hb3 with h3 | h3 <;> rcases hb4 with h4 | h4
      all_goals try (rw [h0, h1, h2, h3, h4] at hn2; norm_num at hn2)
      all_goals try (rw [h0, h1, h2, h3, h4] at hn3; norm_num at hn3)
      · exact ⟨0, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨1, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨2, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨10, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨11, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨6, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨8, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨7, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨9, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨3, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨4, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨5, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
    have hcard12 : G_U.card = 12 := by
      have := Finset.card_bij (s := (Finset.univ : Finset (Fin 12))) (t := G_U)
        (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
        (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
      simpa using this.symm
    have hbij : ((boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
        ∑ k : Fin 12, if vals12 k = 0 then 1 else 0 := by
      have h1 : ((boolCubeOn {x : Fin n // x ∈ U}).filter
          (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
          (Finset.univ.filter (fun k : Fin 12 => vals12 k = 0)).card := by
        symm; refine Finset.card_bij (fun k _ => φ k) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
        · intro k hk; rw [Finset.mem_filter] at hk ⊢
          have hm := Finset.mem_filter.mp (hφ_mem k)
          exact ⟨hm.1, hm.2.1, hm.2.2, by rw [hφ_val k]; exact hk.2⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          obtain ⟨k, hk⟩ := hφ_surj b (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hφ_val k, hk]; exact hb.2.2.2⟩, hk⟩
      rw [h1, Finset.card_filter]
    have hlt := geom_42_31_e2_same_s0 (v i0) (v i1) (v i2) (v i3) (v i4) ho2 ho3 hnot_twin hnot_s3a hnot_s3b
    have hsum12 : (∑ k : Fin 12, if vals12 k = 0 then 1 else 0) < 6 := by
      have hexp : (∑ k : Fin 12, if vals12 k = 0 then 1 else 0) =
          ((if v i3 + v i4 = 0 then 1 else 0) + (if v i2 + v i4 = 0 then 1 else 0) +
           (if v i2 + v i3 + v i4 = 0 then 1 else 0)) +
          ((if v i0 + v i1 + v i4 = 0 then 1 else 0) + (if v i0 + v i1 + v i3 + v i4 = 0 then 1 else 0) +
           (if v i0 + v i1 + v i2 + v i4 = 0 then 1 else 0)) +
          ((if v i0 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 = 0 then 1 else 0) +
           (if v i0 + v i4 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 + v i4 = 0 then 1 else 0)) +
          ((if v i1 = 0 then 1 else 0) + (if v i1 + v i2 + v i3 = 0 then 1 else 0)) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, vals12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, add_zero]; omega
      rw [hexp]; exact hlt
    change 2 * _ < G_U.card
    rw [hbij, hcard12]; omega
  · -- s' = 1
    apply cond_density_G23_s1 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs1
    intro t ht
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inl hs1)
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have hall_k : ∀ k : Fin 12, vals12 k = 0 ∨ vals12 k = t := by
      intro k; have := hall (φ k) (hφ_mem k); rw [hφ_val k] at this
      by_cases h : vals12 k = 0; exact Or.inl h; exact Or.inr (this h)
    have h0_p : v i0 = 0 ∨ v i0 = t := by simpa [vals12] using hall_k 6
    have h1_p : v i1 = 0 ∨ v i1 = t := by simpa [vals12] using hall_k 10
    have h04_p : v i0 + v i4 = 0 ∨ v i0 + v i4 = t := by simpa [vals12] using hall_k 8
    have h34_p : v i3 + v i4 = 0 ∨ v i3 + v i4 = t := by simpa [vals12] using hall_k 0
    have h24_p : v i2 + v i4 = 0 ∨ v i2 + v i4 = t := by simpa [vals12] using hall_k 1
    have h234_p : v i2 + v i3 + v i4 = 0 ∨ v i2 + v i3 + v i4 = t := by simpa [vals12] using hall_k 2
    obtain ⟨z0, hz0, he0⟩ := sign_of_mem_pair h0_p
    obtain ⟨z1, hz1, he1⟩ := sign_of_mem_pair h1_p
    obtain ⟨z4, hz4, he4'⟩ := sign_of_sub_mem_pair h0_p h04_p
    obtain ⟨z2, hz2, he2'⟩ := sign_of_sub_mem_pair h34_p h234_p
    obtain ⟨z3, hz3, he3'⟩ := sign_of_sub_mem_pair h24_p h234_p
    have he4 : v i4 = (z4 : ℝ) * t := by linarith
    have he2 : v i2 = (z2 : ℝ) * t := by linarith
    have he3 : v i3 = (z3 : ℝ) * t := by linarith
    have hzo2 : z0 + z1 = z2 + z3 := by
      have : ((z0 + z1 : Int) : ℝ) * t = ((z2 + z3 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzo3 : z4 = z1 - z0 := by
      have : ((z4 : Int) : ℝ) * t = ((z1 - z0 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzne : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 ∨ z4 ≠ 0 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
      rcases hx0U with rfl | rfl | rfl | rfl | rfl
      · left; intro h; rw [h] at he0; simp at he0; exact hvx0 he0
      · right; left; intro h; rw [h] at he1; simp at he1; exact hvx0 he1
      · right; right; left; intro h; rw [h] at he2; simp at he2; exact hvx0 he2
      · right; right; right; left; intro h; rw [h] at he3; simp at he3; exact hvx0 he3
      · right; right; right; right; intro h; rw [h] at he4; simp at he4; exact hvx0 he4
    have hcert := geom_42_31_e2_same_s1_sign
    simp only [List.all_eq_true] at hcert
    have hrow := hcert z0 hz0 z1 hz1 z2 hz2 z3 hz3 z4 hz4
    have hcond : (z0 + z1 == z2 + z3 && z4 == z1 - z0 &&
        (z0 != 0 || z1 != 0 || z2 != 0 || z3 != 0 || z4 != 0)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨hzo2, hzo3⟩, ?_⟩
      rcases hzne with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [hcond, if_pos rfl, List.any_eq_true] at hrow
    rcases hrow with ⟨val, hmem, hbad⟩
    simp only [Bool.and_eq_true, bne_iff_ne] at hbad
    have hbad_real : (val : ℝ) * t ≠ 0 ∧ (val : ℝ) * t ≠ t := by
      refine ⟨mul_ne_zero (Int.cast_ne_zero.mpr hbad.1) ht, fun h => hbad.2 ?_⟩
      have : (val : ℝ) * t = ((1 : Int) : ℝ) * t := by simpa using h
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hall_k 0 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 1 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 2 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 3 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 4 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 5 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 6 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 7 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 8 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 9 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 10 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 11 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
  · -- s' = 2
    apply cond_density_G23_s2 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs2'
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inr hs2')
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have heq_k : ∀ k1 k2 : Fin 12, vals12 k1 = vals12 k2 := fun k1 k2 => by
      have := hall (φ k1) (φ k2) (hφ_mem k1) (hφ_mem k2); rwa [hφ_val k1, hφ_val k2] at this
    have e1 := heq_k 6 8; simp [vals12] at e1  -- v i4 = 0
    have e2 := heq_k 6 7; simp [vals12] at e2  -- v i2 + v i3 = 0
    have e3 := heq_k 6 0; simp [vals12] at e3  -- v i0 = v i3 + v i4
    have e4 := heq_k 6 1; simp [vals12] at e4  -- v i0 = v i2 + v i4
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
    rcases hx0U with rfl | rfl | rfl | rfl | rfl <;> exact hvx0 (by linarith)
  · exact cond_density_G23_large_compl U w2 w3 v h2U h3U hGU_pos hlarge

set_option maxHeartbeats 1600000 in
/-- Canonical `(4, 2) × (3, 1), e = 2 opp` closure:
`w2 = (1, 1, -1, -1, 0)` and `w3 = (1, 0, 1, 0, -1)` on `{i0, i1, i2, i3, i4}`. -/
private lemma cond_density_G23_42_31_e2_opp {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hnot_s3 : ¬ ∃ c : ℝ, ∃ w : Fin n → ℝ, c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
      (vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2))
    (i0 i1 i2 i3 i4 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    (hw2_vals : w2 i0 = 1 ∧ w2 i1 = 1 ∧ w2 i2 = -1 ∧ w2 i3 = -1 ∧ w2 i4 = 0)
    (hw3_vals : w3 i0 = 1 ∧ w3 i1 = 0 ∧ w3 i2 = 1 ∧ w3 i3 = 0 ∧ w3 i4 = -1)
    (h2U : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), w2 x = 0)
    (h3U : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), w3 x = 0)
    (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let U : Finset (Fin n) := {i0, i1, i2, i3, i4}
  have hi0U : i0 ∈ U := by simp [U]
  have hi1U : i1 ∈ U := by simp [U]
  have hi2U : i2 ∈ U := by simp [U]
  have hi3U : i3 ∈ U := by simp [U]
  have hi4U : i4 ∈ U := by simp [U]
  have hsum_U : ∀ f : Fin n → ℝ, (∀ x ∉ U, f x = 0) →
      ∑ x : Fin n, f x = f i0 + f i1 + f i2 + f i3 + f i4 := by
    intro f hf
    have hsub : ∑ x : Fin n, f x = ∑ x ∈ U, f x := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx; exact hf x hx
    rw [hsub]; dsimp only [U]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04] : i0 ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14] : i1 ∉ _),
        Finset.sum_insert (by simp [h23, h24] : i2 ∉ _),
        Finset.sum_insert (by simp [h34] : i3 ∉ _), Finset.sum_singleton]
    ring
  have ho2 : v i0 + v i1 = v i2 + v i3 := by
    have := hsum_U (fun x => w2 x * v x) (fun x hx => by dsimp only; rw [h2U x hx, zero_mul])
    unfold dot at hd2; rw [this] at hd2; dsimp only at hd2; rw [hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2] at hd2
    linarith
  have ho3 : v i4 = v i0 + v i2 := by
    have := hsum_U (fun x => w3 x * v x) (fun x hx => by dsimp only; rw [h3U x hx, zero_mul])
    unfold dot at hd3; rw [this] at hd3; dsimp only at hd3; rw [hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2] at hd3
    linarith
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let mkB (b0 b1 b2 b3 b4 : ℝ) : {x : Fin n // x ∈ U} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2
    else if x.1 = i3 then b3 else b4
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ U} → ℝ),
      ∑ x : {x : Fin n // x ∈ U}, f x.1 * b x =
        f i0 * b ⟨i0, hi0U⟩ + f i1 * b ⟨i1, hi1U⟩ + f i2 * b ⟨i2, hi2U⟩ +
        f i3 * b ⟨i3, hi3U⟩ + f i4 * b ⟨i4, hi4U⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ U}) =
        {⟨i0, hi0U⟩, ⟨i1, hi1U⟩, ⟨i2, hi2U⟩, ⟨i3, hi3U⟩, ⟨i4, hi4U⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simpa [U] using hx
    rw [huniv]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04] : (⟨i0, hi0U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h12, h13, h14] : (⟨i1, hi1U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h23, h24] : (⟨i2, hi2U⟩ : {x // x ∈ U}) ∉ _),
        Finset.sum_insert (by simp [h34] : (⟨i3, hi3U⟩ : {x // x ∈ U}) ∉ _), Finset.sum_singleton]
    ring
  have hmkB_vals : ∀ b0 b1 b2 b3 b4 : ℝ,
      mkB b0 b1 b2 b3 b4 ⟨i0, hi0U⟩ = b0 ∧ mkB b0 b1 b2 b3 b4 ⟨i1, hi1U⟩ = b1 ∧
      mkB b0 b1 b2 b3 b4 ⟨i2, hi2U⟩ = b2 ∧ mkB b0 b1 b2 b3 b4 ⟨i3, hi3U⟩ = b3 ∧
      mkB b0 b1 b2 b3 b4 ⟨i4, hi4U⟩ = b4 := by
    intro b0 b1 b2 b3 b4
    refine ⟨by simp [mkB], by simp [mkB, h01.symm], by simp [mkB, h02.symm, h12.symm],
      by simp [mkB, h03.symm, h13.symm, h23.symm],
      by simp [mkB, h04.symm, h14.symm, h24.symm, h34.symm]⟩
  have hmkB_mem : ∀ b0 b1 b2 b3 b4 : ℝ,
      (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) →
      (b3 = 0 ∨ b3 = 1) → (b4 = 0 ∨ b4 = 1) →
      b0 + b1 - b2 - b3 ≠ 0 → b0 + b2 - b4 ≠ 0 → mkB b0 b1 b2 b3 b4 ∈ G_U := by
    intro b0 b1 b2 b3 b4 h0 h1 h2 h3 h4 hn2 hn3
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_, ?_⟩
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _).1, (hmkB_vals _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _).2.2.2.2,
          hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2]
      intro hz; exact hn2 (by linarith)
    · rw [hsum_sub, (hmkB_vals _ _ _ _ _).1, (hmkB_vals _ _ _ _ _).2.1, (hmkB_vals _ _ _ _ _).2.2.1,
          (hmkB_vals _ _ _ _ _).2.2.2.1, (hmkB_vals _ _ _ _ _).2.2.2.2,
          hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2]
      intro hz; exact hn3 (by linarith)
  have hGU_pos : 0 < G_U.card := Finset.card_pos.mpr
    ⟨mkB 1 0 0 0 0, hmkB_mem 1 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  let φ : Fin 12 → ({x : Fin n // x ∈ U} → ℝ) :=
    ![mkB 0 1 0 0 1, mkB 0 0 0 1 1,
      mkB 1 1 1 0 0, mkB 1 0 1 1 0, mkB 1 1 1 0 1, mkB 1 0 1 1 1,
      mkB 1 0 0 0 0, mkB 1 1 0 0 0, mkB 1 1 0 1 0,
      mkB 0 0 1 0 0, mkB 0 0 1 1 0, mkB 0 1 1 1 0]
  have hφ_mem : ∀ k : Fin 12, φ k ∈ G_U := by
    intro k; fin_cases k <;> exact hmkB_mem _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let vals12 : Fin 12 → ℝ :=
    ![v i1 + v i4, v i3 + v i4,
      v i0 + v i2 + v i1, v i0 + v i2 + v i3, v i0 + v i2 + v i1 + v i4, v i0 + v i2 + v i3 + v i4,
      v i0, v i0 + v i1, v i0 + v i1 + v i3,
      v i2, v i2 + v i3, v i2 + v i1 + v i3]
  have hφ_val : ∀ k : Fin 12, (∑ x : {x : Fin n // x ∈ U}, v x.1 * φ k x) = vals12 k := by
    intro k; fin_cases k <;> (rw [hsum_sub]; simp [φ, vals12, hmkB_vals]; try ring)
  rcases compl_dichotomy U v with hzU | ⟨c_u, wu, hcu, hwu, hu_eq, hs1⟩ | ⟨c_u, wu, hcu, hwu, hu_eq, hs2'⟩ | hlarge
  · -- s' = 0
    apply cond_density_G23_s0 U w2 w3 v h2U h3U hzU
    have hne : v i0 ≠ 0 ∨ v i1 ≠ 0 ∨ v i2 ≠ 0 ∨ v i3 ≠ 0 ∨ v i4 ≠ 0 := by
      by_contra h; push_neg at h; apply hv_ne; ext x; simp only [Pi.zero_apply]
      by_cases hxU : x ∈ U
      · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
        rcases hxU with rfl | rfl | rfl | rfl | rfl <;> simp [h]
      · exact hzU x hxU
    have hnot_s3_aux : ∀ (j0 j1 j2 : Fin n), j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
        v j0 ≠ 0 → v j1 = -v j0 → v j2 = v j0 →
        (∀ x : Fin n, x ≠ j0 → x ≠ j1 → x ≠ j2 → v x = 0) → False := by
      intro j0 j1 j2 hj01 hj02 hj12 hvj0 hvj1 hvj2 hoth
      apply hnot_s3
      let w : Fin n → ℝ := fun x => if x = j0 ∨ x = j2 then 1 else if x = j1 then -1 else 0
      refine ⟨v j0, w, hvj0, fun x => by dsimp [w]; split_ifs <;> simp, ?_, ?_, Or.inl ?_⟩
      · ext x; simp only [Pi.smul_apply, smul_eq_mul, w]
        by_cases hx0 : x = j0; · subst hx0; simp
        by_cases hx2 : x = j2; · subst hx2; simp [hvj2]
        by_cases hx1 : x = j1; · subst hx1; simp [hx0, hx2, hvj1]
        simp [hx0, hx1, hx2, hoth x hx0 hx1 hx2]
      · have hws : vecSupp w = {j0, j1, j2} := by
          ext x; simp only [mem_vecSupp, w, Finset.mem_insert, Finset.mem_singleton]
          by_cases hx0 : x = j0; · subst hx0; simp
          by_cases hx2 : x = j2; · subst hx2; simp
          by_cases hx1 : x = j1; · subst hx1; simp [hx0, hx2]
          simp [hx0, hx1, hx2]
        rw [hws, Finset.card_insert_of_notMem (by simp [hj01, hj02]),
            Finset.card_insert_of_notMem (by simp [hj12]), Finset.card_singleton]
      · have hwn : negSupp w = {j1} := by
          ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, w, Finset.mem_singleton]
          by_cases hx0 : x = j0; · subst hx0; simp [hj01]; norm_num
          by_cases hx2 : x = j2; · subst hx2; simp [hj12.symm]; norm_num
          by_cases hx1 : x = j1; · subst hx1; simp [hx0, hx2]
          simp [hx0, hx1, hx2]
        rw [hwn, Finset.card_singleton]
    have hnot_s3a : ¬ (v i2 = 0 ∧ v i3 = 0 ∧ v i1 = -v i0 ∧ v i4 = v i0) := by
      rintro ⟨h2, h3, h1, h4⟩
      have hv0_ne : v i0 ≠ 0 := by intro h0; rcases hne with h | h | h | h | h <;> exact h (by linarith)
      exact hnot_s3_aux i0 i1 i4 h01 h04 h14 hv0_ne h1 h4 fun x hx0 hx1 hx4 => by
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
          · exact h2
          · exact h3
          · exact absurd rfl hx4
        · exact hzU x hxU
    have hnot_s3b : ¬ (v i0 = 0 ∧ v i1 = 0 ∧ v i3 = -v i2 ∧ v i4 = v i2) := by
      rintro ⟨h0, h1, h3, h4⟩
      have hv2_ne : v i2 ≠ 0 := by intro h2; rcases hne with h | h | h | h | h <;> exact h (by linarith)
      exact hnot_s3_aux i2 i3 i4 h23 h24 h34 hv2_ne h3 h4 fun x hx2 hx3 hx4 => by
        by_cases hxU : x ∈ U
        · simp only [U, Finset.mem_insert, Finset.mem_singleton] at hxU
          rcases hxU with rfl | rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact absurd rfl hx2
          · exact absurd rfl hx3
          · exact absurd rfl hx4
        · exact hzU x hxU
    have hφ_inj : Function.Injective φ := by
      let code : Fin 12 → ℕ × ℕ × ℕ × ℕ × ℕ :=
        ![(0,1,0,0,1), (0,0,0,1,1), (1,1,1,0,0), (1,0,1,1,0), (1,1,1,0,1), (1,0,1,1,1),
          (1,0,0,0,0), (1,1,0,0,0), (1,1,0,1,0), (0,0,1,0,0), (0,0,1,1,0), (0,1,1,1,0)]
      have hce : ∀ k : Fin 12,
          (φ k ⟨i0, hi0U⟩, φ k ⟨i1, hi1U⟩, φ k ⟨i2, hi2U⟩, φ k ⟨i3, hi3U⟩, φ k ⟨i4, hi4U⟩) =
          (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2.1 : ℝ),
           ((code k).2.2.2.1 : ℝ), ((code k).2.2.2.2 : ℝ)) := by
        intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
      have hci : Function.Injective code := by decide
      intro k1 k2 heq; apply hci
      have h1 := hce k1; have h2 := hce k2; rw [heq] at h1
      have ht := h1.symm.trans h2; simp only [Prod.mk.injEq, Nat.cast_inj] at ht
      exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 (Prod.ext ht.2.2.2.1 ht.2.2.2.2)))
    have hφ_surj : ∀ b ∈ G_U, ∃ k : Fin 12, φ k = b := by
      intro b hb; rw [Finset.mem_filter] at hb
      have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0U⟩
      have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1U⟩
      have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2U⟩
      have hb3 := mem_boolCubeOn.mp hb.1 ⟨i3, hi3U⟩
      have hb4 := mem_boolCubeOn.mp hb.1 ⟨i4, hi4U⟩
      have hn2 := hb.2.1; have hn3 := hb.2.2
      rw [hsum_sub, hw2_vals.1, hw2_vals.2.1, hw2_vals.2.2.1, hw2_vals.2.2.2.1, hw2_vals.2.2.2.2] at hn2
      rw [hsum_sub, hw3_vals.1, hw3_vals.2.1, hw3_vals.2.2.1, hw3_vals.2.2.2.1, hw3_vals.2.2.2.2] at hn3
      have hmk : b = mkB (b ⟨i0, hi0U⟩) (b ⟨i1, hi1U⟩) (b ⟨i2, hi2U⟩) (b ⟨i3, hi3U⟩) (b ⟨i4, hi4U⟩) := by
        ext ⟨x, hx⟩; simp only [mkB]; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp [h02.symm, h12.symm]
        · simp [h03.symm, h13.symm, h23.symm]
        · simp [h04.symm, h14.symm, h24.symm, h34.symm]
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      rcases hb3 with h3 | h3 <;> rcases hb4 with h4 | h4
      all_goals try (rw [h0, h1, h2, h3, h4] at hn2; norm_num at hn2)
      all_goals try (rw [h0, h1, h2, h3, h4] at hn3; norm_num at hn3)
      · exact ⟨1, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨9, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨10, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨0, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨11, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨6, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨3, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨5, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨7, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨8, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨2, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
      · exact ⟨4, by rw [hmk, h0, h1, h2, h3, h4]; rfl⟩
    have hcard12 : G_U.card = 12 := by
      have := Finset.card_bij (s := (Finset.univ : Finset (Fin 12))) (t := G_U)
        (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
        (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
      simpa using this.symm
    have hbij : ((boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
        ∑ k : Fin 12, if vals12 k = 0 then 1 else 0 := by
      have h1 : ((boolCubeOn {x : Fin n // x ∈ U}).filter
          (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card =
          (Finset.univ.filter (fun k : Fin 12 => vals12 k = 0)).card := by
        symm; refine Finset.card_bij (fun k _ => φ k) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
        · intro k hk; rw [Finset.mem_filter] at hk ⊢
          have hm := Finset.mem_filter.mp (hφ_mem k)
          exact ⟨hm.1, hm.2.1, hm.2.2, by rw [hφ_val k]; exact hk.2⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          obtain ⟨k, hk⟩ := hφ_surj b (Finset.mem_filter.mpr ⟨hb.1, hb.2.1, hb.2.2.1⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hφ_val k, hk]; exact hb.2.2.2⟩, hk⟩
      rw [h1, Finset.card_filter]
    have hlt := geom_42_31_e2_opp_s0 (v i0) (v i1) (v i2) (v i3) (v i4) ho2 ho3 hne hnot_s3a hnot_s3b
    have hsum12 : (∑ k : Fin 12, if vals12 k = 0 then 1 else 0) < 6 := by
      have hexp : (∑ k : Fin 12, if vals12 k = 0 then 1 else 0) =
          ((if v i1 + v i4 = 0 then 1 else 0) + (if v i3 + v i4 = 0 then 1 else 0)) +
          ((if v i0 + v i2 + v i1 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 = 0 then 1 else 0) +
           (if v i0 + v i2 + v i1 + v i4 = 0 then 1 else 0) + (if v i0 + v i2 + v i3 + v i4 = 0 then 1 else 0)) +
          ((if v i0 = 0 then 1 else 0) + (if v i0 + v i1 = 0 then 1 else 0) + (if v i0 + v i1 + v i3 = 0 then 1 else 0)) +
          ((if v i2 = 0 then 1 else 0) + (if v i2 + v i3 = 0 then 1 else 0) + (if v i2 + v i1 + v i3 = 0 then 1 else 0)) := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, vals12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, add_zero]; omega
      rw [hexp]; exact hlt
    change 2 * _ < G_U.card
    rw [hbij, hcard12]; omega
  · -- s' = 1
    apply cond_density_G23_s1 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs1
    intro t ht
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inl hs1)
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have hall_k : ∀ k : Fin 12, vals12 k = 0 ∨ vals12 k = t := by
      intro k; have := hall (φ k) (hφ_mem k); rw [hφ_val k] at this
      by_cases h : vals12 k = 0; exact Or.inl h; exact Or.inr (this h)
    have h0_p : v i0 = 0 ∨ v i0 = t := by simpa [vals12] using hall_k 6
    have h2_p : v i2 = 0 ∨ v i2 = t := by simpa [vals12] using hall_k 9
    have h01_p : v i0 + v i1 = 0 ∨ v i0 + v i1 = t := by simpa [vals12] using hall_k 7
    have h23_p : v i2 + v i3 = 0 ∨ v i2 + v i3 = t := by simpa [vals12] using hall_k 10
    have h021_p : v i0 + v i2 + v i1 = 0 ∨ v i0 + v i2 + v i1 = t := by simpa [vals12] using hall_k 2
    have h0214_p : v i0 + v i2 + v i1 + v i4 = 0 ∨ v i0 + v i2 + v i1 + v i4 = t := by simpa [vals12] using hall_k 4
    obtain ⟨z0, hz0, he0⟩ := sign_of_mem_pair h0_p
    obtain ⟨z2, hz2, he2⟩ := sign_of_mem_pair h2_p
    obtain ⟨z1, hz1, he1'⟩ := sign_of_sub_mem_pair h0_p h01_p
    obtain ⟨z3, hz3, he3'⟩ := sign_of_sub_mem_pair h2_p h23_p
    obtain ⟨z4, hz4, he4'⟩ := sign_of_sub_mem_pair h021_p h0214_p
    have he1 : v i1 = (z1 : ℝ) * t := by linarith
    have he3 : v i3 = (z3 : ℝ) * t := by linarith
    have he4 : v i4 = (z4 : ℝ) * t := by linarith
    have hzo2 : z0 + z1 = z2 + z3 := by
      have : ((z0 + z1 : Int) : ℝ) * t = ((z2 + z3 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzo3 : z4 = z0 + z2 := by
      have : ((z4 : Int) : ℝ) * t = ((z0 + z2 : Int) : ℝ) * t := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    have hzne : z0 ≠ 0 ∨ z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 ∨ z4 ≠ 0 := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
      rcases hx0U with rfl | rfl | rfl | rfl | rfl
      · left; intro h; rw [h] at he0; simp at he0; exact hvx0 he0
      · right; left; intro h; rw [h] at he1; simp at he1; exact hvx0 he1
      · right; right; left; intro h; rw [h] at he2; simp at he2; exact hvx0 he2
      · right; right; right; left; intro h; rw [h] at he3; simp at he3; exact hvx0 he3
      · right; right; right; right; intro h; rw [h] at he4; simp at he4; exact hvx0 he4
    have hcert := geom_42_31_e2_opp_s1_sign
    simp only [List.all_eq_true] at hcert
    have hrow := hcert z0 hz0 z1 hz1 z2 hz2 z3 hz3 z4 hz4
    have hcond : (z0 + z1 == z2 + z3 && z4 == z0 + z2 &&
        (z0 != 0 || z1 != 0 || z2 != 0 || z3 != 0 || z4 != 0)) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨hzo2, hzo3⟩, ?_⟩
      rcases hzne with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [hcond, if_pos rfl, List.any_eq_true] at hrow
    rcases hrow with ⟨val, hmem, hbad⟩
    simp only [Bool.and_eq_true, bne_iff_ne] at hbad
    have hbad_real : (val : ℝ) * t ≠ 0 ∧ (val : ℝ) * t ≠ t := by
      refine ⟨mul_ne_zero (Int.cast_ne_zero.mpr hbad.1) ht, fun h => hbad.2 ?_⟩
      have : (val : ℝ) * t = ((1 : Int) : ℝ) * t := by simpa using h
      exact Int.cast_injective (mul_right_cancel₀ ht this)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hall_k 0 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 1 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 2 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 3 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 4 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 5 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 6 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 7 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 8 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 9 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 10 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
    · rcases hall_k 11 with h | h <;> simp [vals12] at h <;> first | exact hbad_real.1 (by push_cast; linarith) | exact hbad_real.2 (by push_cast; linarith)
  · -- s' = 2
    apply cond_density_G23_s2 U w2 w3 v h2U h3U c_u wu hcu hwu hu_eq hs2'
    obtain ⟨x0, hx0U, hvx0⟩ := exists_nonzero_on_U_of_s1_s2 U hv1 hd1 hnt c_u wu hcu hwu hu_eq (Or.inr hs2')
    refine Classical.byContradiction fun hall => ?_
    push_neg at hall
    have heq_k : ∀ k1 k2 : Fin 12, vals12 k1 = vals12 k2 := fun k1 k2 => by
      have := hall (φ k1) (φ k2) (hφ_mem k1) (hφ_mem k2); rwa [hφ_val k1, hφ_val k2] at this
    have e1 := heq_k 6 7; simp [vals12] at e1  -- v i1 = 0
    have e2 := heq_k 7 8; simp [vals12] at e2  -- v i3 = 0
    have e3 := heq_k 6 0; simp [vals12] at e3  -- v i0 = v i1 + v i4
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx0U
    rcases hx0U with rfl | rfl | rfl | rfl | rfl <;> exact hvx0 (by linarith)
  · exact cond_density_G23_large_compl U w2 w3 v h2U h3U hGU_pos hlarge

/-! ### 5. Unified Overlap Classification & Main Family 1 Controllability Theorem -/

/-- Helper: negating a sign vector preserves `IsSignVec`, `vecSupp`, and swaps `pos` and `neg`. -/
private lemma neg_signVec {n : ℕ} {w : Fin n → ℝ} (hw : IsSignVec w) :
    IsSignVec (-w) ∧ vecSupp (-w) = vecSupp w ∧
    (negSupp (-w)).card = (vecSupp w).card - (negSupp w).card := by
  refine ⟨fun x => by rcases hw x with h | h | h <;> simp [h], ?_, ?_⟩
  · ext x; simp [mem_vecSupp]
  · have hsub : negSupp w ⊆ vecSupp w := fun x hx => mem_vecSupp.mpr (by
      have := (Finset.mem_filter.mp hx).2; linarith)
    have heq : negSupp (-w) = vecSupp w \ negSupp w := by
      ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply,
        Finset.mem_sdiff, mem_vecSupp]
      rcases hw x with h | h | h <;> simp [h] <;> norm_num
    rw [heq, Finset.card_sdiff hsub]

/-- Helper: scaling `w2, w3` by nonzero scalars does not change `G23` or `H_v ∩ G23`. -/
private lemma cond_density_G23_scale {n : ℕ} {w2 w3 v : Fin n → ℝ} {c2 c3 : ℝ}
    (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0)
    (hlt : 2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
           ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot (c2 • w2) b ≠ 0 ∧ dot (c3 • w3) b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot (c2 • w2) b ≠ 0 ∧ dot (c3 • w3) b ≠ 0)).card := by
  have hlin : ∀ (c : ℝ) (w b : Fin n → ℝ), dot (c • w) b = c * dot w b := fun c w b => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _; ring
  have hL : (boolCubeOn (Fin n)).filter (fun b => dot (c2 • w2) b ≠ 0 ∧ dot (c3 • w3) b ≠ 0 ∧ dot v b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0) := by
    ext b; simp [hlin, hc2, hc3]
  have hR : (boolCubeOn (Fin n)).filter (fun b => dot (c2 • w2) b ≠ 0 ∧ dot (c3 • w3) b ≠ 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0) := by
    ext b; simp [hlin, hc2, hc3]
  rw [hL, hR]; exact hlt

/-- Helper: swapping `w2, w3` does not change the conditional density inequality. -/
private lemma cond_density_G23_swap {n : ℕ} {w2 w3 v : Fin n → ℝ}
    (hlt : 2 * ((boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0 ∧ dot v b = 0)).card <
           ((boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0)).card) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  have hL : (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0 ∧ dot v b = 0) := by
    ext b; simp; tauto
  have hR : (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0) := by
    ext b; simp; tauto
  rw [hL, hR]; exact hlt

/-- General `e = 2` reduction for `(4, 2) × (4, 2)` orthogonal sign vectors. -/
private lemma cond_density_G23_42_42_e2 {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hw2 : IsSignVec w2) (hw3 : IsSignVec w3)
    (hs2 : (vecSupp w2).card = 4 ∧ (negSupp w2).card = 2)
    (hs3 : (vecSupp w3).card = 4 ∧ (negSupp w3).card = 2)
    (he2 : (vecSupp w2 ∩ vecSupp w3).card = 2)
    (h23 : dot w2 w3 = 0) (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  -- Helper when `w2` has the SAME sign on the 2-element intersection `I = S2 ∩ S3`
  have hsame : ∀ (wa wb : Fin n → ℝ), IsSignVec wa → IsSignVec wb →
      (vecSupp wa).card = 4 → (negSupp wa).card = 2 →
      (vecSupp wb).card = 4 → (negSupp wb).card = 2 →
      (vecSupp wa ∩ vecSupp wb).card = 2 →
      dot wa wb = 0 → dot wa v = 0 → dot wb v = 0 →
      (∀ x ∈ vecSupp wa ∩ vecSupp wb, wa x = 1) →
      2 * ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0)).card := by
    intro wa wb hwa hwb hsa4 hqa2 hsb4 hqb2 hI2 hab hav hbv hwa_pos
    obtain ⟨x0, x1, hx01, hI_eq⟩ := Finset.card_eq_two.mp hI2
    have hwa_x0 : wa x0 = 1 := hwa_pos x0 (by rw [hI_eq]; simp)
    have hwa_x1 : wa x1 = 1 := hwa_pos x1 (by rw [hI_eq]; simp)
    have hwb_nz : ∀ x ∈ vecSupp wb, wb x = 1 ∨ wb x = -1 := fun x hx => by
      rcases hwb x with h | h | h
      · exact Or.inr h
      · exact absurd h (mem_vecSupp.mp hx)
      · exact Or.inl h
    have hx0b : x0 ∈ vecSupp wb := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
    have hx1b : x1 ∈ vecSupp wb := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
    -- dot wa wb = wb x0 + wb x1 = 0!
    have hwb_sum : wb x0 + wb x1 = 0 := by
      have hsub : dot wa wb = ∑ x ∈ vecSupp wa ∩ vecSupp wb, wa x * wb x := by
        unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hxI
        by_cases h1 : wa x = 0; · rw [h1, zero_mul]
        · have h2 : wb x = 0 := Classical.byContradiction fun h2 =>
            hxI (Finset.mem_inter.mpr ⟨mem_vecSupp.mpr h1, mem_vecSupp.mpr h2⟩)
          rw [h2, mul_zero]
      rw [hsub, hI_eq, Finset.sum_pair hx01, hwa_x0, hwa_x1] at hab; linarith
    obtain ⟨i0, i1, h01, hI_i, hwb0, hwb1⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 ∧
        vecSupp wa ∩ vecSupp wb = {i0, i1} ∧ wb i0 = 1 ∧ wb i1 = -1 := by
      rcases hwb_nz x0 hx0b with h0 | h0 <;> rcases hwb_nz x1 hx1b with h1 | h1
      · linarith
      · exact ⟨x0, x1, hx01, hI_eq, h0, h1⟩
      · exact ⟨x1, x0, hx01.symm, by rw [hI_eq, Finset.pair_comm], h1, h0⟩
      · linarith
    have hwa0 : wa i0 = 1 := hwa_pos i0 (by rw [hI_i]; simp)
    have hwa1 : wa i1 = 1 := hwa_pos i1 (by rw [hI_i]; simp)
    -- The remaining 2 elements of vecSupp wa are negSupp wa = {i2, i3}
    obtain ⟨i2, i3, h23, hneg_a⟩ := Finset.card_eq_two.mp hqa2
    have hi2_neg : i2 ∈ negSupp wa := by rw [hneg_a]; simp
    have hi3_neg : i3 ∈ negSupp wa := by rw [hneg_a]; simp
    have hwa2 : wa i2 = -1 := (Finset.mem_filter.mp hi2_neg).2
    have hwa3 : wa i3 = -1 := (Finset.mem_filter.mp hi3_neg).2
    -- The remaining 2 elements of vecSupp wb \ I have one +1 (i4) and one -1 (i5)
    have hsb_diff : (vecSupp wb \ (vecSupp wa ∩ vecSupp wb)).card = 2 := by
      rw [Finset.card_sdiff Finset.inter_subset_right, hsb4, hI2]
    obtain ⟨y0, y1, hy01, hdiff_b⟩ := Finset.card_eq_two.mp hsb_diff
    have hy0_sd : y0 ∈ vecSupp wb \ (vecSupp wa ∩ vecSupp wb) := by rw [hdiff_b]; simp
    have hy0b : y0 ∈ vecSupp wb := (Finset.mem_sdiff.mp hy0_sd).1
    have hy1b : y1 ∈ vecSupp wb := (Finset.mem_sdiff.mp (by rw [hdiff_b]; simp)).1
    have hneg_b_card : (negSupp wb).card = 2 := hqb2
    -- Since wb i0 = 1, wb i1 = -1, exactly one of y0, y1 has wb = -1 and the other has wb = 1!
    have hwb_y_opp : (wb y0 = 1 ∧ wb y1 = -1) ∨ (wb y0 = -1 ∧ wb y1 = 1) := by
      have hwb_eq : vecSupp wb = {i0, i1, y0, y1} := by
        have hu := Finset.sdiff_union_of_subset (Finset.inter_subset_right : vecSupp wa ∩ vecSupp wb ⊆ vecSupp wb)
        rw [hdiff_b, hI_i] at hu; ext x; rw [← hu]; simp; tauto
      have hy0_ni : y0 ∉ ({i0, i1} : Finset (Fin n)) := by
        rw [← hI_i]; exact (Finset.mem_sdiff.mp (by rw [hdiff_b]; simp)).2
      have hy1_ni : y1 ∉ ({i0, i1} : Finset (Fin n)) := by
        rw [← hI_i]; exact (Finset.mem_sdiff.mp (by rw [hdiff_b]; simp)).2
      have hsum_b : ∑ x ∈ vecSupp wb, wb x = 0 := by
        have hns : negSupp wb ⊆ vecSupp wb := fun x hx => mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
        rw [← Finset.sum_sdiff hns]
        have h1 : ∑ x ∈ negSupp wb, wb x = -((negSupp wb).card : ℝ) := by
          calc ∑ x ∈ negSupp wb, wb x = ∑ _x ∈ negSupp wb, (-1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
            _ = -((negSupp wb).card : ℝ) := by simp
        have h2 : ∑ x ∈ vecSupp wb \ negSupp wb, wb x = ((vecSupp wb \ negSupp wb).card : ℝ) := by
          calc ∑ x ∈ vecSupp wb \ negSupp wb, wb x = ∑ _x ∈ vecSupp wb \ negSupp wb, (1 : ℝ) :=
                Finset.sum_congr rfl fun x hx => by
                  rw [Finset.mem_sdiff] at hx; rcases hwb_nz x hx.1 with h | h
                  · exact h
                  · exact absurd (by simp [negSupp, h]) hx.2
            _ = ((vecSupp wb \ negSupp wb).card : ℝ) := by simp
        rw [h1, h2, Finset.card_sdiff hns, hsb4, hqb2]; norm_num
      rw [hwb_eq, Finset.sum_insert (by simp [h01, show i0 ≠ y0 from fun h => hy0_ni (by simp [h]), show i0 ≠ y1 from fun h => hy1_ni (by simp [h])] : i0 ∉ _),
          Finset.sum_insert (by simp [show i1 ≠ y0 from fun h => hy0_ni (by simp [h]), show i1 ≠ y1 from fun h => hy1_ni (by simp [h])] : i1 ∉ _),
          Finset.sum_insert (by simp [hy01] : y0 ∉ _), Finset.sum_singleton, hwb0, hwb1] at hsum_b
      rcases hwb_nz y0 hy0b with h0 | h0 <;> rcases hwb_nz y1 hy1b with h1 | h1
      · linarith
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · linarith
    obtain ⟨i4, i5, h45, hdiff_i, hwb4, hwb5⟩ : ∃ i4 i5 : Fin n, i4 ≠ i5 ∧
        vecSupp wb \ (vecSupp wa ∩ vecSupp wb) = {i4, i5} ∧ wb i4 = 1 ∧ wb i5 = -1 := by
      rcases hwb_y_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨y0, y1, hy01, hdiff_b, h0, h1⟩
      · exact ⟨y1, y0, hy01.symm, by rw [hdiff_b, Finset.pair_comm], h1, h0⟩
    -- Pairwise distinctness of i0, i1, i2, i3, i4, i5 and support equalities
    have hi0a : i0 ∈ vecSupp wa := (Finset.mem_inter.mp (by rw [hI_i]; simp)).1
    have hi1a : i1 ∈ vecSupp wa := (Finset.mem_inter.mp (by rw [hI_i]; simp)).1
    have hi2a : i2 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi3a : i3 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi4b : i4 ∈ vecSupp wb := (Finset.mem_sdiff.mp (by rw [hdiff_i]; simp)).1
    have hi5b : i5 ∈ vecSupp wb := (Finset.mem_sdiff.mp (by rw [hdiff_i]; simp)).1
    have hi4na : i4 ∉ vecSupp wa := fun h => (Finset.mem_sdiff.mp (by rw [hdiff_i]; simp)).2 (Finset.mem_inter.mpr ⟨h, hi4b⟩)
    have hi5na : i5 ∉ vecSupp wa := fun h => (Finset.mem_sdiff.mp (by rw [hdiff_i]; simp)).2 (Finset.mem_inter.mpr ⟨h, hi5b⟩)
    have h02 : i0 ≠ i2 := fun h => by rw [h] at hwa0; linarith
    have h03 : i0 ≠ i3 := fun h => by rw [h] at hwa0; linarith
    have h12 : i1 ≠ i2 := fun h => by rw [h] at hwa1; linarith
    have h13 : i1 ≠ i3 := fun h => by rw [h] at hwa1; linarith
    have h04 : i0 ≠ i4 := fun h => hi4na (h ▸ hi0a)
    have h05 : i0 ≠ i5 := fun h => hi5na (h ▸ hi0a)
    have h14 : i1 ≠ i4 := fun h => hi4na (h ▸ hi1a)
    have h15 : i1 ≠ i5 := fun h => hi5na (h ▸ hi1a)
    have h24 : i2 ≠ i4 := fun h => hi4na (h ▸ hi2a)
    have h25 : i2 ≠ i5 := fun h => hi5na (h ▸ hi2a)
    have h34 : i3 ≠ i4 := fun h => hi4na (h ▸ hi3a)
    have h35 : i3 ≠ i5 := fun h => hi5na (h ▸ hi3a)
    have hwa_supp : vecSupp wa = {i0, i1, i2, i3} := by
      have hsub : ({i0, i1, i2, i3} : Finset (Fin n)) ⊆ vecSupp wa := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({i0, i1, i2, i3} : Finset (Fin n)).card = (vecSupp wa).card := by
        rw [hsa4, Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hwb_supp : vecSupp wb = {i0, i1, i4, i5} := by
      have hu := Finset.sdiff_union_of_subset (Finset.inter_subset_right : vecSupp wa ∩ vecSupp wb ⊆ vecSupp wb)
      rw [hdiff_i, hI_i] at hu; ext x; rw [← hu]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hwa4 : wa i4 = 0 := Classical.byContradiction fun h => hi4na (mem_vecSupp.mpr h)
    have hwa5 : wa i5 = 0 := Classical.byContradiction fun h => hi5na (mem_vecSupp.mpr h)
    have hwb2 : wb i2 = 0 := Classical.byContradiction fun h => by
      have hm : i2 ∈ vecSupp wb := mem_vecSupp.mpr h
      rw [hwb_supp] at hm; simp [h02.symm, h12.symm, h24, h25] at hm
    have hwb3 : wb i3 = 0 := Classical.byContradiction fun h => by
      have hm : i3 ∈ vecSupp wb := mem_vecSupp.mpr h
      rw [hwb_supp] at hm; simp [h03.symm, h13.symm, h34, h35] at hm
    have haU : ∀ x ∉ ({i0, i1, i2, i3, i4, i5} : Finset (Fin n)), wa x = 0 := fun x hx =>
      Classical.byContradiction fun h => hx (by
        have hm : x ∈ vecSupp wa := mem_vecSupp.mpr h
        rw [hwa_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
    have hbU : ∀ x ∉ ({i0, i1, i2, i3, i4, i5} : Finset (Fin n)), wb x = 0 := fun x hx =>
      Classical.byContradiction fun h => hx (by
        have hm : x ∈ vecSupp wb := mem_vecSupp.mpr h
        rw [hwb_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
    exact cond_density_G23_42_42_e2_canon hv1 hv_ne hd1 hnt i0 i1 i2 i3 i4 i5
      h01 h02 h03 h04 h05 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
      ⟨hwa0, hwa1, hwa2, hwa3, hwa4, hwa5⟩ ⟨hwb0, hwb1, hwb2, hwb3, hwb4, hwb5⟩ haU hbU hav hbv
  -- Now split on whether w2 has same sign (+1,+1), same sign (-1,-1), or opposite signs on I!
  obtain ⟨x0, x1, hx01, hI_eq⟩ := Finset.card_eq_two.mp he2
  have hx02 : x0 ∈ vecSupp w2 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).1
  have hx12 : x1 ∈ vecSupp w2 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).1
  have hx03 : x0 ∈ vecSupp w3 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
  have hx13 : x1 ∈ vecSupp w3 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
  have h23_sum : w2 x0 * w3 x0 + w2 x1 * w3 x1 = 0 := by
    have hsub : dot w2 w3 = ∑ x ∈ vecSupp w2 ∩ vecSupp w3, w2 x * w3 x := by
      unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxI
      by_cases h1 : w2 x = 0; · rw [h1, zero_mul]
      · have h2 : w3 x = 0 := Classical.byContradiction fun h2 =>
          hxI (Finset.mem_inter.mpr ⟨mem_vecSupp.mpr h1, mem_vecSupp.mpr h2⟩)
        rw [h2, mul_zero]
    rw [hsub, hI_eq, Finset.sum_pair hx01] at h23; exact h23
  rcases hw2 x0 with h20 | h20 | h20
  · rcases hw2 x1 with h21 | h21 | h21
    · -- w2 = (-1, -1) on I: negate w2!
      have hn := neg_signVec hw2
      have hneg := hsame (-w2) w3 hn.1 hw3 (by rw [hn.2.1]; exact hs2.1) (by rw [hn.2.2, hs2.1, hs2.2])
        hs3.1 hs3.2 (by rw [hn.2.1]; exact he2)
        (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact h23) (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact hd2) hd3 (fun x hx => by
          rw [hn.2.1, hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [h20, h21])
      have := cond_density_G23_scale (c2 := -1) (c3 := 1) (by norm_num) (by norm_num) hneg
      simpa using this
    · exact absurd h21 (mem_vecSupp.mp hx12)
    · -- w2 = (-1, +1) on I: so w3 has SAME sign on I! Swap w2 and w3!
      rcases hw3 x0 with h30 | h30 | h30; · -- w3 = (-1, -1) on I: negate w3 and swap!
        have h31 : w3 x1 = -1 := by rcases hw3 x1 with h | h | h; exact h; exact absurd h (mem_vecSupp.mp hx13); rw [h20, h21, h30, h] at h23_sum; norm_num at h23_sum
        have hn := neg_signVec hw3
        have hneg := hsame (-w3) w2 hn.1 hw2 (by rw [hn.2.1]; exact hs3.1) (by rw [hn.2.2, hs3.1, hs3.2])
          hs2.1 hs2.2 (by rw [hn.2.1, Finset.inter_comm]; exact he2)
          (by simp [dot, mul_comm, show ∑ x, w2 x * w3 x = 0 from h23]) (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact hd3) hd2
          (fun x hx => by
            rw [hn.2.1, Finset.inter_comm, hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h30, h31])
        have hsc := cond_density_G23_scale (c2 := -1) (c3 := 1) (by norm_num) (by norm_num) hneg
        exact cond_density_G23_swap (by simpa using hsc)
      · exact absurd h30 (mem_vecSupp.mp hx03)
      · -- w3 = (+1, +1) on I: swap w2 and w3!
        have h31 : w3 x1 = 1 := by rcases hw3 x1 with h | h | h; rw [h20, h21, h30, h] at h23_sum; norm_num at h23_sum; exact absurd h (mem_vecSupp.mp hx13); exact h
        exact cond_density_G23_swap (hsame w3 w2 hw3 hw2 hs3.1 hs3.2 hs2.1 hs2.2
          (by rw [Finset.inter_comm]; exact he2)
          (by unfold dot at h23 ⊢; simpa [mul_comm] using h23) hd3 hd2
          (fun x hx => by
            rw [Finset.inter_comm, hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption))
  · exact absurd h20 (mem_vecSupp.mp hx02)
  · rcases hw2 x1 with h21 | h21 | h21
    · -- w2 = (+1, -1) on I: w3 has SAME sign on I! Swap!
      rcases hw3 x0 with h30 | h30 | h30; · -- w3 = (-1, -1)
        have h31 : w3 x1 = -1 := by rcases hw3 x1 with h | h | h; exact h; exact absurd h (mem_vecSupp.mp hx13); rw [h20, h21, h30, h] at h23_sum; norm_num at h23_sum
        have hn := neg_signVec hw3
        have hneg := hsame (-w3) w2 hn.1 hw2 (by rw [hn.2.1]; exact hs3.1) (by rw [hn.2.2, hs3.1, hs3.2])
          hs2.1 hs2.2 (by rw [hn.2.1, Finset.inter_comm]; exact he2)
          (by simp [dot, mul_comm, show ∑ x, w2 x * w3 x = 0 from h23]) (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact hd3) hd2
          (fun x hx => by
            rw [hn.2.1, Finset.inter_comm, hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [h30, h31])
        have hsc := cond_density_G23_scale (c2 := -1) (c3 := 1) (by norm_num) (by norm_num) hneg
        exact cond_density_G23_swap (by simpa using hsc)
      · exact absurd h30 (mem_vecSupp.mp hx03)
      · -- w3 = (+1, +1)
        have h31 : w3 x1 = 1 := by rcases hw3 x1 with h | h | h; rw [h20, h21, h30, h] at h23_sum; norm_num at h23_sum; exact absurd h (mem_vecSupp.mp hx13); exact h
        exact cond_density_G23_swap (hsame w3 w2 hw3 hw2 hs3.1 hs3.2 hs2.1 hs2.2
          (by rw [Finset.inter_comm]; exact he2)
          (by unfold dot at h23 ⊢; simpa [mul_comm] using h23) hd3 hd2
          (fun x hx => by
            rw [Finset.inter_comm, hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption))
    · exact absurd h21 (mem_vecSupp.mp hx12)
    · -- w2 = (+1, +1) on I!
      exact hsame w2 w3 hw2 hw3 hs2.1 hs2.2 hs3.1 hs3.2 he2 h23 hd2 hd3 (fun x hx => by
        rw [hI_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)

/-- General `e = 2` reduction for `(4, 2) × (3, 1)` orthogonal sign vectors. -/
private lemma cond_density_G23_42_31_e2 {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hnot_s3 : ¬ ∃ c : ℝ, ∃ w : Fin n → ℝ, c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
      (vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2))
    (hw2 : IsSignVec w2) (hw3 : IsSignVec w3)
    (hs2 : (vecSupp w2).card = 4 ∧ (negSupp w2).card = 2)
    (hs3 : (vecSupp w3).card = 3 ∧ (negSupp w3).card = 1)
    (he2 : (vecSupp w2 ∩ vecSupp w3).card = 2)
    (h23 : dot w2 w3 = 0) (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  obtain ⟨x0, x1, hx01, hI_eq⟩ := Finset.card_eq_two.mp he2
  have hx02 : x0 ∈ vecSupp w2 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).1
  have hx12 : x1 ∈ vecSupp w2 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).1
  have hx03 : x0 ∈ vecSupp w3 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
  have hx13 : x1 ∈ vecSupp w3 := (Finset.mem_inter.mp (by rw [hI_eq]; simp)).2
  have h23_sum : w2 x0 * w3 x0 + w2 x1 * w3 x1 = 0 := by
    have hsub : dot w2 w3 = ∑ x ∈ vecSupp w2 ∩ vecSupp w3, w2 x * w3 x := by
      unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxI
      by_cases h1 : w2 x = 0; · rw [h1, zero_mul]
      · have h2 : w3 x = 0 := Classical.byContradiction fun h2 =>
          hxI (Finset.mem_inter.mpr ⟨mem_vecSupp.mpr h1, mem_vecSupp.mpr h2⟩)
        rw [h2, mul_zero]
    rw [hsub, hI_eq, Finset.sum_pair hx01] at h23; exact h23
  -- The unique element i4 ∈ vecSupp w3 \ I
  have hdiff3_card : (vecSupp w3 \ (vecSupp w2 ∩ vecSupp w3)).card = 1 := by
    rw [Finset.card_sdiff Finset.inter_subset_right, hs3.1, he2]
  obtain ⟨i4, hdiff3_eq⟩ := Finset.card_eq_one.mp hdiff3_card
  have hi4_3 : i4 ∈ vecSupp w3 := (Finset.mem_sdiff.mp (by rw [hdiff3_eq]; simp)).1
  have hi4_n2 : i4 ∉ vecSupp w2 := fun h => (Finset.mem_sdiff.mp (by rw [hdiff3_eq]; simp)).2 (Finset.mem_inter.mpr ⟨h, hi4_3⟩)
  have hw3_supp : vecSupp w3 = {x0, x1, i4} := by
    have hu := Finset.sdiff_union_of_subset (Finset.inter_subset_right : vecSupp w2 ∩ vecSupp w3 ⊆ vecSupp w3)
    rw [hdiff3_eq, hI_eq] at hu; ext x; rw [← hu]; simp; tauto
  have hsum3 : w3 x0 + w3 x1 + w3 i4 = 1 := by
    have hns : negSupp w3 ⊆ vecSupp w3 := fun x hx => mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
    have hs : ∑ x ∈ vecSupp w3, w3 x = 1 := by
      rw [← Finset.sum_sdiff hns]
      have h1 : ∑ x ∈ negSupp w3, w3 x = -((negSupp w3).card : ℝ) := by
        calc ∑ x ∈ negSupp w3, w3 x = ∑ _x ∈ negSupp w3, (-1 : ℝ) := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp hx).2
          _ = -((negSupp w3).card : ℝ) := by simp
      have h2 : ∑ x ∈ vecSupp w3 \ negSupp w3, w3 x = ((vecSupp w3 \ negSupp w3).card : ℝ) := by
        calc ∑ x ∈ vecSupp w3 \ negSupp w3, w3 x = ∑ _x ∈ vecSupp w3 \ negSupp w3, (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx => by
                rw [Finset.mem_sdiff] at hx; rcases hw3 x with h | h | h
                · exact absurd (by simp [negSupp, h]) hx.2
                · exact absurd h (mem_vecSupp.mp hx.1)
                · exact h
          _ = ((vecSupp w3 \ negSupp w3).card : ℝ) := by simp
      rw [h1, h2, Finset.card_sdiff hns, hs3.1, hs3.2]; norm_num
    rw [hw3_supp, Finset.sum_insert (by simp [hx01, show x0 ≠ i4 from fun h => hi4_n2 (h ▸ hx02)] : x0 ∉ _),
        Finset.sum_insert (by simp [show x1 ≠ i4 from fun h => hi4_n2 (h ▸ hx12)] : x1 ∉ _),
        Finset.sum_singleton] at hs; linarith
  -- Helper for same-sign-on-I with w2 = +1 on I
  have hsame : ∀ (wa : Fin n → ℝ), IsSignVec wa → (vecSupp wa).card = 4 → (negSupp wa).card = 2 →
      vecSupp wa = vecSupp w2 → dot wa w3 = 0 → dot wa v = 0 →
      wa x0 = 1 → wa x1 = 1 →
      2 * ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
    intro wa hwa hsa4 hqa2 hsupp_a ha3 hav hwa_x0 hwa_x1
    have hwb_nz : ∀ x ∈ vecSupp w3, w3 x = 1 ∨ w3 x = -1 := fun x hx => by
      rcases hw3 x with h | h | h; exact Or.inr h; exact absurd h (mem_vecSupp.mp hx); exact Or.inl h
    have hw3_opp : (w3 x0 = 1 ∧ w3 x1 = -1) ∨ (w3 x0 = -1 ∧ w3 x1 = 1) := by
      have hsum_I : w3 x0 + w3 x1 = 0 := by
        have hsub : dot wa w3 = ∑ x ∈ vecSupp wa ∩ vecSupp w3, wa x * w3 x := by
          unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hxI
          by_cases h1 : wa x = 0; · rw [h1, zero_mul]
          · have h2 : w3 x = 0 := Classical.byContradiction fun h2 =>
              hxI (Finset.mem_inter.mpr ⟨mem_vecSupp.mpr h1, mem_vecSupp.mpr h2⟩)
            rw [h2, mul_zero]
        rw [hsub, hsupp_a, hI_eq, Finset.sum_pair hx01, hwa_x0, hwa_x1] at ha3; linarith
      rcases hwb_nz x0 hx03 with h0 | h0 <;> rcases hwb_nz x1 hx13 with h1 | h1
      · linarith
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr ⟨h0, h1⟩
      · linarith
    obtain ⟨i0, i1, h01, hI_i, hw30, hw31, hwa0, hwa1⟩ :
        ∃ i0 i1 : Fin n, i0 ≠ i1 ∧ ({i0, i1} : Finset (Fin n)) = {x0, x1} ∧
          w3 i0 = 1 ∧ w3 i1 = -1 ∧ wa i0 = 1 ∧ wa i1 = 1 := by
      rcases hw3_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨x0, x1, hx01, rfl, h0, h1, hwa_x0, hwa_x1⟩
      · exact ⟨x1, x0, hx01.symm, Finset.pair_comm x1 x0, h1, h0, hwa_x1, hwa_x0⟩
    have hw34 : w3 i4 = 1 := by
      rcases hw3_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith
    obtain ⟨i2, i3, h23, hneg_a⟩ := Finset.card_eq_two.mp hqa2
    have hi2_neg : i2 ∈ negSupp wa := by rw [hneg_a]; simp
    have hi3_neg : i3 ∈ negSupp wa := by rw [hneg_a]; simp
    have hwa2 : wa i2 = -1 := (Finset.mem_filter.mp hi2_neg).2
    have hwa3 : wa i3 = -1 := (Finset.mem_filter.mp hi3_neg).2
    have hi0a : i0 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi1a : i1 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi2a : i2 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi3a : i3 ∈ vecSupp wa := mem_vecSupp.mpr (by linarith)
    have hi4na : i4 ∉ vecSupp wa := by rw [hsupp_a]; exact hi4_n2
    have h02 : i0 ≠ i2 := fun h => by rw [h] at hwa0; linarith
    have h03 : i0 ≠ i3 := fun h => by rw [h] at hwa0; linarith
    have h12 : i1 ≠ i2 := fun h => by rw [h] at hwa1; linarith
    have h13 : i1 ≠ i3 := fun h => by rw [h] at hwa1; linarith
    have h04 : i0 ≠ i4 := fun h => hi4na (h ▸ hi0a)
    have h14 : i1 ≠ i4 := fun h => hi4na (h ▸ hi1a)
    have h24 : i2 ≠ i4 := fun h => hi4na (h ▸ hi2a)
    have h34 : i3 ≠ i4 := fun h => hi4na (h ▸ hi3a)
    have hwa_supp : vecSupp wa = {i0, i1, i2, i3} := by
      have hsub : ({i0, i1, i2, i3} : Finset (Fin n)) ⊆ vecSupp wa := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard : ({i0, i1, i2, i3} : Finset (Fin n)).card = (vecSupp wa).card := by
        rw [hsa4, Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hw3_supp' : vecSupp w3 = {i0, i1, i4} := by
      ext x; rw [hw3_supp]
      have hp : x ∈ ({i0, i1} : Finset (Fin n)) ↔ x ∈ ({x0, x1} : Finset (Fin n)) := by rw [hI_i]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      constructor
      · rintro (rfl | rfl | rfl)
        · rcases hp.mpr (Or.inl rfl) with h | h <;> simp [h]
        · rcases hp.mpr (Or.inr rfl) with h | h <;> simp [h]
        · simp
      · rintro (rfl | rfl | rfl)
        · rcases hp.mp (Or.inl rfl) with h | h <;> simp [h]
        · rcases hp.mp (Or.inr rfl) with h | h <;> simp [h]
        · simp
    have hwa4 : wa i4 = 0 := Classical.byContradiction fun h => hi4na (mem_vecSupp.mpr h)
    have hw32 : w3 i2 = 0 := Classical.byContradiction fun h => by
      have hm : i2 ∈ vecSupp w3 := mem_vecSupp.mpr h
      rw [hw3_supp'] at hm; simp [h02.symm, h12.symm, h24] at hm
    have hw33 : w3 i3 = 0 := Classical.byContradiction fun h => by
      have hm : i3 ∈ vecSupp w3 := mem_vecSupp.mpr h
      rw [hw3_supp'] at hm; simp [h03.symm, h13.symm, h34] at hm
    have haU : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), wa x = 0 := fun x hx =>
      Classical.byContradiction fun h => hx (by
        have hm : x ∈ vecSupp wa := mem_vecSupp.mpr h
        rw [hwa_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
    have hbU : ∀ x ∉ ({i0, i1, i2, i3, i4} : Finset (Fin n)), w3 x = 0 := fun x hx =>
      Classical.byContradiction fun h => hx (by
        have hm : x ∈ vecSupp w3 := mem_vecSupp.mpr h
        rw [hw3_supp'] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp)
    exact cond_density_G23_42_31_e2_same hv1 hv_ne hd1 hnt hnot_s3 i0 i1 i2 i3 i4
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      ⟨hwa0, hwa1, hwa2, hwa3, hwa4⟩ ⟨hw30, hw31, hw32, hw33, hw34⟩ haU hbU hav hd3
  -- Split on signs of w2 on {x0, x1}!
  rcases hw2 x0 with h20 | h20 | h20
  · rcases hw2 x1 with h21 | h21 | h21
    · -- w2 = (-1, -1) on I: negate w2!
      have hn := neg_signVec hw2
      have hneg := hsame (-w2) hn.1 (by rw [hn.2.1]; exact hs2.1) (by rw [hn.2.2, hs2.1, hs2.2])
        hn.2.1 (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact h23) (by simp only [dot, Pi.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]; exact hd2) (by simp [h20]) (by simp [h21])
      have := cond_density_G23_scale (c2 := -1) (c3 := 1) (by norm_num) (by norm_num) hneg
      simpa using this
    · exact absurd h21 (mem_vecSupp.mp hx12)
    · -- w2 = (-1, +1) on I ⇒ opp case with i0 = x1 (+1), i2 = x0 (-1)!
      have h3_eq : w3 x0 = 1 ∧ w3 x1 = 1 ∧ w3 i4 = -1 := by
        rcases hw3 x0 with h30 | h30 | h30 <;> rcases hw3 x1 with h31 | h31 | h31 <;>
        rcases hw3 i4 with h34 | h34 | h34
        all_goals try exact absurd h30 (mem_vecSupp.mp hx03)
        all_goals try exact absurd h31 (mem_vecSupp.mp hx13)
        all_goals try exact absurd h34 (mem_vecSupp.mp hi4_3)
        all_goals try (rw [h20, h21, h30, h31] at h23_sum; norm_num at h23_sum)
        all_goals try linarith
        exact ⟨h30, h31, h34⟩
      have hneg_sub : negSupp w2 ⊆ vecSupp w2 := fun x hx => mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
      have hpos_card : ((vecSupp w2 \ negSupp w2).erase x1).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx12, by simp [negSupp, h21]; norm_num⟩),
            Finset.card_sdiff hneg_sub, hs2.1, hs2.2]
      have hneg_card : ((negSupp w2).erase x0).card = 1 := by
        rw [Finset.card_erase_of_mem (by simp [negSupp, h20]), hs2.2]
      obtain ⟨i1, hi1_eq⟩ := Finset.card_eq_one.mp hpos_card
      obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hneg_card
      have hi1_mem : i1 ∈ (vecSupp w2 \ negSupp w2).erase x1 := by rw [hi1_eq]; simp
      have hi3_mem : i3 ∈ (negSupp w2).erase x0 := by rw [hi3_eq]; simp
      have hw21 : w2 i1 = 1 := by
        have hm := Finset.mem_sdiff.mp (Finset.mem_erase.mp hi1_mem).2
        rcases hw2 i1 with h | h | h
        · exact absurd (by simp [negSupp, h]) hm.2
        · exact absurd h (mem_vecSupp.mp hm.1)
        · exact h
      have hw23 : w2 i3 = -1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi3_mem).2).2
      have h01 : x1 ≠ i1 := (Finset.mem_erase.mp hi1_mem).1.symm
      have h23' : x0 ≠ i3 := (Finset.mem_erase.mp hi3_mem).1.symm
      have h02 : x1 ≠ x0 := hx01.symm
      have h03 : x1 ≠ i3 := fun h => by rw [h] at h21; linarith
      have h12 : i1 ≠ x0 := fun h => by rw [h] at hw21; linarith
      have h13 : i1 ≠ i3 := fun h => by rw [h] at hw21; linarith
      have h04 : x1 ≠ i4 := fun h => hi4_n2 (h ▸ hx12)
      have h14 : i1 ≠ i4 := fun h => hi4_n2 (h ▸ mem_vecSupp.mpr (by linarith))
      have h24 : x0 ≠ i4 := fun h => hi4_n2 (h ▸ hx02)
      have h34 : i3 ≠ i4 := fun h => hi4_n2 (h ▸ mem_vecSupp.mpr (by linarith))
      have hw2_supp : vecSupp w2 = {x1, i1, x0, i3} := by
        have hsub : ({x1, i1, x0, i3} : Finset (Fin n)) ⊆ vecSupp w2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hx12
          · exact mem_vecSupp.mpr (by linarith)
          · exact hx02
          · exact mem_vecSupp.mpr (by linarith)
        have hcard : ({x1, i1, x0, i3} : Finset (Fin n)).card = (vecSupp w2).card := by
          rw [hs2.1, Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
              Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hw24 : w2 i4 = 0 := Classical.byContradiction fun h => hi4_n2 (mem_vecSupp.mpr h)
      have hw31 : w3 i1 = 0 := Classical.byContradiction fun h => by
        have hm : i1 ∈ vecSupp w3 := mem_vecSupp.mpr h
        rw [hw3_supp] at hm; simp [h12, h01.symm, h14] at hm
      have hw33 : w3 i3 = 0 := Classical.byContradiction fun h => by
        have hm : i3 ∈ vecSupp w3 := mem_vecSupp.mpr h
        rw [hw3_supp] at hm; simp [h23'.symm, h03.symm, h34] at hm
      have haU : ∀ x ∉ ({x1, i1, x0, i3, i4} : Finset (Fin n)), w2 x = 0 := fun x hx =>
        Classical.byContradiction fun h => hx (by
          have hm : x ∈ vecSupp w2 := mem_vecSupp.mpr h
          rw [hw2_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
      have hbU : ∀ x ∉ ({x1, i1, x0, i3, i4} : Finset (Fin n)), w3 x = 0 := fun x hx =>
        Classical.byContradiction fun h => hx (by
          have hm : x ∈ vecSupp w3 := mem_vecSupp.mpr h
          rw [hw3_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp)
      exact cond_density_G23_42_31_e2_opp hv1 hv_ne hd1 hnt hnot_s3 x1 i1 x0 i3 i4
        h01 h02 h03 h04 h12 h13 h14 h23' h24 h34
        ⟨h21, hw21, h20, hw23, hw24⟩ ⟨h3_eq.2.1, hw31, h3_eq.1, hw33, h3_eq.2.2⟩ haU hbU hd2 hd3
  · exact absurd h20 (mem_vecSupp.mp hx02)
  · rcases hw2 x1 with h21 | h21 | h21
    · -- w2 = (+1, -1) on I ⇒ opp case with i0 = x0 (+1), i2 = x1 (-1)!
      have h3_eq : w3 x0 = 1 ∧ w3 x1 = 1 ∧ w3 i4 = -1 := by
        rcases hw3 x0 with h30 | h30 | h30 <;> rcases hw3 x1 with h31 | h31 | h31 <;>
        rcases hw3 i4 with h34 | h34 | h34
        all_goals try exact absurd h30 (mem_vecSupp.mp hx03)
        all_goals try exact absurd h31 (mem_vecSupp.mp hx13)
        all_goals try exact absurd h34 (mem_vecSupp.mp hi4_3)
        all_goals try (rw [h20, h21, h30, h31] at h23_sum; norm_num at h23_sum)
        all_goals try linarith
        exact ⟨h30, h31, h34⟩
      have hneg_sub : negSupp w2 ⊆ vecSupp w2 := fun x hx => mem_vecSupp.mpr (by have := (Finset.mem_filter.mp hx).2; linarith)
      have hpos_card : ((vecSupp w2 \ negSupp w2).erase x0).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx02, by simp [negSupp, h20]; norm_num⟩),
            Finset.card_sdiff hneg_sub, hs2.1, hs2.2]
      have hneg_card : ((negSupp w2).erase x1).card = 1 := by
        rw [Finset.card_erase_of_mem (by simp [negSupp, h21]), hs2.2]
      obtain ⟨i1, hi1_eq⟩ := Finset.card_eq_one.mp hpos_card
      obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hneg_card
      have hi1_mem : i1 ∈ (vecSupp w2 \ negSupp w2).erase x0 := by rw [hi1_eq]; simp
      have hi3_mem : i3 ∈ (negSupp w2).erase x1 := by rw [hi3_eq]; simp
      have hw21 : w2 i1 = 1 := by
        have hm := Finset.mem_sdiff.mp (Finset.mem_erase.mp hi1_mem).2
        rcases hw2 i1 with h | h | h
        · exact absurd (by simp [negSupp, h]) hm.2
        · exact absurd h (mem_vecSupp.mp hm.1)
        · exact h
      have hw23 : w2 i3 = -1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi3_mem).2).2
      have h01 : x0 ≠ i1 := (Finset.mem_erase.mp hi1_mem).1.symm
      have h23' : x1 ≠ i3 := (Finset.mem_erase.mp hi3_mem).1.symm
      have h02 : x0 ≠ x1 := hx01
      have h03 : x0 ≠ i3 := fun h => by rw [h] at h20; linarith
      have h12 : i1 ≠ x1 := fun h => by rw [h] at hw21; linarith
      have h13 : i1 ≠ i3 := fun h => by rw [h] at hw21; linarith
      have h04 : x0 ≠ i4 := fun h => hi4_n2 (h ▸ hx02)
      have h14 : i1 ≠ i4 := fun h => hi4_n2 (h ▸ mem_vecSupp.mpr (by linarith))
      have h24 : x1 ≠ i4 := fun h => hi4_n2 (h ▸ hx12)
      have h34 : i3 ≠ i4 := fun h => hi4_n2 (h ▸ mem_vecSupp.mpr (by linarith))
      have hw2_supp : vecSupp w2 = {x0, i1, x1, i3} := by
        have hsub : ({x0, i1, x1, i3} : Finset (Fin n)) ⊆ vecSupp w2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hx02
          · exact mem_vecSupp.mpr (by linarith)
          · exact hx12
          · exact mem_vecSupp.mpr (by linarith)
        have hcard : ({x0, i1, x1, i3} : Finset (Fin n)).card = (vecSupp w2).card := by
          rw [hs2.1, Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
              Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hw24 : w2 i4 = 0 := Classical.byContradiction fun h => hi4_n2 (mem_vecSupp.mpr h)
      have hw31 : w3 i1 = 0 := Classical.byContradiction fun h => by
        have hm : i1 ∈ vecSupp w3 := mem_vecSupp.mpr h
        rw [hw3_supp] at hm; simp [h01.symm, h12, h14] at hm
      have hw33 : w3 i3 = 0 := Classical.byContradiction fun h => by
        have hm : i3 ∈ vecSupp w3 := mem_vecSupp.mpr h
        rw [hw3_supp] at hm; simp [h03.symm, h23'.symm, h34] at hm
      have haU : ∀ x ∉ ({x0, i1, x1, i3, i4} : Finset (Fin n)), w2 x = 0 := fun x hx =>
        Classical.byContradiction fun h => hx (by
          have hm : x ∈ vecSupp w2 := mem_vecSupp.mpr h
          rw [hw2_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl | rfl <;> simp)
      have hbU : ∀ x ∉ ({x0, i1, x1, i3, i4} : Finset (Fin n)), w3 x = 0 := fun x hx =>
        Classical.byContradiction fun h => hx (by
          have hm : x ∈ vecSupp w3 := mem_vecSupp.mpr h
          rw [hw3_supp] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp)
      exact cond_density_G23_42_31_e2_opp hv1 hv_ne hd1 hnt hnot_s3 x0 i1 x1 i3 i4
        h01 h02 h03 h04 h12 h13 h14 h23' h24 h34
        ⟨h20, hw21, h21, hw23, hw24⟩ ⟨h3_eq.1, hw31, h3_eq.2.1, hw33, h3_eq.2.2⟩ haU hbU hd2 hd3
    · exact absurd h21 (mem_vecSupp.mp hx12)
    · -- w2 = (+1, +1) on I!
      exact hsame w2 hw2 hs2.1 hs2.2 rfl h23 hd2 h20 h21

set_option maxHeartbeats 600000 in
/-- **Master Conditional-Density Theorem on `G23` for Any Orthogonal Tier A Eigenvector Pair:**
Let `A` be a simple graph adjacency matrix, `v1 > 0`, `v2, v3` orthogonal Tier A eigenvectors
with distinct eigenvalues `μ2 ≠ μ3`, and `v` any non-twin eigenvector with eigenvalue `μv`
distinct from `μ2, μ3` orthogonal to `v1, v2, v3`. Then `2 * |H_v ∩ G23| < |G23|`. -/
theorem cond_density_G23_tierA_pair {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 v2 v3 v : Fin n → ℝ} {μ2 μ3 μv : ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (heig2 : ∀ i, ∑ j, A i j * v2 j = μ2 * v2 i)
    (heig3 : ∀ i, ∑ j, A i j * v3 j = μ3 * v3 i)
    (heigv : ∀ i, ∑ j, A i j * v j = μv * v i)
    (hμ23 : μ2 ≠ μ3) (hμv2 : μv ≠ μ2) (hμv3 : μv ≠ μ3)
    (hA2 : IsTierA v2) (hA3 : IsTierA v3)
    (h23 : dot v2 v3 = 0) (hd2 : dot v2 v = 0) (hd3 : dot v3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b ≠ 0)).card := by
  -- Helper when v2 is (4,2) and v3 is (4,2) or (3,1) (after scaling/negation)
  have hmain : ∀ (va vb : Fin n → ℝ) (μa μb : ℝ),
      (∀ i, ∑ j, A i j * va j = μa * va i) →
      (∀ i, ∑ j, A i j * vb j = μb * vb i) →
      μv ≠ μb → dot va vb = 0 → dot va v = 0 → dot vb v = 0 →
      (∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ va = c • w ∧ (vecSupp w).card = 4 ∧ (negSupp w).card = 2) →
      (∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ vb = c • w ∧
        (((vecSupp w).card = 4 ∧ (negSupp w).card = 2) ∨
         ((vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2)))) →
      2 * ((boolCubeOn (Fin n)).filter (fun b => dot va b ≠ 0 ∧ dot vb b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot va b ≠ 0 ∧ dot vb b ≠ 0)).card := by
    intro va vb μa μb hea heb hμvb hab hav hbv ⟨c2, w2, hc2, hw2, hva_eq, hs2_4, hq2_2⟩
      ⟨c3, w3, hc3, hw3, hvb_eq, hs3_raw⟩
    -- Normalize w3 if (3, 2) to (3, 1) via negation
    obtain ⟨c3', w3', hc3', hw3', hvb_eq', hs3'⟩ : ∃ (c3' : ℝ) (w3' : Fin n → ℝ), c3' ≠ 0 ∧ IsSignVec w3' ∧ vb = c3' • w3' ∧
        (((vecSupp w3').card = 4 ∧ (negSupp w3').card = 2) ∨
         ((vecSupp w3').card = 3 ∧ (negSupp w3').card = 1)) := by
      rcases hs3_raw with ⟨h4, h2⟩ | ⟨h3, h1 | h2⟩
      · exact ⟨c3, w3, hc3, hw3, hvb_eq, Or.inl ⟨h4, h2⟩⟩
      · exact ⟨c3, w3, hc3, hw3, hvb_eq, Or.inr ⟨h3, h1⟩⟩
      · have hn := neg_signVec hw3
        refine ⟨-c3, -w3, neg_ne_zero.mpr hc3, hn.1, ?_, Or.inr ⟨by rw [hn.2.1]; exact h3, by rw [hn.2.2, h3, h2]⟩⟩
        rw [hvb_eq]; ext x; simp
    rw [hva_eq, hvb_eq']
    apply cond_density_G23_scale hc2 hc3'
    have h23_w : dot w2 w3' = 0 := by
      rw [hva_eq, hvb_eq'] at hab
      have : dot (c2 • w2) (c3' • w3') = c2 * c3' * dot w2 w3' := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [this] at hab; exact (mul_eq_zero.mp hab).resolve_left (mul_ne_zero hc2 hc3')
    have hd2_w : dot w2 v = 0 := by
      rw [hva_eq] at hav
      have : dot (c2 • w2) v = c2 * dot w2 v := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [this] at hav; exact (mul_eq_zero.mp hav).resolve_left hc2
    have hd3_w : dot w3' v = 0 := by
      rw [hvb_eq'] at hbv
      have : dot (c3' • w3') v = c3' * dot w3' v := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [this] at hbv; exact (mul_eq_zero.mp hbv).resolve_left hc3'
    have heven := sign_orth_inter_even hw2 hw3' h23_w
    have hle4 : (vecSupp w2 ∩ vecSupp w3').card ≤ 4 :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
    rcases heven with ⟨k, hk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · -- e = 0: disjoint supports!
      have hdisj : Disjoint (vecSupp w2) (vecSupp w3') := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
      exact cond_density_G23_disjoint hv1 hv_ne hd1 hnt hw2 hw3' ⟨hs2_4, hq2_2⟩ hs3' hdisj hd2_w hd3_w
    · -- e = 2: overlap of size 2!
      have he2 : (vecSupp w2 ∩ vecSupp w3').card = 2 := by omega
      rcases hs3' with ⟨h4, h2⟩ | ⟨h3, h1⟩
      · exact cond_density_G23_42_42_e2 hv1 hv_ne hd1 hnt hw2 hw3' ⟨hs2_4, hq2_2⟩ ⟨h4, h2⟩ he2 h23_w hd2_w hd3_w
      · -- Since vb is support-3 Tier A, μb = 0, so μv ≠ 0, so v is not support-3 Tier A!
        have hμb0 : μb = 0 := tierA_supp3_eigenvalue_zero hA hc3' hw3' hvb_eq' (by ext i; exact heb i) h3 (Or.inl h1)
        have hnot_s3 : ¬ ∃ c : ℝ, ∃ w : Fin n → ℝ, c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
            (vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2) := by
          rintro ⟨cv, wv, hcv, hwv, hv_eq, hs3v, hqv⟩
          have hμv0 : μv = 0 := tierA_supp3_eigenvalue_zero hA hcv hwv hv_eq (by ext i; exact heigv i) hs3v hqv
          exact hμvb (by rw [hμv0, hμb0])
        exact cond_density_G23_42_31_e2 hv1 hv_ne hd1 hnt hnot_s3 hw2 hw3' ⟨hs2_4, hq2_2⟩ ⟨h3, h1⟩ he2 h23_w hd2_w hd3_w
    · -- e = 4: same 4-vertex support!
      have he4 : (vecSupp w2 ∩ vecSupp w3').card = 4 := by omega
      rcases hs3' with ⟨h4, h2⟩ | ⟨h3, _⟩
      · have hsub1 : vecSupp w2 ∩ vecSupp w3' = vecSupp w2 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub2 : vecSupp w2 ∩ vecSupp w3' = vecSupp w3' :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact cond_density_G23_e4 hv1 hv_ne hd1 hnt hw2 hw3' ⟨hs2_4, hq2_2⟩ ⟨h4, h2⟩
          (hsub1.symm.trans hsub2) h23_w hd2_w hd3_w
      · have := Finset.card_le_card (Finset.inter_subset_right : vecSupp w2 ∩ vecSupp w3' ⊆ vecSupp w3')
        omega
  -- By `tierA_supp3_eigenvalue_zero`, v2 and v3 cannot BOTH be support-3 Tier A (since μ2 ≠ μ3)!
  rcases hA2 with ⟨_, c2, w2, hc2, hw2, hv2_eq, hs2⟩
  rcases hA3 with ⟨_, c3, w3, hc3, hw3, hv3_eq, hs3⟩
  rcases hs2 with ⟨h3, hq2⟩ | ⟨h4, h2⟩
  · rcases hs3 with ⟨h3', hq3⟩ | ⟨h4, h2⟩
    · exfalso
      have hμ20 : μ2 = 0 := tierA_supp3_eigenvalue_zero hA hc2 hw2 hv2_eq (by ext i; exact heig2 i) h3 hq2
      have hμ30 : μ3 = 0 := tierA_supp3_eigenvalue_zero hA hc3 hw3 hv3_eq (by ext i; exact heig3 i) h3' hq3
      exact hμ23 (by rw [hμ20, hμ30])
    · exact cond_density_G23_swap (hmain v3 v2 μ3 μ2 heig3 heig2 hμv2
        (by unfold dot at h23 ⊢; simpa [mul_comm] using h23) hd3 hd2
        ⟨c3, w3, hc3, hw3, hv3_eq, h4, h2⟩ ⟨c2, w2, hc2, hw2, hv2_eq, Or.inr ⟨h3, hq2⟩⟩)
  · exact hmain v2 v3 μ2 μ3 heig2 heig3 hμv3 h23 hd2 hd3
      ⟨c2, w2, hc2, hw2, hv2_eq, h4, h2⟩
      ⟨c3, w3, hc3, hw3, hv3_eq, hs3.symm⟩

/-- **Unconditional Closure of Regime C, Family 1 (`(A, A, *, *)`):**
For any simple graph adjacency matrix `A`, positive eigenvector `v1 > 0`, and four pairwise
orthogonal non-twin eigenvectors `v2, v3, v4, v5` with pairwise distinct eigenvalues `μ2, μ3, μ4, μ5`
where `v2, v3` are Tier A, there exists a binary control vector `b ∈ {0, 1}^n` with
`dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0`. -/
theorem no_twin_family1_controllable {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 v2 v3 v4 v5 : Fin n → ℝ} {μ2 μ3 μ4 μ5 : ℝ}
    (hv1 : ∀ i, 0 < v1 i)
    (hv4_ne : v4 ≠ 0) (hv5_ne : v5 ≠ 0)
    (h14 : dot v4 v1 = 0) (h15 : dot v5 v1 = 0)
    (hnt4 : ¬ IsTwinVec v4) (hnt5 : ¬ IsTwinVec v5)
    (heig2 : ∀ i, ∑ j, A i j * v2 j = μ2 * v2 i)
    (heig3 : ∀ i, ∑ j, A i j * v3 j = μ3 * v3 i)
    (heig4 : ∀ i, ∑ j, A i j * v4 j = μ4 * v4 i)
    (heig5 : ∀ i, ∑ j, A i j * v5 j = μ5 * v5 i)
    (hμ23 : μ2 ≠ μ3) (hμ42 : μ4 ≠ μ2) (hμ43 : μ4 ≠ μ3) (hμ52 : μ5 ≠ μ2) (hμ53 : μ5 ≠ μ3)
    (hA2 : IsTierA v2) (hA3 : IsTierA v3)
    (h23 : dot v2 v3 = 0) (h24 : dot v2 v4 = 0) (h34 : dot v3 v4 = 0)
    (h25 : dot v2 v5 = 0) (h35 : dot v3 v5 = 0) :
    ∃ b ∈ boolCubeOn (Fin n),
      dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0 := by
  have hb4 := cond_density_G23_tierA_pair hA hv1 hv4_ne h14 hnt4 heig2 heig3 heig4 hμ23 hμ42 hμ43 hA2 hA3 h23 h24 h34
  have hb5 := cond_density_G23_tierA_pair hA hv1 hv5_ne h15 hnt5 heig2 heig3 heig5 hμ23 hμ52 hμ53 hA2 hA3 h23 h25 h35
  let G23 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b ≠ 0)
  let B4 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b = 0)
  let B5 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v5 b = 0)
  have hlt : (B4 ∪ B5).card < G23.card := by
    have h1 := Finset.card_union_le B4 B5
    dsimp only [G23, B4, B5] at h1 ⊢
    omega
  have hsub : B4 ∪ B5 ⊆ G23 := by
    intro b hb
    simp only [B4, B5, G23, Finset.mem_union, Finset.mem_filter] at hb ⊢
    rcases hb with ⟨h, h2, h3, _⟩ | ⟨h, h2, h3, _⟩ <;> exact ⟨h, h2, h3⟩
  have hne : (G23 \ (B4 ∪ B5)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hge : G23.card ≤ (B4 ∪ B5).card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨b, hb⟩ := hne
  rw [Finset.mem_sdiff] at hb
  have hbG := Finset.mem_filter.mp hb.1
  refine ⟨b, hbG.1, hbG.2.1, hbG.2.2, ?_, ?_⟩
  · intro h4; exact hb.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbG.1, hbG.2.1, hbG.2.2, h4⟩))
  · intro h5; exact hb.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbG.1, hbG.2.1, hbG.2.2, h5⟩))

end AguilarBinaryControllability
