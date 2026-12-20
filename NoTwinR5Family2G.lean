/-
  Aguilar/NoTwinR5Family2G.lean

  Completes Regime C Family 2 (all 9 tuples `(X, D, D, D)` for `X ∈ {A, B, C}`):
    1. `cond_density_s123_eq_a_lt_one_third`: closes `s' ∈ {1, 2, 3}` when `a = v|_{S2}`
       is equal-magnitude with `|c_a| ≠ |c_u|` via the kernel-verified `eqTable` (112 configs).
    2. `cond_density_s0_uneq_lt_one_third`: closes `s' = 0` (`supp(v) ⊆ S2`) for unequal-magnitude `v`.
    3. `cond_density_tierD_lt_one_third`: universal `< 1/3` conditional density bound for ANY
       `v2 ∈ {Tier A, B, C}` and ANY Tier D vector `v` orthogonal to `v2`.
    4. `no_twin_family2_controllable`: unconditionally closes all 9 Family 2 tuples!
-/
import Aguilar.NoTwinR5Family2F
import Aguilar.NoTwinR5Family2D

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Equal-Magnitude `a` (`|c_a| ≠ |c_u|`) for `s' ∈ {1, 2, 3}` -/

private lemma eqTable_lookup (s q npp npm nmp nmm : ℕ)
    (hp : (s, q) ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    (h1 : npp ≤ 4) (h2 : npm ≤ 4) (h3 : nmp ≤ 4) (h4 : nmm ≤ 4)
    (hv : eqValid s q npp npm nmp nmm = true) :
    ∃ e ∈ eqTable, e.s = s ∧ e.q = q ∧ e.npp = npp ∧ e.npm = npm ∧ e.nmp = nmp ∧ e.nmm = nmm ∧
      checkEQRowBounds e.row = true ∧ e.row = eqRowCompute e := by
  have hall := eqTable_exhaustive_bool
  rw [List.all_eq_true] at hall
  have h0 := hall (s, q) hp
  rw [List.all_eq_true] at h0; have h01 := h0 npp (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h01; have h02 := h01 npm (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h02; have h03 := h02 nmp (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h03; have h04 := h03 nmm (List.mem_range.mpr (by omega))
  simp only [hv, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h04
  obtain ⟨e, he_mem, ⟨⟨⟨⟨⟨hs, hq⟩, hnpp⟩, hnpm⟩, hnmp⟩, hnmm⟩⟩ := h04
  have hbd := List.all_eq_true.mp eqTable_bounds e he_mem
  have hrow := beq_iff_eq.mp (List.all_eq_true.mp eqTable_rows_valid e he_mem)
  exact ⟨e, he_mem, hs, hq, hnpp, hnpm, hnmp, hnmm, hbd, hrow⟩

set_option maxHeartbeats 1200000 in
theorem cond_density_s123_eq_a_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (c2 : ℝ) (w2 : Fin n → ℝ) (hc2 : c2 ≠ 0) (hw2 : IsSignVec w2) (hv2_eq : v2 = c2 • w2)
    (hdv : dot v2 v = 0)
    (c_a : ℝ) (hca : c_a ≠ 0)
    (ha_eq : ∀ x ∈ vecSupp w2, v x = 0 ∨ v x = c_a ∨ v x = -c_a)
    (ha_ne : ∃ x ∈ vecSupp w2, v x ≠ 0)
    (c_u : ℝ) (wu : Fin n → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x => if x ∈ vecSupp w2 then 0 else v x) = c_u • wu)
    (hs123 : (vecSupp wu).card = 1 ∨ (vecSupp wu).card = 2 ∨ (vecSupp wu).card = 3)
    (hca_ne_cu : c_a ≠ c_u ∧ c_a + c_u ≠ 0)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ))) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  let S2 := vecSupp w2
  let s := S2.card
  let q := (negSupp w2).card
  have hdot_smul : ∀ b : Fin n → ℝ, dot v2 b = c2 * dot w2 b := by
    intro b; rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring
  have hv2_iff : ∀ b : Fin n → ℝ, dot v2 b ≠ 0 ↔ dot w2 b ≠ 0 := by
    intro b; rw [hdot_smul]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hc2 h⟩
  have hfilt_v2 : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card := by
    congr 1; apply Finset.filter_congr; intro b _; rw [hv2_iff]
  have hfilt_G2 : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    congr 1; apply Finset.filter_congr; intro b _; rw [hv2_iff]
  rw [hfilt_v2, hfilt_G2]
  have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) → (dot w2 b1 ≠ 0 ↔ dot w2 b2 ≠ 0) := by
    intro b1 b2 heq
    have hsum : dot w2 b1 = dot w2 b2 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ S2
      · rw [heq x hx]
      · have h0 : w2 x = 0 := Classical.byContradiction fun hne => hx (mem_vecSupp.mpr hne)
        simp [h0]
    rw [hsum]
  have hfub := fubini_equal_mag_compl_eq S2 (fun b => dot w2 b ≠ 0) hP_dep v c_u wu hcu hwu hu_eq
  -- Define integer labels wZ, aZ on S2
  let wZ : Fin n → ℤ := fun x => if w2 x = 1 then 1 else if w2 x = -1 then -1 else 0
  let aZ : Fin n → ℤ := fun x => if v x = c_a then 1 else if v x = -c_a then -1 else 0
  have hwZ_S2 : ∀ x ∈ S2, wZ x = 1 ∨ wZ x = -1 := by
    intro x hx; have hne : w2 x ≠ 0 := mem_vecSupp.mp hx
    rcases hw2 x with hm1 | h0 | h1
    · right; simp [wZ, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
    · exact absurd h0 hne
    · left; simp [wZ, h1]
  have haZ_S2 : ∀ x ∈ S2, aZ x = 1 ∨ aZ x = 0 ∨ aZ x = -1 := by
    intro x hx
    rcases ha_eq x hx with h0 | h1 | hm1
    · right; left; simp [aZ, h0, hca.symm, neg_ne_zero.mpr hca |>.symm]
    · left; simp [aZ, h1]
    · right; right; simp [aZ, hm1, show -c_a ≠ c_a by intro h; exact hca (by linarith)]
  have hw_cast : ∀ x ∈ S2, (wZ x : ℝ) = w2 x := by
    intro x hx; have hne : w2 x ≠ 0 := mem_vecSupp.mp hx
    rcases hw2 x with hm1 | h0 | h1
    · simp [wZ, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
    · exact absurd h0 hne
    · simp [wZ, h1]
  have ha_cast : ∀ x ∈ S2, (aZ x : ℝ) * c_a = v x := by
    intro x hx
    rcases ha_eq x hx with h0 | h1 | hm1
    · simp [aZ, h0, hca.symm, neg_ne_zero.mpr hca |>.symm]
    · simp [aZ, h1]
    · simp [aZ, hm1, show -c_a ≠ c_a by intro h; exact hca (by linarith)]
  let npp := (S2.filter (fun x => wZ x = 1 ∧ aZ x = 1)).card
  let npm := (S2.filter (fun x => wZ x = 1 ∧ aZ x = -1)).card
  let np0 := (S2.filter (fun x => wZ x = 1 ∧ aZ x = 0)).card
  let nmp := (S2.filter (fun x => wZ x = -1 ∧ aZ x = 1)).card
  let nmm := (S2.filter (fun x => wZ x = -1 ∧ aZ x = -1)).card
  let nm0 := (S2.filter (fun x => wZ x = -1 ∧ aZ x = 0)).card
  have hQ_card : nmp + nmm + nm0 = q := by
    have hq_eq : negSupp w2 = S2.filter (fun x => wZ x = -1) := by
      ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, S2, mem_vecSupp]
      constructor
      · intro h; exact ⟨by rw [h]; norm_num, by simp [wZ, h, show (-1 : ℝ) ≠ 1 by norm_num]⟩
      · rintro ⟨hx, hw⟩; have := hw_cast x (mem_vecSupp.mpr hx); rw [hw] at this; norm_num at this; exact this.symm
    have hpart : S2.filter (fun x => wZ x = -1) =
        S2.filter (fun x => wZ x = -1 ∧ aZ x = 1) ∪
        S2.filter (fun x => wZ x = -1 ∧ aZ x = -1) ∪
        S2.filter (fun x => wZ x = -1 ∧ aZ x = 0) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hw⟩; rcases haZ_S2 x hx with ha | ha | ha
        · exact Or.inl (Or.inl ⟨hx, hw, ha⟩)
        · exact Or.inr ⟨hx, hw, ha⟩
        · exact Or.inl (Or.inr ⟨hx, hw, ha⟩)
      · rintro ((⟨hx, hw, _⟩ | ⟨hx, hw, _⟩) | ⟨hx, hw, _⟩) <;> exact ⟨hx, hw⟩
    have hd1 : Disjoint (S2.filter (fun x => wZ x = -1 ∧ aZ x = 1)) (S2.filter (fun x => wZ x = -1 ∧ aZ x = -1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (S2.filter (fun x => wZ x = -1 ∧ aZ x = 1) ∪ S2.filter (fun x => wZ x = -1 ∧ aZ x = -1))
        (S2.filter (fun x => wZ x = -1 ∧ aZ x = 0)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ <;> omega
    change _ = (negSupp w2).card
    rw [hq_eq, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hP_card : npp + npm + np0 = s - q := by
    have hS2_split : S2 = S2.filter (fun x => wZ x = 1) ∪ S2.filter (fun x => wZ x = -1) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; rcases hwZ_S2 x hx with h1 | hm1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, hm1⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj_pm : Disjoint (S2.filter (fun x => wZ x = 1)) (S2.filter (fun x => wZ x = -1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hq_eq : negSupp w2 = S2.filter (fun x => wZ x = -1) := by
      ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, S2, mem_vecSupp]
      constructor
      · intro h; exact ⟨by rw [h]; norm_num, by simp [wZ, h, show (-1 : ℝ) ≠ 1 by norm_num]⟩
      · rintro ⟨hx, hw⟩; have := hw_cast x (mem_vecSupp.mpr hx); rw [hw] at this; norm_num at this; exact this.symm
    have hpos_card : (S2.filter (fun x => wZ x = 1)).card = s - q := by
      have hs_eq : s = (S2.filter (fun x => wZ x = 1)).card + (S2.filter (fun x => wZ x = -1)).card := by
        change S2.card = _; conv_lhs => rw [hS2_split]; rw [Finset.card_union_of_disjoint hdisj_pm]
      have hq_c : q = (S2.filter (fun x => wZ x = -1)).card := by change (negSupp w2).card = _; rw [hq_eq]
      omega
    have hpart : S2.filter (fun x => wZ x = 1) =
        S2.filter (fun x => wZ x = 1 ∧ aZ x = 1) ∪
        S2.filter (fun x => wZ x = 1 ∧ aZ x = -1) ∪
        S2.filter (fun x => wZ x = 1 ∧ aZ x = 0) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hw⟩; rcases haZ_S2 x hx with ha | ha | ha
        · exact Or.inl (Or.inl ⟨hx, hw, ha⟩)
        · exact Or.inr ⟨hx, hw, ha⟩
        · exact Or.inl (Or.inr ⟨hx, hw, ha⟩)
      · rintro ((⟨hx, hw, _⟩ | ⟨hx, hw, _⟩) | ⟨hx, hw, _⟩) <;> exact ⟨hx, hw⟩
    have hd1 : Disjoint (S2.filter (fun x => wZ x = 1 ∧ aZ x = 1)) (S2.filter (fun x => wZ x = 1 ∧ aZ x = -1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (S2.filter (fun x => wZ x = 1 ∧ aZ x = 1) ∪ S2.filter (fun x => wZ x = 1 ∧ aZ x = -1))
        (S2.filter (fun x => wZ x = 1 ∧ aZ x = 0)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, _, ha⟩ | ⟨_, _, ha⟩ <;> omega
    rw [← hpos_card, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hge1_buckets : npp + npm + nmp + nmm ≥ 1 := by
    obtain ⟨x, hxS, hvx⟩ := ha_ne
    have hax : aZ x = 1 ∨ aZ x = -1 := by
      rcases haZ_S2 x hxS with h1 | h0 | hm1
      · exact Or.inl h1
      · exfalso; have := ha_cast x hxS; rw [h0] at this; simp at this; exact hvx this.symm
      · exact Or.inr hm1
    rcases hwZ_S2 x hxS with hw1 | hwm1 <;> rcases hax with ha1 | ham1
    · have : 0 < npp := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hw1, ha1⟩⟩; omega
    · have : 0 < npm := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hw1, ham1⟩⟩; omega
    · have : 0 < nmp := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hwm1, ha1⟩⟩; omega
    · have : 0 < nmm := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hwm1, ham1⟩⟩; omega
  have horth_int : ((npp : ℤ) - npm) - ((nmp : ℤ) - nmm) = 0 := by
    have hdw : dot w2 v = 0 := by
      have := hdot_smul v; rw [hdv] at this; exact (mul_eq_zero.mp this.symm).resolve_left hc2
    have hsum : dot w2 v = (((npp : ℤ) - npm - (nmp - nmm) : ℤ) : ℝ) * c_a := by
      unfold dot
      rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by
        have h0 : w2 x = 0 := Classical.byContradiction fun hne => hx (mem_vecSupp.mpr hne)
        simp [h0])]
      have hterm : ∑ x ∈ S2, w2 x * v x = (∑ x ∈ S2, ((wZ x * aZ x : ℤ) : ℝ)) * c_a := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x hx
        rw [← hw_cast x hx, ← ha_cast x hx]; push_cast; ring
      rw [hterm]; congr 1
      have hsplit : ∑ x ∈ S2, (wZ x * aZ x : ℤ) = (npp : ℤ) - npm - (nmp - nmm) := by
        have hsum_ite : ∑ x ∈ S2, (wZ x * aZ x : ℤ) =
            ∑ x ∈ S2, ((if wZ x = 1 ∧ aZ x = 1 then (1 : ℤ) else 0) +
                       (if wZ x = 1 ∧ aZ x = -1 then (-1 : ℤ) else 0) +
                       (if wZ x = -1 ∧ aZ x = 1 then (-1 : ℤ) else 0) +
                       (if wZ x = -1 ∧ aZ x = -1 then (1 : ℤ) else 0)) := by
          apply Finset.sum_congr rfl; intro x hx
          rcases hwZ_S2 x hx with hw | hw <;> rcases haZ_S2 x hx with ha | ha | ha <;> simp [hw, ha]
        rw [hsum_ite, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, mul_zero, add_zero]
        change (npp : ℤ) * 1 + (npm : ℤ) * (-1) + (nmp : ℤ) * (-1) + (nmm : ℤ) * 1 = _
        ring
      exact_mod_cast hsplit
    rw [hsum] at hdw
    have h0 := (mul_eq_zero.mp hdw).resolve_right hca
    have h0z : ((npp : ℤ) - npm - (nmp - nmm) : ℤ) = 0 := Int.cast_inj.mp (by simpa using h0)
    omega
  have hp' : (s, q) ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := hp
  have hs_le4 : s ≤ 8 ∧ s - q ≤ 4 ∧ q ≤ 4 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp'
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                   ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hle4 : npp ≤ 4 ∧ npm ≤ 4 ∧ np0 ≤ 4 ∧ nmp ≤ 4 ∧ nmm ≤ 4 ∧ nm0 ≤ 4 := by omega
  have hvalid : eqValid s q npp npm nmp nmm = true := by
    unfold eqValid
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  obtain ⟨e, he_mem, hes, heq, henpp, henpm, henmp, henmm, he_bounds, he_row⟩ :=
    eqTable_lookup s q npp npm nmp nmm hp hle4.1 hle4.2.1 hle4.2.2.2.1 hle4.2.2.2.2.1 hvalid
  let a : Fin n → ℝ := fun x => if x ∈ S2 then v x else 0
  let cS2 (t : ℝ) : ℕ :=
    ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
      (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
      (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = t)).card
  have hc_proj : ∀ t : ℝ,
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card =
      2 ^ (n - s) * cS2 t := by
    intro t
    have hdep : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) →
        ((dot w2 b1 ≠ 0 ∧ dot a b1 = t) ↔ (dot w2 b2 ≠ 0 ∧ dot a b2 = t)) := by
      intro b1 b2 heq
      have h1 := hP_dep b1 b2 heq
      have h2 : dot a b1 = dot a b2 := by
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ S2
        · dsimp [a]; rw [if_pos hx, heq x hx]
        · dsimp [a]; rw [if_neg hx]; simp
      rw [h1, h2]
    have hproj := filter_boolCubeOn_proj_card S2 (fun b => dot w2 b ≠ 0 ∧ dot a b = t) hdep
    rw [show ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card =
        2 ^ (n - s) * ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) ≠ 0 ∧
          dot a (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) = t)).card from by
      convert hproj using 2; · ext x; simp
      · congr 1; ext x; simp]
    congr 1; apply congr_arg Finset.card; apply Finset.filter_congr; intro bS _
    have hw_eq : dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
    have ha_eq' : dot a (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [a, hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [a, x.2]
    rw [hw_eq, ha_eq']
  have hcS2_eq : ∀ k : ℤ, cS2 ((k : ℝ) * c_a) = rowAt e.row k := by
    intro k
    have hpred : cS2 ((k : ℝ) * c_a) = count6Pred npp npm np0 nmp nmm nm0 0 0 (fun w a => w ≠ 0 ∧ a = k) := by
      rw [← six_bucket_subset_card S2 wZ aZ hwZ_S2 haZ_S2 0 0 (fun w a => w ≠ 0 ∧ a = k)]
      apply congr_arg Finset.card; ext bS; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hbS, hwnz, hasum⟩
        refine ⟨hbS, ?_, ?_⟩
        · have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ S2}, wZ x.1 * (if bS x = 1 then 1 else 0) : ℤ) : ℝ) := by
            rw [zero_add]; push_cast; apply Finset.sum_congr rfl; intro x _
            rw [← hw_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
          intro h0; apply hwnz; rw [hw_sum, h0]; simp
        · have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ S2}, aZ x.1 * (if bS x = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            rw [zero_add]; push_cast; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
            rw [← ha_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
          rw [ha_sum] at hasum
          exact Int.cast_inj.mp (mul_right_cancel₀ hca hasum)
      · rintro ⟨hbS, hwnz, hasum⟩
        refine ⟨hbS, ?_, ?_⟩
        · have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ S2}, wZ x.1 * (if bS x = 1 then 1 else 0) : ℤ) : ℝ) := by
            rw [zero_add]; push_cast; apply Finset.sum_congr rfl; intro x _
            rw [← hw_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
          rw [hw_sum]; exact Int.cast_ne_zero.mpr hwnz
        · have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ S2}, aZ x.1 * (if bS x = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            rw [zero_add]; push_cast; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
            rw [← ha_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
          rw [ha_sum, hasum]
    rw [hpred, ← count6L_eq_pred]
    by_cases hkr : -8 ≤ k ∧ k ≤ 8
    · unfold eqRowCompute at he_row; rw [rowAt_of_eq_map e.row _ he_row k hkr]
      have hnp0 : (e.s - e.q) - e.npp - e.npm = np0 := by rw [hes, heq, henpp, henpm]; omega
      have hnm0 : e.q - e.nmp - e.nmm = nm0 := by rw [heq, henmp, henmm]; omega
      rw [hnp0, hnm0, henpp, henpm, henmp, henmm]
      rw [count6Fast_eq_count6L npp npm np0 nmp nmm nm0 0 0 0 (k + 8).toNat
            hle4.1 hle4.2.1 hle4.2.2.1 hle4.2.2.2.1 hle4.2.2.2.2.1 hle4.2.2.2.2.2]
      have hk_eq : (((k + 8).toNat : ℤ) - 8) = k := by omega
      rw [hk_eq]; simp
    · unfold rowAt; rw [if_neg hkr, count6L_eq_pred]
      unfold count6Pred
      apply Finset.sum_eq_zero; intro kpp hkpp
      apply Finset.sum_eq_zero; intro kpm hkpm
      apply Finset.sum_eq_zero; intro kp0 _
      apply Finset.sum_eq_zero; intro kmp hkmp
      apply Finset.sum_eq_zero; intro kmm hkmm
      apply Finset.sum_eq_zero; intro km0 _
      have h1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkpp)
      have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkpm)
      have h3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmp)
      have h4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkmm)
      have hne : (0 : ℤ) + (kpp : ℤ) - kpm + kmp - kmm ≠ k := by omega
      rw [if_neg (fun h => hne h.2)]
  have hcS2_nonint : ∀ t : ℝ, (∀ k : ℤ, t ≠ (k : ℝ) * c_a) → cS2 t = 0 := by
    intro t hnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro bS hbS ⟨_, hsum⟩
    refine hnt (∑ x : {x : Fin n // x ∈ S2}, aZ x.1 * (if bS x = 1 then 1 else 0)) ?_
    rw [← hsum]; push_cast; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
    rw [← ha_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
  have hG2_eq : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card = 2 ^ (n - s) * e.row.sum := by
    have hprojG := filter_boolCubeOn_proj_card S2 (fun b => dot w2 b ≠ 0) hP_dep
    rw [show ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
        2 ^ (n - s) * ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) ≠ 0)).card from by
      convert hprojG using 2; · ext x; simp
      · congr 1; ext x; simp]
    congr 1
    have hGS2 : ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
        dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) ≠ 0)).card =
        ∑ kp ∈ Finset.range 17, cS2 ((((kp : ℤ) - 8 : ℤ) : ℝ) * c_a) := by
      have hpart_eq : ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) ≠ 0)) =
          ((Finset.range 17).biUnion (fun kp =>
            (boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
              (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
              (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = ((((kp : ℤ) - 8 : ℤ) : ℝ) * c_a)))) := by
        ext bS; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        have hw_eq : dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
            ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x := by
          unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [hx])]
          rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
        rw [hw_eq]
        constructor
        · rintro ⟨hbS, hwnz⟩
          let k : ℤ := ∑ x : {x : Fin n // x ∈ S2}, aZ x.1 * (if bS x = 1 then 1 else 0)
          have hk_eq : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a := by
            dsimp only [k]; push_cast; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _
            rw [← ha_cast x.1 x.2]; rcases mem_boolCubeOn.mp hbS x with hb | hb <;> simp [hb]
          have hk_bd : -8 ≤ k ∧ k ≤ 8 := by
            have hsum_abs : |k| ≤ (S2.card : ℤ) := by
              calc |∑ x : {x : Fin n // x ∈ S2}, aZ x.1 * (if bS x = 1 then 1 else 0)|
                  ≤ ∑ x : {x : Fin n // x ∈ S2}, |aZ x.1 * (if bS x = 1 then 1 else 0)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _x : {x : Fin n // x ∈ S2}, (1 : ℤ) := by
                    apply Finset.sum_le_sum; intro x _
                    rcases haZ_S2 x.1 x.2 with ha | ha | ha <;> split_ifs <;> simp [ha]
                _ = (S2.card : ℤ) := by simp
            have := abs_le.mp hsum_abs; omega
          refine ⟨(k + 8).toNat, by omega, hbS, hwnz, ?_⟩
          rw [hk_eq]; congr 1; exact_mod_cast (show k = ((k + 8).toNat : ℤ) - 8 by omega)
        · rintro ⟨kp, _, hbS, hwnz, _⟩; exact ⟨hbS, hwnz⟩
      rw [hpart_eq, Finset.card_biUnion]
      · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x ha hb
        simp only [Finset.mem_filter] at ha hb
        have heq : ((((a : ℤ) - 8 : ℤ) : ℝ) * c_a) = ((((b : ℤ) - 8 : ℤ) : ℝ) * c_a) := ha.2.2.symm.trans hb.2.2
        have heq2 : (((a : ℤ) - 8 : ℤ) : ℝ) = (((b : ℤ) - 8 : ℤ) : ℝ) := mul_right_cancel₀ hca heq
        have heq3 : (a : ℤ) - 8 = (b : ℤ) - 8 := Int.cast_inj.mp heq2
        exact hab (by omega)
    rw [hGS2]
    have hrow_sum : e.row.sum = ∑ kp ∈ Finset.range 17, rowAt e.row ((kp : ℤ) - 8) := by
      have hlen : e.row.length = 17 := by rw [he_row]; simp [eqRowCompute]
      trans (∑ kp ∈ Finset.range 17, e.row.getD kp 0)
      · rw [← hlen]; clear hlen he_row he_bounds
        induction e.row with
        | nil => simp
        | cons x xs ih =>
          simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
            List.getD_cons_succ, ih, add_comm]
      · apply Finset.sum_congr rfl; intro kp hkp
        have hlt := Finset.mem_range.mp hkp
        unfold rowAt; rw [if_pos (by omega)]; congr 1; omega
    rw [hrow_sum]; apply Finset.sum_congr rfl; intro kp _
    exact hcS2_eq ((kp : ℤ) - 8)
  have hqu_le : (negSupp wu).card ≤ (vecSupp wu).card := by
    apply Finset.card_le_card; intro x hx
    rw [negSupp, Finset.mem_filter] at hx; rw [mem_vecSupp, hx.2]; norm_num
  have hbd := eq_fubini_bound_from_row e.row he_bounds c_a c_u hca hcu ⟨hca_ne_cu.1.symm, fun h => hca_ne_cu.2 (by linarith)⟩ cS2 hcS2_eq hcS2_nonint
    (vecSupp wu).card (negSupp wu).card hs123 hqu_le
  have hsum_eq' : (∑ j ∈ Finset.range ((vecSupp wu).card + 1),
      (vecSupp wu).card.choose j *
        ((boolCubeOn (Fin n)).filter (fun b =>
          dot w2 b ≠ 0 ∧ dot a b = (((negSupp wu).card : ℝ) - (j : ℝ)) * c_u)).card) =
      2 ^ (n - s) * (∑ j ∈ Finset.range ((vecSupp wu).card + 1),
        (vecSupp wu).card.choose j * cS2 ((((negSupp wu).card : ℝ) - (j : ℝ)) * c_u)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [hc_proj]; ring
  have hfub' : 2 ^ (vecSupp wu).card * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
      ∑ j ∈ Finset.range ((vecSupp wu).card + 1),
        (vecSupp wu).card.choose j *
          ((boolCubeOn (Fin n)).filter (fun b =>
            dot w2 b ≠ 0 ∧ dot a b = (((negSupp wu).card : ℝ) - (j : ℝ)) * c_u)).card := by
    have hfub0 : 2 ^ (vecSupp wu).card * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
        ∑ j ∈ Finset.range ((vecSupp wu).card + 1),
          (vecSupp wu).card.choose j *
            ((boolCubeOn (Fin n)).filter (fun b =>
              dot w2 b ≠ 0 ∧ dot a b = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card := by
      convert hfub using 2; · congr 1; ext x; simp
      · congr 2; ext x; simp [a]
    rw [hfub0]; apply Finset.sum_congr rfl; intro j _; congr 1
    apply congr_arg Finset.card; apply Finset.filter_congr; intro b _
    have hring : -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))) = (((negSupp wu).card : ℝ) - (j : ℝ)) * c_u := by ring
    rw [hring]
  rw [hG2_eq]
  have hpow_pos : 0 < 2 ^ (vecSupp wu).card := Nat.pos_of_ne_zero (by positivity)
  have hpow2_pos : 0 < 2 ^ (n - s) := Nat.pos_of_ne_zero (by positivity)
  nlinarith [hfub', hsum_eq', hbd]

/-! ### 2. `s' = 0` (`supp(v) ⊆ S2`) Unequal-Magnitude Conditional Density `< 1/3` -/

/-- Pure finite pigeonhole certificate for monochromatic complement `S2 \ D` when `(s, d) ≠ (6, 5)`. -/
private def badMonoCount (pD qD m : ℕ) : ℕ :=
  (List.range (pD + 1)).foldl (fun acc kp =>
    acc + (List.range (qD + 1)).foldl (fun acc2 kq =>
      acc2 + if kp + kq ≥ 2 && !((kq ≤ kp) && (kp - kq ≤ m)) then
        pD.choose kp * qD.choose kq else 0) 0) 0

private lemma mono_pigeonhole_cert :
    ∀ p ∈ ([(6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ d ∈ ([3, 4, 5] : List ℕ),
      (p.1 = 6 ∧ d = 5) ∨
      ∀ pD ∈ List.range (d + 1),
        let qD := d - pD
        let m := p.1 - d
        let need := if p.1 = 8 then 2 else 1
        ¬ ((pD = p.1 - p.2 ∧ qD + m = p.2) ∨ (pD = p.2 ∧ qD + m = p.1 - p.2)) ∨
        badMonoCount pD qD m + need ≤ 2 ^ (d - 2) - 1 := by
  decide

/-- For 5 nonzero reals `a, b, c, d, e` with `|a| ≠ |b|`, if all 8 subsets of `{c, d, e}` have
    negated sum in `{0, a, b, a+b}`, then up to swapping `a, b`, `c = d = e = -b` (or `-a`)!
    In particular, there exists `y ∈ {0, 1}` (indexing `a, b`) such that for ALL three
    `z ∈ {c, d, e}`, either `y_val + z = 0` or (even simpler) `∀ z ∈ {c, d, e}, a + z = 0 ∨ b + z = 0`
    is replaced by: `∃ u ∈ ({a, b} : Finset ℝ), u + c = 0 ∧ u + d = 0 ∧ u + e = 0`! -/
private lemma tight5_exists_common_neg (a b c d e : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hne : a ≠ b) (hsum : a + b ≠ 0)
    (h1 : -c = 0 ∨ -c = a ∨ -c = b ∨ -c = a + b)
    (h2 : -d = 0 ∨ -d = a ∨ -d = b ∨ -d = a + b)
    (h3 : -e = 0 ∨ -e = a ∨ -e = b ∨ -e = a + b)
    (h12 : -(c + d) = 0 ∨ -(c + d) = a ∨ -(c + d) = b ∨ -(c + d) = a + b)
    (h13 : -(c + e) = 0 ∨ -(c + e) = a ∨ -(c + e) = b ∨ -(c + e) = a + b)
    (h23 : -(d + e) = 0 ∨ -(d + e) = a ∨ -(d + e) = b ∨ -(d + e) = a + b)
    (h123 : -(c + d + e) = 0 ∨ -(c + d + e) = a ∨ -(c + d + e) = b ∨ -(c + d + e) = a + b) :
    ∃ (y x : Fin 5), y ≠ x ∧ ∀ k : Fin 5, k ≠ y → k ≠ x → ![a, b, c, d, e] y + ![a, b, c, d, e] k = 0 := by
  have hval : ∀ x : ℝ, x ≠ 0 → (-x = 0 ∨ -x = a ∨ -x = b ∨ -x = a + b) →
      x = -a ∨ x = -b ∨ x = -(a + b) := by
    intro x hx h
    rcases h with h | h | h | h
    · exact absurd (by linarith) hx
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hc' := hval c hc h1
  have hd' := hval d hd h2
  have he' := hval e he h3
  have hpair_bad : ∀ (x y : ℝ), (-(x + y) = 0 ∨ -(x + y) = a ∨ -(x + y) = b ∨ -(x + y) = a + b) →
      x = -(a + b) → y = -(a + b) → (b = -2 * a ∨ a = -2 * b) := by
    intro x y hxy hx hy; subst hx; subst hy
    rcases hxy with h | h | h | h
    · exact absurd (by linarith) hsum
    · right; linarith
    · left; linarith
    · exact absurd (by linarith) hsum
  have hcheck : ∀ (y x : Fin 5), y ≠ x →
      (∀ k : Fin 5, k ≠ y → k ≠ x → ![a, b, c, d, e] y + ![a, b, c, d, e] k = 0) →
      ∃ (y' x' : Fin 5), y' ≠ x' ∧ ∀ k : Fin 5, k ≠ y' → k ≠ x' → ![a, b, c, d, e] y' + ![a, b, c, d, e] k = 0 :=
    fun y x hyx hk => ⟨y, x, hyx, hk⟩
  -- Only 27 cases; each either yields one of the 8 valid (y, x) pairs or is killed by h12/h13/h23/h123!
  rcases hc' with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl
  · -- (-a, -a, -a): y=0, x=1
    exact ⟨0, 1, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; ring)⟩
  · -- (-a, -a, -b)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -a, -(a+b))
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h13 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -b, -a)
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -b, -b)
    exfalso; rcases h23 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -b, -(a+b))
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h23 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -(a+b), -a)
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h12 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -(a+b), -b)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h23 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-a, -(a+b), -(a+b)): b = -2a -> y=2, x=1
    have hba : b = -2 * a := by
      rcases hpair_bad _ _ h23 rfl rfl with h | h
      · exact h
      · exfalso; rcases h12 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
    exact ⟨2, 1, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-b, -a, -a)
    exfalso; rcases h23 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -a, -b)
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -a, -(a+b))
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h23 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -b, -a)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h123 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -b, -b): y=1, x=0
    exact ⟨1, 0, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; ring)⟩
  · -- (-b, -b, -(a+b))
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h13 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -(a+b), -a)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h23 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -(a+b), -b)
    exfalso; rcases h13 with h1' | h1' | h1' | h1' <;> rcases h12 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-b, -(a+b), -(a+b)): a = -2b -> y=2, x=0
    have hab : a = -2 * b := by
      rcases hpair_bad _ _ h23 rfl rfl with h | h
      · exfalso; rcases h12 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
      · exact h
    exact ⟨2, 0, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-(a+b), -a, -a)
    exfalso; rcases h23 with h1' | h1' | h1' | h1' <;> rcases h12 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-(a+b), -a, -b)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h13 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-(a+b), -a, -(a+b)): b = -2a -> y=3, x=1
    have hba : b = -2 * a := by
      rcases hpair_bad _ _ h13 rfl rfl with h | h
      · exact h
      · exfalso; rcases h12 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
    exact ⟨3, 1, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-(a+b), -b, -a)
    exfalso; rcases h12 with h1' | h1' | h1' | h1' <;> rcases h13 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-(a+b), -b, -b)
    exfalso; rcases h23 with h1' | h1' | h1' | h1' <;> rcases h12 with h2' | h2' | h2' | h2' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
  · -- (-(a+b), -b, -(a+b)): a = -2b -> y=3, x=0
    have hab : a = -2 * b := by
      rcases hpair_bad _ _ h13 rfl rfl with h | h
      · exfalso; rcases h12 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
      · exact h
    exact ⟨3, 0, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-(a+b), -(a+b), -a): b = -2a -> y=4, x=1
    have hba : b = -2 * a := by
      rcases hpair_bad _ _ h12 rfl rfl with h | h
      · exact h
      · exfalso; rcases h13 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
    exact ⟨4, 1, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-(a+b), -(a+b), -b): a = -2b -> y=4, x=0
    have hab : a = -2 * b := by
      rcases hpair_bad _ _ h12 rfl rfl with h | h
      · exfalso; rcases h13 with h1' | h1' | h1' | h1' <;>
          first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)
      · exact h
    exact ⟨4, 0, by decide, fun k h1' h2' => by fin_cases k <;> first | exact absurd rfl h1' | exact absurd rfl h2' | (dsimp; linarith)⟩
  · -- (-(a+b), -(a+b), -(a+b)): impossible by h123!
    exfalso; rcases hpair_bad _ _ h12 rfl rfl with hba | hab <;>
      rcases h123 with h' | h' | h' | h' <;>
      first | exact ha (by linarith) | exact hb (by linarith) | exact hne (by linarith) | exact hsum (by linarith)

/-- Projection of `{b ∈ boolCubeOn (Fin n) | P b}` onto a subset `U` when `P` depends only on `U`,
    re-expressed for `s' = 0` (`supp(v) ⊆ S2`). -/
private lemma two_bucket_bad_count {n : ℕ} (D : Finset (Fin n)) (w2 : Fin n → ℝ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hwD : ∀ x ∈ D, w2 x = -σ ∨ w2 x = σ) (m : ℕ) :
    let P := D.filter (fun x => w2 x = -σ)
    let Q := D.filter (fun x => w2 x = σ)
    ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
      2 ≤ (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card ∧
      ¬ (∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ))).card =
    badMonoCount P.card Q.card m := by
  intro P Q
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [P, Q, Finset.mem_filter] at h1 h2
    rcases hσ with rfl | rfl <;> linarith
  have hD_eq : D = P ∪ Q := by
    ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases hwD x hx with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  -- Use `six_bucket_subset_card` with `wZ = 1` on P, `-1` on Q, `aZ = 1` everywhere!
  -- Actually even simpler: directly biject `bD` with pairs `(AP ⊆ P, AQ ⊆ Q)`!
  have hbij : ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
      2 ≤ (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card ∧
      ¬ (∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ))).card =
      ((P.powerset ×ˢ Q.powerset).filter (fun pq =>
        pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m))).card := by
    apply Finset.card_bij (fun bD _ =>
      (P.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1),
       Q.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1)))
    · intro bD hbD; rw [Finset.mem_filter] at hbD
      have hAP_sub : P.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1) ⊆ P := Finset.filter_subset _ _
      have hAQ_sub : Q.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1) ⊆ Q := Finset.filter_subset _ _
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨⟨hAP_sub, hAQ_sub⟩, ?_⟩
      let AP := P.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1)
      let AQ := Q.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1)
      have hcard_eq : (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card =
          AP.card + AQ.card := by
        have hdisj' : Disjoint AP AQ := Disjoint.mono hAP_sub hAQ_sub hdisj
        rw [← Finset.card_union_of_disjoint hdisj']
        apply Finset.card_bij (fun x _ => x.1)
        · intro x hx; rw [Finset.mem_filter] at hx
          rw [Finset.mem_union]
          rcases hwD x.1 x.2 with h1 | h2
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2, h1⟩, x.2, hx.2⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨x.2, h2⟩, x.2, hx.2⟩
        · intro x1 _ x2 _ heq; exact Subtype.ext heq
        · intro x hx; rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · rw [Finset.mem_filter] at hx; obtain ⟨hxD, hb1⟩ := hx.2
            exact ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, rfl⟩
          · rw [Finset.mem_filter] at hx; obtain ⟨hxD, hb1⟩ := hx.2
            exact ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, rfl⟩
      have hsum_eq : (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) =
          (((AQ.card : ℤ) - (AP.card : ℤ) : ℤ) : ℝ) * σ := by
        let g : Fin n → ℝ := fun x => if hx : x ∈ D then w2 x * bD ⟨x, hx⟩ else 0
        have h1 : (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = ∑ x ∈ D, g x := by
          rw [← Finset.sum_attach D]; apply Finset.sum_congr rfl; intro x _; simp [g, x.2]
        rw [h1, hD_eq, Finset.sum_union hdisj]
        have hPsum : ∑ x ∈ P, g x = -(AP.card : ℝ) * σ := by
          have : ∑ x ∈ P, g x = ∑ x ∈ P, (if ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1 then -σ else 0) := by
            apply Finset.sum_congr rfl; intro x hx
            have hxD : x ∈ D := by rw [hD_eq]; exact Finset.mem_union_left Q hx
            have hwx : w2 x = -σ := (Finset.mem_filter.mp hx).2
            simp only [g, dif_pos hxD]
            rcases mem_boolCubeOn.mp hbD.1 ⟨x, hxD⟩ with hb0 | hb1
            · rw [if_neg (by rintro ⟨_, h⟩; linarith), hb0, mul_zero]
            · rw [if_pos ⟨hxD, hb1⟩, hb1, mul_one, hwx]
          rw [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
          change (AP.card : ℝ) * (-σ) = _; ring
        have hQsum : ∑ x ∈ Q, g x = (AQ.card : ℝ) * σ := by
          have : ∑ x ∈ Q, g x = ∑ x ∈ Q, (if ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1 then σ else 0) := by
            apply Finset.sum_congr rfl; intro x hx
            have hxD : x ∈ D := by rw [hD_eq]; exact Finset.mem_union_right P hx
            have hwx : w2 x = σ := (Finset.mem_filter.mp hx).2
            simp only [g, dif_pos hxD]
            rcases mem_boolCubeOn.mp hbD.1 ⟨x, hxD⟩ with hb0 | hb1
            · rw [if_neg (by rintro ⟨_, h⟩; linarith), hb0, mul_zero]
            · rw [if_pos ⟨hxD, hb1⟩, hb1, mul_one, hwx]
          rw [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
        rw [hPsum, hQsum]; push_cast; ring
      refine ⟨by linarith [hbD.2.1, hcard_eq], fun ⟨hle, hsub⟩ => hbD.2.2 ⟨AP.card - AQ.card, hsub, ?_⟩⟩
      have hle' : AQ.card ≤ AP.card := hle
      rw [hsum_eq]; push_cast [hle']; ring
    · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_filter] at hb1 hb2
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      ext ⟨x, hx⟩
      rcases hwD x hx with hw | hw
      · have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hx, hw⟩
        have hiff : (b1 ⟨x, hx⟩ = 1) ↔ (b2 ⟨x, hx⟩ = 1) := by
          have := Finset.ext_iff.mp h1 x
          simp only [Finset.mem_filter, hxP, true_and] at this
          exact ⟨fun h => (this.mp ⟨hx, h⟩).2, fun h => (this.mpr ⟨hx, h⟩).2⟩
        rcases mem_boolCubeOn.mp hb1.1 ⟨x, hx⟩ with h | h <;>
        rcases mem_boolCubeOn.mp hb2.1 ⟨x, hx⟩ with h' | h' <;> simp_all
      · have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨hx, hw⟩
        have hiff : (b1 ⟨x, hx⟩ = 1) ↔ (b2 ⟨x, hx⟩ = 1) := by
          have := Finset.ext_iff.mp h2 x
          simp only [Finset.mem_filter, hxQ, true_and] at this
          exact ⟨fun h => (this.mp ⟨hx, h⟩).2, fun h => (this.mpr ⟨hx, h⟩).2⟩
        rcases mem_boolCubeOn.mp hb1.1 ⟨x, hx⟩ with h | h <;>
        rcases mem_boolCubeOn.mp hb2.1 ⟨x, hx⟩ with h' | h' <;> simp_all
    · intro ⟨AP, AQ⟩ hpq; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpq
      obtain ⟨⟨hAP, hAQ⟩, hge2, hnot⟩ := hpq
      let bD : {x : Fin n // x ∈ D} → ℝ := fun x => if x.1 ∈ AP ∨ x.1 ∈ AQ then 1 else 0
      have hbD_cube : bD ∈ boolCubeOn {x : Fin n // x ∈ D} := mem_boolCubeOn.mpr fun x => by
        dsimp [bD]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hAP_eq : P.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1) = AP := by
        ext x; simp only [Finset.mem_filter, bD]
        constructor
        · rintro ⟨hxP, _, hb1⟩
          by_cases h : x ∈ AP ∨ x ∈ AQ
          · rcases h with h | h; exact h
            exact absurd (hAQ h) (Finset.disjoint_left.mp hdisj hxP)
          · simp [h] at hb1
        · intro hxAP; have hxP := hAP hxAP
          exact ⟨hxP, by rw [hD_eq]; exact Finset.mem_union_left Q hxP, by simp [hxAP]⟩
      have hAQ_eq : Q.filter (fun x => ∃ hx : x ∈ D, bD ⟨x, hx⟩ = 1) = AQ := by
        ext x; simp only [Finset.mem_filter, bD]
        constructor
        · rintro ⟨hxQ, _, hb1⟩
          by_cases h : x ∈ AP ∨ x ∈ AQ
          · rcases h with h | h
            · exact absurd hxQ (Finset.disjoint_left.mp hdisj (hAP h))
            · exact h
          · simp [h] at hb1
        · intro hxAQ; have hxQ := hAQ hxAQ
          exact ⟨hxQ, by rw [hD_eq]; exact Finset.mem_union_right P hxQ, by simp [hxAQ]⟩
      refine ⟨bD, Finset.mem_filter.mpr ⟨hbD_cube, ?_, ?_⟩, Prod.ext hAP_eq hAQ_eq⟩
      · have hcard_eq : (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card = AP.card + AQ.card := by
          have hdisj' : Disjoint AP AQ := Disjoint.mono hAP hAQ hdisj
          rw [← Finset.card_union_of_disjoint hdisj']
          apply Finset.card_bij (fun x _ => x.1)
          · intro x hx; rw [Finset.mem_filter] at hx; dsimp [bD] at hx
            rw [Finset.mem_union]
            rcases Classical.em (x.1 ∈ AP ∨ x.1 ∈ AQ) with hmem | hmem
            · exact hmem
            · rw [if_neg hmem] at hx; norm_num at hx
          · intro x1 _ x2 _ heq; exact Subtype.ext heq
          · intro x hx; rw [Finset.mem_union] at hx
            have hxD : x ∈ D := by
              rw [hD_eq]; rcases hx with h | h
              · exact Finset.mem_union_left Q (hAP h)
              · exact Finset.mem_union_right P (hAQ h)
            exact ⟨⟨x, hxD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [bD, hx]⟩, rfl⟩
        dsimp only at hge2; omega
      · rintro ⟨k, hkm, hsum⟩
        have hsum_eq : (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) =
            (((AQ.card : ℤ) - (AP.card : ℤ) : ℤ) : ℝ) * σ := by
          let g : Fin n → ℝ := fun x => if hx : x ∈ D then w2 x * bD ⟨x, hx⟩ else 0
          have h1 : (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = ∑ x ∈ D, g x := by
            rw [← Finset.sum_attach D]; apply Finset.sum_congr rfl; intro x _; simp [g, x.2]
          rw [h1, hD_eq, Finset.sum_union hdisj]
          have hPsum : ∑ x ∈ P, g x = -(AP.card : ℝ) * σ := by
            have : ∑ x ∈ P, g x = ∑ x ∈ P, (if x ∈ AP then -σ else 0) := by
              apply Finset.sum_congr rfl; intro x hx
              have hxD : x ∈ D := by rw [hD_eq]; exact Finset.mem_union_left Q hx
              have hwx : w2 x = -σ := (Finset.mem_filter.mp hx).2
              have hnotQ : x ∉ AQ := fun h => Finset.disjoint_left.mp hdisj hx (hAQ h)
              simp only [g, dif_pos hxD, bD]
              by_cases h : x ∈ AP <;> simp [h, hnotQ, hwx]
            rw [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
            have : P.filter (fun x => x ∈ AP) = AP := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAP)
            rw [this]; ring
          have hQsum : ∑ x ∈ Q, g x = (AQ.card : ℝ) * σ := by
            have : ∑ x ∈ Q, g x = ∑ x ∈ Q, (if x ∈ AQ then σ else 0) := by
              apply Finset.sum_congr rfl; intro x hx
              have hxD : x ∈ D := by rw [hD_eq]; exact Finset.mem_union_right P hx
              have hwx : w2 x = σ := (Finset.mem_filter.mp hx).2
              have hnotP : x ∉ AP := fun h => Finset.disjoint_left.mp hdisj (hAP h) hx
              simp only [g, dif_pos hxD, bD]
              by_cases h : x ∈ AQ <;> simp [h, hnotP, hwx]
            rw [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
            have : Q.filter (fun x => x ∈ AQ) = AQ := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hAQ)
            rw [this]
          rw [hPsum, hQsum]; push_cast; ring
        rw [hsum_eq] at hsum
        have hσ_nz : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
        have heq_r : (((AQ.card : ℤ) - (AP.card : ℤ) : ℤ) : ℝ) = -(k : ℝ) := mul_right_cancel₀ hσ_nz hsum
        have heq_z : (AQ.card : ℤ) - (AP.card : ℤ) = -(k : ℤ) := by exact_mod_cast heq_r
        have hle1 : AQ.card ≤ AP.card := by omega
        have hle2 : AP.card - AQ.card ≤ m := by omega
        exact hnot ⟨hle1, hle2⟩
  rw [hbij]
  unfold badMonoCount
  simp only [foldl_range_add_eq_sum]
  -- Partition `P.powerset ×ˢ Q.powerset` by `(AP.card, AQ.card)`!
  have hpart : ((P.powerset ×ˢ Q.powerset).filter (fun pq =>
      pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m))).card =
      ∑ kp ∈ Finset.range (P.card + 1), ∑ kq ∈ Finset.range (Q.card + 1),
        ((P.powersetCard kp ×ˢ Q.powersetCard kq).filter (fun pq =>
          pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m))).card := by
    have hbu : (P.powerset ×ˢ Q.powerset).filter (fun pq =>
        pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m)) =
        (Finset.range (P.card + 1)).biUnion (fun kp =>
          (Finset.range (Q.card + 1)).biUnion (fun kq =>
            (P.powersetCard kp ×ˢ Q.powersetCard kq).filter (fun pq =>
              pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m)))) := by
      ext ⟨AP, AQ⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hAP, hAQ⟩, hcond⟩
        exact ⟨AP.card, Nat.lt_succ_of_le (Finset.card_le_card hAP),
               AQ.card, Nat.lt_succ_of_le (Finset.card_le_card hAQ), ⟨⟨hAP, rfl⟩, ⟨hAQ, rfl⟩⟩, hcond⟩
      · rintro ⟨kp, _, kq, _, ⟨⟨hAP, _⟩, ⟨hAQ, _⟩⟩, hcond⟩
        exact ⟨⟨hAP, hAQ⟩, hcond⟩
    rw [hbu, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro kp _
      rw [Finset.card_biUnion]
      · intro kq1 _ kq2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨AP, AQ⟩ h1 h2; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
        exact hne (h1.1.2.2.symm.trans h2.1.2.2)
    · intro kp1 _ kp2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨AP, AQ⟩ h1 h2; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
      rcases h1 with ⟨_, _, ⟨⟨_, h1c⟩, _⟩, _⟩; rcases h2 with ⟨_, _, ⟨⟨_, h2c⟩, _⟩, _⟩
      exact hne (h1c.symm.trans h2c)
  rw [hpart]; apply Finset.sum_congr rfl; intro kp _; apply Finset.sum_congr rfl; intro kq _
  have hcond_iff : ((kp + kq ≥ 2 && !(decide (kq ≤ kp) && decide (kp - kq ≤ m))) = true) ↔
      (kp + kq ≥ 2 ∧ ¬ (kq ≤ kp ∧ kp - kq ≤ m)) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not]
    tauto
  by_cases hc : (kp + kq ≥ 2 && !(decide (kq ≤ kp) && decide (kp - kq ≤ m))) = true
  · rw [if_pos hc]
    have hfilt : (P.powersetCard kp ×ˢ Q.powersetCard kq).filter (fun pq =>
        pq.1.card + pq.2.card ≥ 2 ∧ ¬ (pq.2.card ≤ pq.1.card ∧ pq.1.card - pq.2.card ≤ m)) =
        P.powersetCard kp ×ˢ Q.powersetCard kq := by
      rw [Finset.filter_eq_self]; intro ⟨AP, AQ⟩ h
      simp only [Finset.mem_product, Finset.mem_powersetCard] at h
      rw [h.1.2, h.2.2]; exact hcond_iff.mp hc
    rw [hfilt, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  · rw [if_neg hc]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨AP, AQ⟩ h hbad
    simp only [Finset.mem_product, Finset.mem_powersetCard] at h
    rw [h.1.2, h.2.2] at hbad
    exact hc (hcond_iff.mpr hbad)

set_option maxHeartbeats 1200000 in
theorem cond_density_s0_uneq_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (c2 : ℝ) (w2 : Fin n → ℝ) (hc2 : c2 ≠ 0) (hw2 : IsSignVec w2) (hv2_eq : v2 = c2 • w2)
    (hdv : dot v2 v = 0)
    (hsupp_sub : ∀ x : Fin n, x ∉ vecSupp w2 → v x = 0)
    (huneq : ∃ i j : Fin n, v i ≠ 0 ∧ v j ≠ 0 ∧ v i ≠ v j ∧ v i + v j ≠ 0)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ))) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  let S2 := vecSupp w2
  let s := S2.card
  let q := (negSupp w2).card
  have hdot_smul : ∀ b : Fin n → ℝ, dot v2 b = c2 * dot w2 b := by
    intro b; rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring
  have hv2_iff : ∀ b : Fin n → ℝ, dot v2 b ≠ 0 ↔ dot w2 b ≠ 0 := by
    intro b; rw [hdot_smul]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hc2 h⟩
  have hfilt_v2 : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card := by
    congr 1; apply Finset.filter_congr; intro b _; rw [hv2_iff]
  have hfilt_G2 : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    congr 1; apply Finset.filter_congr; intro b _; rw [hv2_iff]
  rw [hfilt_v2, hfilt_G2]
  -- Exact size of G2
  have hG2_card : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
      2 ^ (n - s) * (2 ^ s - s.choose q) := by
    have hH2 := equal_mag_slice_card hw2 0; rw [Fintype.card_fin] at hH2
    have hex0 : ∃ k : ℕ, (0 : ℝ) + ((negSupp w2).card : ℝ) = (k : ℝ) := ⟨(negSupp w2).card, by simp⟩
    rw [dif_pos hex0] at hH2
    have hck : Classical.choose hex0 = q := by
      have hspec : ((Classical.choose hex0 : ℕ) : ℝ) = ((negSupp w2).card : ℝ) := by linarith [Classical.choose_spec hex0]
      exact Nat.cast_inj.mp hspec
    rw [hck] at hH2
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot w2 b = 0)
    rw [card_boolCubeOn, Fintype.card_fin] at hpart
    have hs_le_n : s ≤ n := by
      have : S2.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      simpa using this
    have hpow : 2 ^ n = 2 ^ (n - s) * 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hs_le_n]
    have hH2' : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b = 0)).card = s.choose q * 2 ^ (n - s) := hH2
    have h2 : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card + 2 ^ (n - s) * s.choose q = 2 ^ (n - s) * 2 ^ s := by
      rw [← hpow]; linarith [hH2', hpart]
    rw [Nat.mul_sub_left_distrib]; omega
  -- Also express |H_v ∩ G2| = |H_v| - |H_v ∩ H_{w2}|, and project onto S2!
  have hdep_v : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) → (dot v b1 = 0 ↔ dot v b2 = 0) := by
    intro b1 b2 heq
    have : dot v b1 = dot v b2 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ S2; rw [heq x hx]; simp [hsupp_sub x hx]
    rw [this]
  have hdep_w : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) → (dot w2 b1 = 0 ↔ dot w2 b2 = 0) := by
    intro b1 b2 heq
    have : dot w2 b1 = dot w2 b2 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ S2; rw [heq x hx]
      have h0 : w2 x = 0 := Classical.byContradiction fun hne => hx (mem_vecSupp.mpr hne)
      simp [h0]
    rw [this]
  have hdep_both : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) →
      ((dot w2 b1 = 0 ∧ dot v b1 = 0) ↔ (dot w2 b2 = 0 ∧ dot v b2 = 0)) := fun b1 b2 heq => by
    rw [hdep_w b1 b2 heq, hdep_v b1 b2 heq]
  have hdep_good : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) →
      ((dot w2 b1 ≠ 0 ∧ dot v b1 = 0) ↔ (dot w2 b2 ≠ 0 ∧ dot v b2 = 0)) := fun b1 b2 heq => by
    simp only [ne_eq, hdep_w b1 b2 heq, hdep_v b1 b2 heq]
  -- Define S2-projected cardinalities
  let Hv_S2 := ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
    (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = 0)).card
  let Hwv_S2 := ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
    (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) = 0 ∧
    (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = 0)).card
  let Gv_S2 := ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
    (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
    (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = 0)).card
  have hGv_proj : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card = 2 ^ (n - s) * Gv_S2 := by
    have hproj := filter_boolCubeOn_proj_card S2 (fun b => dot w2 b ≠ 0 ∧ dot v b = 0) hdep_good
    rw [show ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
        2 ^ (n - s) * ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) ≠ 0 ∧
          dot v (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) = 0)).card from by
      convert hproj using 2; · ext x; simp
      · congr 1; ext x; simp]
    congr 1; apply congr_arg Finset.card; apply Finset.filter_congr; intro bS _
    have hw_eq : dot w2 (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
    have hv_eq : dot v (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
    rw [hw_eq, hv_eq]
  have hGv_add : Gv_S2 + Hwv_S2 = Hv_S2 := by
    have hdisj : Disjoint
        ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
          (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = 0))
        ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) = 0 ∧
          (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = 0)) := by
      rw [Finset.disjoint_left]; intro b h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h1.2.1 h2.2.1
    dsimp only [Gv_S2, Hwv_S2, Hv_S2]; rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext b
    simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have h0_mem : 1 ≤ Hwv_S2 := by
    refine Finset.card_pos.mpr ⟨fun _ => 0, Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun _ => Or.inl rfl), by simp, by simp⟩⟩
  have hHv_proj : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 2 ^ (n - s) * Hv_S2 := by
    have hproj := filter_boolCubeOn_proj_card S2 (fun b => dot v b = 0) hdep_v
    rw [show ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card =
        2 ^ (n - s) * ((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
          dot v (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) = 0)).card from by
      convert hproj using 2]
    congr 1; apply congr_arg Finset.card; apply Finset.filter_congr; intro bS _
    have hv_eq : dot v (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
    rw [hv_eq]
  rw [hGv_proj, hG2_card]
  have hpow2_pos : 0 < 2 ^ (n - s) := Nat.pos_of_ne_zero (by positivity)
  suffices hgoal : 3 * Gv_S2 < 2 ^ s - s.choose q by nlinarith
  obtain ⟨i0, j0, hi0, hj0, hne0, hsum0⟩ := huneq
  have hij0 : i0 ≠ j0 := fun h => hne0 (by rw [h])
  have hs_le_n : s ≤ n := by
    have : S2.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    simpa using this
  -- General 1/4 bound on Hv_S2
  have hHv_le_quarter : 4 * Hv_S2 ≤ 2 ^ s := by
    have h4 := unequal_mag_affine_le_quarter v 0 hij0 hi0 hj0 hne0 hsum0
    rw [Fintype.card_fin, hHv_proj, show 2 ^ n = 2 ^ (n - s) * 2 ^ s from by rw [← pow_add, Nat.sub_add_cancel hs_le_n]] at h4
    nlinarith
  have hp' : (s, q) ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := hp
  -- Case 1: s ≤ 5 -> 3 * (2^(s-2) - 1) < 2^s - s.choose q!
  by_cases hs5 : s ≤ 5
  · have hcert5 : ∀ p ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3)] : List (ℕ × ℕ)),
        3 * (2 ^ p.1 / 4 - 1) < 2 ^ p.1 - p.1.choose p.2 := by decide
    have hp5 : (s, q) ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3)] : List (ℕ × ℕ)) := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp' ⊢
      rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have := hcert5 (s, q) hp5; dsimp only at this; omega
  -- Now s ∈ {6, 7, 8}!
  have hp678 : (s, q) ∈ ([(6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp' ⊢
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  let D := vecSupp v
  let d := D.card
  -- Case 2: d ≥ 6 -> unequal_mag_supp6_le_15_64 gives 64 * Hv_S2 ≤ 15 * 2^s
  by_cases hd6 : 6 ≤ d
  · have h64 := unequal_mag_supp6_le_15_64 v 0 hij0 hi0 hj0 hne0 hsum0 hd6
    rw [hHv_proj, show 2 ^ n = 2 ^ (n - s) * 2 ^ s from by rw [← pow_add, Nat.sub_add_cancel hs_le_n]] at h64
    have hHv64 : 64 * Hv_S2 ≤ 15 * 2 ^ s := by nlinarith
    have hcert6 : ∀ p ∈ ([(6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
        3 * (15 * 2 ^ p.1 / 64 - 1) < 2 ^ p.1 - p.1.choose p.2 := by decide
    have h6 := hcert6 (s, q) hp678; dsimp only at h6
    have hHv_div : Hv_S2 ≤ 15 * 2 ^ s / 64 := by omega
    omega
  -- Now d ≤ 5! Also D ⊆ S2 and d ≥ 3 (by exists_three_supp_of_uneq_dot_zero)
  have hD_sub : D ⊆ S2 := fun x hx => Classical.byContradiction fun hns => (mem_vecSupp.mp hx) (hsupp_sub x hns)
  have hdw : dot w2 v = 0 := by
    have := hdot_smul v; rw [hdv] at this; exact (mul_eq_zero.mp this.symm).resolve_left hc2
  obtain ⟨m0, hi0S, hj0S, hm0S, hmi0, hmj0, hm0⟩ :=
    exists_three_supp_of_uneq_dot_zero hw2 hsupp_sub hdw hij0 hi0 hj0 hne0 hsum0
  have hd_ge3 : 3 ≤ d := by
    have hsub : ({i0, j0, m0} : Finset (Fin n)) ⊆ D := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact mem_vecSupp.mpr (by assumption)
    have h3 : ({i0, j0, m0} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij0, hmi0.symm]),
          Finset.card_insert_of_notMem (by simp [hmj0.symm]), Finset.card_singleton]
    have := Finset.card_le_card hsub; omega
  have hd345 : d = 3 ∨ d = 4 ∨ d = 5 := by omega
  -- Project Hv onto D: |Hv| = 2^(n-d) * Hv_D, so Hv_S2 = 2^(s-d) * Hv_D!
  let Hv_D := ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
    (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0)).card
  have hHv_D_eq : Hv_S2 = 2 ^ (s - d) * Hv_D := by
    have hdep_D : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ D, b1 x = b2 x) → (dot v b1 = 0 ↔ dot v b2 = 0) := by
      intro b1 b2 heq
      have : dot v b1 = dot v b2 := by
        apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ D; rw [heq x hx]
        have h0 : v x = 0 := Classical.byContradiction fun hne => hx (mem_vecSupp.mpr hne)
        simp [h0]
      rw [this]
    have hprojD := filter_boolCubeOn_proj_card D (fun b => dot v b = 0) hdep_D
    have hHv_nD : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 2 ^ (n - d) * Hv_D := by
      rw [show ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card =
          2 ^ (n - d) * ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
            dot v (fun x => if hx : x ∈ D then bD ⟨x, hx⟩ else 0) = 0)).card from by
        convert hprojD using 2]
      congr 1; apply congr_arg Finset.card; apply Finset.filter_congr; intro bD _
      have hv_eq : dot v (fun x => if hx : x ∈ D then bD ⟨x, hx⟩ else 0) =
          ∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x := by
        unfold dot; rw [← Finset.sum_subset (Finset.subset_univ D) (fun x _ hx => by simp [hx])]
        rw [← Finset.sum_attach D]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
      rw [hv_eq]
    have hd_le_s : d ≤ s := Finset.card_le_card hD_sub
    have hpow : 2 ^ (n - d) = 2 ^ (n - s) * 2 ^ (s - d) := by rw [← pow_add, show n - s + (s - d) = n - d by omega]
    rw [hHv_proj] at hHv_nD
    rw [hpow, mul_assoc] at hHv_nD
    exact Nat.eq_of_mul_eq_mul_left hpow2_pos hHv_nD
  have hHv_D_le : 4 * Hv_D ≤ 2 ^ d := by
    have hd_le_s : d ≤ s := Finset.card_le_card hD_sub
    rw [hHv_D_eq] at hHv_le_quarter
    have hpow : 2 ^ s = 2 ^ (s - d) * 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hd_le_s]
    have hpos : 0 < 2 ^ (s - d) := Nat.pos_of_ne_zero (by positivity)
    rw [hpow] at hHv_le_quarter; nlinarith
  -- Subcase 3a: Hv_D < 2^(d - 2)
  by_cases hlt : Hv_D < 2 ^ (d - 2)
  · have hle : Hv_D ≤ 2 ^ (d - 2) - 1 := by omega
    have hcert3a : ∀ p ∈ ([(6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
        ∀ d' ∈ ([3, 4, 5] : List ℕ), 3 * (2 ^ (p.1 - d') * (2 ^ (d' - 2) - 1)) < 2 ^ p.1 - p.1.choose p.2 := by decide
    have h1 := hcert3a (s, q) hp678 d (by simp [hd345]); dsimp only at h1
    have h2 : Hv_S2 ≤ 2 ^ (s - d) * (2 ^ (d - 2) - 1) := by rw [hHv_D_eq]; exact Nat.mul_le_mul_left _ hle
    omega
  -- Subcase 3b: Hv_D = 2^(d - 2)! We just need Hwv_S2 ≥ (if s = 8 then 3 else 2)!
  have hHv_D_eq_pow : Hv_D = 2 ^ (d - 2) := by
    have h4pow : 4 * 2 ^ (d - 2) = 2 ^ d := by
      rcases hd345 with hd | hd | hd <;> (rw [hd]; decide)
    omega
  suffices hHwv_ge : (if s = 8 then 3 else 2) ≤ Hwv_S2 by
    have hcert3b : ∀ p ∈ ([(6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
        3 * (2 ^ p.1 / 4 - (if p.1 = 8 then 3 else 2)) < 2 ^ p.1 - p.1.choose p.2 := by decide
    have h1 := hcert3b (s, q) hp678; dsimp only at h1; omega
  -- Split on whether `S2 \ D` is non-monochromatic or monochromatic!
  let C := S2 \ D
  have hC_card : C.card = s - d := Finset.card_sdiff hD_sub
  by_cases hnonmono : (∃ x ∈ C, w2 x = 1) ∧ (∃ y ∈ C, w2 y = -1)
  · -- Non-monochromatic C: b|_D = 0 gives ≥ 2 (and ≥ 3 when s = 8) zeros!
    obtain ⟨⟨x, hxC, hwx⟩, ⟨y, hyC, hwy⟩⟩ := hnonmono
    have hxy : x ≠ y := fun h => by rw [h] at hwx; linarith
    have hxS : x ∈ S2 := (Finset.mem_sdiff.mp hxC).1
    have hyS : y ∈ S2 := (Finset.mem_sdiff.mp hyC).1
    have hxD : x ∉ D := (Finset.mem_sdiff.mp hxC).2
    have hyD : y ∉ D := (Finset.mem_sdiff.mp hyC).2
    let b0 : {u : Fin n // u ∈ S2} → ℝ := fun _ => 0
    let b1 : {u : Fin n // u ∈ S2} → ℝ := fun u => if u.1 = x ∨ u.1 = y then 1 else 0
    have hb0_mem : b0 ∈ (boolCubeOn {u : Fin n // u ∈ S2}).filter (fun bS =>
        (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * bS u) = 0 ∧
        (∑ u : {u : Fin n // u ∈ S2}, v u.1 * bS u) = 0) :=
      Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun _ => Or.inl rfl), by simp [b0], by simp [b0]⟩
    have hpair_mem : ∀ a b : Fin n, a ≠ b → a ∈ C → b ∈ C → w2 a = 1 → w2 b = -1 →
        (fun u : {u : Fin n // u ∈ S2} => if u.1 = a ∨ u.1 = b then (1 : ℝ) else 0) ∈
        (boolCubeOn {u : Fin n // u ∈ S2}).filter (fun bS =>
          (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * bS u) = 0 ∧
          (∑ u : {u : Fin n // u ∈ S2}, v u.1 * bS u) = 0) := by
      intro a b hab haC hbC hwa hwb
      have haS : a ∈ S2 := (Finset.mem_sdiff.mp haC).1
      have hbS : b ∈ S2 := (Finset.mem_sdiff.mp hbC).1
      have hva : v a = 0 := Classical.byContradiction fun h => (Finset.mem_sdiff.mp haC).2 (mem_vecSupp.mpr h)
      have hvb : v b = 0 := Classical.byContradiction fun h => (Finset.mem_sdiff.mp hbC).2 (mem_vecSupp.mpr h)
      refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun u => by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]), ?_, ?_⟩
      · have : (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * (if u.1 = a ∨ u.1 = b then (1 : ℝ) else 0)) =
            ∑ u ∈ ({⟨a, haS⟩, ⟨b, hbS⟩} : Finset {u : Fin n // u ∈ S2}), w2 u.1 := by
          rw [← Finset.sum_subset (Finset.subset_univ ({⟨a, haS⟩, ⟨b, hbS⟩} : Finset _))]
          · apply Finset.sum_congr rfl; intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hu
            simp [hu]
          · intro u _ hu; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or] at hu
            simp [hu.1, hu.2]
        rw [this, Finset.sum_pair (by intro h; exact hab (congr_arg Subtype.val h)), hwa, hwb]; ring
      · apply Finset.sum_eq_zero; intro u _
        by_cases h : u.1 = a ∨ u.1 = b
        · simp only [if_pos h]; rcases h with h | h <;> simp [h, hva, hvb]
        · simp [h]
    have hb1_mem := hpair_mem x y hxy hxC hyC hwx hwy
    have hb01_ne : b0 ≠ b1 := fun h => by
      have := congr_fun h ⟨x, hxS⟩; simp [b0, b1] at this
    by_cases hs8 : s = 8
    · rw [if_pos hs8]
      have hC_ge3 : 3 ≤ C.card := by omega
      have hrem_pos : 0 < (C.erase x |>.erase y).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hyC⟩), Finset.card_erase_of_mem hxC]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hrem_pos
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzC : z ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      have hzS : z ∈ S2 := (Finset.mem_sdiff.mp hzC).1
      have hwz : w2 z = 1 ∨ w2 z = -1 := by
        rcases hw2 z with hm1 | h0 | h1
        · exact Or.inr hm1
        · exact absurd h0 (mem_vecSupp.mp hzS)
        · exact Or.inl h1
      rcases hwz with hwz1 | hwzm1
      · let b2 : {u : Fin n // u ∈ S2} → ℝ := fun u => if u.1 = z ∨ u.1 = y then 1 else 0
        have hb2_mem := hpair_mem z y hzy hzC hyC hwz1 hwy
        have hb02_ne : b0 ≠ b2 := fun h => by have := congr_fun h ⟨z, hzS⟩; simp [b0, b2] at this
        have hb12_ne : b1 ≠ b2 := fun h => by have := congr_fun h ⟨z, hzS⟩; simp [b1, b2, hzx, hzy] at this
        have hsub : ({b0, b1, b2} : Finset _) ⊆ (boolCubeOn {u : Fin n // u ∈ S2}).filter (fun bS => (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * bS u = 0) ∧ (∑ u : {u : Fin n // u ∈ S2}, v u.1 * bS u = 0)) := by
          intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl <;> assumption
        have h3 : ({b0, b1, b2} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hb01_ne, hb02_ne]),
              Finset.card_insert_of_notMem (by simp [hb12_ne]), Finset.card_singleton]
        have := Finset.card_le_card hsub; omega
      · let b2 : {u : Fin n // u ∈ S2} → ℝ := fun u => if u.1 = x ∨ u.1 = z then 1 else 0
        have hb2_mem := hpair_mem x z hzx.symm hxC hzC hwx hwzm1
        have hb02_ne : b0 ≠ b2 := fun h => by have := congr_fun h ⟨z, hzS⟩; simp [b0, b2] at this
        have hb12_ne : b1 ≠ b2 := fun h => by have := congr_fun h ⟨z, hzS⟩; simp [b1, b2, hzx, hzy] at this
        have hsub : ({b0, b1, b2} : Finset _) ⊆ (boolCubeOn {u : Fin n // u ∈ S2}).filter (fun bS => (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * bS u = 0) ∧ (∑ u : {u : Fin n // u ∈ S2}, v u.1 * bS u = 0)) := by
          intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl <;> assumption
        have h3 : ({b0, b1, b2} : Finset _).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hb01_ne, hb02_ne]),
              Finset.card_insert_of_notMem (by simp [hb12_ne]), Finset.card_singleton]
        have := Finset.card_le_card hsub; omega
    · rw [if_neg hs8]
      have hsub : ({b0, b1} : Finset _) ⊆ (boolCubeOn {u : Fin n // u ∈ S2}).filter (fun bS => (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * bS u = 0) ∧ (∑ u : {u : Fin n // u ∈ S2}, v u.1 * bS u = 0)) := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl <;> assumption
      have h2 : ({b0, b1} : Finset _).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hb01_ne]), Finset.card_singleton]
      have := Finset.card_le_card hsub; omega
  · -- Monochromatic C of sign `σ ∈ {+1, -1}`!
    have hC_pos : 0 < C.card := by omega
    obtain ⟨c0, hc0C⟩ := Finset.card_pos.mp hC_pos
    have hσ_cases : w2 c0 = 1 ∨ w2 c0 = -1 := by
      rcases hw2 c0 with hm1 | h0 | h1
      · exact Or.inr hm1
      · exact absurd h0 (mem_vecSupp.mp (Finset.mem_sdiff.mp hc0C).1)
      · exact Or.inl h1
    let σ := w2 c0
    have hC_mono : ∀ x ∈ C, w2 x = σ := by
      intro x hxC
      have hwx : w2 x = 1 ∨ w2 x = -1 := by
        rcases hw2 x with hm1 | h0 | h1
        · exact Or.inr hm1
        · exact absurd h0 (mem_vecSupp.mp (Finset.mem_sdiff.mp hxC).1)
        · exact Or.inl h1
      rcases hσ_cases with h1 | hm1 <;> rcases hwx with h2 | h2
      · rw [h2]; exact h1.symm
      · exact absurd ⟨⟨c0, hc0C, h1⟩, ⟨x, hxC, h2⟩⟩ hnonmono
      · exact absurd ⟨⟨x, hxC, h2⟩, ⟨c0, hc0C, hm1⟩⟩ hnonmono
      · rw [h2]; exact hm1.symm
    have hwD : ∀ x ∈ D, w2 x = -σ ∨ w2 x = σ := by
      intro x hxD
      have hwx : w2 x = 1 ∨ w2 x = -1 := by
        rcases hw2 x with hm1 | h0 | h1
        · exact Or.inr hm1
        · exact absurd h0 (mem_vecSupp.mp (hD_sub hxD))
        · exact Or.inl h1
      rcases hσ_cases with h1 | hm1 <;> rcases hwx with h2 | h2
      · right; simp [σ, h1, h2]
      · left; simp [σ, h1, h2]
      · left; simp [σ, hm1, h2]
      · right; simp [σ, hm1, h2]
    -- Every `bD ∈ H_v_D` with `w2 · bD = -k * σ` (`0 ≤ k ≤ m`) extends to a distinct element of `Hwv_S2`!
    let m := s - d
    let GoodD := ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
      (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0 ∧
      ∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ))
    have hGoodD_le : GoodD.card ≤ Hwv_S2 := by
      apply Finset.card_le_card_of_injOn (fun bD =>
        if h : ∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ then
          let k := Classical.choose h
          let hk := Classical.choose_spec h
          let T := Classical.choose (Finset.exists_subset_card_eq (show k ≤ C.card by omega))
          fun u : {u : Fin n // u ∈ S2} =>
            if huD : u.1 ∈ D then bD ⟨u.1, huD⟩ else if u.1 ∈ T then 1 else 0
        else fun _ => 0)
      · intro bD hbD; rw [Finset.mem_filter] at hbD
        have hex := hbD.2.2
        simp only [dif_pos hex]
        let k := Classical.choose hex
        have hk := Classical.choose_spec hex
        let T := Classical.choose (Finset.exists_subset_card_eq (show k ≤ C.card by omega))
        have hT := Classical.choose_spec (Finset.exists_subset_card_eq (show k ≤ C.card by omega))
        refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun u => by
          split_ifs with huD huT
          · exact mem_boolCubeOn.mp hbD.1 ⟨u.1, huD⟩
          · exact Or.inr rfl
          · exact Or.inl rfl), ?_, ?_⟩
        · have hS2_eq : S2 = D ∪ C := (Finset.union_sdiff_of_subset hD_sub).symm
          have hdisjDC : Disjoint D C := Finset.disjoint_sdiff
          have h1 : (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * (if huD : u.1 ∈ D then bD ⟨u.1, huD⟩ else if u.1 ∈ T then 1 else 0)) =
              (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) +
              (∑ x ∈ C, w2 x * (if x ∈ T then (1 : ℝ) else 0)) := by
            have ha : (∑ u : {u : Fin n // u ∈ S2}, w2 u.1 * (if huD : u.1 ∈ D then bD ⟨u.1, huD⟩ else if u.1 ∈ T then 1 else 0)) =
                ∑ x ∈ S2, (if hxD : x ∈ D then w2 x * bD ⟨x, hxD⟩ else w2 x * (if x ∈ T then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> rfl
            rw [ha, hS2_eq, Finset.sum_union hdisjDC]
            congr 1
            · rw [← Finset.sum_attach D]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            · apply Finset.sum_congr rfl; intro x hx; rw [dif_neg (Finset.disjoint_right.mp hdisjDC hx)]
          rw [h1, hk.2]
          have hCsum : ∑ x ∈ C, w2 x * (if x ∈ T then (1 : ℝ) else 0) = (k : ℝ) * σ := by
            have : ∑ x ∈ C, w2 x * (if x ∈ T then (1 : ℝ) else 0) = ∑ x ∈ C, (if x ∈ T then σ else 0) := by
              apply Finset.sum_congr rfl; intro x hx; rw [hC_mono x hx]; split_ifs <;> simp
            rw [this, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
            have : C.filter (fun x => x ∈ T) = T := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hT.1)
            rw [this, hT.2]
          rw [hCsum]; ring
        · have ha : (∑ u : {u : Fin n // u ∈ S2}, v u.1 * (if huD : u.1 ∈ D then bD ⟨u.1, huD⟩ else if u.1 ∈ T then 1 else 0)) =
              ∑ x ∈ S2, (if hxD : x ∈ D then v x * bD ⟨x, hxD⟩ else 0) := by
            rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro u _
            split_ifs with huD
            · rfl
            · have hv0 : v u.1 = 0 := Classical.byContradiction fun h => huD (mem_vecSupp.mpr h)
              simp [hv0]
            · simp
          rw [ha, ← Finset.sum_subset hD_sub (fun x _ hxD => by simp [hxD]), ← Finset.sum_attach D]
          simpa using hbD.2.1
      · intro b1 hb1 b2 hb2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        simp only [dif_pos hb1.2.2, dif_pos hb2.2.2] at heq
        ext ⟨x, hxD⟩
        have := congr_fun heq ⟨x, hD_sub hxD⟩
        simpa [hxD] using this
    suffices hGoodD_ge : (if s = 8 then 3 else 2) ≤ GoodD.card by omega
    -- Subcase A: `(s, d) = (6, 5)` -> use `tight5_exists_common_neg` to get a 2nd zero of `w2`!
    by_cases h65 : s = 6 ∧ d = 5
    · rw [if_neg (by omega)]
      have hd5 : d = 5 := h65.2
      have hD5 : D.card = 5 := hd5
      have hi0D : i0 ∈ D := mem_vecSupp.mpr hi0
      have hj0D : j0 ∈ D := mem_vecSupp.mpr hj0
      let R3 := (D.erase i0).erase j0
      have hR3_card : R3.card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij0.symm, hj0D⟩), Finset.card_erase_of_mem hi0D]; omega
      obtain ⟨r1, r2, r3, hr12, hr13, hr23, hR3_eq⟩ : ∃ r1 r2 r3 : Fin n,
          r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 ∧ R3 = {r1, r2, r3} := by
        obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < R3.card)
        have h2 : (R3.erase r1).card = 2 := by rw [Finset.card_erase_of_mem hr1, hR3_card]
        obtain ⟨r2, r3, hr23, h2eq⟩ := Finset.card_eq_two.mp h2
        have hr12 : r1 ≠ r2 := fun h => (Finset.notMem_erase r1 R3) (by rw [h2eq, h]; simp)
        have hr13 : r1 ≠ r3 := fun h => (Finset.notMem_erase r1 R3) (by rw [h2eq, h]; simp)
        refine ⟨r1, r2, r3, hr12, hr13, hr23, ?_⟩
        rw [← Finset.insert_erase hr1, h2eq]
      have hmem_R3 : ∀ r ∈ ({r1, r2, r3} : Finset (Fin n)), r ≠ i0 ∧ r ≠ j0 ∧ r ∈ D ∧ v r ≠ 0 := by
        intro r hr; rw [← hR3_eq] at hr
        have h1 := Finset.mem_erase.mp hr; have h2 := Finset.mem_erase.mp h1.2
        exact ⟨h2.1, h1.1, h2.2, mem_vecSupp.mp h2.2⟩
      have hr1_i := hmem_R3 r1 (by simp); have hr2_i := hmem_R3 r2 (by simp); have hr3_i := hmem_R3 r3 (by simp)
      -- Since Hv_D = 8 and each of the 8 subsets of {r1, r2, r3} has AT MOST 1 completion on {i0, j0}
      -- (because 0, v i0, v j0, v i0 + v j0 are 4 distinct reals!), EVERY subset of {r1, r2, r3} has a completion!
      have h4dist : ∀ (x1 y1 x2 y2 : Bool),
          (if x1 then v i0 else 0) + (if y1 then v j0 else 0) =
          (if x2 then v i0 else 0) + (if y2 then v j0 else 0) → x1 = x2 ∧ y1 = y2 := by
        intro x1 y1 x2 y2 h
        cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> simp at h ⊢ <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd h hi0 | exact absurd h.symm hi0 |
                  exact absurd h hj0 | exact absurd h.symm hj0 | exact absurd h hne0 |
                  exact absurd h.symm hne0 | exact absurd h hsum0 | exact absurd h.symm hsum0
      have hall_comp : ∀ (z1 z2 z3 : Bool),
          let S := (if z1 then v r1 else 0) + (if z2 then v r2 else 0) + (if z3 then v r3 else 0);
          -S = 0 ∨ -S = v i0 ∨ -S = v j0 ∨ -S = v i0 + v j0 := by
        -- Projection from Hv_D (card 8) to Bool × Bool × Bool (card 8) is injective, hence surjective!
        let f : ({x : Fin n // x ∈ D} → ℝ) → Bool × Bool × Bool := fun bD =>
          (decide (bD ⟨r1, hr1_i.2.2.1⟩ = 1), decide (bD ⟨r2, hr2_i.2.2.1⟩ = 1), decide (bD ⟨r3, hr3_i.2.2.1⟩ = 1))
        have hD_part : D = {i0, j0, r1, r2, r3} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases h1 : x = i0; exact Or.inl h1
            by_cases h2 : x = j0; exact Or.inr (Or.inl h2)
            have : x ∈ R3 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
            rw [hR3_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          · rintro (rfl | rfl | rfl | rfl | rfl) <;> [exact hi0D; exact hj0D; exact hr1_i.2.2.1; exact hr2_i.2.2.1; exact hr3_i.2.2.1]
        have hsum_D : ∀ bD ∈ boolCubeOn {x : Fin n // x ∈ D},
            (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) =
            (if bD ⟨i0, hi0D⟩ = 1 then v i0 else 0) + (if bD ⟨j0, hj0D⟩ = 1 then v j0 else 0) +
            (if bD ⟨r1, hr1_i.2.2.1⟩ = 1 then v r1 else 0) +
            (if bD ⟨r2, hr2_i.2.2.1⟩ = 1 then v r2 else 0) +
            (if bD ⟨r3, hr3_i.2.2.1⟩ = 1 then v r3 else 0) := by
          intro bD hbD
          let g : Fin n → ℝ := fun x => if hx : x ∈ D then v x * bD ⟨x, hx⟩ else 0
          have h1 : (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = ∑ x ∈ D, g x := by
            rw [← Finset.sum_attach D]; apply Finset.sum_congr rfl; intro x _; simp [g, x.2]
          rw [h1]; conv_lhs => rw [hD_part]
          rw [Finset.sum_insert (by simp [hij0, hr1_i.1.symm, hr2_i.1.symm, hr3_i.1.symm]),
              Finset.sum_insert (by simp [hr1_i.2.1.symm, hr2_i.2.1.symm, hr3_i.2.1.symm]),
              Finset.sum_insert (by simp [hr12, hr13]),
              Finset.sum_insert (by simp [hr23]),
              Finset.sum_singleton]
          simp only [g, dif_pos hi0D, dif_pos hj0D, dif_pos hr1_i.2.2.1, dif_pos hr2_i.2.2.1, dif_pos hr3_i.2.2.1]
          have hm : ∀ (u : {x : Fin n // x ∈ D}), v u.1 * bD u = if bD u = 1 then v u.1 else 0 := fun u => by
            rcases mem_boolCubeOn.mp hbD u with h | h <;> simp [h]
          rw [hm ⟨i0, hi0D⟩, hm ⟨j0, hj0D⟩, hm ⟨r1, hr1_i.2.2.1⟩, hm ⟨r2, hr2_i.2.2.1⟩, hm ⟨r3, hr3_i.2.2.1⟩]
          ring
        have hinj : Set.InjOn f ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
            (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0)) := by
          intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
          have hf1 := congr_arg Prod.fst heq
          have hf2 := congr_arg (fun p => p.2.1) heq
          have hf3 := congr_arg (fun p => p.2.2) heq
          dsimp [f] at hf1 hf2 hf3
          have hbool_eq : ∀ (x y : ℝ), (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → (decide (x = 1) = decide (y = 1)) → x = y := by
            intro x y hx hy h; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp at h ⊢
          have heq_r1 : b1 ⟨r1, hr1_i.2.2.1⟩ = b2 ⟨r1, hr1_i.2.2.1⟩ :=
            hbool_eq _ _ (mem_boolCubeOn.mp hb1.1 _) (mem_boolCubeOn.mp hb2.1 _) hf1
          have heq_r2 : b1 ⟨r2, hr2_i.2.2.1⟩ = b2 ⟨r2, hr2_i.2.2.1⟩ :=
            hbool_eq _ _ (mem_boolCubeOn.mp hb1.1 _) (mem_boolCubeOn.mp hb2.1 _) hf2
          have heq_r3 : b1 ⟨r3, hr3_i.2.2.1⟩ = b2 ⟨r3, hr3_i.2.2.1⟩ :=
            hbool_eq _ _ (mem_boolCubeOn.mp hb1.1 _) (mem_boolCubeOn.mp hb2.1 _) hf3
          have hs1 := hsum_D b1 hb1.1; rw [hb1.2] at hs1
          have hs2 := hsum_D b2 hb2.1; rw [hb2.2] at hs2
          rw [heq_r1, heq_r2, heq_r3] at hs1
          have hpair_eq : (if decide (b1 ⟨i0, hi0D⟩ = 1) then v i0 else 0) + (if decide (b1 ⟨j0, hj0D⟩ = 1) then v j0 else 0) =
              (if decide (b2 ⟨i0, hi0D⟩ = 1) then v i0 else 0) + (if decide (b2 ⟨j0, hj0D⟩ = 1) then v j0 else 0) := by
            simp only [decide_eq_true_eq]; linarith
          obtain ⟨hi_eq, hj_eq⟩ := h4dist _ _ _ _ hpair_eq
          have heq_i0 : b1 ⟨i0, hi0D⟩ = b2 ⟨i0, hi0D⟩ :=
            hbool_eq _ _ (mem_boolCubeOn.mp hb1.1 _) (mem_boolCubeOn.mp hb2.1 _) hi_eq
          have heq_j0 : b1 ⟨j0, hj0D⟩ = b2 ⟨j0, hj0D⟩ :=
            hbool_eq _ _ (mem_boolCubeOn.mp hb1.1 _) (mem_boolCubeOn.mp hb2.1 _) hj_eq
          ext ⟨x, hx⟩
          have hx' : x ∈ ({i0, j0, r1, r2, r3} : Finset (Fin n)) := by rwa [← hD_part]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl | rfl | rfl | rfl <;> assumption
        have himg_eq : (((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
            (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0)).image f) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injOn hinj]
          change Hv_D = Fintype.card (Bool × Bool × Bool)
          rw [hHv_D_eq_pow, hd5]; decide
        intro z1 z2 z3
        have hmem : (z1, z2, z3) ∈ (((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
            (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0)).image f) := by rw [himg_eq]; exact Finset.mem_univ _
        obtain ⟨bD, hbD, hfb⟩ := Finset.mem_image.mp hmem
        rw [Finset.mem_filter] at hbD
        have hsD := hsum_D bD hbD.1; rw [hbD.2] at hsD
        have hz1 : decide (bD ⟨r1, hr1_i.2.2.1⟩ = 1) = z1 := congr_arg Prod.fst hfb
        have hz2 : decide (bD ⟨r2, hr2_i.2.2.1⟩ = 1) = z2 := congr_arg (fun p => p.2.1) hfb
        have hz3 : decide (bD ⟨r3, hr3_i.2.2.1⟩ = 1) = z3 := congr_arg (fun p => p.2.2) hfb
        have hr1_ite : (if bD ⟨r1, hr1_i.2.2.1⟩ = 1 then v r1 else 0) = (if z1 then v r1 else 0) := by
          rw [← hz1]; simp
        have hr2_ite : (if bD ⟨r2, hr2_i.2.2.1⟩ = 1 then v r2 else 0) = (if z2 then v r2 else 0) := by
          rw [← hz2]; simp
        have hr3_ite : (if bD ⟨r3, hr3_i.2.2.1⟩ = 1 then v r3 else 0) = (if z3 then v r3 else 0) := by
          rw [← hz3]; simp
        rw [hr1_ite, hr2_ite, hr3_ite] at hsD
        dsimp only
        rcases mem_boolCubeOn.mp hbD.1 ⟨i0, hi0D⟩ with h | h <;>
        rcases mem_boolCubeOn.mp hbD.1 ⟨j0, hj0D⟩ with h' | h' <;>
        simp [h, h'] at hsD
        · left; linarith
        · right; right; left; linarith
        · right; left; linarith
        · right; right; right; linarith
      have hcomm := tight5_exists_common_neg (v i0) (v j0) (v r1) (v r2) (v r3)
        hi0 hj0 hr1_i.2.2.2 hr2_i.2.2.2 hr3_i.2.2.2 hne0 hsum0
        (by simpa using hall_comp true false false)
        (by simpa using hall_comp false true false)
        (by simpa using hall_comp false false true)
        (by simpa using hall_comp true true false)
        (by simpa using hall_comp true false true)
        (by simpa using hall_comp false true true)
        (by simpa using hall_comp true true true)
      -- Now we have `y ∈ {i0, j0}` with `v y + v r1 = 0 ∧ v y + v r2 = 0 ∧ v y + v r3 = 0`!
      -- Since `w2` has `(3, 2)` on `D` (as `s = 6, q = 3` and `|C| = 1`), at least one `r ∈ {r1, r2, r3}`
      -- has `w2 r = -w2 y`!
      have hD_both : ∃ y r : Fin n, y ∈ D ∧ r ∈ D ∧ y ≠ r ∧ v y + v r = 0 ∧ w2 y + w2 r = 0 := by
        have hq3 : q = 3 := by
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp678
          rcases hp678 with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        -- Count +1 and -1 in D: since S2 has 3 of +1 and 3 of -1, and C has 1 element, D has at least 2 of +1 and 2 of -1!
        have hpos_ge2 : 2 ≤ (D.filter (fun x => w2 x = 1)).card := by
          have hSpos : (S2.filter (fun x => w2 x = 1)).card = 3 := by
            have hS_split : S2 = S2.filter (fun x => w2 x = 1) ∪ S2.filter (fun x => w2 x = -1) := by
              ext x; simp only [Finset.mem_union, Finset.mem_filter]
              constructor
              · intro hx; rcases hw2 x with hm1 | h0 | h1
                · exact Or.inr ⟨hx, hm1⟩
                · exact absurd h0 (mem_vecSupp.mp hx)
                · exact Or.inl ⟨hx, h1⟩
              · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            have hdisj : Disjoint (S2.filter (fun x => w2 x = 1)) (S2.filter (fun x => w2 x = -1)) := by
              rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
            have hq_eq : (S2.filter (fun x => w2 x = -1)).card = q := by
              congr 1; ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, S2, mem_vecSupp]
              exact ⟨fun h => h.2, fun h => ⟨by rw [h]; norm_num, h⟩⟩
            have hcard : S2.card = (S2.filter (fun x => w2 x = 1)).card + q := by
              conv_lhs => rw [hS_split]
              rw [Finset.card_union_of_disjoint hdisj, hq_eq]
            omega
          have hsub : S2.filter (fun x => w2 x = 1) ⊆ D.filter (fun x => w2 x = 1) ∪ C := by
            intro x hx; rw [Finset.mem_filter] at hx
            by_cases hxD : x ∈ D
            · exact Finset.mem_union_left C (Finset.mem_filter.mpr ⟨hxD, hx.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxD⟩)
          have := Finset.card_le_card hsub
          have := Finset.card_union_le (D.filter (fun x => w2 x = 1)) C
          omega
        have hneg_ge2 : 2 ≤ (D.filter (fun x => w2 x = -1)).card := by
          have hSneg : (S2.filter (fun x => w2 x = -1)).card = 3 := by
            have hq_eq : (S2.filter (fun x => w2 x = -1)).card = q := by
              congr 1; ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, S2, mem_vecSupp]
              exact ⟨fun h => h.2, fun h => ⟨by rw [h]; norm_num, h⟩⟩
            omega
          have hsub : S2.filter (fun x => w2 x = -1) ⊆ D.filter (fun x => w2 x = -1) ∪ C := by
            intro x hx; rw [Finset.mem_filter] at hx
            by_cases hxD : x ∈ D
            · exact Finset.mem_union_left C (Finset.mem_filter.mpr ⟨hxD, hx.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, hxD⟩)
          have := Finset.card_le_card hsub
          have := Finset.card_union_le (D.filter (fun x => w2 x = -1)) C
          omega
        obtain ⟨yi, xi, hyxi, hvk⟩ := hcomm
        let idx : Fin 5 → Fin n := ![i0, j0, r1, r2, r3]
        have hidx_inj : Function.Injective idx := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab ⊢
          all_goals try rfl
          all_goals first | exact absurd hab hij0 | exact absurd hab.symm hij0 |
            exact absurd hab hr1_i.1.symm | exact absurd hab.symm hr1_i.1.symm |
            exact absurd hab hr2_i.1.symm | exact absurd hab.symm hr2_i.1.symm |
            exact absurd hab hr3_i.1.symm | exact absurd hab.symm hr3_i.1.symm |
            exact absurd hab hr1_i.2.1.symm | exact absurd hab.symm hr1_i.2.1.symm |
            exact absurd hab hr2_i.2.1.symm | exact absurd hab.symm hr2_i.2.1.symm |
            exact absurd hab hr3_i.2.1.symm | exact absurd hab.symm hr3_i.2.1.symm |
            exact absurd hab hr12 | exact absurd hab.symm hr12 |
            exact absurd hab hr13 | exact absurd hab.symm hr13 |
            exact absurd hab hr23 | exact absurd hab.symm hr23
        have hidx_D : ∀ k : Fin 5, idx k ∈ D := fun k => by
          fin_cases k <;> simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact hi0D
          · exact hj0D
          · exact hr1_i.2.2.1
          · exact hr2_i.2.2.1
          · exact hr3_i.2.2.1
        have hidx_v : ∀ k : Fin 5, ![v i0, v j0, v r1, v r2, v r3] k = v (idx k) := fun k => by
          fin_cases k <;> rfl
        have hD_img : D = Finset.univ.image idx := by
          apply Finset.eq_of_subset_of_card_le
          · intro u hu; rw [Finset.mem_image]
            by_cases h1 : u = i0; exact ⟨0, Finset.mem_univ _, h1.symm⟩
            by_cases h2 : u = j0; exact ⟨1, Finset.mem_univ _, h2.symm⟩
            have hR : u ∈ R3 := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hu⟩⟩
            rw [hR3_eq] at hR; simp only [Finset.mem_insert, Finset.mem_singleton] at hR
            rcases hR with rfl | rfl | rfl
            · exact ⟨2, Finset.mem_univ _, rfl⟩
            · exact ⟨3, Finset.mem_univ _, rfl⟩
            · exact ⟨4, Finset.mem_univ _, rfl⟩
          · rw [Finset.card_image_of_injective _ hidx_inj]; simp [hD5]
        let y := idx yi; let z := idx xi
        have hyD : y ∈ D := hidx_D yi; have hzD : z ∈ D := hidx_D xi
        have hyz : y ≠ z := fun h => hyxi (hidx_inj h)
        have hwy : w2 y = 1 ∨ w2 y = -1 := by
          rcases hw2 y with hm1 | h0 | h1
          · exact Or.inr hm1
          · exact absurd h0 (mem_vecSupp.mp (hD_sub hyD))
          · exact Or.inl h1
        have hfind : ∃ r ∈ D, r ≠ y ∧ r ≠ z ∧ w2 y + w2 r = 0 := by
          rcases hwy with hwy1 | hwym1
          · have hne_emp : ((D.filter (fun u => w2 u = -1)).erase z).Nonempty := by
              have : 1 ≤ ((D.filter (fun u => w2 u = -1)).erase z).card := by
                by_cases hz_in : z ∈ D.filter (fun u => w2 u = -1)
                · rw [Finset.card_erase_of_mem hz_in]; omega
                · rw [Finset.erase_eq_of_notMem hz_in]; omega
              exact Finset.card_pos.mp (by omega)
            obtain ⟨r, hr⟩ := hne_emp
            have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
            have hrD' : r ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
            have hwr : w2 r = -1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            have hry : r ≠ y := fun h => by rw [h] at hwr; linarith
            exact ⟨r, hrD', hry, hrz, by linarith⟩
          · have hne_emp : ((D.filter (fun u => w2 u = 1)).erase z).Nonempty := by
              have : 1 ≤ ((D.filter (fun u => w2 u = 1)).erase z).card := by
                by_cases hz_in : z ∈ D.filter (fun u => w2 u = 1)
                · rw [Finset.card_erase_of_mem hz_in]; omega
                · rw [Finset.erase_eq_of_notMem hz_in]; omega
              exact Finset.card_pos.mp (by omega)
            obtain ⟨r, hr⟩ := hne_emp
            have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
            have hrD' : r ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).1
            have hwr : w2 r = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
            have hry : r ≠ y := fun h => by rw [h] at hwr; linarith
            exact ⟨r, hrD', hry, hrz, by linarith⟩
        obtain ⟨r, hrD', hry, hrz, hwr⟩ := hfind
        rw [hD_img] at hrD'; obtain ⟨ki, _, rfl⟩ := Finset.mem_image.mp hrD'
        have hky : ki ≠ yi := fun h => hry (by rw [h])
        have hkx : ki ≠ xi := fun h => hrz (by rw [h])
        have hvyk := hvk ki hky hkx
        rw [hidx_v yi, hidx_v ki] at hvyk
        exact ⟨y, idx ki, hyD, hidx_D ki, hry.symm, hvyk, hwr⟩
      obtain ⟨y, r, hyD, hrD, hyr, hvy, hwy⟩ := hD_both
      let b0 : {x : Fin n // x ∈ D} → ℝ := fun _ => 0
      let b1 : {x : Fin n // x ∈ D} → ℝ := fun x => if x.1 = y ∨ x.1 = r then 1 else 0
      have hb0_mem : b0 ∈ GoodD :=
        Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun _ => Or.inl rfl), by simp [b0], ⟨0, Nat.zero_le m, by simp [b0]⟩⟩
      have hb1_mem : b1 ∈ GoodD := by
        refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by dsimp [b1]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]), ?_, ⟨0, Nat.zero_le m, ?_⟩⟩
        · have : (∑ x : {x : Fin n // x ∈ D}, v x.1 * b1 x) =
              ∑ x ∈ ({⟨y, hyD⟩, ⟨r, hrD⟩} : Finset {x : Fin n // x ∈ D}), v x.1 := by
            rw [← Finset.sum_subset (Finset.subset_univ ({⟨y, hyD⟩, ⟨r, hrD⟩} : Finset _))]
            · apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx; simp [b1, hx]
            · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or] at hx; simp [b1, hx.1, hx.2]
          rw [this, Finset.sum_pair (by intro h; exact hyr (congr_arg Subtype.val h))]; exact hvy
        · have : (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * b1 x) =
              ∑ x ∈ ({⟨y, hyD⟩, ⟨r, hrD⟩} : Finset {x : Fin n // x ∈ D}), w2 x.1 := by
            rw [← Finset.sum_subset (Finset.subset_univ ({⟨y, hyD⟩, ⟨r, hrD⟩} : Finset _))]
            · apply Finset.sum_congr rfl; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hx; simp [b1, hx]
            · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or] at hx; simp [b1, hx.1, hx.2]
          rw [this, Finset.sum_pair (by intro h; exact hyr (congr_arg Subtype.val h)), hwy]; simp
      have hb01 : b0 ≠ b1 := fun h => by have := congr_fun h ⟨y, hyD⟩; simp [b0, b1] at this
      have hsub : ({b0, b1} : Finset _) ⊆ GoodD := by
        intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl <;> assumption
      have h2 : ({b0, b1} : Finset _).card = 2 := by rw [Finset.card_insert_of_notMem (by simp [hb01]), Finset.card_singleton]
      have := Finset.card_le_card hsub; omega
    · -- Subcase B: `(s, d) ≠ (6, 5)` -> pure pigeonhole via `two_bucket_bad_count` + `mono_pigeonhole_cert`!
      let P := D.filter (fun x => w2 x = -σ)
      let Q := D.filter (fun x => w2 x = σ)
      have hbad_eq := two_bucket_bad_count D w2 σ hσ_cases hwD m
      -- Every `bD ∈ H_v_D \ GoodD` has weight ≥ 2 and fails the `[0, m]` condition, so `H_v_D \ GoodD ⊆ BadD`!
      let BadD := (boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
        2 ≤ (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card ∧
        ¬ (∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ))
      have hsub_union : ((boolCubeOn {x : Fin n // x ∈ D}).filter (fun bD =>
          (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = 0)) ⊆ GoodD ∪ BadD := by
        intro bD hbD; rw [Finset.mem_filter] at hbD
        by_cases hg : ∃ k : ℕ, k ≤ m ∧ (∑ x : {x : Fin n // x ∈ D}, w2 x.1 * bD x) = -(k : ℝ) * σ
        · exact Finset.mem_union_left BadD (Finset.mem_filter.mpr ⟨hbD.1, hbD.2, hg⟩)
        · apply Finset.mem_union_right GoodD
          refine Finset.mem_filter.mpr ⟨hbD.1, ?_, hg⟩
          -- bD cannot have weight 0 (gives k = 0) or weight 1 (gives v x = 0, contradiction!)
          rcases lt_or_ge (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card 2 with hlt2 | hge2
          swap; · exact hge2
          exfalso
          have hcard01 : (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card = 0 ∨
                         (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)).card = 1 := by omega
          rcases hcard01 with h0 | h1
          · rw [Finset.card_eq_zero] at h0
            apply hg; refine ⟨0, Nat.zero_le m, ?_⟩
            have : ∀ x : {x : Fin n // x ∈ D}, bD x = 0 := fun x => by
              rcases mem_boolCubeOn.mp hbD.1 x with h | h
              · exact h
              · exfalso; have hmem : x ∈ (Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1)) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩
                rw [h0] at hmem; exact Finset.notMem_empty x hmem
            simp [this]
          · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
            have hbu1 : bD u = 1 := by
              have : u ∈ Finset.univ.filter (fun x : {x : Fin n // x ∈ D} => bD x = 1) := by rw [hu]; simp
              exact (Finset.mem_filter.mp this).2
            have hbu0 : ∀ x : {x : Fin n // x ∈ D}, x ≠ u → bD x = 0 := fun x hxu => by
              refine (mem_boolCubeOn.mp hbD.1 x).resolve_right (fun h1' => hxu ?_)
              have : x ∈ ({u} : Finset _) := by rw [← hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1'⟩
              exact Finset.mem_singleton.mp this
            have hsum_u : (∑ x : {x : Fin n // x ∈ D}, v x.1 * bD x) = v u.1 := by
              rw [Finset.sum_eq_single u (fun x _ hxu => by simp [hbu0 x hxu]) (fun h => absurd (Finset.mem_univ u) h), hbu1, mul_one]
            rw [hsum_u] at hbD
            exact (mem_vecSupp.mp u.2) hbD.2
      have hcard_le : Hv_D ≤ GoodD.card + BadD.card :=
        le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le GoodD BadD)
      -- Now apply `mono_pigeonhole_cert`!
      have hPQ_sum : P.card + Q.card = d := by
        have hdisj : Disjoint P Q := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [P, Q, Finset.mem_filter] at h1 h2
          rcases hσ_cases with h | h <;> simp [σ, h] at h1 h2 <;> linarith
        have hU : D = P ∪ Q := by
          ext x; simp only [P, Q, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx; rcases hwD x hx with h | h; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        change P.card + Q.card = D.card; rw [hU, Finset.card_union_of_disjoint hdisj]
      have hPQ_rel : (P.card = s - q ∧ Q.card + m = q) ∨ (P.card = q ∧ Q.card + m = s - q) := by
        have hSneg : (S2.filter (fun x => w2 x = -1)).card = q := by
          congr 1; ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, S2, mem_vecSupp]
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; norm_num, h⟩⟩
        have hSpos : (S2.filter (fun x => w2 x = 1)).card = s - q := by
          have hS_split : S2 = S2.filter (fun x => w2 x = 1) ∪ S2.filter (fun x => w2 x = -1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro hx; rcases hw2 x with hm1 | h0 | h1
              · exact Or.inr ⟨hx, hm1⟩
              · exact absurd h0 (mem_vecSupp.mp hx)
              · exact Or.inl ⟨hx, h1⟩
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          have hdisj : Disjoint (S2.filter (fun x => w2 x = 1)) (S2.filter (fun x => w2 x = -1)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
          have : S2.card = (S2.filter (fun x => w2 x = 1)).card + q := by
            conv_lhs => rw [hS_split]
            rw [Finset.card_union_of_disjoint hdisj, hSneg]
          omega
        rcases hσ_cases with h1 | hm1
        · -- σ = 1: P = S2.filter (w2 = -1), Q ∪ C = S2.filter (w2 = 1)
          right
          have hP_eq : P = S2.filter (fun x => w2 x = -1) := by
            ext x; simp only [P, Finset.mem_filter, σ, h1]
            constructor
            · rintro ⟨hxD, hw⟩; exact ⟨hD_sub hxD, hw⟩
            · rintro ⟨hxS, hw⟩; refine ⟨Classical.byContradiction fun hxD => ?_, hw⟩
              have := hC_mono x (Finset.mem_sdiff.mpr ⟨hxS, hxD⟩); simp [σ, h1] at this; linarith
          have hq_le_s : q ≤ s := by
            simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp678
            rcases hp678 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
          rw [hP_eq, hSneg] at hPQ_sum ⊢; exact ⟨rfl, by dsimp only [m]; omega⟩
        · -- σ = -1: P = S2.filter (w2 = 1), Q ∪ C = S2.filter (w2 = -1)
          left
          have hP_eq : P = S2.filter (fun x => w2 x = 1) := by
            ext x; simp only [P, Finset.mem_filter, σ, hm1, neg_neg]
            constructor
            · rintro ⟨hxD, hw⟩; exact ⟨hD_sub hxD, hw⟩
            · rintro ⟨hxS, hw⟩; refine ⟨Classical.byContradiction fun hxD => ?_, hw⟩
              have := hC_mono x (Finset.mem_sdiff.mpr ⟨hxS, hxD⟩); simp [σ, hm1] at this; linarith
          have hq_le_s : q ≤ s := by
            simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp678
            rcases hp678 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
          rw [hP_eq, hSpos] at hPQ_sum ⊢; exact ⟨rfl, by dsimp only [m]; omega⟩
      have hcert := mono_pigeonhole_cert (s, q) hp678 d (by simp [hd345])
      have hcert' := hcert.resolve_left h65 P.card (List.mem_range.mpr (by omega))
      dsimp only at hcert'
      have hQ_sub : d - P.card = Q.card := by omega
      rw [hQ_sub] at hcert'
      have hbd_mono := hcert'.resolve_left (not_not.mpr hPQ_rel)
      have hBad_val : BadD.card = badMonoCount P.card Q.card m := hbad_eq
      rw [hBad_val, hHv_D_eq_pow] at hcard_le
      have hpow_ge1 : 1 ≤ 2 ^ (d - 2) := Nat.one_le_pow _ _ (by decide)
      dsimp only [m] at hcard_le
      split_ifs at hbd_mono ⊢ <;> omega

/-! ### 3. Universal Tier D Conditional Density `< 1/3` and Family 2 Unconditional Closure -/

set_option maxHeartbeats 600000 in
/-- For ANY `v2 ∈ {Tier A, Tier B, Tier C}` and ANY Tier D vector `v` orthogonal to `v2`,
    `P(H_v | H_{v2}^c) < 1/3` unconditionally! -/
theorem cond_density_tierD_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2)
    (hD : IsTierD v) (hdv : dot v2 v = 0) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  -- Extract sign-vector representation of v2
  obtain ⟨c2, w2, hc2, hw2, hv2_eq, hp⟩ : ∃ (c2 : ℝ) (w2 : Fin n → ℝ),
      c2 ≠ 0 ∧ IsSignVec w2 ∧ v2 = c2 • w2 ∧
      ((vecSupp w2).card, (negSupp w2).card) ∈
        ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
    rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩ | ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩ | ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h3, h1 | h2'⟩ | ⟨h4, h2'⟩
      · simp [h3, h1]
      · simp [h3, h2']
      · simp [h4, h2']
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h5, h2' | h3⟩ | ⟨h6, h3⟩
      · simp [h5, h2']
      · simp [h5, h3]
      · simp [h6, h3]
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h7, h3 | h4⟩ | ⟨h8, h4⟩
      · simp [h7, h3]
      · simp [h7, h4]
      · simp [h8, h4]
  -- Case 1: v is equal-magnitude
  by_cases heq_v : ∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ v = c • w
  · exact cond_density_equal_mag_tierD_lt_one_third h2 hD hdv heq_v
  -- Otherwise v is unequal-magnitude!
  have hv_uneq : ∃ i j : Fin n, v i ≠ 0 ∧ v j ≠ 0 ∧ v i ≠ v j ∧ v i + v j ≠ 0 := by
    by_contra hno; push_neg at hno
    -- If v = 0, contradicts IsTierD v (4 * |H_v| ≤ 2^n)
    by_cases hv0 : v = 0
    · have hcard : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 2 ^ n := by
        rw [Finset.filter_eq_self.mpr (fun b _ => by simp [hv0, dot]), card_boolCubeOn, Fintype.card_fin]
      have hpos : 0 < 2 ^ n := by positivity
      have := hD; rw [IsTierD, hcard] at this; omega
    · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, v i0 ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv0 (funext hall)
      let c := v i0
      let w : Fin n → ℝ := fun x => if v x = c then 1 else if v x = -c then -1 else 0
      apply heq_v; refine ⟨c, w, hi0, fun x => by dsimp [w]; split_ifs <;> tauto, ?_⟩
      ext x; simp only [Pi.smul_apply, smul_eq_mul, w]
      by_cases hvx : v x = 0
      · rw [if_neg (by rw [hvx]; exact hi0.symm), if_neg (by rw [hvx]; exact neg_ne_zero.mpr hi0 |>.symm)]; simp [hvx]
      · have := hno i0 x hi0 hvx
        by_cases h1 : v x = c
        · rw [if_pos h1, h1]; ring
        · have h2 : v x = -c := by have := this (Ne.symm h1); linarith
          rw [if_neg h1, if_pos h2, h2]; ring
  -- Split on u = v|_{S2^c}
  let S2 := vecSupp w2
  let u : Fin n → ℝ := fun x => if x ∈ S2 then 0 else v x
  let a : Fin n → ℝ := fun x => if x ∈ S2 then v x else 0
  -- Case 2: u is unequal-mag or equal-mag with support ≥ 5 -> cond_density_large_compl_lt_one_third
  by_cases hu_large : (∃ i j : Fin n, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u i ≠ u j ∧ u i + u j ≠ 0) ∨
      (∃ (c : ℝ) (uw : Fin n → ℝ), c ≠ 0 ∧ IsSignVec uw ∧ u = c • uw ∧ 5 ≤ (vecSupp uw).card)
  · apply cond_density_large_compl_lt_one_third h2 ⟨c2, w2, hc2, hw2, hv2_eq⟩
    intro w2' ⟨c2', hc2', hw2', hv2'⟩
    have hsupp_eq : vecSupp w2' = S2 := by
      ext x; simp only [S2, mem_vecSupp]
      have h := congr_fun (hv2_eq.symm.trans hv2') x
      simp only [Pi.smul_apply, smul_eq_mul] at h
      constructor
      · intro hw' hw; rw [hw, mul_zero] at h; exact hw' ((mul_eq_zero.mp h.symm).resolve_left hc2')
      · intro hw hw'; rw [hw', mul_zero] at h; exact hw ((mul_eq_zero.mp h).resolve_left hc2)
    simpa only [hsupp_eq] using hu_large
  -- Now u is either 0 or equal-mag with support s' ∈ {1, 2, 3, 4}!
  push_neg at hu_large
  by_cases hu0 : u = 0
  · -- Case 3: s' = 0 (supp(v) ⊆ S2)
    have hsupp_sub : ∀ x : Fin n, x ∉ S2 → v x = 0 := fun x hx => by
      have := congr_fun hu0 x; simpa [u, hx] using this
    exact cond_density_s0_uneq_lt_one_third c2 w2 hc2 hw2 hv2_eq hdv hsupp_sub hv_uneq hp
  · -- u ≠ 0 and u is equal-magnitude with support s' ∈ {1, 2, 3, 4}!
    obtain ⟨i_u, hi_u⟩ : ∃ i_u : Fin n, u i_u ≠ 0 := by
      by_contra hall; push_neg at hall; exact hu0 (funext hall)
    let c_u := u i_u
    let wu : Fin n → ℝ := fun x => if u x = c_u then 1 else if u x = -c_u then -1 else 0
    have hwu : IsSignVec wu := fun x => by dsimp [wu]; split_ifs <;> tauto
    have hu_eq : u = c_u • wu := by
      ext x; simp only [Pi.smul_apply, smul_eq_mul, wu]
      by_cases hux : u x = 0
      · rw [if_neg (by rw [hux]; exact hi_u.symm), if_neg (by rw [hux]; exact neg_ne_zero.mpr hi_u |>.symm)]; simp [hux]
      · by_cases h1 : u x = c_u
        · rw [if_pos h1, h1]; ring
        · have hne_ix : i_u ≠ x := fun h => h1 (by rw [← h])
          have hsum0 := hu_large.1 i_u x hne_ix hi_u hux (Ne.symm h1)
          have h2 : u x = -c_u := by linarith
          rw [if_neg h1, if_pos h2, h2]; ring
    have hsu_lt5 : (vecSupp wu).card < 5 :=
      hu_large.2 c_u wu hi_u hwu hu_eq
    have hsu_pos : 0 < (vecSupp wu).card := by
      refine Finset.card_pos.mpr ⟨i_u, mem_vecSupp.mpr ?_⟩
      simp [wu, c_u]
    -- Also a ≠ 0 (otherwise v = u is equal-magnitude, contradicting heq_v!)
    have ha_ne : a ≠ 0 := by
      intro ha0; apply heq_v; refine ⟨c_u, wu, hi_u, hwu, ?_⟩
      rw [← hu_eq]; ext x; by_cases hx : x ∈ S2
      · have := congr_fun ha0 x; simp [a, u, hx] at this ⊢; exact this
      · simp [u, hx]
    -- Case 4: s' = 4 -> cond_density_s4_lt_one_third!
    by_cases hs4 : (vecSupp wu).card = 4
    · exact cond_density_s4_lt_one_third h2 hdv c2 w2 hc2 hw2 hv2_eq hp ha_ne c_u wu hi_u hwu hu_eq hs4
    -- Case 5: s' ∈ {1, 2, 3}!
    have hs123 : (vecSupp wu).card = 1 ∨ (vecSupp wu).card = 2 ∨ (vecSupp wu).card = 3 := by omega
    -- Split on whether `a = v|_{S2}` is equal-magnitude or unequal-magnitude!
    by_cases ha_uneq : ∃ i j : Fin n, a i ≠ 0 ∧ a j ≠ 0 ∧ a i ≠ a j ∧ a i + a j ≠ 0
    · -- `a` is unequal-magnitude -> `uneq_a_dichotomy`!
      have ha_supp : ∀ x, x ∉ S2 → a x = 0 := fun x hx => by simp [a, hx]
      have horth_a : dot w2 a = 0 := by
        have hdw : dot w2 v = 0 := by
          have : dot v2 v = c2 * dot w2 v := by
            rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring
          rw [hdv] at this; exact (mul_eq_zero.mp this.symm).resolve_left hc2
        rw [← hdw]; apply Finset.sum_congr rfl; intro x _
        by_cases hx : x ∈ S2; simp [a, hx]
        have h0 : w2 x = 0 := Classical.byContradiction fun hne => hx (mem_vecSupp.mpr hne)
        simp [h0]
      rcases uneq_a_dichotomy hw2 ha_supp horth_a ha_uneq with
        ⟨i, j, m, part, hpart, hiS, hjS, hmS, hij, hmi, hmj, hex⟩ |
        ⟨c_a, j, hca, hjS, haj, hrest, hge2⟩
      · -- parts3List branch!
        have hex' : ExactPart3 (v i) (v j) (v m) part := by simpa [a, S2, hiS, hjS, hmS] using hex
        exact cond_density_s123_parts3_lt_one_third h2 c2 w2 hc2 hw2 hv2_eq hp hiS hjS hmS hij hmi hmj hpart hex'
          c_u wu hi_u hwu hu_eq hs123
      · -- single-double-mag branch!
        have hvj : v j = 2 * c_a := by simpa [a, S2, hjS] using haj
        have hrest' : ∀ x ∈ S2, x ≠ j → v x = 0 ∨ v x = c_a ∨ v x = -c_a := fun x hx hxj => by
          simpa [a, hx] using hrest x hx hxj
        have hge2' : 2 ≤ ((S2.erase j).filter (fun x => v x ≠ 0)).card := by
          have : (S2.erase j).filter (fun x => v x ≠ 0) = (S2.erase j).filter (fun x => a x ≠ 0) := by
            apply Finset.filter_congr; intro x hx; simp [a, Finset.mem_of_mem_erase hx]
          rw [this]; exact hge2
        exact cond_density_s123_double_lt_one_third c2 w2 hc2 hw2 hv2_eq hp hdv c_a j hca hjS hvj hrest' hge2'
          c_u wu hi_u hwu hu_eq hs123
    · -- `a` is equal-magnitude (`a = c_a • wa`) with `|c_a| ≠ |c_u|`!
      push_neg at ha_uneq
      obtain ⟨i_a, hi_a⟩ : ∃ i_a : Fin n, a i_a ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact ha_ne (funext hall)
      have hi_aS : i_a ∈ S2 := Classical.byContradiction fun h => hi_a (by simp [a, h])
      let c_a := v i_a
      have hca : c_a ≠ 0 := by simpa [a, hi_aS] using hi_a
      have ha_eq : ∀ x ∈ S2, v x = 0 ∨ v x = c_a ∨ v x = -c_a := by
        intro x hx
        by_cases hvx : v x = 0; exact Or.inl hvx
        right; by_cases h1 : v x = c_a; exact Or.inl h1
        right
        have h := ha_uneq i_a x hi_a (by simpa [a, hx] using hvx) (by simpa [a, hi_aS, hx] using Ne.symm h1)
        simp only [a, hi_aS, hx, ↓reduceIte] at h; linarith
      have hca_ne_cu : c_a ≠ c_u ∧ c_a + c_u ≠ 0 := by
        constructor
        · intro heq; apply heq_v
          let w : Fin n → ℝ := fun x => if v x = c_u then 1 else if v x = -c_u then -1 else 0
          refine ⟨c_u, w, hi_u, fun x => by dsimp [w]; split_ifs <;> tauto, ?_⟩
          ext x; simp only [Pi.smul_apply, smul_eq_mul, w]
          by_cases hx : x ∈ S2
          · rcases ha_eq x hx with h0 | h1 | hm1
            · rw [h0, if_neg hi_u.symm, if_neg (neg_ne_zero.mpr hi_u |>.symm)]; simp
            · rw [h1, heq, if_pos rfl]; ring
            · rw [hm1, heq, if_neg (by intro h; exact hi_u (by linarith)), if_pos rfl]; ring
          · have hux : u x = v x := by simp [u, hx]
            have hwx : u x = c_u * wu x := by simpa using congr_fun hu_eq x
            rcases hwu x with hm1 | h0 | h1
            · rw [← hux, hwx, hm1, mul_neg_one, if_neg (by intro h; exact hi_u (by linarith)), if_pos rfl]; ring
            · rw [← hux, hwx, h0, mul_zero, if_neg hi_u.symm, if_neg (neg_ne_zero.mpr hi_u |>.symm)]; simp
            · rw [← hux, hwx, h1, mul_one, if_pos rfl]; ring
        · intro hsum; apply heq_v
          let w : Fin n → ℝ := fun x => if v x = c_u then 1 else if v x = -c_u then -1 else 0
          refine ⟨c_u, w, hi_u, fun x => by dsimp [w]; split_ifs <;> tauto, ?_⟩
          have hca_eq : c_a = -c_u := by linarith
          ext x; simp only [Pi.smul_apply, smul_eq_mul, w]
          by_cases hx : x ∈ S2
          · rcases ha_eq x hx with h0 | h1 | hm1
            · rw [h0, if_neg hi_u.symm, if_neg (neg_ne_zero.mpr hi_u |>.symm)]; simp
            · rw [h1, hca_eq, if_neg (by intro h; exact hi_u (by linarith)), if_pos rfl]; ring
            · rw [hm1, hca_eq, neg_neg, if_pos rfl]; ring
          · have hux : u x = v x := by simp [u, hx]
            have hwx : u x = c_u * wu x := by simpa using congr_fun hu_eq x
            rcases hwu x with hm1 | h0 | h1
            · rw [← hux, hwx, hm1, mul_neg_one, if_neg (by intro h; exact hi_u (by linarith)), if_pos rfl]; ring
            · rw [← hux, hwx, h0, mul_zero, if_neg hi_u.symm, if_neg (neg_ne_zero.mpr hi_u |>.symm)]; simp
            · rw [← hux, hwx, h1, mul_one, if_pos rfl]; ring
      exact cond_density_s123_eq_a_lt_one_third c2 w2 hc2 hw2 hv2_eq hdv c_a hca ha_eq ⟨i_a, hi_aS, hca⟩
        c_u wu hi_u hwu hu_eq hs123 hca_ne_cu hp

/-- **Regime C Family 2 Unconditional Controllability (9/35 tuples `(X, D, D, D)`, `X ∈ {A, B, C}`):**
If `v2 ∈ {Tier A, B, C}` and `v3, v4, v5` are Tier D vectors orthogonal to `v2`, then there exists
`b ∈ {0, 1}^n` with `v2·b ≠ 0 ∧ v3·b ≠ 0 ∧ v4·b ≠ 0 ∧ v5·b ≠ 0`. -/
theorem no_twin_family2_controllable {n : ℕ}
    (v2 v3 v4 v5 : Fin n → ℝ)
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2)
    (h3 : IsTierD v3) (h4 : IsTierD v4) (h5 : IsTierD v5)
    (hd23 : dot v2 v3 = 0) (hd24 : dot v2 v4 = 0) (hd25 : dot v2 v5 = 0) :
    ∃ b ∈ boolCubeOn (Fin n),
      dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0 := by
  have hb3 := cond_density_tierD_lt_one_third h2 h3 hd23
  have hb4 := cond_density_tierD_lt_one_third h2 h4 hd24
  have hb5 := cond_density_tierD_lt_one_third h2 h5 hd25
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
  have hsub : B3 ∪ B4 ∪ B5 ⊆ G2 := by
    intro b hb; simp only [Finset.mem_union, B3, B4, B5, G2, Finset.mem_filter] at hb ⊢
    rcases hb with (⟨h, h2', _⟩ | ⟨h, h2', _⟩) | ⟨h, h2', _⟩ <;> exact ⟨h, h2'⟩
  obtain ⟨b, hbG2, hbNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_filter] at hbG2
  simp only [Finset.mem_union, B3, B4, B5, Finset.mem_filter, not_or, not_and] at hbNot
  exact ⟨b, hbG2.1, hbG2.2, hbNot.1.1 hbG2.1 hbG2.2, hbNot.1.2 hbG2.1 hbG2.2, hbNot.2 hbG2.1 hbG2.2⟩

end AguilarBinaryControllability
