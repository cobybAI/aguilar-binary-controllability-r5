import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.SpectralKraft

/-!
# Equal-Magnitude Affine Hyperplane Slices & Pairwise Overlap Formula

Provides the shared combinatorial engine for Regime B (`SingleTwinR5`) and Regime C (`NoTwinR5`):
1. `boolCubeOn_weight_card`: Exact cardinality of `{y ∈ {0,1}^ι | ∑_{r ∈ S} y r = k}` is
   `Nat.choose S.card k * 2 ^ (Fintype.card ι - S.card)`.
2. `equal_mag_slice_card`: Exact cardinality of `{y ∈ {0,1}^ι | dot w y = (k : ℝ) - (q : ℝ)}`
   for any `w : ι → {-1, 0, 1}` with `q = #{r | w r = -1}` and `s = |vecSupp w|`.
3. `affine_slice_density_classification`: Exact 4-tier classification of any affine hyperplane
   `{y ∈ {0,1}^ι | dot v y = t}` into density `1/2`, `3/8`, `5/16`, or `≤ 35/128`.
4. `equal_mag_overlap_card_eq`: Exact pairwise intersection cardinality for two `{-1, 0, 1}`
   affine slices in terms of `(s1, k1, s2, k2, e, d)`.
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-- Predicate that `w : ι → ℝ` takes values in `{-1, 0, 1}`. -/
def IsSignVec {ι : Type*} (w : ι → ℝ) : Prop :=
  ∀ r : ι, w r = -1 ∨ w r = 0 ∨ w r = 1

/-- Set of coordinates where `w r = -1`. -/
noncomputable def negSupp {ι : Type*} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  Finset.univ.filter (fun r => w r = -1)

/-- Indicator function `Finset ι → (ι → ℝ)`. -/
noncomputable def indVec {ι : Type*} (T : Finset ι) : ι → ℝ :=
  fun r => if r ∈ T then 1 else 0

lemma indVec_mem_boolCubeOn {ι : Type*} [Fintype ι] (T : Finset ι) :
    indVec T ∈ boolCubeOn ι := by
  rw [mem_boolCubeOn]
  intro r; by_cases h : r ∈ T <;> simp [indVec, h]

lemma sum_indVec_eq_card {ι : Type*} [Fintype ι] (S T : Finset ι) :
    ∑ r ∈ S, indVec T r = ((S ∩ T).card : ℝ) := by
  simp only [indVec, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Bijection between `boolCubeOn ι` and `Finset ι` via support `{r | y r = 1}`. -/
lemma boolCubeOn_weight_card {ι : Type*} [Fintype ι] (S : Finset ι) (k : ℕ) :
    ((boolCubeOn ι).filter (fun y => ∑ r ∈ S, y r = (k : ℝ))).card =
    Nat.choose S.card k * 2 ^ (Fintype.card ι - S.card) := by
  -- Biject with (S.powersetCard k) ×ˢ (Sᶜ.powerset)
  let LHS := (boolCubeOn ι).filter (fun y => ∑ r ∈ S, y r = (k : ℝ))
  let RHS := (S.powersetCard k) ×ˢ (Sᶜ.powerset)
  have hbij : LHS.card = RHS.card := by
    refine Finset.card_bij (fun y _ => (S.filter (fun r => y r = 1), Sᶜ.filter (fun r => y r = 1))) ?_ ?_ ?_
    · intro y hy
      simp only [LHS, Finset.mem_filter] at hy
      have hyc := mem_boolCubeOn.mp hy.1
      simp only [RHS, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powerset]
      refine ⟨⟨Finset.filter_subset _ _, ?_⟩, Finset.filter_subset _ _⟩
      have hsum : ∑ r ∈ S, y r = ((S.filter (fun r => y r = 1)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro r _
        rcases hyc r with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum] at hy
      exact Nat.cast_injective hy.2
    · intro y1 hy1 y2 hy2 heq
      simp only [LHS, Finset.mem_filter] at hy1 hy2
      have hc1 := mem_boolCubeOn.mp hy1.1
      have hc2 := mem_boolCubeOn.mp hy2.1
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      ext r
      by_cases hr : r ∈ S
      · have hm : r ∈ S.filter (fun x => y1 x = 1) ↔ r ∈ S.filter (fun x => y2 x = 1) := by rw [h1]
        simp only [Finset.mem_filter, hr, true_and] at hm
        rcases hc1 r with ha | ha <;> rcases hc2 r with hb | hb <;> simp_all
      · have hrc : r ∈ Sᶜ := Finset.mem_compl.mpr hr
        have hm : r ∈ Sᶜ.filter (fun x => y1 x = 1) ↔ r ∈ Sᶜ.filter (fun x => y2 x = 1) := by rw [h2]
        simp only [Finset.mem_filter, hrc, true_and] at hm
        rcases hc1 r with ha | ha <;> rcases hc2 r with hb | hb <;> simp_all
    · intro p hp
      simp only [RHS, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powerset] at hp
      rcases hp with ⟨⟨hp1_sub, hp1_card⟩, hp2_sub⟩
      refine ⟨indVec (p.1 ∪ p.2), ?_, ?_⟩
      · simp only [LHS, Finset.mem_filter]
        refine ⟨indVec_mem_boolCubeOn _, ?_⟩
        rw [sum_indVec_eq_card]
        have hinter : S ∩ (p.1 ∪ p.2) = p.1 := by
          ext r; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hrS, h1 | h2⟩
            · exact h1
            · exact absurd hrS (Finset.mem_compl.mp (hp2_sub h2))
          · intro h1; exact ⟨hp1_sub h1, Or.inl h1⟩
        rw [hinter, hp1_card]
      · ext r
        · simp only [Finset.mem_filter, indVec, Finset.mem_union]
          constructor
          · rintro ⟨hrS, h⟩
            split_ifs at h with hmem
            · rcases hmem with h1 | h2
              · exact h1
              · exact absurd hrS (Finset.mem_compl.mp (hp2_sub h2))
            · norm_num at h
          · intro h1; exact ⟨hp1_sub h1, by simp [h1]⟩
        · simp only [Finset.mem_filter, indVec, Finset.mem_union]
          constructor
          · rintro ⟨hrSc, h⟩
            split_ifs at h with hmem
            · rcases hmem with h1 | h2
              · exact absurd (hp1_sub h1) (Finset.mem_compl.mp hrSc)
              · exact h2
            · norm_num at h
          · intro h2; exact ⟨hp2_sub h2, by simp [h2]⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powerset, Finset.card_compl]

/-- Flipping coordinates in `Q` is an involution on `boolCubeOn ι` that converts
`dot w y = t` into `∑_{r ∈ vecSupp w} z r = t + Q.card`. -/
lemma equal_mag_slice_card {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : IsSignVec w) (t : ℝ) :
    ((boolCubeOn ι).filter (fun y => dot w y = t)).card =
    if h : ∃ k : ℕ, t + ((negSupp w).card : ℝ) = (k : ℝ) then
      Nat.choose (vecSupp w).card (Classical.choose h) * 2 ^ (Fintype.card ι - (vecSupp w).card)
    else 0 := by
  let Q := negSupp w
  let S := vecSupp w
  let flip : (ι → ℝ) → (ι → ℝ) := fun y r => if r ∈ Q then 1 - y r else y r
  have hflip_inv : ∀ y, flip (flip y) = y := by
    intro y; ext r; by_cases h : r ∈ Q <;> simp [flip, h]
  have hflip_cube : ∀ y ∈ boolCubeOn ι, flip y ∈ boolCubeOn ι := by
    intro y hy; rw [mem_boolCubeOn] at hy ⊢; intro r
    by_cases h : r ∈ Q <;> rcases hy r with h0 | h1
    · simp [flip, h, h0]
    · simp [flip, h, h1]
    · simp [flip, h, h0]
    · simp [flip, h, h1]
  have hflip_sum : ∀ y : ι → ℝ, ∑ r ∈ S, flip y r = dot w y + (Q.card : ℝ) := by
    intro y
    have hQ_sub : Q ⊆ S := by
      intro r hr
      simp only [Q, negSupp, S, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      linarith
    have hdot_S : dot w y = ∑ r ∈ S, w r * y r := by
      unfold dot
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro r _ hr
      simp only [S, mem_vecSupp, not_not] at hr
      rw [hr, zero_mul]
    rw [hdot_S]
    have hQ_card : (Q.card : ℝ) = ∑ r ∈ S, if r ∈ Q then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ_sub]
    rw [hQ_card, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrne : w r ≠ 0 := mem_vecSupp.mp hr
    rcases hw r with hm1 | h0 | hp1
    · have hrQ : r ∈ Q := by simp [Q, negSupp, hm1]
      simp [flip, hrQ, hm1]; ring
    · exact absurd h0 hrne
    · have hrQ : r ∉ Q := by simp [Q, negSupp, hp1]; norm_num
      simp [flip, hrQ, hp1]
  -- Biject the slice with `{z ∈ boolCubeOn ι | ∑_{r ∈ S} z r = t + Q.card}`
  have hcard_eq : ((boolCubeOn ι).filter (fun y => dot w y = t)).card =
      ((boolCubeOn ι).filter (fun z => ∑ r ∈ S, z r = t + (Q.card : ℝ))).card := by
    refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hflip_cube y hy.1, by rw [hflip_sum, hy.2]⟩
    · intro y1 _ y2 _ heq
      have := congrArg flip heq
      simpa [hflip_inv] using this
    · intro z hz
      simp only [Finset.mem_filter] at hz
      refine ⟨flip z, ?_, hflip_inv z⟩
      simp only [Finset.mem_filter]
      refine ⟨hflip_cube z hz.1, ?_⟩
      have h := hflip_sum (flip z)
      rw [hflip_inv] at h
      linarith [hz.2]
  rw [hcard_eq]
  split_ifs with h
  · have hch : t + (Q.card : ℝ) = ((Classical.choose h : ℕ) : ℝ) := Classical.choose_spec h
    have hset : (boolCubeOn ι).filter (fun z => ∑ r ∈ S, z r = t + (Q.card : ℝ)) =
        (boolCubeOn ι).filter (fun z => ∑ r ∈ S, z r = ((Classical.choose h : ℕ) : ℝ)) := by
      congr 1; ext z; constructor <;> (intro heq; linarith)
    rw [hset]
    exact boolCubeOn_weight_card S _
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hsum
    have hzc := mem_boolCubeOn.mp hz
    have hnat : ∑ r ∈ S, z r = ((S.filter (fun r => z r = 1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro r _
      rcases hzc r with h0 | h1; · simp [h0]
      · simp [h1]
    rw [hnat] at hsum
    exact h ⟨(S.filter (fun r => z r = 1)).card, hsum.symm⟩

/-- Central binomial bound for `s ≥ 7`: `128 * Nat.choose s k ≤ 35 * 2 ^ s`. -/
lemma choose_le_35_128_of_ge_7 : ∀ s : ℕ, 7 ≤ s → ∀ k : ℕ, 128 * Nat.choose s k ≤ 35 * 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro k
    by_cases hk : k ≤ 7
    · interval_cases k <;> decide
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ m hm ih =>
    intro k
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one]
      have h1 : 2 ^ 7 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2 : ℕ) ^ 7 = 128 := by norm_num
      omega
    | succ k' =>
      rw [Nat.choose_succ_succ, mul_add, pow_succ]
      have h1 := ih k'
      have h2 := ih (k' + 1)
      change 128 * m.choose k' + 128 * m.choose (k' + 1) ≤ 35 * (2 ^ m * 2)
      omega

/-- **4-Tier Affine Hyperplane Density Classification:**
For any nonzero `v : ι → ℝ` and `t : ℝ`, let `H = (boolCubeOn ι).filter (fun y => dot v y = t)`.
Then one of four mutually exhaustive cases holds:
1. Density `1/2`: `2 * H.card = 2 ^ |ι|` and `(vecSupp v).card ∈ {1, 2}`.
2. Density `3/8`: `8 * H.card = 3 * 2 ^ |ι|`, and `v = c • w` for `c ≠ 0`, `IsSignVec w`,
   with `((vecSupp w).card, k) ∈ {(3,1), (3,2), (4,2)}` and `t = c * (k - (negSupp w).card)`.
3. Density `5/16`: `16 * H.card = 5 * 2 ^ |ι|`, and `v = c • w` for `c ≠ 0`, `IsSignVec w`,
   with `((vecSupp w).card, k) ∈ {(5,2), (5,3), (6,3)}` and `t = c * (k - (negSupp w).card)`.
4. Density `≤ 35/128`: `128 * H.card ≤ 35 * 2 ^ |ι|`. -/
theorem affine_slice_density_classification {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (hv : v ≠ 0) (t : ℝ) :
    let H := (boolCubeOn ι).filter (fun y => dot v y = t)
    (2 * H.card = 2 ^ Fintype.card ι ∧ ((vecSupp v).card = 1 ∨ (vecSupp v).card = 2)) ∨
    (8 * H.card = 3 * 2 ^ Fintype.card ι ∧ ∃ (c : ℝ) (w : ι → ℝ) (k : ℕ),
      c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
      t = c * ((k : ℝ) - ((negSupp w).card : ℝ)) ∧
      (((vecSupp w).card = 3 ∧ (k = 1 ∨ k = 2)) ∨ ((vecSupp w).card = 4 ∧ k = 2))) ∨
    (16 * H.card = 5 * 2 ^ Fintype.card ι ∧ ∃ (c : ℝ) (w : ι → ℝ) (k : ℕ),
      c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
      t = c * ((k : ℝ) - ((negSupp w).card : ℝ)) ∧
      (((vecSupp w).card = 5 ∧ (k = 2 ∨ k = 3)) ∨ ((vecSupp w).card = 6 ∧ k = 3))) ∨
    (128 * H.card ≤ 35 * 2 ^ Fintype.card ι) := by
  intro H
  -- Check if v has unequal magnitudes on its support
  by_cases huneq : ∃ a b : ι, a ≠ b ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v a ≠ v b ∧ v a + v b ≠ 0
  · obtain ⟨a, b, hab, ha, hb, hne, hadd⟩ := huneq
    right; right; right
    have hq := unequal_mag_affine_le_quarter v t hab ha hb hne hadd
    dsimp only [H]; omega
  · -- Equal magnitudes on vecSupp v: pick a ∈ vecSupp v and set c = |v a| > 0
    have hne_supp : (vecSupp v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      apply hv; ext r
      simp only [Pi.zero_apply]
      by_cases hr : v r = 0
      · exact hr
      · exfalso
        have hm : r ∈ vecSupp v := mem_vecSupp.mpr hr
        rw [hem] at hm; exact Finset.notMem_empty r hm
    obtain ⟨a0, ha0⟩ := hne_supp
    have ha0_ne : v a0 ≠ 0 := mem_vecSupp.mp ha0
    let c : ℝ := v a0
    have hc : c ≠ 0 := ha0_ne
    let w : ι → ℝ := fun r => v r / c
    have hw_sign : IsSignVec w := by
      intro r
      by_cases hr : v r = 0
      · right; left; simp [w, hr]
      · by_cases hra : r = a0
        · right; right; subst hra; simp [w, c, div_self hc]
        · push_neg at huneq
          have h := huneq a0 r (Ne.symm hra) ha0_ne hr
          by_cases heq : v a0 = v r
          · right; right; simp [w, c, ← heq, div_self hc]
          · left
            have hadd := h heq
            have hvr : v r = -c := by linarith
            simp [w, hvr, neg_div, div_self hc]
    have hv_eq : v = c • w := by
      ext r; simp only [Pi.smul_apply, smul_eq_mul, w]; field_simp [hc]
    have hsupp_eq : vecSupp w = vecSupp v := by
      ext r; simp [mem_vecSupp, w, div_ne_zero_iff, hc]
    have hH_eq : H = (boolCubeOn ι).filter (fun y => dot w y = t / c) := by
      ext y; simp only [H, Finset.mem_filter]
      constructor
      · rintro ⟨hy, hdot⟩
        refine ⟨hy, ?_⟩
        rw [hv_eq] at hdot
        have hlin : dot (c • w) y = c * dot w y := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
        rw [hlin] at hdot
        rw [eq_div_iff hc, mul_comm]; exact hdot
      · rintro ⟨hy, hdot⟩
        refine ⟨hy, ?_⟩
        rw [hv_eq]
        have hlin : dot (c • w) y = c * dot w y := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
        rw [hlin, hdot]; field_simp [hc]
    have hcard := equal_mag_slice_card hw_sign (t / c)
    rw [← hH_eq] at hcard
    split_ifs at hcard with hk
    · set k := Classical.choose hk
      have hk_spec : t / c + ((negSupp w).card : ℝ) = (k : ℝ) := Classical.choose_spec hk
      have ht_eq : t = c * ((k : ℝ) - ((negSupp w).card : ℝ)) := by
        have h1 : t / c = (k : ℝ) - ((negSupp w).card : ℝ) := by linarith
        rw [← h1]; field_simp [hc]
      set s := (vecSupp w).card with hs_def
      have hs_le : s ≤ Fintype.card ι := Finset.card_le_univ _
      have hpow : 2 ^ Fintype.card ι = 2 ^ s * 2 ^ (Fintype.card ι - s) := by
        rw [← pow_add, Nat.add_sub_of_le hs_le]
      -- Case split on s ∈ {0, 1, 2, 3, 4, 5, 6} or s ≥ 7
      by_cases hs7 : 7 ≤ s
      · right; right; right
        rw [hcard, hpow]
        have hch := choose_le_35_128_of_ge_7 s hs7 k
        calc 128 * (Nat.choose s k * 2 ^ (Fintype.card ι - s))
            = (128 * Nat.choose s k) * 2 ^ (Fintype.card ι - s) := by ring
          _ ≤ (35 * 2 ^ s) * 2 ^ (Fintype.card ι - s) := Nat.mul_le_mul_right _ hch
          _ = 35 * (2 ^ s * 2 ^ (Fintype.card ι - s)) := by ring
      · have hs_pos : 1 ≤ s := by
          rw [hs_def, hsupp_eq]; exact Finset.card_pos.mpr ⟨a0, ha0⟩
        by_cases hk_gt : s < k
        · right; right; right
          rw [hcard, Nat.choose_eq_zero_of_lt hk_gt]; simp
        · have hsupp_card : (vecSupp v).card = s := by rw [← hsupp_eq, hs_def]
          interval_cases s
          · -- s = 1
            interval_cases k
            · left; refine ⟨?_, Or.inl hsupp_card⟩; rw [hcard, hpow]; simp [Nat.choose]
            · left; refine ⟨?_, Or.inl hsupp_card⟩; rw [hcard, hpow]; simp [Nat.choose]
          · -- s = 2
            interval_cases k
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · left; refine ⟨?_, Or.inr hsupp_card⟩; rw [hcard, hpow]; simp [Nat.choose]; ring
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
          · -- s = 3
            interval_cases k
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; left; refine ⟨?_, c, w, 1, hc, hw_sign, hv_eq, ht_eq, Or.inl ⟨hs_def.symm, Or.inl rfl⟩⟩
              rw [hcard, hpow]; simp [Nat.choose]; ring
            · right; left; refine ⟨?_, c, w, 2, hc, hw_sign, hv_eq, ht_eq, Or.inl ⟨hs_def.symm, Or.inr rfl⟩⟩
              rw [hcard, hpow]; simp [Nat.choose]; ring
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
          · -- s = 4
            interval_cases k
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; left; refine ⟨?_, c, w, 2, hc, hw_sign, hv_eq, ht_eq, Or.inr ⟨hs_def.symm, rfl⟩⟩
              rw [hcard, hpow]; have : Nat.choose 4 2 = 6 := by decide
              rw [this]; ring
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
          · -- s = 5
            interval_cases k
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; left; refine ⟨?_, c, w, 2, hc, hw_sign, hv_eq, ht_eq, Or.inl ⟨hs_def.symm, Or.inl rfl⟩⟩
              rw [hcard, hpow]; have : Nat.choose 5 2 = 10 := by decide
              rw [this]; ring
            · right; right; left; refine ⟨?_, c, w, 3, hc, hw_sign, hv_eq, ht_eq, Or.inl ⟨hs_def.symm, Or.inr rfl⟩⟩
              rw [hcard, hpow]; have : Nat.choose 5 3 = 10 := by decide
              rw [this]; ring
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
          · -- s = 6
            interval_cases k
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; have : Nat.choose 6 2 = 15 := by decide
              rw [this]; omega
            · right; right; left; refine ⟨?_, c, w, 3, hc, hw_sign, hv_eq, ht_eq, Or.inr ⟨hs_def.symm, rfl⟩⟩
              rw [hcard, hpow]; have : Nat.choose 6 3 = 20 := by decide
              rw [this]; ring
            · right; right; right; rw [hcard, hpow]; have : Nat.choose 6 4 = 15 := by decide
              rw [this]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
            · right; right; right; rw [hcard, hpow]; simp [Nat.choose]; omega
    · right; right; right; rw [hcard]; simp

/-! ### Pairwise Equal-Magnitude Overlap Formula -/

/-- Exact integer numerator of the pairwise overlap of two equal-magnitude slices
with support sizes `s1, s2`, targets `k1, k2`, agreeing overlap `e`, and disagreeing overlap `d`. -/
def overlapNum (s1 k1 s2 k2 e d : ℕ) : ℕ :=
  let a := s1 - (e + d)
  let b := s2 - (e + d)
  ∑ xE ∈ Finset.range (e + 1), ∑ xD ∈ Finset.range (d + 1),
    if xE + xD ≤ k1 ∧ xE + (d - xD) ≤ k2 then
      Nat.choose e xE * Nat.choose d xD *
      Nat.choose a (k1 - (xE + xD)) * Nat.choose b (k2 - (xE + (d - xD)))
    else 0

/-- **Exact Pairwise Overlap Formula:**
For any two `{-1, 0, 1}` vectors `w1, w2 : ι → ℝ`, let `S1 = vecSupp w1`, `S2 = vecSupp w2`,
`E = (S1 ∩ S2).filter (fun r => w1 r = w2 r)`, `D = (S1 ∩ S2).filter (fun r => w1 r = -w2 r)`,
`s1 = S1.card`, `s2 = S2.card`, `e = E.card`, `d = D.card`.
Then the intersection of `{y ∈ boolCubeOn ι | dot w1 y = k1 - q1}` and
`{y ∈ boolCubeOn ι | dot w2 y = k2 - q2}` has cardinality
`overlapNum s1 k1 s2 k2 e d * 2 ^ (Fintype.card ι - (s1 + s2 - (e + d)))`. -/
theorem equal_mag_overlap_card_eq {ι : Type*} [Fintype ι]
    {w1 w2 : ι → ℝ} (hw1 : IsSignVec w1) (hw2 : IsSignVec w2) (k1 k2 : ℕ) :
    let S1 := vecSupp w1
    let S2 := vecSupp w2
    let E := (S1 ∩ S2).filter (fun r => w1 r = w2 r)
    let D := (S1 ∩ S2).filter (fun r => w1 r = -w2 r)
    let H1 := (boolCubeOn ι).filter (fun y => dot w1 y = (k1 : ℝ) - ((negSupp w1).card : ℝ))
    let H2 := (boolCubeOn ι).filter (fun y => dot w2 y = (k2 : ℝ) - ((negSupp w2).card : ℝ))
    (H1 ∩ H2).card =
      overlapNum S1.card k1 S2.card k2 E.card D.card *
      2 ^ (Fintype.card ι - (S1.card + S2.card - (E.card + D.card))) := by
  intro S1 S2 E D H1 H2
  let A := S1 \ S2
  let B := S2 \ S1
  let U := S1 ∪ S2
  -- Disjoint decomposition S1 ∩ S2 = E ∪ D
  have hED_disj : Disjoint E D := by
    rw [Finset.disjoint_left]
    intro r hrE hrD
    simp only [E, D, Finset.mem_filter, Finset.mem_inter] at hrE hrD
    have hne : w1 r ≠ 0 := mem_vecSupp.mp hrE.1.1
    have : w1 r = 0 := by linarith [hrE.2, hrD.2]
    exact hne this
  have hED_union : E ∪ D = S1 ∩ S2 := by
    ext r; simp only [E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_inter, mem_vecSupp]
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
  have hI_card : (S1 ∩ S2).card = E.card + D.card := by
    rw [← hED_union, Finset.card_union_of_disjoint hED_disj]
  have hA_card : A.card = S1.card - (E.card + D.card) := by
    have : A = S1 \ (S1 ∩ S2) := by ext r; simp [A]
    rw [this, Finset.card_sdiff Finset.inter_subset_left, hI_card]
  have hB_card : B.card = S2.card - (E.card + D.card) := by
    have : B = S2 \ (S1 ∩ S2) := by ext r; simp [B]
    rw [this, Finset.card_sdiff Finset.inter_subset_right, hI_card]
  have hU_card : U.card = S1.card + S2.card - (E.card + D.card) := by
    rw [← hI_card]; exact Finset.card_union S1 S2
  -- Define coordinate flip z_r: for r ∈ S1, flip iff w1 r = -1; for r ∈ B, flip iff w2 r = -1; else identity
  let Qflip : Finset ι := (negSupp w1) ∪ (B ∩ negSupp w2)
  let flip : (ι → ℝ) → (ι → ℝ) := fun y r => if r ∈ Qflip then 1 - y r else y r
  have hflip_inv : ∀ y, flip (flip y) = y := by
    intro y; ext r; by_cases h : r ∈ Qflip <;> simp [flip, h]
  have hflip_cube : ∀ y ∈ boolCubeOn ι, flip y ∈ boolCubeOn ι := by
    intro y hy; rw [mem_boolCubeOn] at hy ⊢; intro r
    by_cases h : r ∈ Qflip <;> rcases hy r with h0 | h1
    · simp [flip, h, h0]
    · simp [flip, h, h1]
    · simp [flip, h, h0]
    · simp [flip, h, h1]
  -- On S1: flip y r agrees with flipping negSupp w1
  have hsum1 : ∀ y : ι → ℝ,
      ∑ r ∈ A, flip y r + ∑ r ∈ E, flip y r + ∑ r ∈ D, flip y r =
      dot w1 y + ((negSupp w1).card : ℝ) := by
    intro y
    have hS1_eq : S1 = A ∪ (E ∪ D) := by rw [hED_union]; exact (Finset.sdiff_union_inter S1 S2).symm
    have hAE_disj : Disjoint A (E ∪ D) := by rw [hED_union]; exact Finset.disjoint_sdiff_inter S1 S2
    have hsumS1 : ∑ r ∈ A, flip y r + ∑ r ∈ E, flip y r + ∑ r ∈ D, flip y r = ∑ r ∈ S1, flip y r := by
      rw [hS1_eq, Finset.sum_union hAE_disj, Finset.sum_union hED_disj]; ring
    rw [hsumS1]
    have hQ1_sub : negSupp w1 ⊆ S1 := by
      intro r hr; simp only [negSupp, S1, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; linarith
    have hdot1 : dot w1 y = ∑ r ∈ S1, w1 r * y r := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S1)]
      intro r _ hr; simp only [S1, mem_vecSupp, not_not] at hr; rw [hr, zero_mul]
    rw [hdot1]
    have hQc : ((negSupp w1).card : ℝ) = ∑ r ∈ S1, if r ∈ negSupp w1 then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ1_sub]
    rw [hQc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have hrnB : r ∉ B := by simp [B, hr]
    have hrQ : r ∈ Qflip ↔ r ∈ negSupp w1 := by simp [Qflip, hrnB]
    have hrne : w1 r ≠ 0 := mem_vecSupp.mp hr
    rcases hw1 r with hm1 | h0 | hp1
    · have h1 : r ∈ negSupp w1 := by simp [negSupp, hm1]
      simp [flip, hrQ.mpr h1, h1, hm1]; ring
    · exact absurd h0 hrne
    · have h1 : r ∉ negSupp w1 := by simp [negSupp, hp1]; norm_num
      simp [flip, mt hrQ.mp h1, h1, hp1]
  -- On S2: ∑_B z + ∑_E z + ∑_D (1 - z) = dot w2 y + |negSupp w2|
  have hsum2 : ∀ y : ι → ℝ,
      ∑ r ∈ B, flip y r + ∑ r ∈ E, flip y r + ∑ r ∈ D, (1 - flip y r) =
      dot w2 y + ((negSupp w2).card : ℝ) := by
    intro y
    have hS2_eq : S2 = B ∪ (E ∪ D) := by
      rw [hED_union]; ext r; simp [B]; tauto
    have hBE_disj : Disjoint B (E ∪ D) := by
      rw [hED_union, Finset.disjoint_left]; intro r hrB hrI
      simp only [B, Finset.mem_sdiff, Finset.mem_inter] at hrB hrI; exact hrB.2 hrI.1
    have hQ2_sub : negSupp w2 ⊆ S2 := by
      intro r hr; simp only [negSupp, S2, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; linarith
    have hdot2 : dot w2 y = ∑ r ∈ S2, w2 r * y r := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2)]
      intro r _ hr; simp only [S2, mem_vecSupp, not_not] at hr; rw [hr, zero_mul]
    rw [hdot2]
    have hQc : ((negSupp w2).card : ℝ) = ∑ r ∈ S2, if r ∈ negSupp w2 then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQ2_sub]
    rw [hQc, ← Finset.sum_add_distrib, hS2_eq, Finset.sum_union hBE_disj, Finset.sum_union hED_disj]
    have hB_eq : ∑ r ∈ B, flip y r = ∑ r ∈ B, (w2 r * y r + if r ∈ negSupp w2 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro r hr
      have hrS2 : r ∈ S2 := (Finset.mem_sdiff.mp hr).1
      have hrnS1 : r ∉ S1 := (Finset.mem_sdiff.mp hr).2
      have hrnQ1 : r ∉ negSupp w1 := fun h => hrnS1 (by simp only [negSupp, S1, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; linarith)
      have hrQ : r ∈ Qflip ↔ r ∈ negSupp w2 := by simp [Qflip, hrnQ1, hr]
      have hrne : w2 r ≠ 0 := mem_vecSupp.mp hrS2
      rcases hw2 r with hm2 | h0 | hp2
      · have h2 : r ∈ negSupp w2 := by simp [negSupp, hm2]
        simp [flip, hrQ.mpr h2, h2, hm2]; ring
      · exact absurd h0 hrne
      · have h2 : r ∉ negSupp w2 := by simp [negSupp, hp2]; norm_num
        simp [flip, mt hrQ.mp h2, h2, hp2]
    have hE_eq : ∑ r ∈ E, flip y r = ∑ r ∈ E, (w2 r * y r + if r ∈ negSupp w2 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro r hr
      simp only [E, Finset.mem_filter, Finset.mem_inter] at hr
      have hrnB : r ∉ B := by simp [B, hr.1.1]
      have hrQ : r ∈ Qflip ↔ r ∈ negSupp w1 := by simp [Qflip, hrnB]
      have hrne : w2 r ≠ 0 := mem_vecSupp.mp hr.1.2
      rcases hw2 r with hm2 | h0 | hp2
      · have h2 : r ∈ negSupp w2 := by simp [negSupp, hm2]
        have h1 : r ∈ negSupp w1 := by simp [negSupp, hr.2, hm2]
        simp [flip, hrQ.mpr h1, h2, hm2]; ring
      · exact absurd h0 hrne
      · have h2 : r ∉ negSupp w2 := by simp [negSupp, hp2]; norm_num
        have h1 : r ∉ negSupp w1 := by simp [negSupp, hr.2, hp2]; norm_num
        simp [flip, mt hrQ.mp h1, h2, hp2]
    have hD_eq : ∑ r ∈ D, (1 - flip y r) = ∑ r ∈ D, (w2 r * y r + if r ∈ negSupp w2 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro r hr
      simp only [D, Finset.mem_filter, Finset.mem_inter] at hr
      have hrnB : r ∉ B := by simp [B, hr.1.1]
      have hrQ : r ∈ Qflip ↔ r ∈ negSupp w1 := by simp [Qflip, hrnB]
      have hrne : w2 r ≠ 0 := mem_vecSupp.mp hr.1.2
      rcases hw2 r with hm2 | h0 | hp2
      · have h2 : r ∈ negSupp w2 := by simp [negSupp, hm2]
        have h1 : r ∉ negSupp w1 := by simp [negSupp, hr.2, hm2]; norm_num
        simp [flip, mt hrQ.mp h1, h2, hm2]; ring
      · exact absurd h0 hrne
      · have h2 : r ∉ negSupp w2 := by simp [negSupp, hp2]; norm_num
        have h1 : r ∈ negSupp w1 := by simp [negSupp, hr.2, hp2]
        simp [flip, hrQ.mpr h1, h2, hp2]
    rw [hB_eq, hE_eq, hD_eq]; ring
  -- Biject H1 ∩ H2 with the flipped set Z
  let Z := (boolCubeOn ι).filter (fun z =>
    ∑ r ∈ A, z r + ∑ r ∈ E, z r + ∑ r ∈ D, z r = (k1 : ℝ) ∧
    ∑ r ∈ B, z r + ∑ r ∈ E, z r + ((D.card : ℝ) - ∑ r ∈ D, z r) = (k2 : ℝ))
  have hcard_Z : (H1 ∩ H2).card = Z.card := by
    refine Finset.card_bij (fun y _ => flip y) ?_ ?_ ?_
    · intro y hy
      simp only [H1, H2, Z, Finset.mem_inter, Finset.mem_filter] at hy ⊢
      refine ⟨hflip_cube y hy.1.1, ?_, ?_⟩
      · rw [hsum1, hy.1.2]; ring
      · have h := hsum2 y
        have hDsub : ∑ r ∈ D, (1 - flip y r) = (D.card : ℝ) - ∑ r ∈ D, flip y r := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hDsub] at h; linarith [hy.2.2]
    · intro y1 _ y2 _ heq
      have := congrArg flip heq; simpa [hflip_inv] using this
    · intro z hz
      simp only [H1, H2, Z, Finset.mem_inter, Finset.mem_filter] at hz ⊢
      refine ⟨flip z, ⟨⟨hflip_cube z hz.1, ?_⟩, ⟨hflip_cube z hz.1, ?_⟩⟩, hflip_inv z⟩
      · have h := hsum1 (flip z); rw [hflip_inv] at h; linarith [hz.2.1]
      · have h := hsum2 (flip z); rw [hflip_inv] at h
        have hDsub : ∑ r ∈ D, (1 - z r) = (D.card : ℝ) - ∑ r ∈ D, z r := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hDsub] at h; linarith [hz.2.2]
  rw [hcard_Z]
  -- Partition Z by (xE, xD) = (wt on E, wt on D)
  -- Equivalently, biject Z with the disjoint union over (xE, xD) of
  -- (E.powersetCard xE) × (D.powersetCard xD) × (A.powersetCard (k1 - xE - xD)) × (B.powersetCard (k2 - xE - (d - xD))) × Uᶜ.powerset
  let P := (Finset.range (E.card + 1) ×ˢ Finset.range (D.card + 1)).filter
    (fun p => p.1 + p.2 ≤ k1 ∧ p.1 + (D.card - p.2) ≤ k2)
  let fiber : ℕ × ℕ → Finset (ι → ℝ) := fun p =>
    Z.filter (fun z => ∑ r ∈ E, z r = (p.1 : ℝ) ∧ ∑ r ∈ D, z r = (p.2 : ℝ))
  have hZ_eq : Z = P.biUnion fiber := by
    ext z; simp only [Finset.mem_biUnion, P, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · intro hz
      have hzc := mem_boolCubeOn.mp (Finset.mem_filter.mp hz).1
      have hcond := (Finset.mem_filter.mp hz).2
      have hsum_nat : ∀ T : Finset ι, ∑ r ∈ T, z r = ((T.filter (fun r => z r = 1)).card : ℝ) := by
        intro T; rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro r _
        rcases hzc r with h0 | h1
        · simp [h0]
        · simp [h1]
      set xE := (E.filter (fun r => z r = 1)).card
      set xD := (D.filter (fun r => z r = 1)).card
      set xA := (A.filter (fun r => z r = 1)).card
      set xB := (B.filter (fun r => z r = 1)).card
      have hxE_le : xE ≤ E.card := Finset.card_filter_le _ _
      have hxD_le : xD ≤ D.card := Finset.card_filter_le _ _
      have h1_nat : xA + xE + xD = k1 := by
        have h := hcond.1; rw [hsum_nat A, hsum_nat E, hsum_nat D] at h
        have h' : ((xA + xE + xD : ℕ) : ℝ) = (k1 : ℝ) := by push_cast; exact h
        exact Nat.cast_injective h'
      have h2_nat : xB + xE + (D.card - xD) = k2 := by
        have h := hcond.2; rw [hsum_nat B, hsum_nat E, hsum_nat D] at h
        have hDcast : ((D.card - xD : ℕ) : ℝ) = (D.card : ℝ) - (xD : ℝ) := Nat.cast_sub hxD_le
        have h' : ((xB + xE + (D.card - xD) : ℕ) : ℝ) = (k2 : ℝ) := by push_cast; rw [hDcast]; exact h
        exact Nat.cast_injective h'
      refine ⟨(xE, xD), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, hz, hsum_nat E, hsum_nat D⟩
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hdisj_fib : (P : Set (ℕ × ℕ)).PairwiseDisjoint fiber := by
    intro p1 _ p2 _ hne
    change Disjoint (fiber p1) (fiber p2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [fiber, Finset.mem_filter] at hz1 hz2
    apply hne; ext
    · exact Nat.cast_injective (hz1.2.1.symm.trans hz2.2.1)
    · exact Nat.cast_injective (hz1.2.2.symm.trans hz2.2.2)
  rw [hZ_eq, Finset.card_biUnion hdisj_fib]
  -- Compute each fiber's cardinality
  have hfib_card : ∀ p ∈ P, (fiber p).card =
      Nat.choose E.card p.1 * Nat.choose D.card p.2 *
      Nat.choose A.card (k1 - (p.1 + p.2)) * Nat.choose B.card (k2 - (p.1 + (D.card - p.2))) *
      2 ^ (Fintype.card ι - U.card) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hp1_lt, hp2_lt⟩, hp_k1, hp_k2⟩
    let kA := k1 - (p.1 + p.2)
    let kB := k2 - (p.1 + (D.card - p.2))
    let Tset := (((E.powersetCard p.1 ×ˢ D.powersetCard p.2) ×ˢ
      A.powersetCard kA) ×ˢ B.powersetCard kB) ×ˢ Uᶜ.powerset
    have hbij : (fiber p).card = Tset.card := by
      -- Disjointness facts among A, B, E, D, Uᶜ
      have hAB : Disjoint A B := by rw [Finset.disjoint_left]; intro r h1 h2; simp [A, B] at h1 h2; exact h1.2 h2.1
      have hAE : Disjoint A E := by rw [Finset.disjoint_left]; intro r h1 h2; simp [A, E] at h1 h2; exact h1.2 h2.1.2
      have hAD : Disjoint A D := by rw [Finset.disjoint_left]; intro r h1 h2; simp [A, D] at h1 h2; exact h1.2 h2.1.2
      have hBE : Disjoint B E := by rw [Finset.disjoint_left]; intro r h1 h2; simp [B, E] at h1 h2; exact h1.2 h2.1.1
      have hBD : Disjoint B D := by rw [Finset.disjoint_left]; intro r h1 h2; simp [B, D] at h1 h2; exact h1.2 h2.1.1
      have hAU : A ⊆ U := fun r hr => Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1
      have hBU : B ⊆ U := fun r hr => Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1
      have hEU : E ⊆ U := fun r hr => Finset.mem_union_left _ (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).1
      have hDU : D ⊆ U := fun r hr => Finset.mem_union_left _ (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).1
      have hU_part : ∀ r : ι, r ∈ E ∨ r ∈ D ∨ r ∈ A ∨ r ∈ B ∨ r ∈ Uᶜ := by
        intro r
        by_cases hU : r ∈ U
        · by_cases h1 : r ∈ S1 <;> by_cases h2 : r ∈ S2
          · have hI : r ∈ E ∪ D := by rw [hED_union]; exact Finset.mem_inter.mpr ⟨h1, h2⟩
            rcases Finset.mem_union.mp hI with hE | hD
            · exact Or.inl hE
            · exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h1, h2⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h2, h1⟩))))
          · simp [U, h1, h2] at hU
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_compl.mpr hU))))
      let fset : (ι → ℝ) → Finset ι → Finset ι := fun z X => X.filter (fun r => z r = 1)
      refine Finset.card_bij (fun z _ => ((((fset z E, fset z D), fset z A), fset z B), fset z Uᶜ)) ?_ ?_ ?_
      · intro z hz
        simp only [fiber, Z, Finset.mem_filter] at hz
        have hzc := mem_boolCubeOn.mp hz.1.1
        have hsum_nat : ∀ X : Finset ι, ∑ r ∈ X, z r = ((fset z X).card : ℝ) := by
          intro X; simp only [fset, Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_congr rfl; intro r _
          rcases hzc r with h0 | h1
          · simp [h0]
          · simp [h1]
        simp only [Tset, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powerset]
        have hE_c : (fset z E).card = p.1 := Nat.cast_injective (by rw [← hsum_nat E]; exact hz.2.1)
        have hD_c : (fset z D).card = p.2 := Nat.cast_injective (by rw [← hsum_nat D]; exact hz.2.2)
        have hA_c : (fset z A).card = kA := by
          have h := hz.1.2.1; rw [hsum_nat A, hsum_nat E, hsum_nat D, hE_c, hD_c] at h
          have h' : (((fset z A).card + p.1 + p.2 : ℕ) : ℝ) = (k1 : ℝ) := by push_cast; exact h
          have hnat : (fset z A).card + p.1 + p.2 = k1 := Nat.cast_injective h'
          omega
        have hB_c : (fset z B).card = kB := by
          have h := hz.1.2.2; rw [hsum_nat B, hsum_nat E, hsum_nat D, hE_c, hD_c] at h
          have hDcast : ((D.card - p.2 : ℕ) : ℝ) = (D.card : ℝ) - (p.2 : ℝ) := Nat.cast_sub (by omega)
          have h' : (((fset z B).card + p.1 + (D.card - p.2) : ℕ) : ℝ) = (k2 : ℝ) := by push_cast; rw [hDcast]; exact h
          have hnat : (fset z B).card + p.1 + (D.card - p.2) = k2 := Nat.cast_injective h'
          omega
        exact ⟨⟨⟨⟨⟨Finset.filter_subset _ _, hE_c⟩, ⟨Finset.filter_subset _ _, hD_c⟩⟩,
          ⟨Finset.filter_subset _ _, hA_c⟩⟩, ⟨Finset.filter_subset _ _, hB_c⟩⟩, Finset.filter_subset _ _⟩
      · intro z1 hz1 z2 hz2 heq
        simp only [fiber, Z, Finset.mem_filter] at hz1 hz2
        have hc1 := mem_boolCubeOn.mp hz1.1.1
        have hc2 := mem_boolCubeOn.mp hz2.1.1
        have hUc : fset z1 Uᶜ = fset z2 Uᶜ := congrArg Prod.snd heq
        have hB' : fset z1 B = fset z2 B := congrArg (fun t => t.1.2) heq
        have hA' : fset z1 A = fset z2 A := congrArg (fun t => t.1.1.2) heq
        have hD' : fset z1 D = fset z2 D := congrArg (fun t => t.1.1.1.2) heq
        have hE' : fset z1 E = fset z2 E := congrArg (fun t => t.1.1.1.1) heq
        have hagree : ∀ X : Finset ι, fset z1 X = fset z2 X → ∀ r ∈ X, z1 r = z2 r := by
          intro X hX r hr
          have hm : r ∈ fset z1 X ↔ r ∈ fset z2 X := by rw [hX]
          simp only [fset, Finset.mem_filter, hr, true_and] at hm
          rcases hc1 r with ha | ha <;> rcases hc2 r with hb | hb <;> simp_all
        ext r
        rcases hU_part r with h | h | h | h | h
        · exact hagree E hE' r h
        · exact hagree D hD' r h
        · exact hagree A hA' r h
        · exact hagree B hB' r h
        · exact hagree Uᶜ hUc r h
      · rintro ⟨⟨⟨⟨tE, tD⟩, tA⟩, tB⟩, tC⟩ ht
        simp only [Tset, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powerset] at ht
        rcases ht with ⟨⟨⟨⟨⟨htE_s, htE_c⟩, ⟨htD_s, htD_c⟩⟩, ⟨htA_s, htA_c⟩⟩, ⟨htB_s, htB_c⟩⟩, htC_s⟩
        let tAll := tE ∪ tD ∪ tA ∪ tB ∪ tC
        -- Helper to show X ∩ tAll = tX for each of the 5 parts
        have hE_int : E ∩ tAll = tE := by
          ext r; simp only [Finset.mem_inter, tAll, Finset.mem_union]
          constructor
          · rintro ⟨hrE, ((((h | h) | h) | h) | h)⟩
            · exact h
            · exact absurd (htD_s h) (Finset.disjoint_left.mp hED_disj hrE)
            · exact absurd hrE (Finset.disjoint_left.mp hAE (htA_s h))
            · exact absurd hrE (Finset.disjoint_left.mp hBE (htB_s h))
            · exact absurd (hEU hrE) (Finset.mem_compl.mp (htC_s h))
          · intro h; exact ⟨htE_s h, Or.inl (Or.inl (Or.inl (Or.inl h)))⟩
        have hD_int : D ∩ tAll = tD := by
          ext r; simp only [Finset.mem_inter, tAll, Finset.mem_union]
          constructor
          · rintro ⟨hrD, ((((h | h) | h) | h) | h)⟩
            · exact absurd hrD (Finset.disjoint_left.mp hED_disj (htE_s h))
            · exact h
            · exact absurd hrD (Finset.disjoint_left.mp hAD (htA_s h))
            · exact absurd hrD (Finset.disjoint_left.mp hBD (htB_s h))
            · exact absurd (hDU hrD) (Finset.mem_compl.mp (htC_s h))
          · intro h; exact ⟨htD_s h, Or.inl (Or.inl (Or.inl (Or.inr h)))⟩
        have hA_int : A ∩ tAll = tA := by
          ext r; simp only [Finset.mem_inter, tAll, Finset.mem_union]
          constructor
          · rintro ⟨hrA, ((((h | h) | h) | h) | h)⟩
            · exact absurd (htE_s h) (Finset.disjoint_left.mp hAE hrA)
            · exact absurd (htD_s h) (Finset.disjoint_left.mp hAD hrA)
            · exact h
            · exact absurd (htB_s h) (Finset.disjoint_left.mp hAB hrA)
            · exact absurd (hAU hrA) (Finset.mem_compl.mp (htC_s h))
          · intro h; exact ⟨htA_s h, Or.inl (Or.inl (Or.inr h))⟩
        have hB_int : B ∩ tAll = tB := by
          ext r; simp only [Finset.mem_inter, tAll, Finset.mem_union]
          constructor
          · rintro ⟨hrB, ((((h | h) | h) | h) | h)⟩
            · exact absurd (htE_s h) (Finset.disjoint_left.mp hBE hrB)
            · exact absurd (htD_s h) (Finset.disjoint_left.mp hBD hrB)
            · exact absurd hrB (Finset.disjoint_left.mp hAB (htA_s h))
            · exact h
            · exact absurd (hBU hrB) (Finset.mem_compl.mp (htC_s h))
          · intro h; exact ⟨htB_s h, Or.inl (Or.inr h)⟩
        have hC_int : Uᶜ ∩ tAll = tC := by
          ext r; simp only [Finset.mem_inter, tAll, Finset.mem_union]
          constructor
          · rintro ⟨hrC, ((((h | h) | h) | h) | h)⟩
            · exact absurd (hEU (htE_s h)) (Finset.mem_compl.mp hrC)
            · exact absurd (hDU (htD_s h)) (Finset.mem_compl.mp hrC)
            · exact absurd (hAU (htA_s h)) (Finset.mem_compl.mp hrC)
            · exact absurd (hBU (htB_s h)) (Finset.mem_compl.mp hrC)
            · exact h
          · intro h; exact ⟨htC_s h, Or.inr h⟩
        have hfset_ind : ∀ X : Finset ι, fset (indVec tAll) X = X ∩ tAll := by
          intro X; ext r; simp only [fset, Finset.mem_filter, Finset.mem_inter, indVec]
          constructor
          · rintro ⟨hX, h1⟩; by_cases hm : r ∈ tAll
            · exact ⟨hX, hm⟩
            · simp [hm] at h1
          · rintro ⟨hX, hm⟩; exact ⟨hX, by simp [hm]⟩
        refine ⟨indVec tAll, ?_, ?_⟩
        · simp only [fiber, Z, Finset.mem_filter]
          refine ⟨⟨indVec_mem_boolCubeOn _, ?_, ?_⟩, ?_, ?_⟩
          · rw [sum_indVec_eq_card, sum_indVec_eq_card, sum_indVec_eq_card, hA_int, hE_int, hD_int,
              htA_c, htE_c, htD_c]
            have : kA + p.1 + p.2 = k1 := by omega
            exact_mod_cast this
          · rw [sum_indVec_eq_card, sum_indVec_eq_card, sum_indVec_eq_card, hB_int, hE_int, hD_int,
              htB_c, htE_c, htD_c]
            have hDcast : ((D.card - p.2 : ℕ) : ℝ) = (D.card : ℝ) - (p.2 : ℝ) := Nat.cast_sub (by omega)
            rw [← hDcast]
            have : kB + p.1 + (D.card - p.2) = k2 := by omega
            exact_mod_cast this
          · rw [sum_indVec_eq_card, hE_int, htE_c]
          · rw [sum_indVec_eq_card, hD_int, htD_c]
        · simp only [hfset_ind, hE_int, hD_int, hA_int, hB_int, hC_int]
    rw [hbij]
    simp only [Tset, Finset.card_product, Finset.card_powersetCard, Finset.card_powerset, Finset.card_compl, kA, kB]
  rw [Finset.sum_congr rfl hfib_card, ← Finset.sum_mul, ← hU_card]
  congr 1
  simp only [overlapNum, ← hA_card, ← hB_card]
  rw [Finset.sum_filter, Finset.sum_product]

#print axioms boolCubeOn_weight_card
#print axioms equal_mag_slice_card
#print axioms affine_slice_density_classification
#print axioms equal_mag_overlap_card_eq

end AguilarBinaryControllability
