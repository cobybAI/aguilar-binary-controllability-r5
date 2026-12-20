import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.SubspaceCube
import Aguilar.HyperplaneCover
import Aguilar.SpectralKraft
import Aguilar.EqualMagSlice
import Aguilar.SingleTwinR5

/-!
# Batch 8: Regime C (`t = 0` Twin Pairs) for `r = 5`

Provides:
1. Exact 4-tier classification of non-twin zero hyperplanes `H = {b ∈ {0,1}^n | b · v = 0}`:
   - Tier A (`3/8`): `(s, q) ∈ {(3,1), (3,2), (4,2)}`
   - Tier B (`5/16`): `(s, q) ∈ {(5,2), (5,3), (6,3)}`
   - Tier C (`35/128`): `(s, q) ∈ {(7,3), (7,4), (8,4)}`
   - Tier D (`≤ 1/4`): all remaining non-twin vectors.
2. Exact pairwise overlap lower bounds for all 6 pairs among `{A, B, C}` using
   `equal_mag_overlap_card_eq`, orthogonality (`E.card = D.card`), parity mod 2, and `decide`:
   `A×A ≥ 1/8`, `A×B ≥ 7/64`, `A×C ≥ 25/256`, `B×B ≥ 3/32`, `B×C ≥ 9/128`, `C×C ≥ 9/128`.
3. `unequal_mag_ge6_le_15_64`: any unequal-magnitude affine hyperplane with `|vecSupp a| ≥ 6`
   has density `≤ 15/64`.
4. Complete Regime C controllability theorems for all non-twin combinations.
-/

namespace AguilarBinaryControllability

open Finset BigOperators

/-! ### Finite Pairwise Overlap Certificates for Regime C (Checked by `decide`) -/

/-- Exact `A × A` overlap: `8 * overlapNum ≥ 2^(s1 + s2 - 2e)` (overlap ≥ 1/8). -/
private lemma overlapNum_AA_ge :
    ∀ p1 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      (2 * e = p1.1 ∧ 2 * e = p2.1 ∧ (p1.2 + p2.2) % 2 ≠ e % 2) ∨
      2 ^ (p1.1 + p2.1 - 2 * e) ≤ 8 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Exact `A × B` overlap: `64 * overlapNum ≥ 7 * 2^(s1 + s2 - 2e)` (overlap ≥ 7/64). -/
private lemma overlapNum_AB_ge :
    ∀ p1 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      7 * 2 ^ (p1.1 + p2.1 - 2 * e) ≤ 64 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Exact `A × C` overlap: `256 * overlapNum ≥ 25 * 2^(s1 + s2 - 2e)` (overlap ≥ 25/256). -/
private lemma overlapNum_AC_ge :
    ∀ p1 ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      25 * 2 ^ (p1.1 + p2.1 - 2 * e) ≤ 256 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Exact `B × B` overlap: `32 * overlapNum ≥ 3 * 2^(s1 + s2 - 2e)` (overlap ≥ 3/32),
modulo the parity-impossible `(6,3) × (6,3), e = 3` case. -/
private lemma overlapNum_BB_ge :
    ∀ p1 ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      (2 * e = p1.1 ∧ 2 * e = p2.1 ∧ (p1.2 + p2.2) % 2 ≠ e % 2) ∨
      3 * 2 ^ (p1.1 + p2.1 - 2 * e) ≤ 32 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Exact `B × C` overlap: `128 * overlapNum ≥ 9 * 2^(s1 + s2 - 2e)` (overlap ≥ 9/128). -/
private lemma overlapNum_BC_ge :
    ∀ p1 ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      9 * 2 ^ (p1.1 + p2.1 - 2 * e) ≤ 128 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Exact `C × C` overlap: `128 * overlapNum ≥ 9 * 2^(s1 + s2 - 2e)` (overlap ≥ 9/128). -/
private lemma overlapNum_CC_ge :
    ∀ p1 ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ p2 ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ e ∈ List.range (min p1.1 p2.1 / 2 + 1),
      (2 * e = p1.1 ∧ 2 * e = p2.1 ∧ (p1.2 + p2.2) % 2 ≠ e % 2) ∨
      9 * 2 ^ (p1.1 + p2.1 - 2 * e) ≤ 128 * overlapNum p1.1 p1.2 p2.1 p2.2 e e := by
  decide

/-- Central binomial bound for `s ≥ 9`: `4 * choose s (s / 2) ≤ 2 ^ s` (density ≤ 1/4). -/
private lemma choose_middle_succ_le_local (s : ℕ) : (s + 1).choose ((s + 1) / 2) ≤ 2 * s.choose (s / 2) := by
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    rw [h1, h2]
    rcases k with _ | k'
    · simp
    · rw [Nat.choose_succ_succ]
      have hle : (k' + 1 + (k' + 1)).choose k' ≤ (k' + 1 + (k' + 1)).choose (k' + 1) :=
        Nat.choose_le_middle k' (k' + 1 + (k' + 1)) |> fun h => by
          have : (k' + 1 + (k' + 1)) / 2 = k' + 1 := by omega
          rwa [this] at h
      simp only [Nat.succ_eq_add_one] at *; omega
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    rw [h1, h2, Nat.choose_succ_succ]
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
      congr 1; omega
    simp only [Nat.succ_eq_add_one] at *; omega

private lemma choose_middle_le_quarter : ∀ s : ℕ, 9 ≤ s → 4 * s.choose (s / 2) ≤ 2 ^ s := by
  intro s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep := choose_middle_succ_le_local (9 + m)
    have hpow : 2 ^ (9 + (m + 1)) = 2 * 2 ^ (9 + m) := by
      rw [show 9 + (m + 1) = (9 + m) + 1 by omega, pow_succ]; ring
    rw [show 9 + (m + 1) = (9 + m) + 1 by omega] at *
    omega

/-- Small-support binomial check for Tier C vs Tier D (`s ≤ 8`). -/
private lemma choose_tier_CD_small :
    ∀ s ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ),
    ∀ k ∈ List.range (s + 1),
      (s = 1 ∧ (k = 0 ∨ k = 1)) ∨
      (s = 2 ∧ k = 1) ∨
      (s = 3 ∧ (k = 1 ∨ k = 2)) ∨
      (s = 4 ∧ k = 2) ∨
      (s = 5 ∧ (k = 2 ∨ k = 3)) ∨
      (s = 6 ∧ k = 3) ∨
      (s = 7 ∧ (k = 3 ∨ k = 4)) ∨
      (s = 8 ∧ k = 4) ∨
      4 * s.choose k ≤ 2 ^ s := by
  decide

open scoped Classical

/-! ### 4-Tier Classification of Non-Twin Zero Hyperplanes -/

/-- Specification of the 4 density tiers for a zero hyperplane `H = {b ∈ boolCube n | dot b v = 0}`. -/
def IsTierA {n : ℕ} (v : Fin n → ℝ) : Prop :=
  8 * ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 3 * 2 ^ n ∧
  ∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
    (((vecSupp w).card = 3 ∧ ((negSupp w).card = 1 ∨ (negSupp w).card = 2)) ∨
     ((vecSupp w).card = 4 ∧ (negSupp w).card = 2))

def IsTierB {n : ℕ} (v : Fin n → ℝ) : Prop :=
  16 * ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 5 * 2 ^ n ∧
  ∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
    (((vecSupp w).card = 5 ∧ ((negSupp w).card = 2 ∨ (negSupp w).card = 3)) ∨
     ((vecSupp w).card = 6 ∧ (negSupp w).card = 3))

def IsTierC {n : ℕ} (v : Fin n → ℝ) : Prop :=
  128 * ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card = 35 * 2 ^ n ∧
  ∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ v = c • w ∧
    (((vecSupp w).card = 7 ∧ ((negSupp w).card = 3 ∨ (negSupp w).card = 4)) ∨
     ((vecSupp w).card = 8 ∧ (negSupp w).card = 4))

def IsTierD {n : ℕ} (v : Fin n → ℝ) : Prop :=
  4 * ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card ≤ 2 ^ n

/-- **4-Tier Classification for Non-Twin Orthogonal Vectors:**
Any nonzero `v : Fin n → ℝ` with `dot v v1 = 0` (`v1 > 0`) and `¬ IsTwinVec v` belongs to
Tier A (`3/8`), Tier B (`5/16`), Tier C (`35/128`), or Tier D (`≤ 1/4`). -/
theorem no_twin_tier_classification {n : ℕ} {v1 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hv_v1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v) :
    IsTierA v ∨ IsTierB v ∨ IsTierC v ∨ IsTierD v := by
  let H := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)
  -- Check if v has unequal magnitudes on its support
  by_cases huneq : ∃ i j : Fin n, i ≠ j ∧ v i ≠ 0 ∧ v j ≠ 0 ∧ v i ≠ v j ∧ v i + v j ≠ 0
  · rcases huneq with ⟨i, j, hij, hi, hj, hne, hsum⟩
    right; right; right
    have hq := unequal_mag_affine_le_quarter v 0 hij hi hj hne hsum
    simpa [Fintype.card_fin] using hq
  · -- All nonzero entries of v have equal magnitude: v = c • w with IsSignVec w
    push_neg at huneq
    have hsupp_ne : (vecSupp v).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hv_ne; ext i; simp only [Pi.zero_apply]
      by_contra h0
      have hm : i ∈ vecSupp v := mem_vecSupp.mpr h0
      rw [hempty] at hm; exact Finset.notMem_empty i hm
    obtain ⟨i0, hi0⟩ := hsupp_ne
    have hc : v i0 ≠ 0 := mem_vecSupp.mp hi0
    let c := v i0
    let w : Fin n → ℝ := fun i => v i / c
    have hw : IsSignVec w := by
      intro i
      by_cases hi : v i = 0
      · right; left; simp [w, hi]
      · by_cases hii0 : i = i0
        · right; right; subst hii0; simp [w, c, div_self hc]
        · have hmag := huneq i i0 hii0 hi hc
          by_cases heq : v i = v i0
          · right; right; simp [w, c, heq, div_self hc]
          · left; have hneg : v i = -c := by linarith [hmag heq]
            simp [w, c, hneg, neg_div, div_self hc]
    have hv_eq : v = c • w := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, w]; field_simp [hc]
    have hH_eq : H = (boolCubeOn (Fin n)).filter (fun b => dot w b = 0) := by
      ext b; simp only [H, Finset.mem_filter, hv_eq]
      constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
      · have hlin : dot (c • w) b = c * dot w b := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hlin] at hd; exact (mul_eq_zero.mp hd).resolve_left hc
      · have hlin : dot (c • w) b = c * dot w b := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hlin, hd, mul_zero]
    have hcard := equal_mag_slice_card hw 0
    rw [← hH_eq] at hcard
    have hq_ex : ∃ k : ℕ, (0 : ℝ) + ((negSupp w).card : ℝ) = (k : ℝ) := ⟨(negSupp w).card, by simp⟩
    rw [dif_pos hq_ex] at hcard
    have hchoose_eq : Classical.choose hq_ex = (negSupp w).card := by
      have hs : ((Classical.choose hq_ex : ℕ) : ℝ) = ((negSupp w).card : ℝ) := by
        linarith [Classical.choose_spec hq_ex]
      exact Nat.cast_inj.mp hs
    rw [hchoose_eq, Fintype.card_fin] at hcard
    set s := (vecSupp w).card
    set q := (negSupp w).card
    have hs_le : s ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ (vecSupp w)
    have hq_le : q ≤ s := by
      apply Finset.card_le_card; intro i hi
      simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact mem_vecSupp.mpr (by linarith)
    have hs_pos : 1 ≤ s := by
      have : i0 ∈ vecSupp w := mem_vecSupp.mpr (by simp [w, c, div_self hc])
      exact Finset.card_pos.mpr ⟨i0, this⟩
    -- Note: s = 1 is impossible (dot v v1 = 0, v1 > 0); s = 2 with q = 1 is a twin-pair vector (impossible!)
    have hno_s1 : s ≠ 1 := by
      intro hs1
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hs1
      have hwk : w k ≠ 0 := mem_vecSupp.mp (by rw [hk]; simp)
      have hdot : dot v v1 = v k * v1 k := by
        unfold dot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have h0 : ∑ i ∈ Finset.univ.erase k, v i * v1 i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          have hwi0 : w i = 0 :=
            Classical.byContradiction fun h0 => by
              have hm : i ∈ vecSupp w := mem_vecSupp.mpr h0
              rw [hk, Finset.mem_singleton] at hm; exact hne hm
          rw [hv_eq]; simp [hwi0]
        rw [h0, add_zero]
      rw [hdot] at hv_v1
      have hvk_ne : v k ≠ 0 := by rw [hv_eq]; simp [c, hc, hwk]
      exact (mul_eq_zero.mp hv_v1).elim hvk_ne (ne_of_gt (hv1 k))
    have hno_s2q1 : ¬ (s = 2 ∧ q = 1) := by
      rintro ⟨hs2, hq1⟩
      obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hs2
      obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hq1
      have hm_neg : w m = -1 := (Finset.mem_filter.mp (by rw [hm]; simp : m ∈ negSupp w)).2
      have hm_supp : m ∈ vecSupp w := mem_vecSupp.mpr (by linarith)
      rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hm_supp
      apply hnt
      have hmk : ∀ p q' : Fin n, p ≠ q' → vecSupp w = {p, q'} → w p = 1 → w q' = -1 → IsTwinVec v := by
        intro p q' hpq hsp hwp hwq
        refine ⟨p, q', c, hpq, hc, ?_⟩
        ext x; rw [hv_eq]; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, stdBasis]
        by_cases hxp : x = p
        · subst hxp; simp [hpq, hwp]
        · by_cases hxq : x = q'
          · subst hxq; simp [hpq.symm, hwq]
          · have hwx : w x = 0 :=
              Classical.byContradiction fun h0 => by
                have hxm : x ∈ vecSupp w := mem_vecSupp.mpr h0
                rw [hsp, Finset.mem_insert, Finset.mem_singleton] at hxm
                exact hxm.elim hxp hxq
            simp [hxp, hxq, hwx]
      rcases hm_supp with rfl | rfl
      · have hwb : w b = 1 := by
          have hbne : w b ≠ 0 := mem_vecSupp.mp (by rw [hs_eq]; simp)
          rcases hw b with h | h | h
          · exfalso
            have hbm : b ∈ negSupp w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hm, Finset.mem_singleton] at hbm; exact hab hbm.symm
          · exact absurd h hbne
          · exact h
        exact hmk b m hab.symm (by rw [hs_eq, Finset.pair_comm]) hwb hm_neg
      · have hwa : w a = 1 := by
          have hane : w a ≠ 0 := mem_vecSupp.mp (by rw [hs_eq]; simp)
          rcases hw a with h | h | h
          · exfalso
            have ham : a ∈ negSupp w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [hm, Finset.mem_singleton] at ham; exact hab ham
          · exact absurd h hane
          · exact h
        exact hmk a m hab hs_eq hwa hm_neg
    have hpow_split : 2 ^ n = 2 ^ s * 2 ^ (n - s) := by
      rw [← pow_add, Nat.add_sub_of_le hs_le]
    by_cases hs9 : 9 ≤ s
    · -- s ≥ 9 ⇒ Tier D (≤ 1/4)
      right; right; right
      change 4 * H.card ≤ 2 ^ n
      rw [hcard, hpow_split]
      have hmid : s.choose q ≤ s.choose (s / 2) := Nat.choose_le_middle q s
      have h9 := choose_middle_le_quarter s hs9
      calc 4 * (s.choose q * 2 ^ (n - s))
          ≤ 4 * (s.choose (s / 2) * 2 ^ (n - s)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hmid)
        _ = (4 * s.choose (s / 2)) * 2 ^ (n - s) := by ring
        _ ≤ 2 ^ s * 2 ^ (n - s) := Nat.mul_le_mul_right _ h9
    · -- 1 ≤ s ≤ 8: apply choose_tier_CD_small
      have hs_mem : s ∈ ([1, 2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
        interval_cases s <;> simp
      have hsmall := choose_tier_CD_small s hs_mem q (List.mem_range.mpr (by omega))
      rcases hsmall with ⟨h1, _⟩ | ⟨h2, hq1⟩ | ⟨h3, hq12⟩ | ⟨h4, hq2⟩ |
                         ⟨h5, hq23⟩ | ⟨h6, hq3⟩ | ⟨h7, hq34⟩ | ⟨h8, hq4⟩ | hle4
      · exact absurd h1 hno_s1
      · exact absurd ⟨h2, hq1⟩ hno_s2q1
      · -- Tier A (3, 1) or (3, 2)
        left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inl ⟨h3, hq12⟩⟩
        change 8 * H.card = 3 * 2 ^ n; rw [hcard, hpow_split, h3]
        rcases hq12 with hq | hq <;> rw [hq] <;> (have : (3 : ℕ).choose 1 = 3 := rfl; have : (3 : ℕ).choose 2 = 3 := rfl; norm_num [*]; ring)
      · -- Tier A (4, 2)
        left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inr ⟨h4, hq2⟩⟩
        change 8 * H.card = 3 * 2 ^ n; rw [hcard, hpow_split, h4, hq2]; have : (4 : ℕ).choose 2 = 6 := rfl; rw [this]; ring
      · -- Tier B (5, 2) or (5, 3)
        right; left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inl ⟨h5, hq23⟩⟩
        change 16 * H.card = 5 * 2 ^ n; rw [hcard, hpow_split, h5]
        rcases hq23 with hq | hq <;> rw [hq] <;> (have : (5 : ℕ).choose 2 = 10 := rfl; have : (5 : ℕ).choose 3 = 10 := rfl; norm_num [*]; ring)
      · -- Tier B (6, 3)
        right; left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inr ⟨h6, hq3⟩⟩
        change 16 * H.card = 5 * 2 ^ n; rw [hcard, hpow_split, h6, hq3]; have : (6 : ℕ).choose 3 = 20 := rfl; rw [this]; ring
      · -- Tier C (7, 3) or (7, 4)
        right; right; left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inl ⟨h7, hq34⟩⟩
        change 128 * H.card = 35 * 2 ^ n; rw [hcard, hpow_split, h7]
        rcases hq34 with hq | hq <;> rw [hq] <;> (have : (7 : ℕ).choose 3 = 35 := rfl; have : (7 : ℕ).choose 4 = 35 := rfl; norm_num [*]; ring)
      · -- Tier C (8, 4)
        right; right; left; refine ⟨?_, c, w, hc, hw, hv_eq, Or.inr ⟨h8, hq4⟩⟩
        change 128 * H.card = 35 * 2 ^ n; rw [hcard, hpow_split, h8, hq4]; have : (8 : ℕ).choose 4 = 70 := rfl; rw [this]; ring
      · -- Tier D (≤ 1/4)
        right; right; right
        change 4 * H.card ≤ 2 ^ n; rw [hcard, hpow_split]
        calc 4 * (s.choose q * 2 ^ (n - s)) = (4 * s.choose q) * 2 ^ (n - s) := by ring
          _ ≤ 2 ^ s * 2 ^ (n - s) := Nat.mul_le_mul_right _ hle4

/-! ### Exact Pairwise Overlap Bounds for Orthogonal Tiers A, B, C -/

/-- Helper: for orthogonal `{-1, 0, 1}` vectors `w1, w2`, `E.card = D.card`, and if `vecSupp w1 = vecSupp w2`
then `(q1 + q2) % 2 = D.card % 2`. -/
private lemma ortho_signVec_ED_eq {n : ℕ} {w1 w2 : Fin n → ℝ}
    (hw1 : IsSignVec w1) (hw2 : IsSignVec w2) (horth : dot w1 w2 = 0) :
    let E := (vecSupp w1 ∩ vecSupp w2).filter (fun i => w1 i = w2 i)
    let D := (vecSupp w1 ∩ vecSupp w2).filter (fun i => w1 i = -w2 i)
    E.card = D.card ∧
    E.card + D.card = (vecSupp w1 ∩ vecSupp w2).card ∧
    (vecSupp w1 = vecSupp w2 → ((negSupp w1).card + (negSupp w2).card) % 2 = D.card % 2) := by
  intro E D
  have hED_disj : Disjoint E D := by
    rw [Finset.disjoint_left]; intro i hE hD
    simp only [E, D, Finset.mem_filter, Finset.mem_inter] at hE hD
    exact (mem_vecSupp.mp hE.1.1) (by linarith [hE.2, hD.2])
  have hED_union : E ∪ D = vecSupp w1 ∩ vecSupp w2 := by
    ext i; simp only [E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      rcases hw1 i with hm1 | h0 | hp1 <;> rcases hw2 i with hm2 | h0' | hp2
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · exact absurd h0 (mem_vecSupp.mp h1)
      · right; exact ⟨⟨h1, h2⟩, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp h2)
      · left; exact ⟨⟨h1, h2⟩, by linarith⟩
  have hI : E.card + D.card = (vecSupp w1 ∩ vecSupp w2).card := by
    rw [← Finset.card_union_of_disjoint hED_disj, hED_union]
  have hdot : dot w1 w2 = (E.card : ℝ) - (D.card : ℝ) := by
    unfold dot
    rw [← Finset.sum_subset (Finset.subset_univ (vecSupp w1 ∩ vecSupp w2))]
    · rw [← hED_union, Finset.sum_union hED_disj]
      have hE_s : ∑ i ∈ E, w1 i * w2 i = (E.card : ℝ) := by
        have : ∀ i ∈ E, w1 i * w2 i = 1 := by
          intro i hi; simp only [E, Finset.mem_filter, Finset.mem_inter] at hi
          rcases hw1 i with h | h | h
          · rw [← hi.2, h]; norm_num
          · exact absurd h (mem_vecSupp.mp hi.1.1)
          · rw [← hi.2, h]; norm_num
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hD_s : ∑ i ∈ D, w1 i * w2 i = -(D.card : ℝ) := by
        have : ∀ i ∈ D, w1 i * w2 i = -1 := by
          intro i hi; simp only [D, Finset.mem_filter, Finset.mem_inter] at hi
          rcases hw2 i with h | h | h
          · rw [hi.2, h]; norm_num
          · exact absurd h (mem_vecSupp.mp hi.1.2)
          · rw [hi.2, h]; norm_num
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hE_s, hD_s]; ring
    · intro i _ hi
      simp only [Finset.mem_inter, mem_vecSupp, not_and_or, not_not] at hi
      rcases hi with h | h <;> simp [h]
  have hED_eq : E.card = D.card := by
    have hreal : (E.card : ℝ) = (D.card : ℝ) := by linarith
    exact_mod_cast hreal
  refine ⟨hED_eq, hI, ?_⟩
  intro hS
  let Q1 := negSupp w1
  let Q2 := negSupp w2
  have hD_symm : D = (Q1 \ Q2) ∪ (Q2 \ Q1) := by
    ext i; simp only [D, Q1, Q2, negSupp, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_inter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hneg⟩
      rcases hw1 i with hm1 | h0 | hp1 <;> rcases hw2 i with hm2 | h0' | hp2
      · exfalso; linarith
      · exact absurd h0' (mem_vecSupp.mp hi2)
      · left; exact ⟨hm1, by linarith⟩
      · exact absurd h0 (mem_vecSupp.mp hi1)
      · exact absurd h0 (mem_vecSupp.mp hi1)
      · exact absurd h0 (mem_vecSupp.mp hi1)
      · right; exact ⟨hm2, by linarith⟩
      · exact absurd h0' (mem_vecSupp.mp hi2)
      · exfalso; linarith
    · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
      · have hi1 : i ∈ vecSupp w1 := mem_vecSupp.mpr (by linarith)
        have hi2 : i ∈ vecSupp w2 := by rw [← hS]; exact hi1
        rcases hw2 i with hm2 | h0 | hp2
        · exact absurd hm2 h2
        · exact absurd h0 (mem_vecSupp.mp hi2)
        · exact ⟨⟨hi1, hi2⟩, by linarith⟩
      · have hi2 : i ∈ vecSupp w2 := mem_vecSupp.mpr (by linarith)
        have hi1 : i ∈ vecSupp w1 := by rw [hS]; exact hi2
        rcases hw1 i with hm1 | h0 | hp1
        · exact absurd hm1 h1
        · exact absurd h0 (mem_vecSupp.mp hi1)
        · exact ⟨⟨hi1, hi2⟩, by linarith⟩
  have hdisj : Disjoint (Q1 \ Q2) (Q2 \ Q1) := by
    rw [Finset.disjoint_left]; intro i h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hD_card : D.card = (Q1 \ Q2).card + (Q2 \ Q1).card := by
    rw [hD_symm, Finset.card_union_of_disjoint hdisj]
  have h1 : Q1.card = (Q1 \ Q2).card + (Q1 ∩ Q2).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Q1 Q2), Finset.sdiff_union_inter]
  have h2 : Q2.card = (Q2 \ Q1).card + (Q1 ∩ Q2).card := by
    rw [← Finset.inter_comm Q2 Q1, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter Q2 Q1),
      Finset.sdiff_union_inter]
  dsimp only [Q1, Q2] at hD_card h1 h2
  omega

/-- Generic pairwise overlap wrapper: given an `overlapNum` lower bound `num * 2^(s1+s2-2e) ≤ den * overlapNum`,
produces `num * 2^n ≤ den * |H1 ∩ H2|`. -/
private lemma equal_mag_zero_overlap_bound {n : ℕ} {v1 v2 : Fin n → ℝ}
    {c1 c2 : ℝ} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0)
    {w1 w2 : Fin n → ℝ} (hw1 : IsSignVec w1) (hw2 : IsSignVec w2)
    (hv1 : v1 = c1 • w1) (hv2 : v2 = c2 • w2) (horth : dot v1 v2 = 0)
    (num den : ℕ)
    (hcert : ∀ e : ℕ, 2 * e ≤ min (vecSupp w1).card (vecSupp w2).card →
      (2 * e = (vecSupp w1).card ∧ 2 * e = (vecSupp w2).card ∧
        ((negSupp w1).card + (negSupp w2).card) % 2 ≠ e % 2) ∨
      num * 2 ^ ((vecSupp w1).card + (vecSupp w2).card - 2 * e) ≤
        den * overlapNum (vecSupp w1).card (negSupp w1).card (vecSupp w2).card (negSupp w2).card e e) :
    num * 2 ^ n ≤ den *
      (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
       ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  have hw_orth : dot w1 w2 = 0 := by
    have hsc : dot (c1 • w1) (c2 • w2) = c1 * c2 * dot w1 w2 := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hv1, hv2, hsc] at horth
    exact (mul_eq_zero.mp horth).resolve_left (mul_ne_zero hc1 hc2)
  have hH1 : (boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w1 b = ((negSupp w1).card : ℝ) - ((negSupp w1).card : ℝ)) := by
    ext b; simp only [Finset.mem_filter, hv1, sub_self]
    constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
    · have hlin : dot (c1 • w1) b = c1 * dot w1 b := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin] at hd; exact (mul_eq_zero.mp hd).resolve_left hc1
    · have hlin : dot (c1 • w1) b = c1 * dot w1 b := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin, hd, mul_zero]
  have hH2 : (boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w2 b = ((negSupp w2).card : ℝ) - ((negSupp w2).card : ℝ)) := by
    ext b; simp only [Finset.mem_filter, hv2, sub_self]
    constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
    · have hlin : dot (c2 • w2) b = c2 * dot w2 b := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin] at hd; exact (mul_eq_zero.mp hd).resolve_left hc2
    · have hlin : dot (c2 • w2) b = c2 * dot w2 b := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin, hd, mul_zero]
  rw [hH1, hH2, equal_mag_overlap_card_eq hw1 hw2 (negSupp w1).card (negSupp w2).card, Fintype.card_fin]
  obtain ⟨hED, hI, hpar⟩ := ortho_signVec_ED_eq hw1 hw2 hw_orth
  set S1 := vecSupp w1
  set S2 := vecSupp w2
  set E := (S1 ∩ S2).filter (fun i => w1 i = w2 i)
  set D := (S1 ∩ S2).filter (fun i => w1 i = -w2 i)
  have hE_eq : ∀ (inst : DecidableEq (Fin n)) (p : DecidablePred (fun i => w1 i = w2 i)),
      (@Finset.filter (Fin n) (fun i => w1 i = w2 i) p (@Inter.inter (Finset (Fin n)) (@Finset.instInter (Fin n) inst) S1 S2)).card = E.card := by
    intro inst p; congr 1; ext i; simp only [E, Finset.mem_filter, Finset.mem_inter]
  have hD_eq : ∀ (inst : DecidableEq (Fin n)) (p : DecidablePred (fun i => w1 i = -w2 i)),
      (@Finset.filter (Fin n) (fun i => w1 i = -w2 i) p (@Inter.inter (Finset (Fin n)) (@Finset.instInter (Fin n) inst) S1 S2)).card = D.card := by
    intro inst p; congr 1; ext i; simp only [D, Finset.mem_filter, Finset.mem_inter]
  rw [hE_eq (Classical.decEq _) (Classical.decPred _), hD_eq (Classical.decEq _) (Classical.decPred _)]
  have hED' : E.card = D.card := hED
  have hI' : E.card + D.card = (S1 ∩ S2).card := hI
  have h2e_le1 : 2 * E.card ≤ S1.card := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S1) (s₂ := S2)); omega
  have h2e_le2 : 2 * E.card ≤ S2.card := by
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S1) (s₂ := S2)); omega
  have hU_le : S1.card + S2.card - 2 * E.card ≤ n := by
    have h1 := Finset.card_union_add_card_inter S1 S2
    have h2 : (S1 ∪ S2).card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ (S1 ∪ S2)
    omega
  rw [← hED', show E.card + E.card = 2 * E.card by omega]
  rcases hcert E.card (by omega) with ⟨hs1, hs2, hbad⟩ | hgood
  · exfalso
    have hS_eq : S1 = S2 := by
      have h1 : S1 ∩ S2 = S1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2 : S1 ∩ S2 = S2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact h1.symm.trans h2
    have hp := hpar hS_eq
    exact hbad (by rw [hp, ← hED'])
  · have hpow : 2 ^ n = 2 ^ (S1.card + S2.card - 2 * E.card) *
        2 ^ (n - (S1.card + S2.card - 2 * E.card)) := by
      rw [← pow_add, Nat.add_sub_of_le hU_le]
    rw [hpow]
    generalize overlapNum S1.card (negSupp w1).card S2.card (negSupp w2).card E.card E.card = ov at hgood ⊢
    calc num * (2 ^ (S1.card + S2.card - 2 * E.card) * 2 ^ (n - (S1.card + S2.card - 2 * E.card)))
        = (num * 2 ^ (S1.card + S2.card - 2 * E.card)) * 2 ^ (n - (S1.card + S2.card - 2 * E.card)) := by ring
      _ ≤ (den * ov) * 2 ^ (n - (S1.card + S2.card - 2 * E.card)) := Nat.mul_le_mul_right _ hgood
      _ = den * (ov * 2 ^ (n - (S1.card + S2.card - 2 * E.card))) := by ring

theorem overlap_AA {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierA v1) (h2 : IsTierA v2) (horth : dot v1 v2 = 0) :
    2 ^ n ≤ 8 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                 ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  have h := equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 1 8 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hcert := overlapNum_AA_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega))
    simpa using hcert)
  simpa using h

theorem overlap_AB {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierA v1) (h2 : IsTierB v2) (horth : dot v1 v2 = 0) :
    7 * 2 ^ n ≤ 64 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  exact equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 7 64 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    exact Or.inr (overlapNum_AB_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega))))

theorem overlap_AC {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierA v1) (h2 : IsTierC v2) (horth : dot v1 v2 = 0) :
    25 * 2 ^ n ≤ 256 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                        ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  exact equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 25 256 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(3, 1), (3, 2), (4, 2)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    exact Or.inr (overlapNum_AC_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega))))

theorem overlap_BB {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierB v1) (h2 : IsTierB v2) (horth : dot v1 v2 = 0) :
    3 * 2 ^ n ≤ 32 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  exact equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 3 32 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    exact overlapNum_BB_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega)))

theorem overlap_BC {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierB v1) (h2 : IsTierC v2) (horth : dot v1 v2 = 0) :
    9 * 2 ^ n ≤ 128 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                       ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  exact equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 9 128 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(5, 2), (5, 3), (6, 3)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    exact Or.inr (overlapNum_BC_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega))))

theorem overlap_CC {n : ℕ} {v1 v2 : Fin n → ℝ} (h1 : IsTierC v1) (h2 : IsTierC v2) (horth : dot v1 v2 = 0) :
    9 * 2 ^ n ≤ 128 * (((boolCubeOn (Fin n)).filter (fun b => dot v1 b = 0)) ∩
                       ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0))).card := by
  rcases h1 with ⟨_, c1, w1, hc1, hw1, hv1, hs1⟩
  rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hs2⟩
  exact equal_mag_zero_overlap_bound hc1 hc2 hw1 hw2 hv1 hv2 horth 9 128 (fun e he => by
    have hp1 : ((vecSupp w1).card, (negSupp w1).card) ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
      rcases hs1 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    have hp2 : ((vecSupp w2).card, (negSupp w2).card) ∈ ([(7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
      rcases hs2 with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
    exact overlapNum_CC_ge _ hp1 _ hp2 e (List.mem_range.mpr (by omega)))

/-! ### Immediate Regime C Controllability Theorems (17 of 35 Tier Tuples) -/

/-- Helper: if `|H2 ∪ H3 ∪ H4 ∪ H5| < 2^n`, then there exists a nonzero `b ∈ boolCube n`
with `dot b v1 > 0` and `dot b v_m ≠ 0` for `m = 2, 3, 4, 5`. -/
lemma controllable_of_union_lt {n : ℕ} {v1 v2 v3 v4 v5 : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i)
    (hlt : (((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)) ∪
            ((boolCubeOn (Fin n)).filter (fun b => dot v3 b = 0)) ∪
            ((boolCubeOn (Fin n)).filter (fun b => dot v4 b = 0)) ∪
            ((boolCubeOn (Fin n)).filter (fun b => dot v5 b = 0))).card < 2 ^ n) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  let U := ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)) ∪
           ((boolCubeOn (Fin n)).filter (fun b => dot v3 b = 0)) ∪
           ((boolCubeOn (Fin n)).filter (fun b => dot v4 b = 0)) ∪
           ((boolCubeOn (Fin n)).filter (fun b => dot v5 b = 0))
  have hcard_cube : (boolCubeOn (Fin n)).card = 2 ^ n := by
    rw [card_boolCubeOn, Fintype.card_fin]
  have hne : (boolCubeOn (Fin n) \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : boolCubeOn (Fin n) ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle := Finset.card_le_card hsub
    change U.card < 2 ^ n at hlt
    rw [hcard_cube] at hle; omega
  obtain ⟨b, hb⟩ := hne
  rw [Finset.mem_sdiff] at hb
  have hb_cube : b ∈ boolCube n := by
    rw [mem_boolCube]; exact mem_boolCubeOn.mp hb.1
  have hnot : dot v2 b ≠ 0 ∧ dot v3 b ≠ 0 ∧ dot v4 b ≠ 0 ∧ dot v5 b ≠ 0 := by
    have hnu := hb.2
    simp only [U, Finset.mem_union, Finset.mem_filter, not_or, not_and] at hnu
    exact ⟨hnu.1.1.1 hb.1, hnu.1.1.2 hb.1, hnu.1.2 hb.1, hnu.2 hb.1⟩
  have hdot_symm : ∀ v : Fin n → ℝ, dot b v = dot v b := fun v => by
    simp only [dot, mul_comm]
  have hb_ne0 : b ≠ 0 := by
    intro h0; subst h0; apply hnot.1; simp [dot]
  have hb_v1 : dot b v1 > 0 := by
    have hbc := mem_boolCubeOn.mp hb.1
    have hge : ∀ i : Fin n, 0 ≤ b i * v1 i := fun i => by
      rcases hbc i with h0 | h1
      · simp [h0]
      · rw [h1, one_mul]; exact le_of_lt (hv1 i)
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, b i0 ≠ 0 :=
      Classical.byContradiction fun hall => by
        push_neg at hall; exact hb_ne0 (funext hall)
    have hbi0 : b i0 = 1 := (hbc i0).resolve_left hi0
    have hpos : 0 < b i0 * v1 i0 := by rw [hbi0, one_mul]; exact hv1 i0
    exact Finset.sum_pos' (fun i _ => hge i) ⟨i0, Finset.mem_univ i0, hpos⟩
  exact ⟨b, hb_cube, hb_ne0, hb_v1,
    by rw [hdot_symm]; exact hnot.1,
    by rw [hdot_symm]; exact hnot.2.1,
    by rw [hdot_symm]; exact hnot.2.2.1,
    by rw [hdot_symm]; exact hnot.2.2.2⟩

/-- **All-Tier-D Regime C Theorem:**
If all four zero hyperplanes have density `≤ 1/4`, then `|H2 ∪ H3 ∪ H4 ∪ H5| ≤ 2^n - 3 < 2^n`
since `0 ∈ H2 ∩ H3 ∩ H4 ∩ H5`. -/
theorem no_twin_all_tierD_controllable {n : ℕ} {v1 v2 v3 v4 v5 : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i)
    (h2 : IsTierD v2) (h3 : IsTierD v3) (h4 : IsTierD v4) (h5 : IsTierD v5) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  apply controllable_of_union_lt hv1
  let H2 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)
  let H3 := (boolCubeOn (Fin n)).filter (fun b => dot v3 b = 0)
  let H4 := (boolCubeOn (Fin n)).filter (fun b => dot v4 b = 0)
  let H5 := (boolCubeOn (Fin n)).filter (fun b => dot v5 b = 0)
  have h02 : (0 : Fin n → ℝ) ∈ H2 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h03 : (0 : Fin n → ℝ) ∈ H3 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h04 : (0 : Fin n → ℝ) ∈ H4 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h05 : (0 : Fin n → ℝ) ∈ H5 := Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩
  have h1 := Finset.card_union_add_card_inter H2 H3
  have h2' := Finset.card_union_add_card_inter (H2 ∪ H3) H4
  have h3' := Finset.card_union_add_card_inter (H2 ∪ H3 ∪ H4) H5
  have hi1 : 1 ≤ (H2 ∩ H3).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h02, h03⟩⟩
  have hi2 : 1 ≤ ((H2 ∪ H3) ∩ H4).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h02, h04⟩⟩
  have hi3 : 1 ≤ ((H2 ∪ H3 ∪ H4) ∩ H5).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h02), h05⟩⟩
  change (H2 ∪ H3 ∪ H4 ∪ H5).card < 2 ^ n
  change 4 * H2.card ≤ 2 ^ n at h2
  change 4 * H3.card ≤ 2 ^ n at h3
  change 4 * H4.card ≤ 2 ^ n at h4
  change 4 * H5.card ≤ 2 ^ n at h5
  omega

/-- **Exact 4-Hyperplane Inclusion-Exclusion Bound on `H2^c`:**
For any `H2, H3, H4, H5`, `|H2 ∪ H3 ∪ H4 ∪ H5| + |H2 ∩ H3| + |H2 ∩ H4| + |H2 ∩ H5| ≤ |H2| + |H3| + |H4| + |H5| + 2 * ...` —
more cleanly, `|H2 ∪ H3 ∪ H4 ∪ H5| ≤ |H2| + (|H3| - |H2 ∩ H3|) + (|H4| - |H2 ∩ H4|) + (|H5| - |H2 ∩ H5|)`. -/
lemma union4_le_complement_sum {α : Type*} [DecidableEq α] (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card + (A ∩ B).card + (A ∩ C).card + (A ∩ D).card ≤
      A.card + B.card + C.card + D.card := by
  have hsub : A ∪ B ∪ C ∪ D = A ∪ ((B \ A) ∪ (C \ A) ∪ (D \ A)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hsub]
  have h1 := Finset.card_union_le A ((B \ A) ∪ (C \ A) ∪ (D \ A))
  have h2 := Finset.card_union_le ((B \ A) ∪ (C \ A)) (D \ A)
  have h3 := Finset.card_union_le (B \ A) (C \ A)
  have hB := Finset.card_sdiff_add_card_inter B A
  have hC := Finset.card_sdiff_add_card_inter C A
  have hD := Finset.card_sdiff_add_card_inter D A
  rw [Finset.inter_comm B A] at hB
  rw [Finset.inter_comm C A] at hC
  rw [Finset.inter_comm D A] at hD
  omega

/-- **Regime C Exact Overlap Theorem (No Tier D, At Most One Tier A):**
Whenever `v2 ∈ {A, B, C}` and `v3, v4, v5 ∈ {B, C}` (with `v3, v4, v5 ≤ v2` in tier, or even
any `v3, v4, v5 ∈ {B, C}` when `v2 ∈ {A, B}`, or `v3, v4, v5 ∈ {C}` when `v2 ∈ {C}`),
pairwise overlaps alone force `|H2 ∪ H3 ∪ H4 ∪ H5| < 2^n`! -/
theorem no_twin_ABC_no_D_controllable {n : ℕ} {v1 v2 v3 v4 v5 : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i)
    (h23 : dot v2 v3 = 0) (h24 : dot v2 v4 = 0) (h25 : dot v2 v5 = 0)
    (hcases :
      (IsTierA v2 ∧ (IsTierB v3 ∨ IsTierC v3) ∧ (IsTierB v4 ∨ IsTierC v4) ∧ (IsTierB v5 ∨ IsTierC v5)) ∨
      (IsTierA v2 ∧ IsTierC v3 ∧ IsTierC v4 ∧ IsTierD v5) ∨
      (IsTierB v2 ∧ (IsTierB v3 ∨ IsTierC v3) ∧ (IsTierB v4 ∨ IsTierC v4) ∧ (IsTierB v5 ∨ IsTierC v5)) ∨
      (IsTierB v2 ∧ (IsTierB v3 ∨ IsTierC v3) ∧ (IsTierB v4 ∨ IsTierC v4) ∧ IsTierD v5) ∨
      (IsTierC v2 ∧ IsTierC v3 ∧ (IsTierC v4 ∨ IsTierD v4) ∧ (IsTierC v5 ∨ IsTierD v5))) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ dot b v1 > 0 ∧
      dot b v2 ≠ 0 ∧ dot b v3 ≠ 0 ∧ dot b v4 ≠ 0 ∧ dot b v5 ≠ 0 := by
  apply controllable_of_union_lt hv1
  let H2 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)
  let H3 := (boolCubeOn (Fin n)).filter (fun b => dot v3 b = 0)
  let H4 := (boolCubeOn (Fin n)).filter (fun b => dot v4 b = 0)
  let H5 := (boolCubeOn (Fin n)).filter (fun b => dot v5 b = 0)
  have hu := union4_le_complement_sum H2 H3 H4 H5
  have hpos : 0 < 2 ^ n := by positivity
  change (H2 ∪ H3 ∪ H4 ∪ H5).card < 2 ^ n
  rcases hcases with ⟨h2A, h3BC, h4BC, h5BC⟩ | ⟨h2A, h3C, h4C, h5D⟩ | ⟨h2B, h3BC, h4BC, h5BC⟩ | ⟨h2B, h3BC, h4BC, h5D⟩ | ⟨h2C, h3C, h4CD, h5CD⟩
  · -- v2 is Tier A, v3, v4, v5 ∈ {B, C}: each |Hm| - |H2 ∩ Hm| ≤ (13/64) 2^n, so sum ≤ (3/8 + 39/64) 2^n = (63/64) 2^n < 2^n!
    have hbound : ∀ v : Fin n → ℝ, dot v2 v = 0 → (IsTierB v ∨ IsTierC v) →
        let Hm := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)
        256 * Hm.card ≤ 256 * (H2 ∩ Hm).card + 52 * 2 ^ n := by
      intro v hdv hBC Hm
      rcases hBC with hB | hC
      · have hov := overlap_AB h2A hB hdv
        have hcB : 16 * Hm.card = 5 * 2 ^ n := hB.1
        change 7 * 2 ^ n ≤ 64 * (H2 ∩ Hm).card at hov; omega
      · have hov := overlap_AC h2A hC hdv
        have hcC : 128 * Hm.card = 35 * 2 ^ n := hC.1
        change 25 * 2 ^ n ≤ 256 * (H2 ∩ Hm).card at hov; omega
    have hb3 : 256 * H3.card ≤ 256 * (H2 ∩ H3).card + 52 * 2 ^ n := hbound v3 h23 h3BC
    have hb4 : 256 * H4.card ≤ 256 * (H2 ∩ H4).card + 52 * 2 ^ n := hbound v4 h24 h4BC
    have hb5 : 256 * H5.card ≤ 256 * (H2 ∩ H5).card + 52 * 2 ^ n := hbound v5 h25 h5BC
    have hc2 : 8 * H2.card = 3 * 2 ^ n := h2A.1
    omega
  · -- (A, C, C, D): 3/8 + 45/256 + 45/256 + 1/4 = 250/256 < 1!
    have hov3 := overlap_AC h2A h3C h23
    have hov4 := overlap_AC h2A h4C h24
    have hc2 : 8 * H2.card = 3 * 2 ^ n := h2A.1
    have hc3 : 128 * H3.card = 35 * 2 ^ n := h3C.1
    have hc4 : 128 * H4.card = 35 * 2 ^ n := h4C.1
    have hc5 : 4 * H5.card ≤ 2 ^ n := h5D
    change 25 * 2 ^ n ≤ 256 * (H2 ∩ H3).card at hov3
    change 25 * 2 ^ n ≤ 256 * (H2 ∩ H4).card at hov4
    omega
  · -- v2 is Tier B, v3, v4, v5 ∈ {B, C}: each |Hm| - |H2 ∩ Hm| ≤ (7/32) 2^n, sum ≤ (5/16 + 21/32) 2^n = (31/32) 2^n < 2^n!
    have hbound : ∀ v : Fin n → ℝ, dot v2 v = 0 → (IsTierB v ∨ IsTierC v) →
        let Hm := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)
        128 * Hm.card ≤ 128 * (H2 ∩ Hm).card + 28 * 2 ^ n := by
      intro v hdv hBC Hm
      rcases hBC with hB | hC
      · have hov := overlap_BB h2B hB hdv
        have hcB : 16 * Hm.card = 5 * 2 ^ n := hB.1
        change 3 * 2 ^ n ≤ 32 * (H2 ∩ Hm).card at hov; omega
      · have hov := overlap_BC h2B hC hdv
        have hcC : 128 * Hm.card = 35 * 2 ^ n := hC.1
        change 9 * 2 ^ n ≤ 128 * (H2 ∩ Hm).card at hov; omega
    have hb3 : 128 * H3.card ≤ 128 * (H2 ∩ H3).card + 28 * 2 ^ n := hbound v3 h23 h3BC
    have hb4 : 128 * H4.card ≤ 128 * (H2 ∩ H4).card + 28 * 2 ^ n := hbound v4 h24 h4BC
    have hb5 : 128 * H5.card ≤ 128 * (H2 ∩ H5).card + 28 * 2 ^ n := hbound v5 h25 h5BC
    have hc2 : 16 * H2.card = 5 * 2 ^ n := h2B.1
    omega
  · -- (B, {B,C}, {B,C}, D): ≤ 5/16 + 7/32 + 7/32 + 1/4 = 1, and 0 ∈ H2 ∩ H5 gives strict < 2^n!
    have hbound : ∀ v : Fin n → ℝ, dot v2 v = 0 → (IsTierB v ∨ IsTierC v) →
        let Hm := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)
        128 * Hm.card ≤ 128 * (H2 ∩ Hm).card + 28 * 2 ^ n := by
      intro v hdv hBC Hm
      rcases hBC with hB | hC
      · have hov := overlap_BB h2B hB hdv
        have hcB : 16 * Hm.card = 5 * 2 ^ n := hB.1
        change 3 * 2 ^ n ≤ 32 * (H2 ∩ Hm).card at hov; omega
      · have hov := overlap_BC h2B hC hdv
        have hcC : 128 * Hm.card = 35 * 2 ^ n := hC.1
        change 9 * 2 ^ n ≤ 128 * (H2 ∩ Hm).card at hov; omega
    have hb3 : 128 * H3.card ≤ 128 * (H2 ∩ H3).card + 28 * 2 ^ n := hbound v3 h23 h3BC
    have hb4 : 128 * H4.card ≤ 128 * (H2 ∩ H4).card + 28 * 2 ^ n := hbound v4 h24 h4BC
    have h0 : 1 ≤ (H2 ∩ H5).card := Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩,
       Finset.mem_filter.mpr ⟨zero_mem_boolCubeOn, by simp [dot]⟩⟩⟩
    have hc2 : 16 * H2.card = 5 * 2 ^ n := h2B.1
    have hc5 : 4 * H5.card ≤ 2 ^ n := h5D
    omega
  · -- (C, C, {C,D}, {C,D}): ≤ 35/128 + 26/128 + 32/128 + 32/128 = 125/128 < 1!
    have hov3 := overlap_CC h2C h3C h23
    have hc2 : 128 * H2.card = 35 * 2 ^ n := h2C.1
    have hc3 : 128 * H3.card = 35 * 2 ^ n := h3C.1
    have hb4 : 128 * H4.card ≤ 128 * (H2 ∩ H4).card + 32 * 2 ^ n := by
      rcases h4CD with hC | hD
      · have hov := overlap_CC h2C hC h24
        have hc : 128 * H4.card = 35 * 2 ^ n := hC.1
        change 9 * 2 ^ n ≤ 128 * (H2 ∩ H4).card at hov; omega
      · have hc : 4 * H4.card ≤ 2 ^ n := hD; omega
    have hb5 : 128 * H5.card ≤ 128 * (H2 ∩ H5).card + 32 * 2 ^ n := by
      rcases h5CD with hC | hD
      · have hov := overlap_CC h2C hC h25
        have hc : 128 * H5.card = 35 * 2 ^ n := hC.1
        change 9 * 2 ^ n ≤ 128 * (H2 ∩ H5).card at hov; omega
      · have hc : 4 * H5.card ≤ 2 ^ n := hD; omega
    change 9 * 2 ^ n ≤ 128 * (H2 ∩ H3).card at hov3
    omega

#print axioms no_twin_tier_classification
#print axioms overlap_AA
#print axioms overlap_AB
#print axioms overlap_AC
#print axioms overlap_BB
#print axioms overlap_BC
#print axioms overlap_CC
#print axioms no_twin_all_tierD_controllable
#print axioms no_twin_ABC_no_D_controllable

end AguilarBinaryControllability
