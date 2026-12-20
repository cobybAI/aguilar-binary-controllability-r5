import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import Aguilar.NoTwinR5
import Aguilar.NoTwinR5Part2
import Aguilar.NoTwinR5Family2A
import Aguilar.NoTwinR5Family2F
import Aguilar.NoTwinR5Family2G
import Aguilar.NoTwinR5Star
import Aguilar.NoTwinR5Family1A

/-!
# Batch 15B: Complete Closure of Regime C Family 1 (`(A, A, *, D)` — Final 4/35 Tuples)

Proves `no_twin_family1_controllable`, closing the final four twin-free tier combinations
`(A, A, A, D)`, `(A, A, B, D)`, `(A, A, C, D)`, `(A, A, D, D)` unconditionally by
combining:
- `tierA_supp3_eigenvalue_zero` (at most one support-3 Tier A eigenvector across all five),
- Exact L2 collision Cauchy–Schwarz bound for disjoint supports (`e = 0`),
- Universal Fubini reduction on `U = supp(w2) ∪ supp(w3)` for `s' ≥ 3` (`≤ 3/8 < 1/2`),
  `s' = 2` (unit-edge non-constancy), `s' = 1` (unit-edge equal-mag reduction + `decide`),
  and `s' = 0` (exact elementary bounds in `NoTwinR5Family1A`).
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-! ### 1. Universal Fubini & Reduction Helpers on `U = supp(w2) ∪ supp(w3)` -/

/-- Exact product decomposition of `boolCubeOn (Fin n)` into `U` and `U^c` for `G23` and `H_v ∩ G23`. -/
private lemma fubini_G23_sum {n : ℕ} (U : Finset (Fin n)) (w2 w3 v : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0) :
    ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card =
      ∑ bU ∈ (boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0)),
        ((boolCubeOn {x : Fin n // x ∉ U}).filter
          (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
            -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card := by
  let split : (Fin n → ℝ) → ({x : Fin n // x ∈ U} → ℝ) × ({x : Fin n // x ∉ U} → ℝ) :=
    fun b => (fun x => b x.1, fun x => b x.1)
  let join : ({x : Fin n // x ∈ U} → ℝ) × ({x : Fin n // x ∉ U} → ℝ) → (Fin n → ℝ) :=
    fun p x => if hx : x ∈ U then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let S_prod := G_U.sigma (fun bU =>
    (boolCubeOn {x : Fin n // x ∉ U}).filter
      (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
        -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x)))
  have hsum_split : ∀ (f b : Fin n → ℝ),
      dot f b = (∑ x : {x : Fin n // x ∈ U}, f x.1 * b x.1) +
                (∑ x : {x : Fin n // x ∉ U}, f x.1 * b x.1) := by
    intro f b
    unfold dot
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ U)]
    congr 1
    · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro y _; exact ⟨y.1, by simp [y.2], rfl⟩
      · intro x _; rfl
    · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x1 _ x2 _ h; exact congrArg Subtype.val h
      · intro y _; exact ⟨y.1, by simp [y.2], rfl⟩
      · intro x _; rfl
  have hdot_U : ∀ (f b : Fin n → ℝ), (∀ x ∉ U, f x = 0) →
      dot f b = ∑ x : {x : Fin n // x ∈ U}, f x.1 * b x.1 := by
    intro f b hfU
    rw [hsum_split f b]
    have h0 : ∑ x : {x : Fin n // x ∉ U}, f x.1 * b x.1 = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hfU x.1 x.2, zero_mul]
    rw [h0, add_zero]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun b _ => ⟨(split b).1, (split b).2⟩) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_sigma]
    have hbu : (split b).1 ∈ boolCubeOn {x : Fin n // x ∈ U} := by
      rw [mem_boolCubeOn]; intro x; exact (mem_boolCubeOn.mp hb.1) x.1
    have hbc : (split b).2 ∈ boolCubeOn {x : Fin n // x ∉ U} := by
      rw [mem_boolCubeOn]; intro x; exact (mem_boolCubeOn.mp hb.1) x.1
    refine ⟨Finset.mem_filter.mpr ⟨hbu, ?_, ?_⟩, Finset.mem_filter.mpr ⟨hbc, ?_⟩⟩
    · simpa [split, hdot_U w2 b h2U] using hb.2.1
    · simpa [split, hdot_U w3 b h3U] using hb.2.2.1
    · have hvb := hb.2.2.2; rw [hsum_split v b] at hvb; dsimp only [split]; linarith
  · intro b1 _ b2 _ heq
    ext x
    by_cases hx : x ∈ U
    · exact congrFun (Sigma.mk.inj_iff.mp heq).1 ⟨x, hx⟩
    · have h2 := congrFun (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) ⟨x, hx⟩
      exact h2
  · intro p hp
    rw [Finset.mem_sigma] at hp
    rcases hp with ⟨hp1, hp2⟩
    rw [Finset.mem_filter] at hp1 hp2
    refine ⟨join (p.1, p.2), ?_, ?_⟩
    · rw [Finset.mem_filter]
      have hjb : join (p.1, p.2) ∈ boolCubeOn (Fin n) := by
        rw [mem_boolCubeOn]; intro x; dsimp [join]
        split_ifs with hx
        · exact (mem_boolCubeOn.mp hp1.1) ⟨x, hx⟩
        · exact (mem_boolCubeOn.mp hp2.1) ⟨x, hx⟩
      refine ⟨hjb, ?_, ?_, ?_⟩
      · rw [hdot_U w2 _ h2U]; simpa [join] using hp1.2.1
      · rw [hdot_U w3 _ h3U]; simpa [join] using hp1.2.2
      · rw [hsum_split v _]; dsimp only [join]
        have h1' : ∑ x : {x : Fin n // x ∈ U}, v x.1 * (if hx : x.1 ∈ U then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, hx⟩) =
            ∑ x : {x : Fin n // x ∈ U}, v x.1 * p.1 x := by
          apply Finset.sum_congr rfl; intro x _; rw [dif_pos x.2]
        have h2' : ∑ x : {x : Fin n // x ∉ U}, v x.1 * (if hx : x.1 ∈ U then p.1 ⟨x.1, hx⟩ else p.2 ⟨x.1, hx⟩) =
            ∑ x : {x : Fin n // x ∉ U}, v x.1 * p.2 x := by
          apply Finset.sum_congr rfl; intro x _; rw [dif_neg x.2]
        rw [h1', h2']; linarith [hp2.2]
    · exact Sigma.ext (funext fun x => by simp [split, join, x.2])
        (heq_of_eq (funext fun x => by simp [split, join, x.2]))

/-- Card of `G23` equals `2^(n - U.card) * G_U.card`. -/
private lemma card_G23_eq_proj {n : ℕ} (U : Finset (Fin n)) (w2 w3 : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0) :
    ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card =
      2 ^ (n - U.card) *
        ((boolCubeOn {x : Fin n // x ∈ U}).filter
          (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                     (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))).card := by
  have h1 := fubini_G23_sum U w2 w3 (0 : Fin n → ℝ) h2U h3U
  have hL : (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot (0 : Fin n → ℝ) b = 0) =
      (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0) := by
    ext b; simp [dot]
  rw [hL] at h1
  rw [h1]
  have hR : ∀ bU ∈ (boolCubeOn {x : Fin n // x ∈ U}).filter
      (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                 (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0)),
      ((boolCubeOn {x : Fin n // x ∉ U}).filter
        (fun bC => ∑ x : {x : Fin n // x ∉ U}, (0 : Fin n → ℝ) x.1 * bC x =
          -(∑ x : {x : Fin n // x ∈ U}, (0 : Fin n → ℝ) x.1 * bU x))).card = 2 ^ (n - U.card) := by
    intro bU _
    have hfilt : (boolCubeOn {x : Fin n // x ∉ U}).filter
        (fun bC => ∑ x : {x : Fin n // x ∉ U}, (0 : Fin n → ℝ) x.1 * bC x =
          -(∑ x : {x : Fin n // x ∈ U}, (0 : Fin n → ℝ) x.1 * bU x)) =
        boolCubeOn {x : Fin n // x ∉ U} := by
      ext bC; simp
    rw [hfilt, card_boolCubeOn, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [Finset.sum_congr rfl hR, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Central binomial bound for `s ≥ 3`: `8 * choose s k ≤ 3 * 2^s`. -/
private lemma choose_le_three_eighths : ∀ s k : ℕ, 3 ≤ s → 8 * s.choose k ≤ 3 * 2 ^ s := by
  intro s k hs
  have hmid : s.choose k ≤ s.choose (s / 2) := Nat.choose_le_middle k s
  suffices h : 8 * s.choose (s / 2) ≤ 3 * 2 ^ s by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : (3 + (m + 1)).choose ((3 + (m + 1)) / 2) ≤ 2 * (3 + m).choose ((3 + m) / 2) := by
      set r := 3 + m
      rw [show 3 + (m + 1) = r + 1 by omega]
      rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : (r + 1) / 2 = t := by omega
        have h2 : r / 2 = t := by omega
        rw [h1, h2]
        rcases t with _ | t'
        · omega
        · rw [Nat.choose_succ_succ]
          have hle : r.choose t' ≤ r.choose (t' + 1) := by
            have := Nat.choose_le_middle t' r
            rw [h2] at this; exact this
          change r.choose t' + r.choose (t' + 1) ≤ 2 * r.choose (t' + 1)
          omega
      · have h1 : (r + 1) / 2 = t + 1 := by omega
        have h2 : r / 2 = t := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        have hsym : r.choose (t + 1) = r.choose t := by
          have := Nat.choose_symm (by omega : t ≤ r)
          rw [show r - t = t + 1 by omega] at this; exact this
        change r.choose t + r.choose (t + 1) ≤ 2 * r.choose t
        omega
    have hpow : 2 ^ (3 + (m + 1)) = 2 * 2 ^ (3 + m) := by
      rw [show 3 + (m + 1) = (3 + m) + 1 by omega, pow_succ]; ring
    have ih' := ih (by omega) (Nat.choose_le_middle k (3 + m))
    linarith

/-- **Universal Large-Complement Bound (`u = v|_{U^c}` unequal-mag OR `s' ≥ 3`):**
Whenever `G_U` is nonempty and `v|_{U^c}` has unequal magnitudes or equal-mag support `≥ 3`,
`2 * |H_v ∩ G23| < |G23|`. -/
lemma cond_density_G23_large_compl {n : ℕ} (U : Finset (Fin n)) (w2 w3 v : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0)
    (hGU_pos : 0 < ((boolCubeOn {x : Fin n // x ∈ U}).filter
      (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                 (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))).card)
    (hlarge : (∃ i j : {x : Fin n // x ∉ U}, i ≠ j ∧ v i.1 ≠ 0 ∧ v j.1 ≠ 0 ∧
                v i.1 ≠ v j.1 ∧ v i.1 + v j.1 ≠ 0) ∨
              (∃ c : ℝ, ∃ wu : {x : Fin n // x ∉ U} → ℝ,
                c ≠ 0 ∧ IsSignVec wu ∧ (fun x : {x : Fin n // x ∉ U} => v x.1) = c • wu ∧
                3 ≤ (vecSupp wu).card)) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let uc : {x : Fin n // x ∉ U} → ℝ := fun x => v x.1
  have hslice : ∀ t : ℝ, 8 * ((boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot uc bC = t)).card ≤
      3 * 2 ^ (n - U.card) := by
    intro t
    have hcard_ty : Fintype.card {x : Fin n // x ∉ U} = n - U.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rcases hlarge with ⟨i, j, hij, hi, hj, hne, hsum⟩ | ⟨c, wu, hc, hwu, hu_eq, hs3⟩
    · have hq := unequal_mag_affine_le_quarter uc t hij hi hj hne hsum
      rw [hcard_ty] at hq; omega
    · have hfilt : (boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot uc bC = t) =
          (boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot wu bC = t / c) := by
        ext bC; simp only [Finset.mem_filter, uc, hu_eq]
        have hlin : dot (c • wu) bC = c * dot wu bC := by
          simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; ring
        rw [hlin]
        constructor
        · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [← hd]; field_simp [hc]⟩
        · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [hd]; field_simp [hc]⟩
      rw [hfilt, equal_mag_slice_card hwu (t / c), hcard_ty]
      split_ifs with hex
      · set s := (vecSupp wu).card
        set k := Classical.choose hex
        have hs_le : s ≤ n - U.card := by
          have := Finset.card_le_univ (vecSupp wu); simpa [hcard_ty] using this
        have hch := choose_le_three_eighths s k hs3
        have hpow : 2 ^ (n - U.card) = 2 ^ s * 2 ^ (n - U.card - s) := by
          rw [← pow_add, Nat.add_sub_of_le hs_le]
        rw [hpow]
        calc 8 * (s.choose k * 2 ^ (n - U.card - s))
            = (8 * s.choose k) * 2 ^ (n - U.card - s) := by ring
          _ ≤ (3 * 2 ^ s) * 2 ^ (n - U.card - s) := Nat.mul_le_mul_right _ hch
          _ = 3 * (2 ^ s * 2 ^ (n - U.card - s)) := by ring
      · omega
  rw [fubini_G23_sum U w2 w3 v h2U h3U, card_G23_eq_proj U w2 w3 h2U h3U]
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  have hsum_le : 8 * ∑ bU ∈ G_U, ((boolCubeOn {x : Fin n // x ∉ U}).filter
      (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
        -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card ≤
      ∑ _bU ∈ G_U, 3 * 2 ^ (n - U.card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun bU _ => hslice (-(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))
  rw [Finset.sum_const, smul_eq_mul] at hsum_le
  have hpos : 0 < 2 ^ (n - U.card) * G_U.card := Nat.mul_pos (Nat.two_pow_pos _) hGU_pos
  have h8 : 8 * ∑ bU ∈ G_U, ((boolCubeOn {x : Fin n // x ∉ U}).filter
      (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
        -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card ≤ 3 * (2 ^ (n - U.card) * G_U.card) := by
    linarith
  dsimp only [G_U] at h8 hpos
  omega

/-- **Universal `s' = 2` Bound:** If `u = c_u • wu` has equal-mag support `2` and `a = v|_U`
is not constant on `G_U`, then `2 * |H_v ∩ G23| < |G23|`. -/
lemma cond_density_G23_s2 {n : ℕ} (U : Finset (Fin n)) (w2 w3 v : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0)
    (c_u : ℝ) (wu : {x : Fin n // x ∉ U} → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu)
    (hs2 : (vecSupp wu).card = 2)
    (hnonconst : ∃ bU1 bU2 : {x : Fin n // x ∈ U} → ℝ,
      bU1 ∈ (boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0)) ∧
      bU2 ∈ (boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0)) ∧
      (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU1 x) ≠ (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU2 x)) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  let uc : {x : Fin n // x ∉ U} → ℝ := fun x => v x.1
  have hcard_ty : Fintype.card {x : Fin n // x ∉ U} = n - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have h2_le : 2 ≤ n - U.card := by
    have := Finset.card_le_univ (vecSupp wu); rw [hs2, hcard_ty] at this; exact this
  -- For every t, the fiber size on `U^c` is `2^(n - U.card - 2) * (choose 2 k)` if `t/c_u + q = k`, else 0.
  -- In particular, it is `2 * 2^(n - U.card - 2)` ONLY at the unique middle target `t_mid := c_u * (1 - q)`,
  -- and `≤ 1 * 2^(n - U.card - 2)` for ALL `t ≠ t_mid`!
  let t_mid : ℝ := c_u * ((1 : ℝ) - ((negSupp wu).card : ℝ))
  have hpow2 : 2 ^ (n - U.card) = 4 * 2 ^ (n - U.card - 2) := by
    calc 2 ^ (n - U.card) = 2 ^ ((n - U.card - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (n - U.card - 2) := by rw [pow_add]; ring
  have hfib_eval : ∀ t : ℝ,
      ((boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot uc bC = t)).card ≤
        (if t = t_mid then 2 else 1) * 2 ^ (n - U.card - 2) := by
    intro t
    have hfilt : (boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot uc bC = t) =
        (boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot wu bC = t / c_u) := by
      ext bC; simp only [Finset.mem_filter, uc, hu_eq]
      have hlin : dot (c_u • wu) bC = c_u * dot wu bC := by
        simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [hlin]
      constructor
      · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [← hd]; field_simp [hcu]⟩
      · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [hd]; field_simp [hcu]⟩
    rw [hfilt, equal_mag_slice_card hwu (t / c_u), hcard_ty, hs2]
    split_ifs with hex ht
    · have hk : (2 : ℕ).choose (Classical.choose hex) ≤ 2 := by
        have := Nat.choose_le_middle (Classical.choose hex) 2; norm_num at this; exact this
      exact Nat.mul_le_mul_right _ hk
    · have hspec := Classical.choose_spec hex
      have hk_ne1 : Classical.choose hex ≠ 1 := by
        intro h1; rw [h1] at hspec; apply ht
        dsimp [t_mid]
        have : t / c_u = 1 - ((negSupp wu).card : ℝ) := by push_cast at hspec; linarith
        rw [← this]; field_simp [hcu]
      have hk_le1 : (2 : ℕ).choose (Classical.choose hex) ≤ 1 := by
        set k := Classical.choose hex
        by_cases h0 : k = 0; · rw [h0]; decide
        by_cases h2 : k = 2; · rw [h2]; decide
        have hgt : 2 < k := by omega
        rw [Nat.choose_eq_zero_of_lt hgt]; omega
      exact Nat.mul_le_mul_right _ hk_le1
    · omega
    · omega
  rw [fubini_G23_sum U w2 w3 v h2U h3U, card_G23_eq_proj U w2 w3 h2U h3U]
  -- At least one of `bU1, bU2 ∈ G_U` has `-(a·bU) ≠ t_mid`!
  rcases hnonconst with ⟨bU1, bU2, hb1, hb2, hne⟩
  have hex_ne : ∃ bU0 ∈ G_U, -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU0 x) ≠ t_mid := by
    by_cases h1 : -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU1 x) = t_mid
    · exact ⟨bU2, hb2, fun h2 => hne (by linarith)⟩
    · exact ⟨bU1, hb1, h1⟩
  rcases hex_ne with ⟨bU0, hb0, hne0⟩
  have hsum_le : ∑ bU ∈ G_U, ((boolCubeOn {x : Fin n // x ∉ U}).filter
      (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
        -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card ≤
      ∑ bU ∈ G_U, (if -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = t_mid then 2 else 1) *
        2 ^ (n - U.card - 2) :=
    Finset.sum_le_sum fun bU _ => hfib_eval (-(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))
  have hstrict : ∑ bU ∈ G_U, (if -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = t_mid then 2 else 1) *
        2 ^ (n - U.card - 2) <
      ∑ _bU ∈ G_U, 2 * 2 ^ (n - U.card - 2) := by
    apply Finset.sum_lt_sum
    · intro bU _; split_ifs <;> omega
    · refine ⟨bU0, hb0, ?_⟩; rw [if_neg hne0]
      have : 0 < 2 ^ (n - U.card - 2) := Nat.two_pow_pos _; omega
  rw [Finset.sum_const, smul_eq_mul] at hstrict
  rw [hpow2]
  dsimp only [G_U] at hsum_le hstrict
  nlinarith

/-- **Universal `s' = 1` Bound:** If `u = c_u • wu` has equal-mag support `1` and there exists
`bU ∈ G_U` with `a·bU ∉ {0, t}` (where `t = -c_u * wu i_u ≠ 0`), then `2 * |H_v ∩ G23| < |G23|`. -/
lemma cond_density_G23_s1 {n : ℕ} (U : Finset (Fin n)) (w2 w3 v : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0)
    (c_u : ℝ) (wu : {x : Fin n // x ∉ U} → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu)
    (hs1 : (vecSupp wu).card = 1)
    (hmiss : ∀ t : ℝ, t ≠ 0 → ∃ bU ∈ (boolCubeOn {x : Fin n // x ∈ U}).filter
      (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                 (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0)),
      (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) ≠ 0 ∧
      (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) ≠ t) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  obtain ⟨iu, hiu_eq⟩ := Finset.card_eq_one.mp hs1
  have hwiu_ne : wu iu ≠ 0 := mem_vecSupp.mp (by rw [hiu_eq]; simp)
  have hviu_ne : v iu.1 ≠ 0 := by
    have := congrFun hu_eq iu; simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]; exact mul_ne_zero hcu hwiu_ne
  have hcard_ty : Fintype.card {x : Fin n // x ∉ U} = n - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have h1_le : 1 ≤ n - U.card := by
    have := Finset.card_le_univ (vecSupp wu); rw [hs1, hcard_ty] at this; exact this
  have hpow1 : 2 ^ (n - U.card) = 2 * 2 ^ (n - U.card - 1) := by
    calc 2 ^ (n - U.card) = 2 ^ ((n - U.card - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (n - U.card - 1) := by rw [pow_succ]; ring
  -- For any bC, `∑ x, v x.1 * bC x = v iu.1 * bC iu` ∈ {0, v iu.1}!
  have hdot_u : ∀ bC : {x : Fin n // x ∉ U} → ℝ,
      ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = v iu.1 * bC iu := by
    intro bC
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iu)]
    have h0 : ∑ x ∈ Finset.univ.erase iu, v x.1 * bC x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hne : x ≠ iu := (Finset.mem_erase.mp hx).1
      have hwx : wu x = 0 := Classical.byContradiction fun h0 => by
        have hm : x ∈ vecSupp wu := mem_vecSupp.mpr h0
        rw [hiu_eq, Finset.mem_singleton] at hm; exact hne hm
      have hvx : v x.1 = 0 := by
        have := congrFun hu_eq x; simp only [Pi.smul_apply, smul_eq_mul, hwx, mul_zero] at this; exact this
      rw [hvx, zero_mul]
    rw [h0, add_zero]
  have hfib_le : ∀ t : ℝ,
      ((boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = t)).card ≤
        if t = 0 ∨ t = v iu.1 then 2 ^ (n - U.card - 1) else 0 := by
    intro t
    by_cases ht : t = 0 ∨ t = v iu.1
    · rw [if_pos ht]
      have hfilt : (boolCubeOn {x : Fin n // x ∉ U}).filter
          (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = t) =
          (boolCubeOn {x : Fin n // x ∉ U}).filter (fun bC => dot wu bC = t / c_u) := by
        ext bC; simp only [Finset.mem_filter]
        have hlin : ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = c_u * dot wu bC := by
          simp only [dot, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          have := congrFun hu_eq x; simp only [Pi.smul_apply, smul_eq_mul] at this; rw [this]; ring
        rw [hlin]
        constructor
        · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [← hd]; field_simp [hcu]⟩
        · rintro ⟨hb, hd⟩; exact ⟨hb, by rw [hd]; field_simp [hcu]⟩
      rw [hfilt, equal_mag_slice_card hwu (t / c_u), hcard_ty, hs1]
      split_ifs with hex
      · have hk : (1 : ℕ).choose (Classical.choose hex) ≤ 1 := by
          have := Nat.choose_le_middle (Classical.choose hex) 1; norm_num at this; exact this
        have := Nat.mul_le_mul_right (2 ^ (n - U.card - 1)) hk; simpa using this
      · omega
    · rw [if_neg ht]
      have hemp : (boolCubeOn {x : Fin n // x ∉ U}).filter
          (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro bC hbC heq
        rw [hdot_u bC] at heq
        rcases (mem_boolCubeOn.mp hbC) iu with h0 | h1
        · rw [h0, mul_zero] at heq; exact ht (Or.inl heq.symm)
        · rw [h1, mul_one] at heq; exact ht (Or.inr heq.symm)
      rw [hemp]; simp
  obtain ⟨bU0, hb0, hne0, hnet⟩ := hmiss (-v iu.1) (neg_ne_zero.mpr hviu_ne)
  rw [fubini_G23_sum U w2 w3 v h2U h3U, card_G23_eq_proj U w2 w3 h2U h3U]
  have hsum_le : ∑ bU ∈ G_U, ((boolCubeOn {x : Fin n // x ∉ U}).filter
      (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
        -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card ≤
      ∑ bU ∈ G_U, (if -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = 0 ∨
                      -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = v iu.1
                   then 2 ^ (n - U.card - 1) else 0) :=
    Finset.sum_le_sum fun bU _ => hfib_le (-(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))
  have hstrict : ∑ bU ∈ G_U, (if -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = 0 ∨
                      -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x) = v iu.1
                   then 2 ^ (n - U.card - 1) else 0) <
      ∑ _bU ∈ G_U, 2 ^ (n - U.card - 1) := by
    apply Finset.sum_lt_sum
    · intro bU _; split_ifs <;> omega
    · refine ⟨bU0, hb0, ?_⟩
      have hnot : ¬ (-(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU0 x) = 0 ∨
                     -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU0 x) = v iu.1) := by
        rintro (h | h); · exact hne0 (by linarith)
        · exact hnet (by linarith)
      rw [if_neg hnot]; exact Nat.two_pow_pos _
  rw [Finset.sum_const, smul_eq_mul] at hstrict
  rw [hpow1]
  dsimp only [G_U] at hsum_le hstrict
  nlinarith

/-- **Universal `s' = 0` Reduction:** If `v x = 0` for all `x ∉ U`, then
`2 * |H_v ∩ G23| < |G23| ↔ 2 * |H_v|_U ∩ G_U| < |G_U|`. -/
lemma cond_density_G23_s0 {n : ℕ} (U : Finset (Fin n)) (w2 w3 v : Fin n → ℝ)
    (h2U : ∀ x ∉ U, w2 x = 0) (h3U : ∀ x ∉ U, w3 x = 0) (hvU : ∀ x ∉ U, v x = 0)
    (hlt_U : 2 * ((boolCubeOn {x : Fin n // x ∈ U}).filter
      (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                 (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                 (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0))).card <
      ((boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))).card) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  rw [fubini_G23_sum U w2 w3 v h2U h3U, card_G23_eq_proj U w2 w3 h2U h3U]
  let G_U := (boolCubeOn {x : Fin n // x ∈ U}).filter
    (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
               (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0))
  have hterm : ∀ bU ∈ G_U,
      ((boolCubeOn {x : Fin n // x ∉ U}).filter
        (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x =
          -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x))).card =
      if ∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0 then 2 ^ (n - U.card) else 0 := by
    intro bU _
    have h0 : ∀ bC : {x : Fin n // x ∉ U} → ℝ, ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = 0 :=
      fun bC => Finset.sum_eq_zero fun x _ => by rw [hvU x.1 x.2, zero_mul]
    by_cases hz : ∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0
    · rw [if_pos hz]
      have hf : (boolCubeOn {x : Fin n // x ∉ U}).filter
          (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x)) =
          boolCubeOn {x : Fin n // x ∉ U} := by
        ext bC; simp only [Finset.mem_filter, h0 bC, hz, neg_zero, and_true]
      rw [hf, card_boolCubeOn, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    · rw [if_neg hz]
      have hf : (boolCubeOn {x : Fin n // x ∉ U}).filter
          (fun bC => ∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x = -(∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro bC _ heq
        rw [h0 bC] at heq; exact hz (by linarith)
      rw [hf]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, smul_eq_mul]
  have hfilt : G_U.filter (fun bU => ∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0) =
      (boolCubeOn {x : Fin n // x ∈ U}).filter
        (fun bU => (∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x ≠ 0) ∧
                   (∑ x : {x : Fin n // x ∈ U}, v x.1 * bU x = 0)) := by
    ext bU; simp only [G_U, Finset.mem_filter]; tauto
  rw [hfilt]
  have hpos : 0 < 2 ^ (n - U.card) := Nat.two_pow_pos _
  nlinarith

/-- Helper: complement dichotomy on `U^c`: either `v|_{U^c}` is zero (`s' = 0`),
equal-mag with `s' = 1`, equal-mag with `s' = 2`, or large (`unequal-mag` or `s' ≥ 3`). -/
lemma compl_dichotomy {n : ℕ} (U : Finset (Fin n)) (v : Fin n → ℝ) :
    (∀ x ∉ U, v x = 0) ∨
    (∃ c_u : ℝ, ∃ wu : {x : Fin n // x ∉ U} → ℝ,
      c_u ≠ 0 ∧ IsSignVec wu ∧ (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu ∧
      (vecSupp wu).card = 1) ∨
    (∃ c_u : ℝ, ∃ wu : {x : Fin n // x ∉ U} → ℝ,
      c_u ≠ 0 ∧ IsSignVec wu ∧ (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu ∧
      (vecSupp wu).card = 2) ∨
    ((∃ i j : {x : Fin n // x ∉ U}, i ≠ j ∧ v i.1 ≠ 0 ∧ v j.1 ≠ 0 ∧
        v i.1 ≠ v j.1 ∧ v i.1 + v j.1 ≠ 0) ∨
     (∃ c_u : ℝ, ∃ wu : {x : Fin n // x ∉ U} → ℝ,
        c_u ≠ 0 ∧ IsSignVec wu ∧ (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu ∧
        3 ≤ (vecSupp wu).card)) := by
  by_cases hz : ∀ x ∉ U, v x = 0
  · exact Or.inl hz
  · right
    by_cases huneq : ∃ i j : {x : Fin n // x ∉ U}, i ≠ j ∧ v i.1 ≠ 0 ∧ v j.1 ≠ 0 ∧
        v i.1 ≠ v j.1 ∧ v i.1 + v j.1 ≠ 0
    · exact Or.inr (Or.inr (Or.inl huneq))
    · push_neg at hz huneq
      rcases hz with ⟨x0, hx0U, hvx0⟩
      let i0 : {x : Fin n // x ∉ U} := ⟨x0, hx0U⟩
      let c_u := v i0.1
      let wu : {x : Fin n // x ∉ U} → ℝ := fun x => v x.1 / c_u
      have hwu : IsSignVec wu := by
        intro x
        by_cases hvx : v x.1 = 0
        · right; left; simp [wu, hvx]
        · have hcu_ne : c_u ≠ 0 := hvx0
          by_cases hxi : x = i0
          · subst hxi; right; right; change c_u / c_u = 1; exact div_self hcu_ne
          · have hm := huneq x i0 hxi hvx hcu_ne
            by_cases heq : v x.1 = c_u
            · right; right; simp [wu, heq, div_self hcu_ne]
            · left; have hneg : v x.1 = -c_u := by linarith [hm heq]
              simp [wu, hneg, neg_div, div_self hcu_ne]
      have hu_eq : (fun x : {x : Fin n // x ∉ U} => v x.1) = c_u • wu := by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, wu]; field_simp [show c_u ≠ 0 from hvx0]
      have hpos : 1 ≤ (vecSupp wu).card :=
        Finset.card_pos.mpr ⟨i0, mem_vecSupp.mpr (by change c_u / c_u ≠ 0; rw [div_self (show c_u ≠ 0 from hvx0)]; norm_num)⟩
      by_cases hs1 : (vecSupp wu).card = 1
      · exact Or.inl ⟨c_u, wu, hvx0, hwu, hu_eq, hs1⟩
      · by_cases hs2 : (vecSupp wu).card = 2
        · exact Or.inr (Or.inl ⟨c_u, wu, hvx0, hwu, hu_eq, hs2⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨c_u, wu, hvx0, hwu, hu_eq, by omega⟩))

/-! ### 2. Disjoint Supports (`e = 0`): Exact L2 Collision Cauchy–Schwarz Bound -/

/-- General Cauchy–Schwarz convolution bound on a finite product `A × B`:
for any functions `f : A → ℝ`, `g : B → ℝ` and target `t : ℝ`,
`(#{(a, b) ∈ A × B : f a + g b = t})^2 ≤ (#{(a1, a2) ∈ A × A : f a1 = f a2}) * (#{(b1, b2) ∈ B × B : g b1 = g b2})`. -/
private lemma prod_add_eq_sq_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → ℝ) (g : β → ℝ) (t : ℝ) :
    ((A ×ˢ B).filter (fun p => f p.1 + g p.2 = t)).card ^ 2 ≤
      ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card *
      ((B ×ˢ B).filter (fun p => g p.1 = g p.2)).card := by
  let S : Finset ℝ := A.image f
  -- Express LHS as `∑ x ∈ S, c_A(x) * c_B(t - x)`
  have hLHS : ((A ×ˢ B).filter (fun p => f p.1 + g p.2 = t)).card =
      ∑ x ∈ S, (A.filter (fun a => f a = x)).card * (B.filter (fun b => g b = t - x)).card := by
    have h1 : ((A ×ˢ B).filter (fun p => f p.1 + g p.2 = t)).card =
        ∑ a ∈ A, (B.filter (fun b => g b = t - f a)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl; intro b _
      have : (f a + g b = t) ↔ (g b = t - f a) := by constructor <;> intro h <;> linarith
      simp [this]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := S) (g := f)
      (fun a ha => Finset.mem_image_of_mem f ha)
      (f := fun a => (B.filter (fun b => g b = t - f a)).card)
    rw [← hfib]
    apply Finset.sum_congr rfl; intro x _
    have hconst : ∀ a ∈ A.filter (fun a => f a = x),
        (B.filter (fun b => g b = t - f a)).card = (B.filter (fun b => g b = t - x)).card := by
      intro a ha; rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  -- Express `|{(a1, a2) ∈ A × A : f a1 = f a2}| = ∑ x ∈ S, c_A(x)^2`
  have hA2 : ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card =
      ∑ x ∈ S, (A.filter (fun a => f a = x)).card ^ 2 := by
    have h1 : ((A ×ˢ A).filter (fun p => f p.1 = f p.2)).card =
        ∑ a ∈ A, (A.filter (fun a2 => f a2 = f a)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro a2 _
      by_cases h : f a = f a2 <;> simp [h, eq_comm]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := A) (t := S) (g := f)
      (fun a ha => Finset.mem_image_of_mem f ha)
      (f := fun a => (A.filter (fun a2 => f a2 = f a)).card)
    rw [← hfib]
    apply Finset.sum_congr rfl; intro x _
    have hconst : ∀ a ∈ A.filter (fun a => f a = x),
        (A.filter (fun a2 => f a2 = f a)).card = (A.filter (fun a2 => f a2 = x)).card := by
      intro a ha; rw [(Finset.mem_filter.mp ha).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
  -- Express `∑ x ∈ S, c_B(t - x)^2 ≤ |{(b1, b2) ∈ B × B : g b1 = g b2}|`
  have hB2 : ∑ x ∈ S, (B.filter (fun b => g b = t - x)).card ^ 2 ≤
      ((B ×ˢ B).filter (fun p => g p.1 = g p.2)).card := by
    let T := B.image g
    have hB_eq : ((B ×ˢ B).filter (fun p => g p.1 = g p.2)).card =
        ∑ y ∈ T, (B.filter (fun b => g b = y)).card ^ 2 := by
      have h1 : ((B ×ˢ B).filter (fun p => g p.1 = g p.2)).card =
          ∑ b ∈ B, (B.filter (fun b2 => g b2 = g b)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro b2 _
        by_cases h : g b = g b2 <;> simp [h, eq_comm]
      rw [h1]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := B) (t := T) (g := g)
        (fun b hb => Finset.mem_image_of_mem g hb)
        (f := fun b => (B.filter (fun b2 => g b2 = g b)).card)
      rw [← hfib]
      apply Finset.sum_congr rfl; intro y _
      have hconst : ∀ b ∈ B.filter (fun b => g b = y),
          (B.filter (fun b2 => g b2 = g b)).card = (B.filter (fun b2 => g b2 = y)).card := by
        intro b hb; rw [(Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
    rw [hB_eq]
    -- Map `x ↦ t - x` injectively from `{x ∈ S | t - x ∈ T}` into `T`
    have hfilt_sum : ∑ x ∈ S, (B.filter (fun b => g b = t - x)).card ^ 2 =
        ∑ x ∈ S.filter (fun x => t - x ∈ T), (B.filter (fun b => g b = t - x)).card ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hxS hnot
      rw [Finset.mem_filter] at hnot
      have hnotT : t - x ∉ T := fun h => hnot ⟨hxS, h⟩
      have hemp : B.filter (fun b => g b = t - x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro b hb heq
        exact hnotT (heq ▸ Finset.mem_image_of_mem g hb)
      rw [hemp]; simp
    rw [hfilt_sum]
    have himg : ∑ x ∈ S.filter (fun x => t - x ∈ T), (B.filter (fun b => g b = t - x)).card ^ 2 =
        ∑ y ∈ (S.filter (fun x => t - x ∈ T)).image (fun x => t - x),
          (B.filter (fun b => g b = y)).card ^ 2 := by
      rw [Finset.sum_image]
      intro x1 _ x2 _ heq; linarith
    rw [himg]
    apply Finset.sum_le_sum_of_subset
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2
  -- Apply Cauchy–Schwarz over `ℝ` and cast back to `ℕ`
  have hcs : ((∑ x ∈ S, ((A.filter (fun a => f a = x)).card : ℝ) *
      ((B.filter (fun b => g b = t - x)).card : ℝ)) ^ 2) ≤
      (∑ x ∈ S, ((A.filter (fun a => f a = x)).card : ℝ) ^ 2) *
      (∑ x ∈ S, ((B.filter (fun b => g b = t - x)).card : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq S _ _
  have hcs_nat : (∑ x ∈ S, (A.filter (fun a => f a = x)).card *
      (B.filter (fun b => g b = t - x)).card) ^ 2 ≤
      (∑ x ∈ S, (A.filter (fun a => f a = x)).card ^ 2) *
      (∑ x ∈ S, (B.filter (fun b => g b = t - x)).card ^ 2) := by
    exact_mod_cast hcs
  rw [hLHS, hA2]
  exact le_trans hcs_nat (Nat.mul_le_mul_left _ hB2)

/-- L2 collision bound for a `(4, 2)` sign vector `w` on its support `S` (`|G_S| = 10`):
for any `a` orthogonal to `w` with `∃ x ∈ S, a x ≠ 0`, `|{(b1, b2) ∈ G_S × G_S : a·b1 = a·b2}| ≤ 44`
and `|G_S| = 10`. -/
private lemma l2_collision_on_42 {n : ℕ} (w a : Fin n → ℝ) (hw : IsSignVec w)
    (hs4 : (vecSupp w).card = 4) (hq2 : (negSupp w).card = 2)
    (horth : dot w a = 0) (hne : ∃ x ∈ vecSupp w, a x ≠ 0) :
    let S := vecSupp w
    let G_S := (boolCubeOn {x : Fin n // x ∈ S}).filter (fun b => ∑ x : {x : Fin n // x ∈ S}, w x.1 * b x ≠ 0)
    G_S.card = 10 ∧
    ((G_S ×ˢ G_S).filter (fun p => (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.1 x) =
                                    (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.2 x))).card ≤ 44 := by
  intro S G_S
  -- Extract the 2 positive and 2 negative coordinates of `w`
  have hneg_sub : negSupp w ⊆ S := fun x hx => by
    simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact mem_vecSupp.mpr (by linarith)
  have hpos_card : (S \ negSupp w).card = 2 := by
    rw [Finset.card_sdiff hneg_sub, hs4, hq2]
  obtain ⟨i0, i1, h01, hpos_eq⟩ := Finset.card_eq_two.mp hpos_card
  obtain ⟨i2, i3, h23, hneg_eq⟩ := Finset.card_eq_two.mp hq2
  have hS_eq : S = {i0, i1, i2, i3} := by
    have hu := Finset.sdiff_union_of_subset hneg_sub
    rw [hpos_eq, hneg_eq] at hu
    ext x; rw [← hu]; simp; tauto
  have hdisj : ∀ x ∈ ({i0, i1} : Finset (Fin n)), x ∉ ({i2, i3} : Finset (Fin n)) := by
    intro x hx; rw [← hpos_eq] at hx; rw [← hneg_eq]; exact (Finset.mem_sdiff.mp hx).2
  have h02 : i0 ≠ i2 := fun h => hdisj i0 (by simp) (by simp [h])
  have h03 : i0 ≠ i3 := fun h => hdisj i0 (by simp) (by simp [h])
  have h12 : i1 ≠ i2 := fun h => hdisj i1 (by simp) (by simp [h])
  have h13 : i1 ≠ i3 := fun h => hdisj i1 (by simp) (by simp [h])
  have hw_pos : ∀ x ∈ ({i0, i1} : Finset (Fin n)), w x = 1 := by
    intro x hx
    rw [← hpos_eq, Finset.mem_sdiff] at hx
    have hne0 : w x ≠ 0 := mem_vecSupp.mp hx.1
    have hnem1 : w x ≠ -1 := fun h => hx.2 (by simp [negSupp, h])
    rcases hw x with h | h | h
    · exact absurd h hnem1
    · exact absurd h hne0
    · exact h
  have hw_neg : ∀ x ∈ ({i2, i3} : Finset (Fin n)), w x = -1 := by
    intro x hx; rw [← hneg_eq] at hx
    exact (Finset.mem_filter.mp hx).2
  have hw0 : w i0 = 1 := hw_pos i0 (by simp)
  have hw1 : w i1 = 1 := hw_pos i1 (by simp)
  have hw2 : w i2 = -1 := hw_neg i2 (by simp)
  have hw3 : w i3 = -1 := hw_neg i3 (by simp)
  have hi0S : i0 ∈ S := by rw [hS_eq]; simp
  have hi1S : i1 ∈ S := by rw [hS_eq]; simp
  have hi2S : i2 ∈ S := by rw [hS_eq]; simp
  have hi3S : i3 ∈ S := by rw [hS_eq]; simp
  -- Orthogonality: `a i0 + a i1 = a i2 + a i3`
  have ha_orth : a i0 + a i1 = a i2 + a i3 := by
    have hsum_S : dot w a = ∑ x ∈ S, w x * a x := by
      unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxS; have hwx : w x = 0 := Classical.byContradiction fun h => hxS (mem_vecSupp.mpr h)
      rw [hwx, zero_mul]
    rw [hsum_S, hS_eq] at horth
    simp only [Finset.sum_insert (by simp [h01, h02, h03] : i0 ∉ ({i1, i2, i3} : Finset (Fin n))),
      Finset.sum_insert (by simp [h12, h13] : i1 ∉ ({i2, i3} : Finset (Fin n))),
      Finset.sum_insert (by simp [h23] : i2 ∉ ({i3} : Finset (Fin n))),
      Finset.sum_singleton, hw0, hw1, hw2, hw3] at horth
    linarith
  have ha_ne : a i0 ≠ 0 ∨ a i1 ≠ 0 ∨ a i2 ≠ 0 ∨ a i3 ≠ 0 := by
    rcases hne with ⟨x, hxS, hax⟩
    change x ∈ S at hxS; rw [hS_eq] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl | rfl <;> tauto
  -- Define explicit bijection `φ : Fin 10 → ({x : Fin n // x ∈ S} → ℝ)` enumerating `G_S`!
  let mkB (b0 b1 b2 b3 : ℝ) : {x : Fin n // x ∈ S} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2 else b3
  let φ : Fin 10 → ({x : Fin n // x ∈ S} → ℝ) :=
    ![mkB 1 1 0 0, mkB 0 0 1 1,
      mkB 1 0 1 1, mkB 0 1 0 0,
      mkB 0 1 1 1, mkB 1 0 0 0,
      mkB 1 1 1 0, mkB 0 0 0 1,
      mkB 1 1 0 1, mkB 0 0 1 0]
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ S} → ℝ),
      ∑ x : {x : Fin n // x ∈ S}, f x.1 * b x =
        f i0 * b ⟨i0, hi0S⟩ + f i1 * b ⟨i1, hi1S⟩ + f i2 * b ⟨i2, hi2S⟩ + f i3 * b ⟨i3, hi3S⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ S}) =
        {⟨i0, hi0S⟩, ⟨i1, hi1S⟩, ⟨i2, hi2S⟩, ⟨i3, hi3S⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hS_eq] at hx; simpa using hx
    rw [huniv]
    have n0 : (⟨i0, hi0S⟩ : {x : Fin n // x ∈ S}) ∉ ({⟨i1, hi1S⟩, ⟨i2, hi2S⟩, ⟨i3, hi3S⟩} : Finset _) := by
      simp [h01, h02, h03]
    have n1 : (⟨i1, hi1S⟩ : {x : Fin n // x ∈ S}) ∉ ({⟨i2, hi2S⟩, ⟨i3, hi3S⟩} : Finset _) := by
      simp [h12, h13]
    have n2 : (⟨i2, hi2S⟩ : {x : Fin n // x ∈ S}) ∉ ({⟨i3, hi3S⟩} : Finset _) := by simp [h23]
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]; ring
  have hmkB_vals : ∀ b0 b1 b2 b3 : ℝ,
      mkB b0 b1 b2 b3 ⟨i0, hi0S⟩ = b0 ∧ mkB b0 b1 b2 b3 ⟨i1, hi1S⟩ = b1 ∧
      mkB b0 b1 b2 b3 ⟨i2, hi2S⟩ = b2 ∧ mkB b0 b1 b2 b3 ⟨i3, hi3S⟩ = b3 := by
    intro b0 b1 b2 b3; refine ⟨by simp [mkB], by simp [mkB, h01.symm],
      by simp [mkB, h02.symm, h12.symm], by simp [mkB, h03.symm, h13.symm, h23.symm]⟩
  have hmkB_inj : ∀ b0 b1 b2 b3 c0 c1 c2 c3 : ℝ,
      mkB b0 b1 b2 b3 = mkB c0 c1 c2 c3 → b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 := by
    intro b0 b1 b2 b3 c0 c1 c2 c3 h
    have hv := hmkB_vals b0 b1 b2 b3; have hwv := hmkB_vals c0 c1 c2 c3
    exact ⟨by rw [← hv.1, ← hwv.1, h], by rw [← hv.2.1, ← hwv.2.1, h],
           by rw [← hv.2.2.1, ← hwv.2.2.1, h], by rw [← hv.2.2.2, ← hwv.2.2.2, h]⟩
  -- Prove `φ` is a bijection from `Fin 10` onto `G_S`
  have hmkB_mem : ∀ b0 b1 b2 b3 : ℝ, (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) → (b3 = 0 ∨ b3 = 1) →
      b0 + b1 - b2 - b3 ≠ 0 → mkB b0 b1 b2 b3 ∈ G_S := by
    intro b0 b1 b2 b3 h0 h1 h2 h3 hne_w
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_⟩
    rw [hsum_sub, (hmkB_vals _ _ _ _).1, (hmkB_vals _ _ _ _).2.1, (hmkB_vals _ _ _ _).2.2.1,
        (hmkB_vals _ _ _ _).2.2.2, hw0, hw1, hw2, hw3]
    intro hz; exact hne_w (by linarith)
  have hφ_mem : ∀ k : Fin 10, φ k ∈ G_S := by
    intro k
    fin_cases k <;> exact hmkB_mem _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hφ_inj : Function.Injective φ := by
    let code : Fin 10 → ℕ × ℕ × ℕ × ℕ :=
      ![(1,1,0,0), (0,0,1,1), (1,0,1,1), (0,1,0,0), (0,1,1,1),
        (1,0,0,0), (1,1,1,0), (0,0,0,1), (1,1,0,1), (0,0,1,0)]
    have hcode_eq : ∀ k : Fin 10,
        (φ k ⟨i0, hi0S⟩, φ k ⟨i1, hi1S⟩, φ k ⟨i2, hi2S⟩, φ k ⟨i3, hi3S⟩) =
        (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2.1 : ℝ), ((code k).2.2.2 : ℝ)) := by
      intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
    have hcode_inj : Function.Injective code := by decide
    intro k1 k2 heq
    apply hcode_inj
    have h1 := hcode_eq k1; have h2 := hcode_eq k2; rw [heq] at h1
    have ht := h1.symm.trans h2
    simp only [Prod.mk.injEq, Nat.cast_inj] at ht
    exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 ht.2.2.2))
  have hφ_surj : ∀ b ∈ G_S, ∃ k : Fin 10, φ k = b := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0S⟩
    have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1S⟩
    have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2S⟩
    have hb3 := mem_boolCubeOn.mp hb.1 ⟨i3, hi3S⟩
    have hne_w := hb.2
    rw [hsum_sub, hw0, hw1, hw2, hw3] at hne_w
    have hmk_eq : b = mkB (b ⟨i0, hi0S⟩) (b ⟨i1, hi1S⟩) (b ⟨i2, hi2S⟩) (b ⟨i3, hi3S⟩) := by
      ext ⟨x, hx⟩; simp only [mkB]
      rw [hS_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp
      · simp [h01.symm]
      · simp [h02.symm, h12.symm]
      · simp [h03.symm, h13.symm, h23.symm]
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3
    all_goals try (rw [h0, h1, h2, h3] at hne_w; norm_num at hne_w)
    · exact ⟨7, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨9, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨1, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨3, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨4, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨5, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨2, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨0, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨8, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
    · exact ⟨6, by rw [hmk_eq, h0, h1, h2, h3]; rfl⟩
  have hcard10 : G_S.card = 10 := by
    have := Finset.card_bij (s := (Finset.univ : Finset (Fin 10))) (t := G_S)
      (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
      (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
    simpa using this.symm
  refine ⟨hcard10, ?_⟩
  -- Relate `a·(φ k) - (a i0 + a i1)` to `![0, 0, a i0, -a i0, a i1, -a i1, a i2, -a i2, a i3, -a i3]`!
  let s_val := a i0 + a i1
  let f10 : Fin 10 → ℝ := ![0, 0, a i0, -a i0, a i1, -a i1, a i2, -a i2, a i3, -a i3]
  have hshift : ∀ k : Fin 10, (∑ x : {x : Fin n // x ∈ S}, a x.1 * φ k x) - s_val = f10 k := by
    intro k
    fin_cases k <;>
    · rw [hsum_sub]
      simp [φ, f10, s_val, hmkB_vals]
      try linarith
  have hbij_pairs : ((G_S ×ˢ G_S).filter (fun p => (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.1 x) =
      (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.2 x))).card = pairEqCount f10 := by
    unfold pairEqCount
    symm
    refine Finset.card_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_product.mpr ⟨hφ_mem p.1, hφ_mem p.2⟩, ?_⟩
      have h1 := hshift p.1; have h2 := hshift p.2; linarith [hp.2]
    · intro p1 _ p2 _ heq
      exact Prod.ext (hφ_inj (Prod.mk.inj heq).1) (hφ_inj (Prod.mk.inj heq).2)
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨k1, hk1⟩ := hφ_surj q.1 hq.1.1
      obtain ⟨k2, hk2⟩ := hφ_surj q.2 hq.1.2
      refine ⟨(k1, k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hk1 hk2⟩
      have h1 := hshift k1; have h2 := hshift k2; rw [hk1] at h1; rw [hk2] at h2; linarith [hq.2]
  rw [hbij_pairs]
  exact l2_collision_42 (a i0) (a i1) (a i2) (a i3) ha_orth ha_ne

/-- L2 collision bound for a `(3, 1)` sign vector `w` on its support `S` (`|G_S| = 5`):
for any `a` orthogonal to `w` with `∃ x ∈ S, a x ≠ 0`, `|{(b1, b2) ∈ G_S × G_S : a·b1 = a·b2}| ≤ 11`
and `|G_S| = 5`. -/
private lemma l2_collision_on_31 {n : ℕ} (w a : Fin n → ℝ) (hw : IsSignVec w)
    (hs3 : (vecSupp w).card = 3) (hq1 : (negSupp w).card = 1)
    (horth : dot w a = 0) (hne : ∃ x ∈ vecSupp w, a x ≠ 0) :
    let S := vecSupp w
    let G_S := (boolCubeOn {x : Fin n // x ∈ S}).filter (fun b => ∑ x : {x : Fin n // x ∈ S}, w x.1 * b x ≠ 0)
    G_S.card = 5 ∧
    ((G_S ×ˢ G_S).filter (fun p => (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.1 x) =
                                    (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.2 x))).card ≤ 11 := by
  intro S G_S
  have hneg_sub : negSupp w ⊆ S := fun x hx => by
    simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact mem_vecSupp.mpr (by linarith)
  have hpos_card : (S \ negSupp w).card = 2 := by
    rw [Finset.card_sdiff hneg_sub, hs3, hq1]
  obtain ⟨i0, i1, h01, hpos_eq⟩ := Finset.card_eq_two.mp hpos_card
  obtain ⟨i2, hneg_eq⟩ := Finset.card_eq_one.mp hq1
  have hS_eq : S = {i0, i1, i2} := by
    have hu := Finset.sdiff_union_of_subset hneg_sub
    rw [hpos_eq, hneg_eq] at hu
    ext x; rw [← hu]; simp
  have h02 : i0 ≠ i2 := fun h => by
    have hx : i0 ∈ S \ negSupp w := by rw [hpos_eq]; simp
    exact (Finset.mem_sdiff.mp hx).2 (by rw [hneg_eq]; simp [h])
  have h12 : i1 ≠ i2 := fun h => by
    have hx : i1 ∈ S \ negSupp w := by rw [hpos_eq]; simp
    exact (Finset.mem_sdiff.mp hx).2 (by rw [hneg_eq]; simp [h])
  have hw_pos : ∀ x ∈ ({i0, i1} : Finset (Fin n)), w x = 1 := by
    intro x hx; rw [← hpos_eq, Finset.mem_sdiff] at hx
    rcases hw x with h | h | h
    · exact absurd (by simp [negSupp, h]) hx.2
    · exact absurd h (mem_vecSupp.mp hx.1)
    · exact h
  have hw0 : w i0 = 1 := hw_pos i0 (by simp)
  have hw1 : w i1 = 1 := hw_pos i1 (by simp)
  have hw2 : w i2 = -1 := by
    have : i2 ∈ negSupp w := by rw [hneg_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hi0S : i0 ∈ S := by rw [hS_eq]; simp
  have hi1S : i1 ∈ S := by rw [hS_eq]; simp
  have hi2S : i2 ∈ S := by rw [hS_eq]; simp
  have ha_orth : a i2 = a i0 + a i1 := by
    have hsum_S : dot w a = ∑ x ∈ S, w x * a x := by
      unfold dot; symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hxS; have hwx : w x = 0 := Classical.byContradiction fun h => hxS (mem_vecSupp.mpr h)
      rw [hwx, zero_mul]
    rw [hsum_S, hS_eq] at horth
    simp only [Finset.sum_insert (by simp [h01, h02] : i0 ∉ ({i1, i2} : Finset (Fin n))),
      Finset.sum_insert (by simp [h12] : i1 ∉ ({i2} : Finset (Fin n))),
      Finset.sum_singleton, hw0, hw1, hw2] at horth
    linarith
  have ha_ne : a i0 ≠ 0 ∨ a i1 ≠ 0 := by
    rcases hne with ⟨x, hxS, hax⟩
    change x ∈ S at hxS; rw [hS_eq] at hxS; simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact Or.inl hax
    · exact Or.inr hax
    · by_contra h; push_neg at h; exact hax (by linarith)
  let mkB (b0 b1 b2 : ℝ) : {x : Fin n // x ∈ S} → ℝ := fun x =>
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else b2
  let φ : Fin 5 → ({x : Fin n // x ∈ S} → ℝ) :=
    ![mkB 1 0 0, mkB 0 1 0, mkB 1 1 0, mkB 0 0 1, mkB 1 1 1]
  have hsum_sub : ∀ (f : Fin n → ℝ) (b : {x : Fin n // x ∈ S} → ℝ),
      ∑ x : {x : Fin n // x ∈ S}, f x.1 * b x =
        f i0 * b ⟨i0, hi0S⟩ + f i1 * b ⟨i1, hi1S⟩ + f i2 * b ⟨i2, hi2S⟩ := by
    intro f b
    have huniv : (Finset.univ : Finset {x : Fin n // x ∈ S}) =
        {⟨i0, hi0S⟩, ⟨i1, hi1S⟩, ⟨i2, hi2S⟩} := by
      ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hS_eq] at hx; simpa using hx
    rw [huniv]
    have n0 : (⟨i0, hi0S⟩ : {x : Fin n // x ∈ S}) ∉ ({⟨i1, hi1S⟩, ⟨i2, hi2S⟩} : Finset _) := by simp [h01, h02]
    have n1 : (⟨i1, hi1S⟩ : {x : Fin n // x ∈ S}) ∉ ({⟨i2, hi2S⟩} : Finset _) := by simp [h12]
    rw [Finset.sum_insert n0, Finset.sum_insert n1, Finset.sum_singleton]; ring
  have hmkB_vals : ∀ b0 b1 b2 : ℝ,
      mkB b0 b1 b2 ⟨i0, hi0S⟩ = b0 ∧ mkB b0 b1 b2 ⟨i1, hi1S⟩ = b1 ∧ mkB b0 b1 b2 ⟨i2, hi2S⟩ = b2 := by
    intro b0 b1 b2; exact ⟨by simp [mkB], by simp [mkB, h01.symm], by simp [mkB, h02.symm, h12.symm]⟩
  have hmkB_inj : ∀ b0 b1 b2 c0 c1 c2 : ℝ,
      mkB b0 b1 b2 = mkB c0 c1 c2 → b0 = c0 ∧ b1 = c1 ∧ b2 = c2 := by
    intro b0 b1 b2 c0 c1 c2 h
    have hv := hmkB_vals b0 b1 b2; have hwv := hmkB_vals c0 c1 c2
    exact ⟨by rw [← hv.1, ← hwv.1, h], by rw [← hv.2.1, ← hwv.2.1, h], by rw [← hv.2.2, ← hwv.2.2, h]⟩
  have hmkB_mem : ∀ b0 b1 b2 : ℝ, (b0 = 0 ∨ b0 = 1) → (b1 = 0 ∨ b1 = 1) → (b2 = 0 ∨ b2 = 1) →
      b0 + b1 - b2 ≠ 0 → mkB b0 b1 b2 ∈ G_S := by
    intro b0 b1 b2 h0 h1 h2 hne_w
    refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by simp only [mkB]; split_ifs <;> assumption), ?_⟩
    rw [hsum_sub, (hmkB_vals _ _ _).1, (hmkB_vals _ _ _).2.1, (hmkB_vals _ _ _).2.2, hw0, hw1, hw2]
    intro hz; exact hne_w (by linarith)
  have hφ_mem : ∀ k : Fin 5, φ k ∈ G_S := by
    intro k; fin_cases k <;> exact hmkB_mem _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hφ_inj : Function.Injective φ := by
    let code : Fin 5 → ℕ × ℕ × ℕ := ![(1,0,0), (0,1,0), (1,1,0), (0,0,1), (1,1,1)]
    have hcode_eq : ∀ k : Fin 5,
        (φ k ⟨i0, hi0S⟩, φ k ⟨i1, hi1S⟩, φ k ⟨i2, hi2S⟩) =
        (((code k).1 : ℝ), ((code k).2.1 : ℝ), ((code k).2.2 : ℝ)) := by
      intro k; fin_cases k <;> simp [φ, code, hmkB_vals]
    have hcode_inj : Function.Injective code := by decide
    intro k1 k2 heq
    apply hcode_inj
    have h1 := hcode_eq k1; have h2 := hcode_eq k2; rw [heq] at h1
    have ht := h1.symm.trans h2
    simp only [Prod.mk.injEq, Nat.cast_inj] at ht
    exact Prod.ext ht.1 (Prod.ext ht.2.1 ht.2.2)
  have hφ_surj : ∀ b ∈ G_S, ∃ k : Fin 5, φ k = b := by
    intro b hb; rw [Finset.mem_filter] at hb
    have hb0 := mem_boolCubeOn.mp hb.1 ⟨i0, hi0S⟩
    have hb1 := mem_boolCubeOn.mp hb.1 ⟨i1, hi1S⟩
    have hb2 := mem_boolCubeOn.mp hb.1 ⟨i2, hi2S⟩
    have hne_w := hb.2; rw [hsum_sub, hw0, hw1, hw2] at hne_w
    have hmk_eq : b = mkB (b ⟨i0, hi0S⟩) (b ⟨i1, hi1S⟩) (b ⟨i2, hi2S⟩) := by
      ext ⟨x, hx⟩; simp only [mkB]
      rw [hS_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp
      · simp [h01.symm]
      · simp [h02.symm, h12.symm]
    rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
    all_goals try (rw [h0, h1, h2] at hne_w; norm_num at hne_w)
    · exact ⟨3, by rw [hmk_eq, h0, h1, h2]; rfl⟩
    · exact ⟨1, by rw [hmk_eq, h0, h1, h2]; rfl⟩
    · exact ⟨0, by rw [hmk_eq, h0, h1, h2]; rfl⟩
    · exact ⟨2, by rw [hmk_eq, h0, h1, h2]; rfl⟩
    · exact ⟨4, by rw [hmk_eq, h0, h1, h2]; rfl⟩
  have hcard5 : G_S.card = 5 := by
    have := Finset.card_bij (s := (Finset.univ : Finset (Fin 5))) (t := G_S)
      (fun k _ => φ k) (fun k _ => hφ_mem k) (fun _ _ _ _ h => hφ_inj h)
      (fun b hb => let ⟨k, hk⟩ := hφ_surj b hb; ⟨k, Finset.mem_univ k, hk⟩)
    simpa using this.symm
  refine ⟨hcard5, ?_⟩
  let f5 : Fin 5 → ℝ := ![a i0, a i1, a i0 + a i1, a i0 + a i1, 2 * (a i0 + a i1)]
  have hval : ∀ k : Fin 5, (∑ x : {x : Fin n // x ∈ S}, a x.1 * φ k x) = f5 k := by
    intro k; fin_cases k <;>
    · rw [hsum_sub]
      simp [φ, f5, hmkB_vals]
      try linarith
  have hbij_pairs : ((G_S ×ˢ G_S).filter (fun p => (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.1 x) =
      (∑ x : {x : Fin n // x ∈ S}, a x.1 * p.2 x))).card = pairEqCount f5 := by
    unfold pairEqCount; symm
    refine Finset.card_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_product.mpr ⟨hφ_mem p.1, hφ_mem p.2⟩, by rw [hval, hval]; exact hp.2⟩
    · intro p1 _ p2 _ heq; exact Prod.ext (hφ_inj (Prod.mk.inj heq).1) (hφ_inj (Prod.mk.inj heq).2)
    · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
      obtain ⟨k1, hk1⟩ := hφ_surj q.1 hq.1.1; obtain ⟨k2, hk2⟩ := hφ_surj q.2 hq.1.2
      refine ⟨(k1, k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hk1 hk2⟩
      rw [← hval, ← hval, hk1, hk2]; exact hq.2
  rw [hbij_pairs]
  exact l2_collision_31 (a i0) (a i1) ha_ne

set_option maxHeartbeats 800000 in
/-- **Complete Disjoint-Support (`e = 0`) Closure:**
If `vecSupp w2` and `vecSupp w3` are disjoint, `w2` is `(4, 2)`, `w3` is `(4, 2)` or `(3, 1)`,
and `v` is non-twin orthogonal to `v1 > 0`, `w2`, `w3`, then `2 * |H_v ∩ G23| < |G23|`. -/
lemma cond_density_G23_disjoint {n : ℕ} {v1 w2 w3 v : Fin n → ℝ}
    (hv1 : ∀ i, 0 < v1 i) (hv_ne : v ≠ 0) (hd1 : dot v v1 = 0) (hnt : ¬ IsTwinVec v)
    (hw2 : IsSignVec w2) (hw3 : IsSignVec w3)
    (hs2 : (vecSupp w2).card = 4 ∧ (negSupp w2).card = 2)
    (hs3 : ((vecSupp w3).card = 4 ∧ (negSupp w3).card = 2) ∨
           ((vecSupp w3).card = 3 ∧ (negSupp w3).card = 1))
    (hdisj : Disjoint (vecSupp w2) (vecSupp w3))
    (hd2 : dot w2 v = 0) (hd3 : dot w3 v = 0) :
    2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card := by
  let S2 := vecSupp w2
  let S3 := vecSupp w3
  let U := S2 ∪ S3
  have h2U : ∀ x ∉ U, w2 x = 0 := fun x hx => Classical.byContradiction fun h =>
    hx (Finset.mem_union_left S3 (mem_vecSupp.mpr h))
  have h3U : ∀ x ∉ U, w3 x = 0 := fun x hx => Classical.byContradiction fun h =>
    hx (Finset.mem_union_right S2 (mem_vecSupp.mpr h))
  -- Helper: Tier A density of `w2` and `w3`
  have hA_of_sign : ∀ w : Fin n → ℝ, IsSignVec w →
      (((vecSupp w).card = 4 ∧ (negSupp w).card = 2) ∨
       ((vecSupp w).card = 3 ∧ (negSupp w).card = 1)) → IsTierA w := by
    intro w hw hsq
    refine ⟨?_, 1, w, one_ne_zero, hw, by simp, ?_⟩
    · have hcard := equal_mag_slice_card hw 0
      rw [Fintype.card_fin] at hcard
      have hex : ∃ k : ℕ, (0 : ℝ) + ((negSupp w).card : ℝ) = (k : ℝ) := ⟨(negSupp w).card, by simp⟩
      rw [dif_pos hex] at hcard
      have hck : Classical.choose hex = (negSupp w).card := by
        have : ((Classical.choose hex : ℕ) : ℝ) = ((negSupp w).card : ℝ) := by linarith [Classical.choose_spec hex]
        exact Nat.cast_inj.mp this
      rw [hck] at hcard
      have hs_le : (vecSupp w).card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ (vecSupp w)
      rcases hsq with ⟨h4, h2⟩ | ⟨h3, h1⟩
      · rw [h4, h2] at hcard
        have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
          calc 2 ^ n = 2 ^ ((n - 4) + 4) := by congr 1; omega
            _ = 16 * 2 ^ (n - 4) := by rw [pow_add]; ring
        rw [hcard, hpow]; norm_num [Nat.choose]; ring
      · rw [h3, h1] at hcard
        have hpow : 2 ^ n = 8 * 2 ^ (n - 3) := by
          calc 2 ^ n = 2 ^ ((n - 3) + 3) := by congr 1; omega
            _ = 8 * 2 ^ (n - 3) := by rw [pow_add]; ring
        rw [hcard, hpow]; norm_num [Nat.choose]; ring
    · rcases hsq with ⟨h4, h2⟩ | ⟨h3, h1⟩
      · exact Or.inr ⟨h4, h2⟩
      · exact Or.inl ⟨h3, Or.inl h1⟩
  have hA2 : IsTierA w2 := hA_of_sign w2 hw2 (Or.inl hs2)
  have hA3 : IsTierA w3 := hA_of_sign w3 hw3 hs3
  -- Helper: if `v` is orthogonal to Tier A `w`, then `2 * |H_v ∩ G_w| < |G_w|`
  have hcond_single : ∀ w : Fin n → ℝ, IsTierA w → dot w v = 0 →
      2 * ((boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0)).card := by
    intro w hAw hdw
    have hG_add : ((boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0)).card +
        ((boolCubeOn (Fin n)).filter (fun b => dot w b = 0)).card = 2 ^ n := by
      have h := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot w b = 0)
      rw [card_boolCubeOn, Fintype.card_fin] at h
      have hne : (boolCubeOn (Fin n)).filter (fun b => ¬ dot w b = 0) =
          (boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0) := by ext b; simp [ne_eq]
      rw [hne] at h; omega
    have hsplit : ((boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0 ∧ dot v b = 0)).card +
        (((boolCubeOn (Fin n)).filter (fun b => dot w b = 0)) ∩
         ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0))).card =
        ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).card := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)) (p := fun b => dot w b = 0)
      have hA : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).filter (fun b => dot w b = 0) =
          ((boolCubeOn (Fin n)).filter (fun b => dot w b = 0)) ∩
          ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)) := by ext b; simp; tauto
      have hB : ((boolCubeOn (Fin n)).filter (fun b => dot v b = 0)).filter (fun b => ¬ dot w b = 0) =
          (boolCubeOn (Fin n)).filter (fun b => dot w b ≠ 0 ∧ dot v b = 0) := by ext b; simp [ne_eq]; tauto
      rw [hA, hB] at h1; omega
    have hpow : 0 < 2 ^ n := Nat.two_pow_pos n
    have hHw := hAw.1
    rcases no_twin_tier_classification hv1 hv_ne hd1 hnt with hA | hB | hC | hD
    · have hov := overlap_AA hAw hA hdw; have hHv := hA.1; omega
    · have hov := overlap_AB hAw hB hdw; have hHv := hB.1; omega
    · have hov := overlap_AC hAw hC hdw; have hHv := hC.1; omega
    · have h3 := cond_density_tierD_lt_one_third (Or.inl hAw) hD hdw; omega
  -- Helper: if `v` vanishes on `S2` (disjoint from `S3`), then `|H_v ∩ G23| / |G23| = |H_v ∩ G3| / |G3|`!
  have hvanish : ∀ (wa wb : Fin n → ℝ), Disjoint (vecSupp wa) (vecSupp wb) →
      (∀ x ∈ vecSupp wa, v x = 0) →
      (2 * ((boolCubeOn (Fin n)).filter (fun b => dot wb b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot wb b ≠ 0)).card) →
      (0 < ((boolCubeOn {x : Fin n // x ∈ vecSupp wa}).filter
        (fun b => ∑ x : {x : Fin n // x ∈ vecSupp wa}, wa x.1 * b x ≠ 0)).card) →
      2 * ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0 ∧ dot v b = 0)).card <
        ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0)).card := by
    intro wa wb hdj hv_zero hlt_b hGa_pos
    let Sa := vecSupp wa
    let Ga := (boolCubeOn {x : Fin n // x ∈ Sa}).filter
      (fun b => ∑ x : {x : Fin n // x ∈ Sa}, wa x.1 * b x ≠ 0)
    -- Product factorization over `Sa` and `Sa^c`!
    have hfac : ∀ (P : (Fin n → ℝ) → Prop),
        (∀ b1 b2 : Fin n → ℝ, (∀ x ∉ Sa, b1 x = b2 x) → (P b1 ↔ P b2)) →
        ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ P b)).card =
          Ga.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
            (fun bC => P (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩))).card := by
      intro P hP
      let B := (boolCubeOn {x : Fin n // x ∉ Sa}).filter
        (fun bC => P (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩))
      rw [← Finset.card_product]
      refine Finset.card_bij (fun b _ => (fun x : {x : Fin n // x ∈ Sa} => b x.1,
                                          fun x : {x : Fin n // x ∉ Sa} => b x.1)) ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_filter] at hb
        rw [Finset.mem_product]
        have hdot_a : dot wa b = ∑ x : {x : Fin n // x ∈ Sa}, wa x.1 * b x.1 := by
          unfold dot; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ Sa)]
          have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x ∈ Sa), wa x * b x = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hwx : wa x = 0 := Classical.byContradiction fun h => (Finset.mem_filter.mp hx).2 (mem_vecSupp.mpr h)
              rw [hwx, zero_mul]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x1 _ x2 _ h; exact congrArg Subtype.val h
          · intro y _; exact ⟨y.1, by simp [y.2], rfl⟩
          · intro x _; rfl
        refine ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1),
                  by simpa [hdot_a] using hb.2.1⟩,
                Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1), ?_⟩⟩
        exact (hP b _ (fun x hx => by simp [hx])).mp hb.2.2
      · intro b1 _ b2 _ heq; ext x
        by_cases hx : x ∈ Sa
        · exact congrFun (Prod.mk.inj heq).1 ⟨x, hx⟩
        · exact congrFun (Prod.mk.inj heq).2 ⟨x, hx⟩
      · intro p hp; rw [Finset.mem_product] at hp
        rcases hp with ⟨hp1, hp2⟩; rw [Finset.mem_filter] at hp1 hp2
        let b : Fin n → ℝ := fun x => if hx : x ∈ Sa then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
        refine ⟨b, Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [b]; split_ifs with hx
            · exact mem_boolCubeOn.mp hp1.1 ⟨x, hx⟩
            · exact mem_boolCubeOn.mp hp2.1 ⟨x, hx⟩), ?_, ?_⟩, ?_⟩
        · have hdot_a : dot wa b = ∑ x : {x : Fin n // x ∈ Sa}, wa x.1 * p.1 x := by
            unfold dot; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ Sa)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : Fin n => ¬ x ∈ Sa), wa x * b x = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hwx : wa x = 0 := Classical.byContradiction fun h => (Finset.mem_filter.mp hx).2 (mem_vecSupp.mpr h)
                rw [hwx, zero_mul]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x1 _ x2 _ h; exact congrArg Subtype.val h
            · intro y _; exact ⟨y.1, by simp [y.2], rfl⟩
            · intro x hx; simp [b, (Finset.mem_filter.mp hx).2]
          rw [hdot_a]; exact hp1.2
        · exact (hP _ b (fun x hx => by simp [b, hx])).mp hp2.2
        · exact Prod.ext (funext fun x => by simp [b, x.2]) (funext fun x => by simp [b, x.2])
    have hP1 : ∀ b1 b2 : Fin n → ℝ, (∀ x ∉ Sa, b1 x = b2 x) →
        (dot wb b1 ≠ 0 ∧ dot v b1 = 0 ↔ dot wb b2 ≠ 0 ∧ dot v b2 = 0) := by
      intro b1 b2 heq
      have hdb : dot wb b1 = dot wb b2 := Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ Sa
        · have hwb : wb x = 0 := Classical.byContradiction fun h =>
            Finset.disjoint_left.mp hdj hx (mem_vecSupp.mpr h)
          rw [hwb, zero_mul, zero_mul]
        · rw [heq x hx]
      have hdv : dot v b1 = dot v b2 := Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ Sa; · rw [hv_zero x hx, zero_mul, zero_mul]
        · rw [heq x hx]
      rw [hdb, hdv]
    have hP2 : ∀ b1 b2 : Fin n → ℝ, (∀ x ∉ Sa, b1 x = b2 x) → (dot wb b1 ≠ 0 ↔ dot wb b2 ≠ 0) := by
      intro b1 b2 heq
      have hdb : dot wb b1 = dot wb b2 := Finset.sum_congr rfl fun x _ => by
        by_cases hx : x ∈ Sa
        · have hwb : wb x = 0 := Classical.byContradiction fun h =>
            Finset.disjoint_left.mp hdj hx (mem_vecSupp.mpr h)
          rw [hwb, zero_mul, zero_mul]
        · rw [heq x hx]
      rw [hdb]
    -- Also relate `|{(b) : P b}| = 2^(Sa.card) * |{bC : P (0, bC)}|`!
    have hproj_full : ∀ (P : (Fin n → ℝ) → Prop),
        (∀ b1 b2 : Fin n → ℝ, (∀ x ∉ Sa, b1 x = b2 x) → (P b1 ↔ P b2)) →
        ((boolCubeOn (Fin n)).filter P).card =
          2 ^ Sa.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
            (fun bC => P (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩))).card := by
      intro P hP
      have hcube : (boolCubeOn {x : Fin n // x ∈ Sa}).card = 2 ^ Sa.card := by
        rw [card_boolCubeOn, Fintype.card_coe]
      rw [← hcube, ← Finset.card_product]
      refine Finset.card_bij (fun b _ => (fun x : {x : Fin n // x ∈ Sa} => b x.1,
                                          fun x : {x : Fin n // x ∉ Sa} => b x.1)) ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_product]
        exact ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1),
               Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1),
                 (hP b _ (fun x hx => by simp [hx])).mp hb.2⟩⟩
      · intro b1 _ b2 _ heq; ext x
        by_cases hx : x ∈ Sa; exact congrFun (Prod.mk.inj heq).1 ⟨x, hx⟩
        exact congrFun (Prod.mk.inj heq).2 ⟨x, hx⟩
      · intro p hp; rw [Finset.mem_product] at hp; rcases hp with ⟨hp1, hp2⟩
        rw [Finset.mem_filter] at hp2
        let b : Fin n → ℝ := fun x => if hx : x ∈ Sa then p.1 ⟨x, hx⟩ else p.2 ⟨x, hx⟩
        refine ⟨b, Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [b]; split_ifs with hx
            · exact mem_boolCubeOn.mp hp1 ⟨x, hx⟩
            · exact mem_boolCubeOn.mp hp2.1 ⟨x, hx⟩),
          (hP _ b (fun x hx => by simp [b, hx])).mp hp2.2⟩,
          Prod.ext (funext fun x => by simp [b, x.2]) (funext fun x => by simp [b, x.2])⟩
    have hfac1 := hfac (fun b => dot wb b ≠ 0 ∧ dot v b = 0) hP1
    have hfac2 := hfac (fun b => dot wb b ≠ 0) hP2
    have hpf1 := hproj_full (fun b => dot wb b ≠ 0 ∧ dot v b = 0) hP1
    have hpf2 := hproj_full (fun b => dot wb b ≠ 0) hP2
    dsimp only at hfac1 hfac2 hpf1 hpf2
    have hfac1' : ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0 ∧ dot v b = 0)).card =
        Ga.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
          (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0 ∧
                     dot v (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) = 0)).card := by
      convert hfac1 using 1; · congr 1; ext b; simp
      · congr 2; ext bC; simp
    have hfac2' : ((boolCubeOn (Fin n)).filter (fun b => dot wa b ≠ 0 ∧ dot wb b ≠ 0)).card =
        Ga.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
          (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0)).card := by
      convert hfac2 using 1; · congr 1; ext b; simp
      · congr 2; ext bC; simp
    have hpf1' : ((boolCubeOn (Fin n)).filter (fun b => dot wb b ≠ 0 ∧ dot v b = 0)).card =
        2 ^ Sa.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
          (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0 ∧
                     dot v (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) = 0)).card := by
      convert hpf1 using 1; · congr 1; ext b; simp
      · congr 2; ext bC; simp
    have hpf2' : ((boolCubeOn (Fin n)).filter (fun b => dot wb b ≠ 0)).card =
        2 ^ Sa.card * ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
          (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0)).card := by
      convert hpf2 using 1; · congr 1; ext b; simp
      · congr 2; ext bC; simp
    rw [hfac1', hfac2']
    rw [hpf1', hpf2'] at hlt_b
    have hpow_pos : 0 < 2 ^ Sa.card := Nat.two_pow_pos _
    set c1 := ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
        (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0 ∧
                   dot v (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) = 0)).card
    set c2 := ((boolCubeOn {x : Fin n // x ∉ Sa}).filter
        (fun bC => dot wb (fun x => if hx : x ∈ Sa then 0 else bC ⟨x, hx⟩) ≠ 0)).card
    have hlt_C : 2 * c1 < c2 := by
      have hmul : 2 ^ Sa.card * (2 * c1) < 2 ^ Sa.card * c2 := by
        calc 2 ^ Sa.card * (2 * c1) = 2 * (2 ^ Sa.card * c1) := by ring
          _ < 2 ^ Sa.card * c2 := hlt_b
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hGa_pos' : 0 < Ga.card := hGa_pos
    calc 2 * (Ga.card * c1) = Ga.card * (2 * c1) := by ring
      _ < Ga.card * c2 := Nat.mul_lt_mul_of_pos_left hlt_C hGa_pos'
  -- Now split on whether `v|_{S2} = 0`, `v|_{S3} = 0`, or both nonzero!
  by_cases h2z : ∀ x ∈ S2, v x = 0
  · -- Need `Ga_pos` for `S2`
    have hGa2_pos : 0 < ((boolCubeOn {x : Fin n // x ∈ S2}).filter
        (fun b => ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * b x ≠ 0)).card := by
      -- Since `S2` is nonempty, `e_i ∈ G2` for any `i ∈ S2`!
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by dsimp [S2]; omega : 0 < S2.card)
      refine Finset.card_pos.mpr ⟨fun x => if x.1 = i then 1 else 0, Finset.mem_filter.mpr
        ⟨mem_boolCubeOn.mpr (fun x => by split_ifs <;> simp), ?_⟩⟩
      have : ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * (if x.1 = i then (1 : ℝ) else 0) = w2 i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hi⟩)]
        simp only [↓reduceIte, mul_one]
        have h0 : ∑ x ∈ Finset.univ.erase (⟨i, hi⟩ : {x : Fin n // x ∈ S2}),
            w2 x.1 * (if x.1 = i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hne : x.1 ≠ i := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            simp [hne]
        rw [h0, add_zero]
      rw [this]; exact mem_vecSupp.mp hi
    exact hvanish w2 w3 hdisj h2z (hcond_single w3 hA3 hd3) hGa2_pos
  · by_cases h3z : ∀ x ∈ S3, v x = 0
    · have hGa3_pos : 0 < ((boolCubeOn {x : Fin n // x ∈ S3}).filter
          (fun b => ∑ x : {x : Fin n // x ∈ S3}, w3 x.1 * b x ≠ 0)).card := by
        have hpos3 : 0 < S3.card := by dsimp [S3]; rcases hs3 with ⟨h4, _⟩ | ⟨h3, _⟩ <;> omega
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos3
        refine Finset.card_pos.mpr ⟨fun x => if x.1 = i then 1 else 0, Finset.mem_filter.mpr
          ⟨mem_boolCubeOn.mpr (fun x => by split_ifs <;> simp), ?_⟩⟩
        have : ∑ x : {x : Fin n // x ∈ S3}, w3 x.1 * (if x.1 = i then (1 : ℝ) else 0) = w3 i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨i, hi⟩)]
          simp only [↓reduceIte, mul_one]
          have h0 : ∑ x ∈ Finset.univ.erase (⟨i, hi⟩ : {x : Fin n // x ∈ S3}),
              w3 x.1 * (if x.1 = i then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hne : x.1 ≠ i := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              simp [hne]
          rw [h0, add_zero]
        rw [this]; exact mem_vecSupp.mp hi
      have hres := hvanish w3 w2 hdisj.symm h3z (hcond_single w2 hA2 hd2) hGa3_pos
      have hL : (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0) =
          (boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0 ∧ dot v b = 0) := by
        ext b; simp; tauto
      have hR : (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0) =
          (boolCubeOn (Fin n)).filter (fun b => dot w3 b ≠ 0 ∧ dot w2 b ≠ 0) := by
        ext b; simp; tauto
      rw [hL, hR]; exact hres
    · -- BOTH `v|_{S2} ≠ 0` AND `v|_{S3} ≠ 0`! Use L2 collision Cauchy–Schwarz!
      push_neg at h2z h3z
      let G2 := (boolCubeOn {x : Fin n // x ∈ S2}).filter (fun b => ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * b x ≠ 0)
      let G3 := (boolCubeOn {x : Fin n // x ∈ S3}).filter (fun b => ∑ x : {x : Fin n // x ∈ S3}, w3 x.1 * b x ≠ 0)
      have hL2 := l2_collision_on_42 w2 v hw2 hs2.1 hs2.2 hd2 h2z
      -- For every fixed `bC ∈ {0,1}^{U^c}`, the fiber in `G2 × G3` satisfies `2 * fiber < G2.card * G3.card`!
      have hfib_lt : ∀ t : ℝ,
          2 * ((G2 ×ˢ G3).filter (fun p =>
            (∑ x : {x : Fin n // x ∈ S2}, v x.1 * p.1 x) +
            (∑ x : {x : Fin n // x ∈ S3}, v x.1 * p.2 x) = t)).card < G2.card * G3.card := by
        intro t
        have hcs := prod_add_eq_sq_le G2 G3
          (fun b => ∑ x : {x : Fin n // x ∈ S2}, v x.1 * b x)
          (fun b => ∑ x : {x : Fin n // x ∈ S3}, v x.1 * b x) t
        rcases hs3 with ⟨h4, h2⟩ | ⟨h3, h1⟩
        · have hL3 := l2_collision_on_42 w3 v hw3 h4 h2 hd3 h3z
          have hsq : ((G2 ×ˢ G3).filter (fun p =>
            (∑ x : {x : Fin n // x ∈ S2}, v x.1 * p.1 x) +
            (∑ x : {x : Fin n // x ∈ S3}, v x.1 * p.2 x) = t)).card ^ 2 ≤ 44 * 44 :=
            le_trans hcs (Nat.mul_le_mul hL2.2 hL3.2)
          rw [hL2.1, hL3.1]; nlinarith
        · have hL3 := l2_collision_on_31 w3 v hw3 h3 h1 hd3 h3z
          have hsq : ((G2 ×ˢ G3).filter (fun p =>
            (∑ x : {x : Fin n // x ∈ S2}, v x.1 * p.1 x) +
            (∑ x : {x : Fin n // x ∈ S3}, v x.1 * p.2 x) = t)).card ^ 2 ≤ 44 * 11 :=
            le_trans hcs (Nat.mul_le_mul hL2.2 hL3.2)
          rw [hL2.1, hL3.1]; nlinarith
      -- Sum over `bC ∈ boolCubeOn {x : Fin n // x ∉ U}`!
      have hG_prod : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0)).card =
          ∑ _bC ∈ boolCubeOn {x : Fin n // x ∉ U}, (G2.card * G3.card) := by
        rw [Finset.sum_const, smul_eq_mul, card_boolCubeOn, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        rw [card_G23_eq_proj U w2 w3 h2U h3U]
        congr 1
        rw [← Finset.card_product]
        refine Finset.card_bij (fun bU _ => (fun x : {x : Fin n // x ∈ S2} => bU ⟨x.1, Finset.mem_union_left S3 x.2⟩,
                                              fun x : {x : Fin n // x ∈ S3} => bU ⟨x.1, Finset.mem_union_right S2 x.2⟩))
          ?_ ?_ ?_
        · intro bU hbU; rw [Finset.mem_filter] at hbU; rw [Finset.mem_product]
          have hs_sub : ∀ (wa : Fin n → ℝ) (Sa : Finset (Fin n)) (hSa : Sa ⊆ U), (∀ x ∉ Sa, wa x = 0) →
              ∑ x : {x : Fin n // x ∈ U}, wa x.1 * bU x =
              ∑ x : {x : Fin n // x ∈ Sa}, wa x.1 * bU ⟨x.1, hSa x.2⟩ := by
            intro wa Sa hSa hwa0
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : {x : Fin n // x ∈ U} => x.1 ∈ Sa)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : {x : Fin n // x ∈ U} => ¬ x.1 ∈ Sa), wa x.1 * bU x = 0 :=
              Finset.sum_eq_zero fun x hx => by rw [hwa0 x.1 (Finset.mem_filter.mp hx).2, zero_mul]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro y _; exact ⟨⟨y.1, hSa y.2⟩, by simp [y.2], rfl⟩
            · intro x _; rfl
          have h2eq := hs_sub w2 S2 Finset.subset_union_left (fun x hx => Classical.byContradiction fun h => hx (mem_vecSupp.mpr h))
          have h3eq := hs_sub w3 S3 Finset.subset_union_right (fun x hx => Classical.byContradiction fun h => hx (mem_vecSupp.mpr h))
          exact ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hbU.1 _), h2eq ▸ hbU.2.1⟩,
                 Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hbU.1 _), h3eq ▸ hbU.2.2⟩⟩
        · intro b1 _ b2 _ heq; ext ⟨x, hx⟩
          rcases Finset.mem_union.mp hx with hx2 | hx3
          · exact congrFun (Prod.mk.inj heq).1 ⟨x, hx2⟩
          · exact congrFun (Prod.mk.inj heq).2 ⟨x, hx3⟩
        · intro p hp; rw [Finset.mem_product] at hp; rcases hp with ⟨hp1, hp2⟩
          rw [Finset.mem_filter] at hp1 hp2
          let bU : {x : Fin n // x ∈ U} → ℝ := fun x =>
            if hx2 : x.1 ∈ S2 then p.1 ⟨x.1, hx2⟩ else p.2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx2⟩
          have hbU_mem : bU ∈ boolCubeOn {x : Fin n // x ∈ U} := mem_boolCubeOn.mpr fun x => by
            dsimp [bU]; split_ifs with hx2
            · exact mem_boolCubeOn.mp hp1.1 ⟨x.1, hx2⟩
            · exact mem_boolCubeOn.mp hp2.1 ⟨x.1, _⟩
          have h2eq : ∑ x : {x : Fin n // x ∈ U}, w2 x.1 * bU x =
              ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * p.1 x := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : {x : Fin n // x ∈ U} => x.1 ∈ S2)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : {x : Fin n // x ∈ U} => ¬ x.1 ∈ S2), w2 x.1 * bU x = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hwx : w2 x.1 = 0 := Classical.byContradiction fun h => (Finset.mem_filter.mp hx).2 (mem_vecSupp.mpr h)
                rw [hwx, zero_mul]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro y _; exact ⟨⟨y.1, Finset.mem_union_left S3 y.2⟩, by simp [y.2], rfl⟩
            · intro x hx; simp [bU, (Finset.mem_filter.mp hx).2]
          have h3eq : ∑ x : {x : Fin n // x ∈ U}, w3 x.1 * bU x =
              ∑ x : {x : Fin n // x ∈ S3}, w3 x.1 * p.2 x := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : {x : Fin n // x ∈ U} => x.1 ∈ S3)]
            have h0 : ∑ x ∈ Finset.univ.filter (fun x : {x : Fin n // x ∈ U} => ¬ x.1 ∈ S3), w3 x.1 * bU x = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hwx : w3 x.1 = 0 := Classical.byContradiction fun h => (Finset.mem_filter.mp hx).2 (mem_vecSupp.mpr h)
                rw [hwx, zero_mul]
            rw [h0, add_zero]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_univ _
            · intro x1 _ x2 _ h; exact Subtype.ext (Subtype.mk.inj h)
            · intro y _; exact ⟨⟨y.1, Finset.mem_union_right S2 y.2⟩, by simp [y.2], rfl⟩
            · intro x hx
              have hnot2 : x.1 ∉ S2 := Finset.disjoint_right.mp hdisj (Finset.mem_filter.mp hx).2
              simp [bU, hnot2]
          refine ⟨bU, Finset.mem_filter.mpr ⟨hbU_mem, h2eq ▸ hp1.2, h3eq ▸ hp2.2⟩, ?_⟩
          refine Prod.ext (funext fun x => by simp [bU, x.2]) (funext fun x => ?_)
          have hnot2 : x.1 ∉ S2 := Finset.disjoint_right.mp hdisj x.2
          simp [bU, hnot2]
      have hH_sum : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot w3 b ≠ 0 ∧ dot v b = 0)).card =
          ∑ bC ∈ boolCubeOn {x : Fin n // x ∉ U},
            ((G2 ×ˢ G3).filter (fun p =>
              (∑ x : {x : Fin n // x ∈ S2}, v x.1 * p.1 x) +
              (∑ x : {x : Fin n // x ∈ S3}, v x.1 * p.2 x) =
              -(∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun b _ => ⟨fun x : {x : Fin n // x ∉ U} => b x.1,
            (fun x : {x : Fin n // x ∈ S2} => b x.1, fun x : {x : Fin n // x ∈ S3} => b x.1)⟩) ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_sigma]
          have hsum_3 : ∀ f : Fin n → ℝ, dot f b =
              (∑ x : {x : Fin n // x ∈ S2}, f x.1 * b x.1) +
              (∑ x : {x : Fin n // x ∈ S3}, f x.1 * b x.1) +
              (∑ x : {x : Fin n // x ∉ U}, f x.1 * b x.1) := by
            intro f; unfold dot
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ U)]
            have hU_split : ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ U), f x * b x =
                (∑ x ∈ S2, f x * b x) + (∑ x ∈ S3, f x * b x) := by
              have hfU : Finset.univ.filter (fun x : Fin n => x ∈ U) = S2 ∪ S3 := by ext x; simp [U]
              rw [hfU, Finset.sum_union hdisj]
            rw [hU_split]; congr 1
            · congr 1
              · refine Finset.sum_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, y.2, rfl⟩) (fun _ _ => rfl)
              · refine Finset.sum_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, y.2, rfl⟩) (fun _ _ => rfl)
            · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, by simp [y.2], rfl⟩) (fun _ _ => rfl)
          have hdot2 : dot w2 b = ∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * b x.1 := by
            rw [hsum_3 w2]
            have h0a : ∑ x : {x : Fin n // x ∈ S3}, w2 x.1 * b x.1 = 0 := Finset.sum_eq_zero fun x _ => by
              have : w2 x.1 = 0 := Classical.byContradiction fun h => Finset.disjoint_right.mp hdisj x.2 (mem_vecSupp.mpr h)
              rw [this, zero_mul]
            have h0b : ∑ x : {x : Fin n // x ∉ U}, w2 x.1 * b x.1 = 0 := Finset.sum_eq_zero fun x _ => by
              rw [h2U x.1 x.2, zero_mul]
            rw [h0a, h0b, add_zero, add_zero]
          have hdot3 : dot w3 b = ∑ x : {x : Fin n // x ∈ S3}, w3 x.1 * b x.1 := by
            rw [hsum_3 w3]
            have h0a : ∑ x : {x : Fin n // x ∈ S2}, w3 x.1 * b x.1 = 0 := Finset.sum_eq_zero fun x _ => by
              have : w3 x.1 = 0 := Classical.byContradiction fun h => Finset.disjoint_left.mp hdisj x.2 (mem_vecSupp.mpr h)
              rw [this, zero_mul]
            have h0b : ∑ x : {x : Fin n // x ∉ U}, w3 x.1 * b x.1 = 0 := Finset.sum_eq_zero fun x _ => by
              rw [h3U x.1 x.2, zero_mul]
            rw [h0a, h0b, zero_add, add_zero]
          refine ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
              Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1), hdot2 ▸ hb.2.1⟩,
              Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1), hdot3 ▸ hb.2.2.1⟩⟩, ?_⟩⟩
          have hv0 := hb.2.2.2; rw [hsum_3 v] at hv0; linarith
        · intro b1 _ b2 _ heq; ext x
          by_cases hx2 : x ∈ S2
          · exact congrFun (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).1 ⟨x, hx2⟩
          · by_cases hx3 : x ∈ S3
            · exact congrFun (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)).2 ⟨x, hx3⟩
            · have hxU : x ∉ U := fun h => (Finset.mem_union.mp h).elim hx2 hx3
              exact congrFun (Sigma.mk.inj_iff.mp heq).1 ⟨x, hxU⟩
        · intro p hp; rw [Finset.mem_sigma] at hp; rcases hp with ⟨hpC, hp23⟩
          rw [Finset.mem_filter, Finset.mem_product] at hp23
          rcases hp23 with ⟨⟨hp2, hp3⟩, hsum_p⟩
          rw [Finset.mem_filter] at hp2 hp3
          let b : Fin n → ℝ := fun x =>
            if hx2 : x ∈ S2 then p.2.1 ⟨x, hx2⟩
            else if hx3 : x ∈ S3 then p.2.2 ⟨x, hx3⟩
            else p.1 ⟨x, fun h => (Finset.mem_union.mp h).elim hx2 hx3⟩
          have hsum_3 : ∀ f : Fin n → ℝ, dot f b =
              (∑ x : {x : Fin n // x ∈ S2}, f x.1 * p.2.1 x) +
              (∑ x : {x : Fin n // x ∈ S3}, f x.1 * p.2.2 x) +
              (∑ x : {x : Fin n // x ∉ U}, f x.1 * p.1 x) := by
            intro f; unfold dot
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => x ∈ U)]
            have hU_split : ∑ x ∈ Finset.univ.filter (fun x : Fin n => x ∈ U), f x * b x =
                (∑ x ∈ S2, f x * b x) + (∑ x ∈ S3, f x * b x) := by
              have hfU : Finset.univ.filter (fun x : Fin n => x ∈ U) = S2 ∪ S3 := by ext x; simp [U]
              rw [hfU, Finset.sum_union hdisj]
            rw [hU_split]; congr 1
            · congr 1
              · refine Finset.sum_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, y.2, rfl⟩)
                  (fun x hx => by simp [b, hx])
              · refine Finset.sum_bij (fun x hx => ⟨x, hx⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, y.2, rfl⟩)
                  (fun x hx => by have hnot2 : x ∉ S2 := Finset.disjoint_right.mp hdisj hx; simp [b, hnot2, hx])
            · refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h) (fun y _ => ⟨y.1, by simp [y.2], rfl⟩)
                (fun x hx => by
                  have hnotU : x ∉ U := (Finset.mem_filter.mp hx).2
                  have hnot2 : x ∉ S2 := fun h => hnotU (Finset.mem_union_left S3 h)
                  have hnot3 : x ∉ S3 := fun h => hnotU (Finset.mem_union_right S2 h)
                  simp [b, hnot2, hnot3])
          refine ⟨b, Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
              dsimp [b]; split_ifs with hx2 hx3
              · exact mem_boolCubeOn.mp hp2.1 ⟨x, hx2⟩
              · exact mem_boolCubeOn.mp hp3.1 ⟨x, hx3⟩
              · exact mem_boolCubeOn.mp hpC ⟨x, _⟩), ?_, ?_, ?_⟩, ?_⟩
          · rw [hsum_3 w2]
            have h0a : ∑ x : {x : Fin n // x ∈ S3}, w2 x.1 * p.2.2 x = 0 := Finset.sum_eq_zero fun x _ => by
              have : w2 x.1 = 0 := Classical.byContradiction fun h => Finset.disjoint_right.mp hdisj x.2 (mem_vecSupp.mpr h)
              rw [this, zero_mul]
            have h0b : ∑ x : {x : Fin n // x ∉ U}, w2 x.1 * p.1 x = 0 := Finset.sum_eq_zero fun x _ => by
              rw [h2U x.1 x.2, zero_mul]
            rw [h0a, h0b, add_zero, add_zero]; exact hp2.2
          · rw [hsum_3 w3]
            have h0a : ∑ x : {x : Fin n // x ∈ S2}, w3 x.1 * p.2.1 x = 0 := Finset.sum_eq_zero fun x _ => by
              have : w3 x.1 = 0 := Classical.byContradiction fun h => Finset.disjoint_left.mp hdisj x.2 (mem_vecSupp.mpr h)
              rw [this, zero_mul]
            have h0b : ∑ x : {x : Fin n // x ∉ U}, w3 x.1 * p.1 x = 0 := Finset.sum_eq_zero fun x _ => by
              rw [h3U x.1 x.2, zero_mul]
            rw [h0a, h0b, zero_add, add_zero]; exact hp3.2
          · rw [hsum_3 v]; linarith
          · refine Sigma.ext (funext fun x => ?_) (heq_of_eq (Prod.ext (funext fun x => by simp [b, x.2]) (funext fun x => ?_)))
            · have hnot2 : x.1 ∉ S2 := fun h => x.2 (Finset.mem_union_left S3 h)
              have hnot3 : x.1 ∉ S3 := fun h => x.2 (Finset.mem_union_right S2 h)
              simp [b, hnot2, hnot3]
            · have hnot2 : x.1 ∉ S2 := Finset.disjoint_right.mp hdisj x.2
              simp [b, hnot2, x.2]
      rw [hH_sum, hG_prod, Finset.mul_sum]
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨0, zero_mem_boolCubeOn⟩
      · intro bC _; exact hfib_lt (-(∑ x : {x : Fin n // x ∉ U}, v x.1 * bC x))

end AguilarBinaryControllability
