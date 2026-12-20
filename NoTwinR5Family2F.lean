/-
  Aguilar/NoTwinR5Family2F.lean

  Completes Regime C Family 2 (`(X, D, D, D)` with `X ∈ {A, B, C}`, all 9/35 tuples)
  100% unconditionally:
  1. Bridges `sdTable` (118 configs) → `cond_density_s123_double_lt_one_third`.
  2. Bridges `eqTable` (112 configs) → `cond_density_s123_eq_a_lt_one_third`.
  3. Proves `cond_density_s0_uneq_lt_one_third` (`supp(v) ⊆ S2`, unequal-mag `v`).
  4. Unifies all branches into `cond_density_tierD_lt_one_third` and
     `no_twin_family2_controllable`.
-/
import Aguilar.NoTwinR5Family2ECert

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Cube-Projection Helper: `boolCubeOn (Fin n)` to `boolCubeOn S` -/

lemma filter_boolCubeOn_proj_card {n : ℕ} (S : Finset (Fin n))
    (P : (Fin n → ℝ) → Prop)
    (hP : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S, b1 x = b2 x) → (P b1 ↔ P b2)) :
    ((boolCubeOn (Fin n)).filter P).card =
    2 ^ (n - S.card) *
      ((boolCubeOn {x : Fin n // x ∈ S}).filter (fun bS =>
        P (fun x => if hx : x ∈ S then bS ⟨x, hx⟩ else 0))).card := by
  let Q (bS : {x : Fin n // x ∈ S} → ℝ) : Prop :=
    P (fun x => if hx : x ∈ S then bS ⟨x, hx⟩ else 0)
  have hbij : ((boolCubeOn (Fin n)).filter P).card =
      (((boolCubeOn {x : Fin n // x ∈ S}).filter Q) ×ˢ
        (boolCubeOn {x : Fin n // x ∉ S})).card := by
    apply Finset.card_bij (fun b _ => (fun x => b x.1, fun x => b x.1))
    · intro b hb; rw [Finset.mem_filter] at hb
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1), ?_⟩,
        mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1 x.1)⟩
      dsimp only [Q]
      exact (hP b _ (fun x hx => by simp [hx])).mp hb.2
    · intro b1 _ b2 _ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      ext x
      by_cases hx : x ∈ S
      · exact congr_fun h1 ⟨x, hx⟩
      · exact congr_fun h2 ⟨x, hx⟩
    · intro ⟨bS, bC⟩ hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      let b : Fin n → ℝ := fun x => if hx : x ∈ S then bS ⟨x, hx⟩ else bC ⟨x, hx⟩
      refine ⟨b, Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
        dsimp only [b]; split_ifs with hx
        · exact mem_boolCubeOn.mp hp.1.1 ⟨x, hx⟩
        · exact mem_boolCubeOn.mp hp.2 ⟨x, hx⟩), ?_⟩, ?_⟩
      · exact (hP _ b (fun x hx => by dsimp only [b]; simp [hx])).mp hp.1.2
      · ext ⟨x, hx⟩
        · dsimp only [b]; simp [hx]
        · dsimp only [b]; simp [hx]
  rw [hbij, Finset.card_product, card_boolCubeOn, mul_comm]
  congr 1
  have hcompl : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1; exact Fintype.card_coe S
  rw [hcompl]

/-! ### 2. Real-Ratio Extraction Helper from `checkSDRowBounds` / `checkEQRowBounds` -/

private lemma foldl_max_ge (f : ℤ → ℕ) (ks : List ℤ) (init : ℕ) :
    init ≤ ks.foldl (fun acc k => max acc (f k)) init ∧
    ∀ k ∈ ks, f k ≤ ks.foldl (fun acc k => max acc (f k)) init := by
  induction ks generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact le_trans (le_max_right _ _) h1
    · exact h2 k hmem

/-- Given `c : ℝ → ℕ` supported on `{k * c_base | k ∈ [-8..8]}` with `c(k * c_base) = rowAt row k`,
    and `checkSDRowBounds row = true`, prove the Fubini sum `< 2^{s'} * G / 3` for `s' ∈ {1, 2, 3}`. -/
private lemma sd_fubini_bound_from_row (row : List ℕ) (hrow : checkSDRowBounds row = true)
    (c_base c_u : ℝ) (hcb : c_base ≠ 0) (hcu : c_u ≠ 0)
    (c : ℝ → ℕ)
    (hc_int : ∀ k : ℤ, c ((k : ℝ) * c_base) = rowAt row k)
    (hc_nonint : ∀ t : ℝ, (∀ k : ℤ, t ≠ (k : ℝ) * c_base) → c t = 0)
    (s' q_u : ℕ) (hs' : s' = 1 ∨ s' = 2 ∨ s' = 3) (hqu : q_u ≤ s') :
    3 * (∑ j ∈ Finset.range (s' + 1), s'.choose j * c (((q_u : ℝ) - (j : ℝ)) * c_u)) <
      2 ^ s' * row.sum := by
  unfold checkSDRowBounds at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
  obtain ⟨⟨⟨⟨h1, h31⟩, h13⟩, hS2⟩, hS3⟩ := hrow
  set G := row.sum
  set nzKeys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8]
  set M1 := nzKeys.foldl (fun acc k => max acc (rowAt row k)) 0
  have hc0 : c 0 = rowAt row 0 := by
    have := hc_int 0; simpa using this
  have hcle_M1 : ∀ t : ℝ, t ≠ 0 → c t ≤ M1 := by
    intro t ht
    by_cases hex : ∃ k : ℤ, t = (k : ℝ) * c_base
    · obtain ⟨k, rfl⟩ := hex
      rw [hc_int k]
      have hk0 : k ≠ 0 := by intro h; apply ht; simp [h]
      by_cases hkr : -8 ≤ k ∧ k ≤ 8
      · have hmem : k ∈ nzKeys := by
          have : k = -8 ∨ k = -7 ∨ k = -6 ∨ k = -5 ∨ k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨
                 k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nzKeys]
        exact (foldl_max_ge (rowAt row) nzKeys 0).2 k hmem
      · unfold rowAt; rw [if_neg hkr]; exact Nat.zero_le _
    · push_neg at hex; rw [hc_nonint t hex]; exact Nat.zero_le _
  have hzero_outside : ∀ k : ℤ, ¬ (-8 ≤ k ∧ k ≤ 8) → rowAt row k = 0 := by
    intro k hk; unfold rowAt; rw [if_neg hk]
  -- Helper: if `r = c_u / c_base` is an integer `step` in `nzKeys`
  by_cases hstep : ∃ step : ℤ, step ∈ nzKeys ∧ c_u = (step : ℝ) * c_base
  · obtain ⟨step, hstep_mem, rfl⟩ := hstep
    rcases hs' with rfl | rfl | rfl
    · -- s' = 1
      have hqu_cases : q_u = 0 ∨ q_u = 1 := by omega
      rcases hqu_cases with rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.cast_zero, Nat.cast_one,
          sub_zero, zero_sub, neg_zero, zero_mul, hc0]
        have hle := hcle_M1 (-1 * ((step : ℝ) * c_base)) (by
          have hsn : (step : ℝ) ≠ 0 := by
            intro h; have : step = 0 := Int.cast_eq_zero.mp h
            subst this; simp [nzKeys] at hstep_mem
          exact mul_ne_zero (by norm_num) (mul_ne_zero hsn hcb))
        omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.cast_zero, Nat.cast_one,
          sub_zero, sub_self, one_mul, zero_mul, hc0]
        have hle := hcle_M1 ((step : ℝ) * c_base) (by
          have hsn : (step : ℝ) ≠ 0 := by
            intro h; have : step = 0 := Int.cast_eq_zero.mp h
            subst this; simp [nzKeys] at hstep_mem
          exact mul_ne_zero hsn hcb)
        omega
    · -- s' = 2
      have hqu_mem : (q_u : ℤ) ∈ ([0, 1, 2] : List ℤ) := by
        have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hbd := hS2 step hstep_mem (q_u : ℤ) hqu_mem
      have hsum : (∑ j ∈ Finset.range 3, (2 : ℕ).choose j * c (((q_u : ℝ) - (j : ℝ)) * ((step : ℝ) * c_base))) =
          rowAt row ((q_u : ℤ) * step) + 2 * rowAt row (((q_u : ℤ) - 1) * step) +
          rowAt row (((q_u : ℤ) - 2) * step) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hc_eq : ∀ d : ℤ, c (((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_base)) =
            rowAt row (((q_u : ℤ) - d) * step) := fun d => by
          rw [show ((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_base) =
              (((((q_u : ℤ) - d) * step : ℤ) : ℝ) * c_base) by push_cast; ring, hc_int]
        have e0 := hc_eq 0; have e1 := hc_eq 1; have e2 := hc_eq 2
        simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero] at e0 e1 e2
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
        rw [e0, e1, e2]; norm_num [Nat.choose]
      rw [hsum]; simpa using hbd
    · -- s' = 3
      have hqu_mem : (q_u : ℤ) ∈ ([0, 1, 2, 3] : List ℤ) := by
        have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 ∨ q_u = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
      have hbd := hS3 step hstep_mem (q_u : ℤ) hqu_mem
      have hsum : (∑ j ∈ Finset.range 4, (3 : ℕ).choose j * c (((q_u : ℝ) - (j : ℝ)) * ((step : ℝ) * c_base))) =
          rowAt row ((q_u : ℤ) * step) + 3 * rowAt row (((q_u : ℤ) - 1) * step) +
          3 * rowAt row (((q_u : ℤ) - 2) * step) + rowAt row (((q_u : ℤ) - 3) * step) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hc_eq : ∀ d : ℤ, c (((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_base)) =
            rowAt row (((q_u : ℤ) - d) * step) := fun d => by
          rw [show ((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_base) =
              (((((q_u : ℤ) - d) * step : ℤ) : ℝ) * c_base) by push_cast; ring, hc_int]
        have e0 := hc_eq 0; have e1 := hc_eq 1; have e2 := hc_eq 2; have e3 := hc_eq 3
        simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero] at e0 e1 e2 e3
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
        rw [e0, e1, e2, e3]; norm_num [Nat.choose]
      rw [hsum]; simpa using hbd
  · -- c_u / c_base is NOT an integer in [-8..8] \ {0}
    -- Key fact: for any d ∈ {-1, 1}, c(d * c_u) = 0!
    have hc_pm1 : ∀ d : ℤ, (d = 1 ∨ d = -1) → c ((d : ℝ) * c_u) = 0 := by
      intro d hd
      by_cases hex : ∃ k : ℤ, (d : ℝ) * c_u = (k : ℝ) * c_base
      · obtain ⟨k, hk⟩ := hex
        rw [hk, hc_int k]
        by_cases hkr : -8 ≤ k ∧ k ≤ 8
        · exfalso; apply hstep
          refine ⟨d * k, ?_, ?_⟩
          · have hk0 : k ≠ 0 := by
              intro hk0; rw [hk0, Int.cast_zero, zero_mul] at hk
              rcases hd with rfl | rfl <;> simp [hcu] at hk
            have hdk : -8 ≤ d * k ∧ d * k ≤ 8 ∧ d * k ≠ 0 := by
              rcases hd with rfl | rfl <;> omega
            have : d * k = -8 ∨ d * k = -7 ∨ d * k = -6 ∨ d * k = -5 ∨ d * k = -4 ∨ d * k = -3 ∨
                   d * k = -2 ∨ d * k = -1 ∨ d * k = 1 ∨ d * k = 2 ∨ d * k = 3 ∨ d * k = 4 ∨
                   d * k = 5 ∨ d * k = 6 ∨ d * k = 7 ∨ d * k = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, nzKeys]
          · rcases hd with rfl | rfl
            · simpa using hk
            · push_cast; linarith [show -c_u = (k : ℝ) * c_base by simpa using hk]
        · exact hzero_outside k hkr
      · push_neg at hex; exact hc_nonint _ hex
    have hc_p1 : c (1 * c_u) = 0 := by simpa using hc_pm1 1 (Or.inl rfl)
    have hc_m1 : c (-1 * c_u) = 0 := by simpa using hc_pm1 (-1) (Or.inr rfl)
    have hc_p2 : c (2 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_m2 : c (-2 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_p3 : c (3 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_m3 : c (-3 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    rcases hs' with rfl | rfl | rfl
    · -- s' = 1
      have : q_u = 0 ∨ q_u = 1 := by omega
      have hp1' : c c_u = 0 := by simpa using hc_p1
      have hm1' : c (-c_u) = 0 := by simpa using hc_m1
      rcases this with rfl | rfl <;>
        simp [Finset.sum_range_succ, hc0, hp1', hm1'] <;> omega
    · -- s' = 2
      have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 := by omega
      have hp1' : c c_u = 0 := by simpa using hc_p1
      have hm1' : c (-c_u) = 0 := by simpa using hc_m1
      have hm2' : c (-(2 * c_u)) ≤ M1 := by rwa [show (-2 : ℝ) * c_u = -(2 * c_u) by ring] at hc_m2
      rcases this with rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hm1']; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hp1', hm1']; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hp1']; omega
    · -- s' = 3
      have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 ∨ q_u = 3 := by omega
      -- Also note: if c(2*c_u) > 0 AND c(3*c_u) > 0, then 2*c_u = k2*c_base and 3*c_u = k3*c_base,
      -- so c_u = (k3-k2)*c_base -> integer! Contradicts hc_p1 (or |k3-k2|>8 which would mean |2*(k3-k2)|>16>8, impossible!).
      have h23_disj : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          c (sgn * (2 * c_u)) = 0 ∨ c (sgn * (3 * c_u)) = 0 := by
        intro sgn hsgn
        by_cases h2z : c (sgn * (2 * c_u)) = 0
        · exact Or.inl h2z
        by_cases h3z : c (sgn * (3 * c_u)) = 0
        · exact Or.inr h3z
        exfalso
        have h2nz : c (sgn * (2 * c_u)) ≠ 0 := h2z
        have h3nz : c (sgn * (3 * c_u)) ≠ 0 := h3z
        have hex2 : ∃ k2 : ℤ, sgn * (2 * c_u) = (k2 : ℝ) * c_base ∧ -8 ≤ k2 ∧ k2 ≤ 8 := by
          refine Classical.byContradiction fun h => h2nz ?_
          push_neg at h
          by_cases he : ∃ k : ℤ, sgn * (2 * c_u) = (k : ℝ) * c_base
          · obtain ⟨k, hk⟩ := he; rw [hk, hc_int k]; exact hzero_outside k (fun ⟨a, b⟩ => (h k hk a).not_le b)
          · push_neg at he; exact hc_nonint _ he
        have hex3 : ∃ k3 : ℤ, sgn * (3 * c_u) = (k3 : ℝ) * c_base ∧ -8 ≤ k3 ∧ k3 ≤ 8 := by
          refine Classical.byContradiction fun h => h3nz ?_
          push_neg at h
          by_cases he : ∃ k : ℤ, sgn * (3 * c_u) = (k : ℝ) * c_base
          · obtain ⟨k, hk⟩ := he; rw [hk, hc_int k]; exact hzero_outside k (fun ⟨a, b⟩ => (h k hk a).not_le b)
          · push_neg at he; exact hc_nonint _ he
        obtain ⟨k2, hk2, h2lo, h2hi⟩ := hex2
        obtain ⟨k3, hk3, h3lo, h3hi⟩ := hex3
        have h1eq : sgn * c_u = ((k3 - k2 : ℤ) : ℝ) * c_base := by push_cast; linarith
        have hdiff_lo : -8 ≤ k3 - k2 ∧ k3 - k2 ≤ 8 := by
          have h2eq : (2 : ℝ) * ((k3 - k2 : ℤ) : ℝ) * c_base = (k2 : ℝ) * c_base := by linarith
          have h2z : 2 * (k3 - k2) = k2 := by
            have : (2 : ℝ) * ((k3 - k2 : ℤ) : ℝ) = (k2 : ℝ) := mul_right_cancel₀ hcb (by linarith)
            exact_mod_cast this
          omega
        have hstep_ne : k3 - k2 ≠ 0 := by
          intro h0; rw [h0, Int.cast_zero, zero_mul] at h1eq
          rcases hsgn with rfl | rfl <;> simp [hcu] at h1eq
        apply hstep
        refine ⟨if sgn = 1 then k3 - k2 else -(k3 - k2), ?_, ?_⟩
        · rcases hsgn with rfl | rfl
          · simp only [↓reduceIte]
            have : k3 - k2 = -8 ∨ k3 - k2 = -7 ∨ k3 - k2 = -6 ∨ k3 - k2 = -5 ∨ k3 - k2 = -4 ∨
                   k3 - k2 = -3 ∨ k3 - k2 = -2 ∨ k3 - k2 = -1 ∨ k3 - k2 = 1 ∨ k3 - k2 = 2 ∨
                   k3 - k2 = 3 ∨ k3 - k2 = 4 ∨ k3 - k2 = 5 ∨ k3 - k2 = 6 ∨ k3 - k2 = 7 ∨ k3 - k2 = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, nzKeys]
          · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
            have : -(k3 - k2) = -8 ∨ -(k3 - k2) = -7 ∨ -(k3 - k2) = -6 ∨ -(k3 - k2) = -5 ∨ -(k3 - k2) = -4 ∨
                   -(k3 - k2) = -3 ∨ -(k3 - k2) = -2 ∨ -(k3 - k2) = -1 ∨ -(k3 - k2) = 1 ∨ -(k3 - k2) = 2 ∨
                   -(k3 - k2) = 3 ∨ -(k3 - k2) = 4 ∨ -(k3 - k2) = 5 ∨ -(k3 - k2) = 6 ∨ -(k3 - k2) = 7 ∨ -(k3 - k2) = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, nzKeys]
        · rcases hsgn with rfl | rfl
          · simpa using h1eq
          · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; push_cast; linarith
      rw [show (1 : ℝ) * c_u = c_u by ring] at hc_p1
      rw [show (-1 : ℝ) * c_u = -c_u by ring] at hc_m1
      have hm2' : c (-(2 * c_u)) ≤ M1 := by rwa [show (-2 : ℝ) * c_u = -(2 * c_u) by ring] at hc_m2
      have hm3' : c (-(3 * c_u)) ≤ M1 := by rwa [show (-3 : ℝ) * c_u = -(3 * c_u) by ring] at hc_m3
      rcases this with rfl | rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_m1]
        rcases h23_disj (-1) (Or.inr rfl) with h2z | h3z
        · rw [show -(2 * c_u) = -1 * (2 * c_u) by ring, h2z]; omega
        · rw [show -(3 * c_u) = -1 * (3 * c_u) by ring, h3z]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1]
        rcases h23_disj 1 (Or.inl rfl) with h2z | h3z
        · rw [show (2 : ℝ) * c_u = 1 * (2 * c_u) by ring, h2z]; omega
        · rw [show (3 : ℝ) * c_u = 1 * (3 * c_u) by ring, h3z]; omega

/-- Analogous Fubini bound extraction from `checkEQRowBounds row = true` when `|c_u| ≠ |c_a|`. -/
lemma eq_fubini_bound_from_row (row : List ℕ) (hrow : checkEQRowBounds row = true)
    (c_a c_u : ℝ) (hca : c_a ≠ 0) (hcu : c_u ≠ 0) (hne_mag : c_u ≠ c_a ∧ c_u ≠ -c_a)
    (c : ℝ → ℕ)
    (hc_int : ∀ k : ℤ, c ((k : ℝ) * c_a) = rowAt row k)
    (hc_nonint : ∀ t : ℝ, (∀ k : ℤ, t ≠ (k : ℝ) * c_a) → c t = 0)
    (s' q_u : ℕ) (hs' : s' = 1 ∨ s' = 2 ∨ s' = 3) (hqu : q_u ≤ s') :
    3 * (∑ j ∈ Finset.range (s' + 1), s'.choose j * c (((q_u : ℝ) - (j : ℝ)) * c_u)) <
      2 ^ s' * row.sum := by
  unfold checkEQRowBounds at hrow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrow
  obtain ⟨⟨⟨⟨⟨⟨h1ge2, h2sum⟩, h2c0⟩, h31⟩, h13⟩, hS2⟩, hS3⟩ := hrow
  set G := row.sum
  set nzKeys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8]
  set ge2Keys : List ℤ := [-8, -7, -6, -5, -4, -3, -2, 2, 3, 4, 5, 6, 7, 8]
  set M1 := nzKeys.foldl (fun acc k => max acc (rowAt row k)) 0
  set M1ge2 := ge2Keys.foldl (fun acc k => max acc (rowAt row k)) 0
  have hc0 : c 0 = rowAt row 0 := by have := hc_int 0; simpa using this
  have hzero_outside : ∀ k : ℤ, ¬ (-8 ≤ k ∧ k ≤ 8) → rowAt row k = 0 := by
    intro k hk; unfold rowAt; rw [if_neg hk]
  have hcle_M1 : ∀ t : ℝ, t ≠ 0 → c t ≤ M1 := by
    intro t ht
    by_cases hex : ∃ k : ℤ, t = (k : ℝ) * c_a
    · obtain ⟨k, rfl⟩ := hex; rw [hc_int k]
      have hk0 : k ≠ 0 := by intro h; apply ht; simp [h]
      by_cases hkr : -8 ≤ k ∧ k ≤ 8
      · have hmem : k ∈ nzKeys := by
          have : k = -8 ∨ k = -7 ∨ k = -6 ∨ k = -5 ∨ k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨
                 k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nzKeys]
        exact (foldl_max_ge (rowAt row) nzKeys 0).2 k hmem
      · exact (hzero_outside k hkr).symm ▸ Nat.zero_le _
    · push_neg at hex; rw [hc_nonint t hex]; exact Nat.zero_le _
  have hcle_M1ge2 : ∀ t : ℝ, t ≠ 0 → t ≠ c_a → t ≠ -c_a → c t ≤ M1ge2 := by
    intro t ht h1 h2
    by_cases hex : ∃ k : ℤ, t = (k : ℝ) * c_a
    · obtain ⟨k, rfl⟩ := hex; rw [hc_int k]
      have hk0 : k ≠ 0 := by intro h; apply ht; simp [h]
      have hk1 : k ≠ 1 := by intro h; apply h1; simp [h]
      have hkm1 : k ≠ -1 := by intro h; apply h2; simp [h]
      by_cases hkr : -8 ≤ k ∧ k ≤ 8
      · have hmem : k ∈ ge2Keys := by
          have : k = -8 ∨ k = -7 ∨ k = -6 ∨ k = -5 ∨ k = -4 ∨ k = -3 ∨ k = -2 ∨
                 k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ge2Keys]
        exact (foldl_max_ge (rowAt row) ge2Keys 0).2 k hmem
      · exact (hzero_outside k hkr).symm ▸ Nat.zero_le _
    · push_neg at hex; rw [hc_nonint t hex]; exact Nat.zero_le _
  by_cases hstep : ∃ step : ℤ, step ∈ ge2Keys ∧ c_u = (step : ℝ) * c_a
  · obtain ⟨step, hstep_mem, rfl⟩ := hstep
    rcases hs' with rfl | rfl | rfl
    · have : q_u = 0 ∨ q_u = 1 := by omega
      rcases this with rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.cast_zero, Nat.cast_one,
          sub_zero, zero_sub, neg_zero, zero_mul, hc0]
        have hle := hcle_M1ge2 (-1 * ((step : ℝ) * c_a))
          (by simpa using neg_ne_zero.mpr hcu)
          (by intro h; apply hne_mag.2; linarith)
          (by intro h; apply hne_mag.1; linarith)
        omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_self, one_mul, Nat.cast_zero, Nat.cast_one,
          sub_zero, sub_self, one_mul, zero_mul, hc0]
        have hle := hcle_M1ge2 ((step : ℝ) * c_a) hcu hne_mag.1 hne_mag.2
        omega
    · have hqu_mem : (q_u : ℤ) ∈ ([0, 1, 2] : List ℤ) := by
        have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hbd := hS2 step hstep_mem (q_u : ℤ) hqu_mem
      have hsum : (∑ j ∈ Finset.range 3, (2 : ℕ).choose j * c (((q_u : ℝ) - (j : ℝ)) * ((step : ℝ) * c_a))) =
          rowAt row ((q_u : ℤ) * step) + 2 * rowAt row (((q_u : ℤ) - 1) * step) +
          rowAt row (((q_u : ℤ) - 2) * step) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hc_eq : ∀ d : ℤ, c (((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_a)) =
            rowAt row (((q_u : ℤ) - d) * step) := fun d => by
          rw [show ((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_a) =
              (((((q_u : ℤ) - d) * step : ℤ) : ℝ) * c_a) by push_cast; ring, hc_int]
        have e0 := hc_eq 0; have e1 := hc_eq 1; have e2 := hc_eq 2
        simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero] at e0 e1 e2
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
        rw [e0, e1, e2]; norm_num [Nat.choose]
      rw [hsum]; simpa using hbd
    · have hqu_mem : (q_u : ℤ) ∈ ([0, 1, 2, 3] : List ℤ) := by
        have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 ∨ q_u = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp
      have hbd := hS3 step hstep_mem (q_u : ℤ) hqu_mem
      have hsum : (∑ j ∈ Finset.range 4, (3 : ℕ).choose j * c (((q_u : ℝ) - (j : ℝ)) * ((step : ℝ) * c_a))) =
          rowAt row ((q_u : ℤ) * step) + 3 * rowAt row (((q_u : ℤ) - 1) * step) +
          3 * rowAt row (((q_u : ℤ) - 2) * step) + rowAt row (((q_u : ℤ) - 3) * step) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hc_eq : ∀ d : ℤ, c (((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_a)) =
            rowAt row (((q_u : ℤ) - d) * step) := fun d => by
          rw [show ((q_u : ℝ) - (d : ℝ)) * ((step : ℝ) * c_a) =
              (((((q_u : ℤ) - d) * step : ℤ) : ℝ) * c_a) by push_cast; ring, hc_int]
        have e0 := hc_eq 0; have e1 := hc_eq 1; have e2 := hc_eq 2; have e3 := hc_eq 3
        simp only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, sub_zero] at e0 e1 e2 e3
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
        rw [e0, e1, e2, e3]; norm_num [Nat.choose]
      rw [hsum]; simpa using hbd
  · -- c_u / c_a ∉ ge2Keys, AND c_u ≠ ±c_a, c_u ≠ 0 -> c(±c_u) = 0!
    have hc_pm1 : ∀ d : ℤ, (d = 1 ∨ d = -1) → c ((d : ℝ) * c_u) = 0 := by
      intro d hd
      by_cases hex : ∃ k : ℤ, (d : ℝ) * c_u = (k : ℝ) * c_a
      · obtain ⟨k, hk⟩ := hex; rw [hk, hc_int k]
        by_cases hkr : -8 ≤ k ∧ k ≤ 8
        · exfalso; apply hstep
          have hk0 : k ≠ 0 := by
            intro h; rw [h, Int.cast_zero, zero_mul] at hk
            rcases hd with rfl | rfl <;> simp [hcu] at hk
          have hk1 : k ≠ 1 ∧ k ≠ -1 := by
            constructor <;> intro h <;> rw [h] at hk
            · rcases hd with rfl | rfl
              · exact hne_mag.1 (by simpa using hk)
              · exact hne_mag.2 (by linarith [show -c_u = c_a by simpa using hk])
            · rcases hd with rfl | rfl
              · exact hne_mag.2 (by simpa using hk)
              · exact hne_mag.1 (by linarith [show -c_u = -c_a by simpa using hk])
          refine ⟨d * k, ?_, ?_⟩
          · have hdk : -8 ≤ d * k ∧ d * k ≤ 8 ∧ d * k ≠ 0 ∧ d * k ≠ 1 ∧ d * k ≠ -1 := by
              rcases hd with rfl | rfl <;> omega
            have : d * k = -8 ∨ d * k = -7 ∨ d * k = -6 ∨ d * k = -5 ∨ d * k = -4 ∨ d * k = -3 ∨
                   d * k = -2 ∨ d * k = 2 ∨ d * k = 3 ∨ d * k = 4 ∨ d * k = 5 ∨ d * k = 6 ∨
                   d * k = 7 ∨ d * k = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, ge2Keys]
          · rcases hd with rfl | rfl
            · simpa using hk
            · push_cast; linarith [show -c_u = (k : ℝ) * c_a by simpa using hk]
        · exact hzero_outside k hkr
      · push_neg at hex; exact hc_nonint _ hex
    have hc_p1 : c c_u = 0 := by simpa using hc_pm1 1 (Or.inl rfl)
    have hc_m1 : c (-c_u) = 0 := by simpa using hc_pm1 (-1) (Or.inr rfl)
    have hc_p2 : c (2 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_m2 : c (-2 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_p3 : c (3 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    have hc_m3 : c (-3 * c_u) ≤ M1 := hcle_M1 _ (mul_ne_zero (by norm_num) hcu)
    rcases hs' with rfl | rfl | rfl
    · have : q_u = 0 ∨ q_u = 1 := by omega
      rcases this with rfl | rfl <;> simp [Finset.sum_range_succ, hc0, hc_p1, hc_m1] <;> omega
    · have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 := by omega
      have hm2' : c (-(2 * c_u)) ≤ M1 := by rwa [show (-2 : ℝ) * c_u = -(2 * c_u) by ring] at hc_m2
      rcases this with rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1]; omega
    · have : q_u = 0 ∨ q_u = 1 ∨ q_u = 2 ∨ q_u = 3 := by omega
      have h23_disj : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
          c (sgn * (2 * c_u)) = 0 ∨ c (sgn * (3 * c_u)) = 0 := by
        intro sgn hsgn
        by_cases h2z : c (sgn * (2 * c_u)) = 0
        · exact Or.inl h2z
        by_cases h3z : c (sgn * (3 * c_u)) = 0
        · exact Or.inr h3z
        exfalso
        have h2nz : c (sgn * (2 * c_u)) ≠ 0 := h2z
        have h3nz : c (sgn * (3 * c_u)) ≠ 0 := h3z
        have hex2 : ∃ k2 : ℤ, sgn * (2 * c_u) = (k2 : ℝ) * c_a ∧ -8 ≤ k2 ∧ k2 ≤ 8 := by
          refine Classical.byContradiction fun h => h2nz ?_
          push_neg at h
          by_cases he : ∃ k : ℤ, sgn * (2 * c_u) = (k : ℝ) * c_a
          · obtain ⟨k, hk⟩ := he; rw [hk, hc_int k]; exact hzero_outside k (fun ⟨a, b⟩ => (h k hk a).not_le b)
          · push_neg at he; exact hc_nonint _ he
        have hex3 : ∃ k3 : ℤ, sgn * (3 * c_u) = (k3 : ℝ) * c_a ∧ -8 ≤ k3 ∧ k3 ≤ 8 := by
          refine Classical.byContradiction fun h => h3nz ?_
          push_neg at h
          by_cases he : ∃ k : ℤ, sgn * (3 * c_u) = (k : ℝ) * c_a
          · obtain ⟨k, hk⟩ := he; rw [hk, hc_int k]; exact hzero_outside k (fun ⟨a, b⟩ => (h k hk a).not_le b)
          · push_neg at he; exact hc_nonint _ he
        obtain ⟨k2, hk2, h2lo, h2hi⟩ := hex2
        obtain ⟨k3, hk3, h3lo, h3hi⟩ := hex3
        have h1eq : sgn * c_u = ((k3 - k2 : ℤ) : ℝ) * c_a := by push_cast; linarith
        have h2z : 2 * (k3 - k2) = k2 := by
          have : (2 : ℝ) * ((k3 - k2 : ℤ) : ℝ) = (k2 : ℝ) := mul_right_cancel₀ hca (by linarith)
          exact_mod_cast this
        have hne01 : k3 - k2 ≠ 0 ∧ k3 - k2 ≠ 1 ∧ k3 - k2 ≠ -1 := by
          refine ⟨?_, ?_, ?_⟩
          · intro h0; rw [h0, Int.cast_zero, zero_mul] at h1eq
            rcases hsgn with rfl | rfl <;> simp [hcu] at h1eq
          · intro h1; rw [h1, Int.cast_one, one_mul] at h1eq
            rcases hsgn with rfl | rfl
            · exact hne_mag.1 (by simpa using h1eq)
            · exact hne_mag.2 (by linarith [show -c_u = c_a by simpa using h1eq])
          · intro hm1; rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul] at h1eq
            rcases hsgn with rfl | rfl
            · exact hne_mag.2 (by simpa using h1eq)
            · exact hne_mag.1 (by linarith [show -c_u = -c_a by simpa using h1eq])
        apply hstep
        refine ⟨if sgn = 1 then k3 - k2 else -(k3 - k2), ?_, ?_⟩
        · rcases hsgn with rfl | rfl
          · simp only [↓reduceIte]
            have : k3 - k2 = -8 ∨ k3 - k2 = -7 ∨ k3 - k2 = -6 ∨ k3 - k2 = -5 ∨ k3 - k2 = -4 ∨
                   k3 - k2 = -3 ∨ k3 - k2 = -2 ∨ k3 - k2 = 2 ∨ k3 - k2 = 3 ∨ k3 - k2 = 4 ∨
                   k3 - k2 = 5 ∨ k3 - k2 = 6 ∨ k3 - k2 = 7 ∨ k3 - k2 = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, ge2Keys]
          · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
            have : -(k3 - k2) = -8 ∨ -(k3 - k2) = -7 ∨ -(k3 - k2) = -6 ∨ -(k3 - k2) = -5 ∨ -(k3 - k2) = -4 ∨
                   -(k3 - k2) = -3 ∨ -(k3 - k2) = -2 ∨ -(k3 - k2) = 2 ∨ -(k3 - k2) = 3 ∨ -(k3 - k2) = 4 ∨
                   -(k3 - k2) = 5 ∨ -(k3 - k2) = 6 ∨ -(k3 - k2) = 7 ∨ -(k3 - k2) = 8 := by omega
            rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              simp [h, ge2Keys]
        · rcases hsgn with rfl | rfl
          · simpa using h1eq
          · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; push_cast; linarith
      have hm2' : c (-(2 * c_u)) ≤ M1 := by rwa [show (-2 : ℝ) * c_u = -(2 * c_u) by ring] at hc_m2
      have hm3' : c (-(3 * c_u)) ≤ M1 := by rwa [show (-3 : ℝ) * c_u = -(3 * c_u) by ring] at hc_m3
      rcases this with rfl | rfl | rfl | rfl
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_m1]
        rcases h23_disj (-1) (Or.inr rfl) with h2z | h3z
        · rw [show -(2 * c_u) = -1 * (2 * c_u) by ring, h2z]; omega
        · rw [show -(3 * c_u) = -1 * (3 * c_u) by ring, h3z]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1, hc_m1]; omega
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero, sub_self, zero_mul]
        norm_num [Nat.choose]; rw [hc0, hc_p1]
        rcases h23_disj 1 (Or.inl rfl) with h2z | h3z
        · rw [show (2 : ℝ) * c_u = 1 * (2 * c_u) by ring, h2z]; omega
        · rw [show (3 : ℝ) * c_u = 1 * (3 * c_u) by ring, h3z]; omega

/-! ### 3. Bridging `sdTable` & `eqTable` to `boolCubeOn (Fin n)` -/

set_option maxHeartbeats 1200000 in
theorem cond_density_s123_double_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (c2 : ℝ) (w2 : Fin n → ℝ) (hc2 : c2 ≠ 0) (hw2 : IsSignVec w2) (hv2_eq : v2 = c2 • w2)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    (hdv : dot v2 v = 0)
    (c_a : ℝ) (j : Fin n) (hca : c_a ≠ 0) (hjS : j ∈ vecSupp w2) (hvj : v j = 2 * c_a)
    (hrest : ∀ x ∈ vecSupp w2, x ≠ j → v x = 0 ∨ v x = c_a ∨ v x = -c_a)
    (hge2 : 2 ≤ (((vecSupp w2).erase j).filter (fun x => v x ≠ 0)).card)
    (c_u : ℝ) (wu : Fin n → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x => if x ∈ vecSupp w2 then 0 else v x) = c_u • wu)
    (hs123 : (vecSupp wu).card = 1 ∨ (vecSupp wu).card = 2 ∨ (vecSupp wu).card = 3) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  set S2 := vecSupp w2
  set s := S2.card
  set q := (negSupp w2).card
  set R := S2.erase j
  -- Rewrite dot v2 b ≠ 0 to dot w2 b ≠ 0
  have hdot_smul : ∀ b : Fin n → ℝ, dot v2 b = c2 * dot w2 b := fun b => by
    rw [hv2_eq]; unfold dot; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hv2_iff : ∀ b : Fin n → ℝ, (dot v2 b ≠ 0) ↔ (dot w2 b ≠ 0) := fun b => by
    rw [hdot_smul]; exact mul_ne_zero_iff_left hc2
  simp only [hv2_iff]
  -- Fubini on u
  have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) → (dot w2 b1 ≠ 0 ↔ dot w2 b2 ≠ 0) := by
    intro b1 b2 heq
    have hdot : dot w2 b1 = dot w2 b2 := by
      apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ S2
      · rw [heq x hx]
      · have hw0 : w2 x = 0 := Classical.byContradiction fun hnz => hx (mem_vecSupp.mpr hnz)
        simp [hw0]
    rw [hdot]
  have hfub := fubini_equal_mag_compl_eq S2 (fun b => dot w2 b ≠ 0) hP_dep v c_u wu hcu hwu hu_eq
  -- Integer encodings of w2 and a0 on R
  let wZ : Fin n → ℤ := fun x => if w2 x = 1 then 1 else if w2 x = -1 then -1 else 0
  let aZ : Fin n → ℤ := fun x => if v x = c_a then 1 else if v x = -c_a then -1 else 0
  have hwZ_R : ∀ x ∈ R, wZ x = 1 ∨ wZ x = -1 := by
    intro x hx
    have hxS : x ∈ S2 := Finset.mem_of_mem_erase hx
    rcases hw2 x with hm1 | h0 | h1
    · right; dsimp [wZ]; rw [hm1]; norm_num
    · exact absurd h0 (mem_vecSupp.mp hxS)
    · left; dsimp [wZ]; rw [h1]; norm_num
  have haZ_R : ∀ x ∈ R, aZ x = 1 ∨ aZ x = 0 ∨ aZ x = -1 := by
    intro x hx
    rcases hrest x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) with h0 | h1 | hm1
    · right; left; dsimp [aZ]; rw [h0]; simp [hca.symm, (neg_ne_zero.mpr hca).symm]
    · left; dsimp [aZ]; rw [h1]; simp
    · right; right; dsimp [aZ]; rw [hm1]; simp [show -c_a ≠ c_a by intro h; apply hca; linarith]
  have hw_cast : ∀ x ∈ R, (wZ x : ℝ) = w2 x := by
    intro x hx; have hxS := Finset.mem_of_mem_erase hx
    rcases hw2 x with hm1 | h0 | h1
    · dsimp [wZ]; rw [hm1]; norm_num
    · exact absurd h0 (mem_vecSupp.mp hxS)
    · dsimp [wZ]; rw [h1]; norm_num
  have ha_cast : ∀ x ∈ R, (aZ x : ℝ) * c_a = v x := by
    intro x hx
    rcases hrest x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) with h0 | h1 | hm1
    · dsimp [aZ]; rw [h0]; simp [hca.symm, (neg_ne_zero.mpr hca).symm]
    · dsimp [aZ]; rw [h1]; simp
    · dsimp [aZ]; rw [hm1]; simp [show -c_a ≠ c_a by intro h; apply hca; linarith]
  -- Bucket cardinalities on R
  set npp := (R.filter (fun x => wZ x = 1 ∧ aZ x = 1)).card
  set npm := (R.filter (fun x => wZ x = 1 ∧ aZ x = -1)).card
  set np0 := (R.filter (fun x => wZ x = 1 ∧ aZ x = 0)).card
  set nmp := (R.filter (fun x => wZ x = -1 ∧ aZ x = 1)).card
  set nmm := (R.filter (fun x => wZ x = -1 ∧ aZ x = -1)).card
  set nm0 := (R.filter (fun x => wZ x = -1 ∧ aZ x = 0)).card
  have hwj_cases : w2 j = 1 ∨ w2 j = -1 := by
    rcases hw2 j with hm1 | h0 | h1
    · exact Or.inr hm1
    · exact absurd h0 (mem_vecSupp.mp hjS)
    · exact Or.inl h1
  let wjPos : Bool := decide (w2 j = 1)
  have hP_card : npp + npm + np0 = (s - q) - (if wjPos then 1 else 0) := by
    have h1 : npp + npm + np0 = (R.filter (fun x => wZ x = 1)).card := by
      have hdisj1 : Disjoint (R.filter (fun x => wZ x = 1 ∧ aZ x = 1)) (R.filter (fun x => wZ x = 1 ∧ aZ x = -1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint (R.filter (fun x => wZ x = 1 ∧ aZ x = 1) ∪ R.filter (fun x => wZ x = 1 ∧ aZ x = -1))
          (R.filter (fun x => wZ x = 1 ∧ aZ x = 0)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1; rw [Finset.mem_filter] at h2
        rcases h1 with h | h <;> omega
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hx, hw, _⟩ | ⟨hx, hw, _⟩) | ⟨hx, hw, _⟩) <;> exact ⟨hx, hw⟩
      · rintro ⟨hx, hw⟩; rcases haZ_R x hx with h | h | h
        · exact Or.inl (Or.inl ⟨hx, hw, h⟩)
        · exact Or.inr ⟨hx, hw, h⟩
        · exact Or.inl (Or.inr ⟨hx, hw, h⟩)
    rw [h1]
    have hpos_S2 : (S2.filter (fun x => wZ x = 1)).card = s - q := by
      have hpart : (S2.filter (fun x => wZ x = 1)).card + (S2.filter (fun x => wZ x = -1)).card = s := by
        have hd : Disjoint (S2.filter (fun x => wZ x = 1)) (S2.filter (fun x => wZ x = -1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_filter] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hd]; congr 1; ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; rcases hw2 x with hm1 | h0 | h1
          · exact Or.inr ⟨hx, by dsimp [wZ]; rw [hm1]; norm_num⟩
          · exact absurd h0 (mem_vecSupp.mp hx)
          · exact Or.inl ⟨hx, by dsimp [wZ]; rw [h1]; norm_num⟩
      have hneg_eq : (S2.filter (fun x => wZ x = -1)).card = q := by
        congr 1; ext x; simp only [Finset.mem_filter, negSupp, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, hw⟩; rcases hw2 x with hm1 | h0 | h1
          · exact hm1
          · exact absurd h0 (mem_vecSupp.mp hx)
          · dsimp [wZ] at hw; rw [h1] at hw; norm_num at hw
        · intro hm1; exact ⟨mem_vecSupp.mpr (by rw [hm1]; norm_num), by dsimp [wZ]; rw [hm1]; norm_num⟩
      omega
    have hR_filt : R.filter (fun x => wZ x = 1) = (S2.filter (fun x => wZ x = 1)).erase j := by
      ext x; simp [R, Finset.mem_filter, Finset.mem_erase, and_assoc, and_left_comm]
    rw [hR_filt]
    rcases hwj_cases with h1 | hm1
    · have hj_in : j ∈ S2.filter (fun x => wZ x = 1) :=
        Finset.mem_filter.mpr ⟨hjS, by dsimp [wZ]; rw [h1]; norm_num⟩
      rw [Finset.card_erase_of_mem hj_in, hpos_S2]; simp [wjPos, h1]
    · have hj_not : j ∉ S2.filter (fun x => wZ x = 1) := by
        intro h; have := (Finset.mem_filter.mp h).2; dsimp [wZ] at this; rw [hm1] at this; norm_num at this
      rw [Finset.erase_eq_of_notMem hj_not, hpos_S2]; simp [wjPos, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
  have hQ_card : nmp + nmm + nm0 = q - (if wjPos then 0 else 1) := by
    have h1 : nmp + nmm + nm0 = (R.filter (fun x => wZ x = -1)).card := by
      have hdisj1 : Disjoint (R.filter (fun x => wZ x = -1 ∧ aZ x = 1)) (R.filter (fun x => wZ x = -1 ∧ aZ x = -1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint (R.filter (fun x => wZ x = -1 ∧ aZ x = 1) ∪ R.filter (fun x => wZ x = -1 ∧ aZ x = -1))
          (R.filter (fun x => wZ x = -1 ∧ aZ x = 0)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1; rw [Finset.mem_filter] at h2
        rcases h1 with h | h <;> omega
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hx, hw, _⟩ | ⟨hx, hw, _⟩) | ⟨hx, hw, _⟩) <;> exact ⟨hx, hw⟩
      · rintro ⟨hx, hw⟩; rcases haZ_R x hx with h | h | h
        · exact Or.inl (Or.inl ⟨hx, hw, h⟩)
        · exact Or.inr ⟨hx, hw, h⟩
        · exact Or.inl (Or.inr ⟨hx, hw, h⟩)
    rw [h1]
    have hneg_S2 : (S2.filter (fun x => wZ x = -1)).card = q := by
      congr 1; ext x; simp only [Finset.mem_filter, negSupp, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hw⟩; rcases hw2 x with hm1 | h0 | h1
        · exact hm1
        · exact absurd h0 (mem_vecSupp.mp hx)
        · dsimp [wZ] at hw; rw [h1] at hw; norm_num at hw
      · intro hm1; exact ⟨mem_vecSupp.mpr (by rw [hm1]; norm_num), by dsimp [wZ]; rw [hm1]; norm_num⟩
    have hR_filt : R.filter (fun x => wZ x = -1) = (S2.filter (fun x => wZ x = -1)).erase j := by
      ext x; simp [R, Finset.mem_filter, Finset.mem_erase, and_assoc, and_left_comm]
    rw [hR_filt]
    rcases hwj_cases with h1 | hm1
    · have hj_not : j ∉ S2.filter (fun x => wZ x = -1) := by
        intro h; have := (Finset.mem_filter.mp h).2; dsimp [wZ] at this; rw [h1] at this; norm_num at this
      rw [Finset.erase_eq_of_notMem hj_not, hneg_S2]; simp [wjPos, h1]
    · have hj_in : j ∈ S2.filter (fun x => wZ x = -1) :=
        Finset.mem_filter.mpr ⟨hjS, by dsimp [wZ]; rw [hm1]; norm_num⟩
      rw [Finset.card_erase_of_mem hj_in, hneg_S2]; simp [wjPos, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
  have hge2_buckets : npp + npm + nmp + nmm ≥ 2 := by
    have hsub : R.filter (fun x => v x ≠ 0) =
        (R.filter (fun x => wZ x = 1 ∧ aZ x = 1)) ∪ (R.filter (fun x => wZ x = 1 ∧ aZ x = -1)) ∪
        (R.filter (fun x => wZ x = -1 ∧ aZ x = 1)) ∪ (R.filter (fun x => wZ x = -1 ∧ aZ x = -1)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hvnz⟩
        rcases hwZ_R x hx with hw | hw <;> rcases haZ_R x hx with ha | ha | ha
        · exact Or.inl (Or.inl (Or.inl ⟨hx, hw, ha⟩))
        · exfalso; apply hvnz; rw [← ha_cast x hx, ha]; simp
        · exact Or.inl (Or.inl (Or.inr ⟨hx, hw, ha⟩))
        · exact Or.inl (Or.inr ⟨hx, hw, ha⟩)
        · exfalso; apply hvnz; rw [← ha_cast x hx, ha]; simp
        · exact Or.inr ⟨hx, hw, ha⟩
      · rintro (((⟨hx, _, ha⟩ | ⟨hx, _, ha⟩) | ⟨hx, _, ha⟩) | ⟨hx, _, ha⟩) <;>
          exact ⟨hx, by rw [← ha_cast x hx, ha]; simp [hca]⟩
    have hle : (R.filter (fun x => v x ≠ 0)).card ≤ npp + npm + nmp + nmm := by
      rw [hsub]
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    omega
  -- Orthogonality: 2 * w_j + (npp - npm) - (nmp - nmm) = 0
  have horth_int : (if wjPos then (2 : ℤ) else -2) + ((npp : ℤ) - npm) - ((nmp : ℤ) - nmm) = 0 := by
    have hdw2 : dot w2 v = 0 := by
      rw [hdot_smul] at hdv; exact (mul_eq_zero.mp hdv).resolve_left hc2
    have hsum_S2 : ∑ x ∈ S2, w2 x * v x = 0 := by
      rw [← hdw2]; unfold dot
      apply Finset.sum_subset (Finset.subset_univ S2); intro x _ hx
      have : w2 x = 0 := Classical.byContradiction fun hnz => hx (mem_vecSupp.mpr hnz)
      simp [this]
    rw [← Finset.add_sum_erase S2 _ hjS] at hsum_S2
    have hR_sum : ∑ x ∈ R, w2 x * v x = (((npp : ℤ) - npm - nmp + nmm : ℤ) : ℝ) * c_a := by
      have h1 : ∑ x ∈ R, w2 x * v x = (∑ x ∈ R, ((wZ x * aZ x : ℤ) : ℝ)) * c_a := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x hx
        rw [← hw_cast x hx, ← ha_cast x hx]; push_cast; ring
      rw [h1]; congr 1
      have h2 : ∑ x ∈ R, wZ x * aZ x = (npp : ℤ) - npm - nmp + nmm := by
        have hsplit : ∑ x ∈ R, wZ x * aZ x =
            (∑ x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = 1), wZ x * aZ x) +
            (∑ x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = -1), wZ x * aZ x) +
            (∑ x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = 1), wZ x * aZ x) +
            (∑ x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = -1), wZ x * aZ x) := by
          have hun : R.filter (fun x => wZ x * aZ x ≠ 0) =
              (R.filter (fun x => wZ x = 1 ∧ aZ x = 1)) ∪ (R.filter (fun x => wZ x = 1 ∧ aZ x = -1)) ∪
              (R.filter (fun x => wZ x = -1 ∧ aZ x = 1)) ∪ (R.filter (fun x => wZ x = -1 ∧ aZ x = -1)) := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hx, hnz⟩; rcases hwZ_R x hx with hw | hw <;> rcases haZ_R x hx with ha | ha | ha <;>
                simp [hx, hw, ha] at hnz ⊢
            · rintro (((⟨hx, hw, ha⟩ | ⟨hx, hw, ha⟩) | ⟨hx, hw, ha⟩) | ⟨hx, hw, ha⟩) <;>
                simp [hx, hw, ha]
          rw [← Finset.sum_filter_ne_zero, hun]
          rw [Finset.sum_union, Finset.sum_union, Finset.sum_union]
          · rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
          · rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1 with h | h <;> omega
          · rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with (h | h) | h <;> omega
        rw [hsplit]
        have s1 : ∑ x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = 1), wZ x * aZ x = (npp : ℤ) := by
          trans (∑ _x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = 1), (1 : ℤ))
          · apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_filter] at hx; rw [hx.2.1, hx.2.2]; ring
          · simp [npp]
        have s2 : ∑ x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = -1), wZ x * aZ x = -(npm : ℤ) := by
          trans (∑ _x ∈ R.filter (fun x => wZ x = 1 ∧ aZ x = -1), (-1 : ℤ))
          · apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_filter] at hx; rw [hx.2.1, hx.2.2]; ring
          · simp [npm]
        have s3 : ∑ x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = 1), wZ x * aZ x = -(nmp : ℤ) := by
          trans (∑ _x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = 1), (-1 : ℤ))
          · apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_filter] at hx; rw [hx.2.1, hx.2.2]; ring
          · simp [nmp]
        have s4 : ∑ x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = -1), wZ x * aZ x = (nmm : ℤ) := by
          trans (∑ _x ∈ R.filter (fun x => wZ x = -1 ∧ aZ x = -1), (1 : ℤ))
          · apply Finset.sum_congr rfl; intro x hx; rw [Finset.mem_filter] at hx; rw [hx.2.1, hx.2.2]; ring
          · simp [nmm]
        rw [s1, s2, s3, s4]; ring
      exact_mod_cast h2
    rw [hvj, hR_sum] at hsum_S2
    have hfac : (2 * w2 j + (((npp : ℤ) - npm - nmp + nmm : ℤ) : ℝ)) * c_a = 0 := by linarith
    have hzeroR : 2 * w2 j + (((npp : ℤ) - npm - nmp + nmm : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hfac).resolve_right hca
    rcases hwj_cases with h1 | hm1
    · simp only [wjPos, h1, decide_true, ↓reduceIte]
      rw [h1] at hzeroR
      rw [show (2 : ℝ) * 1 = ((2 : ℤ) : ℝ) by norm_num, ← Int.cast_add] at hzeroR
      have : (2 : ℤ) + ((npp : ℤ) - npm - nmp + nmm) = 0 := Int.cast_eq_zero.mp hzeroR
      omega
    · simp only [wjPos, hm1, show (-1 : ℝ) ≠ 1 by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hm1] at hzeroR
      rw [show (2 : ℝ) * -1 = ((-2 : ℤ) : ℝ) by norm_num, ← Int.cast_add] at hzeroR
      have : (-2 : ℤ) + ((npp : ℤ) - npm - nmp + nmm) = 0 := Int.cast_eq_zero.mp hzeroR
      omega
  -- Bounds ≤ 4 on all 6 buckets from hp
  have hs_le4 : s ≤ 8 ∧ s - q ≤ 4 ∧ q ≤ 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
                   ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hle4 : npp ≤ 4 ∧ npm ≤ 4 ∧ np0 ≤ 4 ∧ nmp ≤ 4 ∧ nmm ≤ 4 ∧ nm0 ≤ 4 := by omega
  -- Look up matching entry in sdTable via sdTable_exhaustive_bool!
  have hvalid : sdValid s q wjPos npp npm nmp nmm = true := by
    unfold sdValid
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    cases h : wjPos <;> simp [h] at horth_int ⊢ <;> omega
  have hex_entry : ∃ e ∈ sdTable, e.s = s ∧ e.q = q ∧ e.wjPos = wjPos ∧
      e.npp = npp ∧ e.npm = npm ∧ e.nmp = nmp ∧ e.nmm = nmm := by
    have h := sdTable_exhaustive_bool
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at h
    have h1 := h (s, q) hp wjPos (by cases wjPos <;> simp)
      npp (List.mem_range.mpr (by omega)) npm (List.mem_range.mpr (by omega))
      nmp (List.mem_range.mpr (by omega)) nmm (List.mem_range.mpr (by omega))
    rcases h1 with hnot | ⟨e, he, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
    · rw [hvalid] at hnot; exact absurd hnot (by decide)
    · exact ⟨e, he, h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨e, he_mem, hes, heq, hewj, henpp, henpm, henmp, henmm⟩ := hex_entry
  have he_bounds : checkSDRowBounds e.row = true := List.all_eq_true.mp sdTable_bounds e he_mem
  have he_row : e.row = sdRowCompute e := by
    have := List.all_eq_true.mp sdTable_rows_valid e he_mem
    exact beq_iff_eq.mp this
  -- Project `c_proj t` onto `S2` and connect to `rowAt e.row`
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
    have ha_eq : dot a (fun x => if hx : x ∈ S2 then bS ⟨x, hx⟩ else 0) =
        ∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x := by
      unfold dot; rw [← Finset.sum_subset (Finset.subset_univ S2) (fun x _ hx => by simp [a, hx])]
      rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [a, x.2]
    rw [hw_eq, ha_eq]
  -- Split `cS2` by `bS j = 0` vs `bS j = 1` and apply `six_bucket_subset_card` on `R`!
  have hcS2_eq : ∀ k : ℤ, cS2 ((k : ℝ) * c_a) = rowAt e.row k := by
    intro k
    -- Split boolCubeOn S2 into bS j = 0 and bS j = 1
    have hsplit_j : cS2 ((k : ℝ) * c_a) =
        count6Pred npp npm np0 nmp nmm nm0 0 0 (fun w a => w ≠ 0 ∧ a = k) +
        count6Pred npp npm np0 nmp nmm nm0 (if wjPos then 1 else -1) 2 (fun w a => w ≠ 0 ∧ a = k) := by
      let jSub : {x : Fin n // x ∈ S2} := ⟨j, hjS⟩
      have hpart : cS2 ((k : ℝ) * c_a) =
          (((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
            (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
            (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a)).filter (fun bS => bS jSub = 0)).card +
          (((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
            (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
            (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a)).filter (fun bS => bS jSub = 1)).card := by
        have hdisj : Disjoint
            (((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
              (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
              (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a)).filter (fun bS => bS jSub = 0))
            (((boolCubeOn {x : Fin n // x ∈ S2}).filter (fun bS =>
              (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) ≠ 0 ∧
              (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a)).filter (fun bS => bS jSub = 1)) := by
          rw [Finset.disjoint_left]; intro b h0 h1; rw [Finset.mem_filter] at h0 h1; linarith [h0.2, h1.2]
        dsimp only [cS2]; rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb; rcases mem_boolCubeOn.mp hb.1 jSub with h0 | h1
          · exact Or.inl ⟨hb, h0⟩
          · exact Or.inr ⟨hb, h1⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      rw [hpart]; congr 1
      · -- bS j = 0 -> six_bucket_subset_card R wZ aZ 0 0
        rw [← six_bucket_subset_card R wZ aZ hwZ_R haZ_R 0 0 (fun w a => w ≠ 0 ∧ a = k)]
        apply Finset.card_bij (fun (bS : {x : Fin n // x ∈ S2} → ℝ) _ => fun (x : {x : Fin n // x ∈ R}) => bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
        · intro bS hbS; rw [Finset.mem_filter, Finset.mem_filter] at hbS
          simp only [Finset.mem_filter]; refine ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hbS.1.1 _), ?_⟩
          have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ R}, wZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0) : ℤ) : ℝ) := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then w2 x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 0 from hbS.2,
                mul_zero, zero_add, zero_add]
            push_cast; rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), ← hw_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbS.1.1 ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
          have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 0 from hbS.2,
                mul_zero, zero_add, zero_add]
            push_cast; rw [Finset.sum_mul, ← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), ← ha_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbS.1.1 ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
          constructor
          · intro h0; apply hbS.1.2.1; rw [hw_sum, h0]; simp
          · have h2 := hbS.1.2.2; rw [ha_sum] at h2
            exact Int.cast_inj.mp (mul_right_cancel₀ hca h2)
        · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_filter] at hb1 hb2; ext ⟨x, hx⟩
          by_cases hxj : x = j
          · subst hxj; exact hb1.2.trans hb2.2.symm
          · exact congr_fun heq ⟨x, Finset.mem_erase.mpr ⟨hxj, hx⟩⟩
        · intro bR hbR; simp only [Finset.mem_filter] at hbR
          let bS : {x : Fin n // x ∈ S2} → ℝ := fun x =>
            if hx : x.1 = j then 0 else bR ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          have hbSj : bS jSub = 0 := by simp [bS, jSub]
          have hbSR : ∀ x : {x : Fin n // x ∈ R}, bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = bR x :=
            fun x => by dsimp [bS]; rw [dif_neg (Finset.ne_of_mem_erase x.2)]
          refine ⟨bS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [bS]; split_ifs with hx; exact Or.inl rfl; exact mem_boolCubeOn.mp hbR.1 _), ?_⟩, hbSj⟩,
            funext hbSR⟩
          have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ R}, wZ x.1 * (if bR x = 1 then 1 else 0) : ℤ) : ℝ) := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then w2 x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 0 from hbSj,
                mul_zero, zero_add, zero_add]
            push_cast; rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), hbSR x, ← hw_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbR.1 x with hb | hb <;> simp [hb]
          have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              ((0 + ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bR x = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 0 from hbSj,
                mul_zero, zero_add, zero_add]
            push_cast; rw [Finset.sum_mul, ← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), hbSR x, ← ha_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbR.1 x with hb | hb <;> simp [hb]
          rw [hw_sum, ha_sum]
          exact ⟨Int.cast_ne_zero.mpr hbR.2.1, by rw [hbR.2.2]⟩
      · -- bS j = 1 -> six_bucket_subset_card R wZ aZ (if wjPos then 1 else -1) 2
        rw [← six_bucket_subset_card R wZ aZ hwZ_R haZ_R (if wjPos then 1 else -1) 2 (fun w a => w ≠ 0 ∧ a = k)]
        have hwj_cast : ((if wjPos then (1 : ℤ) else -1 : ℤ) : ℝ) = w2 j := by
          rcases hwj_cases with h1 | hm1
          · simp [wjPos, h1]
          · simp [wjPos, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
        apply Finset.card_bij (fun (bS : {x : Fin n // x ∈ S2} → ℝ) _ => fun (x : {x : Fin n // x ∈ R}) => bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
        · intro bS hbS; rw [Finset.mem_filter, Finset.mem_filter] at hbS
          simp only [Finset.mem_filter]; refine ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hbS.1.1 _), ?_⟩
          have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              (((if wjPos then (1 : ℤ) else -1) +
                ∑ x : {x : Fin n // x ∈ R}, wZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0) : ℤ) : ℝ) := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then w2 x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 1 from hbS.2, mul_one]
            rw [Int.cast_add, hwj_cast]; congr 1
            push_cast; rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), ← hw_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbS.1.1 ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
          have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              (((2 : ℤ) +
                ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 1 from hbS.2, mul_one, hvj]
            push_cast; rw [add_mul, Finset.sum_mul]; congr 1
            rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), ← ha_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbS.1.1 ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
          constructor
          · intro h0; apply hbS.1.2.1; rw [hw_sum, h0]; simp
          · have h2 := hbS.1.2.2; rw [ha_sum] at h2
            exact Int.cast_inj.mp (mul_right_cancel₀ hca h2)
        · intro b1 hb1 b2 hb2 heq; rw [Finset.mem_filter] at hb1 hb2; ext ⟨x, hx⟩
          by_cases hxj : x = j
          · subst hxj; exact hb1.2.trans hb2.2.symm
          · exact congr_fun heq ⟨x, Finset.mem_erase.mpr ⟨hxj, hx⟩⟩
        · intro bR hbR; simp only [Finset.mem_filter] at hbR
          let bS : {x : Fin n // x ∈ S2} → ℝ := fun x =>
            if hx : x.1 = j then 1 else bR ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          have hbSj : bS jSub = 1 := by simp [bS, jSub]
          have hbSR : ∀ x : {x : Fin n // x ∈ R}, bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = bR x :=
            fun x => by dsimp [bS]; rw [dif_neg (Finset.ne_of_mem_erase x.2)]
          refine ⟨bS, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [bS]; split_ifs with hx; exact Or.inr rfl; exact mem_boolCubeOn.mp hbR.1 _), ?_⟩, hbSj⟩,
            funext hbSR⟩
          have hw_sum : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
              (((if wjPos then (1 : ℤ) else -1) +
                ∑ x : {x : Fin n // x ∈ R}, wZ x.1 * (if bR x = 1 then 1 else 0) : ℤ) : ℝ) := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, w2 x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then w2 x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 1 from hbSj, mul_one]
            rw [Int.cast_add, hwj_cast]; congr 1
            push_cast; rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), hbSR x, ← hw_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbR.1 x with hb | hb <;> simp [hb]
          have ha_sum : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
              (((2 : ℤ) + ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bR x = 1 then 1 else 0) : ℤ) : ℝ) * c_a := by
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, show bS ⟨j, hjS⟩ = 1 from hbSj, mul_one, hvj]
            push_cast; rw [add_mul, Finset.sum_mul]; congr 1
            rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_of_mem_erase x.2), hbSR x, ← ha_cast x.1 x.2]
            rcases mem_boolCubeOn.mp hbR.1 x with hb | hb <;> simp [hb]
          rw [hw_sum, ha_sum]
          exact ⟨Int.cast_ne_zero.mpr hbR.2.1, by rw [hbR.2.2]⟩
    rw [hsplit_j, ← count6L_eq_pred, ← count6L_eq_pred]
    by_cases hkr : -8 ≤ k ∧ k ≤ 8
    · unfold sdRowCompute at he_row; rw [rowAt_of_eq_map e.row _ he_row k hkr]
      have hnp0 : (e.s - e.q) - (if e.wjPos then 1 else 0) - e.npp - e.npm = np0 := by
        rw [hes, heq, hewj, henpp, henpm]; omega
      have hnm0 : e.q - (if e.wjPos then 0 else 1) - e.nmp - e.nmm = nm0 := by
        rw [heq, hewj, henmp, henmm]; omega
      rw [hnp0, hnm0, henpp, henpm, henmp, henmm, hewj]
      rw [count6Fast_eq_count6L npp npm np0 nmp nmm nm0 0 0 0 (k + 8).toNat
            hle4.1 hle4.2.1 hle4.2.2.1 hle4.2.2.2.1 hle4.2.2.2.2.1 hle4.2.2.2.2.2,
          count6Fast_eq_count6L npp npm np0 nmp nmm nm0 (if wjPos then 1 else 0) (if wjPos then 0 else 1) 2 (k + 8).toNat
            hle4.1 hle4.2.1 hle4.2.2.1 hle4.2.2.2.1 hle4.2.2.2.2.1 hle4.2.2.2.2.2]
      have hk_eq : (((k + 8).toNat : ℤ) - 8) = k := by omega
      have hw0_eq : ((if wjPos then (1 : ℕ) else 0 : ℕ) : ℤ) - ((if wjPos then (0 : ℕ) else 1 : ℕ) : ℤ) =
          (if wjPos then (1 : ℤ) else -1) := by cases wjPos <;> decide
      rw [hk_eq, hw0_eq]; simp
    · -- k outside [-8, 8]: both count6L terms are 0!
      unfold rowAt; rw [if_neg hkr]
      rw [count6L_eq_pred, count6L_eq_pred]
      have hzero_pred : ∀ (w0 a0 : ℤ), (a0 = 0 ∨ a0 = 2) →
          count6Pred npp npm np0 nmp nmm nm0 w0 a0 (fun w a => w ≠ 0 ∧ a = k) = 0 := by
        intro w0 a0 ha0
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
        -- Note npp + nmp ≤ 6 and npm + nmm ≤ 6 (since s - 1 ≤ 7)
        have htot : npp + npm + nmp + nmm ≤ 7 := by
          cases h : wjPos <;> simp [h] at hP_card hQ_card <;> omega
        have hne : a0 + (kpp : ℤ) - kpm + kmp - kmm ≠ k := by
          rcases ha0 with rfl | rfl <;> omega
        rw [if_neg (fun h => hne h.2)]
      rw [hzero_pred 0 0 (Or.inl rfl), hzero_pred _ 2 (Or.inr rfl)]
  -- Also cS2 t = 0 if t is not an integer multiple of c_a
  have hcS2_nonint : ∀ t : ℝ, (∀ k : ℤ, t ≠ (k : ℝ) * c_a) → cS2 t = 0 := by
    intro t hnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro bS hbS ⟨_, hsum⟩
    have hval : ∃ k : ℤ, (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a := by
      refine ⟨(if bS ⟨j, hjS⟩ = 1 then 2 else 0) +
        ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0), ?_⟩
      have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
          ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
        rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
      rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, hvj]
      push_cast; rw [add_mul, Finset.sum_mul]; congr 1
      · rcases mem_boolCubeOn.mp hbS ⟨j, hjS⟩ with hb | hb <;> simp [hb]
      · rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
        rw [dif_pos (Finset.mem_of_mem_erase x.2), ← ha_cast x.1 x.2]
        rcases mem_boolCubeOn.mp hbS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
    obtain ⟨k, hk⟩ := hval
    exact hnt k (hsum.symm.trans hk)
  -- Total G2 on S2 equals e.row.sum!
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
          -- Show sum of v_x bS_x is k * c_a with -8 ≤ k ≤ 8
          let k : ℤ := (if bS ⟨j, hjS⟩ = 1 then 2 else 0) +
            ∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0)
          have hk_eq : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) = (k : ℝ) * c_a := by
            dsimp only [k]
            have h1 : (∑ x : {x : Fin n // x ∈ S2}, v x.1 * bS x) =
                ∑ x ∈ S2, (if hx : x ∈ S2 then v x * bS ⟨x, hx⟩ else 0) := by
              rw [← Finset.sum_attach S2]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [h1, ← Finset.add_sum_erase S2 _ hjS, dif_pos hjS, hvj]
            push_cast; rw [add_mul, Finset.sum_mul]; congr 1
            · rcases mem_boolCubeOn.mp hbS ⟨j, hjS⟩ with hb | hb <;> simp [hb]
            · rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _
              rw [dif_pos (Finset.mem_of_mem_erase x.2), ← ha_cast x.1 x.2]
              rcases mem_boolCubeOn.mp hbS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ with hb | hb <;> simp [hb]
          have hk_bd : -8 ≤ k ∧ k ≤ 8 := by
            have hsum_abs : |∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0)| ≤
                (R.card : ℤ) := by
              calc |∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0)|
                  ≤ ∑ x : {x : Fin n // x ∈ R}, |aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _x : {x : Fin n // x ∈ R}, (1 : ℤ) := by
                    apply Finset.sum_le_sum; intro x _
                    rcases haZ_R x.1 x.2 with ha | ha | ha <;> split_ifs <;> simp [ha]
                _ = (R.card : ℤ) := by simp
            have hR_le : R.card ≤ 7 := by rw [Finset.card_erase_of_mem hjS]; omega
            have h2 : (0 : ℤ) ≤ (if bS ⟨j, hjS⟩ = 1 then 2 else 0) ∧ (if bS ⟨j, hjS⟩ = 1 then 2 else 0) ≤ 2 := by
              split_ifs <;> omega
            have habs := abs_le.mp hsum_abs
            -- Note if ∑ = 7, impossible since s ≤ 8 -> R.card ≤ 7 and aZ has at most 6 +1s? Actually wait:
            -- If R.card = 7, w2 has 4 +1 and 4 -1, w2·v = 0 -> if all 7 are +1, w2·v = 2*w_j + (P - Q) = 2*w_j ± 1 ≠ 0!
            -- Even simpler: k ≤ 8 because if k = 9 then aZ = 1 on all 7 coords of R, so npp = P, nmp = Q, npm = nmm = 0,
            -- contradicting 2*w_j + npp - nmp = 0 since |npp - nmp| ≤ 1!
            have hle_pos : (∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0)) ≤
                (npp : ℤ) + (nmp : ℤ) := by
              calc (∑ x : {x : Fin n // x ∈ R}, aZ x.1 * (if bS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ = 1 then 1 else 0))
                  ≤ ∑ x : {x : Fin n // x ∈ R}, (if aZ x.1 = 1 then (1 : ℤ) else 0) := by
                    apply Finset.sum_le_sum; intro x _
                    rcases haZ_R x.1 x.2 with ha | ha | ha <;> split_ifs <;> simp [ha]
                _ = ((R.filter (fun x => aZ x = 1)).card : ℤ) := by
                    rw [show (∑ x : {x : Fin n // x ∈ R}, (if aZ x.1 = 1 then (1 : ℤ) else 0)) =
                        ∑ x ∈ R, (if aZ x = 1 then (1 : ℤ) else 0) from Finset.sum_attach R (fun x => if aZ x = 1 then (1 : ℤ) else 0)]
                    simp [Finset.sum_boole]
                _ = (npp : ℤ) + (nmp : ℤ) := by
                    have hdisj : Disjoint (R.filter (fun x => wZ x = 1 ∧ aZ x = 1)) (R.filter (fun x => wZ x = -1 ∧ aZ x = 1)) := by
                      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
                    have hu : R.filter (fun x => aZ x = 1) =
                        R.filter (fun x => wZ x = 1 ∧ aZ x = 1) ∪ R.filter (fun x => wZ x = -1 ∧ aZ x = 1) := by
                      ext x; simp only [Finset.mem_union, Finset.mem_filter]
                      constructor
                      · rintro ⟨hx, ha⟩; rcases hwZ_R x hx with hw | hw
                        · exact Or.inl ⟨hx, hw, ha⟩
                        · exact Or.inr ⟨hx, hw, ha⟩
                      · rintro (⟨hx, _, ha⟩ | ⟨hx, _, ha⟩) <;> exact ⟨hx, ha⟩
                    rw [hu, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
            have hle6 : (npp : ℤ) + (nmp : ℤ) ≤ 6 := by
              cases h : wjPos <;> simp [h] at hP_card hQ_card horth_int <;> omega
            dsimp only [k]; omega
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
      have hlen : e.row.length = 17 := by rw [he_row]; simp [sdRowCompute]
      trans (∑ kp ∈ Finset.range 17, e.row.getD kp 0)
      · rw [← hlen]; clear hlen he_row he_bounds
        induction e.row with
        | nil => simp
        | cons x xs ih =>
          simp only [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
            List.getD_cons_succ, ih, add_comm]
      · apply Finset.sum_congr rfl; intro kp hkp
        have hlt := Finset.mem_range.mp hkp
        unfold rowAt; rw [if_pos (by omega)]
        congr 1; omega
    rw [hrow_sum]; apply Finset.sum_congr rfl; intro kp _
    exact hcS2_eq ((kp : ℤ) - 8)
  -- Combine Fubini + sd_fubini_bound_from_row!
  have hqu_le : (negSupp wu).card ≤ (vecSupp wu).card := by
    apply Finset.card_le_card; intro x hx
    rw [negSupp, Finset.mem_filter] at hx; rw [mem_vecSupp, hx.2]; norm_num
  have hbd := sd_fubini_bound_from_row e.row he_bounds c_a c_u hca hcu cS2 hcS2_eq hcS2_nonint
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

end AguilarBinaryControllability
