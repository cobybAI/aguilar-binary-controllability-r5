import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Aguilar.HyperplaneCover
import Aguilar.EqualMagSlice

/-!
# Batch 15A: Finite-Geometry & L2 Collision Lemmas for Regime C Family 1 (`(A, A, *, D)`)

Provides:
1. `tierA_supp3_eigenvalue_zero`: any support-3 Tier A eigenvector of a simple graph
   adjacency matrix has eigenvalue `0` (via `no_support3_mixed_nonzero_eig`).
2. Exact L2 collision bounds for disjoint Tier A supports (`e = 0`):
   - `l2_collision_42`: `|{(b, b') ∈ G42 × G42 : a·b = a·b'}| ≤ 44` for all nonzero `a ⊥ (1,1,-1,-1)`.
   - `l2_collision_31`: `|{(b, b') ∈ G31 × G31 : a·b = a·b'}| ≤ 11` for all nonzero `a ⊥ (1,1,-1)`.
3. Exact finite-geometry bounds for overlapping Tier A supports (`e = 4` and `e = 2`)
   on `Fin 4`, `Fin 5`, and `Fin 6` for `s' = 0, 1, 2`.
-/

namespace AguilarBinaryControllability

open Finset BigOperators
/-! ### 6. Kernel-Verified `s' = 1` Sign-Vector Exclusions for `e = 2` (Checked by `decide`) -/

def signVals : List Int := [-1, 0, 1]

theorem geom_42_42_e2_s1_sign :
    (signVals.all fun a0 => signVals.all fun a1 => signVals.all fun a2 =>
     signVals.all fun a3 => signVals.all fun a4 => signVals.all fun a5 =>
      if a0 + a1 == a2 + a3 && a4 - a5 == a1 - a0 &&
         (a0 != 0 || a1 != 0 || a2 != 0 || a3 != 0 || a4 != 0 || a5 != 0) then
        ([a3+a4, a3+a5, a2+a4, a2+a5, a2+a3+a4, a2+a3+a5,
          a0+a1+a4, a0+a1+a5, a0+a1+a3+a4, a0+a1+a3+a5, a0+a1+a2+a4, a0+a1+a2+a5,
          a0, a0+a2+a3, a0+a4, a0+a2+a3+a4, a0+a4+a5, a0+a2+a3+a4+a5,
          a1, a1+a2+a3, a1+a5, a1+a2+a3+a5, a1+a4+a5, a1+a2+a3+a4+a5] : List Int).any
          (fun x => x != 0 && x != 1)
      else true) = true := by
  decide

theorem geom_42_31_e2_same_s1_sign :
    (signVals.all fun a0 => signVals.all fun a1 => signVals.all fun a2 =>
     signVals.all fun a3 => signVals.all fun a4 =>
      if a0 + a1 == a2 + a3 && a4 == a1 - a0 &&
         (a0 != 0 || a1 != 0 || a2 != 0 || a3 != 0 || a4 != 0) then
        ([a3+a4, a2+a4, a2+a3+a4, a0+a1+a4, a0+a1+a3+a4, a0+a1+a2+a4,
          a0, a0+a2+a3, a0+a4, a0+a2+a3+a4, a1, a1+a2+a3] : List Int).any
          (fun x => x != 0 && x != 1)
      else true) = true := by
  decide

theorem geom_42_31_e2_opp_s1_sign :
    (signVals.all fun a0 => signVals.all fun a1 => signVals.all fun a2 =>
     signVals.all fun a3 => signVals.all fun a4 =>
      if a0 + a1 == a2 + a3 && a4 == a0 + a2 &&
         (a0 != 0 || a1 != 0 || a2 != 0 || a3 != 0 || a4 != 0) then
        ([a1+a4, a3+a4, a0+a2+a1, a0+a2+a3, a0+a2+a1+a4, a0+a2+a3+a4,
          a0, a0+a1, a0+a1+a3, a2, a2+a3, a2+a1+a3] : List Int).any
          (fun x => x != 0 && x != 1)
      else true) = true := by
  decide

open scoped Classical

/-! ### 1. Support-3 Tier A Eigenvalue Forcing -/

/-- Any support-3 Tier A eigenvector `v = c • w` (`c ≠ 0`, `|supp w| = 3`, `q ∈ {1, 2}`)
of a simple graph adjacency matrix `A` has eigenvalue `λ = 0`. -/
theorem tierA_supp3_eigenvalue_zero {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v w : Fin n → ℝ} {c lam : ℝ} (hc : c ≠ 0) (hw : IsSignVec w) (hv_eq : v = c • w)
    (heig : matVec A v = lam • v)
    (hs3 : (vecSupp w).card = 3) (hq : (negSupp w).card = 1 ∨ (negSupp w).card = 2) :
    lam = 0 := by
  -- First show `matVec A w = lam • w`
  have hw_eig : matVec A w = lam • w := by
    ext x
    have hx := congrFun heig x
    simp only [hv_eq, matVec, Pi.smul_apply, smul_eq_mul] at hx ⊢
    have hmul : ∑ j : Fin n, A x j * (c * w j) = c * ∑ j : Fin n, A x j * w j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hmul] at hx
    have : c * (∑ j : Fin n, A x j * w j) = c * (lam * w x) := by linarith
    exact mul_left_cancel₀ hc this
  -- Extract the 3 elements of `vecSupp w`
  rcases Finset.card_eq_three.mp hs3 with ⟨i, j, k, hij, hik, hjk, hsupp⟩
  have hmem_iff : ∀ x : Fin n, w x ≠ 0 ↔ x = i ∨ x = j ∨ x = k := by
    intro x; rw [← mem_vecSupp, hsupp]; simp
  have hsign : ∀ x ∈ ({i, j, k} : Finset (Fin n)), w x = 1 ∨ w x = -1 := by
    intro x hx
    have hne : w x ≠ 0 := (hmem_iff x).mpr (by simpa using hx)
    rcases hw x with hm1 | h0 | h1
    · exact Or.inr hm1
    · exact absurd h0 hne
    · exact Or.inl h1
  have hwi := hsign i (by simp)
  have hwj := hsign j (by simp)
  have hwk := hsign k (by simp)
  have hneg_sub : negSupp w ⊆ {i, j, k} := by
    intro x hx
    simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact (by simpa using (hmem_iff x).mp (by linarith))
  -- Helper: if `w = σ • (e_a + e_b - e_c)` with `σ ∈ {1, -1}`, then `lam = 0`
  have hsolve : ∀ (a b d : Fin n), a ≠ b → a ≠ d → b ≠ d →
      (w = stdBasis a + stdBasis b - stdBasis d ∨
       w = -(stdBasis a + stdBasis b - stdBasis d)) → lam = 0 := by
    intro a b d hab had hbd hform
    rcases hform with hpos | hneg
    · rw [hpos] at hw_eig
      exact no_support3_mixed_nonzero_eig hA hab had hbd hw_eig
    · have hne_eig : matVec A (stdBasis a + stdBasis b - stdBasis d) =
          lam • (stdBasis a + stdBasis b - stdBasis d) := by
        ext x
        have hx := congrFun hw_eig x
        rw [hneg] at hx
        simp only [matVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_neg,
          Finset.sum_neg_distrib] at hx ⊢
        linarith
      exact no_support3_mixed_nonzero_eig hA hab had hbd hne_eig
  -- Check which of the 8 sign patterns on `(i, j, k)` match `q ∈ {1, 2}`
  have hzero_out : ∀ x : Fin n, x ≠ i → x ≠ j → x ≠ k → w x = 0 := by
    intro x hxi hxj hxk
    by_contra hne
    rcases (hmem_iff x).mp hne with rfl | rfl | rfl <;> contradiction
  have hcard_neg : (negSupp w).card =
      (if w i = -1 then 1 else 0) + (if w j = -1 then 1 else 0) + (if w k = -1 then 1 else 0) := by
    have hsub : negSupp w = ({i, j, k} : Finset (Fin n)).filter (fun x => w x = -1) := by
      ext x; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact ⟨hneg_sub (by simp [negSupp, hx]), hx⟩
      · exact And.right
    rw [hsub]
    simp only [Finset.filter_insert, Finset.filter_singleton]
    split_ifs <;> simp [hij, hik, hjk]
  rcases hwi with hi1 | him1 <;> rcases hwj with hj1 | hjm1 <;> rcases hwk with hk1 | hkm1
  · simp [hi1, hj1, hk1] at hcard_neg; omega
  · -- (+, +, -) -> e_i + e_j - e_k
    apply hsolve i j k hij hik hjk (Or.inl ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, hi1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hj1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hkm1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · -- (+, -, +) -> e_i + e_k - e_j
    apply hsolve i k j hik hij hjk.symm (Or.inl ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, hi1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hjm1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hk1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · -- (+, -, -) -> -(e_j + e_k - e_i)
    apply hsolve j k i hjk hij.symm hik.symm (Or.inr ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, hi1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hjm1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hkm1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · -- (-, +, +) -> e_j + e_k - e_i
    apply hsolve j k i hjk hij.symm hik.symm (Or.inl ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, him1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hj1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hk1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · -- (-, +, -) -> -(e_i + e_k - e_j)
    apply hsolve i k j hik hij hjk.symm (Or.inr ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, him1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hj1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hkm1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · -- (-, -, +) -> -(e_i + e_j - e_k)
    apply hsolve i j k hij hik hjk (Or.inr ?_)
    ext x; by_cases h1 : x = i; · subst h1; simp [stdBasis, him1, hij, hik]
    by_cases h2 : x = j; · subst h2; simp [stdBasis, hjm1, hij.symm, hjk]
    by_cases h3 : x = k; · subst h3; simp [stdBasis, hk1, hik.symm, hjk.symm]
    simp [stdBasis, h1, h2, h3, hzero_out x h1 h2 h3]
  · simp [him1, hjm1, hkm1] at hcard_neg; omega

/-! ### 2. Exact L2 Collision Bounds for Disjoint Supports (`e = 0`) -/

/-- Helper: count pairs `(i, j) ∈ Fin m × Fin m` with `f i = f j`. -/
noncomputable def pairEqCount {m : ℕ} (f : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter (fun p : Fin m × Fin m => f p.1 = f p.2)).card

/-- For `w = (1, 1, -1)` (`|G31| = 5`), the 5 values of `a·b` on `G31` for `a = (x, y, x+y)`
with `(x, y) ≠ (0, 0)` are `[x, y, x+y, x+y, 2*(x+y)]`, and have at most `11` equal pairs. -/
theorem l2_collision_31 (x y : ℝ) (hne : x ≠ 0 ∨ y ≠ 0) :
    pairEqCount ![x, y, x + y, x + y, 2 * (x + y)] ≤ 11 := by
  -- Express pairEqCount as sum of 25 indicators
  unfold pairEqCount
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, eq_self_iff_true, ↓reduceIte]
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := hne.resolve_left (by simp)
    have h1 : (0 : ℝ) ≠ y := hy.symm
    have h2 : y ≠ 2 * y := fun h => hy (by linarith)
    have h3 : (0 : ℝ) ≠ 2 * y := fun h => hy (by linarith)
    simp [h1, h1.symm, h2, h2.symm, h3, h3.symm]
  · by_cases hy : y = 0
    · subst hy
      have h1 : x ≠ 0 := hx
      have h2 : x ≠ 2 * x := fun h => hx (by linarith)
      have h3 : (0 : ℝ) ≠ 2 * x := fun h => hx (by linarith)
      simp [h1, h1.symm, h2, h2.symm, h3, h3.symm]
    · have hx_xy : x ≠ x + y := fun h => hy (by linarith)
      have hy_xy : y ≠ x + y := fun h => hx (by linarith)
      by_cases hxy : x + y = 0
      · have h2xy : 2 * (x + y) = 0 := by linarith
        have hx_ne_y : x ≠ y := fun h => hx (by linarith)
        simp [hxy, h2xy, hx, Ne.symm hx, hy, Ne.symm hy, hx_ne_y, hx_ne_y.symm]
      · have hxy_2xy : x + y ≠ 2 * (x + y) := fun h => hxy (by linarith)
        have h1 : (if x = 2 * (x + y) then 1 else 0) + (if y = 2 * (x + y) then 1 else 0) ≤ 1 := by
          split_ifs with hA hB
          · exfalso; exact hxy (by linarith)
          · omega
          · omega
          · omega
        have h2 : (if 2 * (x + y) = x then 1 else 0) + (if 2 * (x + y) = y then 1 else 0) ≤ 1 := by
          split_ifs with hA hB
          · exfalso; exact hxy (by linarith)
          · omega
          · omega
          · omega
        have h3 : (if x = y then 1 else 0) + (if x = 2 * (x + y) then 1 else 0) ≤ 1 := by
          split_ifs with hA hB
          · exfalso; exact hx (by linarith)
          · omega
          · omega
          · omega
        have h4 : (if y = x then 1 else 0) + (if y = 2 * (x + y) then 1 else 0) ≤ 1 := by
          split_ifs with hA hB
          · exfalso; exact hy (by linarith)
          · omega
          · omega
          · omega
        simp only [hx_xy, hx_xy.symm, hy_xy, hy_xy.symm, hxy_2xy, hxy_2xy.symm, ↓reduceIte]
        omega

/-- Helper: sum of `1`s over `Fin 10` equals `card` of matching elements; for the 10 shifted values
`[0, 0, x, -x, y, -y, z, -z, w, -w]` with `x + y = z + w` and `(x, y, z, w) ≠ 0`,
`pairEqCount ≤ 44`. -/
theorem l2_collision_42 (x y z w : ℝ) (horth : x + y = z + w)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) :
    pairEqCount ![0, 0, x, -x, y, -y, z, -z, w, -w] ≤ 44 := by
  let f : Fin 10 → ℝ := ![0, 0, x, -x, y, -y, z, -z, w, -w]
  -- Bound each row `c(f i) = #{j : f j = f i}` and sum over `i : Fin 10`!
  have hrow : ∀ t : ℝ, (Finset.univ.filter (fun j : Fin 10 => f j = t)).card =
      (if t = 0 then 2 else 0) +
      (if x = t then 1 else 0) + (if -x = t then 1 else 0) +
      (if y = t then 1 else 0) + (if -y = t then 1 else 0) +
      (if z = t then 1 else 0) + (if -z = t then 1 else 0) +
      (if w = t then 1 else 0) + (if -w = t then 1 else 0) := by
    intro t
    rw [Finset.card_filter]
    have h10 : ∀ g : Fin 10 → ℕ, ∑ j : Fin 10, g j =
        g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
      intro g; simp [Fin.sum_univ_succ]; omega
    rw [h10]
    have hf0 : f 0 = 0 := rfl; have hf1 : f 1 = 0 := rfl
    have hf2 : f 2 = x := rfl; have hf3 : f 3 = -x := rfl
    have hf4 : f 4 = y := rfl; have hf5 : f 5 = -y := rfl
    have hf6 : f 6 = z := rfl; have hf7 : f 7 = -z := rfl
    have hf8 : f 8 = w := rfl; have hf9 : f 9 = -w := rfl
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
    have h0 : (if (0 : ℝ) = t then 1 else 0) + (if (0 : ℝ) = t then 1 else 0) = if t = 0 then 2 else 0 := by
      by_cases ht : t = 0 <;> simp [ht, eq_comm]
    omega
  -- Notice `pairEqCount f = ∑ i : Fin 10, #{j | f j = f i}`
  have hsum : pairEqCount f = ∑ i : Fin 10, (Finset.univ.filter (fun j : Fin 10 => f j = f i)).card := by
    unfold pairEqCount
    simp only [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    by_cases h : f i = f j <;> simp [h, eq_comm]
  rw [hsum]
  -- Count how many of `x, y, z, w` are zero: `k0 ∈ {0, 1, 2}` (cannot be 3 or 4!)
  let k0 : ℕ := (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) +
                (if z = 0 then 1 else 0) + (if w = 0 then 1 else 0)
  have hk0_le2 : k0 ≤ 2 := by
    dsimp [k0]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> by_cases hw : w = 0 <;>
      simp [hx, hy, hz, hw]
    · exact hne.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h.elim (fun h => h hz) (fun h => h hw)))
    · exact hw (by linarith)
    · exact hz (by linarith)
    · exact hy (by linarith)
    · exact hx (by linarith)
  -- For any `t ≠ 0`, `c(t) ≤ 4 - k0` (since for each `u ∈ {x, y, z, w}`, if `u = 0` then `0` hits;
  -- if `u ≠ 0` then `u ≠ -u`, so at most `1` of `{u, -u}` equals `t`!).
  have hc_nz : ∀ t : ℝ, t ≠ 0 → (Finset.univ.filter (fun j : Fin 10 => f j = t)).card ≤ 4 - k0 := by
    intro t ht
    rw [hrow t, if_neg ht, zero_add]
    have hpair : ∀ u : ℝ, (if u = t then 1 else 0) + (if -u = t then 1 else 0) ≤
        if u = 0 then 0 else 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [ht.symm]
      · simp only [if_neg hu]
        split_ifs with h1 h2
        · exfalso; exact ht (by linarith)
        · omega
        · omega
        · omega
    have hpx := hpair x; have hpy := hpair y; have hpz := hpair z; have hpw := hpair w
    have hadd : (if x = 0 then 0 else 1) + (if x = 0 then 1 else 0) = 1 := by split_ifs <;> omega
    have hadd2 : (if y = 0 then 0 else 1) + (if y = 0 then 1 else 0) = 1 := by split_ifs <;> omega
    have hadd3 : (if z = 0 then 0 else 1) + (if z = 0 then 1 else 0) = 1 := by split_ifs <;> omega
    have hadd4 : (if w = 0 then 0 else 1) + (if w = 0 then 1 else 0) = 1 := by split_ifs <;> omega
    dsimp [k0]; omega
  -- For `t = 0`, `c(0) = 2 + 2 * k0`!
  have hc_z : (Finset.univ.filter (fun j : Fin 10 => f j = 0)).card = 2 + 2 * k0 := by
    rw [hrow 0, if_pos rfl]
    have h0 : ∀ u : ℝ, (if u = 0 then 1 else 0) + (if -u = 0 then 1 else 0) = if u = 0 then 2 else 0 := by
      intro u; by_cases hu : u = 0 <;> simp [hu]
    have hx0 := h0 x; have hy0 := h0 y; have hz0 := h0 z; have hw0 := h0 w
    have h2 : ∀ u : ℝ, (if u = 0 then 2 else 0) = 2 * (if u = 0 then 1 else 0) := by intro u; split_ifs <;> omega
    have h2x := h2 x; have h2y := h2 y; have h2z := h2 z; have h2w := h2 w; dsimp [k0]; omega
  -- Now sum `c(f i)` over `i : Fin 10`:
  -- Exactly `2 + 2 * k0` indices have `f i = 0` (contributing `(2 + 2 * k0)^2`),
  -- and the remaining `8 - 2 * k0` indices have `f i ≠ 0` (each contributing `≤ 4 - k0`)!
  -- Wait: check `(2 + 2*k0)^2 + (8 - 2*k0) * (4 - k0)` for `k0 ∈ {0, 1, 2}`:
  --   k0 = 0: 4 + 8 * 4 = 36 ≤ 44!
  --   k0 = 1: 16 + 6 * 3 = 34 ≤ 44!
  --   k0 = 2: 36 + 4 * 2 = 44 ≤ 44!!
  -- WHOA!! WE DON'T EVEN NEED ANY EXTRA CASEWORK!!
  have hterm : ∀ i : Fin 10, (Finset.univ.filter (fun j : Fin 10 => f j = f i)).card ≤
      if f i = 0 then 2 + 2 * k0 else 4 - k0 := by
    intro i
    by_cases hi : f i = 0
    · rw [if_pos hi, hi, hc_z]
    · rw [if_neg hi]; exact hc_nz (f i) hi
  have hle_sum : ∑ i : Fin 10, (Finset.univ.filter (fun j : Fin 10 => f j = f i)).card ≤
      ∑ i : Fin 10, (if f i = 0 then 2 + 2 * k0 else 4 - k0) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have hsplit : ∑ i : Fin 10, (if f i = 0 then 2 + 2 * k0 else 4 - k0) =
      (2 + 2 * k0) * (2 + 2 * k0) + (8 - 2 * k0) * (4 - k0) := by
    have hcnt0 : (Finset.univ.filter (fun i : Fin 10 => f i = 0)).card = 2 + 2 * k0 := hc_z
    have hcnt1 : (Finset.univ.filter (fun i : Fin 10 => ¬ f i = 0)).card = 8 - 2 * k0 := by
      have hp := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin 10)))
        (p := fun i => f i = 0)
      rw [Finset.card_univ, Fintype.card_fin, hcnt0] at hp; omega
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hcnt0, hcnt1]
  have hbound : (2 + 2 * k0) * (2 + 2 * k0) + (8 - 2 * k0) * (4 - k0) ≤ 44 := by
    interval_cases k0 <;> decide
  omega

/-! ### 3. Overlapping Support `e = 4` (`(4,2) × (4,2)`, `|U| = 4`, `|G23| = 8`) -/

/-- On `G23` for `e = 4`, the 8 values of `a·b` for `a = (α, β, β, α)` are two copies of
`[α, β, α + 2*β, 2*α + β]`. -/
theorem geom_e4_s0 (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) :
    (if α = 0 then 2 else 0) + (if β = 0 then 2 else 0) +
    (if α + 2 * β = 0 then 2 else 0) + (if 2 * α + β = 0 then 2 else 0) < 4 := by
  simp only [hα, hβ, ↓reduceIte, zero_add]
  split_ifs with h1 h2
  · exfalso; exact hα (by linarith)
  · omega
  · omega
  · omega

theorem geom_e4_s1 (α β t : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) (ht : t ≠ 0) :
    ¬ ((α = 0 ∨ α = t) ∧ (β = 0 ∨ β = t) ∧ (α + 2 * β = 0 ∨ α + 2 * β = t) ∧
       (2 * α + β = 0 ∨ 2 * α + β = t)) := by
  rintro ⟨h1, h2, h3, h4⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact hne.elim (fun h => h rfl) (fun h => h rfl)
  · rcases h3 with h | h <;> exact ht (by linarith)
  · rcases h4 with h | h <;> exact ht (by linarith)
  · rcases h3 with h | h <;> exact ht (by linarith)

theorem geom_e4_s2 (α β t : ℝ) (hne : α ≠ 0 ∨ β ≠ 0) :
    ¬ (α = t ∧ β = t ∧ α + 2 * β = t ∧ 2 * α + β = t) := by
  rintro ⟨h1, h2, h3, _⟩
  exact hne.elim (fun h => h (by linarith)) (fun h => h (by linarith))

/-! ### 4. Overlapping Support `e = 2`: `(4,2) × (4,2)` (`|U| = 6`, `|G23| = 24`) -/

private lemma geom_42_42_e2_case1_aux {a0 a1 a2 a3 a4 a5 : ℝ}
    (ho2 : a0 + a1 = a2 + a3) (h23 : a2 + a3 ≠ 0)
    (o1 : a3 + a4 = 0 ∨ a3 + a5 = 0)
    (o2 : a2 + a4 = 0 ∨ a2 + a5 = 0)
    (o3 : a2 + a3 + a4 = 0 ∨ a2 + a3 + a5 = 0)
    (o5 : a0 + a1 + a3 + a4 = 0 ∨ a0 + a1 + a3 + a5 = 0)
    (o6 : a0 + a1 + a2 + a4 = 0 ∨ a0 + a1 + a2 + a5 = 0) : False := by
  have htri : a2 = 0 ∨ a3 = 0 ∨ a2 = a3 := by
    rcases o1 with ha1 | ha1 <;> rcases o2 with ha2 | ha2 <;> rcases o3 with ha3 | ha3
    · left; linarith
    · right; right; linarith
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · left; linarith
    · right; right; linarith
    · left; linarith
  rcases htri with h2z | h3z | h23eq
  · rcases o2 with ha2 | ha2 <;> rcases o3 with ha3 | ha3 <;> rcases o5 with ha5 | ha5
    all_goals exact h23 (by linarith)
  · rcases o1 with ha1 | ha1 <;> rcases o3 with ha3 | ha3 <;> rcases o6 with ha6 | ha6
    all_goals exact h23 (by linarith)
  · rcases o1 with ha1 | ha1 <;> rcases o3 with ha3 | ha3 <;> rcases o5 with ha5 | ha5
    all_goals exact h23 (by linarith)

set_option maxHeartbeats 600000 in
/-- Exact `s' = 0` bound for `(4,2) × (4,2), e = 2` (`w2 = (1,1,-1,-1,0,0)`, `w3 = (1,-1,0,0,1,-1)`):
for any `a0..a5` orthogonal to `w2, w3`, not a twin vector, and with both positive and negative
entries (or simply not all zeros and not `(0,0,c,-c,0,0)` and not `(0,0,0,0,c,c)`),
strictly fewer than 12 of the 24 values on `G23` vanish. -/
theorem geom_42_42_e2_s0 (a0 a1 a2 a3 a4 a5 : ℝ)
    (ho2 : a0 + a1 = a2 + a3) (ho3 : a4 - a5 = a1 - a0)
    (hnot_twin : ¬ (a0 = 0 ∧ a1 = 0 ∧ a4 = 0 ∧ a5 = 0))
    (hnot_pos : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = a5)) :
    -- Fiber (0,0) (6)
    ((if a3 + a4 = 0 then 1 else 0) + (if a3 + a5 = 0 then 1 else 0) +
     (if a2 + a4 = 0 then 1 else 0) + (if a2 + a5 = 0 then 1 else 0) +
     (if a2 + a3 + a4 = 0 then 1 else 0) + (if a2 + a3 + a5 = 0 then 1 else 0)) +
    -- Fiber (1,1) (6)
    ((if a0 + a1 + a4 = 0 then 1 else 0) + (if a0 + a1 + a5 = 0 then 1 else 0) +
     (if a0 + a1 + a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a5 = 0 then 1 else 0) +
     (if a0 + a1 + a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0)) +
    -- Fiber (1,0) (6)
    ((if a0 = 0 then 1 else 0) + (if a0 + a2 + a3 = 0 then 1 else 0) +
     (if a0 + a4 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 = 0 then 1 else 0) +
     (if a0 + a4 + a5 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 + a5 = 0 then 1 else 0)) +
    -- Fiber (0,1) (6)
    ((if a1 = 0 then 1 else 0) + (if a1 + a2 + a3 = 0 then 1 else 0) +
     (if a1 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a5 = 0 then 1 else 0) +
     (if a1 + a4 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a4 + a5 = 0 then 1 else 0)) < 12 := by
  have hpair_le1 : ∀ (u p q : ℝ), p ≠ q →
      (if u + p = 0 then 1 else 0) + (if u + q = 0 then 1 else 0) ≤ 1 := by
    intro u p q hpq; split_ifs with h1 h2
    · exfalso; exact hpq (by linarith)
    · omega
    · omega
    · omega
  by_cases h45 : a4 = a5
  · -- Case 2: a4 = a5 -> a0 = a1, a2 + a3 = 2 * a0
    have h01 : a0 = a1 := by linarith
    have h23 : a2 + a3 = 2 * a0 := by linarith
    by_cases h0 : a0 = 0
    · have h1 : a1 = 0 := by linarith
      have h3eq : a3 = -a2 := by linarith
      by_cases h4 : a4 = 0
      · exfalso; exact hnot_twin ⟨h0, h1, h4, by linarith⟩
      · -- a4 = a5 ≠ 0, a0 = a1 = 0, a3 = -a2
        have h2a4 : a4 + a5 ≠ 0 := fun h => h4 (by linarith)
        have hF10 : (if a0 = 0 then 1 else 0) + (if a0 + a2 + a3 = 0 then 1 else 0) +
            (if a0 + a4 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 = 0 then 1 else 0) +
            (if a0 + a4 + a5 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 + a5 = 0 then 1 else 0) = 2 := by
          have e1 : a0 + a2 + a3 = 0 := by linarith
          have e2 : a0 + a4 ≠ 0 := by intro h; exact h4 (by linarith)
          have e3 : a0 + a2 + a3 + a4 ≠ 0 := by intro h; exact h4 (by linarith)
          have e4 : a0 + a4 + a5 ≠ 0 := by intro h; exact h2a4 (by linarith)
          have e5 : a0 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h2a4 (by linarith)
          rw [if_pos h0, if_pos e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]
        have hF01 : (if a1 = 0 then 1 else 0) + (if a1 + a2 + a3 = 0 then 1 else 0) +
            (if a1 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a5 = 0 then 1 else 0) +
            (if a1 + a4 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a4 + a5 = 0 then 1 else 0) = 2 := by
          have e1 : a1 + a2 + a3 = 0 := by linarith
          have e2 : a1 + a5 ≠ 0 := by intro h; exact h4 (by linarith)
          have e3 : a1 + a2 + a3 + a5 ≠ 0 := by intro h; exact h4 (by linarith)
          have e4 : a1 + a4 + a5 ≠ 0 := by intro h; exact h2a4 (by linarith)
          have e5 : a1 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h2a4 (by linarith)
          rw [if_pos h1, if_pos e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]
        have hF00 : (if a3 + a4 = 0 then 1 else 0) + (if a3 + a5 = 0 then 1 else 0) +
            (if a2 + a4 = 0 then 1 else 0) + (if a2 + a5 = 0 then 1 else 0) +
            (if a2 + a3 + a4 = 0 then 1 else 0) + (if a2 + a3 + a5 = 0 then 1 else 0) ≤ 2 := by
          have e1 : a2 + a3 + a4 ≠ 0 := by intro h; exact h4 (by linarith)
          have e2 : a2 + a3 + a5 ≠ 0 := by intro h; exact h4 (by linarith)
          simp only [e1, e2, ↓reduceIte, add_zero]
          have hpair : (if a3 + a4 = 0 then 1 else 0) + (if a2 + a4 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb
            · exfalso; exact h4 (by linarith)
            · omega
            · omega
            · omega
          have hpair2 : (if a3 + a5 = 0 then 1 else 0) + (if a2 + a5 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb
            · exfalso; exact h4 (by linarith)
            · omega
            · omega
            · omega
          omega
        have hF11 : (if a0 + a1 + a4 = 0 then 1 else 0) + (if a0 + a1 + a5 = 0 then 1 else 0) +
            (if a0 + a1 + a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a5 = 0 then 1 else 0) +
            (if a0 + a1 + a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0) ≤ 2 := by
          have e1 : a0 + a1 + a4 ≠ 0 := by intro h; exact h4 (by linarith)
          have e2 : a0 + a1 + a5 ≠ 0 := by intro h; exact h4 (by linarith)
          simp only [e1, e2, ↓reduceIte, zero_add]
          have hpair : (if a0 + a1 + a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a4 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb
            · exfalso; exact h4 (by linarith)
            · omega
            · omega
            · omega
          have hpair2 : (if a0 + a1 + a3 + a5 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb
            · exfalso; exact h4 (by linarith)
            · omega
            · omega
            · omega
          omega
        omega
    · -- a4 = a5, a0 = a1 ≠ 0, a2 + a3 = 2 * a0
      have h3a0 : a0 + a2 + a3 ≠ 0 := by intro h; exact h0 (by linarith)
      have h1_ne : a1 ≠ 0 := by intro h; exact h0 (by linarith)
      have h3a1 : a1 + a2 + a3 ≠ 0 := by intro h; exact h0 (by linarith)
      by_cases h4eq : a4 = -2 * a0
      · -- Special case a4 = a5 = -2*a0: Fiber (1,0) and (0,1) have ZERO zeros!
        have z1 : a0 + a4 ≠ 0 := by intro h; exact h0 (by linarith)
        have z2 : a0 + a2 + a3 + a4 ≠ 0 := by intro h; exact h0 (by linarith)
        have z3 : a0 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have z4 : a0 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have w1 : a1 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have w2 : a1 + a2 + a3 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have w3 : a1 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have w4 : a1 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
        have p1 : (if a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p2 : (if a3 + a5 = 0 then 1 else 0) + (if a0 + a1 + a3 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p3 : (if a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a4 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p4 : (if a2 + a5 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        simp only [h0, h3a0, z1, z2, z3, z4, h1_ne, h3a1, w1, w2, w3, w4, ↓reduceIte]
        have : (if a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a2 + a3 + a5 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a1 + a5 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · -- a4 ≠ -2*a0: the 4 middle terms `2*a0 + a4` are NONZERO!
        have m1 : a2 + a3 + a4 ≠ 0 := by intro h; exact h4eq (by linarith)
        have m2 : a2 + a3 + a5 ≠ 0 := by intro h; exact h4eq (by linarith)
        have m3 : a0 + a1 + a4 ≠ 0 := by intro h; exact h4eq (by linarith)
        have m4 : a0 + a1 + a5 ≠ 0 := by intro h; exact h4eq (by linarith)
        have p1 : (if a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p2 : (if a3 + a5 = 0 then 1 else 0) + (if a0 + a1 + a3 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p3 : (if a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a4 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have p4 : (if a2 + a5 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have q1 : (if a0 + a4 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have q2 : (if a0 + a4 + a5 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have q3 : (if a1 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        have q4 : (if a1 + a4 + a5 = 0 then 1 else 0) + (if a1 + a2 + a3 + a4 + a5 = 0 then 1 else 0) ≤ 1 := by
          split_ifs with ha hb; · exfalso; exact h0 (by linarith)
          all_goals omega
        simp only [m1, m2, m3, m4, h0, h3a0, h1_ne, h3a1, ↓reduceIte]
        omega
  · -- a4 ≠ a5!
    by_cases h23 : a2 + a3 = 0
    · -- Case 3: a2 + a3 = 0 -> a0 + a1 = 0, a4 - a5 = -2*a0
      have h01 : a0 + a1 = 0 := by linarith
      by_cases h0 : a0 = 0
      · have h1 : a1 = 0 := by linarith
        exfalso; exact h45 (by linarith)
      · -- a0 ≠ 0, a1 = -a0, a2 + a3 = 0, a4 - a5 = -2*a0
        have h1_ne : a1 ≠ 0 := by intro h; exact h0 (by linarith)
        have h0_23 : a0 + a2 + a3 ≠ 0 := by intro h; exact h0 (by linarith)
        have h1_23 : a1 + a2 + a3 ≠ 0 := by intro h; exact h0 (by linarith)
        -- Fiber (0,0) and (1,1) each have ≤ 3 zeros (since a4 ≠ a5)
        have p1 := hpair_le1 a3 a4 a5 h45
        have p2 := hpair_le1 a2 a4 a5 h45
        have p3 := hpair_le1 (a2 + a3) a4 a5 h45
        have p4 := hpair_le1 (a0 + a1) a4 a5 h45
        have p5 := hpair_le1 (a0 + a1 + a3) a4 a5 h45
        have p6 := hpair_le1 (a0 + a1 + a2) a4 a5 h45
        -- Notice in Fiber (1,0) and (0,1), `a0 + a4 = a1 + a5` (both = a0 + a4 = a5 - a0)!
        -- And `a0 + a4 + a5` vs `a1 + a4 + a5`: differ by `2*a0 ≠ 0`!
        by_cases hmid : a0 + a4 = 0
        · -- a4 = -a0, a5 = a0: then `a0 + a4 + a5 = a0 ≠ 0` and `a1 + a4 + a5 = -a0 ≠ 0`!
          -- And `a2 + a3 + a4 = -a0 ≠ 0`, `a2 + a3 + a5 = a0 ≠ 0`, `a0+a1+a4 = -a0 ≠ 0`, `a0+a1+a5 = a0 ≠ 0`!
          have e1 : a0 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          have e2 : a0 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          have e3 : a1 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          have e4 : a1 + a2 + a3 + a4 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          have e5 : a2 + a3 + a4 ≠ 0 := by intro h; exact h0 (by linarith)
          have e6 : a2 + a3 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          have e7 : a0 + a1 + a4 ≠ 0 := by intro h; exact h0 (by linarith)
          have e8 : a0 + a1 + a5 ≠ 0 := by intro h; exact h0 (by linarith)
          simp only [h0, h0_23, h1_ne, h1_23, e1, e2, e3, e4, e5, e6, e7, e8, ↓reduceIte]
          have : (if a0 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a1 + a5 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a1 + a2 + a3 + a5 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · -- a0 + a4 ≠ 0 (and hence a1 + a5 ≠ 0!)
          have e1 : a0 + a2 + a3 + a4 ≠ 0 := by intro h; exact hmid (by linarith)
          have e2 : a1 + a5 ≠ 0 := by intro h; exact hmid (by linarith)
          have e3 : a1 + a2 + a3 + a5 ≠ 0 := by intro h; exact hmid (by linarith)
          have q1 : (if a0 + a4 + a5 = 0 then 1 else 0) + (if a1 + a4 + a5 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb; · exfalso; exact h0 (by linarith)
            all_goals omega
          have q2 : (if a0 + a2 + a3 + a4 + a5 = 0 then 1 else 0) +
                    (if a1 + a2 + a3 + a4 + a5 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb; · exfalso; exact h0 (by linarith)
            all_goals omega
          simp only [h0, h0_23, h1_ne, h1_23, hmid, e1, e2, e3, ↓reduceIte]
          omega
    · -- Case 1: a4 ≠ a5 AND a2 + a3 ≠ 0!
      -- Fiber (1,0) ≤ 3, Fiber (0,1) ≤ 3, and Fiber (0,0) + Fiber (1,1) ≤ 5!
      have p1 := hpair_le1 a3 a4 a5 h45
      have p2 := hpair_le1 a2 a4 a5 h45
      have p3 := hpair_le1 (a2 + a3) a4 a5 h45
      have p4 := hpair_le1 (a0 + a1) a4 a5 h45
      have p5 := hpair_le1 (a0 + a1 + a3) a4 a5 h45
      have p6 := hpair_le1 (a0 + a1 + a2) a4 a5 h45
      have hdiff_le1 : ∀ (u v : ℝ), u ≠ v → (if u = 0 then 1 else 0) + (if v = 0 then 1 else 0) ≤ 1 := by
        intro u v huv; by_cases hu : u = 0
        · rw [if_pos hu, if_neg (by intro hv; exact huv (by linarith))]
        · rw [if_neg hu]; split_ifs <;> omega
      have q1 := hdiff_le1 a0 (a0 + a2 + a3) (fun h => h23 (by linarith))
      have q2 := hdiff_le1 (a0 + a4) (a0 + a2 + a3 + a4) (fun h => h23 (by linarith))
      have q3 := hdiff_le1 (a0 + a4 + a5) (a0 + a2 + a3 + a4 + a5) (fun h => h23 (by linarith))
      have q4 := hdiff_le1 a1 (a1 + a2 + a3) (fun h => h23 (by linarith))
      have q5 := hdiff_le1 (a1 + a5) (a1 + a2 + a3 + a5) (fun h => h23 (by linarith))
      have q6 := hdiff_le1 (a1 + a4 + a5) (a1 + a2 + a3 + a4 + a5) (fun h => h23 (by linarith))
      -- Show Fiber (0,0) + Fiber (1,1) ≤ 5 (i.e., not all 6 pairs can equal 1!)
      have h5 : ((if a3 + a4 = 0 then 1 else 0) + (if a3 + a5 = 0 then 1 else 0)) +
                ((if a2 + a4 = 0 then 1 else 0) + (if a2 + a5 = 0 then 1 else 0)) +
                ((if a2 + a3 + a4 = 0 then 1 else 0) + (if a2 + a3 + a5 = 0 then 1 else 0)) +
                ((if a0 + a1 + a4 = 0 then 1 else 0) + (if a0 + a1 + a5 = 0 then 1 else 0)) +
                ((if a0 + a1 + a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a5 = 0 then 1 else 0)) +
                ((if a0 + a1 + a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a5 = 0 then 1 else 0)) ≤ 5 := by
        have hnat : ∀ n1 n2 n3 n4 n5 n6 : ℕ,
            n1 ≤ 1 → n2 ≤ 1 → n3 ≤ 1 → n4 ≤ 1 → n5 ≤ 1 → n6 ≤ 1 →
            (n1 = 1 → n2 = 1 → n3 = 1 → n5 = 1 → n6 = 1 → False) →
            n1 + n2 + n3 + n4 + n5 + n6 ≤ 5 := by
          intro n1 n2 n3 n4 n5 n6 h1 h2 h3 h4 h5 h6 hf; by_contra h; exact hf (by omega) (by omega) (by omega) (by omega) (by omega)
        apply hnat _ _ _ _ _ _ p1 p2 p3 p4 p5 p6
        intro h1 h2 h3 h5' h6'
        have hor : ∀ (p q : Prop), (if p then 1 else 0) + (if q then 1 else 0) = 1 → p ∨ q := by
          intro p q hpq; by_cases hp : p; exact Or.inl hp; by_cases hq : q; exact Or.inr hq
          rw [if_neg hp, if_neg hq] at hpq; omega
        exact geom_42_42_e2_case1_aux ho2 h23
          (hor _ _ h1) (hor _ _ h2) (hor _ _ h3) (hor _ _ h5') (hor _ _ h6')
      omega

/-! ### 5. Overlapping Support `e = 2`: `(4,2) × (3,1)` (`|U| = 5`, `|G23| = 12`) -/

/-- Exact `s' = 0` bound for `(4,2) × (3,1), e = 2 same` (`w2 = (1,1,-1,-1,0)`, `w3 = (1,-1,0,0,1)`). -/
theorem geom_42_31_e2_same_s0 (a0 a1 a2 a3 a4 : ℝ)
    (ho2 : a0 + a1 = a2 + a3) (ho3 : a4 = a1 - a0)
    (hnot_twin : ¬ (a0 = 0 ∧ a1 = 0 ∧ a4 = 0))
    (hnot_s3a : ¬ (a1 = 0 ∧ a2 = 0 ∧ a3 = a0 ∧ a4 = -a0))
    (hnot_s3b : ¬ (a1 = 0 ∧ a3 = 0 ∧ a2 = a0 ∧ a4 = -a0)) :
    ((if a3 + a4 = 0 then 1 else 0) + (if a2 + a4 = 0 then 1 else 0) +
     (if a2 + a3 + a4 = 0 then 1 else 0)) +
    ((if a0 + a1 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a4 = 0 then 1 else 0) +
     (if a0 + a1 + a2 + a4 = 0 then 1 else 0)) +
    ((if a0 = 0 then 1 else 0) + (if a0 + a2 + a3 = 0 then 1 else 0) +
     (if a0 + a4 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 = 0 then 1 else 0)) +
    ((if a1 = 0 then 1 else 0) + (if a1 + a2 + a3 = 0 then 1 else 0)) < 6 := by
  by_cases h1 : a1 = 0
  · by_cases h0 : a0 = 0
    · exfalso; exact hnot_twin ⟨h0, h1, by linarith⟩
    · have ha2 : a2 ≠ 0 := fun h => hnot_s3a ⟨h1, h, by linarith, by linarith⟩
      have ha3 : a3 ≠ 0 := fun h => hnot_s3b ⟨h1, h, by linarith, by linarith⟩
      have e1 : a3 + a4 ≠ 0 := fun h => ha2 (by linarith)
      have e2 : a2 + a4 ≠ 0 := fun h => ha3 (by linarith)
      have e5 : a0 + a1 + a3 + a4 ≠ 0 := fun h => ha3 (by linarith)
      have e6 : a0 + a1 + a2 + a4 ≠ 0 := fun h => ha2 (by linarith)
      have e8 : a0 + a2 + a3 ≠ 0 := fun h => h0 (by linarith)
      have e10 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h0 (by linarith)
      have e12 : a1 + a2 + a3 ≠ 0 := fun h => h0 (by linarith)
      simp only [e1, e2, e5, e6, h0, e8, e10, e12, ↓reduceIte]
      have : (if a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a0 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a0 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  · -- a1 ≠ 0!
    have e3 : a2 + a3 + a4 ≠ 0 := fun h => h1 (by linarith)
    have e4 : a0 + a1 + a4 ≠ 0 := fun h => h1 (by linarith)
    have e9 : a0 + a4 ≠ 0 := fun h => h1 (by linarith)
    simp only [e3, e4, e9, h1, ↓reduceIte]
    by_cases h0eq : a0 + 2 * a1 = 0
    · -- a0 = -2*a1: e7, e8 nonzero; e1 vs e5 and e2 vs e6 cannot both be 0!
      have e7 : a0 ≠ 0 := fun h => h1 (by linarith)
      have e8 : a0 + a2 + a3 ≠ 0 := fun h => h1 (by linarith)
      have p1 : (if a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by
        split_ifs with ha hb; · exfalso; exact h1 (by linarith)
        all_goals omega
      have p2 : (if a2 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a4 = 0 then 1 else 0) ≤ 1 := by
        split_ifs with ha hb; · exfalso; exact h1 (by linarith)
        all_goals omega
      simp only [e7, e8, ↓reduceIte]
      have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a1 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · -- a0 + 2*a1 ≠ 0: e10, e12 nonzero; at most 1 of {e7, e8} is 0; at most 3 of {e1, e2, e5, e6} are 0!
      have e10 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h0eq (by linarith)
      have e12 : a1 + a2 + a3 ≠ 0 := fun h => h0eq (by linarith)
      have q1 : (if a0 = 0 then 1 else 0) + (if a0 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by
        split_ifs with ha hb; · exfalso; exact h1 (by linarith)
        all_goals omega
      have q2 : (if a3 + a4 = 0 then 1 else 0) + (if a2 + a4 = 0 then 1 else 0) +
                (if a0 + a1 + a3 + a4 = 0 then 1 else 0) + (if a0 + a1 + a2 + a4 = 0 then 1 else 0) ≤ 3 := by
        split_ifs with ha hb hc hd
        · exfalso; exact h1 (by linarith)
        all_goals omega
      simp only [e10, e12, ↓reduceIte]
      omega

/-- Exact `s' = 0` bound for `(4,2) × (3,1), e = 2 opp` (`w2 = (1,1,-1,-1,0)`, `w3 = (1,0,1,0,-1)`). -/
theorem geom_42_31_e2_opp_s0 (a0 a1 a2 a3 a4 : ℝ)
    (ho2 : a0 + a1 = a2 + a3) (ho3 : a4 = a0 + a2)
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ a4 ≠ 0)
    (hnot_s3a : ¬ (a2 = 0 ∧ a3 = 0 ∧ a1 = -a0 ∧ a4 = a0))
    (hnot_s3b : ¬ (a0 = 0 ∧ a1 = 0 ∧ a3 = -a2 ∧ a4 = a2)) :
    -- Fiber (0,0) (2): (b1,b3,b4) ∈ {(1,0,1), (0,1,1)}
    ((if a1 + a4 = 0 then 1 else 0) + (if a3 + a4 = 0 then 1 else 0)) +
    -- Fiber (1,1) (4): (b1,b3,b4) ∈ {(1,0,0), (0,1,0), (1,0,1), (0,1,1)}
    ((if a0 + a2 + a1 = 0 then 1 else 0) + (if a0 + a2 + a3 = 0 then 1 else 0) +
     (if a0 + a2 + a1 + a4 = 0 then 1 else 0) + (if a0 + a2 + a3 + a4 = 0 then 1 else 0)) +
    -- Fiber (1,0) (3): (b1,b3,b4) ∈ {(0,0,0), (1,0,0), (1,1,0)}
    ((if a0 = 0 then 1 else 0) + (if a0 + a1 = 0 then 1 else 0) + (if a0 + a1 + a3 = 0 then 1 else 0)) +
    -- Fiber (0,1) (3): (b1,b3,b4) ∈ {(0,0,0), (0,1,0), (1,1,0)}
    ((if a2 = 0 then 1 else 0) + (if a2 + a3 = 0 then 1 else 0) + (if a2 + a1 + a3 = 0 then 1 else 0)) < 6 := by
  by_cases h4 : a4 = 0
  · by_cases h1 : a1 = 0
    · have h0 : a0 ≠ 0 := by
        intro h0
        have : a2 = 0 := by linarith
        have : a3 = 0 := by linarith
        rcases hne with h | h | h | h | h <;> exact h (by assumption)
      have e2 : a3 + a4 ≠ 0 := fun h => h0 (by linarith)
      have e4 : a0 + a2 + a3 ≠ 0 := fun h => h0 (by linarith)
      have e6 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h0 (by linarith)
      have e8 : a0 + a1 ≠ 0 := fun h => h0 (by linarith)
      have e9 : a0 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
      have e10 : a2 ≠ 0 := fun h => h0 (by linarith)
      have e11 : a2 + a3 ≠ 0 := fun h => h0 (by linarith)
      have e12 : a2 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
      simp only [e2, e4, e6, h0, e8, e9, e10, e11, e12, ↓reduceIte]
      have : (if a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a0 + a2 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have : (if a0 + a2 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · by_cases h3 : a3 = 0
      · have h0 : a0 ≠ 0 := by intro h0; exact h1 (by linarith)
        have e1 : a1 + a4 ≠ 0 := fun h => h1 (by linarith)
        have e3 : a0 + a2 + a1 ≠ 0 := fun h => h1 (by linarith)
        have e5 : a0 + a2 + a1 + a4 ≠ 0 := fun h => h1 (by linarith)
        have e8 : a0 + a1 ≠ 0 := fun h => h0 (by linarith)
        have e9 : a0 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
        have e10 : a2 ≠ 0 := fun h => h0 (by linarith)
        have e11 : a2 + a3 ≠ 0 := fun h => h0 (by linarith)
        have e12 : a2 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
        simp only [e1, e3, e5, h0, e8, e9, e10, e11, e12, ↓reduceIte]
        have : (if a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · -- a4 = 0, a1 ≠ 0, a3 ≠ 0 -> all 6 terms in Fiber (0,0) and (1,1) are nonzero!
        have e1 : a1 + a4 ≠ 0 := fun h => h1 (by linarith)
        have e2 : a3 + a4 ≠ 0 := fun h => h3 (by linarith)
        have e3 : a0 + a2 + a1 ≠ 0 := fun h => h1 (by linarith)
        have e4 : a0 + a2 + a3 ≠ 0 := fun h => h3 (by linarith)
        have e5 : a0 + a2 + a1 + a4 ≠ 0 := fun h => h1 (by linarith)
        have e6 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h3 (by linarith)
        simp only [e1, e2, e3, e4, e5, e6, ↓reduceIte]
        by_cases h0 : a0 = 0
        · have e8 : a0 + a1 ≠ 0 := fun h => h1 (by linarith)
          have e11 : a2 + a3 ≠ 0 := fun h => h1 (by linarith)
          simp only [e8, e11, ↓reduceIte]
          have : (if a0 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have e10 : a2 ≠ 0 := fun h => h0 (by linarith)
          simp only [h0, e10, ↓reduceIte]
          have : (if a0 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
  · -- a4 ≠ 0!
    by_cases h14 : a1 + a4 = 0
    · by_cases h34 : a3 + a4 = 0
      · -- Both a1 = -a4 and a3 = -a4 -> a0 = a2 = a4/2 ≠ 0, all last 6 nonzero!
        have e7 : a0 ≠ 0 := fun h => h4 (by linarith)
        have e8 : a0 + a1 ≠ 0 := fun h => h4 (by linarith)
        have e9 : a0 + a1 + a3 ≠ 0 := fun h => h4 (by linarith)
        have e10 : a2 ≠ 0 := fun h => h4 (by linarith)
        have e11 : a2 + a3 ≠ 0 := fun h => h4 (by linarith)
        have e12 : a2 + a1 + a3 ≠ 0 := fun h => h4 (by linarith)
        have e5 : a0 + a2 + a1 + a4 ≠ 0 := fun h => h4 (by linarith)
        have e6 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h4 (by linarith)
        simp only [e5, e6, e7, e8, e9, e10, e11, e12, ↓reduceIte]
        have : (if a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a2 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have : (if a0 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · -- a1 = -a4, a3 ≠ -a4
        have e4 : a0 + a2 + a3 ≠ 0 := fun h => h34 (by linarith)
        have e5 : a0 + a2 + a1 + a4 ≠ 0 := fun h => h4 (by linarith)
        by_cases h2 : a2 = 0
        · exfalso; exact hnot_s3a ⟨h2, by linarith, by linarith, by linarith⟩
        · have e8 : a0 + a1 ≠ 0 := fun h => h2 (by linarith)
          have e11 : a2 + a3 ≠ 0 := fun h => h2 (by linarith)
          simp only [h34, e4, e5, h2, e8, e11, ↓reduceIte]
          by_cases h0 : a0 = 0
          · have e9 : a0 + a1 + a3 ≠ 0 := fun h => h2 (by linarith)
            have e12 : a2 + a1 + a3 ≠ 0 := fun h => h2 (by linarith)
            simp only [e9, e12, ↓reduceIte]
            have : (if a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
          · simp only [h0, ↓reduceIte]
            have : (if a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a2 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
    · by_cases h34 : a3 + a4 = 0
      · -- a3 = -a4, a1 ≠ -a4 (symmetric!)
        have e3 : a0 + a2 + a1 ≠ 0 := fun h => h14 (by linarith)
        have e6 : a0 + a2 + a3 + a4 ≠ 0 := fun h => h4 (by linarith)
        by_cases h0 : a0 = 0
        · exfalso; exact hnot_s3b ⟨h0, by linarith, by linarith, by linarith⟩
        · have e8 : a0 + a1 ≠ 0 := fun h => h0 (by linarith)
          have e11 : a2 + a3 ≠ 0 := fun h => h0 (by linarith)
          simp only [h14, e3, e6, h0, e8, e11, ↓reduceIte]
          by_cases h2 : a2 = 0
          · have e9 : a0 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
            have e12 : a2 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
            simp only [e9, e12, ↓reduceIte]
            have : (if a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a2 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
          · simp only [h2, ↓reduceIte]
            have : (if a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a2 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a0 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have : (if a2 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
            omega
      · -- a4 ≠ 0, a1 ≠ -a4, a3 ≠ -a4: e1, e2, e3, e4 are ALL nonzero!
        have e3 : a0 + a2 + a1 ≠ 0 := fun h => h14 (by linarith)
        have e4 : a0 + a2 + a3 ≠ 0 := fun h => h34 (by linarith)
        simp only [h14, h34, e3, e4, ↓reduceIte]
        by_cases h01 : a0 + a1 = 0
        · have h0 : a0 ≠ 0 := fun h => h34 (by linarith)
          have h2 : a2 ≠ 0 := fun h => h14 (by linarith)
          have e9 : a0 + a1 + a3 ≠ 0 := fun h => h2 (by linarith)
          have e12 : a2 + a1 + a3 ≠ 0 := fun h => h0 (by linarith)
          simp only [h0, h2, e9, e12, ↓reduceIte]
          have : (if a0 + a2 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a1 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have e11 : a2 + a3 ≠ 0 := fun h => h01 (by linarith)
          have q02 : (if a0 = 0 then 1 else 0) + (if a2 = 0 then 1 else 0) ≤ 1 := by
            split_ifs with ha hb; · exfalso; exact h4 (by linarith)
            all_goals omega
          simp only [h01, e11, ↓reduceIte]
          have : (if a0 + a2 + a1 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a2 + a3 + a4 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a0 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have : (if a2 + a1 + a3 = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega

end AguilarBinaryControllability
