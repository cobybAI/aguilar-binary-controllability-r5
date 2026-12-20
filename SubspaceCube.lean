import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Batch 1: Subspace–Cube Cardinality Bound and Galois–Kraft Obstruction

Proves:
- `card_subspace_inter_bool_le`: Any linear subspace `U ⊆ (Fin n → ℝ)` of dimension `k`
  intersects `{0, 1}^n` in at most `2^k` vectors.
- `galois_kraft_obstruction`: If subspaces `U_m` (`m ∈ s`) cover `{0, 1}^n \ {0}`, then
  `2^n - 1 ≤ ∑ m ∈ s, (2^(finrank (U m)) - 1)`.
- `no_binary_cover_two_proper_subspaces`: Two proper subspaces `U₂, U₃ ⊂ ℝ^n` never
  cover `{0, 1}^n \ {0}` (complete resolution for `r ≤ 3` rational irreducible factors).
-/

namespace AguilarBinaryControllability

open Finset BigOperators
open scoped Classical

/-- The Boolean cube `{0, 1}^n` embedded in `Fin n → ℝ`. -/
noncomputable def boolCube (n : ℕ) : Finset (Fin n → ℝ) :=
  Fintype.piFinset (fun _ : Fin n => ({(0 : ℝ), 1} : Finset ℝ))

lemma mem_boolCube {n : ℕ} {b : Fin n → ℝ} :
    b ∈ boolCube n ↔ ∀ i : Fin n, b i = 0 ∨ b i = 1 := by
  simp [boolCube, Fintype.mem_piFinset]

lemma zero_mem_boolCube (n : ℕ) : (0 : Fin n → ℝ) ∈ boolCube n := by
  rw [mem_boolCube]; intro _; left; rfl

lemma card_boolCube (n : ℕ) : (boolCube n).card = 2 ^ n := by
  simp [boolCube, Fintype.card_piFinset]

/-- Any linear subspace `U ⊆ (Fin n → ℝ)` of dimension `k` intersects `{0, 1}^n`
in at most `2^k` vectors. -/
theorem card_subspace_inter_bool_le :
    ∀ {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)),
      ((boolCube n).filter (fun b => b ∈ U)).card ≤ 2 ^ Module.finrank ℝ U := by
  intro n
  induction n with
  | zero =>
    intro U
    calc ((boolCube 0).filter (fun b => b ∈ U)).card
        ≤ (boolCube 0).card := Finset.card_filter_le _ _
      _ = 1 := by simp [card_boolCube]
      _ ≤ 2 ^ Module.finrank ℝ U := Nat.one_le_pow _ _ (by norm_num)
  | succ n ih =>
    intro U
    let π : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := Fin.tail
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let f : U →ₗ[ℝ] (Fin n → ℝ) := π.comp U.subtype
    let U' : Submodule ℝ (Fin n → ℝ) := LinearMap.range f
    have hrn : Module.finrank ℝ U' + Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ U :=
      LinearMap.finrank_range_add_finrank_ker f
    have hU' : ((boolCube n).filter (fun b => b ∈ U')).card ≤ 2 ^ Module.finrank ℝ U' := ih U'
    by_cases hker : Module.finrank ℝ (LinearMap.ker f) = 0
    · have hker_bot : LinearMap.ker f = ⊥ := (Submodule.finrank_eq_zero).mp hker
      have hinj : Set.InjOn Fin.tail
          (↑((boolCube (n + 1)).filter (fun b => b ∈ U)) : Set (Fin (n + 1) → ℝ)) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        have hdiff : (⟨x, hx.2⟩ : U) - ⟨y, hy.2⟩ ∈ LinearMap.ker f := by
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
          exact hxy
        rw [hker_bot, Submodule.mem_bot, sub_eq_zero] at hdiff
        exact congrArg Subtype.val hdiff
      have himg : ((boolCube (n + 1)).filter (fun b => b ∈ U)).image Fin.tail ⊆
          (boolCube n).filter (fun b => b ∈ U') := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter, mem_boolCube] at hx ⊢
        exact ⟨fun i => hx.1 i.succ, ⟨⟨x, hx.2⟩, rfl⟩⟩
      calc ((boolCube (n + 1)).filter (fun b => b ∈ U)).card
          = (((boolCube (n + 1)).filter (fun b => b ∈ U)).image Fin.tail).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((boolCube n).filter (fun b => b ∈ U')).card := Finset.card_le_card himg
        _ ≤ 2 ^ Module.finrank ℝ U' := hU'
        _ = 2 ^ Module.finrank ℝ U := by rw [← hrn, hker, add_zero]
    · have hpos : 1 ≤ Module.finrank ℝ (LinearMap.ker f) := Nat.one_le_iff_ne_zero.mpr hker
      let splitMap : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun b => (b 0, Fin.tail b)
      have hinj : Function.Injective splitMap := by
        intro x y hxy
        have h0 : x 0 = y 0 := congrArg Prod.fst hxy
        have ht : Fin.tail x = Fin.tail y := congrArg Prod.snd hxy
        ext i
        exact Fin.cases h0 (fun j => congrFun ht j) i
      have himg : ((boolCube (n + 1)).filter (fun b => b ∈ U)).image splitMap ⊆
          ({(0 : ℝ), 1} : Finset ℝ) ×ˢ ((boolCube n).filter (fun b => b ∈ U')) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        simp only [Finset.mem_filter, mem_boolCube, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, splitMap] at hx ⊢
        exact ⟨hx.1 0, fun i => hx.1 i.succ, ⟨⟨x, hx.2⟩, rfl⟩⟩
      have hcard01 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := by norm_num
      calc ((boolCube (n + 1)).filter (fun b => b ∈ U)).card
          = (((boolCube (n + 1)).filter (fun b => b ∈ U)).image splitMap).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (({(0 : ℝ), 1} : Finset ℝ) ×ˢ ((boolCube n).filter (fun b => b ∈ U'))).card :=
            Finset.card_le_card himg
        _ = 2 * ((boolCube n).filter (fun b => b ∈ U')).card := by
            rw [Finset.card_product, hcard01]
        _ ≤ 2 * 2 ^ Module.finrank ℝ U' := Nat.mul_le_mul_left 2 hU'
        _ = 2 ^ (Module.finrank ℝ U' + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ Module.finrank ℝ U := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Galois–Kraft Obstruction (Integer Form):** If a finite family of subspaces
`U : ι → Submodule ℝ (Fin n → ℝ)` covers `{0, 1}^n \ {0}`, then
`2^n - 1 ≤ ∑ m ∈ s, (2^(finrank (U m)) - 1)`. -/
theorem galois_kraft_obstruction {n : ℕ} {ι : Type*} (s : Finset ι)
    (U : ι → Submodule ℝ (Fin n → ℝ))
    (hcov : ∀ b ∈ boolCube n, b ≠ 0 → ∃ m ∈ s, b ∈ U m) :
    2 ^ n - 1 ≤ ∑ m ∈ s, (2 ^ Module.finrank ℝ (U m) - 1) := by
  have hsub : (boolCube n).erase 0 ⊆
      s.biUnion (fun m => ((boolCube n).filter (fun b => b ∈ U m)).erase 0) := by
    intro b hb
    rw [Finset.mem_erase] at hb
    rcases hcov b hb.2 hb.1 with ⟨m, hm, hbU⟩
    exact Finset.mem_biUnion.mpr
      ⟨m, hm, Finset.mem_erase.mpr ⟨hb.1, Finset.mem_filter.mpr ⟨hb.2, hbU⟩⟩⟩
  have hcard_lhs : ((boolCube n).erase 0).card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (zero_mem_boolCube n), card_boolCube]
  have hcard_each : ∀ m ∈ s,
      (((boolCube n).filter (fun b => b ∈ U m)).erase 0).card ≤
        2 ^ Module.finrank ℝ (U m) - 1 := by
    intro m _
    have h0 : (0 : Fin n → ℝ) ∈ (boolCube n).filter (fun b => b ∈ U m) :=
      Finset.mem_filter.mpr ⟨zero_mem_boolCube n, (U m).zero_mem⟩
    rw [Finset.card_erase_of_mem h0]
    exact Nat.sub_le_sub_right (card_subspace_inter_bool_le (U m)) 1
  calc 2 ^ n - 1
      = ((boolCube n).erase 0).card := hcard_lhs.symm
    _ ≤ (s.biUnion (fun m => ((boolCube n).filter (fun b => b ∈ U m)).erase 0)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m ∈ s, (((boolCube n).filter (fun b => b ∈ U m)).erase 0).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ m ∈ s, (2 ^ Module.finrank ℝ (U m) - 1) :=
        Finset.sum_le_sum hcard_each

/-- **Complete Resolution for ≤ 3 Rational Irreducible Factors:**
No two proper subspaces `U₂, U₃ ⊂ ℝ^n` can cover `{0, 1}^n \ {0}` (for any `n ≥ 1`). -/
theorem no_binary_cover_two_proper_subspaces {n : ℕ} (hn : 1 ≤ n)
    (U2 U3 : Submodule ℝ (Fin n → ℝ))
    (h2 : Module.finrank ℝ U2 ≤ n - 1)
    (h3 : Module.finrank ℝ U3 ≤ n - 1) :
    ∃ b ∈ boolCube n, b ≠ 0 ∧ b ∉ U2 ∧ b ∉ U3 := by
  by_contra h
  push_neg at h
  let U : Fin 2 → Submodule ℝ (Fin n → ℝ) := fun m => if m = 0 then U2 else U3
  have hcov : ∀ b ∈ boolCube n, b ≠ 0 →
      ∃ m ∈ ({(0 : Fin 2), 1} : Finset (Fin 2)), b ∈ U m := by
    intro b hb hne
    by_cases hb2 : b ∈ U2
    · exact ⟨0, by simp, by simp [U, hb2]⟩
    · exact ⟨1, by simp, by simp [U, h b hb hne hb2]⟩
  have hgk := galois_kraft_obstruction ({(0 : Fin 2), 1} : Finset (Fin 2)) U hcov
  rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)] at hgk
  have hU0 : U 0 = U2 := by simp [U]
  have hU1 : U 1 = U3 := by simp [U]
  rw [hU0, hU1] at hgk
  have hp2 : 2 ^ Module.finrank ℝ U2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h2
  have hp3 : 2 ^ Module.finrank ℝ U3 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h3
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_two]
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
  omega

#print axioms card_subspace_inter_bool_le
#print axioms galois_kraft_obstruction
#print axioms no_binary_cover_two_proper_subspaces

end AguilarBinaryControllability
