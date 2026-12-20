/-
  Aguilar/NoTwinR5Family2B.lean

  Bridges the certified 2-coordinate fiberwise bound from `NoTwinR5Family2A.lean`
  to `boolCubeOn (Fin n)`, and proves:
  1. `two_coord_fiber_bound_tierABC`: `5 * |{b ∈ G2 | a·b = t}| ≤ 3 * |G2|`
     for every `w2 ∈ Tier A/B/C` and `a` supported on `S2 = vecSupp w2` with `|vecSupp a| ≥ 2`.
  2. `cond_density_s4_lt_one_third`: closes `s' = 4` for ALL `a ≠ 0` orthogonal to `w2`.
-/
import Aguilar.NoTwinR5Family2A

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-- Helper: foldl sum over `List.range m` equals `Finset.sum` over `Finset.range m`. -/
lemma foldl_range_add_eq_sum (f : ℕ → ℕ) (m : ℕ) :
    (List.range m).foldl (fun acc d => acc + f d) 0 = ∑ d ∈ Finset.range m, f d := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, Finset.sum_range_succ]

/-- Helper: `tierABC_list` membership from `IsTierA ∨ IsTierB ∨ IsTierC`. -/
lemma tierABC_pair_mem {n : ℕ} {v2 : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2) :
    ∃ (c2 : ℝ) (w2 : Fin n → ℝ), c2 ≠ 0 ∧ IsSignVec w2 ∧ v2 = c2 • w2 ∧
      ((vecSupp w2).card, (negSupp w2).card) ∈
        ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
  rcases h2 with ⟨_, c, w, hc, hw, hv, hs⟩ | ⟨_, c, w, hc, hw, hv, hs⟩ | ⟨_, c, w, hc, hw, hv, hs⟩
  · refine ⟨c, w, hc, hw, hv, ?_⟩; rcases hs with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
  · refine ⟨c, w, hc, hw, hv, ?_⟩; rcases hs with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]
  · refine ⟨c, w, hc, hw, hv, ?_⟩; rcases hs with ⟨a, b | b⟩ | ⟨a, b⟩ <;> simp [a, b]

/-- Helper: any nonzero `a` supported on `S2 = vecSupp w2` with `dot w2 a = 0` has `≥ 2`
nonzero coordinates in `S2`. -/
lemma exists_two_supp_of_dot_zero {n : ℕ} {w2 a : Fin n → ℝ}
    (ha_supp : ∀ x, x ∉ vecSupp w2 → a x = 0)
    (ha_ne : a ≠ 0) (horth : dot w2 a = 0) :
    ∃ i j : Fin n, i ∈ vecSupp w2 ∧ j ∈ vecSupp w2 ∧ i ≠ j ∧ a i ≠ 0 ∧ a j ≠ 0 := by
  have hex1 : ∃ i, a i ≠ 0 := by
    by_contra hall; push_neg at hall; exact ha_ne (funext hall)
  obtain ⟨i, hi⟩ := hex1
  have hiS : i ∈ vecSupp w2 := by
    by_contra hnot; exact hi (ha_supp i hnot)
  have hex2 : ∃ j, j ≠ i ∧ a j ≠ 0 := by
    by_contra hall; push_neg at hall
    have hsum : dot w2 a = w2 i * a i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · intro x _ hxi; rw [hall x hxi, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum] at horth
    have hwi : w2 i ≠ 0 := mem_vecSupp.mp hiS
    exact (mul_ne_zero hwi hi) horth
  obtain ⟨j, hji, hj⟩ := hex2
  have hjS : j ∈ vecSupp w2 := by
    by_contra hnot; exact hj (ha_supp j hnot)
  exact ⟨i, j, hiS, hjS, hji.symm, hi, hj⟩

/-- Helper: any unequal-magnitude `a` supported on `S2 = vecSupp w2` with `dot w2 a = 0`
has `3` pairwise distinct nonzero coordinates `i, j, m ∈ S2` with `|a i| ≠ |a j|`. -/
lemma exists_three_supp_of_uneq_dot_zero {n : ℕ} {w2 a : Fin n → ℝ}
    (hw2 : IsSignVec w2) (ha_supp : ∀ x, x ∉ vecSupp w2 → a x = 0)
    (horth : dot w2 a = 0)
    {i j : Fin n} (hij : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0)
    (hne : a i ≠ a j) (hsum : a i + a j ≠ 0) :
    ∃ m : Fin n, i ∈ vecSupp w2 ∧ j ∈ vecSupp w2 ∧ m ∈ vecSupp w2 ∧
      m ≠ i ∧ m ≠ j ∧ a m ≠ 0 := by
  have hiS : i ∈ vecSupp w2 := by by_contra h; exact hi (ha_supp i h)
  have hjS : j ∈ vecSupp w2 := by by_contra h; exact hj (ha_supp j h)
  have hex3 : ∃ m, m ≠ i ∧ m ≠ j ∧ a m ≠ 0 := by
    by_contra hall; push_neg at hall
    have hsum_dot : dot w2 a = w2 i * a i + w2 j * a j := by
      unfold dot
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))]
      · rw [Finset.sum_pair hij]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hall x hx.1 hx.2, mul_zero]
    rw [hsum_dot] at horth
    have hwi : w2 i = 1 ∨ w2 i = -1 := by
      rcases hw2 i with h | h | h
      · right; exact h
      · exact absurd h (mem_vecSupp.mp hiS)
      · left; exact h
    have hwj : w2 j = 1 ∨ w2 j = -1 := by
      rcases hw2 j with h | h | h
      · right; exact h
      · exact absurd h (mem_vecSupp.mp hjS)
      · left; exact h
    rcases hwi with h1 | h1 <;> rcases hwj with h2 | h2 <;> rw [h1, h2] at horth
    · exact hsum (by linarith)
    · exact hne (by linarith)
    · exact hne (by linarith)
    · exact hsum (by linarith)
  obtain ⟨m, hmi, hmj, hm⟩ := hex3
  have hmS : m ∈ vecSupp w2 := by by_contra h; exact hm (ha_supp m h)
  exact ⟨m, hiS, hjS, hmS, hmi, hmj, hm⟩

/-! ### Standalone 4-Point Fiber Lemmas (Small Context for Fast Elaboration) -/

private lemma card_filter_bool2 (P : Bool × Bool → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Bool × Bool)).filter P).card =
    (if P (false, false) then 1 else 0) + (if P (true, false) then 1 else 0) +
    (if P (false, true) then 1 else 0) + (if P (true, true) then 1 else 0) := by
  rw [Finset.card_filter]
  have h4 : (Finset.univ : Finset (Bool × Bool)) =
      {(false, false), (true, false), (false, true), (true, true)} := by decide
  rw [h4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma ite_and_one (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    (if p ∧ q then (1 : ℕ) else 0) = if q then (if p then 1 else 0) else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private lemma fiber2_G_card (base wi wj : ℤ) :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun bb =>
      (base : ℝ) + (wi : ℝ) * (if bb.1 then 1 else 0) + (wj : ℝ) * (if bb.2 then 1 else 0) ≠ 0)).card =
    fiber2G base wi wj := by
  rw [card_filter_bool2]
  have h00 : ((base : ℝ) ≠ 0) ↔ (base ≠ 0) := by exact_mod_cast Iff.rfl
  have h10 : ((base : ℝ) + (wi : ℝ) ≠ 0) ↔ (base + wi ≠ 0) := by exact_mod_cast Iff.rfl
  have h01 : ((base : ℝ) + (wj : ℝ) ≠ 0) ↔ (base + wj ≠ 0) := by exact_mod_cast Iff.rfl
  have h11 : ((base : ℝ) + (wi : ℝ) + (wj : ℝ) ≠ 0) ↔ (base + wi + wj ≠ 0) := by exact_mod_cast Iff.rfl
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero, h00, h10, h01, h11, fiber2G]

private lemma fiber2_S_card_le (base wi wj : ℤ) (ar ai aj t : ℝ) (hai : ai ≠ 0) (haj : aj ≠ 0) :
    ((Finset.univ : Finset (Bool × Bool)).filter (fun bb =>
      (base : ℝ) + (wi : ℝ) * (if bb.1 then 1 else 0) + (wj : ℝ) * (if bb.2 then 1 else 0) ≠ 0 ∧
      ar + ai * (if bb.1 then 1 else 0) + aj * (if bb.2 then 1 else 0) = t)).card ≤
    fiber2Max1 base wi wj (decide (ai + aj = 0)) := by
  rw [card_filter_bool2]
  have h00 : ((base : ℝ) ≠ 0) ↔ (base ≠ 0) := by exact_mod_cast Iff.rfl
  have h10 : ((base : ℝ) + (wi : ℝ) ≠ 0) ↔ (base + wi ≠ 0) := by exact_mod_cast Iff.rfl
  have h01 : ((base : ℝ) + (wj : ℝ) ≠ 0) ↔ (base + wj ≠ 0) := by exact_mod_cast Iff.rfl
  have h11 : ((base : ℝ) + (wi : ℝ) + (wj : ℝ) ≠ 0) ↔ (base + wi + wj ≠ 0) := by exact_mod_cast Iff.rfl
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, add_zero, h00, h10, h01, h11]
  rw [ite_and_one, ite_and_one, ite_and_one, ite_and_one]
  dsimp only [fiber2Max1]
  generalize (if base ≠ 0 then (1 : ℕ) else 0) = g00
  generalize (if base + wi ≠ 0 then (1 : ℕ) else 0) = g10
  generalize (if base + wj ≠ 0 then (1 : ℕ) else 0) = g01
  generalize (if base + wi + wj ≠ 0 then (1 : ℕ) else 0) = g11
  by_cases hsum0 : ai + aj = 0
  · simp only [hsum0, decide_true, ↓reduceIte]
    by_cases e00 : ar = t
    · have e10 : ar + ai ≠ t := fun h => hai (by linarith)
      have e01 : ar + aj ≠ t := fun h => haj (by linarith)
      rw [if_pos e00, if_neg e10, if_neg e01]; split_ifs <;> omega
    · by_cases e10 : ar + ai = t
      · have e01 : ar + aj ≠ t := fun h => hai (by linarith)
        have e11 : ar + ai + aj ≠ t := fun h => haj (by linarith)
        rw [if_neg e00, if_pos e10, if_neg e01, if_neg e11]; omega
      · by_cases e01 : ar + aj = t
        · have e11 : ar + ai + aj ≠ t := fun h => hai (by linarith)
          rw [if_neg e00, if_neg e10, if_pos e01, if_neg e11]; omega
        · rw [if_neg e00, if_neg e10, if_neg e01]; split_ifs <;> omega
  · simp only [hsum0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases e00 : ar = t
    · have e10 : ar + ai ≠ t := fun h => hai (by linarith)
      have e01 : ar + aj ≠ t := fun h => haj (by linarith)
      have e11 : ar + ai + aj ≠ t := fun h => hsum0 (by linarith)
      rw [if_pos e00, if_neg e10, if_neg e01, if_neg e11]; omega
    · by_cases e10 : ar + ai = t
      · have e11 : ar + ai + aj ≠ t := fun h => haj (by linarith)
        rw [if_neg e00, if_pos e10, if_neg e11]; split_ifs <;> omega
      · by_cases e01 : ar + aj = t
        · have e11 : ar + ai + aj ≠ t := fun h => hai (by linarith)
          rw [if_neg e00, if_neg e10, if_pos e01, if_neg e11]; omega
        · rw [if_neg e00, if_neg e10, if_neg e01]; split_ifs <;> omega

/-! ### 1. Universal 2-Coordinate Fiberwise Bound -/

theorem two_coord_fiber_bound_tierABC {n : ℕ} {w2 a : Fin n → ℝ}
    (hw2 : IsSignVec w2)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    (ha_supp : ∀ x, x ∉ vecSupp w2 → a x = 0)
    {i j : Fin n} (hiS : i ∈ vecSupp w2) (hjS : j ∈ vecSupp w2) (hij : i ≠ j)
    (hai : a i ≠ 0) (haj : a j ≠ 0) (t : ℝ) :
    5 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card ≤
      3 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
  set S2 := vecSupp w2
  let R := (S2.erase i).erase j
  have hj_er : j ∈ S2.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
  have hR_card : R.card = S2.card - 2 := by
    rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS]; omega
  have hS2_ge3 : 3 ≤ S2.card := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hi_notR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hj_notR : j ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
  have hS2_eq : S2 = insert i (insert j R) := by
    rw [Finset.insert_erase hj_er, Finset.insert_erase hiS]
  have hi_not_ins : i ∉ insert j R := by simp [hij, hi_notR]
  have hwi_cases : w2 i = 1 ∨ w2 i = -1 := by
    rcases hw2 i with h | h | h
    · right; exact h
    · exact absurd h (mem_vecSupp.mp hiS)
    · left; exact h
  have hwj_cases : w2 j = 1 ∨ w2 j = -1 := by
    rcases hw2 j with h | h | h
    · right; exact h
    · exact absurd h (mem_vecSupp.mp hjS)
    · left; exact h
  let wi : ℤ := if w2 i = -1 then -1 else 1
  let wj : ℤ := if w2 j = -1 then -1 else 1
  have hwi_real : (wi : ℝ) = w2 i := by
    rcases hwi_cases with h | h <;> simp only [wi, h] <;> norm_num
  have hwj_real : (wj : ℝ) = w2 j := by
    rcases hwj_cases with h | h <;> simp only [wj, h] <;> norm_num
  have hwi_mem : wi ∈ ([-1, 1] : List ℤ) := by dsimp [wi]; split_ifs <;> simp
  have hwj_mem : wj ∈ ([-1, 1] : List ℤ) := by dsimp [wj]; split_ifs <;> simp
  let qRest := (R.filter (fun x => w2 x = -1)).card
  have hneg_split : (negSupp w2).card = qRest + (if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0) := by
    have hneg_eq : negSupp w2 = S2.filter (fun x => w2 x = -1) := by
      ext x; simp only [negSupp, S2, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
    have h1 : (wi = -1) ↔ (w2 i = -1) := by rcases hwi_cases with h | h <;> simp only [wi, h] <;> norm_num
    have h2 : (wj = -1) ↔ (w2 j = -1) := by rcases hwj_cases with h | h <;> simp only [wj, h] <;> norm_num
    rw [hneg_eq, hS2_eq, Finset.filter_insert, Finset.filter_insert]
    have hj_nf : j ∉ R.filter (fun x => w2 x = -1) := fun h => hj_notR (Finset.mem_filter.mp h).1
    have hi_nf : i ∉ R.filter (fun x => w2 x = -1) := fun h => hi_notR (Finset.mem_filter.mp h).1
    by_cases h1' : w2 i = -1 <;> by_cases h2' : w2 j = -1
    · rw [if_pos h1', if_pos h2', if_pos (h1.mpr h1'), if_pos (h2.mpr h2'),
          Finset.card_insert_of_notMem (by simp [hij, hi_nf]), Finset.card_insert_of_notMem hj_nf]
    · rw [if_pos h1', if_neg h2', if_pos (h1.mpr h1'), if_neg (mt h2.mp h2'),
          Finset.card_insert_of_notMem hi_nf]
    · rw [if_neg h1', if_pos h2', if_neg (mt h1.mp h1'), if_pos (h2.mpr h2'),
          Finset.card_insert_of_notMem hj_nf]
    · rw [if_neg h1', if_neg h2', if_neg (mt h1.mp h1'), if_neg (mt h2.mp h2')]
      dsimp only [qRest]; omega
  -- Split boolCubeOn (Fin n) into AR × B2 × AC
  let AR := boolCubeOn {x : Fin n // x ∈ R}
  let AC := boolCubeOn {x : Fin n // x ∉ S2}
  let B2 := (Finset.univ : Finset (Bool × Bool))
  let merge3 : ({x : Fin n // x ∈ R} → ℝ) × (Bool × Bool) × ({x : Fin n // x ∉ S2} → ℝ) → (Fin n → ℝ) :=
    fun p x =>
      if hxR : x ∈ R then p.1 ⟨x, hxR⟩
      else if x = i then (if p.2.1.1 then 1 else 0)
      else if x = j then (if p.2.1.2 then 1 else 0)
      else if hxC : x ∉ S2 then p.2.2 ⟨x, hxC⟩
      else 0
  have hbij : ∀ (Q : (Fin n → ℝ) → Prop),
      ((boolCubeOn (Fin n)).filter Q).card =
      ((AR ×ˢ (B2 ×ˢ AC)).filter (fun p => Q (merge3 p))).card := by
    intro Q
    apply Finset.card_bij (fun b _ =>
      ((fun x : {x : Fin n // x ∈ R} => b x.1),
       ((decide (b i = 1), decide (b j = 1)),
        (fun x : {x : Fin n // x ∉ S2} => b x.1))))
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hbm := mem_boolCubeOn.mp hb.1
      have hmeq : merge3 ((fun x : {x : Fin n // x ∈ R} => b x.1),
          ((decide (b i = 1), decide (b j = 1)),
           (fun x : {x : Fin n // x ∉ S2} => b x.1))) = b := by
        ext x
        by_cases hxR : x ∈ R
        · dsimp only [merge3]; rw [dif_pos hxR]
        · by_cases hxi : x = i
          · dsimp only [merge3]; rw [dif_neg hxR, if_pos hxi, hxi]
            rcases hbm i with h | h <;> simp [h]
          · by_cases hxj : x = j
            · dsimp only [merge3]; rw [dif_neg hxR, if_neg hxi, if_pos hxj, hxj]
              rcases hbm j with h | h <;> simp [h]
            · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩)
              dsimp only [merge3]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, dif_pos hxC]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩, by rw [hmeq]; exact hb.2⟩
      · rw [mem_boolCubeOn]; intro x; exact hbm x.1
      · rw [mem_boolCubeOn]; intro x; exact hbm x.1
    · intro b1 hb1 b2 hb2 heq
      have hbm1 := mem_boolCubeOn.mp (Finset.mem_filter.mp hb1).1
      have hbm2 := mem_boolCubeOn.mp (Finset.mem_filter.mp hb2).1
      have h1 := congr_arg Prod.fst heq
      have h21 : decide (b1 i = 1) = decide (b2 i = 1) := congr_arg (fun p => p.2.1.1) heq
      have h22 : decide (b1 j = 1) = decide (b2 j = 1) := congr_arg (fun p => p.2.1.2) heq
      have h3 := congr_arg (fun p => p.2.2) heq
      ext x
      by_cases hxR : x ∈ R
      · exact congr_fun h1 ⟨x, hxR⟩
      · by_cases hxi : x = i
        · rw [hxi]; rcases hbm1 i with h | h <;> rcases hbm2 i with k | k <;> rw [h, k] at h21 ⊢ <;> norm_num at h21 ⊢
        · by_cases hxj : x = j
          · rw [hxj]; rcases hbm1 j with h | h <;> rcases hbm2 j with k | k <;> rw [h, k] at h22 ⊢ <;> norm_num at h22 ⊢
          · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩)
            exact congr_fun h3 ⟨x, hxC⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hp2 := Finset.mem_product.mp hp.1.2
      have hmem : merge3 p ∈ boolCubeOn (Fin n) := by
        rw [mem_boolCubeOn]; intro x
        by_cases hxR : x ∈ R
        · dsimp only [merge3]; rw [dif_pos hxR]; exact mem_boolCubeOn.mp hp.1.1 ⟨x, hxR⟩
        · by_cases hxi : x = i
          · dsimp only [merge3]; rw [dif_neg hxR, if_pos hxi]; cases p.2.1.1 <;> simp
          · by_cases hxj : x = j
            · dsimp only [merge3]; rw [dif_neg hxR, if_neg hxi, if_pos hxj]; cases p.2.1.2 <;> simp
            · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩)
              dsimp only [merge3]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, dif_pos hxC]
              exact mem_boolCubeOn.mp hp2.2 ⟨x, hxC⟩
      refine ⟨merge3 p, Finset.mem_filter.mpr ⟨hmem, hp.2⟩, ?_⟩
      apply Prod.ext
      · ext x; dsimp only [merge3]; rw [dif_pos x.2]
      · apply Prod.ext
        · apply Prod.ext
          · dsimp only [merge3]; rw [dif_neg hi_notR, if_pos rfl]; cases p.2.1.1 <;> simp
          · dsimp only [merge3]; rw [dif_neg hj_notR, if_neg hij.symm, if_pos rfl]; cases p.2.1.2 <;> simp
        · ext x
          have hx_notR : x.1 ∉ R := fun h => x.2 (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
          have hxi : x.1 ≠ i := fun h => x.2 (h ▸ hiS)
          have hxj : x.1 ≠ j := fun h => x.2 (h ▸ hjS)
          dsimp only [merge3]; rw [dif_neg hx_notR, if_neg hxi, if_neg hxj, dif_pos x.2]
  have hdot_w2 : ∀ p, dot w2 (merge3 p) =
      (∑ x : {x : Fin n // x ∈ R}, w2 x.1 * p.1 x) +
      w2 i * (if p.2.1.1 then 1 else 0) + w2 j * (if p.2.1.2 then 1 else 0) := by
    intro p; unfold dot
    rw [← Finset.sum_subset (Finset.subset_univ S2)]
    · conv_lhs => rw [hS2_eq]
      rw [Finset.sum_insert hi_not_ins, Finset.sum_insert hj_notR]
      have hRsum : ∑ x ∈ R, w2 x * merge3 p x = ∑ x : {x : Fin n // x ∈ R}, w2 x.1 * p.1 x := by
        rw [← Finset.sum_attach R]
        apply Finset.sum_congr rfl; intro x _; dsimp only [merge3]; rw [dif_pos x.2]
      rw [hRsum]
      dsimp only [merge3]
      rw [dif_neg hi_notR, if_pos rfl, dif_neg hj_notR, if_neg hij.symm, if_pos rfl]
      ring
    · intro x _ hx; have : w2 x = 0 := Classical.byContradiction fun h => hx (mem_vecSupp.mpr h); simp [this]
  have hdot_a : ∀ p, dot a (merge3 p) =
      (∑ x : {x : Fin n // x ∈ R}, a x.1 * p.1 x) +
      a i * (if p.2.1.1 then 1 else 0) + a j * (if p.2.1.2 then 1 else 0) := by
    intro p; unfold dot
    rw [← Finset.sum_subset (Finset.subset_univ S2)]
    · conv_lhs => rw [hS2_eq]
      rw [Finset.sum_insert hi_not_ins, Finset.sum_insert hj_notR]
      have hRsum : ∑ x ∈ R, a x * merge3 p x = ∑ x : {x : Fin n // x ∈ R}, a x.1 * p.1 x := by
        rw [← Finset.sum_attach R]
        apply Finset.sum_congr rfl; intro x _; dsimp only [merge3]; rw [dif_pos x.2]
      rw [hRsum]
      dsimp only [merge3]
      rw [dif_neg hi_notR, if_pos rfl, dif_neg hj_notR, if_neg hij.symm, if_pos rfl]
      ring
    · intro x _ hx; rw [ha_supp x hx, zero_mul]
  let w2R (xR : {x : Fin n // x ∈ R} → ℝ) : ℝ := ∑ x : {x : Fin n // x ∈ R}, w2 x.1 * xR x
  let aR (xR : {x : Fin n // x ∈ R} → ℝ) : ℝ := ∑ x : {x : Fin n // x ∈ R}, a x.1 * xR x
  have hG_eq : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
      (∑ xR ∈ AR, (B2.filter (fun bb => w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0)).card) * AC.card := by
    have hb : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
        ((AR ×ˢ (B2 ×ˢ AC)).filter (fun p => dot w2 (merge3 p) ≠ 0)).card := by convert hbij _
    rw [hb]
    have hfilt : (AR ×ˢ (B2 ×ˢ AC)).filter (fun p => dot w2 (merge3 p) ≠ 0) =
        ((AR ×ˢ B2).filter (fun q => w2R q.1 + w2 i * (if q.2.1 then 1 else 0) + w2 j * (if q.2.2 then 1 else 0) ≠ 0)).biUnion
          (fun q => AC.map ⟨fun c => (q.1, (q.2, c)), fun c1 c2 h => by simpa using h⟩) := by
      ext ⟨xR, bb, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, hdot_w2, w2R]
      exact ⟨fun ⟨⟨hx, hb2, hc⟩, hne⟩ => ⟨(xR, bb), ⟨⟨hx, hb2⟩, hne⟩, c, hc, rfl, rfl, rfl⟩,
             fun ⟨⟨_, _⟩, ⟨⟨hx, hb2⟩, hne⟩, _, hc, rfl, rfl, rfl⟩ => ⟨⟨hx, hb2, hc⟩, hne⟩⟩
    rw [hfilt, Finset.card_biUnion]
    · simp only [Finset.card_map, Finset.sum_const, smul_eq_mul]
      congr 1
      have hsplit : (AR ×ˢ B2).filter (fun q => w2R q.1 + w2 i * (if q.2.1 then 1 else 0) + w2 j * (if q.2.2 then 1 else 0) ≠ 0) =
          AR.biUnion (fun xR => (B2.filter (fun bb => w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0)).map
            ⟨fun bb => (xR, bb), fun b1 b2 h => by simpa using h⟩) := by
        ext ⟨xR, bb⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.coeFn_mk, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, hb2⟩, hne⟩ => ⟨xR, hx, bb, ⟨hb2, hne⟩, rfl, rfl⟩,
               fun ⟨_, hx, _, ⟨hb2, hne⟩, rfl, rfl⟩ => ⟨⟨hx, hb2⟩, hne⟩⟩
      rw [hsplit, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro xR _; simp
      · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩; exact hne (congr_arg Prod.fst h).symm
    · intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
      apply hne; exact Prod.ext (congr_arg Prod.fst h).symm (congr_arg (fun z => z.2.1) h).symm
  have hS_eq : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card =
      (∑ xR ∈ AR, (B2.filter (fun bb =>
        w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0 ∧
        aR xR + a i * (if bb.1 then 1 else 0) + a j * (if bb.2 then 1 else 0) = t)).card) * AC.card := by
    have hb : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card =
        ((AR ×ˢ (B2 ×ˢ AC)).filter (fun p => dot w2 (merge3 p) ≠ 0 ∧ dot a (merge3 p) = t)).card := by convert hbij _
    rw [hb]
    have hfilt : (AR ×ˢ (B2 ×ˢ AC)).filter (fun p => dot w2 (merge3 p) ≠ 0 ∧ dot a (merge3 p) = t) =
        ((AR ×ˢ B2).filter (fun q =>
          w2R q.1 + w2 i * (if q.2.1 then 1 else 0) + w2 j * (if q.2.2 then 1 else 0) ≠ 0 ∧
          aR q.1 + a i * (if q.2.1 then 1 else 0) + a j * (if q.2.2 then 1 else 0) = t)).biUnion
          (fun q => AC.map ⟨fun c => (q.1, (q.2, c)), fun c1 c2 h => by simpa using h⟩) := by
      ext ⟨xR, bb, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, hdot_w2, hdot_a, w2R, aR]
      exact ⟨fun ⟨⟨hx, hb2, hc⟩, hne⟩ => ⟨(xR, bb), ⟨⟨hx, hb2⟩, hne⟩, c, hc, rfl, rfl, rfl⟩,
             fun ⟨⟨_, _⟩, ⟨⟨hx, hb2⟩, hne⟩, _, hc, rfl, rfl, rfl⟩ => ⟨⟨hx, hb2, hc⟩, hne⟩⟩
    rw [hfilt, Finset.card_biUnion]
    · simp only [Finset.card_map, Finset.sum_const, smul_eq_mul]
      congr 1
      have hsplit : (AR ×ˢ B2).filter (fun q =>
          w2R q.1 + w2 i * (if q.2.1 then 1 else 0) + w2 j * (if q.2.2 then 1 else 0) ≠ 0 ∧
          aR q.1 + a i * (if q.2.1 then 1 else 0) + a j * (if q.2.2 then 1 else 0) = t) =
          AR.biUnion (fun xR => (B2.filter (fun bb =>
            w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0 ∧
            aR xR + a i * (if bb.1 then 1 else 0) + a j * (if bb.2 then 1 else 0) = t)).map
            ⟨fun bb => (xR, bb), fun b1 b2 h => by simpa using h⟩) := by
        ext ⟨xR, bb⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.coeFn_mk, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, hb2⟩, hne⟩ => ⟨xR, hx, bb, ⟨hb2, hne⟩, rfl, rfl⟩,
               fun ⟨_, hx, _, ⟨hb2, hne⟩, rfl, rfl⟩ => ⟨⟨hx, hb2⟩, hne⟩⟩
      rw [hsplit, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro xR _; simp
      · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩; exact hne (congr_arg Prod.fst h).symm
    · intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
      apply hne; exact Prod.ext (congr_arg Prod.fst h).symm (congr_arg (fun z => z.2.1) h).symm
  rw [hG_eq, hS_eq]
  suffices hmain :
      5 * (∑ xR ∈ AR, (B2.filter (fun bb =>
        w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0 ∧
        aR xR + a i * (if bb.1 then 1 else 0) + a j * (if bb.2 then 1 else 0) = t)).card) ≤
      3 * (∑ xR ∈ AR, (B2.filter (fun bb =>
        w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0)).card) by
    calc 5 * ((∑ xR ∈ AR, _) * AC.card) = (5 * ∑ xR ∈ AR, _) * AC.card := by ring
      _ ≤ (3 * ∑ xR ∈ AR, _) * AC.card := Nat.mul_le_mul_right _ hmain
      _ = 3 * ((∑ xR ∈ AR, _) * AC.card) := by ring
  have hw2_R : ∀ x ∈ R, w2 x = 1 ∨ w2 x = -1 := by
    intro x hx
    have hxS : x ∈ S2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    rcases hw2 x with h | h | h
    · right; exact h
    · exact absurd h (mem_vecSupp.mp hxS)
    · left; exact h
  have hAR_part : ∀ xR ∈ AR, ∃ d ∈ Finset.range (S2.card - 1), w2R xR = (d : ℝ) - (qRest : ℝ) := by
    intro xR hxR
    have hxRm := mem_boolCubeOn.mp hxR
    let d := (Finset.univ.filter (fun x : {x : Fin n // x ∈ R} =>
      (w2 x.1 = 1 ∧ xR x = 1) ∨ (w2 x.1 = -1 ∧ xR x = 0))).card
    refine ⟨d, Finset.mem_range.mpr ?_, ?_⟩
    · have hle : d ≤ Fintype.card {x : Fin n // x ∈ R} := Finset.card_filter_le _ _
      rw [Fintype.card_coe, hR_card] at hle; omega
    · have h1 : ∀ x : {x : Fin n // x ∈ R},
          w2 x.1 * xR x + (if w2 x.1 = -1 then (1 : ℝ) else 0) =
          if (w2 x.1 = 1 ∧ xR x = 1) ∨ (w2 x.1 = -1 ∧ xR x = 0) then 1 else 0 := by
        intro x
        rcases hw2_R x.1 x.2 with hpos | hneg <;> rcases hxRm x with h0 | h1
        · simp only [hpos, h0, mul_zero, add_zero]; norm_num
        · simp only [hpos, h1, mul_one]; norm_num
        · simp only [hneg, h0, mul_zero, zero_add]; norm_num
        · simp only [hneg, h1, mul_one]; norm_num
      have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => h1 x)
      rw [Finset.sum_add_distrib] at hsum
      have hq : (∑ x : {x : Fin n // x ∈ R}, if w2 x.1 = -1 then (1 : ℝ) else 0) = (qRest : ℝ) := by
        rw [Finset.sum_boole]; congr 1
        apply Finset.card_bij (fun x _ => x.1)
        · intro x hx; rw [Finset.mem_filter] at hx; exact Finset.mem_filter.mpr ⟨x.2, hx.2⟩
        · intro x1 _ x2 _ h; exact Subtype.ext h
        · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩
      have hd_eq : (∑ x : {x : Fin n // x ∈ R},
          if (w2 x.1 = 1 ∧ xR x = 1) ∨ (w2 x.1 = -1 ∧ xR x = 0) then (1 : ℝ) else 0) = (d : ℝ) := by
        rw [Finset.sum_boole]
      dsimp only [w2R]; linarith
  let sameDiag : Bool := decide (a i + a j = 0)
  have hpart_AR : AR = (Finset.range (S2.card - 1)).biUnion
      (fun d => AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))) := by
    ext xR; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hxR => let ⟨d, hd, hwd⟩ := hAR_part xR hxR; ⟨d, hd, hxR, hwd⟩, fun ⟨_, _, hxR, _⟩ => hxR⟩
  have hdisj_d : ∀ d1 ∈ Finset.range (S2.card - 1), ∀ d2 ∈ Finset.range (S2.card - 1), d1 ≠ d2 →
      Disjoint (AR.filter (fun xR => w2R xR = (d1 : ℝ) - (qRest : ℝ)))
               (AR.filter (fun xR => w2R xR = (d2 : ℝ) - (qRest : ℝ))) := by
    intro d1 _ d2 _ hne; rw [Finset.disjoint_left]
    intro xR h1 h2; simp only [Finset.mem_filter] at h1 h2
    have : (d1 : ℝ) = (d2 : ℝ) := by linarith
    exact hne (by exact_mod_cast this)
  have hsum_G : (∑ xR ∈ AR, (B2.filter (fun bb =>
        w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0)).card) =
      ∑ d ∈ Finset.range (S2.card - 1), (S2.card - 2).choose d * fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj := by
    conv_lhs => rw [hpart_AR]
    rw [Finset.sum_biUnion hdisj_d]
    apply Finset.sum_congr rfl; intro d _
    calc ∑ xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)),
            (B2.filter (fun bb => w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0)).card
        = ∑ _xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj := by
            apply Finset.sum_congr rfl; intro xR hxR
            have hwd : w2R xR = (((d : ℤ) - (qRest : ℤ) : ℤ) : ℝ) := by
              rw [(Finset.mem_filter.mp hxR).2]; push_cast; ring
            rw [hwd, ← hwi_real, ← hwj_real]; exact fiber2_G_card ((d : ℤ) - (qRest : ℤ)) wi wj
      _ = (AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))).card * fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (S2.card - 2).choose d * fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj := by
            rw [← hR_card]; congr 1; exact sign_vec_subset_dot_card R w2 hw2_R d
  have hsum_S : (∑ xR ∈ AR, (B2.filter (fun bb =>
        w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0 ∧
        aR xR + a i * (if bb.1 then 1 else 0) + a j * (if bb.2 then 1 else 0) = t)).card) ≤
      ∑ d ∈ Finset.range (S2.card - 1), (S2.card - 2).choose d * fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag := by
    conv_lhs => rw [hpart_AR]
    rw [Finset.sum_biUnion hdisj_d]
    apply Finset.sum_le_sum; intro d _
    calc ∑ xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)),
            (B2.filter (fun bb =>
              w2R xR + w2 i * (if bb.1 then 1 else 0) + w2 j * (if bb.2 then 1 else 0) ≠ 0 ∧
              aR xR + a i * (if bb.1 then 1 else 0) + a j * (if bb.2 then 1 else 0) = t)).card
        ≤ ∑ _xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag := by
            apply Finset.sum_le_sum; intro xR hxR
            have hwd : w2R xR = (((d : ℤ) - (qRest : ℤ) : ℤ) : ℝ) := by
              rw [(Finset.mem_filter.mp hxR).2]; push_cast; ring
            rw [hwd, ← hwi_real, ← hwj_real]
            exact fiber2_S_card_le ((d : ℤ) - (qRest : ℤ)) wi wj (aR xR) (a i) (a j) t hai haj
      _ = (AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))).card * fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (S2.card - 2).choose d * fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag := by
            rw [← hR_card]; congr 1; exact sign_vec_subset_dot_card R w2 hw2_R d
  rw [hsum_G]
  have hcert := two_coord_fiber_cert (S2.card, (negSupp w2).card) hp wi hwi_mem wj hwj_mem sameDiag (by cases sameDiag <;> simp)
  dsimp only at hcert
  have hqRest_le_R : qRest ≤ R.card := Finset.card_filter_le _ _
  have hqRest_eq : (negSupp w2).card - ((if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0)) = qRest := by omega
  rcases hcert with h1 | h2 | h3
  · omega
  · omega
  · rw [hqRest_eq, foldl_range_add_eq_sum, foldl_range_add_eq_sum] at h3
    calc 5 * (∑ xR ∈ AR, _) ≤ 5 * (∑ d ∈ Finset.range (S2.card - 1), (S2.card - 2).choose d * fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag) :=
            Nat.mul_le_mul_left 5 hsum_S
      _ ≤ 3 * (∑ d ∈ Finset.range (S2.card - 1), (S2.card - 2).choose d * fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj) := h3

/-! ### 2. `s' = 4` Immediate Closure -/

theorem cond_density_s4_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2) (hdv : dot v2 v = 0)
    (c2 : ℝ) (w2 : Fin n → ℝ) (hc2 : c2 ≠ 0) (hw2 : IsSignVec w2) (hv2_eq : v2 = c2 • w2)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    (ha_ne : (fun i => if i ∈ vecSupp w2 then v i else 0) ≠ 0)
    (c_u : ℝ) (wu : Fin n → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun i => if i ∈ vecSupp w2 then 0 else v i) = c_u • wu)
    (hs4 : (vecSupp wu).card = 4) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  let S2 := vecSupp w2
  let a : Fin n → ℝ := fun i => if i ∈ S2 then v i else 0
  have hdot_v2 : ∀ b, dot v2 b ≠ 0 ↔ dot w2 b ≠ 0 := fun b => by
    have hlin : dot v2 b = c2 * dot w2 b := by
      rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hlin]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hc2 h⟩
  have hG_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    congr 1; ext b; simp [hdot_v2]
  have hS_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card := by
    congr 1; ext b; simp [hdot_v2]
  rw [hG_eq, hS_eq]
  have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ i ∈ S2, b1 i = b2 i) → (dot w2 b1 ≠ 0 ↔ dot w2 b2 ≠ 0) := by
    intro b1 b2 hEq
    have : dot w2 b1 = dot w2 b2 := by
      unfold dot; apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ S2
      · rw [hEq i hi]
      · have : w2 i = 0 := Classical.byContradiction fun h => hi (mem_vecSupp.mpr h); simp [this]
    rw [this]
  have hfub := fubini_equal_mag_compl_eq S2 (fun b => dot w2 b ≠ 0) hP_dep v c_u wu hcu hwu hu_eq
  rw [hs4] at hfub
  have ha_orth : dot w2 a = 0 := by
    have h1 : dot v2 v = c2 * dot w2 a := by
      rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ S2
      · simp [a, hi]; ring
      · have hw0 : w2 i = 0 := Classical.byContradiction fun h => hi (mem_vecSupp.mpr h)
        simp [a, hi, hw0]
    rw [h1] at hdv; exact (mul_eq_zero.mp hdv).resolve_left hc2
  have ha_supp : ∀ x, x ∉ S2 → a x = 0 := fun x hx => by simp [a, hx]
  obtain ⟨i, j, hiS, hjS, hij, hai, haj⟩ := exists_two_supp_of_dot_zero ha_supp ha_ne ha_orth
  let tVal (k : ℕ) : ℝ := -(c_u * ((k : ℝ) - ((negSupp wu).card : ℝ)))
  let cCnt (k : ℕ) : ℕ := ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = tVal k)).card
  have hsum_le : ∑ k ∈ Finset.range 5, cCnt k ≤
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    have hsub : (Finset.range 5).biUnion (fun k =>
        (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = tVal k)) ⊆
        (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0) := by
      intro b hb; rw [Finset.mem_biUnion] at hb; rcases hb with ⟨_, _, hb⟩
      rw [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, hb.2.1⟩
    calc ∑ k ∈ Finset.range 5, cCnt k
        = ((Finset.range 5).biUnion (fun k =>
            (boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = tVal k))).card := by
          symm; apply Finset.card_biUnion
          intro k1 _ k2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro b h1 h2; simp only [Finset.mem_filter] at h1 h2
          have hteq : tVal k1 = tVal k2 := h1.2.2.symm.trans h2.2.2
          have hlin : c_u * ((k1 : ℝ) - (k2 : ℝ)) = 0 := by dsimp [tVal] at hteq; linarith
          have hsub0 : (k1 : ℝ) - (k2 : ℝ) = 0 := (mul_eq_zero.mp hlin).resolve_left hcu
          have : (k1 : ℝ) = (k2 : ℝ) := by linarith
          exact hne (by exact_mod_cast this)
      _ ≤ ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := Finset.card_le_card hsub
  have hc2_bound : 5 * cCnt 2 ≤ 3 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card :=
    two_coord_fiber_bound_tierABC hw2 hp ha_supp hiS hjS hij hai haj (tVal 2)
  have hG_pos : 0 < ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
    rw [card_boolCubeOn, Fintype.card_fin] at hpart
    have hneg_eq : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
        (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by ext b; simp
    rw [hneg_eq, hG_eq] at hpart
    have hpos : 0 < 2 ^ n := by positivity
    rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hrange5 : ∑ j ∈ Finset.range 5, (4 : ℕ).choose j * cCnt j =
      cCnt 0 + 4 * cCnt 1 + 6 * cCnt 2 + 4 * cCnt 3 + cCnt 4 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have h42 : Nat.choose 4 2 = 6 := by decide
    have h43 : Nat.choose 4 3 = 4 := by decide
    have h44 : Nat.choose 4 4 = 1 := by decide
    have h41 : Nat.choose 4 1 = 4 := by decide
    have h40 : Nat.choose 4 0 = 1 := by decide
    rw [h40, h41, h42, h43, h44]; ring
  have hsum5 : ∑ k ∈ Finset.range 5, cCnt k = cCnt 0 + cCnt 1 + cCnt 2 + cCnt 3 + cCnt 4 := by
    simp [Finset.sum_range_succ]
  have hfub' : 16 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
      cCnt 0 + 4 * cCnt 1 + 6 * cCnt 2 + 4 * cCnt 3 + cCnt 4 := by
    rw [← hrange5]; convert hfub
  omega

end AguilarBinaryControllability
