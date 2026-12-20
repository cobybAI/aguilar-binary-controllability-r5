/-
  Aguilar/NoTwinR5Family2A.lean

  Core Fubini convolution identity and universal 2-coordinate & 3-coordinate
  fiberwise bounds on `G_2 = {b ∈ {0,1}^n | w_2 · b ≠ 0}` for Tier A, B, C
  sign vectors `w_2`.
-/
import Aguilar.NoTwinR5Part2

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Exact Fubini Convolution Identity for Equal-Magnitude Complement -/

theorem fubini_equal_mag_compl_eq {n : ℕ} (U : Finset (Fin n))
    (P : (Fin n → ℝ) → Prop)
    (hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ i ∈ U, b1 i = b2 i) → (P b1 ↔ P b2))
    (v : Fin n → ℝ) (c_u : ℝ) (wu : Fin n → ℝ)
    (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun i => if i ∈ U then 0 else v i) = c_u • wu) :
    2 ^ (vecSupp wu).card *
      ((boolCubeOn (Fin n)).filter (fun b => P b ∧ dot v b = 0)).card =
    ∑ j ∈ Finset.range ((vecSupp wu).card + 1),
      (vecSupp wu).card.choose j *
        ((boolCubeOn (Fin n)).filter (fun b =>
          P b ∧ dot (fun i => if i ∈ U then v i else 0) b =
            -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card := by
  let a : Fin n → ℝ := fun i => if i ∈ U then v i else 0
  let u : Fin n → ℝ := fun i => if i ∈ U then 0 else v i
  have hu_eq' : u = c_u • wu := hu_eq
  have hv_split : ∀ b : Fin n → ℝ, dot v b = dot a b + dot u b := by
    intro b; simp only [dot, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ U <;> simp [a, u, hi]
  let projU : (Fin n → ℝ) → ({i : Fin n // i ∈ U} → ℝ) := fun b i => b i.1
  let projC : (Fin n → ℝ) → ({i : Fin n // i ∉ U} → ℝ) := fun b i => b i.1
  let merge : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ) → (Fin n → ℝ) :=
    fun p i => if hi : i ∈ U then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  let AU := boolCubeOn {i : Fin n // i ∈ U}
  let AC := boolCubeOn {i : Fin n // i ∉ U}
  have hmerge_mem : ∀ p ∈ AU ×ˢ AC, merge p ∈ boolCubeOn (Fin n) := by
    intro p hp; rw [Finset.mem_product] at hp; rw [mem_boolCubeOn]; intro i
    by_cases hi : i ∈ U
    · simp only [merge, hi, dif_pos]; exact mem_boolCubeOn.mp hp.1 ⟨i, hi⟩
    · simp only [merge, hi, dif_neg]; exact mem_boolCubeOn.mp hp.2 ⟨i, hi⟩
  have hmerge_bij : ∀ (Q : (Fin n → ℝ) → Prop),
      ((boolCubeOn (Fin n)).filter Q).card = ((AU ×ˢ AC).filter (fun p => Q (merge p))).card := by
    intro Q
    apply Finset.card_bij (fun b _ => (projU b, projC b))
    · intro b hb
      rw [Finset.mem_filter] at hb; rw [Finset.mem_filter, Finset.mem_product]
      have hmeq : merge (projU b, projC b) = b := by
        ext i; by_cases hi : i ∈ U <;> simp [merge, projU, projC, hi]
      refine ⟨⟨?_, ?_⟩, by rw [hmeq]; exact hb.2⟩
      · rw [mem_boolCubeOn]; intro i; exact mem_boolCubeOn.mp hb.1 i.1
      · rw [mem_boolCubeOn]; intro i; exact mem_boolCubeOn.mp hb.1 i.1
    · intro b1 _ b2 _ heq
      have h1 := congr_arg Prod.fst heq; have h2 := congr_arg Prod.snd heq
      ext i; by_cases hi : i ∈ U
      · exact congr_fun h1 ⟨i, hi⟩
      · exact congr_fun h2 ⟨i, hi⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨merge p, Finset.mem_filter.mpr ⟨hmerge_mem p (Finset.mem_product.mpr hp.1), hp.2⟩, ?_⟩
      ext i <;> simp [projU, projC, merge, i.2]
  have hAU_pos : 0 < AU.card := by rw [card_boolCubeOn]; positivity
  have hprod_eq : AU.card * AC.card = 2 ^ n := by
    rw [card_boolCubeOn, card_boolCubeOn, ← pow_add]
    have hsum : Fintype.card {i : Fin n // i ∈ U} + Fintype.card {i : Fin n // i ∉ U} = n := by
      rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      exact Nat.add_sub_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ U)
    rw [hsum]
  have hu_ind : ∀ p : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ),
      dot u (merge p) = dot u (merge (0, p.2)) := by
    intro p; unfold dot; apply Finset.sum_congr rfl; intro i _
    by_cases hi : i ∈ U <;> simp [u, merge, hi]
  have ha_ind : ∀ p : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ),
      dot a (merge p) = dot a (merge (p.1, 0)) := by
    intro p; unfold dot; apply Finset.sum_congr rfl; intro i _
    by_cases hi : i ∈ U <;> simp [a, merge, hi]
  have hP_ind : ∀ p : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ),
      P (merge p) ↔ P (merge (p.1, 0)) := by
    intro p; apply hP_dep; intro i hi; simp [merge, hi]
  -- Exact slice count of `u` on `AC`
  have hu_slice_AC : ∀ t : ℝ,
      2 ^ (vecSupp wu).card * (AC.filter (fun y => dot u (merge (0, y)) = t)).card =
      if h : ∃ j : ℕ, j ≤ (vecSupp wu).card ∧
          t = c_u * ((j : ℝ) - ((negSupp wu).card : ℝ)) then
        (vecSupp wu).card.choose (Classical.choose h) * AC.card
      else 0 := by
    intro t
    have hfull : ((boolCubeOn (Fin n)).filter (fun b => dot u b = t)).card =
        AU.card * (AC.filter (fun y => dot u (merge (0, y)) = t)).card := by
      rw [hmerge_bij]
      have hfilt : (AU ×ˢ AC).filter (fun p => dot u (merge p) = t) =
          AU ×ˢ (AC.filter (fun y => dot u (merge (0, y)) = t)) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_product, hu_ind]; tauto
      rw [hfilt, Finset.card_product]
    have hlin : ∀ b, dot u b = c_u * dot wu b := fun b => by
      rw [hu_eq']; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hscale : (boolCubeOn (Fin n)).filter (fun b => dot u b = t) =
        (boolCubeOn (Fin n)).filter (fun b => dot wu b = t / c_u) := by
      ext b; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
      · rw [hlin] at hd; field_simp [hcu]; linarith
      · rw [hlin, hd]; field_simp [hcu]
    have hsc := equal_mag_slice_card hwu (t / c_u)
    rw [Fintype.card_fin] at hsc
    have hsu_le : (vecSupp wu).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (vecSupp wu)
    have hpow : 2 ^ (vecSupp wu).card * 2 ^ (n - (vecSupp wu).card) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hsu_le]
    split_ifs with h1
    · have h2 : ∃ k : ℕ, t / c_u + ((negSupp wu).card : ℝ) = (k : ℝ) := by
        rcases h1 with ⟨j, _, hj⟩
        refine ⟨j, ?_⟩
        rw [hj]; field_simp [hcu]
      rw [dif_pos h2] at hsc
      have hj_eq : Classical.choose h1 = Classical.choose h2 := by
        have e1 := (Classical.choose_spec h1).2
        have e2 := Classical.choose_spec h2
        have e1' : t / c_u = (((Classical.choose h1 : ℕ) : ℝ) - ((negSupp wu).card : ℝ)) := by
          field_simp [hcu]; linarith [e1]
        have hr : ((Classical.choose h1 : ℕ) : ℝ) = ((Classical.choose h2 : ℕ) : ℝ) := by linarith
        exact_mod_cast hr
      rw [hj_eq]
      apply Nat.eq_of_mul_eq_mul_left hAU_pos
      calc AU.card * (2 ^ (vecSupp wu).card * (AC.filter (fun y => dot u (merge (0, y)) = t)).card)
          = 2 ^ (vecSupp wu).card * (AU.card * (AC.filter (fun y => dot u (merge (0, y)) = t)).card) := by ring
        _ = 2 ^ (vecSupp wu).card * ((boolCubeOn (Fin n)).filter (fun b => dot u b = t)).card := by rw [← hfull]
        _ = 2 ^ (vecSupp wu).card * ((boolCubeOn (Fin n)).filter (fun b => dot wu b = t / c_u)).card := by rw [hscale]
        _ = 2 ^ (vecSupp wu).card * ((vecSupp wu).card.choose (Classical.choose h2) * 2 ^ (n - (vecSupp wu).card)) := by rw [hsc]
        _ = (vecSupp wu).card.choose (Classical.choose h2) * (2 ^ (vecSupp wu).card * 2 ^ (n - (vecSupp wu).card)) := by ring
        _ = (vecSupp wu).card.choose (Classical.choose h2) * (AU.card * AC.card) := by rw [hpow, ← hprod_eq]
        _ = AU.card * ((vecSupp wu).card.choose (Classical.choose h2) * AC.card) := by ring
    · have hzero_wu : ((boolCubeOn (Fin n)).filter (fun b => dot wu b = t / c_u)).card = 0 := by
        rw [hsc]
        split_ifs with h2
        · set k := Classical.choose h2
          have hk_gt : (vecSupp wu).card < k := Nat.lt_of_not_le fun hle => by
            apply h1
            refine ⟨k, hle, ?_⟩
            have e2 := Classical.choose_spec h2
            have : t / c_u = (k : ℝ) - ((negSupp wu).card : ℝ) := by linarith
            field_simp [hcu] at this; linarith
          rw [Nat.choose_eq_zero_of_lt hk_gt, zero_mul]
        · rfl
      have h0 : AU.card * (AC.filter (fun y => dot u (merge (0, y)) = t)).card = 0 := by
        rw [← hfull, hscale, hzero_wu]
      have hcard0 : (AC.filter (fun y => dot u (merge (0, y)) = t)).card = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Nat.ne_of_gt hAU_pos)
      rw [hcard0, mul_zero]
  -- Expand LHS by summing over x ∈ AU with P (merge (x, 0))
  have hLHS : ((boolCubeOn (Fin n)).filter (fun b => P b ∧ dot v b = 0)).card =
      ∑ x ∈ AU.filter (fun x => P (merge (x, 0))),
        (AC.filter (fun y => dot u (merge (0, y)) = -dot a (merge (x, 0)))).card := by
    have hb1 : ((boolCubeOn (Fin n)).filter (fun b => P b ∧ dot v b = 0)).card =
        ((AU ×ˢ AC).filter (fun p => P (merge p) ∧ dot v (merge p) = 0)).card := by
      convert hmerge_bij (fun b => P b ∧ dot v b = 0)
    rw [hb1]
    have hsplit_filt : (AU ×ˢ AC).filter (fun p => P (merge p) ∧ dot v (merge p) = 0) =
        (AU.filter (fun x => P (merge (x, 0)))).biUnion (fun x =>
          (AC.filter (fun y => dot u (merge (0, y)) = -dot a (merge (x, 0)))).map
            ⟨fun y => (x, y), fun y1 y2 h => by simpa using h⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hP, hv0⟩
        refine ⟨x, ⟨hx, (hP_ind (x, y)).mp hP⟩, y, ⟨hy, ?_⟩, rfl, rfl⟩
        have h1 := hv_split (merge (x, y))
        rw [hv0, ha_ind, hu_ind] at h1; linarith
      · rintro ⟨x', ⟨hx', hPx'⟩, y', ⟨hy', hu0⟩, rfl, rfl⟩
        refine ⟨⟨hx', hy'⟩, (hP_ind (x', y')).mpr hPx', ?_⟩
        rw [hv_split, ha_ind, hu_ind, hu0]; linarith
    rw [hsplit_filt, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro x _; simp
    · intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (congr_arg Prod.fst heq).symm
  rw [hLHS, Finset.mul_sum]
  have hRHS_term : ∀ j ∈ Finset.range ((vecSupp wu).card + 1),
      ((boolCubeOn (Fin n)).filter (fun b =>
        P b ∧ dot a b = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card =
      (AU.filter (fun x => P (merge (x, 0)) ∧
        dot a (merge (x, 0)) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card * AC.card := by
    intro j _
    have hbj : ((boolCubeOn (Fin n)).filter (fun b =>
        P b ∧ dot a b = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card =
      ((AU ×ˢ AC).filter (fun p =>
        P (merge p) ∧ dot a (merge p) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card := by
      convert hmerge_bij (fun b => P b ∧ dot a b = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))
    rw [hbj]
    have hfilt : (AU ×ˢ AC).filter (fun p => P (merge p) ∧
        dot a (merge p) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ)))) =
        (AU.filter (fun x => P (merge (x, 0)) ∧
          dot a (merge (x, 0)) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))) ×ˢ AC := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, hP_ind, ha_ind]; tauto
    rw [hfilt, Finset.card_product]
  trans (∑ x ∈ AU.filter (fun x => P (merge (x, 0))),
      ∑ j ∈ Finset.range ((vecSupp wu).card + 1),
        if dot a (merge (x, 0)) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))) then
          (vecSupp wu).card.choose j * AC.card
        else 0)
  · apply Finset.sum_congr rfl
    intro x _
    rw [hu_slice_AC (-dot a (merge (x, 0)))]
    split_ifs with hex
    · set j0 := Classical.choose hex
      have hj0_le : j0 ≤ (vecSupp wu).card := (Classical.choose_spec hex).1
      have hj0_eq : dot a (merge (x, 0)) = -(c_u * ((j0 : ℝ) - ((negSupp wu).card : ℝ))) := by
        linarith [(Classical.choose_spec hex).2]
      rw [Finset.sum_eq_single j0]
      · simp [hj0_eq]
      · intro j hj hne
        rw [if_neg]
        intro heq
        have hlin : c_u * ((j : ℝ) - (j0 : ℝ)) = 0 := by linarith
        have hsub : (j : ℝ) - (j0 : ℝ) = 0 := (mul_eq_zero.mp hlin).resolve_left hcu
        have : (j : ℝ) = (j0 : ℝ) := by linarith
        exact hne (by exact_mod_cast this)
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro heq
      apply hex
      exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), by linarith⟩
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hRHS_term j hj]
    have hsum_ite : (∑ x ∈ AU.filter (fun x => P (merge (x, 0))),
        if dot a (merge (x, 0)) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))) then
          (vecSupp wu).card.choose j * AC.card
        else 0) =
      ((AU.filter (fun x => P (merge (x, 0)))).filter
        (fun x => dot a (merge (x, 0)) = -(c_u * ((j : ℝ) - ((negSupp wu).card : ℝ))))).card *
        ((vecSupp wu).card.choose j * AC.card) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    rw [hsum_ite, Finset.filter_filter]
    ring

/-! ### 2. Universal 2-Coordinate Fiberwise Certificate (`5 * |slice ∩ G2| ≤ 3 * |G2|`) -/

def fiber2G (base wi wj : ℤ) : ℕ :=
  (if base ≠ 0 then 1 else 0) +
  (if base + wi ≠ 0 then 1 else 0) +
  (if base + wj ≠ 0 then 1 else 0) +
  (if base + wi + wj ≠ 0 then 1 else 0)

def fiber2Max1 (base wi wj : ℤ) (sameDiag : Bool) : ℕ :=
  let g00 := if base ≠ 0 then 1 else 0
  let g10 := if base + wi ≠ 0 then 1 else 0
  let g01 := if base + wj ≠ 0 then 1 else 0
  let g11 := if base + wi + wj ≠ 0 then 1 else 0
  if sameDiag then max (g00 + g11) (max g10 g01)
  else max (g10 + g01) (max g00 g11)

lemma two_coord_fiber_cert :
    ∀ p ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ wi ∈ ([-1, 1] : List ℤ),
    ∀ wj ∈ ([-1, 1] : List ℤ),
    ∀ sameDiag ∈ ([true, false] : List Bool),
      let s := p.1
      let q := p.2
      let nNeg := (if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0)
      let nPos := 2 - nNeg
      nNeg > q ∨ nPos > s - q ∨
      let qRest := q - nNeg
      let totG := (List.range (s - 1)).foldl
        (fun acc d => acc + (s - 2).choose d * fiber2G ((d : ℤ) - (qRest : ℤ)) wi wj) 0
      let totM := (List.range (s - 1)).foldl
        (fun acc d => acc + (s - 2).choose d * fiber2Max1 ((d : ℤ) - (qRest : ℤ)) wi wj sameDiag) 0
      5 * totM ≤ 3 * totG := by
  decide

/-! ### 3. Universal 3-Coordinate Fiberwise Certificate for Unequal-Magnitude `a` on `S2` -/

def parts3List : List (List (List ℕ)) := [
  [[0], [1], [2], [3], [4], [5], [6], [7]],
  [[0], [1, 4], [2], [3, 6], [5], [7]],
  [[0, 5], [1], [2, 7], [3], [4], [6]],
  [[0], [1], [2, 4], [3, 5], [6], [7]],
  [[0, 6], [1, 7], [2], [3], [4], [5]],
  [[0], [1], [2], [3, 4], [5], [6], [7]],
  [[0, 7], [1], [2], [3], [4], [5], [6]],
  [[0], [1, 6], [2], [3], [4], [5], [7]],
  [[0], [1], [2, 5], [3], [4], [6], [7]]
]

def bit3G (base wi wj wm : ℤ) (idx : ℕ) : ℕ :=
  let bi : ℤ := if idx % 2 = 1 then 1 else 0
  let bj : ℤ := if (idx / 2) % 2 = 1 then 1 else 0
  let bm : ℤ := if (idx / 4) % 2 = 1 then 1 else 0
  if base + wi * bi + wj * bj + wm * bm ≠ 0 then 1 else 0

def fiber3G (base wi wj wm : ℤ) : ℕ :=
  (List.range 8).foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0

def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def fiber3Top2 (base wi wj wm : ℤ) (part : List (List ℕ)) : ℕ :=
  let counts := part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)
  match sortDesc counts with
  | c1 :: c2 :: _ => c1 + c2
  | [c1] => c1
  | [] => 0

def fiber3Weighted3 (base wi wj wm : ℤ) (part : List (List ℕ)) : ℕ :=
  let counts := part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)
  match sortDesc counts with
  | c1 :: c2 :: c3 :: _ => 2 * c1 + c2 + c3
  | [c1, c2] => 2 * c1 + c2
  | [c1] => 2 * c1
  | [] => 0

lemma three_coord_fiber_cert :
    ∀ p ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ wi ∈ ([-1, 1] : List ℤ),
    ∀ wj ∈ ([-1, 1] : List ℤ),
    ∀ wm ∈ ([-1, 1] : List ℤ),
    ∀ part ∈ parts3List,
      let s := p.1
      let q := p.2
      let nNeg := (if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0) + (if wm = -1 then 1 else 0)
      let nPos := 3 - nNeg
      nNeg > q ∨ nPos > s - q ∨
      let qRest := q - nNeg
      let totG := (List.range (s - 2)).foldl
        (fun acc d => acc + (s - 3).choose d * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm) 0
      let tot2 := (List.range (s - 2)).foldl
        (fun acc d => acc + (s - 3).choose d * fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part) 0
      let tot3 := (List.range (s - 2)).foldl
        (fun acc d => acc + (s - 3).choose d * fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part) 0
      5 * tot2 ≤ 3 * totG ∧ 5 * tot3 ≤ 6 * totG := by
  decide

/-! ### 4. Bridging Binomial-Weighted Sums to `boolCubeOn (Fin n)` -/

lemma sign_vec_subset_dot_card {n : ℕ} (R : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i ∈ R, w i = 1 ∨ w i = -1) (d : ℕ) :
    ((boolCubeOn {i : Fin n // i ∈ R}).filter (fun b =>
      (∑ i : {i : Fin n // i ∈ R}, w i.1 * b i) =
        (d : ℝ) - ((R.filter (fun i => w i = -1)).card : ℝ))).card =
    R.card.choose d := by
  let wR : {i : Fin n // i ∈ R} → ℝ := fun i => w i.1
  have hwR_sign : IsSignVec wR := by
    intro i; rcases hw i.1 i.2 with h1 | hm1
    · right; right; exact h1
    · left; exact hm1
  have hsupp_eq : vecSupp wR = Finset.univ := by
    ext i; simp only [mem_vecSupp, Finset.mem_univ, iff_true, wR]
    rcases hw i.1 i.2 with h1 | hm1 <;> linarith
  have hneg_card : (negSupp wR).card = (R.filter (fun i => w i = -1)).card := by
    apply Finset.card_bij (fun i _ => i.1)
    · intro i hi; simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and, wR] at hi
      exact Finset.mem_filter.mpr ⟨i.2, hi⟩
    · intro i1 _ i2 _ h; exact Subtype.ext h
    · intro i hi; rw [Finset.mem_filter] at hi
      exact ⟨⟨i, hi.1⟩, by simp [negSupp, wR, hi.2], rfl⟩
  have hcard_R : (vecSupp wR).card = R.card := by
    rw [hsupp_eq, Finset.card_univ, Fintype.card_coe]
  have hsc := equal_mag_slice_card hwR_sign ((d : ℝ) - ((R.filter (fun i => w i = -1)).card : ℝ))
  have hdot_eq : ∀ b : {i : Fin n // i ∈ R} → ℝ,
      dot wR b = ∑ i : {i : Fin n // i ∈ R}, w i.1 * b i := fun _ => rfl
  simp_rw [← hdot_eq]
  rw [hsc, hcard_R, hneg_card, Fintype.card_coe, Nat.sub_self, pow_zero]
  have hex : ∃ k : ℕ, (d : ℝ) - ((R.filter (fun i => w i = -1)).card : ℝ) +
      ((R.filter (fun i => w i = -1)).card : ℝ) = (k : ℝ) := ⟨d, by ring⟩
  rw [dif_pos hex, mul_one]
  have hk : Classical.choose hex = d := by
    have hspec := Classical.choose_spec hex
    have : ((Classical.choose hex : ℕ) : ℝ) = (d : ℝ) := by linarith
    exact_mod_cast this
  rw [hk]

end AguilarBinaryControllability
