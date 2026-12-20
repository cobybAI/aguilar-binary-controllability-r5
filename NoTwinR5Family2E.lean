/-
  Aguilar/NoTwinR5Family2E.lean

  Exact 6-bucket binomial joint distribution of `(dot w2 b, dot a0 b)` on `boolCubeOn (Fin n)`,
  plus `decide`-certified strict `< 1/3` conditional density bounds for `s' ∈ {1, 2, 3}` in:
  1. The single-double-magnitude family (`a = c • a0`, one `2` and `≥ 2` entries `±1`, 118 configs).
  2. The equal-magnitude `a` family (`a = c_a • w_a`, `u = c_u • w_u`, `|c_a| ≠ |c_u|`, 112 configs).
-/
import Aguilar.NoTwinR5Family2D

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Exact 6-Bucket Binomial Joint Count (Computational + Bridge) -/

def count6L (npp npm np0 nmp nmm nm0 : ℕ) (w0 a0 : ℤ) (k : ℤ) : ℕ :=
  (List.range (npp + 1)).foldl (fun (acc1 kpp : ℕ) =>
    acc1 + (List.range (npm + 1)).foldl (fun (acc2 kpm : ℕ) =>
      acc2 + (List.range (nmp + 1)).foldl (fun (acc4 kmp : ℕ) =>
        acc4 + (List.range (nmm + 1)).foldl (fun (acc5 kmm : ℕ) =>
          acc5 +
          (if a0 + (kpp : ℤ) - (kpm : ℤ) + (kmp : ℤ) - (kmm : ℤ) = k then
            (npp.choose kpp * npm.choose kpm * nmp.choose kmp * nmm.choose kmm) *
            (List.range (np0 + 1)).foldl (fun (acc3 kp0 : ℕ) =>
              acc3 + (List.range (nm0 + 1)).foldl (fun (acc6 km0 : ℕ) =>
                acc6 +
                (if w0 + (kpp : ℤ) + (kpm : ℤ) + (kp0 : ℤ) - (kmp : ℤ) - (kmm : ℤ) - (km0 : ℤ) ≠ 0 then
                  np0.choose kp0 * nm0.choose km0
                else 0)) 0) 0
          else 0)) 0) 0) 0) 0

def count6G_L (npp npm np0 nmp nmm nm0 : ℕ) (w0 : ℤ) : ℕ :=
  (List.range (npp + 1)).foldl (fun (acc1 kpp : ℕ) =>
    acc1 + (List.range (npm + 1)).foldl (fun (acc2 kpm : ℕ) =>
      acc2 + (List.range (np0 + 1)).foldl (fun (acc3 kp0 : ℕ) =>
        acc3 + (List.range (nmp + 1)).foldl (fun (acc4 kmp : ℕ) =>
          acc4 + (List.range (nmm + 1)).foldl (fun (acc5 kmm : ℕ) =>
            acc5 + (List.range (nm0 + 1)).foldl (fun (acc6 km0 : ℕ) =>
              acc6 +
              (if w0 + (kpp : ℤ) + (kpm : ℤ) + (kp0 : ℤ) - (kmp : ℤ) - (kmm : ℤ) - (km0 : ℤ) ≠ 0 then
                npp.choose kpp * npm.choose kpm * np0.choose kp0 *
                nmp.choose kmp * nmm.choose kmm * nm0.choose km0
              else 0)) 0) 0) 0) 0) 0) 0

/-- Generic 6-bucket binomial sum for any predicate `P : ℤ → ℤ → Prop`. -/
noncomputable def count6Pred (npp npm np0 nmp nmm nm0 : ℕ) (w0 a0 : ℤ) (P : ℤ → ℤ → Prop) : ℕ :=
  ∑ kpp ∈ Finset.range (npp + 1), ∑ kpm ∈ Finset.range (npm + 1), ∑ kp0 ∈ Finset.range (np0 + 1),
  ∑ kmp ∈ Finset.range (nmp + 1), ∑ kmm ∈ Finset.range (nmm + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
    if P (w0 + (kpp : ℤ) + (kpm : ℤ) + (kp0 : ℤ) - (kmp : ℤ) - (kmm : ℤ) - (km0 : ℤ))
         (a0 + (kpp : ℤ) - (kpm : ℤ) + (kmp : ℤ) - (kmm : ℤ)) then
      npp.choose kpp * npm.choose kpm * np0.choose kp0 *
      nmp.choose kmp * nmm.choose kmm * nm0.choose km0
    else 0

lemma count6L_eq_pred (npp npm np0 nmp nmm nm0 : ℕ) (w0 a0 k : ℤ) :
    count6L npp npm np0 nmp nmm nm0 w0 a0 k =
    count6Pred npp npm np0 nmp nmm nm0 w0 a0 (fun w a => w ≠ 0 ∧ a = k) := by
  unfold count6L count6Pred
  simp only [foldl_range_add_eq_sum]
  apply Finset.sum_congr rfl; intro kpp _
  apply Finset.sum_congr rfl; intro kpm _
  trans (∑ kmp ∈ Finset.range (nmp + 1), ∑ kmm ∈ Finset.range (nmm + 1),
    ∑ kp0 ∈ Finset.range (np0 + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
      if w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0 ≠ 0 ∧ a0 + (kpp : ℤ) - kpm + kmp - kmm = k then
        npp.choose kpp * npm.choose kpm * np0.choose kp0 * nmp.choose kmp * nmm.choose kmm * nm0.choose km0
      else 0)
  · apply Finset.sum_congr rfl; intro kmp _
    apply Finset.sum_congr rfl; intro kmm _
    by_cases ha : a0 + (kpp : ℤ) - kpm + kmp - kmm = k
    · rw [if_pos ha, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro kp0 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro km0 _
      by_cases hw : w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0 ≠ 0
      · rw [if_pos hw, if_pos ⟨hw, ha⟩]; ring
      · rw [if_neg hw, if_neg (fun h => hw h.1), mul_zero]
    · rw [if_neg ha]; symm
      apply Finset.sum_eq_zero; intro kp0 _
      apply Finset.sum_eq_zero; intro km0 _
      rw [if_neg (fun h => ha h.2)]
  · conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro kmp _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro kmm _
    apply Finset.sum_congr rfl; intro kp0 _
    apply Finset.sum_congr rfl; intro km0 _
    split_ifs <;> rfl

lemma count6G_L_eq_pred (npp npm np0 nmp nmm nm0 : ℕ) (w0 : ℤ) :
    count6G_L npp npm np0 nmp nmm nm0 w0 =
    count6Pred npp npm np0 nmp nmm nm0 w0 0 (fun w _ => w ≠ 0) := by
  unfold count6G_L count6Pred
  simp only [foldl_range_add_eq_sum]
  repeat (apply Finset.sum_congr rfl; intro _ _)
  split_ifs <;> rfl

/-- Pascal's identity for weighted binomial sums. -/
private lemma sum_choose_succ (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * f k =
    ∑ k ∈ Finset.range (m + 1), m.choose k * (f k + f (k + 1)) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul]
  have h1 : ∑ k ∈ Finset.range (m + 1), (m + 1).choose (k + 1) * f (k + 1) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * f (k + 1) +
      ∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [Nat.choose_succ_succ, add_mul]
  rw [h1]
  have h2 : ∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * f (k + 1) + f 0 =
      ∑ k ∈ Finset.range (m + 1), m.choose k * f k := by
    have hsplit : ∑ k ∈ Finset.range (m + 1), m.choose (k + 1) * f (k + 1) =
        ∑ k ∈ Finset.range m, m.choose (k + 1) * f (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    rw [hsplit, Finset.sum_range_succ' (fun k => m.choose k * f k) m]; simp [Nat.choose_zero_right]
  have h3 : ∑ k ∈ Finset.range (m + 1), m.choose k * (f k + f (k + 1)) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * f k +
      ∑ k ∈ Finset.range (m + 1), m.choose k * f (k + 1) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  omega

/-- Induction on `S : Finset (Fin n)`: exact count of `{b ∈ boolCubeOn S | P (w0 + ∑ w_x b_x) (a0 + ∑ a_x b_x)}`. -/
lemma six_bucket_subset_card {n : ℕ} (S : Finset (Fin n)) (w a : Fin n → ℤ)
    (hw : ∀ x ∈ S, w x = 1 ∨ w x = -1)
    (ha : ∀ x ∈ S, a x = 1 ∨ a x = 0 ∨ a x = -1) :
    ∀ (w0 a0 : ℤ) (P : ℤ → ℤ → Prop),
    ((boolCubeOn {x : Fin n // x ∈ S}).filter (fun b =>
      P (w0 + ∑ x : {x : Fin n // x ∈ S}, w x.1 * (if b x = 1 then 1 else 0))
        (a0 + ∑ x : {x : Fin n // x ∈ S}, a x.1 * (if b x = 1 then 1 else 0)))).card =
    count6Pred
      (S.filter (fun x => w x = 1 ∧ a x = 1)).card
      (S.filter (fun x => w x = 1 ∧ a x = -1)).card
      (S.filter (fun x => w x = 1 ∧ a x = 0)).card
      (S.filter (fun x => w x = -1 ∧ a x = 1)).card
      (S.filter (fun x => w x = -1 ∧ a x = -1)).card
      (S.filter (fun x => w x = -1 ∧ a x = 0)).card
      w0 a0 P := by
  induction S using Finset.induction_on with
  | empty =>
    intro w0 a0 P
    have hcard1 : (boolCubeOn {x : Fin n // x ∈ (∅ : Finset (Fin n))}).card = 1 := by
      rw [card_boolCubeOn]; simp
    have huniq : boolCubeOn {x : Fin n // x ∈ (∅ : Finset (Fin n))} = {fun _ => 0} := by
      ext b; simp only [mem_boolCubeOn, Finset.mem_singleton]
      constructor
      · intro _; ext ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
      · intro hb ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
    rw [huniq]
    simp only [Finset.filter_singleton, Finset.filter_empty, Finset.card_empty,
      count6Pred, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_self, mul_one, Int.ofNat_zero, add_zero, sub_zero,
      Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs <;> simp
  | @insert y S hy ih =>
    intro w0 a0 P
    have hwS : ∀ x ∈ S, w x = 1 ∨ w x = -1 := fun x hx => hw x (Finset.mem_insert_of_mem hx)
    have haS : ∀ x ∈ S, a x = 1 ∨ a x = 0 ∨ a x = -1 := fun x hx => ha x (Finset.mem_insert_of_mem hx)
    -- Split boolCubeOn (insert y S) by b y = 0 vs b y = 1
    let Q (b : {x : Fin n // x ∈ insert y S} → ℝ) : Prop :=
      P (w0 + ∑ x : {x : Fin n // x ∈ insert y S}, w x.1 * (if b x = 1 then 1 else 0))
        (a0 + ∑ x : {x : Fin n // x ∈ insert y S}, a x.1 * (if b x = 1 then 1 else 0))
    have hsplit : ((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).card =
        ((boolCubeOn {x : Fin n // x ∈ S}).filter (fun b =>
          P (w0 + ∑ x : {x : Fin n // x ∈ S}, w x.1 * (if b x = 1 then 1 else 0))
            (a0 + ∑ x : {x : Fin n // x ∈ S}, a x.1 * (if b x = 1 then 1 else 0)))).card +
        ((boolCubeOn {x : Fin n // x ∈ S}).filter (fun b =>
          P (w0 + w y + ∑ x : {x : Fin n // x ∈ S}, w x.1 * (if b x = 1 then 1 else 0))
            (a0 + a y + ∑ x : {x : Fin n // x ∈ S}, a x.1 * (if b x = 1 then 1 else 0)))).card := by
      let ySub : {x : Fin n // x ∈ insert y S} := ⟨y, Finset.mem_insert_self y S⟩
      have hpart : ((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).card =
          (((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).filter (fun b => b ySub = 0)).card +
          (((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).filter (fun b => b ySub = 1)).card := by
        have hdisj : Disjoint
            (((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).filter (fun b => b ySub = 0))
            (((boolCubeOn {x : Fin n // x ∈ insert y S}).filter Q).filter (fun b => b ySub = 1)) := by
          rw [Finset.disjoint_left]; intro b h0 h1
          rw [Finset.mem_filter] at h0 h1; linarith [h0.2, h1.2]
        rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext b
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hb; rcases mem_boolCubeOn.mp hb.1 ySub with h0 | h1
          · exact Or.inl ⟨hb, h0⟩
          · exact Or.inr ⟨hb, h1⟩
        · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      rw [hpart]; congr 1
      · -- b y = 0 bijection
        apply Finset.card_bij (fun b _ x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        · intro b hb; rw [Finset.mem_filter, Finset.mem_filter] at hb
          refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1.1 _), ?_⟩
          have hsum_eq : ∀ f : Fin n → ℤ,
              (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if b x = 1 then 1 else 0)) =
              (∑ x : {x : Fin n // x ∈ S}, f x.1 * (if b ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = 1 then 1 else 0)) := by
            intro f
            have h1 : (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if b x = 1 then 1 else 0)) =
                f y * (if b ySub = 1 then 1 else 0) +
                ∑ x : {x : Fin n // x ∈ S}, f x.1 * (if b ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = 1 then 1 else 0) := by
              -- Use sum_insert on Finset
              have hl : (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if b x = 1 then 1 else 0)) =
                  ∑ x ∈ insert y S, (if h : x ∈ insert y S then f x * (if b ⟨x, h⟩ = 1 then 1 else 0) else 0) := by
                rw [← Finset.sum_attach (insert y S)]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
              rw [hl, Finset.sum_insert hy, dif_pos (Finset.mem_insert_self y S)]
              congr 1; rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro x _
              simp [Finset.mem_insert_of_mem x.2]
            rw [h1, hb.2]; simp
          have hQ := hb.1.2; dsimp only [Q] at hQ; rwa [hsum_eq w, hsum_eq a] at hQ
        · intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_filter] at hb1 hb2; ext ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hb1.2.trans hb2.2.symm
          · exact congr_fun heq ⟨x, hxS⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          let ext0 : {x : Fin n // x ∈ insert y S} → ℝ := fun x =>
            if hx : x.1 ∈ S then b ⟨x.1, hx⟩ else 0
          have hext0_y : ext0 ySub = 0 := by dsimp [ext0, ySub]; rw [dif_neg hy]
          have hext0_S : ∀ x : {x : Fin n // x ∈ S}, ext0 ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = b x :=
            fun x => by dsimp [ext0]; rw [dif_pos x.2]
          have hsum_eq : ∀ f : Fin n → ℤ,
              (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if ext0 x = 1 then 1 else 0)) =
              (∑ x : {x : Fin n // x ∈ S}, f x.1 * (if b x = 1 then 1 else 0)) := by
            intro f
            have hl : (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if ext0 x = 1 then 1 else 0)) =
                ∑ x ∈ insert y S, (if h : x ∈ insert y S then f x * (if ext0 ⟨x, h⟩ = 1 then 1 else 0) else 0) := by
              rw [← Finset.sum_attach (insert y S)]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [hl, Finset.sum_insert hy, dif_pos (Finset.mem_insert_self y S)]
            have hy0 : ext0 ⟨y, Finset.mem_insert_self y S⟩ = 0 := hext0_y
            rw [hy0]; simp only [zero_ne_one, ↓reduceIte, mul_zero, zero_add]
            rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_insert_of_mem x.2), hext0_S x]
          refine ⟨ext0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [ext0]; split_ifs with hxS; exact mem_boolCubeOn.mp hb.1 ⟨x.1, hxS⟩; exact Or.inl rfl),
            by dsimp only [Q]; rw [hsum_eq w, hsum_eq a]; exact hb.2⟩, hext0_y⟩, funext hext0_S⟩
      · -- b y = 1 bijection
        apply Finset.card_bij (fun b _ x => b ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        · intro b hb; rw [Finset.mem_filter, Finset.mem_filter] at hb
          refine Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => mem_boolCubeOn.mp hb.1.1 _), ?_⟩
          have hsum_eq : ∀ f : Fin n → ℤ,
              (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if b x = 1 then 1 else 0)) =
              f y + (∑ x : {x : Fin n // x ∈ S}, f x.1 * (if b ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = 1 then 1 else 0)) := by
            intro f
            have hl : (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if b x = 1 then 1 else 0)) =
                ∑ x ∈ insert y S, (if h : x ∈ insert y S then f x * (if b ⟨x, h⟩ = 1 then 1 else 0) else 0) := by
              rw [← Finset.sum_attach (insert y S)]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [hl, Finset.sum_insert hy, dif_pos (Finset.mem_insert_self y S)]
            have hy1 : b ⟨y, Finset.mem_insert_self y S⟩ = 1 := hb.2
            rw [hy1]; simp only [↓reduceIte, mul_one]; congr 1
            rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro x _
            simp [Finset.mem_insert_of_mem x.2]
          have hQ := hb.1.2; dsimp only [Q] at hQ
          rw [hsum_eq w, hsum_eq a] at hQ
          rwa [add_assoc, add_assoc]
        · intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_filter] at hb1 hb2; ext ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hb1.2.trans hb2.2.symm
          · exact congr_fun heq ⟨x, hxS⟩
        · intro b hb; rw [Finset.mem_filter] at hb
          let ext1 : {x : Fin n // x ∈ insert y S} → ℝ := fun x =>
            if hx : x.1 ∈ S then b ⟨x.1, hx⟩ else 1
          have hext1_y : ext1 ySub = 1 := by dsimp [ext1, ySub]; rw [dif_neg hy]
          have hext1_S : ∀ x : {x : Fin n // x ∈ S}, ext1 ⟨x.1, Finset.mem_insert_of_mem x.2⟩ = b x :=
            fun x => by dsimp [ext1]; rw [dif_pos x.2]
          have hsum_eq : ∀ f : Fin n → ℤ,
              (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if ext1 x = 1 then 1 else 0)) =
              f y + (∑ x : {x : Fin n // x ∈ S}, f x.1 * (if b x = 1 then 1 else 0)) := by
            intro f
            have hl : (∑ x : {x : Fin n // x ∈ insert y S}, f x.1 * (if ext1 x = 1 then 1 else 0)) =
                ∑ x ∈ insert y S, (if h : x ∈ insert y S then f x * (if ext1 ⟨x, h⟩ = 1 then 1 else 0) else 0) := by
              rw [← Finset.sum_attach (insert y S)]; apply Finset.sum_congr rfl; intro x _; simp [x.2]
            rw [hl, Finset.sum_insert hy, dif_pos (Finset.mem_insert_self y S)]
            have hy1 : ext1 ⟨y, Finset.mem_insert_self y S⟩ = 1 := hext1_y
            rw [hy1]; simp only [↓reduceIte, mul_one]; congr 1
            rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro x _
            rw [dif_pos (Finset.mem_insert_of_mem x.2), hext1_S x]
          refine ⟨ext1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_boolCubeOn.mpr (fun x => by
            dsimp [ext1]; split_ifs with hxS; exact mem_boolCubeOn.mp hb.1 ⟨x.1, hxS⟩; exact Or.inr rfl),
            by dsimp only [Q]; rw [hsum_eq w, hsum_eq a, ← add_assoc, ← add_assoc]; exact hb.2⟩, hext1_y⟩, funext hext1_S⟩
    rw [hsplit, ih hwS haS w0 a0 P, ih hwS haS (w0 + w y) (a0 + a y) P]
    -- Apply Pascal's identity to whichever of the 6 buckets y belongs to!
    have hfilt_ins : ∀ (p : Fin n → Prop) [DecidablePred p],
        ((insert y S).filter p).card = (S.filter p).card + if p y then 1 else 0 := fun p _ => by
      by_cases hp : p y
      · rw [Finset.filter_insert, if_pos hp, if_pos hp,
            Finset.card_insert_of_notMem (fun h => hy (Finset.mem_filter.mp h).1)]
      · rw [Finset.filter_insert, if_neg hp, if_neg hp, add_zero]
    rw [hfilt_ins, hfilt_ins, hfilt_ins, hfilt_ins, hfilt_ins, hfilt_ins]
    set npp := (S.filter (fun x => w x = 1 ∧ a x = 1)).card
    set npm := (S.filter (fun x => w x = 1 ∧ a x = -1)).card
    set np0 := (S.filter (fun x => w x = 1 ∧ a x = 0)).card
    set nmp := (S.filter (fun x => w x = -1 ∧ a x = 1)).card
    set nmm := (S.filter (fun x => w x = -1 ∧ a x = -1)).card
    set nm0 := (S.filter (fun x => w x = -1 ∧ a x = 0)).card
    rcases hw y (Finset.mem_insert_self y S) with hwy | hwy <;>
    rcases ha y (Finset.mem_insert_self y S) with hay | hay | hay <;>
    simp only [hwy, hay, and_self, and_false, false_and, ↓reduceIte, add_zero,
      show (1 : ℤ) ≠ -1 by decide, show (-1 : ℤ) ≠ 1 by decide,
      show (1 : ℤ) ≠ 0 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (-1 : ℤ) ≠ 0 by decide, show (0 : ℤ) ≠ -1 by decide]
    · -- (1, 1): increment npp
      symm; unfold count6Pred
      rw [show (∑ kpp ∈ Finset.range (npp + 1 + 1), _) =
          ∑ kpp ∈ Finset.range (npp + 2), (npp + 1).choose kpp *
            (∑ kpm ∈ Finset.range (npm + 1), ∑ kp0 ∈ Finset.range (np0 + 1),
             ∑ kmp ∈ Finset.range (nmp + 1), ∑ kmm ∈ Finset.range (nmm + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
               if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
                 npm.choose kpm * np0.choose kp0 * nmp.choose kmp * nmm.choose kmm * nm0.choose km0
               else 0) from by
        apply Finset.sum_congr rfl; intro kpp _
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro kpm _
        apply Finset.sum_congr rfl; intro kp0 _; apply Finset.sum_congr rfl; intro kmp _
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _
        split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro kpp _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kpm _; apply Finset.sum_congr rfl; intro kp0 _
        apply Finset.sum_congr rfl; intro kmp _; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro kpp _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kpm _; apply Finset.sum_congr rfl; intro kp0 _
        apply Finset.sum_congr rfl; intro kmp _; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + ((kpp : ℤ) + 1) + kpm + kp0 - kmp - kmm - km0 = w0 + 1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring,
            show a0 + ((kpp : ℤ) + 1) - kpm + kmp - kmm = a0 + 1 + kpp - kpm + kmp - kmm by ring]
        split_ifs <;> ring
    · -- (1, 0): increment np0
      symm; unfold count6Pred
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpp _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpm _
      rw [show (∑ kp0 ∈ Finset.range (np0 + 1 + 1), _) =
          ∑ kp0 ∈ Finset.range (np0 + 2), (np0 + 1).choose kp0 *
            (∑ kmp ∈ Finset.range (nmp + 1), ∑ kmm ∈ Finset.range (nmm + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
               if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
                 npp.choose kpp * npm.choose kpm * nmp.choose kmp * nmm.choose kmm * nm0.choose km0
               else 0) from by
        apply Finset.sum_congr rfl; intro kp0 _
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro kmp _
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _
        split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro kp0 _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kmp _; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro kp0 _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kmp _; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + (kpp : ℤ) + kpm + (kp0 + 1) - kmp - kmm - km0 = w0 + 1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring]
        split_ifs <;> ring
    · -- (1, -1): increment npm
      symm; unfold count6Pred
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpp _
      rw [show (∑ kpm ∈ Finset.range (npm + 1 + 1), _) =
          ∑ kpm ∈ Finset.range (npm + 2), (npm + 1).choose kpm *
            (∑ kp0 ∈ Finset.range (np0 + 1), ∑ kmp ∈ Finset.range (nmp + 1),
             ∑ kmm ∈ Finset.range (nmm + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
               if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
                 npp.choose kpp * np0.choose kp0 * nmp.choose kmp * nmm.choose kmm * nm0.choose km0
               else 0) from by
        apply Finset.sum_congr rfl; intro kpm _
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro kp0 _
        apply Finset.sum_congr rfl; intro kmp _; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro kpm _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kp0 _; apply Finset.sum_congr rfl; intro kmp _
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _
        split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro kpm _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kp0 _; apply Finset.sum_congr rfl; intro kmp _
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + (kpp : ℤ) + (kpm + 1) + kp0 - kmp - kmm - km0 = w0 + 1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring,
            show a0 + (kpp : ℤ) - (kpm + 1) + kmp - kmm = a0 + -1 + kpp - kpm + kmp - kmm by ring]
        split_ifs <;> ring
    · -- (-1, 1): increment nmp
      symm; unfold count6Pred
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpp _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpm _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kp0 _
      rw [show (∑ kmp ∈ Finset.range (nmp + 1 + 1), _) =
          ∑ kmp ∈ Finset.range (nmp + 2), (nmp + 1).choose kmp *
            (∑ kmm ∈ Finset.range (nmm + 1), ∑ km0 ∈ Finset.range (nm0 + 1),
               if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
                 npp.choose kpp * npm.choose kpm * np0.choose kp0 * nmm.choose kmm * nm0.choose km0
               else 0) from by
        apply Finset.sum_congr rfl; intro kmp _
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro kmm _
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro kmp _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _
        split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro kmp _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro kmm _; apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + (kpp : ℤ) + kpm + kp0 - (kmp + 1) - kmm - km0 = w0 + -1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring,
            show a0 + (kpp : ℤ) - kpm + (kmp + 1) - kmm = a0 + 1 + kpp - kpm + kmp - kmm by ring]
        split_ifs <;> ring
    · -- (-1, 0): increment nm0
      symm; unfold count6Pred
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpp _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpm _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kp0 _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kmp _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kmm _
      rw [show (∑ km0 ∈ Finset.range (nm0 + 1 + 1), _) =
          ∑ km0 ∈ Finset.range (nm0 + 2), (nm0 + 1).choose km0 *
            (if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
               npp.choose kpp * npm.choose kpm * np0.choose kp0 * nmp.choose kmp * nmm.choose kmm
             else 0) from by
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - (km0 + 1) = w0 + -1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring]
        split_ifs <;> ring
    · -- (-1, -1): increment nmm
      symm; unfold count6Pred
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpp _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kpm _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kp0 _
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro kmp _
      rw [show (∑ kmm ∈ Finset.range (nmm + 1 + 1), _) =
          ∑ kmm ∈ Finset.range (nmm + 2), (nmm + 1).choose kmm *
            (∑ km0 ∈ Finset.range (nm0 + 1),
               if P (w0 + (kpp : ℤ) + kpm + kp0 - kmp - kmm - km0) (a0 + (kpp : ℤ) - kpm + kmp - kmm) then
                 npp.choose kpp * npm.choose kpm * np0.choose kp0 * nmp.choose kmp * nm0.choose km0
               else 0) from by
        apply Finset.sum_congr rfl; intro kmm _
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring]
      rw [sum_choose_succ]; simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro kmm _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro km0 _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro kmm _; simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro km0 _; push_cast
        rw [show w0 + (kpp : ℤ) + kpm + kp0 - kmp - (kmm + 1) - km0 = w0 + -1 + kpp + kpm + kp0 - kmp - kmm - km0 by ring,
            show a0 + (kpp : ℤ) - kpm + kmp - (kmm + 1) = a0 + -1 + kpp - kpm + kmp - kmm by ring]
        split_ifs <;> ring

end AguilarBinaryControllability
