/-
  Aguilar/NoTwinR5Family2C.lean

  Bridges `three_coord_fiber_cert` from `NoTwinR5Family2A.lean` to `boolCubeOn (Fin n)`,
  proves the dichotomy for unequal-magnitude `a = v|_{S2}` (either a triple in `parts3List`
  or the single-double-magnitude family), and closes `s' ∈ {1, 2, 3}` for the `parts3List` branch.
-/
import Aguilar.NoTwinR5Family2B

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Pure List Lemmas for `sortDesc` -/

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    have hins : ∀ (a : ℕ) (ys : List ℕ), (insertDesc a ys).Perm (a :: ys) := by
      intro a ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys ihy =>
        simp only [insertDesc]
        split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ihy).trans (List.Perm.swap a y ys)
    exact (hins x (sortDesc xs)).trans (List.Perm.cons x ih)

private lemma mem_insertDesc (a : ℕ) (ys : List ℕ) (w : ℕ) :
    w ∈ insertDesc a ys → w = a ∨ w ∈ ys := by
  induction ys with
  | nil => simp [insertDesc]
  | cons u us ihu =>
    simp only [insertDesc]
    split_ifs
    · intro h; rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · intro h; rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr List.mem_cons_self
      · rcases ihu h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')

private lemma sortDesc_sorted (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hins : ∀ (a : ℕ) (ys : List ℕ), ys.Pairwise (· ≥ ·) → (insertDesc a ys).Pairwise (· ≥ ·) := by
      intro a ys hys
      induction ys with
      | nil => exact List.pairwise_singleton _ _
      | cons y ys ihy =>
        simp only [insertDesc]
        have hcons := List.pairwise_cons.mp hys
        split_ifs with hge
        · exact List.pairwise_cons.mpr ⟨fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hge
            · exact le_trans (hcons.1 z hz') hge, hys⟩
        · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hcons.2⟩
          rcases mem_insertDesc a ys z hz with rfl | hz'
          · omega
          · exact hcons.1 z hz'
    exact hins x (sortDesc xs) ih

private lemma le_head_of_sorted_ge {x : ℕ} {xs : List ℕ} (h : (x :: xs).Pairwise (· ≥ ·))
    {y : ℕ} (hy : y ∈ x :: xs) : y ≤ x := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact le_refl _
  · exact (List.pairwise_cons.mp h).1 y hy'

private lemma count_finset_le_filter_length (l : List ℕ) (P : ℕ → Bool)
    (S : Finset ℕ) (hS : ∀ x ∈ S, x < l.length) :
    (S.filter (fun x => P (l.getD x 0) = true)).card ≤ (l.filter P).length := by
  induction l generalizing S with
  | nil =>
    have h0 : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := hS x hx; simp at this
    simp [h0]
  | cons a as ih =>
    let S' : Finset ℕ := (S.erase 0).image (fun x => x - 1)
    have hS' : ∀ y ∈ S', y < as.length := by
      intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_erase] at hx
      have := hS x hx.2; simp at this; omega
    have hcard_S' : (S'.filter (fun y => P (as.getD y 0) = true)).card =
        ((S.erase 0).filter (fun x => P ((a :: as).getD x 0) = true)).card := by
      apply Finset.card_bij (fun y _ => y + 1)
      · intro y hy; rw [Finset.mem_filter] at hy
        rw [Finset.mem_image] at hy
        rcases hy.1 with ⟨x, hx, rfl⟩
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hxeq : x - 1 + 1 = x := by omega
        rw [hxeq, Finset.mem_filter]
        refine ⟨hx, ?_⟩
        cases x with
        | zero => exact absurd rfl hx0
        | succ k => simpa [List.getD] using hy.2
      · intro y1 _ y2 _ h; omega
      · intro x hx; rw [Finset.mem_filter] at hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx.1).1
        refine ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, ?_⟩, by omega⟩
        cases x with
        | zero => exact absurd rfl hx0
        | succ k => simpa [List.getD] using hx.2
    have hih := ih S' hS'
    rw [hcard_S'] at hih
    simp only [List.filter_cons]
    by_cases h0 : 0 ∈ S
    · have hS_eq : S = insert 0 (S.erase 0) := (Finset.insert_erase h0).symm
      conv_lhs => rw [hS_eq, Finset.filter_insert]
      by_cases hPa : P a = true
      · simp only [List.getD_cons_zero, hPa, ↓reduceIte, List.length_cons]
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · have hPaf : P a = false := Bool.eq_false_iff.mpr hPa
        simp only [List.getD_cons_zero, hPaf, Bool.false_eq_true, ↓reduceIte]
        exact hih
    · have her : S.erase 0 = S := Finset.erase_eq_of_notMem h0
      rw [her] at hih
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private lemma top2_bound_of_perm {l s : List ℕ} (hperm : s.Perm l) (hsort : s.Pairwise (· ≥ ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l[i] + l[j] ≤ match s with | c1 :: c2 :: _ => c1 + c2 | [c1] => c1 | [] => 0 := by
  have hlen : s.length = l.length := hperm.length_eq
  have hge2 : 2 ≤ s.length := by
    have : ({i, j} : Finset ℕ).card = 2 := Finset.card_pair hij
    omega
  rcases s with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
  · simp at hge2
  · simp at hge2
  · dsimp only
    have hsort2 : (c2 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    have hle1_i : l[i] ≤ c1 := le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hi))
    have hle1_j : l[j] ≤ c1 := le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hj))
    have hcnt := count_finset_le_filter_length l (fun x => decide (c2 < x)) {i, j} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [(hperm.symm.filter _).length_eq] at hcnt
    have hrest : ((c2 :: rest).filter (fun x => decide (c2 < x))) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
      exact le_head_of_sorted_ge hsort2 hx
    have hle1 : ((c1 :: c2 :: rest).filter (fun x => decide (c2 < x))).length ≤ 1 := by
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    have hcard_eq : (({i, j} : Finset ℕ).filter (fun x => decide (c2 < l.getD x 0) = true)).card =
        (if c2 < l[i] then 1 else 0) + (if c2 < l[j] then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_pair hij]
      simp [List.getD, hi, hj]
    rw [hcard_eq] at hcnt
    split_ifs at hcnt <;> omega

private lemma top1_bound_of_perm {l s : List ℕ} (hperm : s.Perm l) (hsort : s.Pairwise (· ≥ ·))
    {i : ℕ} (hi : i < l.length) :
    l[i] ≤ match s with | c1 :: _ => c1 | [] => 0 := by
  have hlen : s.length = l.length := hperm.length_eq
  rcases s with _ | ⟨c1, rest⟩
  · simp at hlen; omega
  · exact le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hi))

private lemma weighted3_bound_of_perm {l s : List ℕ} (hperm : s.Perm l) (hsort : s.Pairwise (· ≥ ·))
    {i j k : ℕ} (hi : i < l.length) (hj : j < l.length) (hk : k < l.length)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 * l[i] + l[j] + l[k] ≤
      match s with | c1 :: c2 :: c3 :: _ => 2 * c1 + c2 + c3 | [c1, c2] => 2 * c1 + c2 | [c1] => 2 * c1 | [] => 0 := by
  have hlen : s.length = l.length := hperm.length_eq
  have hge3 : 3 ≤ s.length := by
    have : ({i, j, k} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
    omega
  rcases s with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
  · simp at hge3
  · simp at hge3
  · simp at hge3
  · dsimp only
    have hsort2 : (c2 :: c3 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    have hsort3 : (c3 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort2).2
    have hli : l[i] ≤ c1 := le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hi))
    have hlj : l[j] ≤ c1 := le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hj))
    have hlk : l[k] ≤ c1 := le_head_of_sorted_ge hsort (hperm.mem_iff.mpr (List.getElem_mem hk))
    have hcnt : ∀ T : ℕ,
        (if T < l[i] then 1 else 0) + (if T < l[j] then 1 else 0) + (if T < l[k] then 1 else 0) ≤
        ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (T < x))).length := by
      intro T
      have hc := count_finset_le_filter_length l (fun x => decide (T < x)) {i, j, k} (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      rw [(hperm.symm.filter _).length_eq] at hc
      have hcard_eq : (({i, j, k} : Finset ℕ).filter (fun x => decide (T < l.getD x 0) = true)).card =
          (if T < l[i] then 1 else 0) + (if T < l[j] then 1 else 0) + (if T < l[k] then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
        simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk,
          Option.getD_some, decide_eq_true_eq]
        ring
      rw [← hcard_eq]; exact hc
    have hgt2 : ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (c2 < x))).length ≤ 1 := by
      have hrest : ((c2 :: c3 :: rest).filter (fun x => decide (c2 < x))) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
        exact le_head_of_sorted_ge hsort2 hx
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    have hgt3 : ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (c3 < x))).length ≤ 2 := by
      have hrest : ((c3 :: rest).filter (fun x => decide (c3 < x))) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
        exact le_head_of_sorted_ge hsort3 hx
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    have h2 := le_trans (hcnt c2) hgt2
    have h3 := le_trans (hcnt c3) hgt3
    split_ifs at h2 h3 <;> omega

/-! ### 2. Exact 3-Coordinate Partition Dichotomy on `{0,1}^3` -/

def val3 (ai aj am : ℝ) (idx : ℕ) : ℝ :=
  ai * (if idx % 2 = 1 then 1 else 0) +
  aj * (if (idx / 2) % 2 = 1 then 1 else 0) +
  am * (if (idx / 4) % 2 = 1 then 1 else 0)

def ExactPart3 (ai aj am : ℝ) (part : List (List ℕ)) : Prop :=
  (∀ idx < 8, ∃ k, ∃ hk : k < part.length, idx ∈ part[k]'hk) ∧
  (∀ k (hk : k < part.length), ∀ x ∈ part[k]'hk, ∀ y ∈ part[k]'hk, val3 ai aj am x = val3 ai aj am y) ∧
  (∀ k1 k2 (hk1 : k1 < part.length) (hk2 : k2 < part.length), k1 ≠ k2 →
    ∀ x ∈ part[k1]'hk1, ∀ y ∈ part[k2]'hk2, val3 ai aj am x ≠ val3 ai aj am y)

private lemma parts3List_covers :
    ∀ part ∈ parts3List, ∀ idx ∈ List.range 8, ∃ k ∈ List.range part.length, idx ∈ part.getD k [] := by
  decide

private lemma parts3List_nodup :
    ∀ part ∈ parts3List, ∀ cls ∈ part, cls.Nodup := by
  decide

private lemma exactPart3_of_clsVal (ai aj am : ℝ) (part : List (List ℕ)) (hpart : part ∈ parts3List)
    (clsVal : List ℝ) (hlen : clsVal.length = part.length)
    (hnodup : clsVal.Nodup)
    (hmatch : ∀ k (hk : k < part.length), ∀ x ∈ part[k]'hk, val3 ai aj am x = clsVal[k]'(hlen ▸ hk)) :
    ExactPart3 ai aj am part := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx hidx
    obtain ⟨k, hk_mem, hmem⟩ := parts3List_covers part hpart idx (List.mem_range.mpr hidx)
    have hk : k < part.length := List.mem_range.mp hk_mem
    refine ⟨k, hk, ?_⟩
    simpa [List.getD, hk] using hmem
  · intro k hk x hx y hy
    rw [hmatch k hk x hx, hmatch k hk y hy]
  · intro k1 k2 hk1 hk2 hne x hx y hy
    rw [hmatch k1 hk1 x hx, hmatch k2 hk2 y hy]
    intro heq
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact hne this

private lemma nodup_of_ne_pairs : ∀ (l : List ℝ),
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi ≠ l[j]'hj) → l.Nodup := by
  intro l h
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h i j hi hj hlt heq
  · exact h j i hj hi hgt heq.symm

set_option maxHeartbeats 1200000 in
/-- Any triple `(ai, aj, am)` with `ai, aj, am ≠ 0` and `|ai| ≠ |aj|` either matches one of
the 9 partitions in `parts3List` OR satisfies `(|aj| = 2|ai| ∧ |am| = |ai|)` or `(|ai| = 2|aj| ∧ |am| = |aj|)`. -/
lemma triple_exact_part3_or_double {ai aj am : ℝ}
    (hai : ai ≠ 0) (haj : aj ≠ 0) (ham : am ≠ 0)
    (hne : ai ≠ aj) (hsum : ai + aj ≠ 0) :
    (∃ part ∈ parts3List, ExactPart3 ai aj am part) ∨
    ((|aj| = 2 * |ai| ∧ |am| = |ai|) ∨ (|ai| = 2 * |aj| ∧ |am| = |aj|)) := by
  by_cases h1 : |aj| = 2 * |ai| ∧ |am| = |ai|
  · exact Or.inr (Or.inl h1)
  · by_cases h2 : |ai| = 2 * |aj| ∧ |am| = |aj|
    · exact Or.inr (Or.inr h2)
    · left
      have hno2a : ¬ (aj = 2 * ai ∧ am = ai) := fun ⟨ha, hb⟩ => h1 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb]⟩
      have hno2b : ¬ (aj = 2 * ai ∧ am = -ai) := fun ⟨ha, hb⟩ => h1 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb, abs_neg]⟩
      have hno2c : ¬ (aj = -2 * ai ∧ am = ai) := fun ⟨ha, hb⟩ => h1 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb]⟩
      have hno2d : ¬ (aj = -2 * ai ∧ am = -ai) := fun ⟨ha, hb⟩ => h1 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb, abs_neg]⟩
      have hno2e : ¬ (ai = 2 * aj ∧ am = aj) := fun ⟨ha, hb⟩ => h2 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb]⟩
      have hno2f : ¬ (ai = 2 * aj ∧ am = -aj) := fun ⟨ha, hb⟩ => h2 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb, abs_neg]⟩
      have hno2g : ¬ (ai = -2 * aj ∧ am = aj) := fun ⟨ha, hb⟩ => h2 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb]⟩
      have hno2h : ¬ (ai = -2 * aj ∧ am = -aj) := fun ⟨ha, hb⟩ => h2 ⟨by rw [ha, abs_mul]; norm_num, by rw [hb, abs_neg]⟩
      by_cases c1 : am = ai
      · refine ⟨[[0], [1, 4], [2], [3, 6], [5], [7]], by simp [parts3List],
          exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
            [0, ai, aj, ai + aj, 2 * ai, 2 * ai + aj] rfl ?_ ?_⟩
        · apply nodup_of_ne_pairs; intro i j hi hj hlt
          simp only [List.length_cons, List.length_nil] at hi hj
          interval_cases i <;> interval_cases j <;> try omega
          all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
          all_goals first | exact hai (by linarith) | exact haj (by linarith)
                          | exact hne (by linarith) | exact hsum (by linarith)
                          | exact hno2a ⟨by linarith, c1⟩ | exact hno2c ⟨by linarith, c1⟩
        · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
          interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
            List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
            rcases hx with rfl | rfl <;> simp [val3, c1] <;> ring
      · by_cases c2 : am = -ai
        · refine ⟨[[0, 5], [1], [2, 7], [3], [4], [6]], by simp [parts3List],
            exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
              [0, ai, aj, ai + aj, -ai, aj - ai] rfl ?_ ?_⟩
          · apply nodup_of_ne_pairs; intro i j hi hj hlt
            simp only [List.length_cons, List.length_nil] at hi hj
            interval_cases i <;> interval_cases j <;> try omega
            all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
            all_goals first | exact hai (by linarith) | exact haj (by linarith)
                            | exact hne (by linarith) | exact hsum (by linarith)
                            | exact hno2b ⟨by linarith, c2⟩ | exact hno2d ⟨by linarith, c2⟩
          · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
            interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
              List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
              rcases hx with rfl | rfl <;> simp [val3, c2] <;> ring
        · by_cases c3 : am = aj
          · refine ⟨[[0], [1], [2, 4], [3, 5], [6], [7]], by simp [parts3List],
              exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                [0, ai, aj, ai + aj, 2 * aj, ai + 2 * aj] rfl ?_ ?_⟩
            · apply nodup_of_ne_pairs; intro i j hi hj hlt
              simp only [List.length_cons, List.length_nil] at hi hj
              interval_cases i <;> interval_cases j <;> try omega
              all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
              all_goals first | exact hai (by linarith) | exact haj (by linarith)
                              | exact hne (by linarith) | exact hsum (by linarith)
                              | exact hno2e ⟨by linarith, c3⟩ | exact hno2g ⟨by linarith, c3⟩
            · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
              interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                rcases hx with rfl | rfl <;> simp [val3, c3] <;> ring
          · by_cases c4 : am = -aj
            · refine ⟨[[0, 6], [1, 7], [2], [3], [4], [5]], by simp [parts3List],
                exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                  [0, ai, aj, ai + aj, -aj, ai - aj] rfl ?_ ?_⟩
              · apply nodup_of_ne_pairs; intro i j hi hj hlt
                simp only [List.length_cons, List.length_nil] at hi hj
                interval_cases i <;> interval_cases j <;> try omega
                all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                | exact hne (by linarith) | exact hsum (by linarith)
                                | exact hno2f ⟨by linarith, c4⟩ | exact hno2h ⟨by linarith, c4⟩
              · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                  List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                  rcases hx with rfl | rfl <;> simp [val3, c4] <;> ring
            · by_cases c5 : am = ai + aj
              · refine ⟨[[0], [1], [2], [3, 4], [5], [6], [7]], by simp [parts3List],
                  exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                    [0, ai, aj, ai + aj, 2 * ai + aj, ai + 2 * aj, 2 * ai + 2 * aj] rfl ?_ ?_⟩
                · apply nodup_of_ne_pairs; intro i j hi hj hlt
                  simp only [List.length_cons, List.length_nil] at hi hj
                  interval_cases i <;> interval_cases j <;> try omega
                  all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                  all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                  | exact hne (by linarith) | exact hsum (by linarith)
                                  | exact c1 (by linarith) | exact c2 (by linarith)
                                  | exact c3 (by linarith) | exact c4 (by linarith)
                · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                  interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                    List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                    rcases hx with rfl | rfl <;> simp [val3, c5] <;> ring
              · by_cases c6 : am = -(ai + aj)
                · refine ⟨[[0, 7], [1], [2], [3], [4], [5], [6]], by simp [parts3List],
                    exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                      [0, ai, aj, ai + aj, -(ai + aj), -aj, -ai] rfl ?_ ?_⟩
                  · apply nodup_of_ne_pairs; intro i j hi hj hlt
                    simp only [List.length_cons, List.length_nil] at hi hj
                    interval_cases i <;> interval_cases j <;> try omega
                    all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                    all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                    | exact hne (by linarith) | exact hsum (by linarith)
                                    | exact c1 (by linarith) | exact c2 (by linarith)
                                    | exact c3 (by linarith) | exact c4 (by linarith)
                  · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                    interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                      List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                      rcases hx with rfl | rfl <;> simp [val3, c6] <;> ring
                · by_cases c7 : am = ai - aj
                  · refine ⟨[[0], [1, 6], [2], [3], [4], [5], [7]], by simp [parts3List],
                      exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                        [0, ai, aj, ai + aj, ai - aj, 2 * ai - aj, 2 * ai] rfl ?_ ?_⟩
                    · apply nodup_of_ne_pairs; intro i j hi hj hlt
                      simp only [List.length_cons, List.length_nil] at hi hj
                      interval_cases i <;> interval_cases j <;> try omega
                      all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                      all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                      | exact hne (by linarith) | exact hsum (by linarith)
                                      | exact c1 (by linarith) | exact c2 (by linarith)
                                      | exact c3 (by linarith) | exact c4 (by linarith)
                    · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                      interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                        List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                        rcases hx with rfl | rfl <;> simp [val3, c7] <;> ring
                  · by_cases c8 : am = aj - ai
                    · refine ⟨[[0], [1], [2, 5], [3], [4], [6], [7]], by simp [parts3List],
                        exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                          [0, ai, aj, ai + aj, aj - ai, 2 * aj - ai, 2 * aj] rfl ?_ ?_⟩
                      · apply nodup_of_ne_pairs; intro i j hi hj hlt
                        simp only [List.length_cons, List.length_nil] at hi hj
                        interval_cases i <;> interval_cases j <;> try omega
                        all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                        all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                        | exact hne (by linarith) | exact hsum (by linarith)
                                        | exact c1 (by linarith) | exact c2 (by linarith)
                                        | exact c3 (by linarith) | exact c4 (by linarith)
                      · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                        interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                          List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                          rcases hx with rfl | rfl <;> simp [val3, c8] <;> ring
                    · refine ⟨[[0], [1], [2], [3], [4], [5], [6], [7]], by simp [parts3List],
                        exactPart3_of_clsVal ai aj am _ (by simp [parts3List])
                          [0, ai, aj, ai + aj, am, ai + am, aj + am, ai + aj + am] rfl ?_ ?_⟩
                      · apply nodup_of_ne_pairs; intro i j hi hj hlt
                        simp only [List.length_cons, List.length_nil] at hi hj
                        interval_cases i <;> interval_cases j <;> try omega
                        all_goals simp only [List.getElem_cons_zero, List.getElem_cons_succ]; intro heq
                        all_goals first | exact hai (by linarith) | exact haj (by linarith)
                                        | exact ham (by linarith)
                                        | exact hne (by linarith) | exact hsum (by linarith)
                                        | exact c1 (by linarith) | exact c2 (by linarith)
                                        | exact c3 (by linarith) | exact c4 (by linarith)
                                        | exact c5 (by linarith) | exact c6 (by linarith)
                                        | exact c7 (by linarith) | exact c8 (by linarith)
                      · intro k hk x hx; simp only [List.length_cons, List.length_nil] at hk
                        interval_cases k <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ,
                          List.mem_cons, List.not_mem_nil, or_false] at hx ⊢ <;>
                          subst hx <;> simp [val3] <;> ring

/-- Full dichotomy for unequal-magnitude `a` supported on `S2` with `dot w2 a = 0`. -/
lemma uneq_a_dichotomy {n : ℕ} {w2 a : Fin n → ℝ}
    (hw2 : IsSignVec w2) (ha_supp : ∀ x, x ∉ vecSupp w2 → a x = 0)
    (horth : dot w2 a = 0)
    (huneq : ∃ i j : Fin n, a i ≠ 0 ∧ a j ≠ 0 ∧ a i ≠ a j ∧ a i + a j ≠ 0) :
    (∃ i j m : Fin n, ∃ part ∈ parts3List,
      i ∈ vecSupp w2 ∧ j ∈ vecSupp w2 ∧ m ∈ vecSupp w2 ∧
      i ≠ j ∧ m ≠ i ∧ m ≠ j ∧ ExactPart3 (a i) (a j) (a m) part) ∨
    (∃ (c : ℝ) (j : Fin n), c ≠ 0 ∧ j ∈ vecSupp w2 ∧ a j = 2 * c ∧
      (∀ x ∈ vecSupp w2, x ≠ j → a x = 0 ∨ a x = c ∨ a x = -c) ∧
      2 ≤ (((vecSupp w2).erase j).filter (fun x => a x ≠ 0)).card) := by
  obtain ⟨i, j, hai, haj, hne, hsum⟩ := huneq
  have hij : i ≠ j := fun h => hne (by rw [h])
  obtain ⟨m, hiS, hjS, hmS, hmi, hmj, ham⟩ :=
    exists_three_supp_of_uneq_dot_zero hw2 ha_supp horth hij hai haj hne hsum
  by_cases hex : ∃ i' j' m' : Fin n, ∃ part ∈ parts3List,
      i' ∈ vecSupp w2 ∧ j' ∈ vecSupp w2 ∧ m' ∈ vecSupp w2 ∧
      i' ≠ j' ∧ m' ≠ i' ∧ m' ≠ j' ∧ ExactPart3 (a i') (a j') (a m') part
  · exact Or.inl hex
  · right
    have hno : ∀ (i' j' m' : Fin n), i' ∈ vecSupp w2 → j' ∈ vecSupp w2 → m' ∈ vecSupp w2 →
        i' ≠ j' → m' ≠ i' → m' ≠ j' → a i' ≠ 0 → a j' ≠ 0 → a m' ≠ 0 →
        a i' ≠ a j' → a i' + a j' ≠ 0 →
        (|a j'| = 2 * |a i'| ∧ |a m'| = |a i'|) ∨ (|a i'| = 2 * |a j'| ∧ |a m'| = |a j'|) := by
      intro i' j' m' hi' hj' hm' hij' hmi' hmj' hai' haj' ham' hne' hsum'
      rcases triple_exact_part3_or_double hai' haj' ham' hne' hsum' with ⟨p, hp, hep⟩ | hd
      · exact absurd ⟨i', j', m', p, hp, hi', hj', hm', hij', hmi', hmj', hep⟩ hex
      · exact hd
    have hmk : ∀ (u v w : Fin n), u ∈ vecSupp w2 → v ∈ vecSupp w2 → w ∈ vecSupp w2 →
        u ≠ v → w ≠ u → w ≠ v → a u ≠ 0 → a v ≠ 0 → a w ≠ 0 →
        a u ≠ a v → a u + a v ≠ 0 →
        |a v| = 2 * |a u| →
        ∃ (c : ℝ) (j0 : Fin n), c ≠ 0 ∧ j0 ∈ vecSupp w2 ∧ a j0 = 2 * c ∧
          (∀ x ∈ vecSupp w2, x ≠ j0 → a x = 0 ∨ a x = c ∨ a x = -c) ∧
          2 ≤ (((vecSupp w2).erase j0).filter (fun x => a x ≠ 0)).card := by
      intro u v w hu hv hw huv hwu hwv hau hav haw hne' hsum' habs_v
      refine ⟨a v / 2, v, div_ne_zero hav (by norm_num), hv, by ring, ?_, ?_⟩
      · intro x hxS hxv
        by_cases hax : a x = 0
        · left; exact hax
        · right
          have habs_x : |a x| = |a u| := by
            by_cases hxu : x = u
            · rw [hxu]
            · rcases hno u v x hu hv hxS huv hxu hxv hau hav hax hne' hsum' with ⟨_, hx1⟩ | ⟨hcontra, _⟩
              · exact hx1
              · have : 0 < |a u| := abs_pos.mpr hau
                linarith
          have habs_c : |a x| = |a v / 2| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs_v, habs_x]; ring
          exact abs_eq_abs.mp habs_c
      · have hpair : ({u, w} : Finset (Fin n)) ⊆ ((vecSupp w2).erase v).filter (fun x => a x ≠ 0) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_erase]
          rcases hx with rfl | rfl
          · exact ⟨⟨huv, hu⟩, hau⟩
          · exact ⟨⟨hwv, hw⟩, haw⟩
        have h2 : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair hwu.symm
        calc 2 = ({u, w} : Finset (Fin n)).card := h2.symm
          _ ≤ (((vecSupp w2).erase v).filter (fun x => a x ≠ 0)).card := Finset.card_le_card hpair
    rcases hno i j m hiS hjS hmS hij hmi hmj hai haj ham hne hsum with ⟨habs_j, _⟩ | ⟨habs_i, _⟩
    · exact hmk i j m hiS hjS hmS hij hmi hmj hai haj ham hne hsum habs_j
    · exact hmk j i m hjS hiS hmS hij.symm hmj hmi haj hai ham hne.symm (fun h => hsum (by linarith)) habs_i

end AguilarBinaryControllability
