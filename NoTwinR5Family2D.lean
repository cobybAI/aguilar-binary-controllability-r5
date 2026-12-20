/-
  Aguilar/NoTwinR5Family2D.lean

  Bridges `three_coord_fiber_cert` (from `NoTwinR5Family2A.lean`) to `boolCubeOn (Fin n)`
  via `ExactPart3` (from `NoTwinR5Family2C.lean`), and closes `s' ∈ {1, 2, 3}` for the
  `parts3List` branch of unequal-magnitude `a = v|_{S2}`.
-/
import Aguilar.NoTwinR5Family2C

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Local `sortDesc` Top-1 / Top-2 / Weighted-3 Bounds -/

private lemma sortDesc_perm' (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih =>
    have hins : ∀ (a : ℕ) (ys : List ℕ), (insertDesc a ys).Perm (a :: ys) := by
      intro a ys; induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys ihy =>
        simp only [insertDesc]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ihy).trans (List.Perm.swap a y ys)
    exact (hins x (sortDesc xs)).trans (List.Perm.cons x ih)

private lemma mem_insertDesc' (a : ℕ) (ys : List ℕ) (w : ℕ) :
    w ∈ insertDesc a ys → w = a ∨ w ∈ ys := by
  induction ys with
  | nil => simp [insertDesc]
  | cons u us ihu =>
    simp only [insertDesc]; split_ifs
    · intro h; rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr h'
    · intro h; rcases List.mem_cons.mp h with rfl | h'
      · exact Or.inr List.mem_cons_self
      · rcases ihu h' with rfl | h''
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h'')

private lemma sortDesc_sorted' (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hins : ∀ (a : ℕ) (ys : List ℕ), ys.Pairwise (· ≥ ·) → (insertDesc a ys).Pairwise (· ≥ ·) := by
      intro a ys hys; induction ys with
      | nil => exact List.pairwise_singleton _ _
      | cons y ys ihy =>
        simp only [insertDesc]; have hcons := List.pairwise_cons.mp hys
        split_ifs with hge
        · exact List.pairwise_cons.mpr ⟨fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hge
            · exact le_trans (hcons.1 z hz') hge, hys⟩
        · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ihy hcons.2⟩
          rcases mem_insertDesc' a ys z hz with rfl | hz'
          · omega
          · exact hcons.1 z hz'
    exact hins x (sortDesc xs) ih

private lemma le_head_of_sorted_ge' {x : ℕ} {xs : List ℕ} (h : (x :: xs).Pairwise (· ≥ ·))
    {y : ℕ} (hy : y ∈ x :: xs) : y ≤ x := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact le_refl _
  · exact (List.pairwise_cons.mp h).1 y hy'

private lemma count_finset_le_filter_length' (l : List ℕ) (P : ℕ → Bool)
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
      rw [Finset.mem_erase] at hx; have := hS x hx.2; simp at this; omega
    have hcard_S' : (S'.filter (fun y => P (as.getD y 0) = true)).card =
        ((S.erase 0).filter (fun x => P ((a :: as).getD x 0) = true)).card := by
      apply Finset.card_bij (fun y _ => y + 1)
      · intro y hy; rw [Finset.mem_filter] at hy; rw [Finset.mem_image] at hy
        rcases hy.1 with ⟨x, hx, rfl⟩
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hxeq : x - 1 + 1 = x := by omega
        rw [hxeq, Finset.mem_filter]; refine ⟨hx, ?_⟩
        cases x with | zero => exact absurd rfl hx0 | succ k => simpa [List.getD] using hy.2
      · intro y1 _ y2 _ h; omega
      · intro x hx; rw [Finset.mem_filter] at hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx.1).1
        refine ⟨x - 1, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, ?_⟩, by omega⟩
        cases x with | zero => exact absurd rfl hx0 | succ k => simpa [List.getD] using hx.2
    have hih := ih S' hS'
    rw [hcard_S'] at hih
    simp only [List.filter_cons]
    by_cases h0 : 0 ∈ S
    · have hS_eq : S = insert 0 (S.erase 0) := (Finset.insert_erase h0).symm
      conv_lhs => rw [hS_eq, Finset.filter_insert]
      by_cases hPa : P a = true
      · simp only [List.getD_cons_zero, hPa, ↓reduceIte, List.length_cons]
        rw [Finset.card_insert_of_notMem (by simp)]; omega
      · have hPaf : P a = false := Bool.eq_false_iff.mpr hPa
        simp only [List.getD_cons_zero, hPaf, Bool.false_eq_true, ↓reduceIte]; exact hih
    · rw [Finset.erase_eq_of_notMem h0] at hih
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private lemma top1_le_top2 {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ match sortDesc l with | c1 :: c2 :: _ => c1 + c2 | [c1] => c1 | [] => 0 := by
  have hperm := sortDesc_perm' l
  have hsort := sortDesc_sorted' l
  have hlen := hperm.length_eq
  rcases hs : sortDesc l with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
  · rw [hs] at hlen; simp at hlen; omega
  · rw [hs] at hperm hsort
    exact le_head_of_sorted_ge' hsort (hperm.mem_iff.mpr (List.getElem_mem hi))
  · rw [hs] at hperm hsort
    change l[i] ≤ c1 + c2; have := le_head_of_sorted_ge' hsort (hperm.mem_iff.mpr (List.getElem_mem hi)); omega

private lemma top2_bound' {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l[i] + l[j] ≤ match sortDesc l with | c1 :: c2 :: _ => c1 + c2 | [c1] => c1 | [] => 0 := by
  have hperm := sortDesc_perm' l
  have hsort := sortDesc_sorted' l
  have hlen := hperm.length_eq
  have hge2 : 2 ≤ (sortDesc l).length := by
    have : ({i, j} : Finset ℕ).card = 2 := Finset.card_pair hij; omega
  rcases hs : sortDesc l with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
  · rw [hs] at hge2; simp at hge2
  · rw [hs] at hge2; simp at hge2
  · rw [hs] at hperm hsort
    change l[i] + l[j] ≤ c1 + c2
    have hsort2 : (c2 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    have hle1_i : l[i] ≤ c1 := le_head_of_sorted_ge' hsort (hperm.mem_iff.mpr (List.getElem_mem hi))
    have hle1_j : l[j] ≤ c1 := le_head_of_sorted_ge' hsort (hperm.mem_iff.mpr (List.getElem_mem hj))
    have hcnt := count_finset_le_filter_length' l (fun x => decide (c2 < x)) {i, j} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
    rw [(hperm.symm.filter _).length_eq] at hcnt
    have hrest : ((c2 :: rest).filter (fun x => decide (c2 < x))) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
      exact le_head_of_sorted_ge' hsort2 hx
    have hle1 : ((c1 :: c2 :: rest).filter (fun x => decide (c2 < x))).length ≤ 1 := by
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    have hcard_eq : (({i, j} : Finset ℕ).filter (fun x => decide (c2 < l.getD x 0) = true)).card =
        (if c2 < l[i] then 1 else 0) + (if c2 < l[j] then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_pair hij]; simp [List.getD, hi, hj, decide_eq_true_eq]
    rw [hcard_eq] at hcnt; split_ifs at hcnt <;> omega


private lemma weighted3_bound_opt {l : List ℕ} (hl : 3 ≤ l.length)
    (o1 o2 o3 : Option ℕ)
    (ho1 : ∀ i, o1 = some i → i < l.length)
    (ho2 : ∀ j, o2 = some j → j < l.length)
    (ho3 : ∀ k, o3 = some k → k < l.length)
    (h12 : ∀ i j, o1 = some i → o2 = some j → i ≠ j)
    (h13 : ∀ i k, o1 = some i → o3 = some k → i ≠ k)
    (h23 : ∀ j k, o2 = some j → o3 = some k → j ≠ k) :
    2 * (match o1 with | some i => l.getD i 0 | none => 0) +
    (match o2 with | some j => l.getD j 0 | none => 0) +
    (match o3 with | some k => l.getD k 0 | none => 0) ≤
    match sortDesc l with | c1 :: c2 :: c3 :: _ => 2 * c1 + c2 + c3 | [c1, c2] => 2 * c1 + c2 | [c1] => 2 * c1 | [] => 0 := by
  have hperm := sortDesc_perm' l
  have hsort := sortDesc_sorted' l
  have hlen := hperm.length_eq
  rcases hs : sortDesc l with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, rest⟩⟩⟩
  · rw [hs] at hlen; simp at hlen; omega
  · rw [hs] at hlen; simp at hlen; omega
  · rw [hs] at hlen; simp at hlen; omega
  · rw [hs] at hperm hsort
    change _ ≤ 2 * c1 + c2 + c3
    have hsort2 : (c2 :: c3 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort).2
    have hsort3 : (c3 :: rest).Pairwise (· ≥ ·) := (List.pairwise_cons.mp hsort2).2
    have hle1 : ∀ idx (hidx : idx < l.length), l.getD idx 0 ≤ c1 := fun idx hidx => by
      simp only [List.getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact le_head_of_sorted_ge' hsort (hperm.mem_iff.mpr (List.getElem_mem hidx))
    have hgt2 : ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (c2 < x))).length ≤ 1 := by
      have hrest : ((c2 :: c3 :: rest).filter (fun x => decide (c2 < x))) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
        exact le_head_of_sorted_ge' hsort2 hx
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    have hgt3 : ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (c3 < x))).length ≤ 2 := by
      have hrest : ((c3 :: rest).filter (fun x => decide (c3 < x))) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp only [decide_eq_true_eq, not_lt]
        exact le_head_of_sorted_ge' hsort3 hx
      simp only [List.filter_cons, hrest]; split_ifs <;> simp
    -- Case split on which of o1, o2, o3 are some
    have h2le : ∀ a b (ha : a < l.length) (hb : b < l.length), a ≠ b → l.getD a 0 + l.getD b 0 ≤ c1 + c2 := by
      intro a b ha hb hab
      have h1a := hle1 a ha; have h1b := hle1 b hb
      have hc := count_finset_le_filter_length' l (fun x => decide (c2 < x)) {a, b} (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [(hperm.symm.filter _).length_eq] at hc
      have heq : (({a, b} : Finset ℕ).filter (fun x => decide (c2 < l.getD x 0) = true)).card =
          (if c2 < l.getD a 0 then 1 else 0) + (if c2 < l.getD b 0 then 1 else 0) := by
        rw [Finset.card_filter, Finset.sum_pair hab]; simp only [decide_eq_true_eq]
      rw [heq] at hc; split_ifs at hc <;> omega
    cases o1 with
    | none =>
      cases o2 with
      | none =>
        cases o3 with
        | none => simp only; omega
        | some k => simp only; have := hle1 k (ho3 k rfl); omega
      | some j =>
        cases o3 with
        | none => simp only; have := hle1 j (ho2 j rfl); omega
        | some k => simp only; have := h2le j k (ho2 j rfl) (ho3 k rfl) (h23 j k rfl rfl); omega
    | some i =>
      have h1i := hle1 i (ho1 i rfl)
      cases o2 with
      | none =>
        cases o3 with
        | none => simp only; omega
        | some k => simp only; have := h2le i k (ho1 i rfl) (ho3 k rfl) (h13 i k rfl rfl); omega
      | some j =>
        cases o3 with
        | none => simp only; have := h2le i j (ho1 i rfl) (ho2 j rfl) (h12 i j rfl rfl); omega
        | some k =>
          simp only
          have hij := h12 i j rfl rfl; have hik := h13 i k rfl rfl; have hjk := h23 j k rfl rfl
          have h1j := hle1 j (ho2 j rfl); have h1k := hle1 k (ho3 k rfl)
          have hcnt : ∀ T : ℕ,
              (if T < l.getD i 0 then 1 else 0) + (if T < l.getD j 0 then 1 else 0) + (if T < l.getD k 0 then 1 else 0) ≤
              ((c1 :: c2 :: c3 :: rest).filter (fun x => decide (T < x))).length := by
            intro T
            have hc := count_finset_le_filter_length' l (fun x => decide (T < x)) {i, j, k} (by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx | hx <;> subst hx
              · exact ho1 x rfl
              · exact ho2 x rfl
              · exact ho3 x rfl)
            rw [(hperm.symm.filter _).length_eq] at hc
            have heq : (({i, j, k} : Finset ℕ).filter (fun x => decide (T < l.getD x 0) = true)).card =
                (if T < l.getD i 0 then 1 else 0) + (if T < l.getD j 0 then 1 else 0) + (if T < l.getD k 0 then 1 else 0) := by
              rw [Finset.card_filter, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
              simp only [decide_eq_true_eq]; ring
            rw [← heq]; exact hc
          have h2 := le_trans (hcnt c2) hgt2
          have h3 := le_trans (hcnt c3) hgt3
          split_ifs at h2 h3 <;> omega

/-! ### 2. 8-Point Fiber Lemmas on `Fin 8` -/

private lemma parts3List_props :
    ∀ part ∈ parts3List, 3 ≤ part.length ∧ (∀ cls ∈ part, cls.Nodup ∧ ∀ x ∈ cls, x < 8) := by
  decide

private lemma foldl_add_eq_sum_fin8 (f : ℕ → ℕ) :
    (List.range 8).foldl (fun acc idx => acc + f idx) 0 = ∑ idx : Fin 8, f idx.1 := by
  rw [foldl_range_add_eq_sum]
  rw [Fin.sum_univ_eq_sum_range f 8]

private lemma fiber3_G_card (base wi wj wm : ℤ) :
    ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0)).card =
    fiber3G base wi wj wm := by
  rw [Finset.card_filter, fiber3G, foldl_add_eq_sum_fin8]
  apply Finset.sum_congr rfl; intro idx _
  simp only [bit3G]
  have hiff : ((base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0) ↔
      (base + wi * (if idx.1 % 2 = 1 then 1 else 0) +
      wj * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      wm * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0) := by
    have : ((base + wi * (if idx.1 % 2 = 1 then (1 : ℤ) else 0) +
      wj * (if (idx.1 / 2) % 2 = 1 then (1 : ℤ) else 0) +
      wm * (if (idx.1 / 4) % 2 = 1 then (1 : ℤ) else 0) : ℤ) : ℝ) =
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) := by
      push_cast; split_ifs <;> ring
    rw [← this]; exact_mod_cast Iff.rfl
  by_cases h : base + wi * (if idx.1 % 2 = 1 then 1 else 0) +
      wj * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      wm * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private lemma foldl_list_add_eq_sum (l : List ℕ) (f : ℕ → ℕ) :
    l.foldl (fun acc x => acc + f x) 0 = (l.map f).sum := by
  have hgen : ∀ (init : ℕ) (xs : List ℕ), xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
    intro init xs; induction xs generalizing init with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  simpa using hgen 0 l

private lemma fiber3_slice_le_cls (base wi wj wm : ℤ) (ar ai aj am t : ℝ)
    (part : List (List ℕ)) (hpart : part ∈ parts3List) (hex : ExactPart3 ai aj am part) :
    ∃ o : Option ℕ,
      (∀ k, o = some k → ∃ hk : k < part.length, ∀ x ∈ part[k]'hk, ar + val3 ai aj am x = t) ∧
      ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
        (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
        (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
        (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
        ar + val3 ai aj am idx.1 = t)).card ≤
      match o with
      | some k => (part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)).getD k 0
      | none => 0 := by
  by_cases hex_idx : ∃ idx : Fin 8, ar + val3 ai aj am idx.1 = t
  · obtain ⟨idx0, hidx0⟩ := hex_idx
    obtain ⟨k, hk, hmem0⟩ := hex.1 idx0.1 idx0.2
    refine ⟨some k, fun k' hk' => ?_, ?_⟩
    · cases hk'
      refine ⟨hk, fun x hx => ?_⟩
      have heq := hex.2.1 k hk x hx idx0.1 hmem0
      linarith
    · dsimp only
      have hget : (part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)).getD k 0 =
          (part[k]'hk).foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0 := by
        simp [List.getD, hk]
      rw [hget, foldl_list_add_eq_sum]
      have hprops := (parts3List_props part hpart).2 (part[k]'hk) (List.getElem_mem hk)
      have hnodup : (part[k]'hk).Nodup := hprops.1
      -- Every matching idx : Fin 8 lies in part[k]
      have hsub_fin : (Finset.univ : Finset (Fin 8)).filter (fun idx =>
          (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
          (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          ar + val3 ai aj am idx.1 = t) ⊆
          ((part[k]'hk).toFinset.attach.image (fun x => (⟨x.1, hprops.2 x.1 (List.mem_toFinset.mp x.2)⟩ : Fin 8))).filter
            (fun idx => bit3G base wi wj wm idx.1 = 1) := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx ⊢
        have hval_eq : val3 ai aj am idx.1 = val3 ai aj am idx0.1 := by linarith [hidx.2.2, hidx0]
        obtain ⟨k2, hk2, hmem2⟩ := hex.1 idx.1 idx.2
        have hk_eq : k2 = k := by
          by_contra hne
          exact hex.2.2 k2 k hk2 hk hne idx.1 hmem2 idx0.1 hmem0 hval_eq
        subst hk_eq
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_image]
          exact ⟨⟨idx.1, List.mem_toFinset.mpr hmem2⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
        · simp only [bit3G]
          have hnz : base + wi * (if idx.1 % 2 = 1 then 1 else 0) +
              wj * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
              wm * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 := by
            intro h0
            apply hidx.2.1
            have : ((base + wi * (if idx.1 % 2 = 1 then (1 : ℤ) else 0) +
                wj * (if (idx.1 / 2) % 2 = 1 then (1 : ℤ) else 0) +
                wm * (if (idx.1 / 4) % 2 = 1 then (1 : ℤ) else 0) : ℤ) : ℝ) = 0 := by exact_mod_cast h0
            push_cast at this; split_ifs at this ⊢ <;> linarith
          rw [if_pos hnz]
      have hcard_rhs : (((part[k]'hk).toFinset.attach.image
          (fun x => (⟨x.1, hprops.2 x.1 (List.mem_toFinset.mp x.2)⟩ : Fin 8))).filter
            (fun idx => bit3G base wi wj wm idx.1 = 1)).card ≤
          ((part[k]'hk).map (fun idx => bit3G base wi wj wm idx)).sum := by
        rw [Finset.card_filter, Finset.sum_image (by
          intro x _ y _ h; exact Subtype.ext (congr_arg Fin.val h))]
        have hle_sum : ∑ x ∈ (part[k]'hk).toFinset.attach,
            (if bit3G base wi wj wm x.1 = 1 then 1 else 0) ≤
            ∑ x ∈ (part[k]'hk).toFinset, bit3G base wi wj wm x := by
          rw [← Finset.sum_attach (part[k]'hk).toFinset]
          apply Finset.sum_le_sum; intro x _; split_ifs <;> omega
        have hlist_sum : ∑ x ∈ (part[k]'hk).toFinset, bit3G base wi wj wm x =
            ((part[k]'hk).map (fun idx => bit3G base wi wj wm idx)).sum := by
          rw [List.sum_toFinset _ hnodup]
        simp only; omega
      exact le_trans (Finset.card_le_card hsub_fin) hcard_rhs
  · refine ⟨none, fun _ h => Option.noConfusion h, ?_⟩
    have hempty : (Finset.univ : Finset (Fin 8)).filter (fun idx =>
        (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
        (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
        (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
        ar + val3 ai aj am idx.1 = t) = ∅ := by
      ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, h⟩; exact hex_idx ⟨idx, h⟩
    rw [hempty, Finset.card_empty]

private lemma fiber3_top2_le (base wi wj wm : ℤ) (ar ai aj am t1 t2 : ℝ) (hne : t1 ≠ t2)
    (part : List (List ℕ)) (hpart : part ∈ parts3List) (hex : ExactPart3 ai aj am part) :
    ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
      ar + val3 ai aj am idx.1 = t1)).card +
    ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
      ar + val3 ai aj am idx.1 = t2)).card ≤
    fiber3Top2 base wi wj wm part := by
  obtain ⟨o1, ho1, hc1⟩ := fiber3_slice_le_cls base wi wj wm ar ai aj am t1 part hpart hex
  obtain ⟨o2, ho2, hc2⟩ := fiber3_slice_le_cls base wi wj wm ar ai aj am t2 part hpart hex
  let counts := part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)
  have hlen : counts.length = part.length := List.length_map _
  have h12 : ∀ k1 k2, o1 = some k1 → o2 = some k2 → k1 ≠ k2 := by
    intro k1 k2 e1 e2 heq; subst heq
    obtain ⟨hk1, hval1⟩ := ho1 k1 e1
    obtain ⟨_, hval2⟩ := ho2 k1 e2
    have hne_cls : part[k1]'hk1 ≠ [] := by
      have hne_all : ∀ p ∈ parts3List, ∀ cls ∈ p, cls ≠ [] := by decide
      exact hne_all part hpart (part[k1]'hk1) (List.getElem_mem hk1)
    rcases List.exists_mem_of_ne_nil _ hne_cls with ⟨x, hx⟩
    exact hne ((hval1 x hx).symm.trans (hval2 x hx))
  dsimp only [fiber3Top2]
  change _ ≤ match sortDesc counts with | c1 :: c2 :: _ => c1 + c2 | [c1] => c1 | [] => 0
  rcases o1 with _ | k1
  · rcases o2 with _ | k2
    · simp only at hc1 hc2; omega
    · simp only at hc1 hc2
      obtain ⟨hk2, _⟩ := ho2 k2 rfl
      have hk2' : k2 < counts.length := hlen.symm ▸ hk2
      have hget : counts.getD k2 0 = counts[k2]'hk2' := by simp [List.getD, hk2']
      have hle := top1_le_top2 hk2'
      dsimp only [counts] at hget hle ⊢; omega
  · simp only at hc1
    obtain ⟨hk1, _⟩ := ho1 k1 rfl
    have hk1' : k1 < counts.length := hlen.symm ▸ hk1
    have hget1 : counts.getD k1 0 = counts[k1]'hk1' := by simp [List.getD, hk1']
    rcases o2 with _ | k2
    · simp only at hc2
      have hle := top1_le_top2 hk1'
      dsimp only [counts] at hget1 hle ⊢; omega
    · simp only at hc2
      obtain ⟨hk2, _⟩ := ho2 k2 rfl
      have hk2' : k2 < counts.length := hlen.symm ▸ hk2
      have hget2 : counts.getD k2 0 = counts[k2]'hk2' := by simp [List.getD, hk2']
      have hle := top2_bound' hk1' hk2' (h12 k1 k2 rfl rfl)
      dsimp only [counts] at hget1 hget2 hle ⊢; omega

private lemma fiber3_weighted3_le (base wi wj wm : ℤ) (ar ai aj am t1 t2 t3 : ℝ)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (part : List (List ℕ)) (hpart : part ∈ parts3List) (hex : ExactPart3 ai aj am part) :
    2 * ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
      ar + val3 ai aj am idx.1 = t1)).card +
    ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
      ar + val3 ai aj am idx.1 = t2)).card +
    ((Finset.univ : Finset (Fin 8)).filter (fun idx =>
      (base : ℝ) + (wi : ℝ) * (if idx.1 % 2 = 1 then 1 else 0) +
      (wj : ℝ) * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
      (wm : ℝ) * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
      ar + val3 ai aj am idx.1 = t3)).card ≤
    fiber3Weighted3 base wi wj wm part := by
  obtain ⟨o1, ho1, hc1⟩ := fiber3_slice_le_cls base wi wj wm ar ai aj am t1 part hpart hex
  obtain ⟨o2, ho2, hc2⟩ := fiber3_slice_le_cls base wi wj wm ar ai aj am t2 part hpart hex
  obtain ⟨o3, ho3, hc3⟩ := fiber3_slice_le_cls base wi wj wm ar ai aj am t3 part hpart hex
  let counts := part.map (fun cls => cls.foldl (fun acc idx => acc + bit3G base wi wj wm idx) 0)
  have hlen : counts.length = part.length := List.length_map _
  have hge3 : 3 ≤ counts.length := hlen.symm ▸ (parts3List_props part hpart).1
  have hne_all : ∀ p ∈ parts3List, ∀ cls ∈ p, cls ≠ [] := by decide
  have hdisj : ∀ (oa ob : Option ℕ) (ta tb : ℝ), ta ≠ tb →
      (∀ k, oa = some k → ∃ hk : k < part.length, ∀ x ∈ part[k]'hk, ar + val3 ai aj am x = ta) →
      (∀ k, ob = some k → ∃ hk : k < part.length, ∀ x ∈ part[k]'hk, ar + val3 ai aj am x = tb) →
      ∀ ka kb, oa = some ka → ob = some kb → ka ≠ kb := by
    intro oa ob ta tb htab hoa hob ka kb ea eb heq; subst heq
    obtain ⟨hka, hvala⟩ := hoa ka ea; obtain ⟨_, hvalb⟩ := hob ka eb
    rcases List.exists_mem_of_ne_nil _ (hne_all part hpart (part[ka]'hka) (List.getElem_mem hka)) with ⟨x, hx⟩
    exact htab ((hvala x hx).symm.trans (hvalb x hx))
  have hw := weighted3_bound_opt hge3 o1 o2 o3
    (fun k e => hlen.symm ▸ (ho1 k e).1)
    (fun k e => hlen.symm ▸ (ho2 k e).1)
    (fun k e => hlen.symm ▸ (ho3 k e).1)
    (hdisj o1 o2 t1 t2 h12 ho1 ho2)
    (hdisj o1 o3 t1 t3 h13 ho1 ho3)
    (hdisj o2 o3 t2 t3 h23 ho2 ho3)
  change _ ≤ match sortDesc counts with | c1 :: c2 :: c3 :: _ => 2 * c1 + c2 + c3 | [c1, c2] => 2 * c1 + c2 | [c1] => 2 * c1 | [] => 0
  dsimp only [counts] at hw ⊢
  omega

/-! ### 3. Universal 3-Coordinate Fiberwise Bound on `boolCubeOn (Fin n)` -/

set_option maxHeartbeats 600000 in
theorem three_coord_fiber_bound_tierABC {n : ℕ} {w2 a : Fin n → ℝ}
    (hw2 : IsSignVec w2)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    (ha_supp : ∀ x, x ∉ vecSupp w2 → a x = 0)
    {i j m : Fin n} (hiS : i ∈ vecSupp w2) (hjS : j ∈ vecSupp w2) (hmS : m ∈ vecSupp w2)
    (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j)
    {part : List (List ℕ)} (hpart : part ∈ parts3List) (hex : ExactPart3 (a i) (a j) (a m) part) :
    (∀ t1 t2 : ℝ, t1 ≠ t2 →
      5 * (((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t1)).card +
           ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t2)).card) ≤
      3 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card) ∧
    (∀ t1 t2 t3 : ℝ, t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 →
      5 * (2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t1)).card +
           ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t2)).card +
           ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t3)).card) ≤
      6 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card) := by
  set S2 := vecSupp w2
  let R := ((S2.erase i).erase j).erase m
  have hj_er : j ∈ S2.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
  have hm_er : m ∈ (S2.erase i).erase j := Finset.mem_erase.mpr ⟨hmj, Finset.mem_erase.mpr ⟨hmi, hmS⟩⟩
  have hR_card : R.card = S2.card - 3 := by
    rw [Finset.card_erase_of_mem hm_er, Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hiS]; omega
  have hS2_ge3 : 3 ≤ S2.card := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
    rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hi_notR : i ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).1 rfl
  have hj_notR : j ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hm_notR : m ∉ R := fun h => (Finset.mem_erase.mp h).1 rfl
  have hS2_eq : S2 = insert i (insert j (insert m R)) := by
    rw [Finset.insert_erase hm_er, Finset.insert_erase hj_er, Finset.insert_erase hiS]
  have hj_not_ins : j ∉ insert m R := by simp [hmj.symm, hj_notR]
  have hi_not_ins : i ∉ insert j (insert m R) := by simp [hij, hmi.symm, hi_notR]
  have hsign : ∀ x ∈ S2, w2 x = 1 ∨ w2 x = -1 := fun x hx => by
    rcases hw2 x with h | h | h
    · right; exact h
    · exact absurd h (mem_vecSupp.mp hx)
    · left; exact h
  let wi : ℤ := if w2 i = -1 then -1 else 1
  let wj : ℤ := if w2 j = -1 then -1 else 1
  let wm : ℤ := if w2 m = -1 then -1 else 1
  have hwi_real : (wi : ℝ) = w2 i := by rcases hsign i hiS with h | h <;> simp only [wi, h] <;> norm_num
  have hwj_real : (wj : ℝ) = w2 j := by rcases hsign j hjS with h | h <;> simp only [wj, h] <;> norm_num
  have hwm_real : (wm : ℝ) = w2 m := by rcases hsign m hmS with h | h <;> simp only [wm, h] <;> norm_num
  have hwi_mem : wi ∈ ([-1, 1] : List ℤ) := by dsimp [wi]; split_ifs <;> simp
  have hwj_mem : wj ∈ ([-1, 1] : List ℤ) := by dsimp [wj]; split_ifs <;> simp
  have hwm_mem : wm ∈ ([-1, 1] : List ℤ) := by dsimp [wm]; split_ifs <;> simp
  let qRest := (R.filter (fun x => w2 x = -1)).card
  have hneg_split : (negSupp w2).card = qRest + (if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0) + (if wm = -1 then 1 else 0) := by
    have hneg_eq : negSupp w2 = S2.filter (fun x => w2 x = -1) := by
      ext x; simp only [negSupp, S2, mem_vecSupp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
    have h1 : (wi = -1) ↔ (w2 i = -1) := by rcases hsign i hiS with h | h <;> simp only [wi, h] <;> norm_num
    have h2 : (wj = -1) ↔ (w2 j = -1) := by rcases hsign j hjS with h | h <;> simp only [wj, h] <;> norm_num
    have h3 : (wm = -1) ↔ (w2 m = -1) := by rcases hsign m hmS with h | h <;> simp only [wm, h] <;> norm_num
    rw [hneg_eq, hS2_eq, Finset.card_filter, Finset.sum_insert hi_not_ins, Finset.sum_insert hj_not_ins,
        Finset.sum_insert hm_notR, ← Finset.card_filter]
    have e1 : (if w2 i = -1 then (1 : ℕ) else 0) = if wi = -1 then 1 else 0 := by simp [h1]
    have e2 : (if w2 j = -1 then (1 : ℕ) else 0) = if wj = -1 then 1 else 0 := by simp [h2]
    have e3 : (if w2 m = -1 then (1 : ℕ) else 0) = if wm = -1 then 1 else 0 := by simp [h3]
    rw [e1, e2, e3]; dsimp only [qRest]; ring
  let AR := boolCubeOn {x : Fin n // x ∈ R}
  let AC := boolCubeOn {x : Fin n // x ∉ S2}
  let B3 := (Finset.univ : Finset (Fin 8))
  let merge4 : ({x : Fin n // x ∈ R} → ℝ) × Fin 8 × ({x : Fin n // x ∉ S2} → ℝ) → (Fin n → ℝ) :=
    fun p x =>
      if hxR : x ∈ R then p.1 ⟨x, hxR⟩
      else if x = i then (if p.2.1.1 % 2 = 1 then 1 else 0)
      else if x = j then (if (p.2.1.1 / 2) % 2 = 1 then 1 else 0)
      else if x = m then (if (p.2.1.1 / 4) % 2 = 1 then 1 else 0)
      else if hxC : x ∉ S2 then p.2.2 ⟨x, hxC⟩
      else 0
  have hbij : ∀ (Q : (Fin n → ℝ) → Prop),
      ((boolCubeOn (Fin n)).filter Q).card =
      ((AR ×ˢ (B3 ×ˢ AC)).filter (fun p => Q (merge4 p))).card := by
    intro Q
    let enc (b : Fin n → ℝ) : Fin 8 :=
      ⟨(if b i = 1 then 1 else 0) + 2 * (if b j = 1 then 1 else 0) + 4 * (if b m = 1 then 1 else 0),
       by split_ifs <;> omega⟩
    apply Finset.card_bij (fun b _ =>
      ((fun x : {x : Fin n // x ∈ R} => b x.1), (enc b, (fun x : {x : Fin n // x ∉ S2} => b x.1))))
    · intro b hb
      rw [Finset.mem_filter] at hb; have hbm := mem_boolCubeOn.mp hb.1
      have hmeq : merge4 ((fun x : {x : Fin n // x ∈ R} => b x.1), (enc b, (fun x : {x : Fin n // x ∉ S2} => b x.1))) = b := by
        ext x
        by_cases hxR : x ∈ R
        · dsimp only [merge4]; rw [dif_pos hxR]
        · by_cases hxi : x = i
          · dsimp only [merge4]; rw [dif_neg hxR, if_pos hxi, hxi]
            dsimp only [enc]; rcases hbm i with h | h <;> rcases hbm j with h2 | h2 <;> rcases hbm m with h3 | h3 <;> simp [h, h2, h3]
          · by_cases hxj : x = j
            · dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_pos hxj, hxj]
              dsimp only [enc]; rcases hbm i with h | h <;> rcases hbm j with h2 | h2 <;> rcases hbm m with h3 | h3 <;> simp [h, h2, h3]
            · by_cases hxm : x = m
              · dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, if_pos hxm, hxm]
                dsimp only [enc]; rcases hbm i with h | h <;> rcases hbm j with h2 | h2 <;> rcases hbm m with h3 | h3 <;> simp [h, h2, h3]
              · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩⟩)
                dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, if_neg hxm, dif_pos hxC]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩, by rw [hmeq]; exact hb.2⟩
      · rw [mem_boolCubeOn]; intro x; exact hbm x.1
      · rw [mem_boolCubeOn]; intro x; exact hbm x.1
    · intro b1 hb1 b2 hb2 heq
      have hbm1 := mem_boolCubeOn.mp (Finset.mem_filter.mp hb1).1
      have hbm2 := mem_boolCubeOn.mp (Finset.mem_filter.mp hb2).1
      have h1 := congr_arg Prod.fst heq
      have h2 : (enc b1).1 = (enc b2).1 := congr_arg (fun p => p.2.1.1) heq
      have h3 := congr_arg (fun p => p.2.2) heq
      have he1 : b1 i = b2 i ∧ b1 j = b2 j ∧ b1 m = b2 m := by
        dsimp only [enc] at h2
        rcases hbm1 i with a1 | a1 <;> rcases hbm2 i with b1' | b1' <;>
        rcases hbm1 j with a2 | a2 <;> rcases hbm2 j with b2' | b2' <;>
        rcases hbm1 m with a3 | a3 <;> rcases hbm2 m with b3' | b3' <;>
        simp [a1, b1', a2, b2', a3, b3'] at h2 ⊢
      ext x
      by_cases hxR : x ∈ R
      · exact congr_fun h1 ⟨x, hxR⟩
      · by_cases hxi : x = i
        · rw [hxi]; exact he1.1
        · by_cases hxj : x = j
          · rw [hxj]; exact he1.2.1
          · by_cases hxm : x = m
            · rw [hxm]; exact he1.2.2
            · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩⟩)
              exact congr_fun h3 ⟨x, hxC⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hp2 := Finset.mem_product.mp hp.1.2
      have hmem : merge4 p ∈ boolCubeOn (Fin n) := by
        rw [mem_boolCubeOn]; intro x
        by_cases hxR : x ∈ R
        · dsimp only [merge4]; rw [dif_pos hxR]; exact mem_boolCubeOn.mp hp.1.1 ⟨x, hxR⟩
        · by_cases hxi : x = i
          · dsimp only [merge4]; rw [dif_neg hxR, if_pos hxi]; split_ifs <;> simp
          · by_cases hxj : x = j
            · dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_pos hxj]; split_ifs <;> simp
            · by_cases hxm : x = m
              · dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, if_pos hxm]; split_ifs <;> simp
              · have hxC : x ∉ S2 := fun hxS => hxR (Finset.mem_erase.mpr ⟨hxm, Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hxS⟩⟩⟩)
                dsimp only [merge4]; rw [dif_neg hxR, if_neg hxi, if_neg hxj, if_neg hxm, dif_pos hxC]
                exact mem_boolCubeOn.mp hp2.2 ⟨x, hxC⟩
      refine ⟨merge4 p, Finset.mem_filter.mpr ⟨hmem, hp.2⟩, ?_⟩
      apply Prod.ext
      · ext x; dsimp only [merge4]; rw [dif_pos x.2]
      · apply Prod.ext
        · apply Fin.ext; dsimp only [enc, merge4]
          rw [dif_neg hi_notR, if_pos rfl, dif_neg hj_notR, if_neg hij.symm, if_pos rfl,
              dif_neg hm_notR, if_neg hmi, if_neg hmj, if_pos rfl]
          have hlt := p.2.1.2
          have : p.2.1.1 < 8 := hlt
          interval_cases (p.2.1.1) <;> norm_num
        · ext x
          have hx_notR : x.1 ∉ R := fun h => x.2 (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2
          have hxi : x.1 ≠ i := fun h => x.2 (h ▸ hiS)
          have hxj : x.1 ≠ j := fun h => x.2 (h ▸ hjS)
          have hxm : x.1 ≠ m := fun h => x.2 (h ▸ hmS)
          dsimp only [merge4]; rw [dif_neg hx_notR, if_neg hxi, if_neg hxj, if_neg hxm, dif_pos x.2]
  let w2R (xR : {x : Fin n // x ∈ R} → ℝ) : ℝ := ∑ x : {x : Fin n // x ∈ R}, w2 x.1 * xR x
  let aR (xR : {x : Fin n // x ∈ R} → ℝ) : ℝ := ∑ x : {x : Fin n // x ∈ R}, a x.1 * xR x
  have hdot_w2 : ∀ p, dot w2 (merge4 p) =
      w2R p.1 + w2 i * (if p.2.1.1 % 2 = 1 then 1 else 0) +
      w2 j * (if (p.2.1.1 / 2) % 2 = 1 then 1 else 0) +
      w2 m * (if (p.2.1.1 / 4) % 2 = 1 then 1 else 0) := by
    intro p; unfold dot
    rw [← Finset.sum_subset (Finset.subset_univ S2)]
    · conv_lhs => rw [hS2_eq]
      rw [Finset.sum_insert hi_not_ins, Finset.sum_insert hj_not_ins, Finset.sum_insert hm_notR]
      have hRsum : ∑ x ∈ R, w2 x * merge4 p x = w2R p.1 := by
        rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _; dsimp only [merge4]; rw [dif_pos x.2]
      rw [hRsum]; dsimp only [merge4]
      rw [dif_neg hi_notR, if_pos rfl, dif_neg hj_notR, if_neg hij.symm, if_pos rfl,
          dif_neg hm_notR, if_neg hmi, if_neg hmj, if_pos rfl]; ring
    · intro x _ hx; have : w2 x = 0 := Classical.byContradiction fun h => hx (mem_vecSupp.mpr h); simp [this]
  have hdot_a : ∀ p, dot a (merge4 p) = aR p.1 + val3 (a i) (a j) (a m) p.2.1.1 := by
    intro p; unfold dot val3
    rw [← Finset.sum_subset (Finset.subset_univ S2)]
    · conv_lhs => rw [hS2_eq]
      rw [Finset.sum_insert hi_not_ins, Finset.sum_insert hj_not_ins, Finset.sum_insert hm_notR]
      have hRsum : ∑ x ∈ R, a x * merge4 p x = aR p.1 := by
        rw [← Finset.sum_attach R]; apply Finset.sum_congr rfl; intro x _; dsimp only [merge4]; rw [dif_pos x.2]
      rw [hRsum]; dsimp only [merge4]
      rw [dif_neg hi_notR, if_pos rfl, dif_neg hj_notR, if_neg hij.symm, if_pos rfl,
          dif_neg hm_notR, if_neg hmi, if_neg hmj, if_pos rfl]; ring
    · intro x _ hx; rw [ha_supp x hx, zero_mul]
  -- Generic factorization for predicates depending only on (xR, idx)
  have hfact : ∀ (Q : (Fin n → ℝ) → Prop) (Q' : ({x : Fin n // x ∈ R} → ℝ) → Fin 8 → Prop),
      (∀ p, Q (merge4 p) ↔ Q' p.1 p.2.1) →
      ((boolCubeOn (Fin n)).filter Q).card =
      (∑ xR ∈ AR, (B3.filter (fun idx => Q' xR idx)).card) * AC.card := by
    intro Q Q' hQ
    rw [hbij Q]
    have hfilt : (AR ×ˢ (B3 ×ˢ AC)).filter (fun p => Q (merge4 p)) =
        ((AR ×ˢ B3).filter (fun q => Q' q.1 q.2)).biUnion
          (fun q => AC.map ⟨fun c => (q.1, (q.2, c)), fun c1 c2 h => by simpa using h⟩) := by
      ext ⟨xR, idx, c⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Prod.mk.injEq, hQ]
      exact ⟨fun ⟨⟨hx, hb, hc⟩, h⟩ => ⟨(xR, idx), ⟨⟨hx, hb⟩, h⟩, c, hc, rfl, rfl, rfl⟩,
             fun ⟨⟨_, _⟩, ⟨⟨hx, hb⟩, h⟩, _, hc, rfl, rfl, rfl⟩ => ⟨⟨hx, hb, hc⟩, h⟩⟩
    rw [hfilt, Finset.card_biUnion]
    · simp only [Finset.card_map, Finset.sum_const, smul_eq_mul]; congr 1
      have hsplit : (AR ×ˢ B3).filter (fun q => Q' q.1 q.2) =
          AR.biUnion (fun xR => (B3.filter (fun idx => Q' xR idx)).map
            ⟨fun idx => (xR, idx), fun b1 b2 h => by simpa using h⟩) := by
        ext ⟨xR, idx⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.coeFn_mk, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, hb⟩, h⟩ => ⟨xR, hx, idx, ⟨hb, h⟩, rfl, rfl⟩,
               fun ⟨_, hx, _, ⟨hb, h⟩, rfl, rfl⟩ => ⟨⟨hx, hb⟩, h⟩⟩
      rw [hsplit, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro xR _; simp
      · intro x1 _ x2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
        rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩; exact hne (congr_arg Prod.fst h).symm
    · intro q1 _ q2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
      apply hne; exact Prod.ext (congr_arg Prod.fst h).symm (congr_arg (fun z => z.2.1) h).symm
  have hw2_R : ∀ x ∈ R, w2 x = 1 ∨ w2 x = -1 := fun x hx =>
    hsign x (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
  have hAR_part : ∀ xR ∈ AR, ∃ d ∈ Finset.range (S2.card - 2), w2R xR = (d : ℝ) - (qRest : ℝ) := by
    intro xR hxR; have hxRm := mem_boolCubeOn.mp hxR
    let d := (Finset.univ.filter (fun x : {x : Fin n // x ∈ R} =>
      (w2 x.1 = 1 ∧ xR x = 1) ∨ (w2 x.1 = -1 ∧ xR x = 0))).card
    refine ⟨d, Finset.mem_range.mpr ?_, ?_⟩
    · have hle : d ≤ Fintype.card {x : Fin n // x ∈ R} := Finset.card_filter_le _ _
      rw [Fintype.card_coe, hR_card] at hle; omega
    · have h1 : ∀ x : {x : Fin n // x ∈ R},
          w2 x.1 * xR x + (if w2 x.1 = -1 then (1 : ℝ) else 0) =
          if (w2 x.1 = 1 ∧ xR x = 1) ∨ (w2 x.1 = -1 ∧ xR x = 0) then 1 else 0 := by
        intro x; rcases hw2_R x.1 x.2 with hpos | hneg <;> rcases hxRm x with h0 | h1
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
  have hpart_AR : AR = (Finset.range (S2.card - 2)).biUnion
      (fun d => AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))) := by
    ext xR; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hxR => let ⟨d, hd, hwd⟩ := hAR_part xR hxR; ⟨d, hd, hxR, hwd⟩, fun ⟨_, _, hxR, _⟩ => hxR⟩
  have hdisj_d : ∀ d1 ∈ Finset.range (S2.card - 2), ∀ d2 ∈ Finset.range (S2.card - 2), d1 ≠ d2 →
      Disjoint (AR.filter (fun xR => w2R xR = (d1 : ℝ) - (qRest : ℝ)))
               (AR.filter (fun xR => w2R xR = (d2 : ℝ) - (qRest : ℝ))) := by
    intro d1 _ d2 _ hne; rw [Finset.disjoint_left]
    intro xR h1 h2; simp only [Finset.mem_filter] at h1 h2
    have : (d1 : ℝ) = (d2 : ℝ) := by linarith
    exact hne (by exact_mod_cast this)
  have hG_eq : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
      (∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm) * AC.card := by
    have hG_fact : ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card =
        (∑ xR ∈ AR, (B3.filter (fun idx => w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) + w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0)).card) * AC.card := by
      convert hfact (fun b => dot w2 b ≠ 0)
        (fun xR idx => w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) + w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0)
        (fun p => by dsimp only; rw [hdot_w2])
    rw [hG_fact]
    congr 1; conv_lhs => rw [hpart_AR]
    rw [Finset.sum_biUnion hdisj_d]; apply Finset.sum_congr rfl; intro d _
    calc ∑ xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)),
            (B3.filter (fun idx => w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
              w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) + w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0)).card
        = ∑ _xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm := by
            apply Finset.sum_congr rfl; intro xR hxR
            have hwd : w2R xR = (((d : ℤ) - (qRest : ℤ) : ℤ) : ℝ) := by
              rw [(Finset.mem_filter.mp hxR).2]; push_cast; ring
            rw [hwd, ← hwi_real, ← hwj_real, ← hwm_real]; exact fiber3_G_card ((d : ℤ) - (qRest : ℤ)) wi wj wm
      _ = (AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))).card * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = (S2.card - 3).choose d * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm := by
            rw [← hR_card]; congr 1; exact sign_vec_subset_dot_card R w2 hw2_R d
  have hcert := three_coord_fiber_cert (S2.card, (negSupp w2).card) hp wi hwi_mem wj hwj_mem wm hwm_mem part hpart
  dsimp only at hcert
  have hqRest_le_R : qRest ≤ R.card := Finset.card_filter_le _ _
  have hqRest_eq : (negSupp w2).card - ((if wi = -1 then 1 else 0) + (if wj = -1 then 1 else 0) + (if wm = -1 then 1 else 0)) = qRest := by omega
  have hcert' :
      5 * (∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part) ≤
        3 * (∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm) ∧
      5 * (∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part) ≤
        6 * (∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3G ((d : ℤ) - (qRest : ℤ)) wi wj wm) := by
    rcases hcert with h1 | h2 | h3
    · omega
    · omega
    · rw [hqRest_eq, foldl_range_add_eq_sum, foldl_range_add_eq_sum, foldl_range_add_eq_sum] at h3; exact h3
  have hS_t : ∀ t : ℝ, ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = t)).card =
      (∑ xR ∈ AR, (B3.filter (fun idx =>
        w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
        w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
        w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
        aR xR + val3 (a i) (a j) (a m) idx.1 = t)).card) * AC.card := fun t =>
    by
      convert hfact (fun b => dot w2 b ≠ 0 ∧ dot a b = t)
        (fun xR idx => w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) + w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t)
        (fun p => by dsimp only; rw [hdot_w2, hdot_a])
  constructor
  · intro t1 t2 h12
    rw [hS_t t1, hS_t t2, hG_eq, ← add_mul]
    have hsum_le : (∑ xR ∈ AR, (B3.filter (fun idx =>
          w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t1)).card) +
        (∑ xR ∈ AR, (B3.filter (fun idx =>
          w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t2)).card) ≤
        ∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [hpart_AR]
      rw [Finset.sum_biUnion hdisj_d]; apply Finset.sum_le_sum; intro d _
      calc ∑ xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), _
          ≤ ∑ _xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              apply Finset.sum_le_sum; intro xR hxR
              have hwd : w2R xR = (((d : ℤ) - (qRest : ℤ) : ℤ) : ℝ) := by
                rw [(Finset.mem_filter.mp hxR).2]; push_cast; ring
              rw [hwd, ← hwi_real, ← hwj_real, ← hwm_real]
              exact fiber3_top2_le ((d : ℤ) - (qRest : ℤ)) wi wj wm (aR xR) (a i) (a j) (a m) t1 t2 h12 part hpart hex
        _ = (AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))).card * fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = (S2.card - 3).choose d * fiber3Top2 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              rw [← hR_card]; congr 1; exact sign_vec_subset_dot_card R w2 hw2_R d
    calc 5 * ((_ + _) * AC.card) = (5 * (_ + _)) * AC.card := by ring
      _ ≤ (5 * ∑ d ∈ Finset.range (S2.card - 2), _) * AC.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hsum_le)
      _ ≤ (3 * ∑ d ∈ Finset.range (S2.card - 2), _) * AC.card := Nat.mul_le_mul_right _ hcert'.1
      _ = 3 * ((∑ d ∈ Finset.range (S2.card - 2), _) * AC.card) := by ring
  · intro t1 t2 t3 h12 h13 h23
    rw [hS_t t1, hS_t t2, hS_t t3, hG_eq]
    have hsum_le : 2 * (∑ xR ∈ AR, (B3.filter (fun idx =>
          w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t1)).card) +
        (∑ xR ∈ AR, (B3.filter (fun idx =>
          w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t2)).card) +
        (∑ xR ∈ AR, (B3.filter (fun idx =>
          w2R xR + w2 i * (if idx.1 % 2 = 1 then 1 else 0) +
          w2 j * (if (idx.1 / 2) % 2 = 1 then 1 else 0) +
          w2 m * (if (idx.1 / 4) % 2 = 1 then 1 else 0) ≠ 0 ∧
          aR xR + val3 (a i) (a j) (a m) idx.1 = t3)).card) ≤
        ∑ d ∈ Finset.range (S2.card - 2), (S2.card - 3).choose d * fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      conv_lhs => rw [hpart_AR]
      rw [Finset.sum_biUnion hdisj_d]; apply Finset.sum_le_sum; intro d _
      calc ∑ xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), _
          ≤ ∑ _xR ∈ AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ)), fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              apply Finset.sum_le_sum; intro xR hxR
              have hwd : w2R xR = (((d : ℤ) - (qRest : ℤ) : ℤ) : ℝ) := by
                rw [(Finset.mem_filter.mp hxR).2]; push_cast; ring
              rw [hwd, ← hwi_real, ← hwj_real, ← hwm_real]
              exact fiber3_weighted3_le ((d : ℤ) - (qRest : ℤ)) wi wj wm (aR xR) (a i) (a j) (a m) t1 t2 t3 h12 h13 h23 part hpart hex
        _ = (AR.filter (fun xR => w2R xR = (d : ℝ) - (qRest : ℝ))).card * fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = (S2.card - 3).choose d * fiber3Weighted3 ((d : ℤ) - (qRest : ℤ)) wi wj wm part := by
              rw [← hR_card]; congr 1; exact sign_vec_subset_dot_card R w2 hw2_R d
    calc 5 * (2 * (_ * AC.card) + _ * AC.card + _ * AC.card)
        = (5 * (2 * _ + _ + _)) * AC.card := by ring
      _ ≤ (5 * ∑ d ∈ Finset.range (S2.card - 2), _) * AC.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 hsum_le)
      _ ≤ (6 * ∑ d ∈ Finset.range (S2.card - 2), _) * AC.card := Nat.mul_le_mul_right _ hcert'.2
      _ = 6 * ((∑ d ∈ Finset.range (S2.card - 2), _) * AC.card) := by ring

/-! ### 4. Closure of `s' ∈ {1, 2, 3}` for the `parts3List` Branch -/

theorem cond_density_s123_parts3_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2)
    (c2 : ℝ) (w2 : Fin n → ℝ) (hc2 : c2 ≠ 0) (hw2 : IsSignVec w2) (hv2_eq : v2 = c2 • w2)
    (hp : ((vecSupp w2).card, (negSupp w2).card) ∈
      ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)))
    {i j m : Fin n} (hiS : i ∈ vecSupp w2) (hjS : j ∈ vecSupp w2) (hmS : m ∈ vecSupp w2)
    (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j)
    {part : List (List ℕ)} (hpart : part ∈ parts3List) (hex : ExactPart3 (v i) (v j) (v m) part)
    (c_u : ℝ) (wu : Fin n → ℝ) (hcu : c_u ≠ 0) (hwu : IsSignVec wu)
    (hu_eq : (fun x => if x ∈ vecSupp w2 then 0 else v x) = c_u • wu)
    (hs123 : (vecSupp wu).card = 1 ∨ (vecSupp wu).card = 2 ∨ (vecSupp wu).card = 3) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  let S2 := vecSupp w2
  let a : Fin n → ℝ := fun x => if x ∈ S2 then v x else 0
  have hdot_v2 : ∀ b, dot v2 b ≠ 0 ↔ dot w2 b ≠ 0 := fun b => by
    have hlin : dot v2 b = c2 * dot w2 b := by
      rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [hlin]; exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero hc2 h⟩
  have hG_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by congr 1; ext b; simp [hdot_v2]
  have hS_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card =
      ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card := by congr 1; ext b; simp [hdot_v2]
  rw [hG_eq, hS_eq]
  have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ x ∈ S2, b1 x = b2 x) → (dot w2 b1 ≠ 0 ↔ dot w2 b2 ≠ 0) := by
    intro b1 b2 hEq
    have : dot w2 b1 = dot w2 b2 := by
      unfold dot; apply Finset.sum_congr rfl; intro x _
      by_cases hx : x ∈ S2
      · rw [hEq x hx]
      · have : w2 x = 0 := Classical.byContradiction fun h => hx (mem_vecSupp.mpr h); simp [this]
    rw [this]
  have hfub := fubini_equal_mag_compl_eq S2 (fun b => dot w2 b ≠ 0) hP_dep v c_u wu hcu hwu hu_eq
  have ha_supp : ∀ x, x ∉ S2 → a x = 0 := fun x hx => by simp [a, hx]
  have hex_a : ExactPart3 (a i) (a j) (a m) part := by dsimp only [a]; rw [if_pos hiS, if_pos hjS, if_pos hmS]; exact hex
  have ⟨hb2, hb3⟩ := three_coord_fiber_bound_tierABC hw2 hp ha_supp hiS hjS hmS hij hmi hmj hpart hex_a
  let tVal (k : ℕ) : ℝ := -(c_u * ((k : ℝ) - ((negSupp wu).card : ℝ)))
  let cCnt (k : ℕ) : ℕ := ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot a b = tVal k)).card
  have ht_inj : ∀ k1 k2 : ℕ, k1 ≠ k2 → tVal k1 ≠ tVal k2 := fun k1 k2 hne heq => by
    have hlin : c_u * ((k1 : ℝ) - (k2 : ℝ)) = 0 := by dsimp [tVal] at heq; linarith
    have hsub0 : (k1 : ℝ) - (k2 : ℝ) = 0 := (mul_eq_zero.mp hlin).resolve_left hcu
    have : (k1 : ℝ) = (k2 : ℝ) := by linarith
    exact hne (by exact_mod_cast this)
  have hG_pos : 0 < ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0)).card := by
    have hpartG := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
    rw [card_boolCubeOn, Fintype.card_fin] at hpartG
    have hneg_eq : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
        (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by ext b; simp
    rw [hneg_eq, hG_eq] at hpartG
    have hpos : 0 < 2 ^ n := by positivity
    rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  rcases hs123 with hs1 | hs2 | hs3
  · rw [hs1] at hfub
    have hsum : ∑ k ∈ Finset.range 2, (1 : ℕ).choose k * cCnt k = cCnt 0 + cCnt 1 := by
      simp [Finset.sum_range_succ]
    have hfub' : 2 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
        cCnt 0 + cCnt 1 := by rw [← hsum]; convert hfub
    have hbound := hb2 (tVal 0) (tVal 1) (ht_inj 0 1 (by decide))
    dsimp only [cCnt] at hfub'
    omega
  · rw [hs2] at hfub
    have hsum : ∑ k ∈ Finset.range 3, (2 : ℕ).choose k * cCnt k = cCnt 0 + 2 * cCnt 1 + cCnt 2 := by
      simp [Finset.sum_range_succ]
    have hfub' : 4 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
        cCnt 0 + 2 * cCnt 1 + cCnt 2 := by rw [← hsum]; convert hfub
    have hbound := hb3 (tVal 1) (tVal 0) (tVal 2)
      (ht_inj 1 0 (by decide)) (ht_inj 1 2 (by decide)) (ht_inj 0 2 (by decide))
    dsimp only [cCnt] at hfub'
    omega
  · rw [hs3] at hfub
    have hsum : ∑ k ∈ Finset.range 4, (3 : ℕ).choose k * cCnt k = cCnt 0 + 3 * cCnt 1 + 3 * cCnt 2 + cCnt 3 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      have h30 : Nat.choose 3 0 = 1 := by decide
      have h31 : Nat.choose 3 1 = 3 := by decide
      have h32 : Nat.choose 3 2 = 3 := by decide
      have h33 : Nat.choose 3 3 = 1 := by decide
      rw [h30, h31, h32, h33]; ring
    have hfub' : 8 * ((boolCubeOn (Fin n)).filter (fun b => dot w2 b ≠ 0 ∧ dot v b = 0)).card =
        cCnt 0 + 3 * cCnt 1 + 3 * cCnt 2 + cCnt 3 := by rw [← hsum]; convert hfub
    have hbound1 := hb3 (tVal 1) (tVal 0) (tVal 2)
      (ht_inj 1 0 (by decide)) (ht_inj 1 2 (by decide)) (ht_inj 0 2 (by decide))
    have hbound2 := hb3 (tVal 2) (tVal 1) (tVal 3)
      (ht_inj 2 1 (by decide)) (ht_inj 2 3 (by decide)) (ht_inj 1 3 (by decide))
    dsimp only [cCnt] at hfub'
    omega

end AguilarBinaryControllability
