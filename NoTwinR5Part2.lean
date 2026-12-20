/-
  Aguilar/NoTwinR5Part2.lean

  Regime C (t = 0, no twin-pair eigenvectors) — Part 2:
    1. `unequal_mag_supp6_le_15_64`: Any unequal-magnitude vector with support ≥ 6
       satisfies `|L_t| ≤ (15/64) · 2^n` for every affine slice `t` (via a 5-element
       strictly increasing partial-sum chain on 4 auxiliary coordinates).
    2. `slice_inter_good_le_of_compl_bound`: General coordinate-splitting Fubini bound
       on `{b ∈ {0,1}^n | P b ∧ v·b = 0}` whenever `P` depends only on a coordinate
       set `U` and `v|_{U^c}` has uniform affine slice density ≤ `M_n / M_d`.
    3. `cond_density_equal_mag_tierD_lt_one_third`: For every `v2 ∈ {Tier A, B, C}`
       and every equal-magnitude Tier D vector `v` orthogonal to `v2`,
       `P(H_v | H_{v2}^c) < 1/3` unconditionally.
    4. `cond_density_large_compl_lt_one_third`: For every `v2 ∈ {Tier A, B, C}`
       and every Tier D vector `v` with `v|_{S_2^c}` unequal-magnitude or
       equal-magnitude of support ≥ 5, `P(H_v | H_{v2}^c) < 1/3`.
-/
import Aguilar.NoTwinR5

namespace AguilarBinaryControllability

open scoped BigOperators
open scoped Classical

/-! ### 1. Finite Certificate for Equal-Magnitude Tier D Conditional Density `< 1/3` -/

private lemma cond_equal_mag_tierD_cert :
    ∀ p1 ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
    ∀ s2 ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ),
    ∀ q2 ∈ List.range (s2 + 1),
    ∀ e ∈ List.range (min p1.1 s2 / 2 + 1),
      e = 0 ∨
      ¬ (4 * s2.choose q2 ≤ 2 ^ s2) ∨
      (2 * e = p1.1 ∧ 2 * e = s2 ∧ (p1.2 + q2) % 2 ≠ e % 2) ∨
      3 * (s2.choose q2 * 2 ^ (p1.1 - 2 * e) - overlapNum p1.1 p1.2 s2 q2 e e) <
        2 ^ (p1.1 + s2 - 2 * e) - p1.1.choose p1.2 * 2 ^ (s2 - 2 * e) := by
  decide

/-! ### 2. Unequal-Magnitude Support ≥ 6 Bound (`≤ 15/64`) -/

private lemma four_nonzero_five_subset_sums (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ (f : Fin 5 → Bool × Bool × Bool × Bool),
      Function.Injective (fun k : Fin 5 =>
        let (x1, x2, x3, x4) := f k
        (if x1 then a else 0) + (if x2 then b else 0) +
        (if x3 then c else 0) + (if x4 then d else 0)) := by
  let pa : Bool := decide (0 < a)
  let pb : Bool := decide (0 < b)
  let pc : Bool := decide (0 < c)
  let pd : Bool := decide (0 < d)
  let f : Fin 5 → Bool × Bool × Bool × Bool := ![
    (!pa, !pb, !pc, !pd),
    ( pa, !pb, !pc, !pd),
    ( pa,  pb, !pc, !pd),
    ( pa,  pb,  pc, !pd),
    ( pa,  pb,  pc,  pd)
  ]
  have hstep : ∀ x : ℝ, x ≠ 0 →
      (if !decide (0 < x) then x else 0) < (if decide (0 < x) then x else 0) := by
    intro x hx
    by_cases hpos : 0 < x
    · simp [hpos]
    · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
      simp [hpos, hneg]
  let val : Fin 5 → ℝ := fun k =>
    let (x1, x2, x3, x4) := f k
    (if x1 then a else 0) + (if x2 then b else 0) +
    (if x3 then c else 0) + (if x4 then d else 0)
  have h01 : val 0 < val 1 := by simp only [val, f, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hstep a ha]
  have h12 : val 1 < val 2 := by simp only [val, f]; dsimp; linarith [hstep b hb]
  have h23 : val 2 < val 3 := by simp only [val, f]; dsimp; linarith [hstep c hc]
  have h34 : val 3 < val 4 := by simp only [val, f]; dsimp; linarith [hstep d hd]
  have hstrict : StrictMono val := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  exact ⟨f, hstrict.injective⟩

/-- **Unequal-Magnitude Support ≥ 6 Slice Bound (`≤ 15/64`):**
If `v : Fin n → ℝ` has two nonzero entries `v i, v j` with `|v i| ≠ |v j|` and
`(vecSupp v).card ≥ 6`, then every affine slice `{b ∈ {0,1}^n | dot v b = t}` has
size at most `(15/64) · 2^n`. -/
theorem unequal_mag_supp6_le_15_64 {n : ℕ} (v : Fin n → ℝ) (t : ℝ)
    {i j : Fin n} (hij : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (hne : v i ≠ v j) (hsum : v i + v j ≠ 0)
    (hsupp6 : 6 ≤ (vecSupp v).card) :
    64 * ((boolCubeOn (Fin n)).filter (fun b => dot v b = t)).card ≤ 15 * 2 ^ n := by
  have hi_mem : i ∈ vecSupp v := mem_vecSupp.mpr hi
  have hj_mem : j ∈ vecSupp v := mem_vecSupp.mpr hj
  have hrem_card : 4 ≤ ((vecSupp v).erase i |>.erase j).card := by
    have h1 : ((vecSupp v).erase i).card = (vecSupp v).card - 1 := Finset.card_erase_of_mem hi_mem
    have hj_in : j ∈ (vecSupp v).erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_mem⟩
    have h2 : (((vecSupp v).erase i).erase j).card = ((vecSupp v).erase i).card - 1 :=
      Finset.card_erase_of_mem hj_in
    omega
  obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq hrem_card
  obtain ⟨a, S3, haS3, rfl, hS3_card⟩ : ∃ a S3, a ∉ S3 ∧ S4 = insert a S3 ∧ S3.card = 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
    exact ⟨a, S4.erase a, Finset.notMem_erase a S4, (Finset.insert_erase ha).symm, by rw [Finset.card_erase_of_mem ha, hS4_card]⟩
  obtain ⟨b, S2, hbS2, rfl, hS2_card⟩ : ∃ b S2, b ∉ S2 ∧ S3 = insert b S2 ∧ S2.card = 2 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
    exact ⟨b, S3.erase b, Finset.notMem_erase b S3, (Finset.insert_erase hb).symm, by rw [Finset.card_erase_of_mem hb, hS3_card]⟩
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hS2_card
  have hmem_rem : ∀ x ∈ ({a, b, c, d} : Finset (Fin n)), x ≠ i ∧ x ≠ j ∧ v x ≠ 0 := by
    intro x hx
    have hx' := hS4_sub hx
    rw [Finset.mem_erase, Finset.mem_erase] at hx'
    exact ⟨hx'.2.1, hx'.1, mem_vecSupp.mp hx'.2.2⟩
  have ha_info := hmem_rem a (by simp)
  have hb_info := hmem_rem b (by simp)
  have hc_info := hmem_rem c (by simp)
  have hd_info := hmem_rem d (by simp)
  have hab : a ≠ b := fun h => haS3 (by rw [h]; simp)
  have hac : a ≠ c := fun h => haS3 (by rw [h]; simp)
  have had : a ≠ d := fun h => haS3 (by rw [h]; simp)
  have hbc : b ≠ c := fun h => hbS2 (by rw [h]; simp)
  have hbd : b ≠ d := fun h => hbS2 (by rw [h]; simp)
  let S6 : Finset (Fin n) := {i, j, a, b, c, d}
  have hS6_card : S6.card = 6 := by
    have h1 : i ∉ ({j, a, b, c, d} : Finset (Fin n)) := by
      simp [hij, ha_info.1.symm, hb_info.1.symm, hc_info.1.symm, hd_info.1.symm]
    have h2 : j ∉ ({a, b, c, d} : Finset (Fin n)) := by
      simp [ha_info.2.1.symm, hb_info.2.1.symm, hc_info.2.1.symm, hd_info.2.1.symm]
    have h3 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab, hac, had]
    have h4 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc, hbd]
    have h5 : c ∉ ({d} : Finset (Fin n)) := by simp [hcd]
    simp only [S6, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
      Finset.card_insert_of_notMem h5, Finset.card_singleton]
  have h6_le_n : 6 ≤ n := by
    calc 6 = S6.card := hS6_card.symm
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ S6
      _ = n := Fintype.card_fin n
  let R : Finset (Fin n) := Finset.univ \ S6
  have hR_card : R.card = n - 6 := by
    rw [Finset.card_sdiff (Finset.subset_univ S6), Finset.card_univ, Fintype.card_fin, hS6_card]
  let proj : (Fin n → ℝ) → (Fin n → ℝ) := fun x k => if k ∈ R then x k else 0
  let H := (boolCubeOn (Fin n)).filter (fun x => dot v x = t)
  let base : Finset (Fin n → ℝ) := (boolCubeOn (Fin n)).image proj
  have hbase_card : base.card ≤ 2 ^ (n - 6) := by
    let restrict : (Fin n → ℝ) → ({k : Fin n // k ∈ R} → ℝ) := fun y k => y k.1
    have hinj : Set.InjOn restrict base := by
      intro y1 hy1 y2 hy2 heq
      rcases Finset.mem_image.mp hy1 with ⟨x1, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x2, _, rfl⟩
      ext k
      by_cases hk : k ∈ R
      · have := congr_fun heq ⟨k, hk⟩
        simpa [restrict, proj, hk] using this
      · simp [proj, hk]
    have hsub : base.image restrict ⊆ boolCubeOn {k : Fin n // k ∈ R} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [mem_boolCubeOn]; intro k
      have hxk := mem_boolCubeOn.mp hx k.1
      simpa [restrict, proj, k.2] using hxk
    calc base.card = (base.image restrict).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (boolCubeOn {k : Fin n // k ∈ R}).card := Finset.card_le_card hsub
      _ = 2 ^ Fintype.card {k : Fin n // k ∈ R} := card_boolCubeOn _
      _ = 2 ^ R.card := by rw [Fintype.card_coe]
      _ = 2 ^ (n - 6) := by rw [hR_card]
  have hfiber : ∀ y ∈ base, (H.filter (fun x => proj x = y)).card ≤ 15 := by
    intro y _
    let F := H.filter (fun x => proj x = y)
    let pat : (Fin n → ℝ) → Bool × Bool × Bool × Bool :=
      fun x => (decide (x a = 1), decide (x b = 1), decide (x c = 1), decide (x d = 1))
    have hpat_inj : Set.InjOn pat F := by
      intro x1 hx1 x2 hx2 hpeq
      have hx1H := (Finset.mem_filter.mp hx1).1
      have hx1p := (Finset.mem_filter.mp hx1).2
      have hx2H := (Finset.mem_filter.mp hx2).1
      have hx2p := (Finset.mem_filter.mp hx2).2
      have h1cube := mem_boolCubeOn.mp (Finset.mem_filter.mp hx1H).1
      have h2cube := mem_boolCubeOn.mp (Finset.mem_filter.mp hx2H).1
      have h1dot : dot v x1 = t := (Finset.mem_filter.mp hx1H).2
      have h2dot : dot v x2 = t := (Finset.mem_filter.mp hx2H).2
      have hbit : ∀ k : Fin n, decide (x1 k = 1) = decide (x2 k = 1) → x1 k = x2 k := by
        intro k hd
        rcases h1cube k with h10 | h11 <;> rcases h2cube k with h20 | h21
        · rw [h10, h20]
        · exfalso; simp [h10, h21] at hd
        · exfalso; simp [h11, h20] at hd
        · rw [h11, h21]
      have ha_eq : x1 a = x2 a := hbit a (congr_arg Prod.fst hpeq)
      have hb_eq : x1 b = x2 b := hbit b (congr_arg (fun p => p.2.1) hpeq)
      have hc_eq : x1 c = x2 c := hbit c (congr_arg (fun p => p.2.2.1) hpeq)
      have hd_eq : x1 d = x2 d := hbit d (congr_arg (fun p => p.2.2.2) hpeq)
      have hR_eq : ∀ k ∈ R, x1 k = x2 k := by
        intro k hk
        have := congr_fun (hx1p.trans hx2p.symm) k
        simpa [proj, hk] using this
      have hij_eq : v i * x1 i + v j * x1 j = v i * x2 i + v j * x2 j := by
        have hdiff : ∑ k : Fin n, v k * (x1 k - x2 k) = 0 := by
          have : ∑ k : Fin n, v k * (x1 k - x2 k) = dot v x1 - dot v x2 := by
            simp only [dot, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
          rw [this, h1dot, h2dot, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)] at hdiff
        have hrest0 : ∑ k ∈ (Finset.univ.erase i).erase j, v k * (x1 k - x2 k) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          by_cases hka : k = a
          · rw [hka, ha_eq, sub_self, mul_zero]
          · by_cases hkb : k = b
            · rw [hkb, hb_eq, sub_self, mul_zero]
            · by_cases hkc : k = c
              · rw [hkc, hc_eq, sub_self, mul_zero]
              · by_cases hkd : k = d
                · rw [hkd, hd_eq, sub_self, mul_zero]
                · have hkR : k ∈ R := by
                    simp only [R, S6, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, true_and, not_or]
                    exact ⟨hki, hkj, hka, hkb, hkc, hkd⟩
                  rw [hR_eq k hkR, sub_self, mul_zero]
        rw [hrest0, add_zero] at hdiff
        linarith
      have hxi_eq : x1 i = x2 i ∧ x1 j = x2 j := by
        rcases h1cube i with h1i | h1i <;> rcases h1cube j with h1j | h1j <;>
        rcases h2cube i with h2i | h2i <;> rcases h2cube j with h2j | h2j <;>
        simp [h1i, h1j, h2i, h2j] at hij_eq ⊢ <;>
        first | exact ⟨rfl, rfl⟩ | exact absurd hij_eq hi | exact absurd hij_eq.symm hi
              | exact absurd hij_eq hj | exact absurd hij_eq.symm hj
              | exact absurd hij_eq hne | exact absurd hij_eq.symm hne
              | exact absurd hij_eq hsum | exact absurd hij_eq.symm hsum
      ext k
      by_cases hki : k = i
      · rw [hki]; exact hxi_eq.1
      · by_cases hkj : k = j
        · rw [hkj]; exact hxi_eq.2
        · by_cases hka : k = a
          · rw [hka]; exact ha_eq
          · by_cases hkb : k = b
            · rw [hkb]; exact hb_eq
            · by_cases hkc : k = c
              · rw [hkc]; exact hc_eq
              · by_cases hkd : k = d
                · rw [hkd]; exact hd_eq
                · exact hR_eq k (by
                    simp only [R, S6, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                      Finset.mem_singleton, true_and, not_or]
                    exact ⟨hki, hkj, hka, hkb, hkc, hkd⟩)
    obtain ⟨f5, hf5_inj⟩ := four_nonzero_five_subset_sums (v a) (v b) (v c) (v d)
      ha_info.2.2 hb_info.2.2 hc_info.2.2 hd_info.2.2
    have hnot_all : ¬ (∀ k : Fin 5, f5 k ∈ F.image pat) := by
      intro hall
      let Rsum : ℝ := ∑ k ∈ R, v k * y k
      let g : Fin 5 → Fin 4 := fun k =>
        let x := Classical.choose (Finset.mem_image.mp (hall k))
        if x i = 0 then (if x j = 0 then 0 else 1) else (if x j = 0 then 2 else 3)
      have hnot_inj : ¬ Function.Injective g := by
        intro hinj
        have hle := Fintype.card_le_of_injective g hinj
        simp at hle
      rw [Function.Injective] at hnot_inj
      push_neg at hnot_inj
      obtain ⟨k1, k2, hgeq, hk12⟩ := hnot_inj
      let x1 := Classical.choose (Finset.mem_image.mp (hall k1))
      let x2 := Classical.choose (Finset.mem_image.mp (hall k2))
      have hx1_spec := Classical.choose_spec (Finset.mem_image.mp (hall k1))
      have hx2_spec := Classical.choose_spec (Finset.mem_image.mp (hall k2))
      have hx1_cube := mem_boolCubeOn.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx1_spec.1).1).1
      have hx2_cube := mem_boolCubeOn.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2_spec.1).1).1
      have hx1_dot : dot v x1 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hx1_spec.1).1).2
      have hx2_dot : dot v x2 = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2_spec.1).1).2
      have hx1_p : proj x1 = y := (Finset.mem_filter.mp hx1_spec.1).2
      have hx2_p : proj x2 = y := (Finset.mem_filter.mp hx2_spec.1).2
      have hij_same : x1 i = x2 i ∧ x1 j = x2 j := by
        change (if x1 i = 0 then (if x1 j = 0 then (0 : Fin 4) else 1) else (if x1 j = 0 then 2 else 3)) =
               (if x2 i = 0 then (if x2 j = 0 then (0 : Fin 4) else 1) else (if x2 j = 0 then 2 else 3)) at hgeq
        have h1i' : x1 i = 0 ∨ x1 i = 1 := hx1_cube i
        have h1j' : x1 j = 0 ∨ x1 j = 1 := hx1_cube j
        have h2i' : x2 i = 0 ∨ x2 i = 1 := hx2_cube i
        have h2j' : x2 j = 0 ∨ x2 j = 1 := hx2_cube j
        rcases h1i' with h1i | h1i <;> rcases h1j' with h1j | h1j <;>
        rcases h2i' with h2i | h2i <;> rcases h2j' with h2j | h2j <;>
        simp [h1i, h1j, h2i, h2j] at hgeq ⊢
      have hdot_split : ∀ x : Fin n → ℝ, (∀ k, x k = 0 ∨ x k = 1) → proj x = y →
          dot v x = v i * x i + v j * x j +
            ((if (pat x).1 then v a else 0) + (if (pat x).2.1 then v b else 0) +
             (if (pat x).2.2.1 then v c else 0) + (if (pat x).2.2.2 then v d else 0)) + Rsum := by
        intro x hxc hxp
        have hval : ∀ k : Fin n, v k * x k = if decide (x k = 1) then v k else 0 := by
          intro k; rcases hxc k with h0 | h1
          · simp [h0]
          · simp [h1]
        have hS6_union : Finset.univ = S6 ∪ R := by
          ext k; simp only [R, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
          exact em (k ∈ S6)
        have hdisj : Disjoint S6 R := Finset.disjoint_sdiff
        unfold dot
        rw [hS6_union, Finset.sum_union hdisj]
        have hR_eq' : ∑ k ∈ R, v k * x k = Rsum := by
          apply Finset.sum_congr rfl; intro k hk
          have := congr_fun hxp k; simp only [proj, hk, ite_true] at this; rw [this]
        rw [hR_eq']
        have h1 : i ∉ ({j, a, b, c, d} : Finset (Fin n)) := by
          simp [hij, ha_info.1.symm, hb_info.1.symm, hc_info.1.symm, hd_info.1.symm]
        have h2 : j ∉ ({a, b, c, d} : Finset (Fin n)) := by
          simp [ha_info.2.1.symm, hb_info.2.1.symm, hc_info.2.1.symm, hd_info.2.1.symm]
        have h3 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab, hac, had]
        have h4 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc, hbd]
        have h5 : c ∉ ({d} : Finset (Fin n)) := by simp [hcd]
        simp only [S6, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
          Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton, pat]
        rw [hval a, hval b, hval c, hval d]; ring
      have hd1 := hdot_split x1 hx1_cube hx1_p
      have hd2 := hdot_split x2 hx2_cube hx2_p
      rw [hx1_dot, hx1_spec.2] at hd1
      rw [hx2_dot, hx2_spec.2] at hd2
      rw [hij_same.1, hij_same.2] at hd1
      have hsum_eq :
          (let (b1, b2, b3, b4) := f5 k1; (if b1 then v a else 0) + (if b2 then v b else 0) + (if b3 then v c else 0) + (if b4 then v d else 0)) =
          (let (b1, b2, b3, b4) := f5 k2; (if b1 then v a else 0) + (if b2 then v b else 0) + (if b3 then v c else 0) + (if b4 then v d else 0)) := by
        have heq12 := hd1.symm.trans hd2
        dsimp only; convert add_left_cancel (add_right_cancel heq12)
      exact hk12 (hf5_inj hsum_eq)
    push_neg at hnot_all
    obtain ⟨k0, hk0⟩ := hnot_all
    have hsub : F.image pat ⊆ Finset.univ.erase (f5 k0) := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => hk0 (h ▸ hp), Finset.mem_univ p⟩
    calc F.card = (F.image pat).card := (Finset.card_image_of_injOn hpat_inj).symm
      _ ≤ (Finset.univ.erase (f5 k0)).card := Finset.card_le_card hsub
      _ = Fintype.card (Bool × Bool × Bool × Bool) - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = 15 := by decide
  have hH_card : H.card = ∑ y ∈ base, (H.filter (fun x => proj x = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, base, Finset.mem_image]
      constructor
      · intro hx; exact ⟨proj x, ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro y1 _ y2 _ hne
      show Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hsum_le : H.card ≤ 15 * base.card := by
    rw [hH_card]
    calc ∑ y ∈ base, (H.filter (fun x => proj x = y)).card
        ≤ ∑ _y ∈ base, 15 := Finset.sum_le_sum hfiber
      _ = 15 * base.card := by simp [mul_comm]
  have hpow : 2 ^ n = 64 * 2 ^ (n - 6) := by
    have : 2 ^ n = 2 ^ 6 * 2 ^ (n - 6) := by rw [← pow_add, Nat.add_sub_of_le h6_le_n]
    linarith
  calc 64 * H.card ≤ 64 * (15 * base.card) := Nat.mul_le_mul_left 64 hsum_le
    _ = 15 * (64 * base.card) := by ring
    _ ≤ 15 * (64 * 2 ^ (n - 6)) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left 64 hbase_card)
    _ = 15 * 2 ^ n := by rw [hpow]

/-! ### 3. General Coordinate-Splitting Fubini Bound -/

theorem slice_inter_good_le_of_compl_bound {n : ℕ} (U : Finset (Fin n))
    (P : (Fin n → ℝ) → Prop)
    (hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ i ∈ U, b1 i = b2 i) → (P b1 ↔ P b2))
    (v : Fin n → ℝ) (Mn Md : ℕ)
    (hu_bound : ∀ t : ℝ,
      Md * ((boolCubeOn (Fin n)).filter (fun b => dot (fun i => if i ∈ U then 0 else v i) b = t)).card ≤
        Mn * 2 ^ n) :
    Md * ((boolCubeOn (Fin n)).filter (fun b => P b ∧ dot v b = 0)).card ≤
      Mn * ((boolCubeOn (Fin n)).filter P).card := by
  let u : Fin n → ℝ := fun i => if i ∈ U then 0 else v i
  let a : Fin n → ℝ := fun i => if i ∈ U then v i else 0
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
      rw [Finset.mem_filter] at hb
      rw [Finset.mem_filter, Finset.mem_product]
      have hmeq : merge (projU b, projC b) = b := by
        ext i; by_cases hi : i ∈ U <;> simp [merge, projU, projC, hi]
      refine ⟨⟨?_, ?_⟩, by rw [hmeq]; exact hb.2⟩
      · rw [mem_boolCubeOn]; intro i; exact mem_boolCubeOn.mp hb.1 i.1
      · rw [mem_boolCubeOn]; intro i; exact mem_boolCubeOn.mp hb.1 i.1
    · intro b1 _ b2 _ heq
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      ext i; by_cases hi : i ∈ U
      · exact congr_fun h1 ⟨i, hi⟩
      · exact congr_fun h2 ⟨i, hi⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨merge p, Finset.mem_filter.mpr ⟨hmerge_mem p (Finset.mem_product.mpr hp.1), hp.2⟩, ?_⟩
      ext i <;> simp [projU, projC, merge, i.2]
  have hu_AC : ∀ t : ℝ,
      Md * (AC.filter (fun y => dot u (merge (0, y)) = t)).card ≤ Mn * AC.card := by
    intro t
    have h1 := hu_bound t
    rw [hmerge_bij] at h1
    have hind : ∀ p : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ),
        dot u (merge p) = dot u (merge (0, p.2)) := by
      intro p; unfold dot; apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ U <;> simp [u, merge, hi]
    have hfilt : (AU ×ˢ AC).filter (fun p => dot u (merge p) = t) =
        AU ×ˢ (AC.filter (fun y => dot u (merge (0, y)) = t)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_product, hind]; tauto
    rw [hfilt, Finset.card_product] at h1
    have hAU_pos : 0 < AU.card := by rw [card_boolCubeOn]; positivity
    have hprod_eq : AU.card * AC.card = 2 ^ n := by
      rw [card_boolCubeOn, card_boolCubeOn, ← pow_add]
      have hsum : Fintype.card {i : Fin n // i ∈ U} + Fintype.card {i : Fin n // i ∉ U} = n := by
        rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        exact Nat.add_sub_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ U)
      rw [hsum]
    rw [← hprod_eq] at h1
    have h2 : AU.card * (Md * (AC.filter (fun y => dot u (merge (0, y)) = t)).card) ≤
        AU.card * (Mn * AC.card) := by linarith
    exact Nat.le_of_mul_le_mul_left h2 hAU_pos
  have hb1 : ((boolCubeOn (Fin n)).filter (fun b => P b ∧ dot v b = 0)).card = ((AU ×ˢ AC).filter (fun p => P (merge p) ∧ dot v (merge p) = 0)).card := by convert hmerge_bij (fun b => P b ∧ dot v b = 0)
  have hb2 : ((boolCubeOn (Fin n)).filter P).card = ((AU ×ˢ AC).filter (fun p => P (merge p))).card := by convert hmerge_bij P
  rw [hb1, hb2]
  have hP_ind : ∀ p : ({i : Fin n // i ∈ U} → ℝ) × ({i : Fin n // i ∉ U} → ℝ),
      P (merge p) ↔ P (merge (p.1, 0)) := by
    intro p; apply hP_dep; intro i hi; simp [merge, hi]
  let GU := AU.filter (fun x => P (merge (x, 0)))
  have hG_card : ((AU ×ˢ AC).filter (fun p => P (merge p))).card = GU.card * AC.card := by
    have : (AU ×ˢ AC).filter (fun p => P (merge p)) = GU ×ˢ AC := by
      ext p; simp only [GU, Finset.mem_filter, Finset.mem_product, hP_ind]; tauto
    rw [this, Finset.card_product]
  rw [hG_card]
  have hL_card : ((AU ×ˢ AC).filter (fun p => P (merge p) ∧ dot v (merge p) = 0)).card =
      ∑ x ∈ GU, (AC.filter (fun y => dot u (merge (0, y)) = -dot a (merge (x, 0)))).card := by
    have hEq : (AU ×ˢ AC).filter (fun p => P (merge p) ∧ dot v (merge p) = 0) =
        GU.biUnion (fun x => (AC.filter (fun y => dot u (merge (0, y)) = -dot a (merge (x, 0)))).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, GU]
      constructor
      · rintro ⟨⟨hx, hy⟩, hP, hdot⟩
        refine ⟨x, ⟨hx, (hP_ind (x, y)).mp hP⟩, y, ⟨hy, ?_⟩, rfl⟩
        rw [hv_split] at hdot
        have ha_eq : dot a (merge (x, y)) = dot a (merge (x, 0)) := by
          unfold dot; apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ U <;> simp [a, merge, hi]
        have hu_eq : dot u (merge (x, y)) = dot u (merge (0, y)) := by
          unfold dot; apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ U <;> simp [u, merge, hi]
        linarith
      · rintro ⟨x', ⟨hx', hPx'⟩, y', ⟨hy', hdot'⟩, hxy⟩
        injection hxy with hx_eq hy_eq; subst hx_eq; subst hy_eq
        refine ⟨⟨hx', hy'⟩, (hP_ind (x', y')).mpr hPx', ?_⟩
        rw [hv_split]
        have ha_eq : dot a (merge (x', y')) = dot a (merge (x', 0)) := by
          unfold dot; apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ U <;> simp [a, merge, hi]
        have hu_eq : dot u (merge (x', y')) = dot u (merge (0, y')) := by
          unfold dot; apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ U <;> simp [u, merge, hi]
        linarith
    rw [hEq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro x _
      exact Finset.card_image_of_injective _ (fun y1 y2 h => by injection h)
    · intro x1 _ x2 _ hne
      show Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨y1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨y2, _, h⟩
      injection h with hx _; exact hne hx.symm
  rw [hL_card, Finset.mul_sum]
  calc ∑ x ∈ GU, Md * (AC.filter (fun y => dot u (merge (0, y)) = -dot a (merge (x, 0)))).card
      ≤ ∑ _x ∈ GU, Mn * AC.card := Finset.sum_le_sum (fun x _ => hu_AC _)
    _ = GU.card * (Mn * AC.card) := by simp
    _ = Mn * (GU.card * AC.card) := by ring

/-! ### 4. Conditional Density `< 1/3` for Equal-Magnitude Tier D Vectors -/

private lemma mem_tierABC_fst_le8 :
    ∀ p ∈ ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)),
      p.1 ≤ 8 := by decide

private lemma mem_2_to_12 (x : ℕ) (h1 : 2 ≤ x) (h2 : x ≤ 12) :
    x ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ) := by
  interval_cases x <;> simp

private lemma overlapNum_zero_zero (s1 q1 s2 q2 : ℕ) :
    overlapNum s1 q1 s2 q2 0 0 = s1.choose q1 * s2.choose q2 := by
  unfold overlapNum
  simp

private lemma choose_middle_le_five_sixteenths : ∀ s : ℕ, 5 ≤ s → 16 * s.choose (s / 2) ≤ 5 * 2 ^ s := by
  intro s hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction m with
  | zero => decide
  | succ m ih =>
    have hstep : (5 + m + 1).choose ((5 + m + 1) / 2) ≤ 2 * (5 + m).choose ((5 + m) / 2) := by
      rcases Nat.even_or_odd (5 + m) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        have h1 : (k + k + 1) / 2 = k := by omega
        have h2 : (k + k) / 2 = k := by omega
        rw [h1, h2]
        rcases k with _ | k'
        · simp
        · rw [Nat.choose_succ_succ]
          have hle : (k' + 1 + (k' + 1)).choose k' ≤ (k' + 1 + (k' + 1)).choose (k' + 1) := by
            have := Nat.choose_le_middle k' (k' + 1 + (k' + 1))
            have hd : (k' + 1 + (k' + 1)) / 2 = k' + 1 := by omega
            rwa [hd] at this
          simp only [Nat.succ_eq_add_one] at *; omega
      · rw [hk]
        have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
        simp only [Nat.succ_eq_add_one] at *; omega
    have hpow : 2 ^ (5 + (m + 1)) = 2 * 2 ^ (5 + m) := by
      rw [show 5 + (m + 1) = (5 + m) + 1 by omega, pow_succ]; ring
    rw [show 5 + (m + 1) = (5 + m) + 1 by omega] at *
    omega

set_option maxHeartbeats 800000 in
theorem cond_density_equal_mag_tierD_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2)
    (hD : IsTierD v) (hdv : dot v2 v = 0)
    (heq : ∃ (c : ℝ) (w : Fin n → ℝ), c ≠ 0 ∧ IsSignVec w ∧ v = c • w) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  have h2_sign : ∃ (c2 : ℝ) (w2 : Fin n → ℝ), c2 ≠ 0 ∧ IsSignVec w2 ∧ v2 = c2 • w2 ∧
      ((vecSupp w2).card, (negSupp w2).card) ∈
        ([(3, 1), (3, 2), (4, 2), (5, 2), (5, 3), (6, 3), (7, 3), (7, 4), (8, 4)] : List (ℕ × ℕ)) := by
    rcases h2 with ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩ | ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩ | ⟨_, c2, w2, hc2, hw2, hv2, hsp⟩
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h3, h1 | h2'⟩ | ⟨h4, h2'⟩
      · simp [h3, h1]
      · simp [h3, h2']
      · simp [h4, h2']
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h5, h2' | h3⟩ | ⟨h6, h3⟩
      · simp [h5, h2']
      · simp [h5, h3]
      · simp [h6, h3]
    · refine ⟨c2, w2, hc2, hw2, hv2, ?_⟩
      rcases hsp with ⟨h7, h3 | h4⟩ | ⟨h8, h4⟩
      · simp [h7, h3]
      · simp [h7, h4]
      · simp [h8, h4]
  rcases h2_sign with ⟨c2, w2, hc2, hw2, hv2_eq, hp1_mem⟩
  rcases heq with ⟨c, w, hc, hw, hv_eq⟩
  have hdot_w2 : ∀ b, dot v2 b = c2 * dot w2 b := fun b => by
    rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdot_w : ∀ b, dot v b = c * dot w b := fun b => by
    rw [hv_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hdw : dot w2 w = 0 := by
    have : dot v2 v = c2 * c * dot w2 w := by
      rw [hv2_eq, hv_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this] at hdv
    exact (mul_eq_zero.mp hdv).resolve_left (mul_ne_zero hc2 hc)
  have hG_pos : 0 < ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
    have hcard_H2 : 2 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)).card < 2 ^ n := by
      have hpos : 0 < 2 ^ n := by positivity
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
    rw [card_boolCubeOn, Fintype.card_fin] at hpart
    have hneg_eq : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
        (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by ext b; simp
    rw [hneg_eq] at hpart
    omega
  let S2 := vecSupp w2
  let S := vecSupp w
  by_cases hs' : 5 ≤ (S \ S2).card
  · have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ i ∈ S2, b1 i = b2 i) → (dot v2 b1 ≠ 0 ↔ dot v2 b2 ≠ 0) := by
      intro b1 b2 hagree
      have : dot w2 b1 = dot w2 b2 := by
        unfold dot; apply Finset.sum_congr rfl; intro i _
        by_cases hi : i ∈ S2
        · rw [hagree i hi]
        · have hw0 : w2 i = 0 := Classical.byContradiction fun h => hi (mem_vecSupp.mpr h)
          simp [hw0]
      simp [hdot_w2, this]
    let u : Fin n → ℝ := fun i => if i ∈ S2 then 0 else v i
    let uw : Fin n → ℝ := fun i => if i ∈ S2 then 0 else w i
    have huw_sign : IsSignVec uw := fun i => by
      by_cases hi : i ∈ S2
      · right; left; simp [uw, hi]
      · simpa [uw, hi] using hw i
    have huw_supp : vecSupp uw = S \ S2 := by
      ext i; simp only [mem_vecSupp, Finset.mem_sdiff, S, S2, uw]
      by_cases hi : i ∈ vecSupp w2 <;> simp [hi] <;> tauto
    have h16 := slice_inter_good_le_of_compl_bound S2 (fun b => dot v2 b ≠ 0) hP_dep v 5 16 (fun t => by
      have hscale : (boolCubeOn (Fin n)).filter (fun b => dot u b = t) =
          (boolCubeOn (Fin n)).filter (fun b => dot uw b = t / c) := by
        ext b; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
        · have hlin : dot u b = c * dot uw b := by
            unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            by_cases hi : i ∈ S2 <;> simp [u, uw, hv_eq, hi] <;> ring
          rw [hlin] at hd; field_simp [hc]; linarith
        · have hlin : dot u b = c * dot uw b := by
            unfold dot; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            by_cases hi : i ∈ S2 <;> simp [u, uw, hv_eq, hi] <;> ring
          rw [hlin, hd]; field_simp [hc]
      rw [hscale]
      have hsc := equal_mag_slice_card huw_sign (t / c)
      rw [Fintype.card_fin] at hsc
      split_ifs at hsc with hex
      · rw [hsc]
        set k := Classical.choose hex
        have hsu_le : (vecSupp uw).card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (vecSupp uw)
        have hpow : 2 ^ n = 2 ^ (vecSupp uw).card * 2 ^ (n - (vecSupp uw).card) := by
          rw [← pow_add, Nat.add_sub_of_le hsu_le]
        have hmid := Nat.choose_le_middle k (vecSupp uw).card
        have h516 := choose_middle_le_five_sixteenths (vecSupp uw).card (by rw [huw_supp]; exact hs')
        rw [hpow]
        calc 16 * ((vecSupp uw).card.choose k * 2 ^ (n - (vecSupp uw).card))
            ≤ 16 * ((vecSupp uw).card.choose ((vecSupp uw).card / 2) * 2 ^ (n - (vecSupp uw).card)) :=
              Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hmid)
          _ = (16 * (vecSupp uw).card.choose ((vecSupp uw).card / 2)) * 2 ^ (n - (vecSupp uw).card) := by ring
          _ ≤ (5 * 2 ^ (vecSupp uw).card) * 2 ^ (n - (vecSupp uw).card) := Nat.mul_le_mul_right _ h516
          _ = 5 * (2 ^ (vecSupp uw).card * 2 ^ (n - (vecSupp uw).card)) := by ring
      · rw [hsc]; simp)
    have h16' : 16 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card ≤ 5 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by convert h16
    omega
  · push_neg at hs'
    let H2 := (boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)
    let H := (boolCubeOn (Fin n)).filter (fun b => dot v b = 0)
    have hG_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card = 2 ^ n - H2.card := by
      have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
      rw [card_boolCubeOn, Fintype.card_fin] at hpart
      have hneg_eq : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
          (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by ext b; simp
      rw [hneg_eq] at hpart
      change H2.card + ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card = 2 ^ n at hpart
      omega
    have hL_eq : ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card = H.card - (H2 ∩ H).card := by
      have hsub : (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0) = H \ H2 := by
        ext b; simp only [H, H2, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsub]
      have hs := Finset.card_sdiff_add_card_inter H H2
      rw [Finset.inter_comm] at hs; omega
    rw [hG_eq, hL_eq]
    have hH2_eq : H2 = (boolCubeOn (Fin n)).filter (fun b => dot w2 b = 0) := by
      ext b; simp [H2, hdot_w2, hc2]
    have hH_eq : H = (boolCubeOn (Fin n)).filter (fun b => dot w b = 0) := by
      ext b; simp [H, hdot_w, hc]
    have hov_eq : (((boolCubeOn (Fin n)).filter (fun b => dot w2 b = 0)) ∩
        ((boolCubeOn (Fin n)).filter (fun b => dot w b = 0))).card =
        overlapNum (vecSupp w2).card (negSupp w2).card (vecSupp w).card (negSupp w).card
          ((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = w i)).card
          ((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = -w i)).card *
        2 ^ (n - (vecSupp w2 ∪ vecSupp w).card) := by
      have hbase := equal_mag_overlap_card_eq hw2 hw (negSupp w2).card (negSupp w).card
      simp only [sub_self, Fintype.card_fin] at hbase
      have hun_eq : (vecSupp w2 ∪ vecSupp w).card =
          (vecSupp w2).card + (vecSupp w).card -
          (((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = w i)).card +
           ((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = -w i)).card) := by
        have hu := Finset.card_union_add_card_inter (vecSupp w2) (vecSupp w)
        have hpart : ((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = w i)).card +
            ((vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = -w i)).card =
            (vecSupp w2 ∩ vecSupp w).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · rintro ⟨h1, h2'⟩
              have hne1 : w2 i ≠ 0 := mem_vecSupp.mp h1
              have hne2 : w i ≠ 0 := mem_vecSupp.mp h2'
              rcases hw2 i with a | a | a <;> (try exact absurd a hne1) <;>
              rcases hw i with b | b | b <;> (try exact absurd b hne2)
              · exact Or.inl ⟨⟨h1, h2'⟩, by linarith⟩
              · exact Or.inr ⟨⟨h1, h2'⟩, by linarith⟩
              · exact Or.inr ⟨⟨h1, h2'⟩, by linarith⟩
              · exact Or.inl ⟨⟨h1, h2'⟩, by linarith⟩
          · rw [Finset.disjoint_left]; intro i hi1 hi2
            have h1 := (Finset.mem_filter.mp hi1).2
            have h2' := (Finset.mem_filter.mp hi2).2
            have hne : w2 i ≠ 0 := mem_vecSupp.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hi1).1).1
            exact hne (by linarith)
        omega
      rw [hun_eq]
      convert hbase
    rw [← hH2_eq, ← hH_eq] at hov_eq
    set E := (vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = w i)
    set D := (vecSupp w2 ∩ vecSupp w).filter (fun i => w2 i = -w i)
    have hED_disj : Disjoint E D := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2' := (Finset.mem_filter.mp hi2).2
      have hne : w2 i ≠ 0 := mem_vecSupp.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hi1).1).1
      exact hne (by linarith)
    have hED_union : E ∪ D = vecSupp w2 ∩ vecSupp w := by
      ext i; simp only [E, D, Finset.mem_union, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · rintro ⟨h1, h2'⟩
        have hne1 : w2 i ≠ 0 := mem_vecSupp.mp h1
        have hne2 : w i ≠ 0 := mem_vecSupp.mp h2'
        rcases hw2 i with a | a | a <;> (try exact absurd a hne1) <;>
        rcases hw i with b | b | b <;> (try exact absurd b hne2)
        · exact Or.inl ⟨⟨h1, h2'⟩, by linarith⟩
        · exact Or.inr ⟨⟨h1, h2'⟩, by linarith⟩
        · exact Or.inr ⟨⟨h1, h2'⟩, by linarith⟩
        · exact Or.inl ⟨⟨h1, h2'⟩, by linarith⟩
    have hED_eq : E.card = D.card := by
      have hsum : dot w2 w = (E.card : ℝ) - (D.card : ℝ) := by
        have h1 : dot w2 w = ∑ i ∈ vecSupp w2 ∩ vecSupp w, w2 i * w i := by
          unfold dot; symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          rw [Finset.mem_inter, not_and_or] at hi
          rcases hi with h | h
          · have : w2 i = 0 := Classical.byContradiction fun hne => h (mem_vecSupp.mpr hne)
            simp [this]
          · have : w i = 0 := Classical.byContradiction fun hne => h (mem_vecSupp.mpr hne)
            simp [this]
        rw [h1, ← hED_union, Finset.sum_union hED_disj]
        have hE : ∑ i ∈ E, w2 i * w i = (E.card : ℝ) := by
          trans ∑ _i ∈ E, (1 : ℝ)
          · apply Finset.sum_congr rfl; intro i hi
            have h1' := (Finset.mem_filter.mp hi).2
            have hne1 : w2 i ≠ 0 := mem_vecSupp.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1
            rcases hw2 i with a | a | a
            · rw [← h1', a]; norm_num
            · exact absurd a hne1
            · rw [← h1', a]; norm_num
          · simp
        have hD' : ∑ i ∈ D, w2 i * w i = -(D.card : ℝ) := by
          trans ∑ _i ∈ D, (-1 : ℝ)
          · apply Finset.sum_congr rfl; intro i hi
            have h1' := (Finset.mem_filter.mp hi).2
            have hne1 : w2 i ≠ 0 := mem_vecSupp.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1
            rcases hw2 i with a | a | a
            · have hw1 : w i = 1 := by linarith
              rw [a, hw1]; norm_num
            · exact absurd a hne1
            · have hw1 : w i = -1 := by linarith
              rw [a, hw1]; norm_num
          · simp
        rw [hE, hD']; ring
      rw [hsum] at hdw
      exact Nat.cast_injective (by linarith : (E.card : ℝ) = (D.card : ℝ))
    set e := E.card
    have hinter_card : (S2 ∩ S).card = 2 * e := by
      change (vecSupp w2 ∩ vecSupp w).card = 2 * e
      rw [← hED_union, Finset.card_union_of_disjoint hED_disj, ← hED_eq]; ring
    have hunion_card : (S2 ∪ S).card = S2.card + S.card - 2 * e := by
      have hu := Finset.card_union_add_card_inter S2 S
      rw [hinter_card] at hu; omega
    have h2e_le1 : 2 * e ≤ S2.card := by
      rw [← hinter_card]; exact Finset.card_le_card Finset.inter_subset_left
    have h2e_le2 : 2 * e ≤ S.card := by
      rw [← hinter_card]; exact Finset.card_le_card Finset.inter_subset_right
    have hu_le_n : (S2 ∪ S).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (S2 ∪ S)
    have hH2_card : H2.card = S2.card.choose (negSupp w2).card * 2 ^ (n - S2.card) := by
      rw [hH2_eq]
      have hc' := equal_mag_slice_card hw2 0
      have hq_ex : ∃ k : ℕ, (0 : ℝ) + ((negSupp w2).card : ℝ) = (k : ℝ) := ⟨(negSupp w2).card, by simp⟩
      rw [dif_pos hq_ex, Fintype.card_fin] at hc'
      have hch : Classical.choose hq_ex = (negSupp w2).card := by
        have hs : ((Classical.choose hq_ex : ℕ) : ℝ) = ((negSupp w2).card : ℝ) := by linarith only [Classical.choose_spec hq_ex]
        exact Nat.cast_inj.mp hs
      rwa [hch] at hc'
    have hH_card : H.card = S.card.choose (negSupp w).card * 2 ^ (n - S.card) := by
      rw [hH_eq]
      have hc' := equal_mag_slice_card hw 0
      have hq_ex : ∃ k : ℕ, (0 : ℝ) + ((negSupp w).card : ℝ) = (k : ℝ) := ⟨(negSupp w).card, by simp⟩
      rw [dif_pos hq_ex, Fintype.card_fin] at hc'
      have hch : Classical.choose hq_ex = (negSupp w).card := by
        have hs : ((Classical.choose hq_ex : ℕ) : ℝ) = ((negSupp w).card : ℝ) := by linarith only [Classical.choose_spec hq_ex]
        exact Nat.cast_inj.mp hs
      rwa [hch] at hc'
    by_cases he0 : e = 0
    · rw [← hED_eq, he0, overlapNum_zero_zero] at hov_eq
      change (H2 ∩ H).card = S2.card.choose (negSupp w2).card * S.card.choose (negSupp w).card *
        2 ^ (n - (S2 ∪ S).card) at hov_eq
      have hpow_prod : (H2 ∩ H).card * 2 ^ n = H2.card * H.card := by
        rw [hov_eq, hH2_card, hH_card, hunion_card, he0]
        have hS2_le : S2.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S2
        have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hexp : (n - (S2.card + S.card - 2 * 0)) + n = (n - S2.card) + (n - S.card) := by omega
        calc S2.card.choose (negSupp w2).card * S.card.choose (negSupp w).card *
              2 ^ (n - (S2.card + S.card - 2 * 0)) * 2 ^ n
            = S2.card.choose (negSupp w2).card * S.card.choose (negSupp w).card *
              2 ^ ((n - (S2.card + S.card - 2 * 0)) + n) := by rw [pow_add]; ring
          _ = S2.card.choose (negSupp w2).card * S.card.choose (negSupp w).card *
              2 ^ ((n - S2.card) + (n - S.card)) := by rw [hexp]
          _ = S2.card.choose (negSupp w2).card * 2 ^ (n - S2.card) *
              (S.card.choose (negSupp w).card * 2 ^ (n - S.card)) := by rw [pow_add]; ring
      have h4H : 4 * H.card ≤ 2 ^ n := hD
      have hpos : 0 < 2 ^ n := by positivity
      have hG_pos' : 0 < 2 ^ n - H2.card := by omega
      have hmul : 4 * (H.card - (H2 ∩ H).card) * 2 ^ n ≤ (2 ^ n - H2.card) * 2 ^ n := by
        have hle_inter : (H2 ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
        have hle_H2 : H2.card ≤ 2 ^ n := by
          have : H2 ⊆ boolCubeOn (Fin n) := Finset.filter_subset _ _
          have := Finset.card_le_card this; rwa [card_boolCubeOn, Fintype.card_fin] at this
        have h1 : (H.card - (H2 ∩ H).card) * 2 ^ n = H.card * (2 ^ n - H2.card) := by
          rw [Nat.sub_mul, Nat.mul_sub, hpow_prod, mul_comm H2.card H.card]
        calc 4 * (H.card - (H2 ∩ H).card) * 2 ^ n
            = 4 * ((H.card - (H2 ∩ H).card) * 2 ^ n) := by ring
          _ = (4 * H.card) * (2 ^ n - H2.card) := by rw [h1]; ring
          _ ≤ 2 ^ n * (2 ^ n - H2.card) := Nat.mul_le_mul_right _ h4H
          _ = (2 ^ n - H2.card) * 2 ^ n := by ring
      have h4le : 4 * (H.card - (H2 ∩ H).card) ≤ 2 ^ n - H2.card := Nat.le_of_mul_le_mul_right hmul hpos
      omega
    · have hS2_le8 : S2.card ≤ 8 := mem_tierABC_fst_le8 _ hp1_mem
      have hS_eq : S.card = 2 * e + (S \ S2).card := by
        have hs := Finset.card_sdiff_add_card_inter S S2
        rw [Finset.inter_comm, hinter_card] at hs; omega
      have hS_ge2 : 2 ≤ S.card := by omega
      have hS_le12 : S.card ≤ 12 := by omega
      have hS_mem : S.card ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List ℕ) :=
        mem_2_to_12 S.card hS_ge2 hS_le12
      have hq_le : (negSupp w).card ≤ S.card := by
        apply Finset.card_le_card; intro i hi
        simp only [negSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact mem_vecSupp.mpr (by linarith only [hi])
      have htierD_bin : 4 * S.card.choose (negSupp w).card ≤ 2 ^ S.card := by
        have h4H : 4 * H.card ≤ 2 ^ n := hD
        rw [hH_card] at h4H
        have hS_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hpow : 2 ^ n = 2 ^ S.card * 2 ^ (n - S.card) := by rw [← pow_add, Nat.add_sub_of_le hS_le]
        rw [hpow] at h4H
        have hpos : 0 < 2 ^ (n - S.card) := by positivity
        exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact h4H) hpos
      have hcert := cond_equal_mag_tierD_cert (S2.card, (negSupp w2).card) hp1_mem
        S.card hS_mem (negSupp w).card (List.mem_range.mpr (by omega))
        e (List.mem_range.mpr (by omega))
      rcases hcert with he0' | hnotD | ⟨hfull1, hfull2, hpar⟩ | hineq
      · exact absurd he0' he0
      · exact absurd htierD_bin hnotD
      · exfalso
        have hsub1 : S2 ∩ S = S2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub2 : S2 ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hS_eq_S2 : S = S2 := hsub2.symm.trans hsub1
        have hsymm : (negSupp w2 \ negSupp w).card + (negSupp w \ negSupp w2).card = D.card := by
          have hun : (negSupp w2 \ negSupp w) ∪ (negSupp w \ negSupp w2) = D := by
            ext i; simp only [Finset.mem_union, Finset.mem_sdiff, negSupp, Finset.mem_filter,
              Finset.mem_univ, true_and, D, Finset.mem_inter]
            constructor
            · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
              · have hi2 : i ∈ S2 := mem_vecSupp.mpr (by linarith only [h1])
                have hi1 : i ∈ S := by rw [hS_eq_S2]; exact hi2
                have hne : w i ≠ 0 := mem_vecSupp.mp hi1
                rcases hw i with a | a | a
                · exact absurd a h2'
                · exact absurd a hne
                · exact ⟨⟨hi2, hi1⟩, by linarith only [h1, a]⟩
              · have hi1 : i ∈ S := mem_vecSupp.mpr (by linarith only [h1])
                have hi2 : i ∈ S2 := by rw [← hS_eq_S2]; exact hi1
                have hne : w2 i ≠ 0 := mem_vecSupp.mp hi2
                rcases hw2 i with a | a | a
                · exact absurd a h2'
                · exact absurd a hne
                · exact ⟨⟨hi2, hi1⟩, by linarith only [h1, a]⟩
            · rintro ⟨⟨hi2, hi1⟩, hneg⟩
              have hne2 : w2 i ≠ 0 := mem_vecSupp.mp hi2
              have hne1 : w i ≠ 0 := mem_vecSupp.mp hi1
              rcases hw2 i with a | a | a <;> (try exact absurd a hne2) <;>
              rcases hw i with b | b | b <;> (try exact absurd b hne1)
              · exfalso; linarith only [a, b, hneg]
              · exact Or.inl ⟨a, by linarith only [b]⟩
              · exact Or.inr ⟨b, by linarith only [a]⟩
              · exfalso; linarith only [a, b, hneg]
          rw [← hun, Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; intro i h1 h2'
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2').1
        have hs1 := Finset.card_sdiff_add_card_inter (negSupp w2) (negSupp w)
        have hs2 := Finset.card_sdiff_add_card_inter (negSupp w) (negSupp w2)
        rw [Finset.inter_comm] at hs2
        have hpar_ok : ((negSupp w2).card + (negSupp w).card) % 2 = e % 2 := by omega
        exact hpar hpar_ok
      · rw [← hED_eq] at hov_eq
        generalize overlapNum S2.card (negSupp w2).card S.card (negSupp w).card e e = ov at hov_eq hineq
        set d := n - (S2 ∪ S).card
        have hpow_pos : 0 < 2 ^ d := by positivity
        have h1 : 2 ^ n = 2 ^ (S2.card + S.card - 2 * e) * 2 ^ d := by
          rw [← pow_add, show (S2.card + S.card - 2 * e) + d = n by omega]
        have h2' : H2.card = S2.card.choose (negSupp w2).card * 2 ^ (S.card - 2 * e) * 2 ^ d := by
          rw [hH2_card, mul_assoc, ← pow_add, show (S.card - 2 * e) + d = n - S2.card by omega]
        have h3' : H.card = S.card.choose (negSupp w).card * 2 ^ (S2.card - 2 * e) * 2 ^ d := by
          rw [hH_card, mul_assoc, ← pow_add, show (S2.card - 2 * e) + d = n - S.card by omega]
        have h4' : (H2 ∩ H).card = ov * 2 ^ d := hov_eq
        rw [h1, h2', h3', h4', ← Nat.sub_mul, ← Nat.sub_mul, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hineq hpow_pos

/-! ### 5. Conditional Density `< 1/3` for Unequal-Magnitude Tier D with Large `u` -/

theorem cond_density_large_compl_lt_one_third {n : ℕ} {v2 v : Fin n → ℝ}
    (h2 : IsTierA v2 ∨ IsTierB v2 ∨ IsTierC v2)
    (h2_sign : ∃ (c2 : ℝ) (w2 : Fin n → ℝ), c2 ≠ 0 ∧ IsSignVec w2 ∧ v2 = c2 • w2)
    (hu_large : ∀ (w2 : Fin n → ℝ), (∃ c2 : ℝ, c2 ≠ 0 ∧ IsSignVec w2 ∧ v2 = c2 • w2) →
      let u : Fin n → ℝ := fun i => if i ∈ vecSupp w2 then 0 else v i
      (∃ i j : Fin n, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0 ∧ u i ≠ u j ∧ u i + u j ≠ 0) ∨
      (∃ (c : ℝ) (uw : Fin n → ℝ), c ≠ 0 ∧ IsSignVec uw ∧ u = c • uw ∧ 5 ≤ (vecSupp uw).card)) :
    3 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card <
      ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
  rcases h2_sign with ⟨c2, w2, hc2, hw2, hv2_eq⟩
  have hG_pos : 0 < ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by
    have hcard_H2 : 2 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b = 0)).card < 2 ^ n := by
      have hpos : 0 < 2 ^ n := by positivity
      rcases h2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hpart := Finset.filter_card_add_filter_neg_card_eq_card (s := boolCubeOn (Fin n)) (p := fun b => dot v2 b = 0)
    rw [card_boolCubeOn, Fintype.card_fin] at hpart
    have hneg_eq : (boolCubeOn (Fin n)).filter (fun b => ¬ dot v2 b = 0) =
        (boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0) := by ext b; simp
    rw [hneg_eq] at hpart
    omega
  have hdot_w2 : ∀ b, dot v2 b = c2 * dot w2 b := fun b => by
    rw [hv2_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hP_dep : ∀ b1 b2 : Fin n → ℝ, (∀ i ∈ vecSupp w2, b1 i = b2 i) → (dot v2 b1 ≠ 0 ↔ dot v2 b2 ≠ 0) := by
    intro b1 b2 hagree
    have : dot w2 b1 = dot w2 b2 := by
      unfold dot; apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ vecSupp w2
      · rw [hagree i hi]
      · have hw0 : w2 i = 0 := Classical.byContradiction fun h => hi (mem_vecSupp.mpr h)
        simp [hw0]
    simp [hdot_w2, this]
  have h16 := slice_inter_good_le_of_compl_bound (vecSupp w2) (fun b => dot v2 b ≠ 0) hP_dep v 5 16 (fun t => by
    rcases hu_large w2 ⟨c2, hc2, hw2, hv2_eq⟩ with ⟨i, j, hij, hi, hj, hne, hsum⟩ | ⟨c, uw, hc, huw, hu_eq, hs5⟩
    · have h4 := unequal_mag_affine_le_quarter (fun k => if k ∈ vecSupp w2 then 0 else v k) t hij hi hj hne hsum
      rw [Fintype.card_fin] at h4; omega
    · have hscale : (boolCubeOn (Fin n)).filter (fun b => dot (fun i => if i ∈ vecSupp w2 then 0 else v i) b = t) =
          (boolCubeOn (Fin n)).filter (fun b => dot uw b = t / c) := by
        ext b; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hb, hd⟩; refine ⟨hb, ?_⟩)
        · have hlin : dot (fun i => if i ∈ vecSupp w2 then 0 else v i) b = c * dot uw b := by
            rw [hu_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [hlin] at hd; field_simp [hc]; linarith
        · have hlin : dot (fun i => if i ∈ vecSupp w2 then 0 else v i) b = c * dot uw b := by
            rw [hu_eq]; simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          rw [hlin, hd]; field_simp [hc]
      rw [hscale]
      have hsc := equal_mag_slice_card huw (t / c)
      rw [Fintype.card_fin] at hsc
      split_ifs at hsc with hex
      · rw [hsc]
        set k := Classical.choose hex
        have hsu_le : (vecSupp uw).card ≤ n := by
          simpa [Fintype.card_fin] using Finset.card_le_univ (vecSupp uw)
        have hpow : 2 ^ n = 2 ^ (vecSupp uw).card * 2 ^ (n - (vecSupp uw).card) := by
          rw [← pow_add, Nat.add_sub_of_le hsu_le]
        have hmid := Nat.choose_le_middle k (vecSupp uw).card
        have h516 := choose_middle_le_five_sixteenths (vecSupp uw).card hs5
        rw [hpow]
        calc 16 * ((vecSupp uw).card.choose k * 2 ^ (n - (vecSupp uw).card))
            ≤ 16 * ((vecSupp uw).card.choose ((vecSupp uw).card / 2) * 2 ^ (n - (vecSupp uw).card)) :=
              Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hmid)
          _ = (16 * (vecSupp uw).card.choose ((vecSupp uw).card / 2)) * 2 ^ (n - (vecSupp uw).card) := by ring
          _ ≤ (5 * 2 ^ (vecSupp uw).card) * 2 ^ (n - (vecSupp uw).card) := Nat.mul_le_mul_right _ h516
          _ = 5 * (2 ^ (vecSupp uw).card * 2 ^ (n - (vecSupp uw).card)) := by ring
      · rw [hsc]; simp)
  have h16' : 16 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0 ∧ dot v b = 0)).card ≤ 5 * ((boolCubeOn (Fin n)).filter (fun b => dot v2 b ≠ 0)).card := by convert h16
  omega

#print axioms unequal_mag_supp6_le_15_64
#print axioms slice_inter_good_le_of_compl_bound
#print axioms cond_density_equal_mag_tierD_lt_one_third
#print axioms cond_density_large_compl_lt_one_third

end AguilarBinaryControllability
