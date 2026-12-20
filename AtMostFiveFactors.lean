import Aguilar.FiveFactorTheorem
import Aguilar.MainTheorem

/-!
# Audit repair: a single formal statement covering every `r ≤ 5`

`k = r - 1` is the number of non-Perron rational factors.

**Scope.** This is a statement about invariant subspaces (Theorem A of the paper). It does not
mention controllability, characteristic polynomials or connectivity; the graph-level corollary
(Theorem B) is derived on paper (paper, Section 2) and is not formalized here. Identifiers in
this development that contain `controllable` name subspace-level statements of this kind.

Before this repair the `r ≤ 4`
library (`MainTheorem`) and the `r = 5` library (`FiveFactorTheorem`) could not be imported
together (duplicate `IsTwinVec`); the audit renamed the `r ≤ 4` copy to `IsTwinVecLO`.
-/

namespace AguilarBinaryControllability

theorem aguilar_at_most_five_factors {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 4)
    {A : Fin n → Fin n → ℝ} (hA : IsSimpleAdj A)
    {v1 : Fin n → ℝ} (hv1 : ∀ x, 0 < v1 x)
    (W : Fin k → Submodule ℝ (Fin n → ℝ))
    (hne : ∀ m, ∃ w ∈ W m, w ≠ 0)
    (hinv : ∀ m, ∀ w ∈ W m, matVec A w ∈ W m)
    (hperp : ∀ m, ∀ w ∈ W m, dot w v1 = 0)
    (horth : ∀ i j, i ≠ j → ∀ wi ∈ W i, ∀ wj ∈ W j, dot wi wj = 0)
    (hspec : ∀ i j, i ≠ j → ∀ lam : ℝ, ∀ wi ∈ W i, wi ≠ 0 → matVec A wi = lam • wi →
        ∀ wj ∈ W j, wj ≠ 0 → matVec A wj ≠ lam • wj) :
    ∃ b ∈ boolCubeOn (Fin n), b ≠ 0 ∧ 0 < dot b v1 ∧ ∀ m, ∃ w ∈ W m, dot b w ≠ 0 := by
  have htop : ∃ w ∈ (⊤ : Submodule ℝ (Fin n → ℝ)), w ≠ 0 :=
    ⟨fun _ => 1, Submodule.mem_top, fun h => by
      have := congrFun h ⟨0, hn⟩; simp at this⟩
  interval_cases k
  · obtain ⟨b, hb, hb0, hb1, -, -⟩ := aguilar_three_factors_controllable hn hv1 ⊤ ⊤ htop htop
    exact ⟨b, hb, hb0, hb1, fun m => m.elim0⟩
  · obtain ⟨b, hb, hb0, hb1, h2, -⟩ :=
      aguilar_three_factors_controllable hn hv1 (W 0) (W 0) (hne 0) (hne 0)
    exact ⟨b, hb, hb0, hb1, fun m => by fin_cases m; exact h2⟩
  · obtain ⟨b, hb, hb0, hb1, h2, h3⟩ :=
      aguilar_three_factors_controllable hn hv1 (W 0) (W 1) (hne 0) (hne 1)
    exact ⟨b, hb, hb0, hb1, fun m => by fin_cases m <;> assumption⟩
  · obtain ⟨b, hb, hb0, hb1, h2, h3, h4⟩ :=
      aguilar_four_factors_controllable hA hv1 (W 0) (W 1) (W 2) (hne 0) (hne 1) (hne 2)
        (hinv 0) (hinv 1) (hinv 2) (hperp 0) (hperp 1) (hperp 2)
        (horth 0 1 (by decide)) (horth 0 2 (by decide)) (horth 1 2 (by decide))
        (hspec 0 1 (by decide)) (hspec 0 2 (by decide)) (hspec 1 2 (by decide))
    exact ⟨b, hb, hb0, hb1, fun m => by fin_cases m <;> assumption⟩
  · obtain ⟨b, hb, hb0, hb1, h2, h3, h4, h5⟩ :=
      aguilar_five_factors_controllable hA hv1 (W 0) (W 1) (W 2) (W 3)
        (hne 0) (hne 1) (hne 2) (hne 3) (hinv 0) (hinv 1) (hinv 2) (hinv 3)
        (hperp 0) (hperp 1) (hperp 2) (hperp 3)
        (horth 0 1 (by decide)) (horth 0 2 (by decide)) (horth 0 3 (by decide))
        (horth 1 2 (by decide)) (horth 1 3 (by decide)) (horth 2 3 (by decide))
        (hspec 0 1 (by decide)) (hspec 0 2 (by decide)) (hspec 0 3 (by decide))
        (hspec 1 2 (by decide)) (hspec 1 3 (by decide)) (hspec 2 3 (by decide))
    exact ⟨b, hb, hb0, hb1, fun m => by fin_cases m <;> assumption⟩

end AguilarBinaryControllability

#print axioms AguilarBinaryControllability.aguilar_at_most_five_factors
