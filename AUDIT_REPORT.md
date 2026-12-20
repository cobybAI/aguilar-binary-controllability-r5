> **Note (release candidate):** this is the independent audit of Gemini's original package. It was written before the repairs, and every defect it lists is fixed in this repository (see `CHANGES.md`). File paths in §7 refer to the audit package; here the corresponding material is in `checks/`, `verification/` and `provenance/`. The audit's unified theorem file `Unified.lean` is `Aguilar/AtMostFiveFactors.lean` here.

# Adversarial audit: Gemini's five-factor Aguilar theorem

Auditor: Claude (independent). Date: 18 Dec 2026. Package audited: `Aguilar-Five-Factor-Binary-Controllability-GitHub-Package.zip` (30 files, 24 Lean modules) and `Manuscript-Aguilar-Five-Factor-Binary-Controllability.pdf/.tex`. Scope: r ≤ 5 only (r ≥ 6 excluded on request). Nothing was published.

## 1. Verdict

**Mathematics: correct.** The Lean development compiles from source on my machine (Lean 4.20.0 + Mathlib tag v4.20.0, Mathlib built from scratch, no cache). There is no `sorry`, no `native_decide`, and no custom axiom. Every headline theorem depends only on `[propext, Classical.choice, Quot.sound]`. Definitions are faithful. Adversarial searches found no counterexample to anything.

**Publication readiness: NOT READY as submitted. Major revision needed; nothing invalidates the result.** The defects are in how the theorem is stated, what is actually formalized, and the scholarship. They are not in the core proof:

1. **The headline graph theorem is false as worded.** The abstract and intro say every connected graph with at most five irreducible factors is binary controllable. That omits *simple spectrum*. K₃ is a counterexample: χ = (x−2)(x+1)², r = 2, and no input b of any kind makes it controllable. Aguilar's conjecture assumes simple spectrum. (Repaired in §4.)
2. **The graph-level bridge is not formalized, and the paper never proves it.** Lean proves a statement about invariant subspaces. Getting from there to "(A,b) controllable" needs Perron–Frobenius, primary decomposition, a Galois-conjugation lemma, and the Krylov/PBH criterion. The paper gives one sentence and never mentions the Galois step, which is essential. So the claim "every theorem formally kernel-verified" overstates what was done. (Written proof supplied in §4.)
3. **No single Lean theorem covers r ≤ 5.** The r ≤ 4 library (`MainTheorem`) and the r = 5 library (`FiveFactorTheorem`) **cannot be imported together**, because both declare `AguilarBinaryControllability.IsTwinVec`. (Repaired in Lean, §4.)
4. Minor and presentation problems are listed in §5. The manuscript has no references, does not cite Aguilar, has no authors, misstates the P₄ example, uses overclaiming language ("sharp", "global mechanisms"), and the reproducibility claims are inaccurate.

Once fixes 1–4 and §5 are in, the result is publishable as a short, honest partial result toward Aguilar's conjecture. Novelty is plausible but not certified (§6). Its significance is modest (§6).

## 2. What is actually proved (statement integrity)

The formal theorem `aguilar_five_factors_controllable` says:

> A is any real 0/1 symmetric matrix with zero diagonal (`IsSimpleAdj`; **no connectivity**). v₁ is **any** strictly positive vector (it need not be an eigenvector). W₂..W₅ are nonzero A-invariant subspaces that are pairwise orthogonal, orthogonal to v₁, and pairwise spectrally disjoint (no shared real eigenvalue). Then ∃ b ∈ {0,1}ⁿ, b ≠ 0, b·v₁ > 0, and ∀m ∃ w ∈ W_m with b·w ≠ 0.

Checked by `#print` against the compiled environment:

- `dot u v = Σ u_i v_i` and `matVec A v = (Σ_j A_ij v_j)_i`. `boolCubeOn = piFinset {0,1}`. `IsSimpleAdj` = symmetric, zero diagonal, entries in {0,1}. All are correct and nothing is shadowed.
- The hypotheses are satisfiable, so the theorem is not vacuous. Example: the connected graph `ECfo` on 6 vertices, with edges 03 04 05 15 25 34 35, has χ = (x−1)·x·(x+1)(x+2)(x²−2x−2). That is simple spectrum with r = 5. b = 1 fails (Krylov det 0), and 12 binary inputs succeed (`code/ex.py`).
- The formal statement is **strictly stronger** than what the graph application needs. It allows disconnected graphs and an arbitrary positive v₁. That is good, and it made the statement a better target for falsification (§3).
- The eigenvector form `aguilar_five_factors_eigenvectors_controllable` is the core. The subspace form extracts one real eigenvector per W_m via the spectral theorem.

Proof architecture (checked by reading `FiveFactorTheorem.lean`): the case split on the twin count t, and in Regime C on the Tier-A count and the tier pattern, is exhaustive. The kernel confirms this. Two of the regime lemmas are purely linear-algebraic and use no graph structure: `single_twin_r5_controllable` (Regime B) and `no_twin_star_controllable` (Star). I attacked these directly (§3).

## 3. Verification work

### 3.1 Independent Lean build
- Toolchain: Lean 4.20.0 from GitHub releases. Mathlib was cloned at tag `v4.20.0`. The Mathlib cache host was blocked, so **all of Mathlib was compiled from source** (2,856 jobs). I wrote my own lakefile because the package ships none.
- `lake build Aguilar.FiveFactorTheorem Aguilar.HigherFactorMechanisms` built 22 modules. `lake build Aguilar.MainTheorem Aguilar.LittlewoodOffordOverlap` built the other 2. All 24 succeeded on the **unmodified** sources. The only warnings were linter notes; there were no errors. Logs: `logs/build.log`, `logs/build2.log`.
- My own `AuditCheck.lean` printed the definitions and `#print axioms` for all 13 headline theorems, including r ≤ 4 and the general-r lemmas. Each shows only `[propext, Classical.choice, Quot.sound]` (`logs/axioms.txt`).
- A source grep found no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `macro`/`elab`/`notation`, or `debug.skipKernelTC`.
- Note: `FiveFactorTheorem` does **not** depend on `MainTheorem` or `LittlewoodOffordOverlap`. The r ≤ 5 claim therefore rests on two separate libraries (see defect 3).

### 3.2 Attempts to falsify (all negative)
| Target | Search | Result |
|---|---|---|
| Formal eigenvector statement (strong form: any graph, any positive v₁) | All graphs n ≤ 7 (atlas, disconnected included), integer eigenvectors with entries in {−1,0,1}; n ≤ 6 with entries in {−2..2}; all 12,346 graphs n = 8 with entries in {−1,0,1}. LP check for a common positive v₁. | 0 counterexamples |
| Regime B lemma (pure linear algebra) | n = 5, entries in {−2..2}: twin v₂ plus 3 non-twin, pairwise orthogonal vectors with a common positive orthogonal vector | 0 |
| Star lemma (pure linear algebra; only orthogonality to the anchor is assumed) | Every Tier-A anchor; covers by 3 Tier-B/C/D vectors ⟂ anchor; n = 5,6 with entries {−2..2}, n = 7 with entries {−1,0,1} | 0 |
| Tier D ≤ 1/4 (unequal magnitudes) | All vectors with entries in {±1..±4}, support ≤ 7 | Maximum exactly 1/4 (attained, e.g., (−4,1)). Claim holds and is tight |
| Aguilar's conjecture itself | **Every** connected graph n ≤ 9 (geng), exact Krylov determinant (Bareiss) for the controlling b found | Holds for all 1+3+11+54+539+7,319+209,471 simple-spectrum graphs. The r = 5 graphs among those not controllable by b = 1: 2 (n=6), 8 (n=7), 101 (n=8), 1,696 (n=9) |

### 3.3 Hand re-derivations (all correct)
- **Twin cap:** if v = e_a − e_b is an eigenvector, row a gives λ = −A_ab ∈ {0, −1}. So at most 2 spectrally disjoint factors contain twin eigenvectors.
- **Equal-magnitude range:** at i ∈ P, λ = deg_P(i) − deg_N(i) ∈ [−q, p−1]. At i ∈ N, λ = deg_N(i) − deg_P(i) ∈ [−p, q−1]. Tier A therefore has λ ∈ {−2,−1,0,1}.
- **Parity:** summing rows over P and over N gives 2e(P,P) − 2e(N,N) = λ(p−q). If |p−q| = 1, λ is even. So signature (3,1) forces λ = 0. I also confirmed `verify_aguilar_r5.py`'s eigenvalue sets.
- **Tier densities:** (3,1), (4,2) give 3/8. (5,2), (6,3) give 5/16. (7,3), (8,4) give 35/128. Equal-magnitude cases with s ≥ 9 or unbalanced are ≤ 1/4. 35 = C(7,4) tuples, partitioned 1 + 24 + 10.
- **All-D union bound:** |∪H_m| ≤ 4(2ⁿ/4 − 1) + 1 < 2ⁿ.
- **Kraft:** Σ(|U_m ∩ cube| − 1) + 1 ≤ Σ 2^{dim U_m} − k + 1 < 2ⁿ.
- **Möbius criterion:** correct, but it is *equivalent* to the conclusion (P = Π(b·v_m) is nonzero somewhere on the cube iff some multilinear coefficient is nonzero). It is a reformulation, not a mechanism.

## 4. Repairs (done)

### 4.1 Correct statement of the main corollary
> **Theorem.** Let G be a connected simple graph whose adjacency matrix A has **simple spectrum**, and let χ_A have r ≤ 5 irreducible factors over ℚ. Then there is b ∈ {0,1}ⁿ with span{b, Ab, …, A^{n−1}b} = ℝⁿ.

Simple spectrum is necessary. If an eigenspace has dimension ≥ 2, it contains a nonzero vector orthogonal to b, so (A,b) is uncontrollable.

### 4.2 Proof of the bridge (missing from the paper)
Let u₁..u_n be an orthonormal eigenbasis with distinct eigenvalues λ_i.

**(a) Krylov criterion.** Write K = [b, Ab, …, A^{n−1}b] = U·diag(u_i·b)·V, where V_ij = λ_i^{j−1} is Vandermonde and det V ≠ 0. So K is invertible iff u_i·b ≠ 0 for all i. This is self-contained, so the PBH test is not needed.

**(b) Primary decomposition.** χ_A is squarefree, so χ_A = p₁⋯p_r with distinct monic irreducibles. Set W_m = ker p_m(A) = span{u_i : p_m(λ_i) = 0}. These are real, A-invariant, pairwise orthogonal, and spectrally disjoint (distinct irreducibles share no root).

**(c) Galois lemma.** Let b ∈ ℚⁿ and let λ be a root of p_m. If b·u_λ = 0, then b ⟂ W_m.
*Proof.* Let K = ℚ(λ). The rank of A − λI does not depend on the field, so ker_K(A − λI) is 1-dimensional, spanned by some y ∈ Kⁿ, and u_λ ∥ y. Let μ be any root of p_m. Since p_m is irreducible, there is a field embedding σ: K → ℝ with σ(λ) = μ (μ is real because A is symmetric). Then (A − μI)σ(y) = σ((A − λI)y) = 0, and σ(y) ≠ 0, so u_μ ∥ σ(y). Finally b·σ(y) = σ(b·y) = 0. ∎
Combining (a) and (c): for rational b, (A,b) is controllable ⟺ for every m there is w ∈ W_m with b·w ≠ 0.

**(d) Perron–Frobenius.** Since G is connected, λ_max is simple with eigenvector v₁ > 0. Then W_m ⟂ v₁ for every non-Perron factor. Any nonzero binary b has b·v₁ > 0, so b is not orthogonal to the Perron factor's subspace.

**(e)** Apply the unified Lean theorem below with k = r − 1 ≤ 4. ∎

### 4.3 Lean: one theorem for all r ≤ 5 (compiled)
- I renamed `IsTwinVec` to `IsTwinVecLO` in `LittlewoodOffordOverlap.lean` and `MainTheorem.lean` (`lean-repair/rename_IsTwinVec.patch`; the two definitions were logically identical). The libraries now import together.
- New file `lean-repair/Unified.lean` proves `aguilar_at_most_five_factors`. For n ≥ 1, any k ≤ 4 and any family W : Fin k → Submodule satisfying the same hypotheses, ∃ b ∈ {0,1}ⁿ, b ≠ 0, b·v₁ > 0, ∀m ∃w ∈ W_m, b·w ≠ 0. Axioms: `[propext, Classical.choice, Quot.sound]`.
- **Still unformalized:** steps (a)–(d) above. Formalizing them needs Galois embeddings of eigenvectors, the Krylov determinant, and Perron–Frobenius for irreducible nonnegative matrices. That is a substantial project. Until it is done, the paper should say "the subspace-level core is formalized; the reduction to controllability is proved on paper."

## 5. Other defects (to fix before submission)

**Major (presentation and scholarship)**
- There is **no bibliography**. The paper must cite Aguilar, *Strongly uncontrollable network topologies*, arXiv:1911.06398 (the conjecture is that no strongly uncontrollable graphs exist for A). It also needs citations for Godsil, *Controllable subsets in graphs* (Ann. Comb. 2012), Perron–Frobenius, and Littlewood–Offord/Erdős.
- "For r ≤ 4 … established previously" gives no citation. As far as I can tell, that result is the same author's `MainTheorem.lean`, not a published result. Say so.
- The author line is "Formalized and Certified in Lean 4". There are no human or AI authors and no disclosure of AI generation. That is unacceptable for submission.
- The "general-r mechanisms" are oversold. The twin cap, eigenvalue range and parity are correct but elementary. The Kraft bound is a union bound. The Möbius criterion restates the conclusion. The "common support vertex" criterion is trivial. Present these as lemmas, not "global mechanisms toward the unrestricted conjecture".

**Minor**
- P₄ remark: "W₂ = span{e₁−e₂, e₃−e₄}" is **not A-invariant** with the standard path labeling 1–2–3–4. The correct subspace is span{e₁−e₄, e₂−e₃} (the reversal-antisymmetric vectors). It only works under the relabeling 0–2–3–1 used in the Python script. The count 4 = 2^{4−2} is right. "Sharp" rests on this one example, which is not formalized.
- The Lean statement allows disconnected graphs and any positive v₁. The paper should say the formal result is stronger than needed. Right now it describes v₁ as the Perron vector.
- Reproducibility: the package ships no `lakefile` and no `lake-manifest.json`. The audit log's module list shows 23 files (it omits `HigherFactorMechanisms`) while the README says 24. "20,700+ lines" is accurate only with that file included.
- `verify_aguilar_r5.py` is called a "100% exhaustive verification suite", but it is a sanity check. It tests only sign vectors in {−1,0,1} for statements about arbitrary real vectors. Call it a sanity check.
- Lemma names in the paper sometimes differ from the Lean names (e.g. `cond_density_G23_tierA_pair`); check each one.

## 6. Originality and significance
- **Source:** Aguilar (2019) conjectures that strongly uncontrollable graphs do not exist for the adjacency matrix. Equivalently: connected plus simple spectrum implies some binary b is controlling. It is registered as an open target at lean4human (`L4H-20261211-…-AguilarAdjacencyMatrixBinaryControllability`), listed as undecided.
- **Searches:** I searched for "strongly uncontrollable" follow-ups, factor-count results, and Lean or trureturing/lean4human submissions. I found **no prior result** of the form "≤ r rational factors ⇒ binary controllable" for any r ≥ 2. The Galois reduction (§4.2c) is standard folklore in the walk-matrix literature, so it is not new.
- **Status: novelty plausible, not certified.** Not checked: Aguilar's later papers in full, the Godsil and Wang walk-matrix line in full, and Chinese-language literature. Gemini (literature role) should do a citation trace before any submission.
- **Significance (opinion):** modest. The conjecture is easy to confirm for small n (I did all n ≤ 9 in minutes). The r ≤ 5 class is a thin slice of graphs. Among graphs where b = 1 fails, most have r ≤ 4 at small n, but the share with r ≥ 6 grows with n. A full proof would need a new idea, and the paper says this itself. Suitable venues: a short note, or a Lean/AI-formalization venue, after the fixes.

## 7. Files
- `code/`: my adversarial searches (`strong_cex*.py`, `linear_cex.py`, `tiers.py`), the exhaustive conjecture check (`exhaust.py`), and the example (`ex.py`).
- `logs/`: Lean build logs, axiom printout, search outputs.
- `lean-repair/`: `Unified.lean`, `AuditCheck.lean`, the rename patch, and my `lakefile.lean`. To reproduce: clone mathlib4 at `v4.20.0` next to `lakefile.lean`, copy `Aguilar/*.lean`, apply the patch, then run `lake build Aguilar.FiveFactorTheorem Aguilar.MainTheorem` and `lake env lean Aguilar/Unified.lean`.
