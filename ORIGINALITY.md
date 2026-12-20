# Originality review (final, 18 Dec 2026)

Scope: is "Aguilar's conjecture holds when χ_A has at most five irreducible ℚ-factors" already known, or implied by known results?

## Relevant prior work found
| Work | What it proves | Relation to this result |
|---|---|---|
| C. O. Aguilar, *Strongly uncontrollable network topologies*, IEEE TCNS 7(2) (2020) 878–886, doi:10.1109/TCNS.2019.2951665; arXiv:1911.06398 | States the conjecture (no strongly uncontrollable graphs for A). Numerical search: none among connected graphs with n ≤ 10 | Source of the problem. Its numerics cover more graphs than our n ≤ 9 check |
| C. Godsil, *Controlling graphs* (talk, Tilburg, 2009); *Controllable subsets in graphs*, Ann. Comb. 16(4) (2012) 733–744, doi:10.1007/s00026-012-0156-3 | Talk: χ irreducible ⇒ (A, 1) controllable. Paper: controllable for some subset ⇒ simple spectrum | Settles r = 1 |
| A. Farrugia, *The rank of pseudo walk matrices: controllable and recalcitrant pairs*, OJDAM 3(3) (2020) 41–52 | Rank of a walk matrix = sum of degrees of some irreducible factors (Thm 12). χ irreducible ⇒ every walk vector controls (Thm 16). Repeated factor ⇒ none controls (Thm 18) | Thm 12 is essentially our Galois lemma (paper Lemma 5), so that lemma is **not new**. Cited |
| Sparsity-in-control survey, arXiv:2610.09787 (Oct 2026), §3.5.4 | Reports Aguilar's numerics. Visible text shows no new results on the A-conjecture | No overlap found |
| lean4human target `L4H-20261211-045430-6114-AguilarAdjacencyMatrixBinaryControllability` | Registers the conjecture as an open Lean target, status undecided | Confirms the conjecture is open as of Dec 2026 |
| trureturing issue #38623 | Concerns Aguilar's *twin graph* conjecture (a different statement) | No overlap |

## Searches run
Web searches (several phrasings) on: "Aguilar conjecture" plus binary controllability; "strongly uncontrollable" follow-ups 2020–2026; binary or 0-1 vector controllability with simple spectrum; irreducible factors, walk matrix and Galois; controllable subsets (Godsil, Farrugia, Sciriha); Lean formalizations. GitHub code search was unavailable (no linked account).

## Conclusion
- **No prior result was found** that proves the conjecture under a factor bound r ≥ 2. The r ≤ 5 theorem appears to be new.
- **Not new:**
  - the reduction to "b avoids every W_m^⊥" (Godsil/Farrugia circle of ideas; Farrugia Thm 12);
  - the r = 1 case;
  - the elementary auxiliary lemmas (twin eigenvalue in {0, −1}, integer range of equal-magnitude eigenvalues, union/counting bounds).
- **Not covered by this review:**
  - the full texts of Aguilar's later papers;
  - the full walk-matrix literature (W. Wang and coauthors, Liu–Siemons);
  - Chinese-language literature;
  - unpublished preprints outside arXiv.

  A human specialist in spectral graph theory or network controllability should confirm before any journal submission.
- **Significance (opinion):** a modest partial result. Its main interest is an unconditional statement for all n, with a kernel-checked core. It does not suggest a route to r ≥ 6.
