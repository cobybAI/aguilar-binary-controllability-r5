# Changes relative to Gemini's original package

Checksums of Gemini's original Lean files: `provenance/gemini-original/SHA256SUMS_original_lean.txt`.

## Lean
1. `Aguilar/LittlewoodOffordOverlap.lean`, `Aguilar/MainTheorem.lean`: renamed `IsTwinVec` to `IsTwinVecLO` (`provenance/rename_IsTwinVec.patch`). Before this change, `MainTheorem` (r ≤ 4) and `FiveFactorTheorem` (r = 5) could not be imported together: both declared `AguilarBinaryControllability.IsTwinVec`, with logically identical bodies. No proof was changed.
2. New `Aguilar/AtMostFiveFactors.lean`: theorem `aguilar_at_most_five_factors`, one statement for every k ≤ 4 (r ≤ 5), proved from the existing components.
3. New `Aguilar.lean` (root module), `Verify.lean` (statement and axiom printout), `lakefile.lean` and `lake-manifest.json` (the original shipped none), with Mathlib pinned to `v4.20.0`.
4. All other Lean files are byte-identical to Gemini's originals.

## Manuscript (rewritten: `paper/main.tex`)
- **Statement fixed.** The original headline omitted simple spectrum, which made it false (K₃).
- **Two levels separated.** Theorem A (kernel-verified, subspace level) is now distinct from Theorem B (graph level, proved on paper). Added the full proof of the reduction: Krylov factorization, Galois conjugation lemma, Perron–Frobenius.
- **References added.** The original had none: Aguilar 2020, Godsil 2009/2012, Farrugia 2020, Lean 4, Mathlib, nauty.
- **P₄ example corrected.** The original subspace span{e₁−e₂, e₃−e₄} is not A-invariant for the path 1–2–3–4. The correct subspace is span{e₁−e₄, e₂−e₃}.
- **Overstated claims removed:**
  - "global mechanisms toward the unrestricted conjecture" → "elementary auxiliary lemmas";
  - "sharp arbitrary-r Spectral Kraft theorem" → counting bound plus one example;
  - "100% exhaustive verification suite" → the original Python file is a sanity check;
  - "established previously" for r ≤ 4 → it is part of this development.
- **Authorship and disclosure.** The author line "Formalized and Certified in Lean 4" is replaced by an explicit statement of AI authorship and provenance.
- **New section on independent computational checks.**

## Release candidate 2 (final pre-release inspection)
- **Certification boundary made explicit.** Gemini's Lean identifiers and docstrings use "controllable" and "Aguilar Conjecture for r ≤ 5" for subspace-level statements. A scope note was added to the README, the paper (status paragraph), the `AtMostFiveFactors.lean` docstring and `Verify.lean`. Gemini's files remain byte-identical apart from the rename.
- **Paper, regime t ≥ 2.** The proof sketch said two hyperplanes "cannot cover" the subcube. Without graph structure they can (the barrier example). The text now says the proof uses the eigenvector equations of v₄ and v₅.
- **Paper, computational checks.** The search against the t = 1 step covered only n = 5, not "n ≤ 7". Corrected.
- **References.** The r = 1 irreducibility statement is now attributed to Godsil's 2009 talk only (not verified in the 2012 paper). Godsil 2012 now carries issue 16(4), pages 733–744, confirmed via the bibliography of arXiv:1511.05080.
- **Reproduction.** New clean-room build from this archive, with dependencies freshly cloned from the pinned manifest. It replaces the RC1 log, which contained a failed first attempt of `Verify.lean` (an import-order error that was fixed before RC1 shipped). See `verification/REPRODUCTION.md`.
- README build-time estimate corrected.
