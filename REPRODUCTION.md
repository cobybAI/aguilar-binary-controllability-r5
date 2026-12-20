# Clean-room reproduction (19 Dec 2026)

Performed by Claude on a 4-core Linux container. Log: `cleanroom_build.log`.

1. Unpacked the release-candidate zip into an empty directory. There was no `.lake/` folder.
2. Ran `lake env true` with Lean 4.20.0. Lake **freshly cloned** mathlib and its 7 dependencies (batteries, aesop, Qq, proofwidgets, plausible, importGraph, LeanSearchClient, Cli) at the exact revisions in `lake-manifest.json`. mathlib resolved to `c211948581bde9846a99e32d97a03f0d5307c31e` (tag v4.20.0). The manifest was left unchanged.
3. The Mathlib cache server was blocked from this container, so Mathlib's compiled `.olean` files were copied in from an earlier from-source build. That build used the same toolchain and the same revision. Lake's trace check accepted them, and no Mathlib file was rebuilt.
4. Ran `lake build`. All 25 `Aguilar.*` modules and the root module compiled from the archive's sources (stage 1: 12 minutes). Exit code 0, linter warnings only.
5. Ran `lake env lean Verify.lean`. Every headline theorem reports `[propext, Classical.choice, Quot.sound]`.
6. Applied the RC2 edits, which change only comments in `AtMostFiveFactors.lean` and `Verify.lean`, and rebuilt incrementally (stage 2). Exit codes 0, and the axioms are unchanged.

What this does **not** show: a from-scratch Mathlib build was not repeated for this archive. One was done during the audit (18 Dec 2026, `audit_build_original_sources_part*.log`).
