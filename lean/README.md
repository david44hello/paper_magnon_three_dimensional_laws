<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization (zero of five main theorems complete): Lean proves two results from Part 2 of Theorem 4 using only its three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the two proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_magnon_three_dimensional_laws/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Theorem 4, Part 2 (Partial)

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026–now. All rights reserved.

Lean 4 source: https://github.com/david44hello/paper_magnon_three_dimensional_laws/tree/main/lean (checked with lake comparator and nanoda).

Partial formalization (zero of five main theorems complete) of version 1 of *Full-Face Contacts Keep Uniform Spin Seebeck Slabs Below Half the Material Limit; Hemispherical Shells Lift That Ceiling* (`10.5281/zenodo.25738091`, concept DOI `10.5281/zenodo.25738090`; `MagnonLaws`, `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`). Lean proves two results from Part 2 of Theorem 4 using only its three standard axioms, with no external results assumed. The first gives a strict lower bound on the pump amplitude bound. The second shows how closely a smooth solution of the two-component equation can approach that bound.

## Scope: What Is Formalized vs. What Is Left Out

- **Strict threshold (`MagnonLaws.Paper.theorem_4_part2_strict_threshold`, Eq. `(6.3)`):** In the abstract Hilbert-space setting of Eq. `(6.3)`, every nonzero time-domain weak solution `S : AntiperiodicFloquetSolution ℋ V` that reverses sign after each pump period (`T_p`-antiperiodic, with continuous/absolutely continuous `ℋ`-valued representative `mH` and almost-everywhere form-domain membership `ι (m t) = mH t`) requires a pump amplitude bound `hpInf` (the pump operator norm divided by `γ₀`, or any upper bound on `‖F‖ / γ₀`) strictly greater than the minimum damping times the pump angular frequency divided by `γ₀` (`S.αmin * S.ωp / S.γ0 < S.hpInf`). This argument derives the half-integer Fourier coefficients, reality conjugation, `H¹` weighted Bessel summability, nontriviality, and coupled mode equations inside Lean and retains all harmonics.
- **Unconditional sharpness (`MagnonLaws.Paper.theorem_4_part2_sharpness`):** For any positive `γ₀` and any positive tolerance `ε`, the spatially constant two-component damped LLG ordinary differential equation `(J + α I) m'(t) + (diag(ω_x, ω_y) + γ₀ h_p cos(ω_p t) I) m(t) = 0` has a choice of parameters (`0 < ω_y < ω_x`, `0 < α`, `ω_p = 2 √(ω_x ω_y)`, `0 < h_p`) and a `C^∞`-smooth nonzero solution that reverses sign after each period, with the ratio `γ₀ h_p / (α ω_p)` lying strictly between `1` and `1 + ε`.
- **Consistency witness:** `MagnonLaws.Witnesses.antiperiodicFloquet_nonempty` (`MagnonLaws/Witnesses.lean`) instantiates `AntiperiodicFloquetSolution` on `EuclideanSpace ℂ (Fin 2)` from the sharpness construction, verifying joint consistency of all structure fields using only Lean's three standard axioms.
- **What is left out:** The formalization leaves out the identification of the abstract operators with the spatial model (weighted `L²(Ω, c_g dx; ℂ²)` / `H¹(Ω; ℂ²)` operators on a domain `Ω`) and the extension of the sharpness example to every bounded Lipschitz domain with Neumann boundary conditions. The two compared declarations cover no other part of Theorem 4 (neither Eq. `(6.2)`, Parts 1, 3, or 4, nor the weaker parenthetical `0.90804` bound in Part 2), no other main theorem (Lemma 1, Theorems 1–3, or Theorem 5), no remarks (Remarks 3.1, 3.2, 4.1, or 6.1), and no numerical table in Section 8. In particular, they do not establish the paper's spin-Seebeck results on slabs and shells. Additional supporting definitions and harmonic/algebraic lemmas in `MagnonLaws/SupportDefs.lean`, `MagnonLaws/Proofs/Theorem4Jacobi.lean`, and `MagnonLaws/Proofs/Theorem4Suhl.lean` lie outside the 2-theorem compared challenge.

## Reading Guide and Claim Map

- [`WHAT_TO_READ.md`](WHAT_TO_READ.md) — Reading guide for the retained Lean files and exact scope boundaries.
- [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) — Mapping of the 2 compared statements to declarations in `MagnonLaws.Paper` and `RegistryChallenge.lean`.
- [`RegistryChallenge.lean`](RegistryChallenge.lean) — Self-contained challenge file containing the 2 public definitions and 2 compared theorem statements.
- [`comparator.json`](comparator.json) — Comparator configuration listing the 2 compared theorems and permitted standard axioms.

## Build and Verify

From `lean/`:

```bash
lake build MagnonLaws RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
bash scripts/check.sh
```
