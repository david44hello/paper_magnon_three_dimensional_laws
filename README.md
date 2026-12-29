# Full-Face Contacts Keep Uniform Spin Seebeck Slabs Below Half the Material Limit; Hemispherical Shells Lift That Ceiling

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PBHQF.TCMLH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25738091  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25738090

## Abstract

Magnons, the quanta of spin waves, carry signals and heat through magnetic insulators without moving charge. Exact limits on what magnon devices can do are known mostly for flat films, uniform modes, or weak perturbations. We prove five limits for three-dimensional bodies with spatially varying material parameters, within linearized spin dynamics and linear-response transport. Spin Seebeck conversion: in the magnon diffusion model of Cornelissen, Bauer, Duine, and coworkers, reduced to conserved heat, scalar spin relaxation, and no thermospin coupling at the interface, the effective figure of merit is at most the largest local one times a geometric factor $`\Xi<1`$. Every homogeneous flat slab whose single detector covers one entire face has $`\Xi<1/2`$, whereas large hemispherical shells of optimized inner radius bring $`\Xi`$ arbitrarily close to $`1`$ as the interfacial Biot number grows. For published room-temperature parameters of yttrium iron garnet (YIG) and platinum, $`\Xi`$ is $`0.90`$ for the best hemispherical contact on YIG much thicker than the magnon diffusion length and below $`0.4973`$ for every such slab. Nonreciprocity: take a waveguide of any bounded Lipschitz cross-section with exchange, dipolar, and Dzyaloshinskii–Moriya interactions, whose energy averaged over the wavevectors $`k`$ and $`-k`$ is strictly positive. It is energetically stable at both wavevectors if and only if an explicit operator norm $`\eta_{\mathrm{NR}}(k)`$ is less than $`1`$, and then the relative frequency difference between $`k`$ and $`-k`$ is at most $`\eta_{\mathrm{NR}}(k)`$ in every band. Antiferromagnets and altermagnets: in compensated two-sublattice magnets, strong exchange suppresses the relative frequency shifts caused by stray fields, the unsplit bands obey a global ceiling on the group velocity when the magnetization stiffness is bounded and independent of the wavevector, and the bound on the splitting of two decoupled chiral bands with equal unsplit frequencies does not grow, for a fixed band index, when only the exchange between the sublattices increases. Parallel pumping: without the rotating-wave approximation, a pump field $`h_p(\mathbf{x})\cos(\omega_p t)`$ can sustain a period-doubled response only if $`\|h_p\|_\infty>\alpha_{\min}\omega_p/\gamma_0`$, where $`\alpha_{\min}`$ is the smallest damping and $`\gamma_0=\mu_0\gamma_e`$ the gyromagnetic ratio times the vacuum permeability, and this constant is sharp. Magnetoelastic waves: one norm $`\eta_{\mathrm{me}}`$ decides static stability, which holds if and only if $`\eta_{\mathrm{me}}<1`$, and it limits the spread of the branches at a magnon–phonon crossing of frequency $`\omega_0`$ to $`2\eta_{\mathrm{me}}\omega_0`$. For prescribed surface acoustic waves that excite a forward resonance, the ratio of forward to backward attenuation diverges as the inverse square of the damping if and only if the nonzero backward drive is orthogonal to all backward resonant modes. The proof of a further pumping bound at high frequency is computer-assisted: two constants are certified in exact rational arithmetic. Numerical solutions in all five settings agree with the bounds within discretization error.

## Lean 4 Verification (Partial: Theorem 4, Part 2)

Lean 4 source: https://github.com/david44hello/paper_magnon_three_dimensional_laws/tree/main/lean (checked with lake comparator and nanoda 0.4.32).

Theorem numbers as in version 1 of the paper.

Partial formalization (zero of five main theorems complete) of version 1 of this paper (`MagnonLaws`, `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1`). Lean proves two results from Part 2 of Theorem 4 using only its three standard axioms, with no external results assumed. Comparator verifies that the two proved theorems match their stated Lean declarations in `lean/RegistryChallenge.lean`.

### Scope: What Is Formalized vs. What Is Left Out

- **Strict threshold (`MagnonLaws.Paper.theorem_4_part2_strict_threshold`, Eq. `(6.3)`):** In the abstract Hilbert-space setting of Eq. `(6.3)`, every nonzero time-domain weak solution that reverses sign after each pump period requires a pump amplitude bound `hpInf` (the pump operator norm divided by `γ₀`, or any upper bound on `‖F‖ / γ₀`) strictly greater than the minimum damping times the pump angular frequency divided by `γ₀`. This argument retains all harmonics.
- **Unconditional sharpness (`MagnonLaws.Paper.theorem_4_part2_sharpness`):** For any positive `γ₀` and any positive tolerance `ε`, the spatially constant two-component damped LLG ordinary differential equation has a choice of parameters and a `C^∞`-smooth nonzero solution that reverses sign after each period, with the ratio `γ₀ h_p / (α ω_p)` strictly between `1` and `1 + ε`.
- **Consistency witness:** `lean/MagnonLaws/Witnesses.lean` compiles `MagnonLaws.Witnesses.antiperiodicFloquet_nonempty`, instantiating `AntiperiodicFloquetSolution` on `EuclideanSpace ℂ (Fin 2)` from the sharpness construction.
- **What is left out:** The formalization leaves out the identification of the abstract operators with the spatial model and the extension of the sharpness example to every bounded Lipschitz domain with Neumann boundary conditions. The two compared statements cover no other part of Theorem 4 (neither Eq. `(6.2)`, Parts 1, 3, or 4, nor the weaker parenthetical `0.90804` bound), no other main theorem (Lemma 1, Theorems 1–3, or Theorem 5), no remarks (Remarks 3.1, 3.2, 4.1, or 6.1), and no numerical table in Section 8. In particular, they do not establish the paper's spin-Seebeck results on slabs and shells.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_magnon_three_dimensional_laws/

## Contents

- `paper/magnon_three_dimensional_laws_v1.pdf`: the paper (v1, 32 pages).
- `paper/magnon_three_dimensional_laws_v1.tex`: its LaTeX source.
- `paper/fig2_spin_seebeck_3d.pdf, paper/fig1_nonreciprocity.pdf, paper/fig3_afm_altermagnet.pdf, paper/fig4_suhl_polaron_saw.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnon_three_dimensional_laws/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnon_three_dimensional_laws/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 04:32:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982109** (`2026-12-29 05:23:07 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnon_three_dimensional_laws/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnon_three_dimensional_laws/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (21 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 10:07:45 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-29 10:07 UTC` (pending confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
