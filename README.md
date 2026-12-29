# Full-Face Contacts Keep Uniform Spin Seebeck Slabs Below Half the Material Limit; Hemispherical Shells Lift That Ceiling

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PBHQF.TCMLH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25738091  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25738090

## Abstract

Magnons, the quanta of spin waves, carry signals and heat through magnetic insulators without moving charge. Exact limits on what magnon devices can do are known mostly for flat films, uniform modes, or weak perturbations. We prove five limits for three-dimensional bodies with spatially varying material parameters, within linearized spin dynamics and linear-response transport. Spin Seebeck conversion: in the magnon diffusion model of Cornelissen, Bauer, Duine, and coworkers, reduced to conserved heat, scalar spin relaxation, and no thermospin coupling at the interface, the effective figure of merit is at most the largest local one times a geometric factor $`\Xi<1`$. Every homogeneous flat slab whose single detector covers one entire face has $`\Xi<1/2`$, whereas large hemispherical shells of optimized inner radius bring $`\Xi`$ arbitrarily close to $`1`$ as the interfacial Biot number grows. For published room-temperature parameters of yttrium iron garnet (YIG) and platinum, $`\Xi`$ is $`0.90`$ for the best hemispherical contact on YIG much thicker than the magnon diffusion length and below $`0.4973`$ for every such slab. Nonreciprocity: take a waveguide of any bounded Lipschitz cross-section with exchange, dipolar, and Dzyaloshinskii–Moriya interactions, whose energy averaged over the wavevectors $`k`$ and $`-k`$ is strictly positive. It is energetically stable at both wavevectors if and only if an explicit operator norm $`\eta_{\mathrm{NR}}(k)`$ is less than $`1`$, and then the relative frequency difference between $`k`$ and $`-k`$ is at most $`\eta_{\mathrm{NR}}(k)`$ in every band. Antiferromagnets and altermagnets: in compensated two-sublattice magnets, strong exchange suppresses the relative frequency shifts caused by stray fields, the unsplit bands obey a global ceiling on the group velocity when the magnetization stiffness is bounded and independent of the wavevector, and the bound on the splitting of two decoupled chiral bands with equal unsplit frequencies does not grow, for a fixed band index, when only the exchange between the sublattices increases. Parallel pumping: without the rotating-wave approximation, a pump field $`h_p(\mathbf{x})\cos(\omega_p t)`$ can sustain a period-doubled response only if $`\|h_p\|_\infty>\alpha_{\min}\omega_p/\gamma_0`$, where $`\alpha_{\min}`$ is the smallest damping and $`\gamma_0=\mu_0\gamma_e`$ the gyromagnetic ratio times the vacuum permeability, and this constant is sharp. Magnetoelastic waves: one norm $`\eta_{\mathrm{me}}`$ decides static stability, which holds if and only if $`\eta_{\mathrm{me}}<1`$, and it limits the spread of the branches at a magnon–phonon crossing of frequency $`\omega_0`$ to $`2\eta_{\mathrm{me}}\omega_0`$. For prescribed surface acoustic waves that excite a forward resonance, the ratio of forward to backward attenuation diverges as the inverse square of the damping if and only if the nonzero backward drive is orthogonal to all backward resonant modes. The proof of a further pumping bound at high frequency is computer-assisted: two constants are certified in exact rational arithmetic. Numerical solutions in all five settings agree with the bounds within discretization error.

## Contents

- `paper/magnon_three_dimensional_laws_v1.pdf`: the paper (v1, 32 pages).
- `paper/magnon_three_dimensional_laws_v1.tex`: its LaTeX source.
- `paper/fig2_spin_seebeck_3d.pdf, paper/fig1_nonreciprocity.pdf, paper/fig3_afm_altermagnet.pdf, paper/fig4_suhl_polaron_saw.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 04:32:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982109** (`2026-12-29 05:23:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
