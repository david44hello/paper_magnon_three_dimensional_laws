-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Core Public Definitions for S099 (`MagnonLaws.Defs`)

Exact definitions occurring in the 2 compared public theorems of `RegistryChallenge.lean`
(Theorem 4, Part 2 — strict ellipticity-free no-RWA subharmonic parallel-pumping threshold and
unconditional sharpness — of version 1 of *Full-Face Contacts Keep Uniform Spin Seebeck Slabs Below
Half the Material Limit; Hemispherical Shells Lift That Ceiling*).
A compiled non-vacuity witness (`MagnonLaws.Witnesses.antiperiodicFloquet_nonempty`) proves in
Lean's kernel that `AntiperiodicFloquetSolution` is non-empty on `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

/-! ## Section 6: Theorem 4, Part 2 — Time-Domain Floquet LLG & Sharpness Matrix -/

/-- `2×2` symplectic generator `J = [[0, -1], [1, 0]]` (`J^T = -J`, `J² = -I₂`). -/
def pauliJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), -1; 1, 0]

/-- Time-domain weak `T_p`-antiperiodic (`μ = -1`) Floquet solution
`m ∈ H¹_loc(ℝ; ℋ) ∩ L²_loc(ℝ; V)` of the linearized damped LLG equation (Eq. `(6.1)`):
`⟨w, h0 (m t)⟩_V + ⟨ι w, (-i G + D_α) m'(t)⟩_ℋ + cos(ω_p t) ⟨ι w, F (mH t)⟩_ℋ = 0`
for all `w ∈ V` and a.e. `t ∈ [0, 2 T_p]`, where `ι : V →L[ℂ] ℋ` is a continuous dense embedding
of Hilbert spaces (for Eq. `(6.1)` on a bounded Lipschitz domain `Ω`, `ℋ = L²(Ω, c_g dx; ℂ²)`,
`V = H¹(Ω; ℂ²)`, `G = σ_y`, `D_α = α`, `F = γ₀ h_p`; the `c_g` weight is needed when `M_s(x)`
varies spatially). By Riesz representation on `V`, any continuous Hermitian sesquilinear form on `V`
(including unbounded second-order exchange operators on `ℋ = L²`) is represented by a bounded
self-adjoint `h0 : V →L[ℂ] V`. Here `mH : ℝ → ℋ` is the continuous / absolutely continuous
`H¹_loc(ℝ; ℋ)` representative and `m : ℝ → V` is the `L²_loc(ℝ; V)` representative agreeing with
`mH` almost everywhere (`hm_ae : ∀ᵐ t, ι (m t) = mH t`), so pointwise membership in `V` is NOT
assumed. Half-integer Fourier coefficients `c_n ∈ V`, reality conjugation, `H¹` Bessel summability,
nontriviality, and the coupled harmonic mode equations are all derived inside Lean. -/
structure AntiperiodicFloquetSolution
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] where
  ωp : ℝ
  hωp : 0 < ωp
  αmin : ℝ
  hαmin : 0 < αmin
  αmax : ℝ
  hαle : αmin ≤ αmax
  γ0 : ℝ
  hγ0 : 0 < γ0
  hpInf : ℝ
  hhpInf : 0 ≤ hpInf
  ι : V →L[ℂ] ℋ
  hι_inj : Function.Injective ι
  hι_dense : DenseRange ι
  h0 : V →L[ℂ] V
  hh0_sa : IsSelfAdjoint h0
  G : ℋ →L[ℂ] ℋ
  hG_sa : IsSelfAdjoint G
  Dα : ℋ →L[ℂ] ℋ
  hDα_sa : IsSelfAdjoint Dα
  hDα_lower : ∀ x : ℋ, αmin * ‖x‖ ^ 2 ≤ (inner ℂ x (Dα x)).re
  hDα_upper : ∀ x : ℋ, (inner ℂ x (Dα x)).re ≤ αmax * ‖x‖ ^ 2
  F : ℋ →L[ℂ] ℋ
  hF_sa : IsSelfAdjoint F
  hF_norm : ‖F‖ ≤ γ0 * hpInf
  conjOp : ℋ →L[ℝ] ℋ
  hconj_smul : ∀ (z : ℂ) (x : ℋ), conjOp (z • x) = star z • conjOp x
  hconj_norm : ∀ x : ℋ, ‖conjOp x‖ = ‖x‖
  hF_conj : ∀ x : ℋ, F (conjOp x) = conjOp (F x)
  mH : ℝ → ℋ
  m : ℝ → V
  m' : ℝ → ℋ
  hmH_anti : ∀ t : ℝ, mH (t + 2 * Real.pi / ωp) = -mH t
  hmH_real : ∀ t : ℝ, conjOp (mH t) = mH t
  hmH_nontrivial : ∃ t : ℝ, mH t ≠ 0
  hm_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 (4 * Real.pi / ωp))), ι (m t) = mH t
  hm_meas : AEStronglyMeasurable m (volume.restrict (Set.Icc 0 (4 * Real.pi / ωp)))
  hm_L2 : IntegrableOn (fun t : ℝ => ‖m t‖ ^ 2) (Set.Icc 0 (4 * Real.pi / ωp))
  hm'_meas : AEStronglyMeasurable m' (volume.restrict (Set.Icc 0 (4 * Real.pi / ωp)))
  hm'_L2 : IntegrableOn (fun t : ℝ => ‖m' t‖ ^ 2) (Set.Icc 0 (4 * Real.pi / ωp))
  hmH_AC : ∀ t ∈ Set.Icc (0 : ℝ) (4 * Real.pi / ωp),
    mH t - mH 0 = ∫ s in (0 : ℝ)..t, m' s
  hpde_weak : ∀ (w : V), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 (4 * Real.pi / ωp))),
    inner ℂ w (h0 (m t)) +
      inner ℂ (ι w) ((-Complex.I) • G (m' t) + Dα (m' t)) +
      (Real.cos (ωp * t) : ℂ) * inner ℂ (ι w) (F (mH t)) = 0

end MagnonLaws
