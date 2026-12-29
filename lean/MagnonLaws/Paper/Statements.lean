-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws.Defs
public import MagnonLaws.Proofs.Theorem4TimeDomain
public import MagnonLaws.Proofs.Theorem4Sharpness

/-!
# Public Paper Statements for S099 (`MagnonLaws.Paper`)

Two zero-own-step compared public theorems formalizing **Theorem 4, Part 2** (strict
ellipticity-free no-RWA subharmonic parallel-pumping threshold derived directly from a time-domain
weak `T_p`-antiperiodic solution of linearized damped LLG Eq. `(6.1)`, together with unconditional
sharpness via `C^∞`-smooth nontrivial `T_p`-antiperiodic solutions of the spatially constant `2×2`
damped LLG ODE approaching `γ₀ h_p / (α ω_p) → 1⁺`) of version 1 of *Full-Face Contacts Keep
Uniform Spin Seebeck Slabs Below Half the Material Limit; Hemispherical Shells Lift That Ceiling*.

Every declaration matches `RegistryChallenge.lean` verbatim and depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws.Paper

open MeasureTheory Set Filter Topology Matrix

/-! ## Theorem 4, Part 2: Strict No-RWA Subharmonic Threshold & Unconditional Sharpness -/

/-- Theorem 4 (Part 2, Eq. `(6.3)`): Every nontrivial weak `T_p`-antiperiodic (`μ = -1`) Floquet
solution `S : AntiperiodicFloquetSolution ℋ V` of the time-domain linearized damped LLG equation
Eq. `(6.1)` on `H¹_loc(ℝ; ℋ) ∩ L²_loc(ℝ; V)` (where `mH : ℝ → ℋ` is the continuous/AC
representative and `ι (m t) = mH t` holds almost everywhere) satisfies
`S.αmin * S.ωp / S.γ0 < S.hpInf`. All Fourier-domain properties (form-domain membership `c_n ∈ V`,
reality conjugation, `H¹` weighted Bessel summability via Fubini IBP, nontriviality via
`AddCircle` Fourier completeness, and coupled weak-form harmonic mode equations) are derived
inside Lean. -/
theorem theorem_4_part2_strict_threshold
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : AntiperiodicFloquetSolution ℋ V) :
    S.αmin * S.ωp / S.γ0 < S.hpInf :=
  Theorem4TimeDomain.thm4_part2_strict_threshold_timeDomain S

/-- Theorem 4 (Part 2, Sharpness of Eq. `(6.3)`): For every `γ₀ > 0` and every `ε > 0`, there exist
`0 < ω_y < ω_x`, `0 < α`, `ω_p = 2 √(ω_x ω_y)`, `0 < h_p` with
`1 < γ₀ h_p / (α ω_p) < 1 + ε`, and a `C^∞`-smooth (`ContDiff ℝ (⊤ : ℕ∞) m`) nontrivial
`T_p`-antiperiodic solution `m : ℝ → Fin 2 → ℝ` of
`(J + α I) m'(t) + (diag(ω_x, ω_y) + γ₀ h_p cos(ω_p t) I) m(t) = 0` on all of `ℝ`. -/
theorem theorem_4_part2_sharpness {γ0 : ℝ} (hγ0 : 0 < γ0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (ωx ωy α ωp hp : ℝ) (m : ℝ → Fin 2 → ℝ),
        0 < ωy ∧ ωy < ωx ∧ 0 < α ∧ ωp = 2 * Real.sqrt (ωx * ωy) ∧ 0 < hp ∧
        1 < γ0 * hp / (α * ωp) ∧ γ0 * hp / (α * ωp) < 1 + ε ∧
        (∃ t : ℝ, m t ≠ 0) ∧
        (∀ t : ℝ, m (t + 2 * Real.pi / ωp) = -m t) ∧
        ContDiff ℝ (⊤ : ℕ∞) m ∧
        (∀ t : ℝ,
          (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv m t) +
            (Matrix.diagonal ![ωx, ωy] + (γ0 * hp * Real.cos (ωp * t)) • 1).mulVec (m t) = 0) :=
  Theorem4Sharpness.thm4_part2_sharpness_existence hγ0

end MagnonLaws.Paper
