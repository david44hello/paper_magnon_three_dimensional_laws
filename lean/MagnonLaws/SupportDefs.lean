-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Supporting Definitions (`MagnonLaws.SupportDefs`)

Additional supporting definitions used by `MagnonLaws.Proofs.Theorem4Jacobi`,
`MagnonLaws.Proofs.Theorem4Suhl`, and the consistency witnesses in `MagnonLaws.Witnesses`,
outside the 2 compared public theorems in `RegistryChallenge.lean`. Core definitions used by
the 2 compared public theorems stand in `MagnonLaws.Defs`.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ## Section 2: Pauli Matrices and Definite Krein Pencils (Lemma 1) -/

def pauliSigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 1, 0]

def pauliSigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- Krein Rayleigh quotient `qH ψ / qG ψ`. -/
def kreinRayleigh {𝒱 : Type*} (qH qG : 𝒱 → ℝ) (ψ : 𝒱) : ℝ :=
  qH ψ / qG ψ

/-- `n`-dimensional `ℂ`-subspaces `V ⊂ 𝒱` on which `qG > 0` on `V \ {0}`. -/
def posKreinSubspaces {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (qG : 𝒱 → ℝ) (n : ℕ) : Set (Submodule ℂ 𝒱) :=
  {V : Submodule ℂ 𝒱 | Module.finrank ℂ V = n ∧ ∀ ψ ∈ V, ψ ≠ 0 → 0 < qG ψ}

/-- Krein Courant–Fischer minimax value `ω_n = inf_{V ∈ posKreinSubspaces qG n} sup_{ψ ∈ V \ {0}} qH ψ / qG ψ`. -/
def kreinMinimax {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (qH qG : 𝒱 → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun V : Submodule ℂ 𝒱 =>
    sSup (kreinRayleigh qH qG '' {ψ : 𝒱 | ψ ∈ V ∧ ψ ≠ 0})) '' posKreinSubspaces qG n)

/-- Reciprocal Krein max-min value `sup_{V ∈ posKreinSubspaces qG n} inf_{ψ ∈ V \ {0}} qG ψ / qH ψ`. -/
def invKreinMaxMin {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (qH qG : 𝒱 → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun V : Submodule ℂ 𝒱 =>
    sInf ((fun ψ : 𝒱 => qG ψ / qH ψ) '' {ψ : 𝒱 | ψ ∈ V ∧ ψ ≠ 0})) '' posKreinSubspaces qG n)

/-- Real-space Courant–Fischer minimax value `inf_{dim V = n} sup_{v ∈ V \ {0}} ρ v`. -/
def realMinimax {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (ρ : 𝒱 → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun V : Submodule ℂ 𝒱 =>
    sSup (ρ '' {ψ : 𝒱 | ψ ∈ V ∧ ψ ≠ 0})) '' {V : Submodule ℂ 𝒱 | Module.finrank ℂ V = n})

/-- Sector-restricted Courant–Fischer minimax value over `n`-dimensional subspaces `V ≤ S`. -/
def sectorMinimax {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]
    (S : Submodule ℂ 𝒱) (ρ : 𝒱 → ℝ) (n : ℕ) : ℝ :=
  sInf ((fun V : Submodule ℂ 𝒱 =>
    sSup (ρ '' {ψ : 𝒱 | ψ ∈ V ∧ ψ ≠ 0})) '' {V : Submodule ℂ 𝒱 | V ≤ S ∧ Module.finrank ℂ V = n})

/-- Definite Krein pencil represented via the Kato square-root isomorphism `H0Half : 𝒱 ≃ₗ[ℂ] ℋ`
and bounded self-adjoint `N = H₀^{-1/2} Δ H₀^{-1/2}`, `K0 = H₀^{-1/2} G H₀^{-1/2}`. -/
structure DefiniteKreinPencil
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (𝒱 : Type*) [AddCommGroup 𝒱] [Module ℂ 𝒱] where
  H0Half : 𝒱 ≃ₗ[ℂ] ℋ
  N : ℋ →L[ℂ] ℋ
  hN_sa : IsSelfAdjoint N
  K0 : ℋ →L[ℂ] ℋ
  hK0_sa : IsSelfAdjoint K0

namespace DefiniteKreinPencil

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℂ 𝒱]

def qH0 (P : DefiniteKreinPencil ℋ 𝒱) (ψ : 𝒱) : ℝ :=
  ‖P.H0Half ψ‖ ^ 2

def qDelta (P : DefiniteKreinPencil ℋ 𝒱) (ψ : 𝒱) : ℝ :=
  (inner ℂ (P.H0Half ψ) (P.N (P.H0Half ψ))).re

def qHPlus (P : DefiniteKreinPencil ℋ 𝒱) (ψ : 𝒱) : ℝ :=
  P.qH0 ψ + P.qDelta ψ

def qHMinus (P : DefiniteKreinPencil ℋ 𝒱) (ψ : 𝒱) : ℝ :=
  P.qH0 ψ - P.qDelta ψ

def qG (P : DefiniteKreinPencil ℋ 𝒱) (ψ : 𝒱) : ℝ :=
  (inner ℂ (P.H0Half ψ) (P.K0 (P.H0Half ψ))).re

def eta (P : DefiniteKreinPencil ℋ 𝒱) : ℝ :=
  ‖P.N‖

def IsStrictlyCoercive (P : DefiniteKreinPencil ℋ 𝒱) (q : 𝒱 → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ψ : 𝒱, c * P.qH0 ψ ≤ q ψ

def HasGapAboveNegId (P : DefiniteKreinPencil ℋ 𝒱) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ φ : ℋ, -(1 - ε) * ‖φ‖ ^ 2 ≤ (inner ℂ φ (P.N φ)).re

end DefiniteKreinPencil

/-! ## Section 3: Theorem 1 — 3D Dipolar–Exchange–DMI Nonreciprocity -/

def dipolarFourierSymbol (k qy qz : ℝ) : ℝ :=
  |k * qz| / (k ^ 2 + qy ^ 2 + qz ^ 2)

def stripDipolarKernelAbs (k κ z z' : ℝ) : ℝ :=
  (|k| / 2) * Real.exp (-κ * |z - z'|)

def lambdaDE (kh : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (kh / 2)

/-- Real-space collinear pure-dipolar transformed block system `H̃ = [[H_z, -B_k], [B_k, H_x]]`. -/
structure CollinearDipolarBlock (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  Hz : E →L[ℝ] E
  Hx : E →L[ℝ] E
  Bk : E →L[ℝ] E
  cg : E →L[ℝ] E
  hHz_symm : ∀ u v : E, inner ℝ (Hz u) v = inner ℝ u (Hz v)
  hHx_symm : ∀ u v : E, inner ℝ (Hx u) v = inner ℝ u (Hx v)
  hBk_skew : ∀ u v : E, inner ℝ (Bk u) v = -inner ℝ u (Bk v)
  hcg_symm : ∀ u v : E, inner ℝ (cg u) v = inner ℝ u (cg v)

def thm1CounterexampleB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), 1 / 2, 0; -(1 / 2), 0, 0; 0, 0, 0]

def thm1CounterexampleAbsB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 / 2 : ℝ), 0, 0; 0, 1 / 2, 0; 0, 0, 0]

def thm1CounterexampleV1 : Fin 3 → ℝ := ![1, 2, 1]

def thm1CounterexampleV2 : Fin 3 → ℝ := ![2, -1, 1]

def thm1CounterexampleHz : Matrix (Fin 3) (Fin 3) ℝ :=
  thm1CounterexampleAbsB +
    (20 : ℝ) • Matrix.vecMulVec thm1CounterexampleV1 thm1CounterexampleV1 +
    (1 / 20 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def thm1CounterexampleHx : Matrix (Fin 3) (Fin 3) ℝ :=
  thm1CounterexampleAbsB +
    (20 : ℝ) • Matrix.vecMulVec thm1CounterexampleV2 thm1CounterexampleV2 +
    (1 / 20 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def thm1CounterexampleH (s : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks thm1CounterexampleHz ((-s) • thm1CounterexampleB)
    (s • thm1CounterexampleB) thm1CounterexampleHx

def thm1CounterexampleG : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 1 1 0

def thm1CounterexampleCharPoly (s ω : ℝ) : ℝ :=
  (thm1CounterexampleH s - ω • thm1CounterexampleG).det

/-! ## Section 4: Theorem 2 — Supporting Definitions -/

def xi1D (u Bi : ℝ) : ℝ :=
  (Bi / (Bi + Real.tanh u)) * ((Real.tanh u - u / (Real.cosh u) ^ 2) / (2 * Real.tanh u))

def xi1DCeiling (Bi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Bi / (1 + Bi))

def scHeatRatio1D (u Bi : ℝ) : ℝ :=
  (Bi / (Bi + Real.tanh u)) * (1 - 1 / Real.cosh u)

def psi1DSlab (d lam Bi x : ℝ) : ℝ :=
  (Bi / (Bi + Real.tanh (d / lam))) * (Real.cosh ((d - x) / lam) / Real.cosh (d / lam))

def xi3DExterior (R lam Bi : ℝ) : ℝ :=
  (Bi / (Bi + 1 + lam / R)) * ((1 + R / (2 * lam)) / (1 + R / lam))

def optRadius3D (lam Bi : ℝ) : ℝ :=
  2 * lam / (Real.sqrt (1 + 2 * Bi) - 1)

def shellMode (Rout lam r : ℝ) : ℝ :=
  (Rout / lam) * Real.cosh ((Rout - r) / lam) - Real.sinh ((Rout - r) / lam)

def shellRobinCoeff (R Rout lam : ℝ) : ℝ :=
  let ℓ := (Rout - R) / lam
  lam / R + ((Rout / lam) * Real.sinh ℓ - Real.cosh ℓ) / shellMode Rout lam R

def psi3DShell (R Rout lam Bi r : ℝ) : ℝ :=
  let a := shellRobinCoeff R Rout lam
  (Bi / (Bi + a)) * (R / r) * (shellMode Rout lam r / shellMode Rout lam R)

def shellModeSqIntegral (R Rout lam : ℝ) : ℝ :=
  let ℓ := (Rout - R) / lam
  let ρ := Rout / lam
  (ρ ^ 2 + 1) * (Real.sinh ℓ * Real.cosh ℓ) / 2 + (ρ ^ 2 - 1) * ℓ / 2 - ρ * (Real.sinh ℓ) ^ 2

def xi3DShell (R Rout lam Bi : ℝ) : ℝ :=
  let a := shellRobinCoeff R Rout lam
  1 - a / (Bi + a) -
    (Bi / ((Bi + a) * a)) * (shellModeSqIntegral R Rout lam / (shellMode Rout lam R) ^ 2)

def psi3DExterior (R lam Bi r : ℝ) : ℝ :=
  (Bi / (Bi + 1 + lam / R)) * (R / r) * Real.exp (-(r - R) / lam)

def sseEffFactor (Z : ℝ) : ℝ :=
  (Real.sqrt (1 + Z) - 1) / (Real.sqrt (1 + Z) + 1)

/-- Weak-form reduced Cornelissen–Bauer–Duine (CBD) spin-Seebeck system (Eqs. `(4.1)`–`(4.3)`). -/
structure ReducedCBDSystem
    (Ω Γ : Type*) [MeasureSpace Ω] [MeasurableSpace Γ] (μΓ : Measure Γ)
    (V : Type*) [AddCommGroup V] [Module ℝ V] where
  val : V → Ω → ℝ
  grad : V →ₗ[ℝ] (Ω → E3)
  trace : V →ₗ[ℝ] (Γ → ℝ)
  T0 : ℝ
  hT0 : 0 < T0
  dT : ℝ
  hdT : 0 < dT
  σm : Ω → ℝ
  LmT : Ω → ℝ
  κ : Ω → ℝ
  gsr : Ω → ℝ
  Gs : Γ → ℝ
  hσm_pos : ∀ x, 0 < σm x
  hgsr_pos : ∀ x, 0 < gsr x
  hGs_pos : ∀ y, 0 < Gs y
  hκoc_pos : ∀ x, 0 < κ x - (LmT x) ^ 2 * T0 / σm x
  zMax : ℝ
  hzMax_nonneg : 0 ≤ zMax
  hzMax_bound : ∀ x, (LmT x) ^ 2 * T0 ≤ zMax * σm x * (κ x - (LmT x) ^ 2 * T0 / σm x)
  ψ : V
  hψ_weak : ∀ w : V,
    (∫ x, σm x * inner ℝ (grad ψ x) (grad w x) + gsr x * val ψ x * val w x) +
      ∫ y, Gs y * (trace ψ y - 1) * trace w y ∂μΓ = 0
  hψ_bounds : ∀ x, 0 ≤ val ψ x ∧ val ψ x ≤ 1
  hψ_tr_bounds : ∀ y, 0 ≤ trace ψ y ∧ trace ψ y ≤ 1
  hψ_grad_pos : 0 < ∫ x, σm x * ‖grad ψ x‖ ^ 2
  hψ_loss_pos : 0 < (∫ x, gsr x * (val ψ x) ^ 2) + ∫ y, Gs y * (1 - trace ψ y) ^ 2 ∂μΓ
  hψ_int_grad : Integrable (fun x => σm x * ‖grad ψ x‖ ^ 2)
  hψ_int_gsr : Integrable (fun x => gsr x * (val ψ x) ^ 2)
  hψ_int_Gs : Integrable (fun y => Gs y * (1 - trace ψ y)) μΓ
  hψ_int_Gs_sq : Integrable (fun y => Gs y * (1 - trace ψ y) ^ 2) μΓ
  hψ_int_Gs_tr : Integrable (fun y => Gs y * (1 - trace ψ y) * trace ψ y) μΓ

namespace ReducedCBDSystem

variable {Ω Γ : Type*} [MeasureSpace Ω] [MeasurableSpace Γ] {μΓ : Measure Γ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Yspin (S : ReducedCBDSystem Ω Γ μΓ V) : ℝ :=
  ∫ y, S.Gs y * (1 - S.trace S.ψ y) ∂μΓ

def gradEnergy (S : ReducedCBDSystem Ω Γ μΓ V) : ℝ :=
  ∫ x, S.σm x * ‖S.grad S.ψ x‖ ^ 2

def relaxLoss (S : ReducedCBDSystem Ω Γ μΓ V) : ℝ :=
  (∫ x, S.gsr x * (S.val S.ψ x) ^ 2) + ∫ y, S.Gs y * (1 - S.trace S.ψ y) ^ 2 ∂μΓ

def Xi (S : ReducedCBDSystem Ω Γ μΓ V) : ℝ :=
  S.gradEnergy / S.Yspin

def ZsEffT0 (Yscpl ΛsT Ksc T0 : ℝ) : ℝ :=
  ΛsT ^ 2 / (Yscpl * (Ksc * T0 - ΛsT ^ 2 / Yscpl))

end ReducedCBDSystem

/-! ## Section 5: Theorem 3 — 3D Compensated AFM and Altermagnetic Spin Waves -/

def afmQMap {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ] (p : ℋ × ℋ) : ℋ × ℋ :=
  (((1 / Real.sqrt 2 : ℝ) : ℂ) • (p.1 + p.2), ((1 / Real.sqrt 2 : ℝ) : ℂ) • (p.1 - p.2))

def sigmaModelRayleigh {d : ℕ} (a b : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (a + b * ‖k‖ ^ 2)

def afmSharpnessFreq {d : ℕ} (γe Ms JAF K0 ε An : ℝ) (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (γe / Ms) * Real.sqrt ((2 * JAF + K0 + ε) * (K0 + An * ‖k‖ ^ 2))

def thm3CounterexampleHn : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(100 : ℝ), 0; 0, 1 / 10]

def thm3CounterexampleJAF : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(500 : ℝ), 400; 400, 500]

def thm3CounterexampleHm : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 : ℝ) • thm3CounterexampleJAF + thm3CounterexampleHn

def thm3CounterexampleDeltaH : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), Real.sqrt 3 / 2; Real.sqrt 3 / 2, -(1 / 2)]

def thm3CounterexampleH (s : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks thm3CounterexampleHm (s • thm3CounterexampleDeltaH)
    (s • thm3CounterexampleDeltaH) thm3CounterexampleHn

def thm3CounterexampleG : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0 1 1 0

def thm3CounterexampleCharPoly (s ω : ℝ) : ℝ :=
  (thm3CounterexampleH s - ω • thm3CounterexampleG).det

/-! ## Section 6: Theorem 4 — Supporting Definitions -/

def jacobiWeightEll (n : ℤ) : ℝ :=
  1 / (|(n : ℝ) + 1 / 2| * |(n : ℝ) + 3 / 2|)

def jacobiWeightAlp (n : ℤ) : ℝ :=
  |(n : ℝ) + 1| / (|(n : ℝ) + 1 / 2| * |(n : ℝ) + 3 / 2|)

def jacobiQuadEll (a : ℤ → ℝ) : ℝ :=
  ∑' n : ℤ, jacobiWeightEll n * a n * a (n + 1)

def jacobiQuadAlp (a : ℤ → ℝ) : ℝ :=
  ∑' n : ℤ, jacobiWeightAlp n * a n * a (n + 1)

def IsUnitL2Seq (a : ℤ → ℝ) : Prop :=
  Summable (fun n : ℤ => (a n) ^ 2) ∧ (∑' n : ℤ, (a n) ^ 2) = 1

def C_ell : ℝ :=
  sSup {r : ℝ | ∃ a : ℤ → ℝ, IsUnitL2Seq a ∧ r = jacobiQuadEll a}

def C_alp : ℝ :=
  sSup {r : ℝ | ∃ a : ℤ → ℝ, IsUnitL2Seq a ∧ r = jacobiQuadAlp a}

def suhlMonodromyM1 (ωx ωy q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.pi * (ωx + ωy) / (2 * Real.sqrt (ωx * ωy)), Real.pi * q * (ωx - ωy) / (2 * ωx);
     Real.pi * q * (ωx - ωy) / (2 * ωy), Real.pi * (ωx + ωy) / (2 * Real.sqrt (ωx * ωy))]

/-- Half-integer harmonic Fourier coefficients `c_n ∈ V` (`V ≤ ℋ` dense form domain) used
internally by `Theorem4Suhl` and derived from time-domain `AntiperiodicFloquetSolution` in
`Theorem4TimeDomain`. -/
structure HalfIntegerFloquetSolution
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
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
  V : Submodule ℂ ℋ
  hV_dense : Dense (V : Set ℋ)
  c : ℤ → ℋ
  hc_mem : ∀ n : ℤ, c n ∈ V
  conjOp : ℋ → ℋ
  hconj_norm : ∀ x : ℋ, ‖conjOp x‖ = ‖x‖
  hreal : ∀ n : ℤ, c (-1 - n) = conjOp (c n)
  hnontrivial : ∃ n : ℤ, c n ≠ 0
  hH1 : Summable (fun n : ℤ => ((n : ℝ) + 1 / 2) ^ 2 * ‖c n‖ ^ 2)
  h0Form : V → V → ℂ
  hh0Form_herm : ∀ u v : V, h0Form v u = starRingEnd ℂ (h0Form u v)
  hh0Form_zero_right : ∀ w : V, h0Form w 0 = 0
  G : ℋ →L[ℂ] ℋ
  hG_sa : IsSelfAdjoint G
  Dα : ℋ →L[ℂ] ℋ
  hDα_sa : IsSelfAdjoint Dα
  hDα_lower : ∀ x : ℋ, αmin * ‖x‖ ^ 2 ≤ (inner ℂ x (Dα x)).re
  hDα_upper : ∀ x : ℋ, (inner ℂ x (Dα x)).re ≤ αmax * ‖x‖ ^ 2
  F : ℋ →L[ℂ] ℋ
  hF_sa : IsSelfAdjoint F
  hF_norm : ‖F‖ ≤ γ0 * hpInf
  hF_conj : ∀ x : ℋ, F (conjOp x) = conjOp (F x)
  hmode_weak : ∀ (n : ℤ) (w : V),
    h0Form w ⟨c n, hc_mem n⟩ -
      ((((n : ℝ) + 1 / 2) * ωp : ℝ) : ℂ) * inner ℂ (w : ℋ) (G (c n)) +
      (Complex.I * ((((n : ℝ) + 1 / 2) * ωp : ℝ) : ℂ)) * inner ℂ (w : ℋ) (Dα (c n)) +
      ((1 / 2 : ℝ) : ℂ) * inner ℂ (w : ℋ) (F (c (n - 1) + c (n + 1))) = 0

/-! ## Section 7: Theorem 5 — 3D Magnetoelastic Stability, Magnon–Polarons & SAW Isolation -/

def kittelLinearSplitting (ω0 η : ℝ) : ℝ :=
  ω0 * (Real.sqrt (1 + η) - Real.sqrt (1 - η))

def kittelCircularPoly (η x : ℝ) : ℝ :=
  (1 - x) ^ 2 * (1 + x) - η ^ 2

structure MagnetoelasticStaticSystem
    (ℋm ℋe : Type*) [NormedAddCommGroup ℋm] [InnerProductSpace ℂ ℋm] [CompleteSpace ℋm]
    [NormedAddCommGroup ℋe] [InnerProductSpace ℂ ℋe] [CompleteSpace ℋe]
    (Vm Vel : Type*) [AddCommGroup Vm] [Module ℂ Vm] [AddCommGroup Vel] [Module ℂ Vel] where
  HmagHalf : Vm ≃ₗ[ℂ] ℋm
  LelHalf : Vel ≃ₗ[ℂ] ℋe
  M : ℋe →L[ℂ] ℋm

namespace MagnetoelasticStaticSystem

variable {ℋm ℋe : Type*} [NormedAddCommGroup ℋm] [InnerProductSpace ℂ ℋm] [CompleteSpace ℋm]
variable [NormedAddCommGroup ℋe] [InnerProductSpace ℂ ℋe] [CompleteSpace ℋe]
variable {Vm Vel : Type*} [AddCommGroup Vm] [Module ℂ Vm] [AddCommGroup Vel] [Module ℂ Vel]

def etaMe (S : MagnetoelasticStaticSystem ℋm ℋe Vm Vel) : ℝ :=
  ‖S.M‖

def uncoupledEnergy (S : MagnetoelasticStaticSystem ℋm ℋe Vm Vel) (m : Vm) (u : Vel) : ℝ :=
  (1 / 2 : ℝ) * ‖S.HmagHalf m‖ ^ 2 + (1 / 2 : ℝ) * ‖S.LelHalf u‖ ^ 2

def totalEnergy (S : MagnetoelasticStaticSystem ℋm ℋe Vm Vel) (m : Vm) (u : Vel) : ℝ :=
  S.uncoupledEnergy m u + (inner ℂ (S.HmagHalf m) (S.M (S.LelHalf u))).re

end MagnetoelasticStaticSystem

structure SAWSusceptibilitySystem
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] where
  ω : ℝ
  hω : 0 < ω
  PSAW : ℝ
  hPSAW : 0 < PSAW
  αmin : ℝ
  hαmin : 0 < αmin
  dom : Submodule ℂ ℋ
  A : dom →ₗ[ℂ] ℋ
  hA_symm : ∀ x y : dom, inner ℂ (A x) (y : ℋ) = inner ℂ (x : ℋ) (A y)
  D : ℋ →L[ℂ] ℋ
  hD_sa : IsSelfAdjoint D
  hD_lower : ∀ v : ℋ, αmin * ‖v‖ ^ 2 ≤ (inner ℂ v (D v)).re

namespace SAWSusceptibilitySystem

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

def Z (S : SAWSusceptibilitySystem ℋ) (v : S.dom) : ℋ :=
  S.A v - (Complex.I * (S.ω : ℂ)) • S.D (v : ℋ)

def alphaSAW (S : SAWSusceptibilitySystem ℋ) (v : ℋ) : ℝ :=
  (S.ω ^ 2 / (4 * S.PSAW)) * (inner ℂ v (S.D v)).re

end SAWSusceptibilitySystem

end MagnonLaws
