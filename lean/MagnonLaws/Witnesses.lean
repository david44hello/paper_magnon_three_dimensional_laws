-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws.SupportDefs
public import MagnonLaws.Proofs.Theorem4Sharpness

/-!
# Concrete Non-Vacuous Witnesses for `MagnonLaws.Defs` and `MagnonLaws.SupportDefs`

Provides compiled concrete instantiations of `AntiperiodicFloquetSolution` (constructed directly
from `Theorem4Sharpness.thm4_part2_sharpness_existence`) as well as the five supporting structures
(`DefiniteKreinPencil`, `CollinearDipolarBlock`, `ReducedCBDSystem`, `MagnetoelasticStaticSystem`,
and `SAWSusceptibilitySystem`), demonstrating joint consistency of all structure fields.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws.Witnesses

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

/-- Concrete non-vacuous witness for `DefiniteKreinPencil` on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`):
`H₀ = ω₀ I₂` (`ω₀ = 2`), `G = σ_y`, `Δ = a σ_y` (`a = 1`), giving `η = 1/2 < 1`,
`ω₁^{(0)} = 2`, `ω₁(+) = 3`, `ω₁(-) = 1`. -/
def kreinPencilWitness2D (ω0 a : ℝ) (hω0 : 0 < ω0) :
    DefiniteKreinPencil (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) where
  H0Half :=
    let s : ℂ := (Real.sqrt ω0 : ℂ)
    have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hω0).ne'
    { toFun := fun x => s • x
      invFun := fun x => s⁻¹ • x
      map_add' := fun x y => smul_add s x y
      map_smul' := fun c x => smul_comm s c x
      left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hs]
      right_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hs] }
  N := ((a / ω0 : ℝ) : ℂ) • (Matrix.toEuclideanLin pauliSigmaY).toContinuousLinearMap
  hN_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℂ (((a / ω0 : ℝ) : ℂ) • Matrix.toEuclideanLin pauliSigmaY x) y =
      inner ℂ x (((a / ω0 : ℝ) : ℂ) • Matrix.toEuclideanLin pauliSigmaY y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, pauliSigmaY, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      map_add, map_mul, map_neg, map_zero, Complex.conj_I]
    ring
  K0 := ((1 / ω0 : ℝ) : ℂ) • (Matrix.toEuclideanLin pauliSigmaY).toContinuousLinearMap
  hK0_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℂ (((1 / ω0 : ℝ) : ℂ) • Matrix.toEuclideanLin pauliSigmaY x) y =
      inner ℂ x (((1 / ω0 : ℝ) : ℂ) • Matrix.toEuclideanLin pauliSigmaY y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, pauliSigmaY, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      map_add, map_mul, map_neg, map_zero, Complex.conj_I]
    ring

/-- Concrete non-vacuous witness for `CollinearDipolarBlock` on `ℝ²`. -/
def collinearDipolarWitness : CollinearDipolarBlock (EuclideanSpace ℝ (Fin 2)) where
  Hz := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  Hx := (3 : ℝ) • ContinuousLinearMap.id ℝ _
  Bk := (Matrix.toEuclideanLin pauliJ).toContinuousLinearMap
  cg := ContinuousLinearMap.id ℝ _
  hHz_symm u v := by simp [inner_smul_left, inner_smul_right]
  hHx_symm u v := by simp [inner_smul_left, inner_smul_right]
  hBk_skew u v := by
    change inner ℝ (Matrix.toEuclideanLin pauliJ u) v = -inner ℝ u (Matrix.toEuclideanLin pauliJ v)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, pauliJ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  hcg_symm _ _ := rfl

/-- Concrete non-vacuous witness for `ReducedCBDSystem` on `Ω = ℝ` (Lebesgue measure),
`Γ = Unit` with Dirac measure `Measure.dirac ()`, `V = ℝ`, `σ_m(x) = g_sr(x) = L_mT(x) = (1 + x²)⁻¹`,
`κ(x) = 2 (1 + x²)⁻¹`, `G_s = 2 π`, `T₀ = ΔT = z_max = 1`, and adjoint solution `ψ = 1/2`
(giving `Y_spin = π`, `gradEnergy = π/4`, `relaxLoss = 3π/4`, `Ξ = 1/4 ∈ (0, 1)`). -/
def reducedCBDWitness : ReducedCBDSystem ℝ Unit (Measure.dirac ()) ℝ where
  val v _ := v
  grad :=
    { toFun := fun v _ => v • EuclideanSpace.basisFun (Fin 3) ℝ 0
      map_add' := fun u v => by ext x i; simp [add_smul]
      map_smul' := fun r v => by ext x i; simp [smul_smul] }
  trace :=
    { toFun := fun v _ => v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  T0 := 1
  hT0 := by norm_num
  dT := 1
  hdT := by norm_num
  σm x := (1 + x ^ 2)⁻¹
  LmT x := (1 + x ^ 2)⁻¹
  κ x := 2 * (1 + x ^ 2)⁻¹
  gsr x := (1 + x ^ 2)⁻¹
  Gs _ := 2 * Real.pi
  hσm_pos x := by positivity
  hgsr_pos x := by positivity
  hGs_pos _ := by positivity
  hκoc_pos x := by
    have hpos : 0 < (1 + x ^ 2)⁻¹ := by positivity
    have hEq : 2 * (1 + x ^ 2)⁻¹ - ((1 + x ^ 2)⁻¹) ^ 2 * 1 / (1 + x ^ 2)⁻¹ = (1 + x ^ 2)⁻¹ := by
      field_simp [hpos.ne']; ring
    rw [hEq]; exact hpos
  zMax := 1
  hzMax_nonneg := by norm_num
  hzMax_bound x := by
    have hpos : 0 < (1 + x ^ 2)⁻¹ := by positivity
    have hEq : 2 * (1 + x ^ 2)⁻¹ - ((1 + x ^ 2)⁻¹) ^ 2 * 1 / (1 + x ^ 2)⁻¹ = (1 + x ^ 2)⁻¹ := by
      field_simp [hpos.ne']; ring
    rw [hEq]; nlinarith
  ψ := 1 / 2
  hψ_weak w := by
    have he0 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    have hinner : inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 := by
      rw [real_inner_self_eq_norm_sq, he0]; norm_num
    have hbulk : (fun x : ℝ =>
        (1 + x ^ 2)⁻¹ * inner ℝ (((1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0))
            (w • EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (1 + x ^ 2)⁻¹ * (1 / 2 : ℝ) * w) =
        fun x : ℝ => w * (1 + x ^ 2)⁻¹ := by
      ext x
      rw [inner_smul_left, inner_smul_right, hinner]
      simp; ring
    change (∫ x : ℝ, (1 + x ^ 2)⁻¹ *
          inner ℝ (((1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0))
            (w • EuclideanSpace.basisFun (Fin 3) ℝ 0) +
        (1 + x ^ 2)⁻¹ * (1 / 2 : ℝ) * w) +
      ∫ _ : Unit, 2 * Real.pi * ((1 / 2 : ℝ) - 1) * w ∂(Measure.dirac ()) = 0
    rw [hbulk, integral_const_mul, integral_univ_inv_one_add_sq, integral_dirac]
    ring
  hψ_bounds _ := by norm_num
  hψ_tr_bounds _ := by norm_num
  hψ_grad_pos := by
    have he0 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    change 0 < ∫ x : ℝ, (1 + x ^ 2)⁻¹ * ‖(1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ ^ 2
    have hfn : (fun x : ℝ => (1 + x ^ 2)⁻¹ *
        ‖(1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ ^ 2) =
        fun x : ℝ => (1 / 4 : ℝ) * (1 + x ^ 2)⁻¹ := by
      ext x; rw [norm_smul, he0]; norm_num; ring
    rw [hfn, integral_const_mul, integral_univ_inv_one_add_sq]
    positivity
  hψ_loss_pos := by
    change 0 < (∫ x : ℝ, (1 + x ^ 2)⁻¹ * (1 / 2 : ℝ) ^ 2) +
      ∫ _ : Unit, 2 * Real.pi * (1 - (1 / 2 : ℝ)) ^ 2 ∂(Measure.dirac ())
    have hfn : (fun x : ℝ => (1 + x ^ 2)⁻¹ * (1 / 2 : ℝ) ^ 2) =
        fun x : ℝ => (1 / 4 : ℝ) * (1 + x ^ 2)⁻¹ := by ext x; ring
    rw [hfn, integral_const_mul, integral_univ_inv_one_add_sq, integral_dirac]
    positivity
  hψ_int_grad := by
    have he0 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
    change Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹ *
      ‖(1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ ^ 2)
    have hfn : (fun x : ℝ => (1 + x ^ 2)⁻¹ *
        ‖(1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0‖ ^ 2) =
        fun x : ℝ => (1 / 4 : ℝ) * (1 + x ^ 2)⁻¹ := by
      ext x; rw [norm_smul, he0]; norm_num; ring
    rw [hfn]; exact integrable_inv_one_add_sq.const_mul _
  hψ_int_gsr := integrable_inv_one_add_sq.mul_const _
  hψ_int_Gs := by
    change Integrable (fun _ : Unit => 2 * Real.pi * (1 - (1 / 2 : ℝ))) (Measure.dirac ())
    exact integrable_const _
  hψ_int_Gs_sq := by
    change Integrable (fun _ : Unit => 2 * Real.pi * (1 - (1 / 2 : ℝ)) ^ 2) (Measure.dirac ())
    exact integrable_const _
  hψ_int_Gs_tr := by
    change Integrable (fun _ : Unit => 2 * Real.pi * (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ)) (Measure.dirac ())
    exact integrable_const _

/-- Concrete non-vacuous witness for `MagnetoelasticStaticSystem` on `ℂ × ℂ` (`η_me = 1/2 < 1`). -/
def magnetoelasticStaticWitness : MagnetoelasticStaticSystem ℂ ℂ ℂ ℂ where
  HmagHalf := LinearEquiv.refl ℂ ℂ
  LelHalf := LinearEquiv.refl ℂ ℂ
  M := ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Concrete non-vacuous witness for `SAWSusceptibilitySystem` on `ℂ`. -/
def sawSusceptibilityWitness : SAWSusceptibilitySystem ℂ where
  ω := 1
  hω := by norm_num
  PSAW := 1
  hPSAW := by norm_num
  αmin := 1 / 10
  hαmin := by norm_num
  dom := ⊤
  A := 0
  hA_symm _ _ := by simp
  D := ((1 / 10 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  hD_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℂ (((1 / 10 : ℝ) : ℂ) • x) y = inner ℂ x (((1 / 10 : ℝ) : ℂ) • y)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  hD_lower v := by
    have h1 : inner ℂ v (((1 / 10 : ℝ) : ℂ) • v) = (((1 / 10 : ℝ) * ‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    change (1 / 10 : ℝ) * ‖v‖ ^ 2 ≤ (inner ℂ v (((1 / 10 : ℝ) : ℂ) • v)).re
    rw [h1, Complex.ofReal_re]

/-- Concrete non-vacuous witness for `AntiperiodicFloquetSolution` on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`),
built directly from the exact smooth nontrivial `T_p`-antiperiodic LLG solution constructed in
`Theorem4Sharpness.thm4_part2_sharpness_existence` (`γ₀ = 1, ε = 1`). -/
theorem antiperiodicFloquet_nonempty :
    Nonempty (AntiperiodicFloquetSolution (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))) := by
  obtain ⟨ωx, ωy, α, ωp, hp, m, hωy, hxy, hα, hωp_eq, hhp, _, _, hnt, hanti, hsmooth, hLLG⟩ :=
    Theorem4Sharpness.thm4_part2_sharpness_existence (γ0 := 1) (by norm_num) 1 (by norm_num)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ m t := fun t => (hsmooth.differentiable (by simp)) t
  have hωx : 0 < ωx := hωy.trans hxy
  have hωp : 0 < ωp := by rw [hωp_eq]; positivity
  -- Helper: embed `Fin 2 → ℝ` into `EuclideanSpace ℂ (Fin 2)` as a continuous `ℝ`-linear map
  let embedLin : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => (v i : ℂ))
      map_add' := fun u v => by ext i; simp
      map_smul' := fun r v => by ext i; simp }
  let embed : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin 2) := embedLin.toContinuousLinearMap
  have hembed_apply : ∀ (v : Fin 2 → ℝ) (i : Fin 2), embed v i = (v i : ℂ) := fun _ _ => rfl
  -- Explicit continuous formula for `deriv m t` from `(J + α I) m'(t) = - (diag(ωx,ωy) + hp cos(ωp t) I) m(t)`
  have hm'_eq : ∀ t : ℝ, deriv m t =
      ((1 / (1 + α ^ 2)) • (-pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec
        (-(Matrix.diagonal ![ωx, ωy] + (1 * hp * Real.cos (ωp * t)) • 1).mulVec (m t)) := by
    intro t
    have h1 : (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv m t) =
        -(Matrix.diagonal ![ωx, ωy] + (1 * hp * Real.cos (ωp * t)) • 1).mulVec (m t) :=
      eq_neg_of_add_eq_zero_left (hLLG t)
    have hinv : ((1 / (1 + α ^ 2)) • (-pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *
        (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
      have h1a : 1 + α ^ 2 ≠ 0 := by positivity
      ext i j
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pauliJ]; field_simp [h1a]; ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pauliJ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pauliJ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, pauliJ]; field_simp [h1a]
    rw [← h1, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hm_cont : Continuous m := continuous_iff_continuousAt.mpr fun t => (hdiff t).continuousAt
  have hm'_cont : Continuous (deriv m) := by
    have hcoord : ∀ i : Fin 2, Continuous (fun t => deriv m t i) := fun i => by
      have heq : (fun t => deriv m t i) = fun t =>
          (((1 / (1 + α ^ 2)) • (-pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))).mulVec
            (-(Matrix.diagonal ![ωx, ωy] + (1 * hp * Real.cos (ωp * t)) • 1).mulVec (m t))) i :=
        funext fun t => congrFun (hm'_eq t) i
      rw [heq]
      have hm0 : Continuous (fun t => m t 0) := (continuous_apply 0).comp hm_cont
      have hm1 : Continuous (fun t => m t 1) := (continuous_apply 1).comp hm_cont
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliJ, Matrix.smul_apply,
          Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.neg_apply, smul_eq_mul] <;>
        fun_prop
    exact continuous_pi hcoord
  let mC : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => embed (m t)
  let m'C : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => embed (deriv m t)
  have hmC_cont : Continuous mC := embed.continuous.comp hm_cont
  have hm'C_cont : Continuous m'C := embed.continuous.comp hm'_cont
  have hmC_deriv : ∀ t : ℝ, HasDerivAt mC (m'C t) t := fun t =>
    embed.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
  -- Coordinatewise complex conjugation on `EuclideanSpace ℂ (Fin 2)`
  let conjLinear : EuclideanSpace ℂ (Fin 2) →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => star (x i))
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
  let conjOp : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    conjLinear.toContinuousLinearMap
  have hconj_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2), conjOp x i = star (x i) :=
    fun _ _ => rfl
  let h0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.toEuclideanLin (Matrix.diagonal ![(ωx : ℂ), (ωy : ℂ)])).toContinuousLinearMap
  let G : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Matrix.toEuclideanLin pauliSigmaY).toContinuousLinearMap
  let Dα : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (α : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  let F : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (hp : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  have hh0_0 : ∀ x : EuclideanSpace ℂ (Fin 2), h0 x 0 = (ωx : ℂ) * x 0 := fun x => by
    change (Matrix.toEuclideanLin (Matrix.diagonal ![(ωx : ℂ), (ωy : ℂ)]) x) 0 = _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hh0_1 : ∀ x : EuclideanSpace ℂ (Fin 2), h0 x 1 = (ωy : ℂ) * x 1 := fun x => by
    change (Matrix.toEuclideanLin (Matrix.diagonal ![(ωx : ℂ), (ωy : ℂ)]) x) 1 = _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG_0 : ∀ x : EuclideanSpace ℂ (Fin 2), G x 0 = -Complex.I * x 1 := fun x => by
    change (Matrix.toEuclideanLin pauliSigmaY x) 0 = _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, pauliSigmaY]
  have hG_1 : ∀ x : EuclideanSpace ℂ (Fin 2), G x 1 = Complex.I * x 0 := fun x => by
    change (Matrix.toEuclideanLin pauliSigmaY x) 1 = _
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, pauliSigmaY]
  refine ⟨{
    ωp := ωp
    hωp := hωp
    αmin := α
    hαmin := hα
    αmax := α
    hαle := le_rfl
    γ0 := 1
    hγ0 := by norm_num
    hpInf := hp
    hhpInf := hhp.le
    ι := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
    hι_inj := Function.injective_id
    hι_dense := Function.Surjective.denseRange Function.surjective_id
    h0 := h0
    hh0_sa := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℂ (h0 x) y = inner ℂ x (h0 y)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, hh0_0, hh0_1,
        map_mul, Complex.conj_ofReal]
      ring
    G := G
    hG_sa := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℂ (G x) y = inner ℂ x (G y)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, hG_0, hG_1,
        map_mul, map_neg, Complex.conj_I]
      ring
    Dα := Dα
    hDα_sa := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℂ ((α : ℂ) • x) y = inner ℂ x ((α : ℂ) • y)
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    hDα_lower := fun x => by
      have h1 : inner ℂ x ((α : ℂ) • x) = ((α * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      change α * ‖x‖ ^ 2 ≤ (inner ℂ x ((α : ℂ) • x)).re
      rw [h1, Complex.ofReal_re]
    hDα_upper := fun x => by
      have h1 : inner ℂ x ((α : ℂ) • x) = ((α * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
      change (inner ℂ x ((α : ℂ) • x)).re ≤ α * ‖x‖ ^ 2
      rw [h1, Complex.ofReal_re]
    F := F
    hF_sa := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      change inner ℂ ((hp : ℂ) • x) y = inner ℂ x ((hp : ℂ) • y)
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    hF_norm := by
      dsimp only [F]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhp]
      have hid : ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      nlinarith
    conjOp := conjOp
    hconj_smul := fun z x => by ext i; simp [hconj_apply]
    hconj_norm := fun x => by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, hconj_apply, norm_star]
    hF_conj := fun x => by ext i; simp [F, hconj_apply]
    mH := mC
    m := mC
    m' := m'C
    hmH_anti := fun t => by
      ext i
      change (m (t + 2 * Real.pi / ωp) i : ℂ) = -(m t i : ℂ)
      rw [hanti t]; simp
    hmH_real := fun t => by
      ext i; simp [mC, hembed_apply, hconj_apply]
    hmH_nontrivial := by
      obtain ⟨t0, ht0⟩ := hnt
      refine ⟨t0, fun h0eq => ht0 ?_⟩
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v i) h0eq
      simpa [mC, hembed_apply] using hi
    hm_ae := Filter.Eventually.of_forall fun _ => rfl
    hm_meas := hmC_cont.aestronglyMeasurable
    hm_L2 := (hmC_cont.norm.pow 2).continuousOn.integrableOn_Icc
    hm'_meas := hm'C_cont.aestronglyMeasurable
    hm'_L2 := (hm'C_cont.norm.pow 2).continuousOn.integrableOn_Icc
    hmH_AC := fun t _ => by
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hmC_deriv s) (hm'C_cont.intervalIntegrable _ _)).symm
    hpde_weak := fun w => Filter.Eventually.of_forall fun t => by
      have hvec : h0 (mC t) + ((-Complex.I) • G (m'C t) + Dα (m'C t)) +
          (Real.cos (ωp * t) : ℂ) • F (mC t) = 0 := by
        have h0eq := hLLG t
        have h0_eq : α * deriv m t 0 - deriv m t 1 + (ωx + hp * Real.cos (ωp * t)) * m t 0 = 0 := by
          have := congrFun h0eq 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliJ] at this
          linarith
        have h1_eq : deriv m t 0 + α * deriv m t 1 + (ωy + hp * Real.cos (ωp * t)) * m t 1 = 0 := by
          have := congrFun h0eq 1
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliJ] at this
          linarith
        have h0C : ((α * deriv m t 0 - deriv m t 1 + (ωx + hp * Real.cos (ωp * t)) * m t 0 : ℝ) : ℂ) = 0 := by
          rw [h0_eq, Complex.ofReal_zero]
        have h1C : ((deriv m t 0 + α * deriv m t 1 + (ωy + hp * Real.cos (ωp * t)) * m t 1 : ℝ) : ℂ) = 0 := by
          rw [h1_eq, Complex.ofReal_zero]
        ext i
        fin_cases i
        · change h0 (mC t) 0 + ((-Complex.I) * G (m'C t) 0 + (α : ℂ) * m'C t 0) +
              (Real.cos (ωp * t) : ℂ) * ((hp : ℂ) * mC t 0) = 0
          rw [hh0_0, hG_0]
          simp only [mC, m'C, hembed_apply]
          simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] at h0C
          linear_combination h0C + (deriv m t 1 : ℂ) * Complex.I_mul_I
        · change h0 (mC t) 1 + ((-Complex.I) * G (m'C t) 1 + (α : ℂ) * m'C t 1) +
              (Real.cos (ωp * t) : ℂ) * ((hp : ℂ) * mC t 1) = 0
          rw [hh0_1, hG_1]
          simp only [mC, m'C, hembed_apply]
          simp only [Complex.ofReal_add, Complex.ofReal_mul] at h1C
          linear_combination h1C - (deriv m t 0 : ℂ) * Complex.I_mul_I
      have hinner : inner ℂ w (h0 (mC t) + ((-Complex.I) • G (m'C t) + Dα (m'C t)) +
          (Real.cos (ωp * t) : ℂ) • F (mC t)) = 0 := by
        rw [hvec, inner_zero_right]
      simpa [inner_add_right, inner_smul_right] using hinner
  }⟩

end MagnonLaws.Witnesses
