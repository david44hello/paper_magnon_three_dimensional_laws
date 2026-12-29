-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws.SupportDefs

/-!
# Proof of Theorem 4 Jacobi Constants (`eq:jacobi_consts`):
# Exact Kernel-Checked Rational `LDLᵀ` + AM-GM Bounds on `C_ell` and `C_alp`

Proves from Lean's three standard axioms ONLY (zero external assumptions, zero floating-point):
1. `2.20253078 < C_ell` and `C_ell < 2.20253079` (hence `C_ell < 2.202531`);
2. `0.72108478 < C_alp` and `C_alp < 0.72108479` (hence `C_alp < 0.721085`);
3. Quadratic form bounds `|jacobiQuadEll a| ≤ C_ell * ∑' n, (a n)²` and
   `|jacobiQuadAlp a| ≤ C_alp * ∑' n, (a n)²` for every `a ∈ ℓ²(ℤ)`.

Method:
- Upper bounds: partition `ℤ` into the 16-index core `I = {-8, ..., 7}` and two tails `n ≥ 8`,
  `n ≤ -9`; compensate the two severed edges `(-9, -8)` and `(7, 8)` by AM-GM; bound both tails
  pointwise via AM-GM and monotonicity of the weights (`b_7 + b_8 < U`); and complete the square
  on the 16-index core using exact rational tridiagonal Cholesky pivots `d_0, ..., d_15 > 0`
  (verified in exact `ℚ` arithmetic by `decide`).
- Lower bounds: evaluate `jacobiQuadEll` and `jacobiQuadAlp` on explicit finite integer test
  vectors supported on `{-8, ..., 7}` and verify the exact rational Rayleigh quotients by `norm_num`.
-/

@[expose] public section

namespace MagnonLaws.Theorem4Jacobi

/-! ### Computable rational certificates (`b_n`, Cholesky pivots, and lower-bound witnesses) -/

/-- Exact rational superdiagonal `b_n^{ell} = 2 / (|2n+1| |2n+3|)`. -/
def bEllQ (n : ℤ) : ℚ :=
  (2 : ℚ) / (|(2 * n + 1 : ℚ)| * |(2 * n + 3 : ℚ)|)

/-- Exact rational superdiagonal `b_n^{alp} = 2 |n+1| / (|2n+1| |2n+3|)`. -/
def bAlpQ (n : ℤ) : ℚ :=
  (2 * |(n + 1 : ℚ)|) / (|(2 * n + 1 : ℚ)| * |(2 * n + 3 : ℚ)|)

/-- Exact rational upper-bound certificate targets `U_ell = 2.202530789` and `U_alp = 0.721084789`. -/
def UEllQ : ℚ := 2202530789 / 1000000000
def UAlpQ : ℚ := 721084789 / 1000000000

/-- Recursive exact rational tridiagonal Cholesky pivot sequence `d_k` (`k = 0..15`) for
`U I - (A_core + b_7 (e_0 e_0ᵀ + e_15 e_15ᵀ))`. -/
def choleskyPivots (b : ℤ → ℚ) (U : ℚ) : ℕ → ℚ
  | 0 => U - b 7
  | k + 1 =>
    let diag := U - if k + 1 = 15 then b 7 else 0
    let prev := choleskyPivots b U k
    diag - (b ((k : ℤ) - 8)) ^ 2 / prev

/-- Kernel-verified positivity of all 16 rational Cholesky pivots for `C_ell` at `U_ell = 2.202530789`. -/
theorem choleskyPivots_ell_pos : ∀ k : Fin 16, 0 < choleskyPivots bEllQ UEllQ k.1 := by
  intro k; fin_cases k <;> norm_num [choleskyPivots, bEllQ, UEllQ]

/-- Kernel-verified positivity of all 16 rational Cholesky pivots for `C_alp` at `U_alp = 0.721084789`. -/
theorem choleskyPivots_alp_pos : ∀ k : Fin 16, 0 < choleskyPivots bAlpQ UAlpQ k.1 := by
  intro k; fin_cases k <;> norm_num [choleskyPivots, bAlpQ, UAlpQ]

/-- Explicit finite integer witness vector for the lower bound `2.20253078 < C_ell`. -/
def vEllWitness : ℤ → ℤ
  | -4 => 32
  | -3 => 1245
  | -2 => 20551
  | -1 => 67647
  | 0 => 67647
  | 1 => 20551
  | 2 => 1245
  | 3 => 32
  | _ => 0

/-- Explicit finite integer witness vector for the lower bound `0.72108478 < C_alp`. -/
def vAlpWitness : ℤ → ℤ
  | 0 => 65072
  | 1 => 70384
  | 2 => 27642
  | 3 => 6786
  | 4 => 1219
  | 5 => 173
  | 6 => 20
  | 7 => 2
  | _ => 0

theorem icc_m4_3 : Finset.Icc (-4 : ℤ) 3 = {-4, -3, -2, -1, 0, 1, 2, 3} := by decide
theorem icc_m4_2 : Finset.Icc (-4 : ℤ) 2 = {-4, -3, -2, -1, 0, 1, 2} := by decide
theorem icc_0_7 : Finset.Icc (0 : ℤ) 7 = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
theorem icc_0_6 : Finset.Icc (0 : ℤ) 6 = {0, 1, 2, 3, 4, 5, 6} := by decide

theorem vEllWitness_normSq_pos :
    (0 : ℚ) < ∑ n ∈ Finset.Icc (-4 : ℤ) 3, ((vEllWitness n : ℚ)) ^ 2 := by
  rw [icc_m4_3]; norm_num [vEllWitness]

theorem vAlpWitness_normSq_pos :
    (0 : ℚ) < ∑ n ∈ Finset.Icc (0 : ℤ) 7, ((vAlpWitness n : ℚ)) ^ 2 := by
  rw [icc_0_7]; norm_num [vAlpWitness]

/-- Exact rational verification of the lower bound witness for `C_ell`. -/
theorem vEllWitness_rq_gt :
    (220253078 / 100000000 : ℚ) * (∑ n ∈ Finset.Icc (-4 : ℤ) 3, ((vEllWitness n : ℚ)) ^ 2) <
    ∑ n ∈ Finset.Icc (-4 : ℤ) 2, (2 * bEllQ n) * (vEllWitness n : ℚ) * (vEllWitness (n + 1) : ℚ) := by
  rw [icc_m4_3, icc_m4_2]; norm_num [vEllWitness, bEllQ]

/-- Exact rational verification of the lower bound witness for `C_alp`. -/
theorem vAlpWitness_rq_gt :
    (72108478 / 100000000 : ℚ) * (∑ n ∈ Finset.Icc (0 : ℤ) 7, ((vAlpWitness n : ℚ)) ^ 2) <
    ∑ n ∈ Finset.Icc (0 : ℤ) 6, (2 * bAlpQ n) * (vAlpWitness n : ℚ) * (vAlpWitness (n + 1) : ℚ) := by
  rw [icc_0_7, icc_0_6]; norm_num [vAlpWitness, bAlpQ]

noncomputable section

/-- Exact 16-index core completing-the-square inequality: if all 16 pivots `d_0..d_15 > 0`, then
`b_7 x_0² + b_7 x_15² + ∑_{k=0}^{14} 2 b_{k-8} x_k x_{k+1} ≤ U ∑_{k=0}^{15} x_k²`. -/
theorem core_cholesky_bound (b : ℤ → ℚ) (U : ℚ)
    (hpos : ∀ k : Fin 16, 0 < choleskyPivots b U k.1) (x : Fin 16 → ℝ) :
    (b 7 : ℝ) * (x 0) ^ 2 + (b 7 : ℝ) * (x 15) ^ 2 +
      ∑ k : Fin 15, (2 * (b ((k.1 : ℤ) - 8) : ℝ)) * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ ≤
      (U : ℝ) * ∑ k : Fin 16, (x k) ^ 2 := by
  let d : ℕ → ℝ := fun k => (choleskyPivots b U k : ℝ)
  have hd_pos : ∀ k : Fin 16, 0 < d k.1 := fun k => Rat.cast_pos.mpr (hpos k)
  have hd_ne : ∀ k : Fin 16, d k.1 ≠ 0 := fun k => (hd_pos k).ne'
  -- The sum of 16 nonnegative squares equals `RHS - LHS`!
  have hsq_nonneg : 0 ≤
      (∑ k : Fin 15, d k.1 * (x ⟨k.1, by omega⟩ -
          ((b ((k.1 : ℤ) - 8) : ℝ) / d k.1) * x ⟨k.1 + 1, by omega⟩) ^ 2) +
      d 15 * (x 15) ^ 2 := by
    refine add_nonneg (Finset.sum_nonneg fun k _ => ?_) (mul_nonneg (hd_pos 15).le (sq_nonneg _))
    exact mul_nonneg (hd_pos ⟨k.1, by omega⟩).le (sq_nonneg _)
  -- Expand each square and telescope!
  have hexpand : ∀ k : Fin 15,
      d k.1 * (x ⟨k.1, by omega⟩ -
        ((b ((k.1 : ℤ) - 8) : ℝ) / d k.1) * x ⟨k.1 + 1, by omega⟩) ^ 2 =
      d k.1 * (x ⟨k.1, by omega⟩) ^ 2 -
        (2 * (b ((k.1 : ℤ) - 8) : ℝ)) * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
        ((b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1) * (x ⟨k.1 + 1, by omega⟩) ^ 2 := by
    intro k
    have hne := hd_ne ⟨k.1, by omega⟩
    field_simp [hne]
    ring
  have hrec : ∀ k : Fin 15,
      d (k.1 + 1) + (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1 =
      (U : ℝ) - if k.1 + 1 = 15 then (b 7 : ℝ) else 0 := by
    intro k
    have hq : choleskyPivots b U (k.1 + 1) + (b ((k.1 : ℤ) - 8)) ^ 2 / choleskyPivots b U k.1 =
        U - if k.1 + 1 = 15 then b 7 else 0 := by
      simp only [choleskyPivots]; ring
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
    simpa [d, apply_ite (Rat.cast : ℚ → ℝ)] using hcast
  have h0 : d 0 = (U : ℝ) - (b 7 : ℝ) := by
    simp [d, choleskyPivots]
  have hid :
      (∑ k : Fin 15, d k.1 * (x ⟨k.1, by omega⟩ -
          ((b ((k.1 : ℤ) - 8) : ℝ) / d k.1) * x ⟨k.1 + 1, by omega⟩) ^ 2) +
        d 15 * (x 15) ^ 2 =
      (U : ℝ) * (∑ k : Fin 16, (x k) ^ 2) -
        ((b 7 : ℝ) * (x 0) ^ 2 + (b 7 : ℝ) * (x 15) ^ 2 +
          ∑ k : Fin 15, (2 * (b ((k.1 : ℤ) - 8) : ℝ)) * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) := by
    simp_rw [hexpand]
    -- Use explicit `Fin.sum_univ_succ` / `Fin.sum_univ_castSucc` telescoping for `Fin 16`!
    have hsum1 :
        (∑ k : Fin 15, (d k.1 * (x ⟨k.1, by omega⟩) ^ 2 -
          2 * (b ((k.1 : ℤ) - 8) : ℝ) * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩ +
          (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1 * (x ⟨k.1 + 1, by omega⟩) ^ 2)) =
        (∑ k : Fin 15, d k.1 * (x ⟨k.1, by omega⟩) ^ 2) -
        (∑ k : Fin 15, 2 * (b ((k.1 : ℤ) - 8) : ℝ) * x ⟨k.1, by omega⟩ * x ⟨k.1 + 1, by omega⟩) +
        (∑ k : Fin 15, (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1 * (x ⟨k.1 + 1, by omega⟩) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum1]
    have hcombine :
        (∑ k : Fin 15, d k.1 * (x ⟨k.1, by omega⟩) ^ 2) + d 15 * (x 15) ^ 2 +
        (∑ k : Fin 15, (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1 * (x ⟨k.1 + 1, by omega⟩) ^ 2) =
        d 0 * (x 0) ^ 2 +
        ∑ k : Fin 15, (d (k.1 + 1) + (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1) * (x ⟨k.1 + 1, by omega⟩) ^ 2 := by
      have hcast16 :
          (∑ k : Fin 16, d k.1 * (x k) ^ 2) =
          (∑ k : Fin 15, d k.1 * (x ⟨k.1, by omega⟩) ^ 2) + d 15 * (x 15) ^ 2 := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hsucc16 :
          (∑ k : Fin 16, d k.1 * (x k) ^ 2) =
          d 0 * (x 0) ^ 2 + ∑ k : Fin 15, d (k.1 + 1) * (x ⟨k.1 + 1, by omega⟩) ^ 2 := by
        rw [Fin.sum_univ_succ]; rfl
      rw [← hcast16, hsucc16, add_assoc, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    have hrhs :
        d 0 * (x 0) ^ 2 +
        (∑ k : Fin 15, (d (k.1 + 1) + (b ((k.1 : ℤ) - 8) : ℝ) ^ 2 / d k.1) * (x ⟨k.1 + 1, by omega⟩) ^ 2) =
        (U : ℝ) * (∑ k : Fin 16, (x k) ^ 2) - (b 7 : ℝ) * (x 0) ^ 2 - (b 7 : ℝ) * (x 15) ^ 2 := by
      simp_rw [hrec]
      have hsucc16 :
          (∑ k : Fin 16, (U : ℝ) * (x k) ^ 2) =
          (U : ℝ) * (x 0) ^ 2 + ∑ k : Fin 15, (U : ℝ) * (x ⟨k.1 + 1, by omega⟩) ^ 2 := by
        rw [Fin.sum_univ_succ]; rfl
      rw [Finset.mul_sum, hsucc16, h0]
      have hsplit15 :
          (∑ k : Fin 15, ((U : ℝ) - if k.1 + 1 = 15 then (b 7 : ℝ) else 0) * (x ⟨k.1 + 1, by omega⟩) ^ 2) =
          (∑ k : Fin 15, (U : ℝ) * (x ⟨k.1 + 1, by omega⟩) ^ 2) - (b 7 : ℝ) * (x 15) ^ 2 := by
        have hsub : ∀ k : Fin 15,
            ((U : ℝ) - if k.1 + 1 = 15 then (b 7 : ℝ) else 0) * (x ⟨k.1 + 1, by omega⟩) ^ 2 =
            (U : ℝ) * (x ⟨k.1 + 1, by omega⟩) ^ 2 -
              (if k = 14 then (b 7 : ℝ) * (x 15) ^ 2 else 0) := by
          intro k
          by_cases hk : k = 14
          · subst hk; simp [sub_mul]
          · have hk' : k.1 + 1 ≠ 15 := fun h => hk (Fin.ext (by omega))
            simp [hk, hk']
        simp only [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsplit15]; ring
    linarith
  linarith

/-! ### Weight formulas, monotonicity, and full `ℓ²(ℤ)` upper bounds -/

/-- Exact identity `jacobiWeightEll n = 2 * bEllQ n`. -/
theorem jacobiWeightEll_eq (n : ℤ) : jacobiWeightEll n = 2 * (bEllQ n : ℝ) := by
  dsimp only [jacobiWeightEll, bEllQ]
  push_cast
  have h1 : |(n : ℝ) + 1 / 2| = |(2 * (n : ℝ) + 1)| / 2 := by
    have : (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |(n : ℝ) + 3 / 2| = |(2 * (n : ℝ) + 3)| / 2 := by
    have : (n : ℝ) + 3 / 2 = (2 * (n : ℝ) + 3) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1, h2]
  have hn1 : |(2 * (n : ℝ) + 1)| ≠ 0 := abs_ne_zero.mpr (by
    intro h; have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
    omega)
  have hn3 : |(2 * (n : ℝ) + 3)| ≠ 0 := abs_ne_zero.mpr (by
    intro h; have : (2 * n + 3 : ℤ) = 0 := by exact_mod_cast h
    omega)
  field_simp [hn1, hn3]

/-- Exact identity `jacobiWeightAlp n = 2 * bAlpQ n`. -/
theorem jacobiWeightAlp_eq (n : ℤ) : jacobiWeightAlp n = 2 * (bAlpQ n : ℝ) := by
  dsimp only [jacobiWeightAlp, bAlpQ]
  push_cast
  have h1 : |(n : ℝ) + 1 / 2| = |(2 * (n : ℝ) + 1)| / 2 := by
    have : (n : ℝ) + 1 / 2 = (2 * (n : ℝ) + 1) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : |(n : ℝ) + 3 / 2| = |(2 * (n : ℝ) + 3)| / 2 := by
    have : (n : ℝ) + 3 / 2 = (2 * (n : ℝ) + 3) / 2 := by ring
    rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h1, h2]
  have hn1 : |(2 * (n : ℝ) + 1)| ≠ 0 := abs_ne_zero.mpr (by
    intro h; have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
    omega)
  have hn3 : |(2 * (n : ℝ) + 3)| ≠ 0 := abs_ne_zero.mpr (by
    intro h; have : (2 * n + 3 : ℤ) = 0 := by exact_mod_cast h
    omega)
  field_simp [hn1, hn3]

theorem bEllQ_symm (n : ℤ) : bEllQ (-2 - n) = bEllQ n := by
  dsimp only [bEllQ]
  have h1 : (|(2 * (-2 - n : ℤ) + 1 : ℚ)|) = |(2 * n + 3 : ℚ)| := by
    have : (2 * (-2 - n : ℤ) + 1 : ℚ) = -(2 * n + 3 : ℚ) := by push_cast; ring
    rw [this, abs_neg]
  have h2 : (|(2 * (-2 - n : ℤ) + 3 : ℚ)|) = |(2 * n + 1 : ℚ)| := by
    have : (2 * (-2 - n : ℤ) + 3 : ℚ) = -(2 * n + 1 : ℚ) := by push_cast; ring
    rw [this, abs_neg]
  rw [h1, h2, mul_comm]

theorem bAlpQ_symm (n : ℤ) : bAlpQ (-2 - n) = bAlpQ n := by
  dsimp only [bAlpQ]
  have h0 : (|((-2 - n : ℤ) + 1 : ℚ)|) = |(n + 1 : ℚ)| := by
    have : ((-2 - n : ℤ) + 1 : ℚ) = -(n + 1 : ℚ) := by push_cast; ring
    rw [this, abs_neg]
  have h1 : (|(2 * (-2 - n : ℤ) + 1 : ℚ)|) = |(2 * n + 3 : ℚ)| := by
    have : (2 * (-2 - n : ℤ) + 1 : ℚ) = -(2 * n + 3 : ℚ) := by push_cast; ring
    rw [this, abs_neg]
  have h2 : (|(2 * (-2 - n : ℤ) + 3 : ℚ)|) = |(2 * n + 1 : ℚ)| := by
    have : (2 * (-2 - n : ℤ) + 3 : ℚ) = -(2 * n + 1 : ℚ) := by push_cast; ring
    rw [this, abs_neg]
  rw [h0, h1, h2]; ring

theorem bEllQ_nonneg (n : ℤ) : 0 ≤ (bEllQ n : ℝ) := by
  dsimp only [bEllQ]; positivity

theorem bAlpQ_nonneg (n : ℤ) : 0 ≤ (bAlpQ n : ℝ) := by
  dsimp only [bAlpQ]; positivity

theorem bEllQ_le_two (n : ℤ) : (bEllQ n : ℝ) ≤ 2 := by
  dsimp only [bEllQ]; push_cast
  have h1 : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by
    have hne : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  have h3 : (1 : ℝ) ≤ |(2 * (n : ℝ) + 3)| := by
    have hne : (2 * n + 3 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  have hprod : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| * |(2 * (n : ℝ) + 3)| := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem bAlpQ_le_one (n : ℤ) : (bAlpQ n : ℝ) ≤ 1 := by
  dsimp only [bAlpQ]; push_cast
  have h1 : (1 : ℝ) ≤ |(2 * (n : ℝ) + 1)| := by
    have hne : (2 * n + 1 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  have h3 : (1 : ℝ) ≤ |(2 * (n : ℝ) + 3)| := by
    have hne : (2 * n + 3 : ℤ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs hne
  rw [div_le_iff₀ (by positivity)]
  by_cases hn : n ≥ 0
  · have hn' : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith
  · by_cases hm1 : n = -1
    · subst hm1; norm_num
    · have hn' : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      nlinarith

theorem bEllQ_tail_le {n : ℤ} (hn : 7 ≤ n) : (bEllQ n : ℝ) ≤ (bEllQ 7 : ℝ) := by
  dsimp only [bEllQ]; push_cast
  have hn' : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 7 + 1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 7 + 3)]
  gcongr

theorem bAlpQ_tail_le {n : ℤ} (hn : 7 ≤ n) : (bAlpQ n : ℝ) ≤ (bAlpQ 7 : ℝ) := by
  dsimp only [bAlpQ]; push_cast
  have hn' : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 + 1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 7 + 1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 7 + 3)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Generic infinite-dimensional tridiagonal Jacobi upper bound on `ℓ²(ℤ)` from:
(i) symmetry `b(-2 - n) = b(n)`, (ii) global bound `0 ≤ b(n) ≤ B`, (iii) tail bound
`b(n) ≤ b(7)` for `n ≥ 7` with `2 b(7) ≤ U`, and (iv) 16 positive rational Cholesky pivots. -/
theorem jacobi_upper_bound_general (b : ℤ → ℚ) (U : ℚ) (B : ℝ)
    (hB : 0 ≤ B)
    (hsymm : ∀ n : ℤ, b (-2 - n) = b n)
    (hnonneg : ∀ n : ℤ, 0 ≤ (b n : ℝ))
    (hbound : ∀ n : ℤ, (b n : ℝ) ≤ B)
    (htail : ∀ n : ℤ, 7 ≤ n → (b n : ℝ) ≤ (b 7 : ℝ))
    (htailU : 2 * (b 7 : ℝ) ≤ (U : ℝ))
    (hpos : ∀ k : Fin 16, 0 < choleskyPivots b U k.1)
    {a : ℤ → ℝ} (ha : Summable (fun n : ℤ => (a n) ^ 2)) :
    Summable (fun n : ℤ => (2 * (b n : ℝ)) * a n * a (n + 1)) ∧
    |∑' n : ℤ, (2 * (b n : ℝ)) * a n * a (n + 1)| ≤ (U : ℝ) * ∑' n : ℤ, (a n) ^ 2 := by
  have ha_shift : Summable (fun n : ℤ => (a (n + 1)) ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr ha
  have hterm_summ : Summable (fun n : ℤ => (2 * (b n : ℝ)) * a n * a (n + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => B * ((a n) ^ 2 + (a (n + 1)) ^ 2))
      ((ha.add ha_shift).mul_left B) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [hnonneg n])]
    have h2 : 2 * |a n| * |a (n + 1)| ≤ (a n) ^ 2 + (a (n + 1)) ^ 2 := by
      nlinarith [sq_nonneg (|a n| - |a (n + 1)|), sq_abs (a n), sq_abs (a (n + 1))]
    have hb := hbound n
    calc 2 * (b n : ℝ) * |a n| * |a (n + 1)|
        = (b n : ℝ) * (2 * |a n| * |a (n + 1)|) := by ring
      _ ≤ B * ((a n) ^ 2 + (a (n + 1)) ^ 2) :=
          mul_le_mul hb h2 (by positivity) hB
  refine ⟨hterm_summ, ?_⟩
  -- Prove upper bound for any `a` (and applying to `fun n => (-1)^n * a n` gives the `-` sign!).
  suffices hmain : ∀ c : ℤ → ℝ, Summable (fun n : ℤ => (c n) ^ 2) →
      (∑' n : ℤ, (2 * (b n : ℝ)) * c n * c (n + 1)) ≤ (U : ℝ) * ∑' n : ℤ, (c n) ^ 2 by
    rw [abs_le]
    constructor
    · -- Negate odd indices: `c n = if n % 2 = 0 then a n else -a n` flips every `c n * c (n + 1)`.
      let c : ℤ → ℝ := fun n => if Even n then a n else -a n
      have hc_sq : ∀ n : ℤ, (c n) ^ 2 = (a n) ^ 2 := fun n => by
        dsimp only [c]; split_ifs <;> ring
      have hc_prod : ∀ n : ℤ, c n * c (n + 1) = -(a n * a (n + 1)) := fun n => by
        dsimp only [c]
        by_cases he : Even n
        · have ho : ¬Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
          simp [he, ho]
        · have he1 : Even (n + 1) := by rwa [Int.even_add_one]
          simp [he, he1]
      have h1 := hmain c (by simpa only [hc_sq] using ha)
      simp_rw [hc_sq] at h1
      have hneg : (∑' n : ℤ, (2 * (b n : ℝ)) * c n * c (n + 1)) =
          -(∑' n : ℤ, (2 * (b n : ℝ)) * a n * a (n + 1)) := by
        rw [← tsum_neg]
        congr 1; ext n; rw [mul_assoc, hc_prod n]; ring
      linarith
    · exact hmain a ha
  intro c hc
  have hc_shift : Summable (fun n : ℤ => (c (n + 1)) ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hc
  have hcsumm : Summable (fun n : ℤ => (2 * (b n : ℝ)) * c n * c (n + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℤ => B * ((c n) ^ 2 + (c (n + 1)) ^ 2))
      ((hc.add hc_shift).mul_left B) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by linarith [hnonneg n])]
    have h2 : 2 * |c n| * |c (n + 1)| ≤ (c n) ^ 2 + (c (n + 1)) ^ 2 := by
      nlinarith [sq_nonneg (|c n| - |c (n + 1)|), sq_abs (c n), sq_abs (c (n + 1))]
    calc 2 * (b n : ℝ) * |c n| * |c (n + 1)|
        = (b n : ℝ) * (2 * |c n| * |c (n + 1)|) := by ring
      _ ≤ B * ((c n) ^ 2 + (c (n + 1)) ^ 2) := mul_le_mul (hbound n) h2 (by positivity) hB
  -- Finite partial sums over `Icc (-N - 9) (N + 8)` converge to the `tsum`, so bound every finite box!
  have hbox : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 8), (2 * (b n : ℝ)) * c n * c (n + 1)) ≤
      (U : ℝ) * ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 9), (c n) ^ 2 := by
    intro N
    -- Partition edges `Icc (-N-9) (N+8)` into:
    -- left tail `Icc (-N-9) (-9)`, core `Icc (-8) 6`, right tail `Icc 7 (N+8)`.
    have hdisj1 : Disjoint (Finset.Icc (-(N : ℤ) - 9) (-9)) (Finset.Icc (-8 : ℤ) 6) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hdisj2 : Disjoint (Finset.Icc (-(N : ℤ) - 9) (-9) ∪ Finset.Icc (-8 : ℤ) 6)
        (Finset.Icc (7 : ℤ) ((N : ℤ) + 8)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 8) =
        (Finset.Icc (-(N : ℤ) - 9) (-9) ∪ Finset.Icc (-8 : ℤ) 6) ∪
          Finset.Icc (7 : ℤ) ((N : ℤ) + 8) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    -- Bound left tail `n ∈ [-N-9, -9]` by `b(7) * (c n² + c(n+1)²)`
    have hleft_le :
        (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (2 * (b n : ℝ)) * c n * c (n + 1)) ≤
        (b 7 : ℝ) * (c (-8)) ^ 2 +
          (2 * (b 7 : ℝ)) * ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c n) ^ 2 := by
      have hpt : ∀ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9),
          (2 * (b n : ℝ)) * c n * c (n + 1) ≤ (b 7 : ℝ) * ((c n) ^ 2 + (c (n + 1)) ^ 2) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hbn : (b n : ℝ) ≤ (b 7 : ℝ) := by
          have := htail (-2 - n) (by omega)
          rwa [hsymm n] at this
        have h2 : 2 * c n * c (n + 1) ≤ (c n) ^ 2 + (c (n + 1)) ^ 2 := by
          nlinarith [sq_nonneg (c n - c (n + 1))]
        have hbn0 := hnonneg n
        have hb70 := hnonneg 7
        nlinarith [sq_nonneg (c n), sq_nonneg (c (n + 1))]
      calc (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (2 * (b n : ℝ)) * c n * c (n + 1))
          ≤ ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (b 7 : ℝ) * ((c n) ^ 2 + (c (n + 1)) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (b 7 : ℝ) * (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c n) ^ 2) +
            (b 7 : ℝ) * (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c (n + 1)) ^ 2) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (b 7 : ℝ) * (c (-8)) ^ 2 +
            (2 * (b 7 : ℝ)) * ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c n) ^ 2 := by
              have hshift :
                  (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c (n + 1)) ^ 2) =
                  (∑ m ∈ Finset.Icc (-(N : ℤ) - 8) (-8), (c m) ^ 2) := by
                refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
                · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
                · intro a _ b _ hab; omega
                · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩
                · intro _ _; rfl
              rw [hshift]
              have hsub :
                  (∑ m ∈ Finset.Icc (-(N : ℤ) - 8) (-8), (c m) ^ 2) ≤
                  (c (-8)) ^ 2 + ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c n) ^ 2 := by
                have hinc : Finset.Icc (-(N : ℤ) - 8) (-8) ⊆
                    insert (-8 : ℤ) (Finset.Icc (-(N : ℤ) - 9) (-9)) := by
                  intro m hm; simp only [Finset.mem_insert, Finset.mem_Icc] at hm ⊢; omega
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (c m) ^ 2) hinc
                  (fun m _ _ => sq_nonneg (c m))
                rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hle
                exact hle
              nlinarith [hnonneg 7]
    -- Bound right tail `n ∈ [7, N+8]` by `b(7) * c(7)² + 2 b(7) * ∑_{m ∈ [8, N+9]} c(m)²`
    have hright_le :
        (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (2 * (b n : ℝ)) * c n * c (n + 1)) ≤
        (b 7 : ℝ) * (c 7) ^ 2 +
          (2 * (b 7 : ℝ)) * ∑ m ∈ Finset.Icc (8 : ℤ) ((N : ℤ) + 9), (c m) ^ 2 := by
      have hpt : ∀ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8),
          (2 * (b n : ℝ)) * c n * c (n + 1) ≤ (b 7 : ℝ) * ((c n) ^ 2 + (c (n + 1)) ^ 2) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hbn : (b n : ℝ) ≤ (b 7 : ℝ) := htail n hn.1
        have h2 : 2 * c n * c (n + 1) ≤ (c n) ^ 2 + (c (n + 1)) ^ 2 := by
          nlinarith [sq_nonneg (c n - c (n + 1))]
        have hbn0 := hnonneg n
        have hb70 := hnonneg 7
        nlinarith [sq_nonneg (c n), sq_nonneg (c (n + 1))]
      calc (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (2 * (b n : ℝ)) * c n * c (n + 1))
          ≤ ∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (b 7 : ℝ) * ((c n) ^ 2 + (c (n + 1)) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = (b 7 : ℝ) * (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (c n) ^ 2) +
            (b 7 : ℝ) * (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (c (n + 1)) ^ 2) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (b 7 : ℝ) * (c 7) ^ 2 +
            (2 * (b 7 : ℝ)) * ∑ m ∈ Finset.Icc (8 : ℤ) ((N : ℤ) + 9), (c m) ^ 2 := by
              have hshift :
                  (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (c (n + 1)) ^ 2) =
                  (∑ m ∈ Finset.Icc (8 : ℤ) ((N : ℤ) + 9), (c m) ^ 2) := by
                refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
                · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
                · intro a _ b _ hab; omega
                · intro m hm; exact ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩
                · intro _ _; rfl
              rw [hshift]
              have hsub :
                  (∑ n ∈ Finset.Icc (7 : ℤ) ((N : ℤ) + 8), (c n) ^ 2) ≤
                  (c 7) ^ 2 + ∑ m ∈ Finset.Icc (8 : ℤ) ((N : ℤ) + 9), (c m) ^ 2 := by
                have hinc : Finset.Icc (7 : ℤ) ((N : ℤ) + 8) ⊆
                    insert (7 : ℤ) (Finset.Icc (8 : ℤ) ((N : ℤ) + 9)) := by
                  intro m hm; simp only [Finset.mem_insert, Finset.mem_Icc] at hm ⊢; omega
                have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m => (c m) ^ 2) hinc
                  (fun m _ _ => sq_nonneg (c m))
                rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hle
                exact hle
              nlinarith [hnonneg 7]
    -- Apply our 16-index Cholesky bound to `x k = c (k - 8)`!
    have hcore := core_cholesky_bound b U hpos (fun k : Fin 16 => c ((k.1 : ℤ) - 8))
    have hcore_edges :
        (∑ n ∈ Finset.Icc (-8 : ℤ) 6, (2 * (b n : ℝ)) * c n * c (n + 1)) =
        ∑ k : Fin 15, (2 * (b ((k.1 : ℤ) - 8) : ℝ)) * c ((k.1 : ℤ) - 8) * c (((k.1 + 1 : ℕ) : ℤ) - 8) := by
      refine Finset.sum_bij (fun n hn => ⟨(n + 8).toNat, by simp only [Finset.mem_Icc] at hn; omega⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        have h' : (a + 8).toNat = (b + 8).toNat := congrArg Fin.val hab
        omega
      · intro k _
        have hk := k.2
        refine ⟨(k.1 : ℤ) - 8, by simp only [Finset.mem_Icc]; omega, Fin.ext (by dsimp; omega)⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have h1 : (((n + 8).toNat : ℤ) - 8) = n := by omega
        have h2 : ((((n + 8).toNat + 1 : ℕ) : ℤ) - 8) = n + 1 := by omega
        rw [h1, h2]
    have hcore_verts :
        (∑ k : Fin 16, (c ((k.1 : ℤ) - 8)) ^ 2) = ∑ m ∈ Finset.Icc (-8 : ℤ) 7, (c m) ^ 2 := by
      refine Finset.sum_bij (fun k _ => (k.1 : ℤ) - 8) ?_ ?_ ?_ ?_
      · intro k _; have hk := k.2; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ hab; exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        exact ⟨⟨(m + 8).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    have hcore' :
        (b 7 : ℝ) * (c (-8)) ^ 2 + (b 7 : ℝ) * (c 7) ^ 2 +
          (∑ n ∈ Finset.Icc (-8 : ℤ) 6, (2 * (b n : ℝ)) * c n * c (n + 1)) ≤
        (U : ℝ) * ∑ m ∈ Finset.Icc (-8 : ℤ) 7, (c m) ^ 2 := by
      rw [hcore_edges, ← hcore_verts]
      simpa only [Fin.val_zero, Nat.cast_zero, zero_sub, show ((15 : Fin 16).1 : ℤ) - 8 = 7 by norm_num]
        using hcore
    -- Partition vertices `Icc (-N-9) (N+9)` into `[-N-9, -9]`, `[-8, 7]`, `[8, N+9]`.
    have hv_union : Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 9) =
        (Finset.Icc (-(N : ℤ) - 9) (-9) ∪ Finset.Icc (-8 : ℤ) 7) ∪
          Finset.Icc (8 : ℤ) ((N : ℤ) + 9) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hvd1 : Disjoint (Finset.Icc (-(N : ℤ) - 9) (-9)) (Finset.Icc (-8 : ℤ) 7) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hvd2 : Disjoint (Finset.Icc (-(N : ℤ) - 9) (-9) ∪ Finset.Icc (-8 : ℤ) 7)
        (Finset.Icc (8 : ℤ) ((N : ℤ) + 9)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc] at hx1 hx2; omega
    rw [hv_union, Finset.sum_union hvd2, Finset.sum_union hvd1, mul_add, mul_add]
    have hl_nn : 0 ≤ ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) (-9), (c n) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hr_nn : 0 ≤ ∑ m ∈ Finset.Icc (8 : ℤ) ((N : ℤ) + 9), (c m) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- Pass `N → ∞` using `HasSum.tendsto_sum_nat` on symmetric boxes!
  have hU_nonneg : 0 ≤ (U : ℝ) := le_trans (by linarith [hnonneg 7]) htailU
  have hbox_le_tsum : ∀ N : ℕ,
      (∑ n ∈ Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 8), (2 * (b n : ℝ)) * c n * c (n + 1)) ≤
      (U : ℝ) * ∑' n : ℤ, (c n) ^ 2 := fun N =>
    (hbox N).trans (mul_le_mul_of_nonneg_left
      (hc.sum_le_tsum _ (fun _ _ => sq_nonneg _)) hU_nonneg)
  -- The sequence of boxes `Icc (-N-9) (N+8)` is cofinal in `Finset ℤ`.
  have h_tendsto : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 8), (2 * (b n : ℝ)) * c n * c (n + 1))
      Filter.atTop (nhds (∑' n : ℤ, (2 * (b n : ℝ)) * c n * c (n + 1))) := by
    have hhas : HasSum (fun n : ℤ => (2 * (b n : ℝ)) * c n * c (n + 1))
        (∑' n : ℤ, (2 * (b n : ℝ)) * c n * c (n + 1)) := hcsumm.hasSum
    refine hhas.comp ?_
    change Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ) - 9) ((N : ℤ) + 8))
      Filter.atTop Filter.atTop
    rw [Filter.tendsto_atTop]
    intro s
    rw [Filter.eventually_atTop]
    refine ⟨s.sup (fun z : ℤ => z.natAbs), fun N hN => ?_⟩
    intro z hz
    have hle : z.natAbs ≤ N := le_trans (Finset.le_sup (f := fun z : ℤ => z.natAbs) hz) hN
    simp only [Finset.mem_Icc]
    omega
  exact le_of_tendsto h_tendsto (Filter.Eventually.of_forall hbox_le_tsum)

/-! ### Certified Upper and Lower Bounds for `C_ell` and `C_alp` -/

/-- Quadratic form bound for `jacobiQuadEll` at `U_ell = 2.202530789 < 2.20253079`. -/
theorem abs_jacobiQuadEll_le_cert {a : ℤ → ℝ} (ha : Summable (fun n : ℤ => (a n) ^ 2)) :
    |jacobiQuadEll a| ≤ (UEllQ : ℝ) * ∑' n : ℤ, (a n) ^ 2 := by
  have h := jacobi_upper_bound_general bEllQ UEllQ 2 (by norm_num)
    bEllQ_symm bEllQ_nonneg bEllQ_le_two (fun n hn => bEllQ_tail_le hn)
    (by norm_num [bEllQ, UEllQ]) choleskyPivots_ell_pos ha
  have heq : jacobiQuadEll a = ∑' n : ℤ, (2 * (bEllQ n : ℝ)) * a n * a (n + 1) := by
    dsimp only [jacobiQuadEll]; congr 1; ext n; rw [jacobiWeightEll_eq]
  rw [heq]; exact h.2

/-- Quadratic form bound for `jacobiQuadAlp` at `U_alp = 0.721084789 < 0.72108479`. -/
theorem abs_jacobiQuadAlp_le_cert {a : ℤ → ℝ} (ha : Summable (fun n : ℤ => (a n) ^ 2)) :
    |jacobiQuadAlp a| ≤ (UAlpQ : ℝ) * ∑' n : ℤ, (a n) ^ 2 := by
  have h := jacobi_upper_bound_general bAlpQ UAlpQ 1 (by norm_num)
    bAlpQ_symm bAlpQ_nonneg bAlpQ_le_one (fun n hn => bAlpQ_tail_le hn)
    (by norm_num [bAlpQ, UAlpQ]) choleskyPivots_alp_pos ha
  have heq : jacobiQuadAlp a = ∑' n : ℤ, (2 * (bAlpQ n : ℝ)) * a n * a (n + 1) := by
    dsimp only [jacobiQuadAlp]; congr 1; ext n; rw [jacobiWeightAlp_eq]
  rw [heq]; exact h.2

/-- **Theorem 4, Eq. `(6.2)` (`C_ell` Certification)**:
`2.20253078 < C_ell < 2.20253079` (and hence `C_ell < 2.202531`). -/
theorem C_ell_certified :
    (220253078 / 100000000 : ℝ) < C_ell ∧ C_ell < (220253079 / 100000000 : ℝ) := by
  set S := {r : ℝ | ∃ a : ℤ → ℝ, IsUnitL2Seq a ∧ r = jacobiQuadEll a}
  have hbdd : BddAbove S := by
    refine ⟨(UEllQ : ℝ), ?_⟩
    rintro r ⟨a, ⟨hs, h1⟩, rfl⟩
    have h := (abs_le.mp (abs_jacobiQuadEll_le_cert hs)).2
    rw [h1, mul_one] at h; exact h
  -- Lower bound from `vEllWitness` normalized to unit `ℓ²` norm.
  let normSqQ : ℚ := ∑ n ∈ Finset.Icc (-4 : ℤ) 3, ((vEllWitness n : ℚ)) ^ 2
  have hnormSq_pos : (0 : ℝ) < (normSqQ : ℝ) := Rat.cast_pos.mpr vEllWitness_normSq_pos
  let a0 : ℤ → ℝ := fun n => (vEllWitness n : ℝ) / Real.sqrt (normSqQ : ℝ)
  have ha0_supp : ∀ n : ℤ, n ∉ Finset.Icc (-4 : ℤ) 3 → a0 n = 0 := by
    intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have hv0 : vEllWitness n = 0 := by
      rcases hn with h | h <;> (unfold vEllWitness; split <;> omega)
    simp [a0, hv0]
  have ha0_unit : IsUnitL2Seq a0 := by
    have hsumm : Summable (fun n : ℤ => (a0 n) ^ 2) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-4 : ℤ) 3) fun n hn => by simp [ha0_supp n hn]
    refine ⟨hsumm, ?_⟩
    rw [tsum_eq_sum (s := Finset.Icc (-4 : ℤ) 3) fun n hn => by simp [ha0_supp n hn]]
    have hsum_eq : (∑ n ∈ Finset.Icc (-4 : ℤ) 3, (a0 n) ^ 2) =
        (∑ n ∈ Finset.Icc (-4 : ℤ) 3, ((vEllWitness n : ℝ)) ^ 2) / (normSqQ : ℝ) := by
      simp_rw [a0, div_pow, Real.sq_sqrt hnormSq_pos.le, ← Finset.sum_div]
    rw [hsum_eq]
    have hcast : (∑ n ∈ Finset.Icc (-4 : ℤ) 3, ((vEllWitness n : ℝ)) ^ 2) = (normSqQ : ℝ) := by
      dsimp only [normSqQ]; push_cast; rfl
    rw [hcast, div_self hnormSq_pos.ne']
  have ha0_val : jacobiQuadEll a0 =
      ((∑ n ∈ Finset.Icc (-4 : ℤ) 2, (2 * bEllQ n) * (vEllWitness n : ℚ) * (vEllWitness (n + 1) : ℚ) : ℚ) : ℝ) /
        (normSqQ : ℝ) := by
    dsimp only [jacobiQuadEll]
    rw [tsum_eq_sum (s := Finset.Icc (-4 : ℤ) 2) fun n hn => ?_]
    · simp_rw [jacobiWeightEll_eq, a0]
      have hterm : ∀ n ∈ Finset.Icc (-4 : ℤ) 2,
          2 * (bEllQ n : ℝ) * ((vEllWitness n : ℝ) / Real.sqrt (normSqQ : ℝ)) *
            ((vEllWitness (n + 1) : ℝ) / Real.sqrt (normSqQ : ℝ)) =
          (2 * (bEllQ n : ℝ) * (vEllWitness n : ℝ) * (vEllWitness (n + 1) : ℝ)) / (normSqQ : ℝ) := by
        intro n _
        have hsq : Real.sqrt (normSqQ : ℝ) ^ 2 = (normSqQ : ℝ) := Real.sq_sqrt hnormSq_pos.le
        field_simp [hnormSq_pos.ne', (Real.sqrt_pos.mpr hnormSq_pos).ne']
        rw [hsq]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      push_cast; rfl
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · have : a0 n = 0 := ha0_supp n (by simp only [Finset.mem_Icc]; omega)
        simp [this]
      · have : a0 (n + 1) = 0 := ha0_supp (n + 1) (by simp only [Finset.mem_Icc]; omega)
        simp [this]
  have hgt : (220253078 / 100000000 : ℝ) < jacobiQuadEll a0 := by
    rw [ha0_val, lt_div_iff₀ hnormSq_pos]
    have hr := Rat.cast_lt (K := ℝ).mpr vEllWitness_rq_gt
    simpa [normSqQ] using hr
  have hne : S.Nonempty := ⟨jacobiQuadEll a0, a0, ha0_unit, rfl⟩
  constructor
  · exact hgt.trans_le (le_csSup hbdd ⟨a0, ha0_unit, rfl⟩)
  · have hle : C_ell ≤ (UEllQ : ℝ) := csSup_le hne fun r hr => by
      rcases hr with ⟨a, ⟨hs, h1⟩, rfl⟩
      have h := (abs_le.mp (abs_jacobiQuadEll_le_cert hs)).2
      rw [h1, mul_one] at h; exact h
    have hlt : (UEllQ : ℝ) < (220253079 / 100000000 : ℝ) := by norm_num [UEllQ]
    exact hle.trans_lt hlt

/-- **Theorem 4, Eq. `(6.2)` (`C_alp` Certification)**:
`0.72108478 < C_alp < 0.72108479` (and hence `C_alp < 0.721085`). -/
theorem C_alp_certified :
    (72108478 / 100000000 : ℝ) < C_alp ∧ C_alp < (72108479 / 100000000 : ℝ) := by
  set S := {r : ℝ | ∃ a : ℤ → ℝ, IsUnitL2Seq a ∧ r = jacobiQuadAlp a}
  have hbdd : BddAbove S := by
    refine ⟨(UAlpQ : ℝ), ?_⟩
    rintro r ⟨a, ⟨hs, h1⟩, rfl⟩
    have h := (abs_le.mp (abs_jacobiQuadAlp_le_cert hs)).2
    rw [h1, mul_one] at h; exact h
  let normSqQ : ℚ := ∑ n ∈ Finset.Icc (0 : ℤ) 7, ((vAlpWitness n : ℚ)) ^ 2
  have hnormSq_pos : (0 : ℝ) < (normSqQ : ℝ) := Rat.cast_pos.mpr vAlpWitness_normSq_pos
  let a0 : ℤ → ℝ := fun n => (vAlpWitness n : ℝ) / Real.sqrt (normSqQ : ℝ)
  have ha0_supp : ∀ n : ℤ, n ∉ Finset.Icc (0 : ℤ) 7 → a0 n = 0 := by
    intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have hv0 : vAlpWitness n = 0 := by
      rcases hn with h | h <;> (unfold vAlpWitness; split <;> omega)
    simp [a0, hv0]
  have ha0_unit : IsUnitL2Seq a0 := by
    have hsumm : Summable (fun n : ℤ => (a0 n) ^ 2) :=
      summable_of_ne_finset_zero (s := Finset.Icc (0 : ℤ) 7) fun n hn => by simp [ha0_supp n hn]
    refine ⟨hsumm, ?_⟩
    rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) 7) fun n hn => by simp [ha0_supp n hn]]
    have hsum_eq : (∑ n ∈ Finset.Icc (0 : ℤ) 7, (a0 n) ^ 2) =
        (∑ n ∈ Finset.Icc (0 : ℤ) 7, ((vAlpWitness n : ℝ)) ^ 2) / (normSqQ : ℝ) := by
      simp_rw [a0, div_pow, Real.sq_sqrt hnormSq_pos.le, ← Finset.sum_div]
    rw [hsum_eq]
    have hcast : (∑ n ∈ Finset.Icc (0 : ℤ) 7, ((vAlpWitness n : ℝ)) ^ 2) = (normSqQ : ℝ) := by
      dsimp only [normSqQ]; push_cast; rfl
    rw [hcast, div_self hnormSq_pos.ne']
  have ha0_val : jacobiQuadAlp a0 =
      ((∑ n ∈ Finset.Icc (0 : ℤ) 6, (2 * bAlpQ n) * (vAlpWitness n : ℚ) * (vAlpWitness (n + 1) : ℚ) : ℚ) : ℝ) /
        (normSqQ : ℝ) := by
    dsimp only [jacobiQuadAlp]
    rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) 6) fun n hn => ?_]
    · simp_rw [jacobiWeightAlp_eq, a0]
      have hterm : ∀ n ∈ Finset.Icc (0 : ℤ) 6,
          2 * (bAlpQ n : ℝ) * ((vAlpWitness n : ℝ) / Real.sqrt (normSqQ : ℝ)) *
            ((vAlpWitness (n + 1) : ℝ) / Real.sqrt (normSqQ : ℝ)) =
          (2 * (bAlpQ n : ℝ) * (vAlpWitness n : ℝ) * (vAlpWitness (n + 1) : ℝ)) / (normSqQ : ℝ) := by
        intro n _
        have hsq : Real.sqrt (normSqQ : ℝ) ^ 2 = (normSqQ : ℝ) := Real.sq_sqrt hnormSq_pos.le
        field_simp [hnormSq_pos.ne', (Real.sqrt_pos.mpr hnormSq_pos).ne']
        rw [hsq]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      push_cast; rfl
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
      rcases hn with h | h
      · have : a0 n = 0 := ha0_supp n (by simp only [Finset.mem_Icc]; omega)
        simp [this]
      · have : a0 (n + 1) = 0 := ha0_supp (n + 1) (by simp only [Finset.mem_Icc]; omega)
        simp [this]
  have hgt : (72108478 / 100000000 : ℝ) < jacobiQuadAlp a0 := by
    rw [ha0_val, lt_div_iff₀ hnormSq_pos]
    have hr := Rat.cast_lt (K := ℝ).mpr vAlpWitness_rq_gt
    simpa [normSqQ] using hr
  have hne : S.Nonempty := ⟨jacobiQuadAlp a0, a0, ha0_unit, rfl⟩
  constructor
  · exact hgt.trans_le (le_csSup hbdd ⟨a0, ha0_unit, rfl⟩)
  · have hle : C_alp ≤ (UAlpQ : ℝ) := csSup_le hne fun r hr => by
      rcases hr with ⟨a, ⟨hs, h1⟩, rfl⟩
      have h := (abs_le.mp (abs_jacobiQuadAlp_le_cert hs)).2
      rw [h1, mul_one] at h; exact h
    have hlt : (UAlpQ : ℝ) < (72108479 / 100000000 : ℝ) := by norm_num [UAlpQ]
    exact hle.trans_lt hlt

/-- Quadratic form bound directly in terms of `C_ell` for any `a ∈ ℓ²(ℤ)`. -/
theorem abs_jacobiQuadEll_le_C_ell {a : ℤ → ℝ} (ha : Summable (fun n : ℤ => (a n) ^ 2)) :
    |jacobiQuadEll a| ≤ C_ell * ∑' n : ℤ, (a n) ^ 2 := by
  by_cases h0 : (∑' n : ℤ, (a n) ^ 2) = 0
  · have ha0 : ∀ n : ℤ, a n = 0 := fun n => by
      have hle := ha.le_tsum n (fun k _ => sq_nonneg (a k))
      rw [h0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [jacobiQuadEll, ha0]
  have hpos : 0 < ∑' n : ℤ, (a n) ^ 2 :=
    lt_of_le_of_ne (tsum_nonneg fun n => sq_nonneg _) (Ne.symm h0)
  let S := {r : ℝ | ∃ b : ℤ → ℝ, IsUnitL2Seq b ∧ r = jacobiQuadEll b}
  have hbdd : BddAbove S := ⟨(UEllQ : ℝ), by
    rintro r ⟨b, ⟨hs, h1⟩, rfl⟩
    have h := (abs_le.mp (abs_jacobiQuadEll_le_cert hs)).2
    rw [h1, mul_one] at h; exact h⟩
  have hunit : ∀ sgn : ℤ → ℝ, (∀ n, (sgn n) ^ 2 = 1) →
      IsUnitL2Seq (fun n => sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)) := by
    intro sgn hsgn
    unfold IsUnitL2Seq
    have hsq : ∀ n : ℤ, (sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)) ^ 2 =
        (a n) ^ 2 / (∑' m : ℤ, (a m) ^ 2) := fun n => by
      rw [div_pow, mul_pow, hsgn n, one_mul, Real.sq_sqrt hpos.le]
    simp_rw [hsq]
    exact ⟨ha.div_const _, by rw [tsum_div_const, div_self hpos.ne']⟩
  rw [abs_le]
  constructor
  · let sgn : ℤ → ℝ := fun n => if Even n then 1 else -1
    have hsgn : ∀ n : ℤ, (sgn n) ^ 2 = 1 := fun n => by dsimp only [sgn]; split_ifs <;> norm_num
    let b : ℤ → ℝ := fun n => sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)
    have hle : jacobiQuadEll b ≤ C_ell := le_csSup hbdd ⟨b, hunit sgn hsgn, rfl⟩
    have hval : jacobiQuadEll b = -(jacobiQuadEll a) / (∑' m : ℤ, (a m) ^ 2) := by
      dsimp only [jacobiQuadEll, b]
      rw [← tsum_neg, ← tsum_div_const]
      congr 1; ext n
      have hprod : sgn n * sgn (n + 1) = -1 := by
        dsimp only [sgn]
        by_cases he : Even n
        · have ho : ¬Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
          simp [he, ho]
        · have he1 : Even (n + 1) := by rwa [Int.even_add_one]
          simp [he, he1]
      have hsq := Real.mul_self_sqrt hpos.le
      calc jacobiWeightEll n * (sgn n * a n / Real.sqrt (∑' m, (a m) ^ 2)) *
            (sgn (n + 1) * a (n + 1) / Real.sqrt (∑' m, (a m) ^ 2))
          = (sgn n * sgn (n + 1)) * (jacobiWeightEll n * a n * a (n + 1)) /
              (Real.sqrt (∑' m, (a m) ^ 2) * Real.sqrt (∑' m, (a m) ^ 2)) := by ring
        _ = -(jacobiWeightEll n * a n * a (n + 1)) / (∑' m, (a m) ^ 2) := by
              rw [hprod, hsq]; ring
    rw [hval, div_le_iff₀ hpos] at hle; linarith
  · let b : ℤ → ℝ := fun n => (1 : ℝ) * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)
    have hle : jacobiQuadEll b ≤ C_ell := le_csSup hbdd ⟨b, hunit (fun _ => 1) (fun _ => one_pow 2), rfl⟩
    have hval : jacobiQuadEll b = jacobiQuadEll a / (∑' m : ℤ, (a m) ^ 2) := by
      dsimp only [jacobiQuadEll, b]
      rw [← tsum_div_const]
      congr 1; ext n
      have hsq := Real.mul_self_sqrt hpos.le
      calc jacobiWeightEll n * (1 * a n / Real.sqrt (∑' m, (a m) ^ 2)) *
            (1 * a (n + 1) / Real.sqrt (∑' m, (a m) ^ 2))
          = jacobiWeightEll n * a n * a (n + 1) /
              (Real.sqrt (∑' m, (a m) ^ 2) * Real.sqrt (∑' m, (a m) ^ 2)) := by ring
        _ = jacobiWeightEll n * a n * a (n + 1) / (∑' m, (a m) ^ 2) := by rw [hsq]
    rw [hval, div_le_iff₀ hpos] at hle; exact hle

/-- Quadratic form bound directly in terms of `C_alp` for any `a ∈ ℓ²(ℤ)`. -/
theorem abs_jacobiQuadAlp_le_C_alp {a : ℤ → ℝ} (ha : Summable (fun n : ℤ => (a n) ^ 2)) :
    |jacobiQuadAlp a| ≤ C_alp * ∑' n : ℤ, (a n) ^ 2 := by
  by_cases h0 : (∑' n : ℤ, (a n) ^ 2) = 0
  · have ha0 : ∀ n : ℤ, a n = 0 := fun n => by
      have hle := ha.le_tsum n (fun k _ => sq_nonneg (a k))
      rw [h0] at hle
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp [jacobiQuadAlp, ha0]
  have hpos : 0 < ∑' n : ℤ, (a n) ^ 2 :=
    lt_of_le_of_ne (tsum_nonneg fun n => sq_nonneg _) (Ne.symm h0)
  let S := {r : ℝ | ∃ b : ℤ → ℝ, IsUnitL2Seq b ∧ r = jacobiQuadAlp b}
  have hbdd : BddAbove S := ⟨(UAlpQ : ℝ), by
    rintro r ⟨b, ⟨hs, h1⟩, rfl⟩
    have h := (abs_le.mp (abs_jacobiQuadAlp_le_cert hs)).2
    rw [h1, mul_one] at h; exact h⟩
  have hunit : ∀ sgn : ℤ → ℝ, (∀ n, (sgn n) ^ 2 = 1) →
      IsUnitL2Seq (fun n => sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)) := by
    intro sgn hsgn
    unfold IsUnitL2Seq
    have hsq : ∀ n : ℤ, (sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)) ^ 2 =
        (a n) ^ 2 / (∑' m : ℤ, (a m) ^ 2) := fun n => by
      rw [div_pow, mul_pow, hsgn n, one_mul, Real.sq_sqrt hpos.le]
    simp_rw [hsq]
    exact ⟨ha.div_const _, by rw [tsum_div_const, div_self hpos.ne']⟩
  rw [abs_le]
  constructor
  · let sgn : ℤ → ℝ := fun n => if Even n then 1 else -1
    have hsgn : ∀ n : ℤ, (sgn n) ^ 2 = 1 := fun n => by dsimp only [sgn]; split_ifs <;> norm_num
    let b : ℤ → ℝ := fun n => sgn n * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)
    have hle : jacobiQuadAlp b ≤ C_alp := le_csSup hbdd ⟨b, hunit sgn hsgn, rfl⟩
    have hval : jacobiQuadAlp b = -(jacobiQuadAlp a) / (∑' m : ℤ, (a m) ^ 2) := by
      dsimp only [jacobiQuadAlp, b]
      rw [← tsum_neg, ← tsum_div_const]
      congr 1; ext n
      have hprod : sgn n * sgn (n + 1) = -1 := by
        dsimp only [sgn]
        by_cases he : Even n
        · have ho : ¬Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr he
          simp [he, ho]
        · have he1 : Even (n + 1) := by rwa [Int.even_add_one]
          simp [he, he1]
      have hsq := Real.mul_self_sqrt hpos.le
      calc jacobiWeightAlp n * (sgn n * a n / Real.sqrt (∑' m, (a m) ^ 2)) *
            (sgn (n + 1) * a (n + 1) / Real.sqrt (∑' m, (a m) ^ 2))
          = (sgn n * sgn (n + 1)) * (jacobiWeightAlp n * a n * a (n + 1)) /
              (Real.sqrt (∑' m, (a m) ^ 2) * Real.sqrt (∑' m, (a m) ^ 2)) := by ring
        _ = -(jacobiWeightAlp n * a n * a (n + 1)) / (∑' m, (a m) ^ 2) := by
              rw [hprod, hsq]; ring
    rw [hval, div_le_iff₀ hpos] at hle; linarith
  · let b : ℤ → ℝ := fun n => (1 : ℝ) * a n / Real.sqrt (∑' m : ℤ, (a m) ^ 2)
    have hle : jacobiQuadAlp b ≤ C_alp := le_csSup hbdd ⟨b, hunit (fun _ => 1) (fun _ => one_pow 2), rfl⟩
    have hval : jacobiQuadAlp b = jacobiQuadAlp a / (∑' m : ℤ, (a m) ^ 2) := by
      dsimp only [jacobiQuadAlp, b]
      rw [← tsum_div_const]
      congr 1; ext n
      have hsq := Real.mul_self_sqrt hpos.le
      calc jacobiWeightAlp n * (1 * a n / Real.sqrt (∑' m, (a m) ^ 2)) *
            (1 * a (n + 1) / Real.sqrt (∑' m, (a m) ^ 2))
          = jacobiWeightAlp n * a n * a (n + 1) /
              (Real.sqrt (∑' m, (a m) ^ 2) * Real.sqrt (∑' m, (a m) ^ 2)) := by ring
        _ = jacobiWeightAlp n * a n * a (n + 1) / (∑' m, (a m) ^ 2) := by rw [hsq]
    rw [hval, div_le_iff₀ hpos] at hle; exact hle

end
end MagnonLaws.Theorem4Jacobi
