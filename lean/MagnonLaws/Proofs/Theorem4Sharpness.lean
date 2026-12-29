-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import MagnonLaws.Proofs.Theorem4Suhl

/-!
# Existence Proof of Sharpness for Theorem 4, Part 2 (`thm:suhl`, Eq. `(6.3)`)

Proves unconditional sharpness of the constant `1` in the ellipticity-free no-RWA subharmonic
parallel-pumping threshold `‖h_p‖_∞ > α_min ω_p / γ₀`:
for EVERY `γ₀ > 0` and EVERY `ε > 0`, there exist `0 < ω_y < ω_x`, `0 < α`,
`ω_p = 2 √(ω_x ω_y)`, `0 < h_p` with `γ₀ h_p / (α ω_p) < 1 + ε`, and an **EXACT smooth
nontrivial `T_p`-antiperiodic (`m(t + 2π/ω_p) = -m(t)`) solution `m : ℝ → Fin 2 → ℝ`** of the
damped linearized LLG equation
`(J + α I) m'(t) + (diag(ω_x, ω_y) + γ₀ h_p cos(ω_p t) I) m(t) = 0`.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws.Theorem4Sharpness

open MeasureTheory Set Filter Topology Matrix

/-! ### Section 1: Global `2×2` Matrix Picard Series on `M2 := Fin 2 → Fin 2 → ℝ` -/

/-- `2×2` real matrices with the canonical `Pi` supremum norm (`‖A‖ = max_{i,j} |A i j|`),
avoiding any `TopologicalSpace` mismatch between `Matrix` and `NormedAddCommGroup`. -/
private abbrev M2 := Fin 2 → Fin 2 → ℝ

private def mMul (A B : M2) : M2 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j
private def mOne : M2 := fun i j => if i = j then 1 else 0
private def mDet (A : M2) : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0
private def mMulVec (A : M2) (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => A i 0 * v 0 + A i 1 * v 1

private lemma mMul_assoc (A B C : M2) : mMul (mMul A B) C = mMul A (mMul B C) := by
  ext i j; dsimp only [mMul]; ring

private lemma mMul_one (A : M2) : mMul A mOne = A := by
  ext i j; fin_cases j <;> simp [mMul, mOne]

private lemma one_mMul (A : M2) : mMul mOne A = A := by
  ext i j; fin_cases i <;> simp [mMul, mOne]

private lemma mMul_add (A B C : M2) : mMul A (B + C) = mMul A B + mMul A C := by
  ext i j; simp [mMul]; ring

private lemma add_mMul (A B C : M2) : mMul (A + B) C = mMul A C + mMul B C := by
  ext i j; simp [mMul]; ring

private lemma mMul_sub (A B C : M2) : mMul A (B - C) = mMul A B - mMul A C := by
  ext i j; simp [mMul]; ring

private lemma mMul_smul (A : M2) (r : ℝ) (B : M2) : mMul A (r • B) = r • mMul A B := by
  ext i j; simp [mMul]; ring

private lemma smul_mMul (r : ℝ) (A B : M2) : mMul (r • A) B = r • mMul A B := by
  ext i j; simp [mMul]; ring

private lemma mMul_sum {ι : Type*} (A : M2) (s : Finset ι) (f : ι → M2) :
    mMul A (∑ k ∈ s, f k) = ∑ k ∈ s, mMul A (f k) := by
  ext i j; simp [mMul, Finset.mul_sum, Finset.sum_add_distrib]

private lemma mMul_continuous {X : Type*} [TopologicalSpace X] {A B : X → M2}
    (hA : Continuous A) (hB : Continuous B) : Continuous (fun x => mMul (A x) (B x)) := by
  rw [continuous_pi_iff]; intro i
  rw [continuous_pi_iff]; intro j
  have hA0 : Continuous (fun x => A x i 0) := (continuous_apply 0).comp ((continuous_apply i).comp hA)
  have hA1 : Continuous (fun x => A x i 1) := (continuous_apply 1).comp ((continuous_apply i).comp hA)
  have hB0 : Continuous (fun x => B x 0 j) := (continuous_apply j).comp ((continuous_apply 0).comp hB)
  have hB1 : Continuous (fun x => B x 1 j) := (continuous_apply j).comp ((continuous_apply 1).comp hB)
  exact (hA0.mul hB0).add (hA1.mul hB1)

private lemma hasDerivAt_pi_iff {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s => f s i) (f' i) t := by
  constructor
  · intro h i
    exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  · intro h
    rw [hasDerivAt_iff_hasFDerivAt]
    have h1 : ∀ i, HasFDerivAt (fun s => f s i) ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) f')) t := fun i => by
      convert (hasDerivAt_iff_hasFDerivAt.mp (h i)) using 1
      ext; simp
    exact hasFDerivAt_pi.mpr h1

private lemma mMul_hasDerivAt {A B : ℝ → M2} {A' B' : M2} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => mMul (A s) (B s)) (mMul A' (B t) + mMul (A t) B') t := by
  rw [hasDerivAt_pi_iff]; intro i
  rw [hasDerivAt_pi_iff]; intro j
  have hA0 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp hA) i)) 0
  have hA1 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp hA) i)) 1
  have hB0 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp hB) 0)) j
  have hB1 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp hB) 1)) j
  convert (hA0.mul hB0).add (hA1.mul hB1) using 1
  · ext s; rfl
  · simp [mMul]; ring

private lemma norm_mMul_le_two (A B : M2) : ‖mMul A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  simp only [mMul, Real.norm_eq_abs]
  have ha0 : |A i 0| ≤ ‖A‖ := (norm_le_pi_norm (A i) 0).trans (norm_le_pi_norm A i)
  have ha1 : |A i 1| ≤ ‖A‖ := (norm_le_pi_norm (A i) 1).trans (norm_le_pi_norm A i)
  have hb0 : |B 0 j| ≤ ‖B‖ := (norm_le_pi_norm (B 0) j).trans (norm_le_pi_norm B 0)
  have hb1 : |B 1 j| ≤ ‖B‖ := (norm_le_pi_norm (B 1) j).trans (norm_le_pi_norm B 1)
  have h1 : |A i 0 * B 0 j| ≤ ‖A‖ * ‖B‖ := by rw [abs_mul]; exact mul_le_mul ha0 hb0 (abs_nonneg _) (norm_nonneg _)
  have h2 : |A i 1 * B 1 j| ≤ ‖A‖ * ‖B‖ := by rw [abs_mul]; exact mul_le_mul ha1 hb1 (abs_nonneg _) (norm_nonneg _)
  calc |A i 0 * B 0 j + A i 1 * B 1 j|
      ≤ |A i 0 * B 0 j| + |A i 1 * B 1 j| := abs_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add h1 h2
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private lemma norm_mOne : ‖mOne‖ = 1 := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro j
    fin_cases i <;> fin_cases j <;> simp [mOne]
  · calc (1 : ℝ) = ‖mOne 0 0‖ := by simp [mOne]
      _ ≤ ‖mOne 0‖ := norm_le_pi_norm _ 0
      _ ≤ ‖mOne‖ := norm_le_pi_norm _ 0

private lemma intervalIntegral_sum_M2 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → M2} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have hsub : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      clear ih h1 hi hf
      induction s using Finset.induction_on with
      | empty => simp [intervalIntegrable_const]
      | insert j s hj ihs =>
        simp_rw [Finset.sum_insert hj]
        exact (hsub j (Finset.mem_insert_self j s)).add
          (ihs (fun k hk => hsub k (Finset.mem_insert_of_mem hk)))
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

/-- Picard iterates `P 0 t = mOne`, `P (k+1) t = ∫ s in 0..t, mMul (G s) (P k s)`. -/
private def picardTerm (G : ℝ → M2) : ℕ → ℝ → M2
  | 0, _ => mOne
  | k + 1, t => ∫ s in (0 : ℝ)..t, mMul (G s) (picardTerm G k s)

private lemma picardTerm_continuous {G : ℝ → M2} (hG : Continuous G) :
    ∀ k : ℕ, Continuous (picardTerm G k)
  | 0 => continuous_const
  | k + 1 => by
    have hcont : Continuous (fun s => mMul (G s) (picardTerm G k s)) :=
      mMul_continuous hG (picardTerm_continuous hG k)
    exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0

private lemma norm_picardTerm_le {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) :
    ∀ (k : ℕ) (t : ℝ), ‖picardTerm G k t‖ ≤ (2 * M * |t|) ^ k / (k.factorial : ℝ)
  | 0, t => by simp [picardTerm, norm_mOne]
  | k + 1, t => by
    have ih := norm_picardTerm_le hG hM hbdd k
    dsimp only [picardTerm]
    set C := (2 * M) ^ (k + 1) / (k.factorial : ℝ)
    have hC : 0 ≤ C := by positivity
    by_cases ht : 0 ≤ t
    · have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖mMul (G s) (picardTerm G k s)‖ ≤ C * s ^ k := fun s hs => by
        calc ‖mMul (G s) (picardTerm G k s)‖
            ≤ 2 * ‖G s‖ * ‖picardTerm G k s‖ := norm_mMul_le_two _ _
          _ ≤ 2 * M * ((2 * M * |s|) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbdd s) (by norm_num)) (ih s) (norm_nonneg _) (by positivity)
          _ = C * s ^ k := by rw [abs_of_pos hs.1, mul_pow]; dsimp only [C]; ring
      have hint_f : IntervalIntegrable (fun s => C * s ^ k) volume 0 t :=
        (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 t
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ hbd) hint_f
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero] at hnorm
      calc ‖∫ s in (0 : ℝ)..t, mMul (G s) (picardTerm G k s)‖
          ≤ C * (t ^ (k + 1) / (k + 1 : ℝ)) := hnorm
        _ = (2 * M * |t|) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) := by
            rw [abs_of_nonneg ht, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
            dsimp only [C]
            field_simp [(Nat.factorial_pos k).ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
    · push Not at ht
      rw [intervalIntegral.integral_symm, norm_neg]
      have hbd : ∀ s ∈ Set.Ioc t (0 : ℝ), ‖mMul (G s) (picardTerm G k s)‖ ≤ C * (-s) ^ k := fun s hs => by
        calc ‖mMul (G s) (picardTerm G k s)‖
            ≤ 2 * ‖G s‖ * ‖picardTerm G k s‖ := norm_mMul_le_two _ _
          _ ≤ 2 * M * ((2 * M * |s|) ^ k / (k.factorial : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hbdd s) (by norm_num)) (ih s) (norm_nonneg _) (by positivity)
          _ = C * (-s) ^ k := by rw [abs_of_nonpos hs.2, mul_pow]; dsimp only [C]; ring
      have hint_f : IntervalIntegrable (fun s => C * (-s) ^ k) volume t 0 :=
        (continuous_const.mul ((continuous_neg).pow k)).intervalIntegrable t 0
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.le (ae_of_all _ hbd) hint_f
      rw [intervalIntegral.integral_const_mul] at hnorm
      have hsub := intervalIntegral.integral_comp_neg (fun s : ℝ => s ^ k) (a := t) (b := 0)
      simp only [neg_zero] at hsub
      rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero] at hnorm
      calc ‖∫ s in t..(0 : ℝ), mMul (G s) (picardTerm G k s)‖
          ≤ C * ((-t) ^ (k + 1) / (k + 1 : ℝ)) := hnorm
        _ = (2 * M * |t|) ^ (k + 1) / (((k + 1).factorial : ℕ) : ℝ) := by
            rw [abs_of_neg ht, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
            dsimp only [C]
            field_simp [(Nat.factorial_pos k).ne', (by positivity : (k : ℝ) + 1 ≠ 0)]

/-- Fundamental Picard solution `Y(t) = ∑'_{k=0}^∞ picardTerm G k t`. -/
private def picardSol (G : ℝ → M2) (t : ℝ) : M2 :=
  ∑' k : ℕ, picardTerm G k t

private lemma picardSol_zero (G : ℝ → M2) : picardSol G 0 = mOne := by
  dsimp only [picardSol]
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk; cases k with
    | zero => exact absurd rfl hk
    | succ m => simp [picardTerm]

private lemma picardSol_summable {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) (t : ℝ) :
    Summable (fun k : ℕ => picardTerm G k t) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (2 * M * |t|))
    (fun k => norm_picardTerm_le hG hM hbdd k t)

private lemma picardSol_continuous {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) :
    Continuous (picardSol G) := by
  rw [continuous_iff_continuousAt]
  intro t0
  set R : ℝ := |t0| + 1
  have hcont_Icc : ContinuousOn (picardSol G) (Set.Icc (-R) R) := by
    refine continuousOn_tsum (u := fun k => (2 * M * R) ^ k / (k.factorial : ℝ))
      (fun k => (picardTerm_continuous hG k).continuousOn)
      (Real.summable_pow_div_factorial (2 * M * R)) fun k t ht => ?_
    have htR : |t| ≤ R := abs_le.mpr ht
    calc ‖picardTerm G k t‖
        ≤ (2 * M * |t|) ^ k / (k.factorial : ℝ) := norm_picardTerm_le hG hM hbdd k t
      _ ≤ (2 * M * R) ^ k / (k.factorial : ℝ) := by gcongr
  exact hcont_Icc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t0]) (by linarith [le_abs_self t0]))

private lemma picardSol_integral_eq {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) (t : ℝ) :
    picardSol G t = mOne + ∫ s in (0 : ℝ)..t, mMul (G s) (picardSol G s) := by
  have hYcont : Continuous (picardSol G) := picardSol_continuous hG hM hbdd
  have hsum : HasSum (fun k => picardTerm G k t) (picardSol G t) :=
    (picardSol_summable hG hM hbdd t).hasSum
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), picardTerm G k t) atTop (𝓝 (picardSol G t)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), picardTerm G k t =
      mOne + ∫ s in (0 : ℝ)..t, mMul (G s) (∑ k ∈ Finset.range N, picardTerm G k s) := by
    intro N
    rw [Finset.sum_range_succ']
    dsimp only [picardTerm]
    rw [add_comm]
    congr 1
    simp_rw [mMul_sum]
    rw [intervalIntegral_sum_M2]
    intro k _
    exact (mMul_continuous hG (picardTerm_continuous hG k)).intervalIntegrable 0 t
  have hR : Tendsto (fun N : ℕ =>
      mOne + ∫ s in (0 : ℝ)..t, mMul (G s) (∑ k ∈ Finset.range N, picardTerm G k s))
      atTop (𝓝 (mOne + ∫ s in (0 : ℝ)..t, mMul (G s) (picardSol G s))) := by
    refine tendsto_const_nhds.add ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    set R : ℝ := 2 * M * |t|
    have htail_tend : Tendsto (fun N : ℕ =>
        (∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ))
        atTop (𝓝 0) := by
      have h1 := (Real.summable_pow_div_factorial R).hasSum.tendsto_sum_nat
      have h2 := (tendsto_const_nhds (x := ∑' k : ℕ, R ^ k / (k.factorial : ℝ))).sub h1
      simpa [sub_self] using h2
    set K : ℝ := 2 * M * |t| + 1
    have hK : 0 < K := by positivity
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / K) (div_pos hε hK)
    refine ⟨N0, fun N hN => ?_⟩
    have hsum_cont : Continuous (fun s => ∑ k ∈ Finset.range N, picardTerm G k s) := by
      clear hN
      induction N with
      | zero => simp [continuous_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact Continuous.add ih (picardTerm_continuous hG m)
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      ((mMul_continuous hG hsum_cont).intervalIntegrable 0 t)
      ((mMul_continuous hG hYcont).intervalIntegrable 0 t)]
    have hsub_bd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
        ‖mMul (G s) (∑ k ∈ Finset.range N, picardTerm G k s) - mMul (G s) (picardSol G s)‖ ≤
        2 * M * ((∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ)) := by
      intro s hs
      have hs_abs : |s| ≤ |t| := by
        rcases le_total 0 t with ht0 | ht0
        · rw [Set.uIoc_of_le ht0] at hs
          rw [abs_of_pos hs.1, abs_of_nonneg ht0]; exact hs.2
        · rw [Set.uIoc_of_ge ht0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
      rw [← mMul_sub]
      calc ‖mMul (G s) ((∑ k ∈ Finset.range N, picardTerm G k s) - picardSol G s)‖
          ≤ 2 * ‖G s‖ * ‖(∑ k ∈ Finset.range N, picardTerm G k s) - picardSol G s‖ := norm_mMul_le_two _ _
        _ ≤ 2 * M * ‖picardSol G s - ∑ k ∈ Finset.range N, picardTerm G k s‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbdd s) (by norm_num)) (norm_nonneg _)
        _ ≤ 2 * M * ((∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ)) := by
            have hdiff_eq : picardSol G s - ∑ k ∈ Finset.range N, picardTerm G k s =
                ∑' k : ℕ, picardTerm G (k + N) s := by
              dsimp only [picardSol]
              have := (picardSol_summable hG hM hbdd s).sum_add_tsum_nat_add N
              exact (eq_sub_of_add_eq' this).symm
            have hR_diff : (∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ) =
                ∑' k : ℕ, R ^ (k + N) / ((k + N).factorial : ℝ) := by
              have := (Real.summable_pow_div_factorial R).sum_add_tsum_nat_add N
              exact (eq_sub_of_add_eq' this).symm
            rw [hdiff_eq, hR_diff]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hsumm_shift : Summable (fun k : ℕ => R ^ (k + N) / ((k + N).factorial : ℝ)) :=
              (Real.summable_pow_div_factorial R).comp_injective (add_left_injective N)
            have hnorm_le : ∀ k : ℕ, ‖picardTerm G (k + N) s‖ ≤ R ^ (k + N) / ((k + N).factorial : ℝ) := fun k => by
              calc ‖picardTerm G (k + N) s‖
                  ≤ (2 * M * |s|) ^ (k + N) / ((k + N).factorial : ℝ) := norm_picardTerm_le hG hM hbdd (k + N) s
                _ ≤ R ^ (k + N) / ((k + N).factorial : ℝ) := by dsimp only [R]; gcongr
            exact (norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsumm_shift hnorm_le).norm).trans
              (Summable.tsum_le_tsum hnorm_le (Summable.of_norm_bounded hsumm_shift hnorm_le).norm hsumm_shift)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hsub_bd
    have hrem_nn : 0 ≤ (∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ) := by
      have := (Real.summable_pow_div_factorial R).sum_le_tsum (Finset.range N) (fun k _ => by positivity)
      linarith
    have hsmall : (∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ) < ε / K := by
      have h := hN0 N hN
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hrem_nn] at h
    calc ‖∫ s in (0 : ℝ)..t, (mMul (G s) (∑ k ∈ Finset.range N, picardTerm G k s) - mMul (G s) (picardSol G s))‖
        ≤ 2 * M * ((∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ)) * |t - 0| :=
          hint_le
      _ = (2 * M * |t|) * ((∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ)) := by
          rw [sub_zero]; ring
      _ ≤ K * ((∑' k : ℕ, R ^ k / (k.factorial : ℝ)) - ∑ k ∈ Finset.range N, R ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hrem_nn
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hsmall hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  simp_rw [hpart] at hL
  exact tendsto_nhds_unique hL hR

private lemma picardSol_hasDerivAt {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) (t : ℝ) :
    HasDerivAt (picardSol G) (mMul (G t) (picardSol G t)) t := by
  have hYcont : Continuous (picardSol G) := picardSol_continuous hG hM hbdd
  have hcont : Continuous (fun s => mMul (G s) (picardSol G s)) := mMul_continuous hG hYcont
  have h1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
  have h2 : HasDerivAt (fun x => mOne + ∫ s in (0 : ℝ)..x, mMul (G s) (picardSol G s))
      (mMul (G t) (picardSol G t)) t := by
    have hadd : HasDerivAt (fun x => mOne + ∫ s in (0 : ℝ)..x, mMul (G s) (picardSol G s))
        (0 + mMul (G t) (picardSol G t)) t := (hasDerivAt_const t mOne).add h1
    rwa [zero_add] at hadd
  have heq : picardSol G = fun x => mOne + ∫ s in (0 : ℝ)..x, mMul (G s) (picardSol G s) :=
    funext (picardSol_integral_eq hG hM hbdd)
  rwa [← heq] at h2

private lemma norm_picardSol_sub_first_order {G : ℝ → M2} {M : ℝ}
    (hG : Continuous G) (hM : 0 ≤ M) (hbdd : ∀ t : ℝ, ‖G t‖ ≤ M) (t : ℝ) :
    ‖picardSol G t - mOne - picardTerm G 1 t‖ ≤ (2 * M * |t|) ^ 2 * Real.exp (2 * M * |t|) := by
  set R : ℝ := 2 * M * |t|
  have hR : 0 ≤ R := by positivity
  have hdiff : picardSol G t - mOne - picardTerm G 1 t = ∑' k : ℕ, picardTerm G (k + 2) t := by
    have hsplit := (picardSol_summable hG hM hbdd t).sum_add_tsum_nat_add 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    have h0 : picardTerm G 0 t = mOne := rfl
    rw [h0] at hsplit
    have h1 := eq_sub_of_add_eq' hsplit
    dsimp only [picardSol]
    rw [h1]; abel
  rw [hdiff]
  have hsumm : Summable (fun k : ℕ => R ^ 2 * (R ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial R).mul_left _
  have hle : ∀ k : ℕ, ‖picardTerm G (k + 2) t‖ ≤ R ^ 2 * (R ^ k / (k.factorial : ℝ)) := fun k => by
    calc ‖picardTerm G (k + 2) t‖
        ≤ R ^ (k + 2) / ((k + 2).factorial : ℝ) := norm_picardTerm_le hG hM hbdd (k + 2) t
      _ = R ^ 2 * (R ^ k / ((k + 2).factorial : ℝ)) := by rw [pow_add]; ring
      _ ≤ R ^ 2 * (R ^ k / (k.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_) (sq_nonneg R)
          exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2)
  have hnorm_summ : Summable (fun k : ℕ => ‖picardTerm G (k + 2) t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsumm
  calc ‖∑' k : ℕ, picardTerm G (k + 2) t‖
      ≤ ∑' k : ℕ, ‖picardTerm G (k + 2) t‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℕ, R ^ 2 * (R ^ k / (k.factorial : ℝ)) := Summable.tsum_le_tsum hle hnorm_summ hsumm
    _ = R ^ 2 * ∑' k : ℕ, R ^ k / (k.factorial : ℝ) := tsum_mul_left
    _ = R ^ 2 * Real.exp R := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma picardSol_continuousOn_param {G : ℝ → ℝ → M2}
    {q1 q2 T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hbdd : ∀ q ∈ Set.Icc q1 q2, ∀ t : ℝ, ‖G q t‖ ≤ M) :
    ContinuousOn (fun q => picardSol (G q) T) (Set.Icc q1 q2) := by
  have hP_cont : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ => picardTerm (G p.1) k p.2) := by
    intro k
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have hprod : Continuous (fun p : ℝ × ℝ => mMul (G p.1 p.2) (picardTerm (G p.1) k p.2)) :=
        mMul_continuous hG_cont ih
      rw [continuous_iff_continuousAt]
      rintro ⟨q0, t0⟩
      rw [Metric.continuousAt_iff]
      intro ε hε
      set B : ℝ := |t0| + 2
      set K : Set (ℝ × ℝ) := Set.Icc (q0 - 1) (q0 + 1) ×ˢ Set.Icc (-B) B
      have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
      obtain ⟨Cmax, hCmax⟩ := hK_comp.exists_bound_of_continuousOn hprod.continuousOn
      set C0 : ℝ := max Cmax 1
      have hC0 : 0 < C0 := by positivity
      have huc := hK_comp.uniformContinuousOn_of_continuous hprod.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := huc (ε / (2 * B + 1)) (div_pos hε (by positivity))
      set δ : ℝ := min 1 (min (δ1 / 2) (ε / (2 * C0)))
      refine ⟨δ, by positivity, ?_⟩
      rintro ⟨q, t⟩ hdist
      have hq_dist : |q - q0| < δ := (le_max_left _ _).trans_lt hdist
      have ht_dist : |t - t0| < δ := (le_max_right _ _).trans_lt hdist
      have hq_mem : q ∈ Set.Icc (q0 - 1) (q0 + 1) := by
        have h1 : |q - q0| ≤ 1 := hq_dist.le.trans (min_le_left _ _)
        rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
      have hq0_mem : q0 ∈ Set.Icc (q0 - 1) (q0 + 1) := ⟨by linarith, by linarith⟩
      have ht_abs : |t| ≤ B := by
        have h1 : |t - t0| ≤ 1 := ht_dist.le.trans (min_le_left _ _)
        have h2 : |t| ≤ |t - t0| + |t0| := by simpa using abs_add_le (t - t0) t0
        dsimp only [B]; linarith
      have ht0_abs : |t0| ≤ B := by dsimp only [B]; linarith
      dsimp only [picardTerm]
      have hsplit : (∫ s in (0 : ℝ)..t, mMul (G q s) (picardTerm (G q) k s)) -
          (∫ s in (0 : ℝ)..t0, mMul (G q0 s) (picardTerm (G q0) k s)) =
          (∫ s in (0 : ℝ)..t0, (mMul (G q s) (picardTerm (G q) k s) - mMul (G q0 s) (picardTerm (G q0) k s))) +
          (∫ s in t0..t, mMul (G q s) (picardTerm (G q) k s)) := by
        have hcont_q : Continuous (fun s => mMul (G q s) (picardTerm (G q) k s)) :=
          hprod.comp (continuous_const.prodMk continuous_id)
        have hcont_q0 : Continuous (fun s => mMul (G q0 s) (picardTerm (G q0) k s)) :=
          hprod.comp (continuous_const.prodMk continuous_id)
        rw [intervalIntegral.integral_sub (hcont_q.intervalIntegrable _ _) (hcont_q0.intervalIntegrable _ _),
          ← intervalIntegral.integral_add_adjacent_intervals (hcont_q.intervalIntegrable 0 t0)
            (hcont_q.intervalIntegrable t0 t)]
        abel
      rw [dist_eq_norm, hsplit]
      have hterm1 : ‖∫ s in (0 : ℝ)..t0, (mMul (G q s) (picardTerm (G q) k s) - mMul (G q0 s) (picardTerm (G q0) k s))‖ ≤
          (ε / (2 * B + 1)) * |t0| := by
        have hbd : ∀ s ∈ Set.uIoc (0 : ℝ) t0,
            ‖mMul (G q s) (picardTerm (G q) k s) - mMul (G q0 s) (picardTerm (G q0) k s)‖ ≤ ε / (2 * B + 1) := by
          intro s hs
          have hs_abs : |s| ≤ B := by
            rcases le_total 0 t0 with h0 | h0
            · rw [Set.uIoc_of_le h0] at hs; rw [abs_of_pos hs.1]; exact hs.2.trans (le_abs_self t0 |>.trans ht0_abs)
            · rw [Set.uIoc_of_ge h0] at hs; rw [abs_of_nonpos hs.2]
              have : -s ≤ |t0| := by rw [abs_of_nonpos h0]; linarith [hs.1]
              exact this.trans ht0_abs
          have hmem1 : (q, s) ∈ K := ⟨hq_mem, abs_le.mp hs_abs⟩
          have hmem2 : (q0, s) ∈ K := ⟨hq0_mem, abs_le.mp hs_abs⟩
          have hd : dist (q, s) (q0, s) < δ1 := by
            rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
            exact hq_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _) |>.trans (by linarith))
          exact (dist_eq_norm (E := M2) _ _ ▸ hδ1 (q, s) hmem1 (q0, s) hmem2 hd).le
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa only [sub_zero] using hle
      have hterm2 : ‖∫ s in t0..t, mMul (G q s) (picardTerm (G q) k s)‖ ≤ C0 * |t - t0| := by
        have hbd : ∀ s ∈ Set.uIoc t0 t, ‖mMul (G q s) (picardTerm (G q) k s)‖ ≤ C0 := by
          intro s hs
          have hs_abs : |s| ≤ B := by
            have h1 : s ∈ Set.Icc (min t0 t) (max t0 t) := ⟨hs.1.le, hs.2⟩
            have hlo : -B ≤ s := by
              have hmin : -B ≤ min t0 t := le_min (abs_le.mp ht0_abs).1 (abs_le.mp ht_abs).1
              exact hmin.trans h1.1
            have hhi : s ≤ B := by
              have hmax : max t0 t ≤ B := max_le (abs_le.mp ht0_abs).2 (abs_le.mp ht_abs).2
              exact h1.2.trans hmax
            exact abs_le.mpr ⟨hlo, hhi⟩
          exact (hCmax (q, s) ⟨hq_mem, abs_le.mp hs_abs⟩).trans (le_max_left _ _)
        exact intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have h1_lt : (ε / (2 * B + 1)) * |t0| < ε / 2 := by
        have hBpos : 0 < 2 * B + 1 := by positivity
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ hBpos (by norm_num)]
        nlinarith [ht0_abs, hε]
      have h2_lt : C0 * |t - t0| < ε / 2 := by
        have htd : |t - t0| < ε / (2 * C0) := ht_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        calc C0 * |t - t0| < C0 * (ε / (2 * C0)) := mul_lt_mul_of_pos_left htd hC0
          _ = ε / 2 := by field_simp [hC0.ne']
      exact (norm_add_le _ _).trans_lt (by linarith)
  refine continuousOn_tsum (u := fun k => (2 * M * T) ^ k / (k.factorial : ℝ))
    (fun k => ((hP_cont k).comp (continuous_id.prodMk continuous_const)).continuousOn)
    (Real.summable_pow_div_factorial (2 * M * T)) fun k q hq => ?_
  have hGq_cont : Continuous (G q) := hG_cont.comp (continuous_const.prodMk continuous_id)
  have h := norm_picardTerm_le hGq_cont hM (hbdd q hq) k T
  rwa [abs_of_nonneg hT] at h

/-! ### Section 2: Unperturbed Flow `E₀(t)`, Exact `M₁(q)` Integral, IVT & Sharpness Existence -/

private def mPauliJ : M2 := fun i j =>
  match i, j with
  | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0

private def mDiag (ωx ωy : ℝ) : M2 := fun i j =>
  match i, j with
  | 0, 0 => ωx | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => ωy

private def mA0 (ωx ωy : ℝ) : M2 := fun i j =>
  match i, j with
  | 0, 0 => 0 | 0, 1 => -ωy | 1, 0 => ωx | 1, 1 => 0

private def E0 (ωx ωy t : ℝ) : M2 := fun i j =>
  let Ω := Real.sqrt (ωx * ωy)
  match i, j with
  | 0, 0 => Real.cos (Ω * t)
  | 0, 1 => -(Real.sqrt (ωy / ωx)) * Real.sin (Ω * t)
  | 1, 0 => Real.sqrt (ωx / ωy) * Real.sin (Ω * t)
  | 1, 1 => Real.cos (Ω * t)

private def B1Mat (ωx ωy q t : ℝ) : M2 :=
  -mDiag ωx ωy + (q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mPauliJ

private def fullA (ωx ωy α q t : ℝ) : M2 :=
  -(1 / (1 + α ^ 2)) •
    mMul (-mPauliJ + α • mOne)
      (mDiag ωx ωy + (α * q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne)

private def remA (ωx ωy α q t : ℝ) : M2 :=
  -(1 / (1 + α ^ 2)) •
    (mA0 ωx ωy +
      (q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne +
      α • B1Mat ωx ωy q t)

private lemma E0_continuous (ωx ωy : ℝ) : Continuous (E0 ωx ωy) := by
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
  fin_cases i <;> fin_cases j <;> (dsimp only [E0]; fun_prop)

private lemma B1Mat_continuous (ωx ωy : ℝ) : Continuous (fun p : ℝ × ℝ => B1Mat ωx ωy p.1 p.2) := by
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
  fin_cases i <;> fin_cases j <;> (dsimp only [B1Mat, mDiag, mPauliJ]; simp; fun_prop)

private lemma remA_continuous (ωx ωy α : ℝ) : Continuous (fun p : ℝ × ℝ => remA ωx ωy α p.1 p.2) := by
  rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
  fin_cases i <;> fin_cases j <;> (dsimp only [remA, mA0, mOne, B1Mat, mDiag, mPauliJ]; simp; fun_prop)

private lemma fullA_decomp (ωx ωy α q t : ℝ) :
    fullA ωx ωy α q t = mA0 ωx ωy + α • B1Mat ωx ωy q t + (α ^ 2) • remA ωx ωy α q t := by
  have h1a : 1 + α ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fullA, remA, B1Mat, mA0, mDiag, mPauliJ, mOne, mMul] <;>
    field_simp [h1a] <;> ring

private lemma E0_zero (ωx ωy : ℝ) : E0 ωx ωy 0 = mOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E0, mOne]

private lemma E0_Tp {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy) :
    E0 ωx ωy (Real.pi / Real.sqrt (ωx * ωy)) = -mOne := by
  have hΩ : Real.sqrt (ωx * ωy) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hωx hωy)).ne'
  have harg : Real.sqrt (ωx * ωy) * (Real.pi / Real.sqrt (ωx * ωy)) = Real.pi :=
    mul_div_cancel₀ Real.pi hΩ
  ext i j; fin_cases i <;> fin_cases j <;> simp [E0, mOne, harg]

private lemma E0_mul_neg {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy) (t : ℝ) :
    mMul (E0 ωx ωy t) (E0 ωx ωy (-t)) = mOne ∧ mMul (E0 ωx ωy (-t)) (E0 ωx ωy t) = mOne := by
  have hsr : Real.sqrt (ωy / ωx) * Real.sqrt (ωx / ωy) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ωy / ωx * (ωx / ωy) = 1 := by field_simp [hωx.ne', hωy.ne']
    rw [this, Real.sqrt_one]
  have hcs := Real.cos_sq_add_sin_sq (Real.sqrt (ωx * ωy) * t)
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [mMul, E0, mOne, mul_neg, Real.cos_neg, Real.sin_neg] <;> simp)
  · linear_combination hcs + (Real.sin (Real.sqrt (ωx * ωy) * t)) ^ 2 * hsr
  · ring
  · ring
  · linear_combination hcs + (Real.sin (Real.sqrt (ωx * ωy) * t)) ^ 2 * hsr
  · linear_combination hcs + (Real.sin (Real.sqrt (ωx * ωy) * t)) ^ 2 * hsr
  · ring
  · ring
  · linear_combination hcs + (Real.sin (Real.sqrt (ωx * ωy) * t)) ^ 2 * hsr

private lemma E0_hasDerivAt {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy) (t : ℝ) :
    HasDerivAt (E0 ωx ωy) (mMul (mA0 ωx ωy) (E0 ωx ωy t)) t := by
  set Ω := Real.sqrt (ωx * ωy)
  have hΩ1 : Real.sqrt (ωy / ωx) * Ω = ωy := by
    dsimp only [Ω]; rw [← Real.sqrt_mul (by positivity),
      show ωy / ωx * (ωx * ωy) = ωy ^ 2 by field_simp [hωx.ne'], Real.sqrt_sq hωy.le]
  have hΩ2 : Real.sqrt (ωx / ωy) * Ω = ωx := by
    dsimp only [Ω]; rw [← Real.sqrt_mul (by positivity),
      show ωx / ωy * (ωx * ωy) = ωx ^ 2 by field_simp [hωy.ne'], Real.sqrt_sq hωx.le]
  have hΩ3 : ωy * Real.sqrt (ωx / ωy) = Ω := by
    have h1 : Real.sqrt (ωy ^ 2 * (ωx / ωy)) = Ω := by
      dsimp only [Ω]; congr 1; field_simp [hωy.ne']
    rw [Real.sqrt_mul (sq_nonneg ωy), Real.sqrt_sq hωy.le] at h1; exact h1
  have hΩ4 : ωx * Real.sqrt (ωy / ωx) = Ω := by
    have h1 : Real.sqrt (ωx ^ 2 * (ωy / ωx)) = Ω := by
      dsimp only [Ω]; congr 1; field_simp [hωx.ne']
    rw [Real.sqrt_mul (sq_nonneg ωx), Real.sqrt_sq hωx.le] at h1; exact h1
  rw [hasDerivAt_pi_iff]; intro i
  rw [hasDerivAt_pi_iff]; intro j
  have hlin : HasDerivAt (fun s : ℝ => Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (Ω * s)) (-Real.sin (Ω * t) * Ω) t :=
    (Real.hasDerivAt_cos _).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (Ω * s)) (Real.cos (Ω * t) * Ω) t :=
    (Real.hasDerivAt_sin _).comp t hlin
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun s => Real.cos (Ω * s)) _ t
    convert hcos using 1
    simp only [mMul, mA0, E0, zero_mul, zero_add]
    linear_combination -Real.sin (Ω * t) * hΩ3
  · change HasDerivAt (fun s => -(Real.sqrt (ωy / ωx)) * Real.sin (Ω * s)) _ t
    convert hsin.const_mul (-(Real.sqrt (ωy / ωx))) using 1
    simp only [mMul, mA0, E0, zero_mul, zero_add]
    linear_combination Real.cos (Ω * t) * hΩ1
  · change HasDerivAt (fun s => Real.sqrt (ωx / ωy) * Real.sin (Ω * s)) _ t
    convert hsin.const_mul (Real.sqrt (ωx / ωy)) using 1
    simp only [mMul, mA0, E0, zero_mul, add_zero]
    linear_combination -Real.cos (Ω * t) * hΩ2
  · change HasDerivAt (fun s => Real.cos (Ω * s)) _ t
    convert hcos using 1
    simp only [mMul, mA0, E0, zero_mul, add_zero]
    linear_combination -Real.sin (Ω * t) * hΩ4

/-- Exact elementary trig integrals over `[0, π / Ω]`. -/
private lemma trig_integrals_halfPeriod {Ω : ℝ} (hΩ : 0 < Ω) :
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.cos (Ω * t) ^ 2) = Real.pi / (2 * Ω) ∧
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.sin (Ω * t) ^ 2) = Real.pi / (2 * Ω) ∧
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.sin (Ω * t) * Real.cos (Ω * t)) = 0 ∧
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.cos (2 * Ω * t)) = 0 ∧
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.cos (2 * Ω * t) ^ 2) = Real.pi / (2 * Ω) ∧
    (∫ t in (0 : ℝ)..(Real.pi / Ω), Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t)) = 0 := by
  have hsin2 : Real.sin (2 * Real.pi) = 0 := by simp
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.sin_two_mul, hsin2]; ring
  have hcos2 : Real.cos (2 * Real.pi) = 1 := by simp
  have hcos4 : Real.cos (4 * Real.pi) = 1 := by
    rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, Real.cos_two_mul, hcos2]; ring
  have harg2 : 2 * Ω * (Real.pi / Ω) = 2 * Real.pi := by field_simp [hΩ.ne']
  have harg4 : 4 * Ω * (Real.pi / Ω) = 4 * Real.pi := by field_simp [hΩ.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => s / 2 + Real.sin (2 * Ω * s) / (4 * Ω)) (Real.cos (Ω * t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
      have hlin : HasDerivAt (fun s : ℝ => 2 * Ω * s) (2 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (2 * Ω)
      have h2 := ((Real.hasDerivAt_sin (2 * Ω * t)).comp t hlin).div_const (4 * Ω)
      have hsum : HasDerivAt (fun s => s / 2 + Real.sin (2 * Ω * s) / (4 * Ω))
          (1 / 2 + Real.cos (2 * Ω * t) * (2 * Ω) / (4 * Ω)) t := h1.add h2
      convert hsum using 1
      have h2t : 2 * Ω * t = 2 * (Ω * t) := by ring
      rw [h2t, Real.cos_two_mul]; field_simp [hΩ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [harg2, hsin2, zero_div, add_zero, mul_zero, Real.sin_zero, sub_zero]; ring
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => s / 2 - Real.sin (2 * Ω * s) / (4 * Ω)) (Real.sin (Ω * t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
      have hlin : HasDerivAt (fun s : ℝ => 2 * Ω * s) (2 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (2 * Ω)
      have h2 := ((Real.hasDerivAt_sin (2 * Ω * t)).comp t hlin).div_const (4 * Ω)
      have hsub : HasDerivAt (fun s => s / 2 - Real.sin (2 * Ω * s) / (4 * Ω))
          (1 / 2 - Real.cos (2 * Ω * t) * (2 * Ω) / (4 * Ω)) t := h1.sub h2
      convert hsub using 1
      have h2t : 2 * Ω * t = 2 * (Ω * t) := by ring
      have hcs := Real.cos_sq_add_sin_sq (Ω * t)
      rw [h2t, Real.cos_two_mul]; field_simp [hΩ.ne']; linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [harg2, hsin2, zero_div, sub_zero, mul_zero, Real.sin_zero]; ring
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => -Real.cos (2 * Ω * s) / (4 * Ω)) (Real.sin (Ω * t) * Real.cos (Ω * t)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => 2 * Ω * s) (2 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (2 * Ω)
      have h1 : HasDerivAt (fun s => -Real.cos (2 * Ω * s) / (4 * Ω))
          (-(-Real.sin (2 * Ω * t) * (2 * Ω)) / (4 * Ω)) t :=
        ((Real.hasDerivAt_cos (2 * Ω * t)).comp t hlin).neg.div_const (4 * Ω)
      convert h1 using 1
      have h2t : 2 * Ω * t = 2 * (Ω * t) := by ring
      rw [h2t, Real.sin_two_mul]; field_simp [hΩ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [harg2, hcos2]
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => Real.sin (2 * Ω * s) / (2 * Ω)) (Real.cos (2 * Ω * t)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => 2 * Ω * s) (2 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (2 * Ω)
      have h1 : HasDerivAt (fun s => Real.sin (2 * Ω * s) / (2 * Ω))
          (Real.cos (2 * Ω * t) * (2 * Ω) / (2 * Ω)) t :=
        ((Real.hasDerivAt_sin (2 * Ω * t)).comp t hlin).div_const (2 * Ω)
      convert h1 using 1; field_simp [hΩ.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [harg2, hsin2]
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => s / 2 + Real.sin (4 * Ω * s) / (8 * Ω)) (Real.cos (2 * Ω * t) ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
      have hlin : HasDerivAt (fun s : ℝ => 4 * Ω * s) (4 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (4 * Ω)
      have h2 := ((Real.hasDerivAt_sin (4 * Ω * t)).comp t hlin).div_const (8 * Ω)
      have hsum : HasDerivAt (fun s => s / 2 + Real.sin (4 * Ω * s) / (8 * Ω))
          (1 / 2 + Real.cos (4 * Ω * t) * (4 * Ω) / (8 * Ω)) t := h1.add h2
      convert hsum using 1
      have h4t : 4 * Ω * t = 2 * (2 * Ω * t) := by ring
      rw [h4t, Real.cos_two_mul]; field_simp [hΩ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp only [harg4, hsin4, zero_div, add_zero, mul_zero, Real.sin_zero, sub_zero]; ring
  · have hd : ∀ t : ℝ, HasDerivAt (fun s => -Real.cos (4 * Ω * s) / (8 * Ω)) (Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t)) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => 4 * Ω * s) (4 * Ω) t := by simpa using (hasDerivAt_id t).const_mul (4 * Ω)
      have h1 : HasDerivAt (fun s => -Real.cos (4 * Ω * s) / (8 * Ω))
          (-(-Real.sin (4 * Ω * t) * (4 * Ω)) / (8 * Ω)) t :=
        ((Real.hasDerivAt_cos (4 * Ω * t)).comp t hlin).neg.div_const (8 * Ω)
      convert h1 using 1
      have h4t : 4 * Ω * t = 2 * (2 * Ω * t) := by ring
      rw [h4t, Real.sin_two_mul]; field_simp [hΩ.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [harg4, hcos4]

/-- **Exact First-Order Monodromy Integral**:
`-∫_0^{π/Ω} E₀(-t) * B₁(t; q) * E₀(t) dt = suhlMonodromyM1 ωx ωy q`! -/
private lemma first_order_monodromy_integral {ωx ωy : ℝ} (hωx : 0 < ωx) (hωy : 0 < ωy) (q : ℝ) :
    -(∫ t in (0 : ℝ)..(Real.pi / Real.sqrt (ωx * ωy)),
      mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) =
      fun i j => suhlMonodromyM1 ωx ωy q i j := by
  set Ω := Real.sqrt (ωx * ωy)
  have hΩ : 0 < Ω := Real.sqrt_pos.mpr (mul_pos hωx hωy)
  have ⟨I1, I2, I3, I4, I5, I6⟩ := trig_integrals_halfPeriod hΩ
  have hsr : Real.sqrt (ωy / ωx) * Real.sqrt (ωx / ωy) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : ωy / ωx * (ωx / ωy) = 1 := by field_simp [hωx.ne', hωy.ne']
    rw [this, Real.sqrt_one]
  have hsr_yx : Real.sqrt (ωy / ωx) ^ 2 = ωy / ωx := Real.sq_sqrt (by positivity)
  have hsr_xy : Real.sqrt (ωx / ωy) ^ 2 = ωx / ωy := Real.sq_sqrt (by positivity)
  have hcont_mat : Continuous (fun t => mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) :=
    mMul_continuous
      (mMul_continuous ((E0_continuous ωx ωy).comp continuous_neg)
        ((B1Mat_continuous ωx ωy).comp (continuous_const.prodMk continuous_id)))
      (E0_continuous ωx ωy)
  have htrig_c2 : ∀ t : ℝ, Real.cos (Ω * t) ^ 2 = (1 + Real.cos (2 * Ω * t)) / 2 := fun t => by
    have : 2 * Ω * t = 2 * (Ω * t) := by ring
    rw [this, Real.cos_two_mul]; ring
  have htrig_s2 : ∀ t : ℝ, Real.sin (Ω * t) ^ 2 = (1 - Real.cos (2 * Ω * t)) / 2 := fun t => by
    have : 2 * Ω * t = 2 * (Ω * t) := by ring
    have hcs := Real.cos_sq_add_sin_sq (Ω * t)
    rw [this, Real.cos_two_mul]; linarith
  have htrig_sc : ∀ t : ℝ, Real.sin (Ω * t) * Real.cos (Ω * t) = Real.sin (2 * Ω * t) / 2 := fun t => by
    have : 2 * Ω * t = 2 * (Ω * t) := by ring
    rw [this, Real.sin_two_mul]; ring
  have hc1 : IntervalIntegrable (fun t => Real.cos (Ω * t) ^ 2) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun t => Real.sin (Ω * t) ^ 2) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun t => Real.sin (Ω * t) * Real.cos (Ω * t)) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun t => Real.cos (2 * Ω * t)) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc5 : IntervalIntegrable (fun t => Real.cos (2 * Ω * t) ^ 2) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hc6 : IntervalIntegrable (fun t => Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t)) volume 0 (Real.pi / Ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have heval : ∀ i j : Fin 2,
      (-(∫ t in (0 : ℝ)..(Real.pi / Ω), mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t))) i j =
      -(∫ t in (0 : ℝ)..(Real.pi / Ω), (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) i j) := by
    intro i j
    change -(∫ t in (0 : ℝ)..(Real.pi / Ω), mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) i j = _
    congr 1
    let evalI : M2 →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) i
    let evalJ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    let evalIJ : M2 →L[ℝ] ℝ := evalJ.comp evalI
    exact (evalIJ.intervalIntegral_comp_comm (hcont_mat.intervalIntegrable 0 (Real.pi / Ω))).symm
  ext i j
  rw [heval i j]
  fin_cases i <;> fin_cases j
  · have hpt : (fun t => (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 0 0) =
        fun t => (-ωx) * Real.cos (Ω * t) ^ 2 + (-ωy) * Real.sin (Ω * t) ^ 2 +
          (q * Ω * (Real.sqrt (ωy / ωx) - Real.sqrt (ωx / ωy))) * (Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t)) := by
      ext t
      simp only [mMul, E0, B1Mat, mDiag, mPauliJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, mul_neg, Real.cos_neg, Real.sin_neg, Fin.isValue]
      have hsc := htrig_sc t
      have h2t : 2 * Real.sqrt (ωx * ωy) * t = 2 * Ω * t := rfl
      rw [h2t]
      linear_combination -(ωy * Real.sin (Ω * t) ^ 2) * hsr +
        (2 * q * Ω * Real.cos (2 * Ω * t) * (Real.sqrt (ωy / ωx) - Real.sqrt (ωx / ωy))) * hsc
    change -(∫ t in (0 : ℝ)..(Real.pi / Ω), (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 0 0) =
      suhlMonodromyM1 ωx ωy q 0 0
    rw [hpt, intervalIntegral.integral_add ((hc1.const_mul _).add (hc2.const_mul _)) (hc6.const_mul _),
      intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, I1, I2, I6]
    simp only [suhlMonodromyM1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.isValue]
    dsimp only [Ω]; ring
  · have hpt : (fun t => (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 0 1) =
        fun t => ((ωx - ωy) * Real.sqrt (ωy / ωx)) * (Real.sin (Ω * t) * Real.cos (Ω * t)) +
          (-q * Ω * (1 + ωy / ωx)) * Real.cos (2 * Ω * t) +
          (-q * Ω * (1 - ωy / ωx)) * Real.cos (2 * Ω * t) ^ 2 := by
      ext t
      simp only [mMul, E0, B1Mat, mDiag, mPauliJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, mul_neg, Real.cos_neg, Real.sin_neg, Fin.isValue]
      have h2t : 2 * Real.sqrt (ωx * ωy) * t = 2 * Ω * t := rfl
      rw [h2t]
      linear_combination -(2 * q * Ω * Real.cos (2 * Ω * t)) * (htrig_c2 t) -
        (2 * q * Ω * Real.cos (2 * Ω * t) * (ωy / ωx)) * (htrig_s2 t) -
        (2 * q * Ω * Real.cos (2 * Ω * t) * Real.sin (Ω * t) ^ 2) * hsr_yx
    change -(∫ t in (0 : ℝ)..(Real.pi / Ω), (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 0 1) =
      suhlMonodromyM1 ωx ωy q 0 1
    rw [hpt, intervalIntegral.integral_add ((hc3.const_mul _).add (hc4.const_mul _)) (hc5.const_mul _),
      intervalIntegral.integral_add (hc3.const_mul _) (hc4.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, I3, I4, I5]
    simp only [suhlMonodromyM1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    field_simp [hωx.ne', hΩ.ne']; ring
  · have hpt : (fun t => (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 1 0) =
        fun t => ((ωx - ωy) * Real.sqrt (ωx / ωy)) * (Real.sin (Ω * t) * Real.cos (Ω * t)) +
          (q * Ω * (1 + ωx / ωy)) * Real.cos (2 * Ω * t) +
          (q * Ω * (1 - ωx / ωy)) * Real.cos (2 * Ω * t) ^ 2 := by
      ext t
      simp only [mMul, E0, B1Mat, mDiag, mPauliJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, mul_neg, Real.cos_neg, Real.sin_neg, Fin.isValue]
      have h2t : 2 * Real.sqrt (ωx * ωy) * t = 2 * Ω * t := rfl
      rw [h2t]
      linear_combination (2 * q * Ω * Real.cos (2 * Ω * t)) * (htrig_c2 t) +
        (2 * q * Ω * Real.cos (2 * Ω * t) * (ωx / ωy)) * (htrig_s2 t) +
        (2 * q * Ω * Real.cos (2 * Ω * t) * Real.sin (Ω * t) ^ 2) * hsr_xy
    change -(∫ t in (0 : ℝ)..(Real.pi / Ω), (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 1 0) =
      suhlMonodromyM1 ωx ωy q 1 0
    rw [hpt, intervalIntegral.integral_add ((hc3.const_mul _).add (hc4.const_mul _)) (hc5.const_mul _),
      intervalIntegral.integral_add (hc3.const_mul _) (hc4.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, I3, I4, I5]
    simp only [suhlMonodromyM1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    field_simp [hωy.ne', hΩ.ne']; ring
  · have hpt : (fun t => (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 1 1) =
        fun t => (-ωy) * Real.cos (Ω * t) ^ 2 + (-ωx) * Real.sin (Ω * t) ^ 2 +
          (q * Ω * (Real.sqrt (ωx / ωy) - Real.sqrt (ωy / ωx))) * (Real.sin (2 * Ω * t) * Real.cos (2 * Ω * t)) := by
      ext t
      simp only [mMul, E0, B1Mat, mDiag, mPauliJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, mul_neg, Real.cos_neg, Real.sin_neg, Fin.isValue]
      have hsc := htrig_sc t
      have h2t : 2 * Real.sqrt (ωx * ωy) * t = 2 * Ω * t := rfl
      rw [h2t]
      linear_combination -(ωx * Real.sin (Ω * t) ^ 2) * hsr +
        (2 * q * Ω * Real.cos (2 * Ω * t) * (Real.sqrt (ωx / ωy) - Real.sqrt (ωy / ωx))) * hsc
    change -(∫ t in (0 : ℝ)..(Real.pi / Ω), (mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) 1 1) =
      suhlMonodromyM1 ωx ωy q 1 1
    rw [hpt, intervalIntegral.integral_add ((hc1.const_mul _).add (hc2.const_mul _)) (hc6.const_mul _),
      intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, I1, I2, I6]
    simp only [suhlMonodromyM1, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    dsimp only [Ω]; ring

private lemma det_perturb_bound (M E : M2) {α : ℝ} (hα : 0 ≤ α) :
    |mDet (α • M + E) - α ^ 2 * mDet M| ≤ 4 * α * ‖M‖ * ‖E‖ + 2 * ‖E‖ ^ 2 := by
  have hm00 : |M 0 0| ≤ ‖M‖ := (norm_le_pi_norm (M 0) 0).trans (norm_le_pi_norm M 0)
  have hm01 : |M 0 1| ≤ ‖M‖ := (norm_le_pi_norm (M 0) 1).trans (norm_le_pi_norm M 0)
  have hm10 : |M 1 0| ≤ ‖M‖ := (norm_le_pi_norm (M 1) 0).trans (norm_le_pi_norm M 1)
  have hm11 : |M 1 1| ≤ ‖M‖ := (norm_le_pi_norm (M 1) 1).trans (norm_le_pi_norm M 1)
  have he00 : |E 0 0| ≤ ‖E‖ := (norm_le_pi_norm (E 0) 0).trans (norm_le_pi_norm E 0)
  have he01 : |E 0 1| ≤ ‖E‖ := (norm_le_pi_norm (E 0) 1).trans (norm_le_pi_norm E 0)
  have he10 : |E 1 0| ≤ ‖E‖ := (norm_le_pi_norm (E 1) 0).trans (norm_le_pi_norm E 1)
  have he11 : |E 1 1| ≤ ‖E‖ := (norm_le_pi_norm (E 1) 1).trans (norm_le_pi_norm E 1)
  have hexp : mDet (α • M + E) - α ^ 2 * mDet M =
      α * (M 0 0 * E 1 1 + M 1 1 * E 0 0 - M 0 1 * E 1 0 - M 1 0 * E 0 1) +
      (E 0 0 * E 1 1 - E 0 1 * E 1 0) := by
    simp only [mDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp]
  have h1 : |M 0 0 * E 1 1| ≤ ‖M‖ * ‖E‖ := by rw [abs_mul]; exact mul_le_mul hm00 he11 (abs_nonneg _) (norm_nonneg _)
  have h2 : |M 1 1 * E 0 0| ≤ ‖M‖ * ‖E‖ := by rw [abs_mul]; exact mul_le_mul hm11 he00 (abs_nonneg _) (norm_nonneg _)
  have h3 : |M 0 1 * E 1 0| ≤ ‖M‖ * ‖E‖ := by rw [abs_mul]; exact mul_le_mul hm01 he10 (abs_nonneg _) (norm_nonneg _)
  have h4 : |M 1 0 * E 0 1| ≤ ‖M‖ * ‖E‖ := by rw [abs_mul]; exact mul_le_mul hm10 he01 (abs_nonneg _) (norm_nonneg _)
  have h5 : |E 0 0 * E 1 1| ≤ ‖E‖ ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul he00 he11 (abs_nonneg _) (norm_nonneg _)
  have h6 : |E 0 1 * E 1 0| ≤ ‖E‖ ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul he01 he10 (abs_nonneg _) (norm_nonneg _)
  have hA : |M 0 0 * E 1 1 + M 1 1 * E 0 0 - M 0 1 * E 1 0 - M 1 0 * E 0 1| ≤ 4 * (‖M‖ * ‖E‖) := by
    have t1 := abs_sub (M 0 0 * E 1 1 + M 1 1 * E 0 0 - M 0 1 * E 1 0) (M 1 0 * E 0 1)
    have t2 := abs_sub (M 0 0 * E 1 1 + M 1 1 * E 0 0) (M 0 1 * E 1 0)
    have t3 := abs_add_le (M 0 0 * E 1 1) (M 1 1 * E 0 0)
    linarith
  have hB : |E 0 0 * E 1 1 - E 0 1 * E 1 0| ≤ 2 * ‖E‖ ^ 2 := by
    have := abs_sub (E 0 0 * E 1 1) (E 0 1 * E 1 0)
    linarith
  have hC := abs_add_le (α * (M 0 0 * E 1 1 + M 1 1 * E 0 0 - M 0 1 * E 1 0 - M 1 0 * E 0 1))
    (E 0 0 * E 1 1 - E 0 1 * E 1 0)
  rw [abs_mul, abs_of_nonneg hα] at hC
  nlinarith

private lemma exists_nonzero_ker_of_det_zero {M : M2} (hdet : mDet M = 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ mMulVec M v = 0 := by
  dsimp only [mDet] at hdet
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], fun h => h00 (by simpa using congrFun h 1), ?_⟩
    ext i; fin_cases i <;> simp [mMulVec] <;> linarith
  · push Not at h00
    by_cases h10 : M 1 0 ≠ 0
    · refine ⟨![-M 1 1, M 1 0], fun h => h10 (by simpa using congrFun h 1), ?_⟩
      have h01 : M 0 1 = 0 := by
        have hmul : M 0 1 * M 1 0 = 0 := by rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
        exact (mul_eq_zero.mp hmul).resolve_right h10
      ext i; fin_cases i
      · simp [mMulVec, h00, h01]
      · simp [mMulVec]; ring
    · push Not at h10
      refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
      ext i; fin_cases i <;> simp [mMulVec, h00, h10]

private lemma linear_ode_unique_zero {A : ℝ → M2} {g : ℝ → Fin 2 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hA : ∀ t, ‖A t‖ ≤ K) (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (mMulVec (A t) (g t)) t) :
    ∀ t : ℝ, g t = 0 := by
  let e : ℝ → ℝ := fun t => (g t 0) ^ 2 + (g t 1) ^ 2
  have he_nn : ∀ t, 0 ≤ e t := fun t => by positivity
  have he0 : e 0 = 0 := by simp [e, hg0]
  have he_deriv : ∀ t, HasDerivAt e (2 * (g t 0 * mMulVec (A t) (g t) 0 + g t 1 * mMulVec (A t) (g t) 1)) t := by
    intro t
    have h0 : HasDerivAt (fun s => g s 0) (mMulVec (A t) (g t) 0) t := (hasDerivAt_pi_iff.mp (hderiv t)) 0
    have h1 : HasDerivAt (fun s => g s 1) (mMulVec (A t) (g t) 1) t := (hasDerivAt_pi_iff.mp (hderiv t)) 1
    convert (h0.pow 2).add (h1.pow 2) using 1; ring
  have he'_bound : ∀ t, |2 * (g t 0 * mMulVec (A t) (g t) 0 + g t 1 * mMulVec (A t) (g t) 1)| ≤ 4 * K * e t := by
    intro t
    have h00 : |A t 0 0| ≤ K := ((norm_le_pi_norm (A t 0) 0).trans (norm_le_pi_norm (A t) 0)).trans (hA t)
    have h01 : |A t 0 1| ≤ K := ((norm_le_pi_norm (A t 0) 1).trans (norm_le_pi_norm (A t) 0)).trans (hA t)
    have h10 : |A t 1 0| ≤ K := ((norm_le_pi_norm (A t 1) 0).trans (norm_le_pi_norm (A t) 1)).trans (hA t)
    have h11 : |A t 1 1| ≤ K := ((norm_le_pi_norm (A t 1) 1).trans (norm_le_pi_norm (A t) 1)).trans (hA t)
    set x := g t 0
    set y := g t 1
    have hmul : g t 0 * mMulVec (A t) (g t) 0 + g t 1 * mMulVec (A t) (g t) 1 =
        A t 0 0 * x ^ 2 + (A t 0 1 + A t 1 0) * (x * y) + A t 1 1 * y ^ 2 := by
      simp [mMulVec, x, y]; ring
    rw [hmul]
    have hab : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
    have h1 : |A t 0 0 * x ^ 2| ≤ K * x ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]; exact mul_le_mul_of_nonneg_right h00 (sq_nonneg x)
    have h2 : |A t 1 1 * y ^ 2| ≤ K * y ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]; exact mul_le_mul_of_nonneg_right h11 (sq_nonneg y)
    have h3 : |(A t 0 1 + A t 1 0) * (x * y)| ≤ 2 * K * |x * y| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    have htri : |A t 0 0 * x ^ 2 + (A t 0 1 + A t 1 0) * (x * y) + A t 1 1 * y ^ 2| ≤
        |A t 0 0 * x ^ 2| + |(A t 0 1 + A t 1 0) * (x * y)| + |A t 1 1 * y ^ 2| := by
      have t1 := abs_add_le (A t 0 0 * x ^ 2 + (A t 0 1 + A t 1 0) * (x * y)) (A t 1 1 * y ^ 2)
      have t2 := abs_add_le (A t 0 0 * x ^ 2) ((A t 0 1 + A t 1 0) * (x * y))
      linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [e]; nlinarith
  have he_zero : ∀ t : ℝ, e t = 0 := by
    intro t
    by_cases ht : 0 ≤ t
    · let F : ℝ → ℝ := fun s => Real.exp (-(4 * K) * s) * e s
      have hFd : ∀ s, HasDerivAt F
          (Real.exp (-(4 * K) * s) * (2 * (g s 0 * mMulVec (A s) (g s) 0 + g s 1 * mMulVec (A s) (g s) 1) - 4 * K * e s)) s := by
        intro s
        have hlin : HasDerivAt (fun u => -(4 * K) * u) (-(4 * K)) s := by
          simpa using (hasDerivAt_id s).const_mul (-(4 * K))
        have hexp : HasDerivAt (fun u => Real.exp (-(4 * K) * u)) (Real.exp (-(4 * K) * s) * (-(4 * K))) s :=
          (Real.hasDerivAt_exp (-(4 * K) * s)).comp s hlin
        have hm := hexp.mul (he_deriv s)
        convert hm using 1; ring
      have hanti : AntitoneOn F (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s _ => (hFd s).continuousAt.continuousWithinAt)
          (fun s _ => (hFd s).differentiableAt.differentiableWithinAt) fun s _ => ?_
        rw [(hFd s).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(abs_le.mp (he'_bound s)).2])
      have hle : F t ≤ F 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
      dsimp only [F] at hle; rw [he0, mul_zero] at hle
      have h1 : e t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      exact le_antisymm h1 (he_nn t)
    · push Not at ht
      let F : ℝ → ℝ := fun s => Real.exp ((4 * K) * s) * e s
      have hFd : ∀ s, HasDerivAt F
          (Real.exp ((4 * K) * s) * (2 * (g s 0 * mMulVec (A s) (g s) 0 + g s 1 * mMulVec (A s) (g s) 1) + 4 * K * e s)) s := by
        intro s
        have hlin : HasDerivAt (fun u => (4 * K) * u) (4 * K) s := by
          simpa using (hasDerivAt_id s).const_mul (4 * K)
        have hexp : HasDerivAt (fun u => Real.exp ((4 * K) * u)) (Real.exp ((4 * K) * s) * (4 * K)) s :=
          (Real.hasDerivAt_exp ((4 * K) * s)).comp s hlin
        have hm := hexp.mul (he_deriv s)
        convert hm using 1; ring
      have hmono : MonotoneOn F (Set.Iic 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun s _ => (hFd s).continuousAt.continuousWithinAt)
          (fun s _ => (hFd s).differentiableAt.differentiableWithinAt) fun s _ => ?_
        rw [(hFd s).deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (he'_bound s)).1])
      have hle : F t ≤ F 0 := hmono (Set.mem_Iic.mpr ht.le) (Set.mem_Iic.mpr le_rfl) ht.le
      dsimp only [F] at hle; rw [he0, mul_zero] at hle
      have h1 : e t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
      exact le_antisymm h1 (he_nn t)
  intro t
  have ht0 := he_zero t
  dsimp only [e] at ht0
  ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (g t 0), sq_nonneg (g t 1)]

private lemma llg_mat_identity (ωx ωy α q t : ℝ) (v : Fin 2 → ℝ) :
    (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (mMulVec (fullA ωx ωy α q t) v) +
      (Matrix.diagonal ![ωx, ωy] + (α * q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • 1).mulVec v = 0 := by
  have h1a : 1 + α ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pauliJ, mMulVec, fullA, mMul,
      mPauliJ, mOne, mDiag] <;>
    field_simp [h1a] <;> ring

set_option maxHeartbeats 800000 in
/-- Helper with opaque parameters `(ωx, ωy, qm, qp)` so kernel `whnf` never unfolds `min`/`max`. -/
private theorem sharpness_of_params {γ0 ωx ωy qm qp : ℝ}
    (hγ0 : 0 < γ0) (hωy_pos : 0 < ωy) (hωy_lt_ωx : ωy < ωx)
    (hqm_gt1 : 1 < qm) (hqm_lt_qp : qm < qp)
    (hdet_qm_pos : 0 < (suhlMonodromyM1 ωx ωy qm).det)
    (hdet_qp_neg : (suhlMonodromyM1 ωx ωy qp).det < 0) :
    ∃ (α ωp hp : ℝ) (m : ℝ → Fin 2 → ℝ),
      0 < α ∧ ωp = 2 * Real.sqrt (ωx * ωy) ∧ 0 < hp ∧
      1 < γ0 * hp / (α * ωp) ∧ γ0 * hp / (α * ωp) ≤ qp ∧
      (∃ t : ℝ, m t ≠ 0) ∧
      (∀ t : ℝ, m (t + 2 * Real.pi / ωp) = -m t) ∧
      ContDiff ℝ (⊤ : ℕ∞) m ∧
      (∀ t : ℝ,
        (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv m t) +
          (Matrix.diagonal ![ωx, ωy] + (γ0 * hp * Real.cos (ωp * t)) • 1).mulVec (m t) = 0) := by
  have hωx_pos : 0 < ωx := hωy_pos.trans hωy_lt_ωx
  set Ω : ℝ := Real.sqrt (ωx * ωy)
  have hΩ_pos : 0 < Ω := Real.sqrt_pos.mpr (mul_pos hωx_pos hωy_pos)
  set ωp : ℝ := 2 * Ω
  have hωp_pos : 0 < ωp := mul_pos (by norm_num) hΩ_pos
  set Tp : ℝ := Real.pi / Ω
  have hTp_pos : 0 < Tp := div_pos Real.pi_pos hΩ_pos
  have hTp_eq : 2 * Real.pi / ωp = Tp := by dsimp only [ωp, Tp]; field_simp [hΩ_pos.ne']
  have hmDet_M1 : ∀ q : ℝ, mDet (fun i j => suhlMonodromyM1 ωx ωy q i j) = (suhlMonodromyM1 ωx ωy q).det :=
    fun q => by simp [mDet, Matrix.det_fin_two]
  let G : ℝ → ℝ → ℝ → M2 := fun α q t =>
    mMul (mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy q t + (α ^ 2) • remA ωx ωy α q t)) (E0 ωx ωy t)
  set CE : ℝ := max 1 (max (Real.sqrt (ωy / ωx)) (Real.sqrt (ωx / ωy)))
  have hCE_ge1 : 1 ≤ CE := le_max_left _ _
  have hCE_pos : 0 < CE := by linarith
  have hE0_bdd : ∀ t : ℝ, ‖E0 ωx ωy t‖ ≤ CE := fun t => by
    rw [pi_norm_le_iff_of_nonneg hCE_pos.le]; intro i
    rw [pi_norm_le_iff_of_nonneg hCE_pos.le]; intro j
    fin_cases i <;> fin_cases j <;> simp only [E0, Real.norm_eq_abs, abs_neg, abs_mul]
    · exact (Real.abs_cos_le_one _).trans hCE_ge1
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (Real.abs_cos_le_one _).trans hCE_ge1
  have hqp_pos : 0 < qp := by linarith
  set CB : ℝ := ωx + ωy + qp * ωp
  have hCB_pos : 0 < CB := by positivity
  have hB1_bdd : ∀ q ∈ Set.Icc qm qp, ∀ t : ℝ, ‖B1Mat ωx ωy q t‖ ≤ CB := fun q hq t => by
    have hq_nn : 0 ≤ q := by linarith [hq.1, hqm_gt1]
    rw [pi_norm_le_iff_of_nonneg hCB_pos.le]; intro i
    rw [pi_norm_le_iff_of_nonneg hCB_pos.le]; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [B1Mat, mDiag, mPauliJ, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        Real.norm_eq_abs, smul_eq_mul, mul_zero, add_zero, zero_add, neg_zero, mul_neg, mul_one,
        abs_neg, abs_mul, abs_of_nonneg hq_nn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [abs_of_pos hωx_pos]; dsimp only [CB]
      have hqp_nn : 0 ≤ qp * ωp := mul_nonneg (by linarith) hωp_pos.le
      linarith
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ q * (2 * Ω))
        (Real.abs_cos_le_one (2 * Real.sqrt (ωx * ωy) * t))
      have h2 : q * (2 * Ω) ≤ qp * ωp := by dsimp only [ωp]; nlinarith [hq.2]
      dsimp only [CB, Ω] at h1 h2 ⊢; linarith
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ q * (2 * Ω))
        (Real.abs_cos_le_one (2 * Real.sqrt (ωx * ωy) * t))
      have h2 : q * (2 * Ω) ≤ qp * ωp := by dsimp only [ωp]; nlinarith [hq.2]
      dsimp only [CB, Ω] at h1 h2 ⊢; linarith
    · rw [abs_of_pos hωy_pos]; dsimp only [CB]
      have hqp_nn : 0 ≤ qp * ωp := mul_nonneg (by linarith) hωp_pos.le
      linarith
  set CR : ℝ := ωx + ωy + qp * ωp + CB
  have hCR_pos : 0 < CR := by positivity
  have hA0_bdd : ‖mA0 ωx ωy‖ ≤ ωx + ωy := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [mA0, Real.norm_eq_abs, abs_zero, abs_neg, abs_of_pos hωx_pos, abs_of_pos hωy_pos] <;>
      linarith
  have hrem_bdd : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc qm qp, ∀ t : ℝ, ‖remA ωx ωy α q t‖ ≤ CR := by
    intro α hα q hq t
    have hq_nn : 0 ≤ q := by linarith [hq.1, hqm_gt1]
    have h1a : (1 : ℝ) ≤ 1 + α ^ 2 := by nlinarith
    have hcoef : |-(1 / (1 + α ^ 2))| ≤ 1 := by
      rw [abs_neg, abs_of_pos (by positivity)]; exact div_le_one_of_le₀ h1a (by positivity)
    dsimp only [remA]
    rw [norm_smul, Real.norm_eq_abs]
    have hC : ‖(q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne‖ ≤ qp * ωp := by
      rw [norm_smul, norm_mOne, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ q * (2 * Ω))]
      have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ q * (2 * Ω))
        (Real.abs_cos_le_one (2 * Real.sqrt (ωx * ωy) * t))
      have h2 : q * (2 * Ω) ≤ qp * ωp := by dsimp only [ωp]; nlinarith [hq.2]
      dsimp only [Ω] at h1 h2 ⊢; linarith
    have hB : ‖α • B1Mat ωx ωy q t‖ ≤ CB := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα.1]
      calc α * ‖B1Mat ωx ωy q t‖ ≤ 1 * CB := mul_le_mul hα.2 (hB1_bdd q hq t) (norm_nonneg _) zero_le_one
        _ = CB := one_mul CB
    have htri : ‖mA0 ωx ωy + (q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne +
        α • B1Mat ωx ωy q t‖ ≤ CR := by
      have t1 := norm_add_le (mA0 ωx ωy + (q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne)
        (α • B1Mat ωx ωy q t)
      have t2 := norm_add_le (mA0 ωx ωy) ((q * (2 * Real.sqrt (ωx * ωy)) * Real.cos (2 * Real.sqrt (ωx * ωy) * t)) • mOne)
      dsimp only [CR]; linarith
    exact (mul_le_mul hcoef htri (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  set CG : ℝ := 4 * CE ^ 2 * (CB + CR)
  have hCG_pos : 0 < CG := by positivity
  have hG_bdd : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc qm qp, ∀ t : ℝ, ‖G α q t‖ ≤ α * CG := by
    intro α hα q hq t
    dsimp only [G]
    have hmid : ‖α • B1Mat ωx ωy q t + (α ^ 2) • remA ωx ωy α q t‖ ≤ α * (CB + CR) := by
      calc ‖α • B1Mat ωx ωy q t + (α ^ 2) • remA ωx ωy α q t‖
          ≤ ‖α • B1Mat ωx ωy q t‖ + ‖(α ^ 2) • remA ωx ωy α q t‖ := norm_add_le _ _
        _ = α * ‖B1Mat ωx ωy q t‖ + α ^ 2 * ‖remA ωx ωy α q t‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hα.1, abs_of_nonneg (sq_nonneg α)]
        _ ≤ α * CB + α * CR := by
            have h1 := mul_le_mul_of_nonneg_left (hB1_bdd q hq t) hα.1
            have h2 : α ^ 2 * ‖remA ωx ωy α q t‖ ≤ α * CR := by
              have ha2 : α ^ 2 ≤ α := by nlinarith [hα.1, hα.2]
              exact mul_le_mul ha2 (hrem_bdd α hα q hq t) (norm_nonneg _) hα.1
            linarith
        _ = α * (CB + CR) := by ring
    have hE1 : ‖E0 ωx ωy (-t)‖ ≤ CE := hE0_bdd (-t)
    have hE2 : ‖E0 ωx ωy t‖ ≤ CE := hE0_bdd t
    have hstep1 : ‖mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy q t + α ^ 2 • remA ωx ωy α q t)‖ ≤
        2 * CE * (α * (CB + CR)) := by
      calc ‖mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy q t + α ^ 2 • remA ωx ωy α q t)‖
          ≤ 2 * ‖E0 ωx ωy (-t)‖ * ‖α • B1Mat ωx ωy q t + α ^ 2 • remA ωx ωy α q t‖ := norm_mMul_le_two _ _
        _ ≤ 2 * CE * (α * (CB + CR)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE1 (by norm_num)) hmid (norm_nonneg _) (by positivity)
    calc ‖mMul (mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy q t + α ^ 2 • remA ωx ωy α q t)) (E0 ωx ωy t)‖
        ≤ 2 * ‖mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy q t + α ^ 2 • remA ωx ωy α q t)‖ * ‖E0 ωx ωy t‖ :=
          norm_mMul_le_two _ _
      _ ≤ 2 * (2 * CE * (α * (CB + CR))) * CE :=
          mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) hE2 (norm_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hCE_pos.le)
              (mul_nonneg hα.1 (add_nonneg hCB_pos.le hCR_pos.le))))
      _ = α * CG := by dsimp only [CG]; ring
  have hG_joint_cont : ∀ α : ℝ, Continuous (fun p : ℝ × ℝ => G α p.1 p.2) := fun α => by
    have hmid : Continuous (fun p : ℝ × ℝ => α • B1Mat ωx ωy p.1 p.2 + (α ^ 2) • remA ωx ωy α p.1 p.2) :=
      ((B1Mat_continuous ωx ωy).const_smul α).add ((remA_continuous ωx ωy α).const_smul (α ^ 2))
    exact mMul_continuous
      (mMul_continuous ((E0_continuous ωx ωy).comp (continuous_neg.comp continuous_snd)) hmid)
      ((E0_continuous ωx ωy).comp continuous_snd)
  set CM1 : ℝ := 4 * CE ^ 2 * CB * Tp
  have hM1_bdd : ∀ q ∈ Set.Icc qm qp, ‖(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖ ≤ CM1 := fun q hq => by
    rw [← first_order_monodromy_integral hωx_pos hωy_pos q, norm_neg]
    have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) Tp,
        ‖mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)‖ ≤ 4 * CE ^ 2 * CB := fun t _ => by
      have h1 : ‖mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)‖ ≤ 2 * CE * CB :=
        (norm_mMul_le_two _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hE0_bdd (-t)) (by norm_num)) (hB1_bdd q hq t)
            (norm_nonneg _) (by positivity))
      calc ‖mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)‖
          ≤ 2 * ‖mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)‖ * ‖E0 ωx ωy t‖ := norm_mMul_le_two _ _
        _ ≤ 2 * (2 * CE * CB) * CE :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hE0_bdd t) (norm_nonneg _) (by positivity)
        _ = 4 * CE ^ 2 * CB := by ring
    simpa [sub_zero, abs_of_pos hTp_pos, CM1] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  set CErr : ℝ := 4 * CE ^ 2 * CR * Tp + (2 * CG * Tp) ^ 2 * Real.exp (2 * CG * Tp)
  have hCErr_pos : 0 < CErr := by positivity
  have herr_bdd : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ Set.Icc qm qp,
      ‖(picardSol (G α q) Tp - mOne) - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖ ≤ α ^ 2 * CErr := by
    intro α hα q hq
    have hGq_cont : Continuous (G α q) := by
      have hmid : Continuous (fun t : ℝ => α • B1Mat ωx ωy q t + (α ^ 2) • remA ωx ωy α q t) :=
        (((B1Mat_continuous ωx ωy).comp (continuous_const.prodMk continuous_id)).const_smul α).add
          (((remA_continuous ωx ωy α).comp (continuous_const.prodMk continuous_id)).const_smul (α ^ 2))
      exact mMul_continuous (mMul_continuous ((E0_continuous ωx ωy).comp continuous_neg) hmid) (E0_continuous ωx ωy)
    have hpic := norm_picardSol_sub_first_order hGq_cont (mul_nonneg hα.1 hCG_pos.le) (hG_bdd α hα q hq) Tp
    rw [abs_of_pos hTp_pos] at hpic
    have hP1 : picardTerm (G α q) 1 Tp - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2) =
        (α ^ 2) • ∫ t in (0 : ℝ)..Tp, mMul (mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)) (E0 ωx ωy t) := by
      dsimp only [picardTerm]
      simp_rw [mMul_one]
      have hsplit : (fun t => G α q t) = fun t =>
          α • mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t) +
          (α ^ 2) • mMul (mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)) (E0 ωx ωy t) := by
        ext t; dsimp only [G]
        rw [mMul_add, add_mMul, mMul_smul, smul_mMul, mMul_smul, smul_mMul]
      have hcB : Continuous (fun t => α • mMul (mMul (E0 ωx ωy (-t)) (B1Mat ωx ωy q t)) (E0 ωx ωy t)) :=
        (mMul_continuous
          (mMul_continuous ((E0_continuous ωx ωy).comp continuous_neg)
            ((B1Mat_continuous ωx ωy).comp (continuous_const.prodMk continuous_id)))
          (E0_continuous ωx ωy)).const_smul α
      have hcR : Continuous (fun t => (α ^ 2) • mMul (mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)) (E0 ωx ωy t)) :=
        (mMul_continuous
          (mMul_continuous ((E0_continuous ωx ωy).comp continuous_neg)
            ((remA_continuous ωx ωy α).comp (continuous_const.prodMk continuous_id)))
          (E0_continuous ωx ωy)).const_smul (α ^ 2)
      rw [hsplit, intervalIntegral.integral_add (hcB.intervalIntegrable _ _) (hcR.intervalIntegrable _ _),
        intervalIntegral.integral_smul, intervalIntegral.integral_smul,
        ← first_order_monodromy_integral hωx_pos hωy_pos q, neg_neg]
      abel
    have hP1_norm : ‖picardTerm (G α q) 1 Tp - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖ ≤
        α ^ 2 * (4 * CE ^ 2 * CR * Tp) := by
      rw [hP1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) Tp,
          ‖mMul (mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)) (E0 ωx ωy t)‖ ≤ 4 * CE ^ 2 * CR := fun t _ => by
        have h1 : ‖mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)‖ ≤ 2 * CE * CR :=
          (norm_mMul_le_two _ _).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left (hE0_bdd (-t)) (by norm_num)) (hrem_bdd α hα q hq t)
              (norm_nonneg _) (by positivity))
        calc ‖mMul (mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)) (E0 ωx ωy t)‖
            ≤ 2 * ‖mMul (E0 ωx ωy (-t)) (remA ωx ωy α q t)‖ * ‖E0 ωx ωy t‖ := norm_mMul_le_two _ _
          _ ≤ 2 * (2 * CE * CR) * CE :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (hE0_bdd t) (norm_nonneg _) (by positivity)
          _ = 4 * CE ^ 2 * CR := by ring
      simpa [sub_zero, abs_of_pos hTp_pos] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have htri : ‖(picardSol (G α q) Tp - mOne) - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖ ≤
        ‖picardSol (G α q) Tp - mOne - picardTerm (G α q) 1 Tp‖ +
        ‖picardTerm (G α q) 1 Tp - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖ := by
      have heq : (picardSol (G α q) Tp - mOne) - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2) =
          (picardSol (G α q) Tp - mOne - picardTerm (G α q) 1 Tp) +
          (picardTerm (G α q) 1 Tp - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)) := by abel
      rw [heq]; exact norm_add_le _ _
    have hexp_le : Real.exp (2 * (α * CG) * Tp) ≤ Real.exp (2 * CG * Tp) :=
      Real.exp_le_exp.mpr (by
        have h1 : α * CG ≤ 1 * CG := mul_le_mul_of_nonneg_right hα.2 hCG_pos.le
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hTp_pos.le)
    have hpic' : (2 * (α * CG) * Tp) ^ 2 * Real.exp (2 * (α * CG) * Tp) ≤
        α ^ 2 * ((2 * CG * Tp) ^ 2 * Real.exp (2 * CG * Tp)) := by
      have : (2 * (α * CG) * Tp) ^ 2 = α ^ 2 * (2 * CG * Tp) ^ 2 := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)) (sq_nonneg α)
    calc ‖(picardSol (G α q) Tp - mOne) - α • -(fun i j => suhlMonodromyM1 ωx ωy q i j : M2)‖
        ≤ α ^ 2 * ((2 * CG * Tp) ^ 2 * Real.exp (2 * CG * Tp)) + α ^ 2 * (4 * CE ^ 2 * CR * Tp) :=
          htri.trans (add_le_add (hpic.trans hpic') hP1_norm)
      _ = α ^ 2 * CErr := by dsimp only [CErr]; ring
  set Cdet : ℝ := 4 * CM1 * CErr + 2 * CErr ^ 2
  have hCdet_pos : 0 < Cdet := by positivity
  set margin : ℝ := min (suhlMonodromyM1 ωx ωy qm).det (-(suhlMonodromyM1 ωx ωy qp).det)
  have hmargin_pos : 0 < margin := lt_min hdet_qm_pos (neg_pos.mpr hdet_qp_neg)
  set α : ℝ := min 1 (margin / (2 * Cdet))
  have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hmargin_pos (by positivity))
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα_pos.le, hα_le1⟩
  have hα_small : α * Cdet < margin := by
    have h1 : α ≤ margin / (2 * Cdet) := min_le_right _ _
    have h2 : α * Cdet ≤ margin / 2 := by
      calc α * Cdet ≤ margin / (2 * Cdet) * Cdet := mul_le_mul_of_nonneg_right h1 hCdet_pos.le
        _ = margin / 2 := by field_simp [hCdet_pos.ne']
    linarith
  have hdet_approx : ∀ q ∈ Set.Icc qm qp,
      |mDet (picardSol (G α q) Tp - mOne) - α ^ 2 * (suhlMonodromyM1 ωx ωy q).det| ≤ α ^ 3 * Cdet := by
    intro q hq
    set M : M2 := -(fun i j => suhlMonodromyM1 ωx ωy q i j)
    set E : M2 := (picardSol (G α q) Tp - mOne) - α • M
    have hdecomp : picardSol (G α q) Tp - mOne = α • M + E := by dsimp only [E]; abel
    have hMdet : mDet M = (suhlMonodromyM1 ωx ωy q).det := by
      rw [← hmDet_M1 q]; dsimp only [M, mDet]; simp
    have hMnorm : ‖M‖ ≤ CM1 := by dsimp only [M]; rw [norm_neg]; exact hM1_bdd q hq
    have hEnorm : ‖E‖ ≤ α ^ 2 * CErr := herr_bdd α hα_mem q hq
    rw [hdecomp, ← hMdet]
    have hpert := det_perturb_bound M E hα_pos.le
    have h4 : 4 * α * ‖M‖ * ‖E‖ ≤ 4 * α * CM1 * (α ^ 2 * CErr) := by
      have hA : 4 * α * ‖M‖ ≤ 4 * α * CM1 := mul_le_mul_of_nonneg_left hMnorm (by positivity)
      exact mul_le_mul hA hEnorm (norm_nonneg _) (by positivity)
    have h2 : 2 * ‖E‖ ^ 2 ≤ 2 * (α ^ 2 * CErr) ^ 2 := by
      have : ‖E‖ ^ 2 ≤ (α ^ 2 * CErr) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hEnorm 2
      linarith
    have hfinal : 4 * α * CM1 * (α ^ 2 * CErr) + 2 * (α ^ 2 * CErr) ^ 2 ≤ α ^ 3 * Cdet := by
      have heq : 4 * α * CM1 * (α ^ 2 * CErr) + 2 * (α ^ 2 * CErr) ^ 2 =
          α ^ 3 * (4 * CM1 * CErr + 2 * α * CErr ^ 2) := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hα_pos.le 3)
      have h2a : 2 * α * CErr ^ 2 ≤ 2 * CErr ^ 2 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hα_le1 (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg CErr)
      have hCdet_eq : Cdet = 4 * CM1 * CErr + 2 * CErr ^ 2 := rfl
      linarith [h2a, hCdet_eq]
    linarith [hpert, h4, h2, hfinal]
  have hf_qm_pos : 0 < mDet (picardSol (G α qm) Tp - mOne) := by
    have h1 := (abs_le.mp (hdet_approx qm ⟨le_rfl, hqm_lt_qp.le⟩)).1
    have h2 : margin ≤ (suhlMonodromyM1 ωx ωy qm).det := min_le_left _ _
    have h3 : α ^ 3 * Cdet < α ^ 2 * margin := by
      have : α ^ 3 * Cdet = α ^ 2 * (α * Cdet) := by ring
      rw [this]; exact mul_lt_mul_of_pos_left hα_small (sq_pos_of_pos hα_pos)
    have h4 : α ^ 2 * margin ≤ α ^ 2 * (suhlMonodromyM1 ωx ωy qm).det :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
    linarith
  have hf_qp_neg : mDet (picardSol (G α qp) Tp - mOne) < 0 := by
    have h1 := (abs_le.mp (hdet_approx qp ⟨hqm_lt_qp.le, le_rfl⟩)).2
    have h2 : margin ≤ -(suhlMonodromyM1 ωx ωy qp).det := min_le_right _ _
    have h3 : α ^ 3 * Cdet < α ^ 2 * margin := by
      have : α ^ 3 * Cdet = α ^ 2 * (α * Cdet) := by ring
      rw [this]; exact mul_lt_mul_of_pos_left hα_small (sq_pos_of_pos hα_pos)
    have h4 : α ^ 2 * margin ≤ α ^ 2 * -(suhlMonodromyM1 ωx ωy qp).det :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
    linarith
  have hf_cont : ContinuousOn (fun q => mDet (picardSol (G α q) Tp - mOne)) (Set.Icc qm qp) := by
    have hY_cont := picardSol_continuousOn_param hTp_pos.le (mul_nonneg hα_pos.le hCG_pos.le)
      (hG_joint_cont α) (hG_bdd α hα_mem)
    have hsub : ContinuousOn (fun q => picardSol (G α q) Tp - mOne) (Set.Icc qm qp) :=
      hY_cont.sub continuousOn_const
    have hdet_cont : Continuous mDet := by
      have h00 : Continuous (fun M : M2 => M 0 0) := (continuous_apply 0).comp (continuous_apply 0)
      have h01 : Continuous (fun M : M2 => M 0 1) := (continuous_apply 1).comp (continuous_apply 0)
      have h10 : Continuous (fun M : M2 => M 1 0) := (continuous_apply 0).comp (continuous_apply 1)
      have h11 : Continuous (fun M : M2 => M 1 1) := (continuous_apply 1).comp (continuous_apply 1)
      exact (h00.mul h11).sub (h01.mul h10)
    exact hdet_cont.continuousOn.comp hsub (fun _ _ => Set.mem_univ _)
  obtain ⟨qstar, hqstar_mem, hqstar_det⟩ :=
    intermediate_value_Icc' hqm_lt_qp.le hf_cont ⟨hf_qp_neg.le, hf_qm_pos.le⟩
  obtain ⟨v0, hv0_ne, hv0_ker⟩ := exists_nonzero_ker_of_det_zero hqstar_det
  have hY_Tp_v0 : mMulVec (picardSol (G α qstar) Tp) v0 = v0 := by
    ext i
    have hi := congrFun hv0_ker i
    fin_cases i
    · simp only [mMulVec, Pi.sub_apply, mOne, Pi.zero_apply] at hi ⊢
      simp at hi ⊢; linarith
    · simp only [mMulVec, Pi.sub_apply, mOne, Pi.zero_apply] at hi ⊢
      simp at hi ⊢; linarith
  set hp : ℝ := α * qstar * ωp / γ0
  have hqstar_pos : 0 < qstar := lt_trans (by norm_num : (0 : ℝ) < 1) (lt_of_lt_of_le hqm_gt1 hqstar_mem.1)
  have hhp_pos : 0 < hp := by positivity
  have hratio_gt1 : 1 < γ0 * hp / (α * ωp) := by
    have : γ0 * hp / (α * ωp) = qstar := by dsimp only [hp]; field_simp [hγ0.ne', hα_pos.ne', hωp_pos.ne']
    rw [this]; exact lt_of_lt_of_le hqm_gt1 hqstar_mem.1
  have hratio_le : γ0 * hp / (α * ωp) ≤ qp := by
    have : γ0 * hp / (α * ωp) = qstar := by dsimp only [hp]; field_simp [hγ0.ne', hα_pos.ne', hωp_pos.ne']
    rw [this]; exact hqstar_mem.2
  have hGqstar_cont : Continuous (G α qstar) := (hG_joint_cont α).comp (continuous_const.prodMk continuous_id)
  let Φ : ℝ → M2 := fun t => mMul (E0 ωx ωy t) (picardSol (G α qstar) t)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (mMul (fullA ωx ωy α qstar t) (Φ t)) t := by
    intro t
    have hE := E0_hasDerivAt hωx_pos hωy_pos t
    have hY := picardSol_hasDerivAt hGqstar_cont (mul_nonneg hα_pos.le hCG_pos.le) (hG_bdd α hα_mem qstar hqstar_mem) t
    have hm := mMul_hasDerivAt hE hY
    convert hm using 1
    dsimp only [Φ, G]
    have hinv := (E0_mul_neg hωx_pos hωy_pos t).1
    rw [fullA_decomp ωx ωy α qstar t, add_mMul, add_mMul]
    have h1 : mMul (E0 ωx ωy t)
        (mMul (mMul (mMul (E0 ωx ωy (-t)) (α • B1Mat ωx ωy qstar t + α ^ 2 • remA ωx ωy α qstar t))
          (E0 ωx ωy t)) (picardSol (G α qstar) t)) =
        mMul (α • B1Mat ωx ωy qstar t + α ^ 2 • remA ωx ωy α qstar t)
          (mMul (E0 ωx ωy t) (picardSol (G α qstar) t)) := by
      rw [← mMul_assoc, ← mMul_assoc, ← mMul_assoc, hinv, one_mMul, mMul_assoc]
    rw [h1, add_mMul, mMul_assoc]
    abel
  let m : ℝ → Fin 2 → ℝ := fun t => mMulVec (Φ t) v0
  have hm_deriv : ∀ t : ℝ, HasDerivAt m (mMulVec (fullA ωx ωy α qstar t) (m t)) t := by
    intro t
    rw [hasDerivAt_pi_iff]; intro i
    have h0 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp (hΦ_deriv t)) i)) 0
    have h1 := (hasDerivAt_pi_iff.mp ((hasDerivAt_pi_iff.mp (hΦ_deriv t)) i)) 1
    convert (h0.mul_const (v0 0)).add (h1.mul_const (v0 1)) using 1
    · ext s; rfl
    · simp only [m, mMulVec, mMul]; ring
  have hm0 : m 0 = v0 := by
    ext i; fin_cases i <;> simp [m, Φ, mMulVec, mMul, E0_zero, picardSol_zero, mOne]
  have hmTp : m Tp = -v0 := by
    have h1 : Φ Tp = -picardSol (G α qstar) Tp := by
      dsimp only [Φ]; rw [E0_Tp hωx_pos hωy_pos]
      ext i j; fin_cases i <;> simp [mMul, mOne]
    have h2 : m Tp = -mMulVec (picardSol (G α qstar) Tp) v0 := by
      ext i; simp [m, h1, mMulVec]; ring
    rw [h2, hY_Tp_v0]
  have hfullA_per : ∀ t : ℝ, fullA ωx ωy α qstar (t + Tp) = fullA ωx ωy α qstar t := fun t => by
    dsimp only [fullA]
    have hcos : Real.cos (2 * Real.sqrt (ωx * ωy) * (t + Tp)) = Real.cos (2 * Real.sqrt (ωx * ωy) * t) := by
      have harg : 2 * Real.sqrt (ωx * ωy) * (t + Tp) = 2 * Real.sqrt (ωx * ωy) * t + 2 * Real.pi := by
        dsimp only [Tp]; field_simp [hΩ_pos.ne']; ring
      rw [harg, Real.cos_add_two_pi]
    rw [hcos]
  have hfullA_bdd : ∀ t : ℝ, ‖fullA ωx ωy α qstar t‖ ≤ (ωx + ωy) + CB + CR := fun t => by
    rw [fullA_decomp]
    have t1 := norm_add_le (mA0 ωx ωy + α • B1Mat ωx ωy qstar t) (α ^ 2 • remA ωx ωy α qstar t)
    have t2 := norm_add_le (mA0 ωx ωy) (α • B1Mat ωx ωy qstar t)
    have h1 : ‖α • B1Mat ωx ωy qstar t‖ ≤ CB := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα_pos.le]
      exact (mul_le_mul hα_le1 (hB1_bdd qstar hqstar_mem t) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have h2 : ‖α ^ 2 • remA ωx ωy α qstar t‖ ≤ CR := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg α)]
      exact (mul_le_mul (by nlinarith [hα_pos, hα_le1] : α ^ 2 ≤ 1)
        (hrem_bdd α hα_mem qstar hqstar_mem t) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    linarith [hA0_bdd]
  have hm_anti : ∀ t : ℝ, m (t + Tp) = -m t := by
    let g : ℝ → Fin 2 → ℝ := fun t => m (t + Tp) + m t
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [zero_add, hmTp, hm0, neg_add_cancel]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (mMulVec (fullA ωx ωy α qstar t) (g t)) t := fun t => by
      have h1 : HasDerivAt (fun s => m (s + Tp)) (mMulVec (fullA ωx ωy α qstar (t + Tp)) (m (t + Tp))) t := by
        rw [hasDerivAt_pi_iff]; intro i
        have hi := (hasDerivAt_pi_iff.mp (hm_deriv (t + Tp))) i
        have hsh : HasDerivAt (fun s : ℝ => s + Tp) 1 t := by
          simpa using (hasDerivAt_id t).add_const Tp
        have hc := hi.comp t hsh
        simpa [Function.comp_def, mul_one] using hc
      rw [hfullA_per t] at h1
      convert h1.add (hm_deriv t) using 1
      ext i; simp [g, mMulVec]; ring
    have hg_zero := linear_ode_unique_zero (by positivity) hfullA_bdd hg0 hg_deriv
    intro t
    exact eq_neg_of_add_eq_zero_left (hg_zero t)
  have hLLG : ∀ t : ℝ,
      (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv m t) +
        (Matrix.diagonal ![ωx, ωy] + (γ0 * hp * Real.cos (ωp * t)) • 1).mulVec (m t) = 0 := by
    intro t
    rw [(hm_deriv t).deriv]
    have hgp : γ0 * hp = α * qstar * ωp := by dsimp only [hp]; field_simp [hγ0.ne']
    rw [hgp]
    exact llg_mat_identity ωx ωy α qstar t (m t)
  have hA_smooth : ∀ (i j : Fin 2), ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => fullA ωx ωy α qstar t i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [fullA, mMul, mPauliJ, mOne, mDiag, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, zero_add, neg_zero] <;>
      fun_prop
  have hm_diff : Differentiable ℝ m := fun t => (hm_deriv t).differentiableAt
  have hderiv_eq : deriv m = fun t => mMulVec (fullA ωx ωy α qstar t) (m t) :=
    funext fun t => (hm_deriv t).deriv
  have hm_contDiff_nat : ∀ k : ℕ, ContDiff ℝ k m := by
    intro k
    induction k with
    | zero => exact contDiff_zero.mpr hm_diff.continuous
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨hm_diff, fun h => absurd h (by simp), ?_⟩
      rw [hderiv_eq, contDiff_pi]
      intro i
      have hi0 : ContDiff ℝ k (fun t => fullA ωx ωy α qstar t i 0) :=
        (hA_smooth i 0).of_le (by exact_mod_cast le_top)
      have hi1 : ContDiff ℝ k (fun t => fullA ωx ωy α qstar t i 1) :=
        (hA_smooth i 1).of_le (by exact_mod_cast le_top)
      have hm0_cd : ContDiff ℝ k (fun t => m t 0) := contDiff_pi.mp ih 0
      have hm1_cd : ContDiff ℝ k (fun t => m t 1) := contDiff_pi.mp ih 1
      exact (hi0.mul hm0_cd).add (hi1.mul hm1_cd)
  have hm_smooth : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_infty.mpr hm_contDiff_nat
  refine ⟨α, ωp, hp, m, hα_pos, rfl, hhp_pos, hratio_gt1, hratio_le,
    ⟨0, by rwa [hm0]⟩, fun t => by rw [hTp_eq]; exact hm_anti t,
    hm_smooth, hLLG⟩

/-- **Theorem 4, Part 2 (Unconditional Sharpness Existence Proof)**:
For EVERY `γ₀ > 0` and EVERY `ε > 0`, there exist `0 < ω_y < ω_x`, `0 < α`,
`ω_p = 2 √(ω_x ω_y)`, `0 < h_p` with `γ₀ h_p / (α ω_p) < 1 + ε`, and an **EXACT smooth
nontrivial `T_p`-antiperiodic solution `m : ℝ → Fin 2 → ℝ`** of the damped linearized LLG equation
`(J + α I) m'(t) + (diag(ω_x, ω_y) + γ₀ h_p cos(ω_p t) I) m(t) = 0` on all of `ℝ`! -/
theorem thm4_part2_sharpness_existence {γ0 : ℝ} (hγ0 : 0 < γ0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (ωx ωy α ωp hp : ℝ) (m : ℝ → Fin 2 → ℝ),
        0 < ωy ∧ ωy < ωx ∧ 0 < α ∧ ωp = 2 * Real.sqrt (ωx * ωy) ∧ 0 < hp ∧
        1 < γ0 * hp / (α * ωp) ∧ γ0 * hp / (α * ωp) < 1 + ε ∧
        (∃ t : ℝ, m t ≠ 0) ∧
        (∀ t : ℝ, m (t + 2 * Real.pi / ωp) = -m t) ∧
        ContDiff ℝ (⊤ : ℕ∞) m ∧
        (∀ t : ℝ,
          (pauliJ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec (deriv m t) +
            (Matrix.diagonal ![ωx, ωy] + (γ0 * hp * Real.cos (ωp * t)) • 1).mulVec (m t) = 0) := by
  intro ε hε
  set ωx : ℝ := 1
  set ωy : ℝ := min (1 / 2 : ℝ) (ε / (ε + 8))
  have hωy_pos : 0 < ωy := lt_min (by norm_num) (div_pos hε (by linarith))
  have hωy_le_half : ωy ≤ 1 / 2 := min_le_left _ _
  have hωy_lt_ωx : ωy < ωx := by dsimp only [ωx]; linarith
  set q0 : ℝ := (ωx + ωy) / (ωx - ωy)
  have hq0_gt1 : 1 < q0 := by dsimp only [q0]; rw [one_lt_div (by linarith)]; linarith
  have hq0_lt : q0 < 1 + ε / 2 := by
    have hωy_le : ωy ≤ ε / (ε + 8) := min_le_right _ _
    have h1 : q0 - 1 = 2 * ωy / (1 - ωy) := by dsimp only [q0, ωx]; field_simp [(by linarith : 1 - ωy ≠ 0)]; ring
    have h2 : 2 * ωy / (1 - ωy) ≤ 4 * ωy := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hωy_le_half, hωy_pos]
    have h3 : 4 * ωy < ε / 2 := by
      have h4 : 4 * (ε / (ε + 8)) < ε / 2 := by
        rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith
    linarith
  set δ : ℝ := min ((q0 - 1) / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  set qm : ℝ := q0 - δ
  set qp : ℝ := q0 + δ
  have hqm_gt1 : 1 < qm := by dsimp only [qm, δ]; linarith [min_le_left ((q0 - 1) / 2) (ε / 2)]
  have hqm_lt_qp : qm < qp := by dsimp only [qm, qp]; linarith
  have hqp_lt : qp < 1 + ε := by dsimp only [qp, δ]; linarith [min_le_right ((q0 - 1) / 2) (ε / 2)]
  have hdet_formula := (Theorem4.thm4_part2_monodromy_sharpness hωy_pos hωy_lt_ωx).1
  have hdet_qm_pos : 0 < (suhlMonodromyM1 ωx ωy qm).det := by
    rw [hdet_formula qm]
    have h1 : 0 < qm * (ωx - ωy) := mul_pos (by linarith) (by linarith)
    have h2 : qm * (ωx - ωy) < ωx + ωy := by
      have : qm < (ωx + ωy) / (ωx - ωy) := by dsimp only [qm, q0]; linarith
      exact (lt_div_iff₀ (by linarith)).mp this
    have h3 : 0 < (ωx + ωy) ^ 2 - qm ^ 2 * (ωx - ωy) ^ 2 := by nlinarith
    exact mul_pos (by positivity) h3
  have hdet_qp_neg : (suhlMonodromyM1 ωx ωy qp).det < 0 := by
    rw [hdet_formula qp]
    have h2 : ωx + ωy < qp * (ωx - ωy) := by
      have : (ωx + ωy) / (ωx - ωy) < qp := by dsimp only [qp, q0]; linarith
      exact (div_lt_iff₀ (by linarith)).mp this
    have h3 : (ωx + ωy) ^ 2 - qp ^ 2 * (ωx - ωy) ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) h3
  obtain ⟨α, ωp, hp, m, hα, hωp, hhp, hgt1, hle, hnt, hanti, hsmooth, hLLG⟩ :=
    sharpness_of_params hγ0 hωy_pos hωy_lt_ωx hqm_gt1 hqm_lt_qp hdet_qm_pos hdet_qp_neg
  exact ⟨ωx, ωy, α, ωp, hp, m, hωy_pos, hωy_lt_ωx, hα, hωp, hhp, hgt1, hle.trans_lt hqp_lt,
    hnt, hanti, hsmooth, hLLG⟩

end MagnonLaws.Theorem4Sharpness
