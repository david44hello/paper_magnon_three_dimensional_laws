-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import MagnonLaws.Proofs.Theorem4Jacobi

/-!
# Supporting Harmonic and Algebraic Lemmas for Theorem 4 (`thm:suhl`)

Provides the harmonic-level and algebraic core used by `Theorem4TimeDomain.lean` and
`Theorem4Sharpness.lean` to prove the 2 compared public theorems of Theorem 4, Part 2 in
`RegistryChallenge.lean`, together with supporting conditional/algebraic lemmas for Parts 1, 3,
and 4 that lie outside the 2-theorem compared challenge (using only Lean's three standard axioms):
1. Part 1 (supporting differential-inequality lemma): for any `E : ℝ → ℝ` (`E ≥ 0`) obeying
   `E'(t) ≤ -(γ + Φ'(t)) E(t)` with bounded `Φ`, `E(t) ≤ e^{2 M} E(0) e^{-γ t} → 0`.
2. Part 2 (harmonic telescoping & monodromy core for the 2 compared theorems of Eq. `(6.3)`):
   Positive-frequency telescoping of the half-integer Fourier mode equations (`n = 0..N`, `N → ∞`)
   proves the all-harmonic identity
   `∑'_{n : ℕ} (n + 1/2) ω_p Re ⟨c_n, D_α c_n⟩ = -(1/2) Im ⟨c_0, F c_{-1}⟩`,
   yielding the strict bound `α_min ω_p / γ₀ < hpInf` (invoked from the time domain in
   `Theorem4TimeDomain.lean`), together with the exact monodromy perturbation matrix `M₁(q)`
   (`det M₁(q) = (π²/(4 ω_x ω_y))((ω_x + ω_y)² - q² (ω_x - ω_y)²)`, `∂_q det M₁(q₀) < 0`)
   used in `Theorem4Sharpness.lean` to construct smooth nontrivial antiperiodic solutions.
3. Part 3 (supporting harmonic-mode lemmas for Eqs. `(6.4)`–`(6.5)`): conditional deductions
   combining angular-momentum harmonic balance with the `Theorem4Jacobi` bounds
   `C_ell < 2.202531` and `C_alp < 0.721085` (outside the 2-theorem compared challenge).
4. Part 4 (supporting algebraic RWA `(2, 0)` and waveform floor lemmas; outside the 2-theorem
   compared challenge).
-/

@[expose] public section

noncomputable section

namespace MagnonLaws.Theorem4

open Filter Topology

/-! ### Part 1: All-Amplitude Circular-Symmetry Exponential-Decay No-Go -/

/-- **Theorem 4, Part 1 (All-Amplitude Circular-Symmetry No-Go)**:
Let `E : ℝ → ℝ` be differentiable and nonnegative, let `Φ : ℝ → ℝ` be differentiable and bounded
(`|Φ t| ≤ M` for all `t`, e.g. `Φ(t) = (2 α γ₀ / (1 + α²)) ∫_0^t h_p(s) ds` for periodic zero-mean
`h_p`), and let `γ = 2 α ω_min / (1 + α²) > 0`. If
`E'(t) ≤ -(γ + Φ'(t)) * E(t)` for all `t ≥ 0`, then
`E(t) ≤ Real.exp (2 * M) * E(0) * Real.exp (-γ * t)` for all `t ≥ 0`, and `E(t) → 0` as `t → ∞`. -/
theorem thm4_part1_circular_nogo
    {E Φ Φ' : ℝ → ℝ} {γ M : ℝ}
    (hγ : 0 < γ) (_hM : 0 ≤ M)
    (hE_nn : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hE_diff : ∀ t, DifferentiableAt ℝ E t)
    (hΦ_deriv : ∀ t, HasDerivAt Φ (Φ' t) t)
    (hΦ_bdd : ∀ t, |Φ t| ≤ M)
    (hgronwall : ∀ t, 0 ≤ t → deriv E t ≤ -(γ + Φ' t) * E t) :
    (∀ t, 0 ≤ t → E t ≤ Real.exp (2 * M) * E 0 * Real.exp (-γ * t)) ∧
    Tendsto E atTop (𝓝 0) := by
  -- Define `G(t) = exp(Φ(t) + γ t) * E(t)` and show `G'(t) ≤ 0` for `t ≥ 0`!
  let G : ℝ → ℝ := fun t => Real.exp (Φ t + γ * t) * E t
  have hG_deriv : ∀ t : ℝ, HasDerivAt G
      (Real.exp (Φ t + γ * t) * (deriv E t + (γ + Φ' t) * E t)) t := by
    intro t
    have hlin : HasDerivAt (fun s => Φ s + γ * s) (Φ' t + γ) t := by
      have h1 : HasDerivAt (fun s => γ * s) γ t := by
        simpa using (hasDerivAt_id t).const_mul γ
      exact (hΦ_deriv t).add h1
    have hexp : HasDerivAt (fun s => Real.exp (Φ s + γ * s))
        (Real.exp (Φ t + γ * t) * (Φ' t + γ)) t :=
      (Real.hasDerivAt_exp _).comp t hlin
    have hmul := hexp.mul (hE_diff t).hasDerivAt
    convert hmul using 1; ring
  have hG_anti : AntitoneOn G (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hG_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hG_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hgronwall t (Set.mem_Ioi.mp ht).le])
  have hdecay : ∀ t, 0 ≤ t → E t ≤ Real.exp (2 * M) * E 0 * Real.exp (-γ * t) := by
    intro t ht
    have hle : G t ≤ G 0 := hG_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    dsimp only [G] at hle
    rw [mul_zero, add_zero] at hle
    have h1 : E t ≤ Real.exp (Φ 0 - Φ t - γ * t) * E 0 := by
      have hpos := Real.exp_pos (Φ t + γ * t)
      calc E t = Real.exp (-(Φ t + γ * t)) * (Real.exp (Φ t + γ * t) * E t) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-(Φ t + γ * t)) * (Real.exp (Φ 0) * E 0) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = Real.exp (Φ 0 - Φ t - γ * t) * E 0 := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hΦdiff : Φ 0 - Φ t ≤ 2 * M := by
      have h0 := (abs_le.mp (hΦ_bdd 0)).2
      have ht' := (abs_le.mp (hΦ_bdd t)).1
      linarith
    have hexp_le : Real.exp (Φ 0 - Φ t - γ * t) ≤ Real.exp (2 * M) * Real.exp (-γ * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc E t ≤ Real.exp (Φ 0 - Φ t - γ * t) * E 0 := h1
      _ ≤ (Real.exp (2 * M) * Real.exp (-γ * t)) * E 0 :=
          mul_le_mul_of_nonneg_right hexp_le (hE_nn 0 le_rfl)
      _ = Real.exp (2 * M) * E 0 * Real.exp (-γ * t) := by ring
  refine ⟨hdecay, ?_⟩
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono hE_nn)
    (eventually_ge_atTop (0 : ℝ) |>.mono hdecay) ?_
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-γ * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -γ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp h1
  simpa using tendsto_const_nhds.mul hexp0

/-! ### Part 2: Positive-Frequency Telescoping & Strict Threshold `‖h_p‖_∞ > α_min ω_p / γ₀` -/

section PositiveFreqTelescoping

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Reality norm preservation `‖c_{-1-n}‖ = ‖c_n‖`, derived from `hreal` and `hconj_norm`. -/
theorem real_norm_of_conj (S : HalfIntegerFloquetSolution ℋ) (n : ℤ) :
    ‖S.c (-1 - n)‖ = ‖S.c n‖ := by
  rw [S.hreal n, S.hconj_norm]

/-- Imaginary-part mode balance derived directly from the weak-form harmonic Floquet mode
equation `S.hmode_weak n ⟨S.c n, S.hc_mem n⟩` (eliminating Hermitian `h0Form` and self-adjoint `G`). -/
theorem mode_im_of_mode_eq (S : HalfIntegerFloquetSolution ℋ) (n : ℤ) :
    ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re +
      (1 / 2 : ℝ) * (inner ℂ (S.c n) (S.F (S.c (n - 1)))).im +
      (1 / 2 : ℝ) * (inner ℂ (S.c n) (S.F (S.c (n + 1)))).im = 0 := by
  have hH0_im : (S.h0Form ⟨S.c n, S.hc_mem n⟩ ⟨S.c n, S.hc_mem n⟩).im = 0 := by
    have hconj := S.hh0Form_herm ⟨S.c n, S.hc_mem n⟩ ⟨S.c n, S.hc_mem n⟩
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him; linarith
  have hG_im : (inner ℂ (S.c n) (S.G (S.c n))).im = 0 := by
    have hsymm : ∀ x y : ℋ, inner ℂ (S.G x) y = inner ℂ x (S.G y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.hG_sa
    have hconj : inner ℂ (S.c n) (S.G (S.c n)) = starRingEnd ℂ (inner ℂ (S.c n) (S.G (S.c n))) := by
      rw [inner_conj_symm, hsymm]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him; linarith
  have hD_im : (inner ℂ (S.c n) (S.Dα (S.c n))).im = 0 := by
    have hsymm : ∀ x y : ℋ, inner ℂ (S.Dα x) y = inner ℂ x (S.Dα y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.hDα_sa
    have hconj : inner ℂ (S.c n) (S.Dα (S.c n)) = starRingEnd ℂ (inner ℂ (S.c n) (S.Dα (S.c n))) := by
      rw [inner_conj_symm, hsymm]
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him; linarith
  have hinner := congrArg Complex.im (S.hmode_weak n ⟨S.c n, S.hc_mem n⟩)
  simp only [Complex.zero_im, map_add, inner_add_right, Complex.add_im, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    hH0_im, hG_im, hD_im] at hinner
  linarith

/-- Strictness support lemma derived directly from the weak-form `n = 1` harmonic Floquet
mode equation `S.hmode_weak 1 w` on the dense form domain `S.V` and real-conjugation symmetry:
if `c n = 0` for all `n ≥ 1`, then `F (c 0) = 0` and hence `F (c (-1)) = 0`. -/
theorem mode_n1_vanish_of_mode_eq (S : HalfIntegerFloquetSolution ℋ)
    (hvan : ∀ n : ℤ, 1 ≤ n → S.c n = 0) : S.F (S.c (-1)) = 0 := by
  have hc1 : S.c 1 = 0 := hvan 1 le_rfl
  have hc2 : S.c 2 = 0 := hvan 2 (by omega)
  have hmem1_zero : (⟨S.c 1, S.hc_mem 1⟩ : S.V) = 0 := Subtype.ext hc1
  have horthoV : ∀ w : ℋ, w ∈ (S.V : Set ℋ) → inner ℂ w (S.F (S.c 0)) = 0 := by
    intro w hw
    have heq := S.hmode_weak 1 ⟨w, hw⟩
    rw [hmem1_zero, S.hh0Form_zero_right, show (1 : ℤ) - 1 = 0 by omega,
      show (1 : ℤ) + 1 = 2 by omega, hc1, hc2, map_zero, map_zero, inner_zero_right,
      mul_zero, mul_zero, sub_zero, add_zero, zero_add, add_zero] at heq
    have hhalf : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp heq).resolve_left hhalf
  have hcont : Continuous (fun x : ℋ => inner ℂ x (S.F (S.c 0))) :=
    continuous_id.inner continuous_const
  have hall_zero : (fun x : ℋ => inner ℂ x (S.F (S.c 0))) = fun _ => (0 : ℂ) :=
    Continuous.ext_on S.hV_dense hcont continuous_const horthoV
  have hself : inner ℂ (S.F (S.c 0)) (S.F (S.c 0)) = 0 := congrFun hall_zero (S.F (S.c 0))
  have hFc0 : S.F (S.c 0) = 0 := inner_self_eq_zero.mp hself
  have hconj0 : S.conjOp 0 = 0 := by
    have hnorm : ‖S.conjOp 0‖ = 0 := by rw [S.hconj_norm, norm_zero]
    exact norm_eq_zero.mp hnorm
  have hcm1 : S.c (-1) = S.conjOp (S.c 0) := by simpa using S.hreal 0
  rw [hcm1, S.hF_conj, hFc0, hconj0]

/-- Exact finite-sum telescoping identity for `n = 0 .. N` on a `HalfIntegerFloquetSolution`:
every internal pump pair `(k, k+1)` cancels identically because `F` is Hermitian
(`Im ⟨c_k, F c_{k+1}⟩ + Im ⟨c_{k+1}, F c_k⟩ = 0`). -/
theorem positive_freq_finite_telescoping (S : HalfIntegerFloquetSolution ℋ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re) =
    -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im -
    (1 / 2 : ℝ) * (inner ℂ (S.c N) (S.F (S.c (N + 1)))).im := by
  have hF_symm : ∀ x y : ℋ, inner ℂ (S.F x) y = inner ℂ x (S.F y) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.hF_sa
  have him_antisymm : ∀ k : ℤ,
      (inner ℂ (S.c k) (S.F (S.c (k + 1)))).im +
      (inner ℂ (S.c (k + 1)) (S.F (S.c k))).im = 0 := by
    intro k
    have hconj : inner ℂ (S.c (k + 1)) (S.F (S.c k)) =
        starRingEnd ℂ (inner ℂ (S.c k) (S.F (S.c (k + 1)))) := by
      rw [← hF_symm (S.c (k + 1)) (S.c k), inner_conj_symm]
    rw [hconj, Complex.conj_im]; ring
  induction N with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero]
    have h0 := mode_im_of_mode_eq S 0
    simp only [Int.cast_zero, zero_sub, zero_add] at h0
    linarith
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hk := mode_im_of_mode_eq S ((k + 1 : ℕ) : ℤ)
    have hcast : (((k + 1 : ℕ) : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hsub1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hcast, hsub1] at hk
    have hcancel := him_antisymm (k : ℤ)
    have hnat : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hnat] at hk ⊢
    linarith

/-- **Theorem 4, Part 2 (Sharp Strict Ellipticity-Free No-RWA Subharmonic Threshold Eq. `(6.3)`)**:
Every nontrivial `T_p`-antiperiodic (`μ = -1`) Floquet solution of the vector-valued harmonic mode
equation `hmode_eq` satisfies the STRICT inequality `‖h_p‖_∞ > α_min ω_p / γ₀` (for arbitrary spatial
profile `h_p(x)` and inhomogeneous damping `α(x) ≥ α_min > 0`). -/
theorem thm4_part2_strict_threshold (S : HalfIntegerFloquetSolution ℋ) :
    S.αmin * S.ωp / S.γ0 < S.hpInf := by
  have hωp : 0 < S.ωp := S.hωp
  have hαmin : 0 < S.αmin := S.hαmin
  have hγ0 : 0 < S.γ0 := S.hγ0
  have hαmax_nn : 0 ≤ S.αmax := le_trans hαmin.le S.hαle
  -- Step 1: Summability of the positive-frequency dissipation series from `hH1`.
  have hpos_summ : Summable (fun n : ℕ =>
      ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re) := by
    have hH1_nat : Summable (fun n : ℕ => (((n : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖S.c n‖ ^ 2) :=
      S.hH1.comp_injective Nat.cast_injective
    have hdom : Summable (fun n : ℕ =>
        (2 * S.ωp * S.αmax) * ((((n : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖S.c n‖ ^ 2)) :=
      hH1_nat.mul_left _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hdom
    · have h1 : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
      have h2 : 0 ≤ (inner ℂ (S.c n) (S.Dα (S.c n))).re :=
        le_trans (mul_nonneg S.hαmin.le (sq_nonneg _)) (S.hDα_lower _)
      exact mul_nonneg (mul_nonneg h1 S.hωp.le) h2
    · have h1 : (n : ℝ) + 1 / 2 ≤ 2 * ((n : ℝ) + 1 / 2) ^ 2 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have h2 := S.hDα_upper (S.c n)
      calc ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re
          ≤ ((n : ℝ) + 1 / 2) * S.ωp * (S.αmax * ‖S.c n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 * ((n : ℝ) + 1 / 2) ^ 2) * S.ωp * (S.αmax * ‖S.c n‖ ^ 2) := by
            gcongr
        _ = (2 * S.ωp * S.αmax) * ((((n : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖S.c n‖ ^ 2) := by
            push_cast; ring
  -- Step 2: Tail term `Im ⟨c_N, F c_{N+1}⟩ → 0` as `N → ∞` (from `‖c_N‖ → 0`).
  have hnorm_zero : Tendsto (fun n : ℕ => ‖S.c n‖) atTop (𝓝 0) := by
    have hH1_nat : Summable (fun n : ℕ => (((n : ℤ) : ℝ) + 1 / 2) ^ 2 * ‖S.c n‖ ^ 2) :=
      S.hH1.comp_injective Nat.cast_injective
    have hsq_zero : Tendsto (fun n : ℕ => ‖S.c n‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
        (by simpa using hH1_nat.tendsto_atTop_zero.const_mul 4)
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hquarter : (1 / 4 : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖S.c n‖]
    have := hsq_zero.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have htail_zero : Tendsto (fun N : ℕ =>
      (1 / 2 : ℝ) * (inner ℂ (S.c N) (S.F (S.c (N + 1)))).im) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun N : ℕ => (1 / 2 : ℝ) * ‖S.F‖ * ‖S.c N‖ * ‖S.c (N + 1)‖)
      (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have h1 : |(inner ℂ (S.c N) (S.F (S.c (N + 1)))).im| ≤
          ‖inner ℂ (S.c N) (S.F (S.c (N + 1)))‖ := Complex.abs_im_le_norm _
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (S.c N) (S.F (S.c (N + 1)))
      have h3 := S.F.le_opNorm (S.c (N + 1))
      have h4 : ‖S.c N‖ * ‖S.F (S.c (N + 1))‖ ≤ ‖S.F‖ * ‖S.c N‖ * ‖S.c (N + 1)‖ := by
        nlinarith [norm_nonneg (S.c N)]
      nlinarith [h1.trans (h2.trans h4)]
    · have hshift : Tendsto (fun N : ℕ => ‖S.c (N + 1)‖) atTop (𝓝 0) :=
        hnorm_zero.comp (tendsto_add_atTop_nat 1)
      have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ) * ‖S.F‖).mul hnorm_zero).mul hshift
      simpa using hprod
  -- Step 3: Exact all-harmonic identity by taking `N → ∞` in `positive_freq_finite_telescoping`!
  have hid : (∑' n : ℕ, ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re) =
      -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im := by
    have hL : Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re)
        atTop (𝓝 (∑' n : ℕ, ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re)) :=
      hpos_summ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hR : Tendsto (fun N : ℕ =>
        -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im -
        (1 / 2 : ℝ) * (inner ℂ (S.c N) (S.F (S.c (N + 1)))).im)
        atTop (𝓝 (-(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im)) := by
      simpa using tendsto_const_nhds.sub htail_zero
    have heq : (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re) =
        (fun N : ℕ =>
          -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im -
          (1 / 2 : ℝ) * (inner ℂ (S.c N) (S.F (S.c (N + 1)))).im) :=
      funext (positive_freq_finite_telescoping S)
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  -- Step 4: Bound RHS by `(1/2) γ₀ hpInf ‖c 0‖²` and show `c 0 ≠ 0` and strictness!
  have hRHS_le : -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im ≤
      (1 / 2 : ℝ) * (S.γ0 * S.hpInf) * ‖S.c 0‖ ^ 2 := by
    have h1 : -(inner ℂ (S.c 0) (S.F (S.c (-1)))).im ≤ ‖inner ℂ (S.c 0) (S.F (S.c (-1)))‖ := by
      have := (abs_le.mp (Complex.abs_im_le_norm (inner ℂ (S.c 0) (S.F (S.c (-1)))))).1
      linarith
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (S.c 0) (S.F (S.c (-1)))
    have h3 := S.F.le_opNorm (S.c (-1))
    have hnorm_m1 : ‖S.c (-1)‖ = ‖S.c 0‖ := by simpa using real_norm_of_conj S 0
    rw [hnorm_m1] at h3
    have h4 : ‖S.c 0‖ * ‖S.F (S.c (-1))‖ ≤ (S.γ0 * S.hpInf) * ‖S.c 0‖ ^ 2 := by
      calc ‖S.c 0‖ * ‖S.F (S.c (-1))‖
          ≤ ‖S.c 0‖ * (‖S.F‖ * ‖S.c 0‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ‖S.F‖ * ‖S.c 0‖ ^ 2 := by ring
        _ ≤ (S.γ0 * S.hpInf) * ‖S.c 0‖ ^ 2 := mul_le_mul_of_nonneg_right S.hF_norm (sq_nonneg _)
    nlinarith [h1.trans (h2.trans h4)]
  -- Show `c 0 ≠ 0`: otherwise `RHS = 0`, forcing all `c n = 0` (`n ≥ 0`), and by `real_norm_of_conj` all `n : ℤ`.
  have hc0_ne : S.c 0 ≠ 0 := by
    intro hc0
    have hRHS0 : -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im = 0 := by
      simp [hc0]
    rw [hRHS0] at hid
    have hall_nat : ∀ n : ℕ, S.c n = 0 := by
      intro n
      have hterm_le := hpos_summ.le_tsum n (fun k _ => by
        have h1 : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
        have h2 : 0 ≤ (inner ℂ (S.c k) (S.Dα (S.c k))).re :=
          le_trans (mul_nonneg S.hαmin.le (sq_nonneg _)) (S.hDα_lower _)
        exact mul_nonneg (mul_nonneg h1 S.hωp.le) h2)
      rw [hid] at hterm_le
      have hlow : ((n : ℝ) + 1 / 2) * S.ωp * (S.αmin * ‖S.c n‖ ^ 2) ≤ 0 :=
        (mul_le_mul_of_nonneg_left (S.hDα_lower (S.c n)) (by positivity)).trans hterm_le
      have hcoef : 0 < ((n : ℝ) + 1 / 2) * S.ωp * S.αmin := by positivity
      have hsq0 : ‖S.c n‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    obtain ⟨m, hm⟩ := S.hnontrivial
    by_cases hm0 : 0 ≤ m
    · lift m to ℕ using hm0; exact hm (hall_nat m)
    · have hm_pos : 0 ≤ -1 - m := by omega
      lift (-1 - m) to ℕ using hm_pos with k hk
      have hnorm0 : ‖S.c m‖ = 0 := by
        rw [← real_norm_of_conj S m, ← hk, hall_nat k, norm_zero]
      exact hm (norm_eq_zero.mp hnorm0)
  have hc0_pos : 0 < ‖S.c 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc0_ne)
  -- Show `∃ k ≥ 1, c k ≠ 0`! Otherwise `mode_n1_vanish_of_mode_eq` forces `F (c (-1)) = 0`, contradicting `LHS > 0`!
  have hex_pos_tail : ∃ k : ℕ, 1 ≤ k ∧ S.c k ≠ 0 := by
    by_contra hall0
    have hall0' : ∀ k : ℕ, 1 ≤ k → S.c k = 0 := fun k hk => by
      by_contra hne; exact hall0 ⟨k, hk, hne⟩
    have hF0 : S.F (S.c (-1)) = 0 := mode_n1_vanish_of_mode_eq S fun n hn => by
      lift n to ℕ using (by omega : 0 ≤ n)
      exact hall0' n (by omega)
    have hRHS0 : -(1 / 2 : ℝ) * (inner ℂ (S.c 0) (S.F (S.c (-1)))).im = 0 := by
      simp [hF0]
    rw [hRHS0] at hid
    have hterm0 := hpos_summ.le_tsum 0 (fun k _ => by
      have h1 : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
      have h2 : 0 ≤ (inner ℂ (S.c k) (S.Dα (S.c k))).re :=
        le_trans (mul_nonneg S.hαmin.le (sq_nonneg _)) (S.hDα_lower _)
      exact mul_nonneg (mul_nonneg h1 S.hωp.le) h2)
    rw [hid] at hterm0
    have hpos0 : 0 < (1 / 2 : ℝ) * S.ωp * (S.αmin * ‖S.c 0‖ ^ 2) := by positivity
    have hle0 : (1 / 2 : ℝ) * S.ωp * (S.αmin * ‖S.c 0‖ ^ 2) ≤
        ((0 : ℕ) + 1 / 2 : ℝ) * S.ωp * (inner ℂ (S.c 0) (S.Dα (S.c 0))).re := by
      simpa using mul_le_mul_of_nonneg_left (S.hDα_lower (S.c 0)) (by positivity : (0 : ℝ) ≤ (1 / 2) * S.ωp)
    linarith
  obtain ⟨k, hk1, hck_ne⟩ := hex_pos_tail
  -- Since `k ≠ 0`, `term 0 + term k ≤ ∑' n, term n` and `term k > 0`, giving STRICT inequality!
  have hsum_pair :
      (((0 : ℕ) : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c 0) (S.Dα (S.c 0))).re +
      ((k : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c k) (S.Dα (S.c k))).re ≤
      ∑' n : ℕ, ((n : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c n) (S.Dα (S.c n))).re := by
    have hle := hpos_summ.sum_le_tsum ({0, k} : Finset ℕ) (fun n _ => by
      have h1 : 0 ≤ (n : ℝ) + 1 / 2 := by positivity
      have h2 : 0 ≤ (inner ℂ (S.c n) (S.Dα (S.c n))).re :=
        le_trans (mul_nonneg S.hαmin.le (sq_nonneg _)) (S.hDα_lower _)
      exact mul_nonneg (mul_nonneg h1 S.hωp.le) h2)
    rwa [Finset.sum_pair (by omega : (0 : ℕ) ≠ k)] at hle
  have htermk_pos : 0 < ((k : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c k) (S.Dα (S.c k))).re := by
    have hck_pos : 0 < ‖S.c k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hck_ne)
    exact lt_of_lt_of_le (by positivity : 0 < ((k : ℝ) + 1 / 2) * S.ωp * (S.αmin * ‖S.c k‖ ^ 2))
      (mul_le_mul_of_nonneg_left (S.hDα_lower (S.c k)) (by positivity))
  have hterm0_ge : (1 / 2 : ℝ) * S.ωp * (S.αmin * ‖S.c 0‖ ^ 2) ≤
      (((0 : ℕ) : ℝ) + 1 / 2) * S.ωp * (inner ℂ (S.c 0) (S.Dα (S.c 0))).re := by
    simpa using mul_le_mul_of_nonneg_left (S.hDα_lower (S.c 0)) (by positivity : (0 : ℝ) ≤ (1 / 2) * S.ωp)
  have hstrict : (1 / 2 : ℝ) * S.ωp * (S.αmin * ‖S.c 0‖ ^ 2) <
      (1 / 2 : ℝ) * (S.γ0 * S.hpInf) * ‖S.c 0‖ ^ 2 := by
    linarith [hsum_pair, htermk_pos, hterm0_ge, hid, hRHS_le]
  rw [div_lt_iff₀ S.hγ0]
  nlinarith

end PositiveFreqTelescoping

/-! ### Part 2 (Sharpness): Exact First-Order Monodromy Matrix `M₁(q)` and `q₀ → 1⁺` -/

/-- **Theorem 4, Part 2 (Exact First-Order Monodromy Determinant & Non-Degenerate Root `q₀`)**:
For `ω_x > ω_y > 0`, `det(suhlMonodromyM1 ωx ωy q) = (π² / (4 ω_x ω_y)) ((ω_x + ω_y)² - q² (ω_x - ω_y)²)`.
At `q₀ = (ω_x + ω_y) / (ω_x - ω_y) > 1`, `det M₁(q₀) = 0`, its `q`-derivative is strictly negative
(`-π² (ω_x² - ω_y²) / (2 ω_x ω_y) < 0`, verifying the real-analytic IFT hypothesis!), and
`q₀ → 1⁺` as `ω_y / ω_x → 0⁺`. -/
theorem thm4_part2_monodromy_sharpness {ωx ωy : ℝ} (hωy : 0 < ωy) (hxy : ωy < ωx) :
    (∀ q : ℝ, (suhlMonodromyM1 ωx ωy q).det =
      (Real.pi ^ 2 / (4 * ωx * ωy)) * ((ωx + ωy) ^ 2 - q ^ 2 * (ωx - ωy) ^ 2)) ∧
    (let q0 := (ωx + ωy) / (ωx - ωy)
     1 < q0 ∧
     (suhlMonodromyM1 ωx ωy q0).det = 0 ∧
     HasDerivAt (fun q => (suhlMonodromyM1 ωx ωy q).det)
       (-(Real.pi ^ 2 * (ωx ^ 2 - ωy ^ 2) / (2 * ωx * ωy))) q0 ∧
     -(Real.pi ^ 2 * (ωx ^ 2 - ωy ^ 2) / (2 * ωx * ωy)) < 0) := by
  have hωx : 0 < ωx := hωy.trans hxy
  have hdiff : 0 < ωx - ωy := sub_pos.mpr hxy
  have hdet : ∀ q : ℝ, (suhlMonodromyM1 ωx ωy q).det =
      (Real.pi ^ 2 / (4 * ωx * ωy)) * ((ωx + ωy) ^ 2 - q ^ 2 * (ωx - ωy) ^ 2) := by
    intro q
    simp only [suhlMonodromyM1, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : Real.sqrt (ωx * ωy) * Real.sqrt (ωx * ωy) = ωx * ωy :=
      Real.mul_self_sqrt (mul_pos hωx hωy).le
    have hsqrt_ne : Real.sqrt (ωx * ωy) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hωx hωy)).ne'
    field_simp [hωx.ne', hωy.ne', hsqrt_ne]
    nlinarith [hsq]
  refine ⟨hdet, ?_⟩
  set q0 := (ωx + ωy) / (ωx - ωy)
  have hq0_gt1 : 1 < q0 := by
    dsimp only [q0]; rw [one_lt_div hdiff]; linarith
  have hq0_root : (suhlMonodromyM1 ωx ωy q0).det = 0 := by
    rw [hdet q0]; dsimp only [q0]
    field_simp [hdiff.ne']; ring
  have hq0_deriv : HasDerivAt (fun q => (suhlMonodromyM1 ωx ωy q).det)
      (-(Real.pi ^ 2 * (ωx ^ 2 - ωy ^ 2) / (2 * ωx * ωy))) q0 := by
    have hfun : (fun q => (suhlMonodromyM1 ωx ωy q).det) =
        fun q => (Real.pi ^ 2 / (4 * ωx * ωy)) * ((ωx + ωy) ^ 2 - q ^ 2 * (ωx - ωy) ^ 2) :=
      funext hdet
    rw [hfun]
    have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * q0) q0 := by
      simpa using hasDerivAt_pow 2 q0
    have h2 := ((hasDerivAt_const q0 ((ωx + ωy) ^ 2)).sub (h1.mul_const ((ωx - ωy) ^ 2))).const_mul
      (Real.pi ^ 2 / (4 * ωx * ωy))
    convert h2 using 1
    dsimp only [q0]
    field_simp [hωx.ne', hωy.ne', hdiff.ne']
    ring
  have hneg : -(Real.pi ^ 2 * (ωx ^ 2 - ωy ^ 2) / (2 * ωx * ωy)) < 0 := by
    have hnum : 0 < Real.pi ^ 2 * (ωx ^ 2 - ωy ^ 2) :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (by nlinarith)
    have hden : 0 < 2 * ωx * ωy := by positivity
    linarith [div_pos hnum hden]
  exact ⟨hq0_gt1, hq0_root, hq0_deriv, hneg⟩

/-- `q₀(r) = (1 + r) / (1 - r) → 1` as `r = ω_y / ω_x → 0⁺`, showing the infimum constant is `1`. -/
theorem thm4_part2_q0_tendsto_one :
    Tendsto (fun r : ℝ => (1 + r) / (1 - r)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => (1 + r) / (1 - r)) (𝓝 0) (𝓝 ((1 + 0 : ℝ) / (1 - 0))) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_id).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id) (by norm_num)
  rw [show (1 + 0 : ℝ) / (1 - 0) = 1 by norm_num] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-! ### Part 3: Certified High-Frequency Ellipticity Floor (Eqs. `(6.4)`–`(6.5)`) -/

/-- **Theorem 4, Part 3 (Certified High-Frequency Ellipticity Floor Eqs. `(6.4)`–`(6.5)`)**:
Given the angular-momentum Fourier balance for uniform harmonic pump `h_p` on `a ∈ ℓ²(ℤ)` (`a ≠ 0`):
`α_min ω_p² ∑' n, a_n² ≤ γ₀ |h_p| (ω_ell |jacobiQuadEll a| + α_max ω_p |jacobiQuadAlp a|)`,
combining with our kernel-certified `C_ell, C_alp` bounds and Part 2 (`|h_p| > α_min ω_p / γ₀`)
proves Eq. `(6.4)` and (when `ω_ell ≤ (1/2) ω_{M,max}`) Eq. `(6.5)`. -/
theorem thm4_part3_ellipticity_floor
    {hp αmin αmax ωp γ0 ωell ωMmax : ℝ} {a : ℤ → ℝ}
    (hαmin : 0 < αmin) (hαmax : 0 < αmax) (hωp : 0 < ωp) (hγ0 : 0 < γ0)
    (hωell : 0 ≤ ωell) (_hωM : 0 ≤ ωMmax)
    (ha_summ : Summable (fun n : ℤ => (a n) ^ 2))
    (ha_pos : 0 < ∑' n : ℤ, (a n) ^ 2)
    (hbranch1 : αmin * ωp / γ0 < |hp|)
    (hbalance : αmin * ωp ^ 2 * (∑' n : ℤ, (a n) ^ 2) ≤
      γ0 * |hp| * (ωell * |jacobiQuadEll a| + αmax * ωp * |jacobiQuadAlp a|)) :
    |hp| ≥ (αmin * ωp / γ0) * max 1 (ωp / (C_ell * ωell + C_alp * αmax * ωp)) ∧
    (ωell ≤ (1 / 2 : ℝ) * ωMmax →
      |hp| ≥ (αmin * ωp / γ0) * max 1 (ωp / ((1 / 2 : ℝ) * C_ell * ωMmax + C_alp * αmax * ωp))) := by
  have hCell_pos : 0 < C_ell := by
    have := Theorem4Jacobi.C_ell_certified.1; linarith
  have hCalp_pos : 0 < C_alp := by
    have := Theorem4Jacobi.C_alp_certified.1; linarith
  have hden_pos : 0 < C_ell * ωell + C_alp * αmax * ωp := by positivity
  have hqEll := Theorem4Jacobi.abs_jacobiQuadEll_le_C_ell ha_summ
  have hqAlp := Theorem4Jacobi.abs_jacobiQuadAlp_le_C_alp ha_summ
  have hbound_sum :
      ωell * |jacobiQuadEll a| + αmax * ωp * |jacobiQuadAlp a| ≤
      (C_ell * ωell + C_alp * αmax * ωp) * (∑' n : ℤ, (a n) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hqEll hωell
    have h2 := mul_le_mul_of_nonneg_left hqAlp (mul_nonneg hαmax.le hωp.le)
    linarith
  have hstep : αmin * ωp ^ 2 * (∑' n : ℤ, (a n) ^ 2) ≤
      γ0 * |hp| * ((C_ell * ωell + C_alp * αmax * ωp) * (∑' n : ℤ, (a n) ^ 2)) :=
    hbalance.trans (mul_le_mul_of_nonneg_left hbound_sum (mul_nonneg hγ0.le (abs_nonneg hp)))
  have hbranch2 : (αmin * ωp / γ0) * (ωp / (C_ell * ωell + C_alp * αmax * ωp)) ≤ |hp| := by
    have hcancel : αmin * ωp ^ 2 ≤ γ0 * |hp| * (C_ell * ωell + C_alp * αmax * ωp) := by
      nlinarith [hstep, ha_pos]
    rw [div_mul_div_comm,
      show αmin * ωp * ωp = αmin * ωp ^ 2 by ring,
      div_le_iff₀ (mul_pos hγ0 hden_pos)]
    linarith
  have hmain : (αmin * ωp / γ0) * max 1 (ωp / (C_ell * ωell + C_alp * αmax * ωp)) ≤ |hp| := by
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_le (by linarith) hbranch2
  refine ⟨hmain, fun hiso => ?_⟩
  have hden_iso : C_ell * ωell + C_alp * αmax * ωp ≤ (1 / 2 : ℝ) * C_ell * ωMmax + C_alp * αmax * ωp := by
    nlinarith [hCell_pos]
  have hfrac_le : ωp / ((1 / 2 : ℝ) * C_ell * ωMmax + C_alp * αmax * ωp) ≤
      ωp / (C_ell * ωell + C_alp * αmax * ωp) :=
    div_le_div_of_nonneg_left hωp.le hden_pos hden_iso
  calc (αmin * ωp / γ0) * max 1 (ωp / ((1 / 2 : ℝ) * C_ell * ωMmax + C_alp * αmax * ωp))
      ≤ (αmin * ωp / γ0) * max 1 (ωp / (C_ell * ωell + C_alp * αmax * ωp)) := by
        gcongr
    _ ≤ |hp| := hmain

/-- **Theorem 4, Step 1 (Isotropic/Uniaxial Ellipticity Bound `ω_ell ≤ (1/2) ω_{M,max}`)**:
If `0 ⪯ P ⪯ I` on a complex Hilbert space `ℋ` and `J` is isometric (`‖J x‖ = ‖x‖`, `J² = -I`),
then `|Re ⟨x, (1/2)(P + J P J) x⟩| ≤ (1/2) ‖x‖²` for every `x`. -/
theorem isotropic_ellipticity_half_bound
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    {P J : ℋ →L[ℂ] ℋ}
    (hJ_skew : ∀ x y : ℋ, inner ℂ (J x) y = -inner ℂ x (J y))
    (hJ_iso : ∀ x : ℋ, ‖J x‖ = ‖x‖)
    (hP_lo : ∀ x : ℋ, 0 ≤ (inner ℂ x (P x)).re)
    (hP_hi : ∀ x : ℋ, (inner ℂ x (P x)).re ≤ ‖x‖ ^ 2)
    (x : ℋ) :
    |(1 / 2 : ℝ) * ((inner ℂ x (P x)).re + (inner ℂ x (J (P (J x)))).re)| ≤
      (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hJPJ : (inner ℂ x (J (P (J x)))).re = -(inner ℂ (J x) (P (J x))).re := by
    have h := hJ_skew x (P (J x))
    rw [show inner ℂ x (J (P (J x))) = -inner ℂ (J x) (P (J x)) by rw [h, neg_neg],
      Complex.neg_re]
  rw [hJPJ]
  have h1 := hP_lo x
  have h2 := hP_hi x
  have h3 := hP_lo (J x)
  have h4 : (inner ℂ (J x) (P (J x))).re ≤ ‖x‖ ^ 2 := by
    rw [← hJ_iso x]; exact hP_hi (J x)
  rw [abs_le]; constructor <;> linarith

/-! ### Part 4: Exact Two-Harmonic RWA `(2, 0)` Recovery & General Periodic Waveform Floor -/

/-- **Theorem 4, Part 4 (Exact RWA Recovery `(C_ell, C_alp) = (2, 0)`)**:
When `a` is supported on the primary subharmonic modes `n ∈ {-1, 0}` (`a n = 0` for `n ∉ {-1, 0}`),
`jacobiQuadEll a = 4 a_{-1} a_0 ≤ 2 (a_{-1}² + a_0²)` (attaining exact constant `2`) and
`jacobiQuadAlp a = 0` identically (attaining exact constant `0`)! -/
theorem thm4_part4_rwa_constants {a : ℤ → ℝ}
    (hsupp : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → a n = 0) :
    |jacobiQuadEll a| ≤ 2 * (∑' n : ℤ, (a n) ^ 2) ∧
    jacobiQuadAlp a = 0 := by
  have hsum_sq : (∑' n : ℤ, (a n) ^ 2) = (a (-1)) ^ 2 + (a 0) ^ 2 := by
    rw [tsum_eq_sum (s := ({-1, 0} : Finset ℤ))]
    · rw [Finset.sum_pair (by omega : (-1 : ℤ) ≠ 0)]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hsupp n hn.1 hn.2]
  have hEll : jacobiQuadEll a = 4 * a (-1) * a 0 := by
    dsimp only [jacobiQuadEll]
    rw [tsum_eq_sum (s := ({-1} : Finset ℤ))]
    · simp only [Finset.sum_singleton, jacobiWeightEll]
      norm_num
    · intro n hn
      simp only [Finset.mem_singleton] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp [hsupp 1 (by omega) (by omega)]
      · simp [hsupp n hn hn0]
  have hAlp : jacobiQuadAlp a = 0 := by
    dsimp only [jacobiQuadAlp]
    rw [tsum_eq_sum (s := ({-1} : Finset ℤ))]
    · simp [jacobiWeightAlp]
    · intro n hn
      simp only [Finset.mem_singleton] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp [hsupp 1 (by omega) (by omega)]
      · simp [hsupp n hn hn0]
  refine ⟨?_, hAlp⟩
  rw [hEll, hsum_sq, abs_le]
  constructor <;> nlinarith [sq_nonneg (a (-1) - a 0), sq_nonneg (a (-1) + a 0)]

/-- **Theorem 4, Part 4 (Uniform-Pump RWA Floor, Zero-Ellipticity Exclusion & Suhl–Schlömann Floor)**:
On a nontrivial two-harmonic RWA mode (`a` supported on `{-1, 0}`, `∑ a_n² > 0`) obeying the
angular-momentum balance and non-strict first branch `|hp| ≥ α_min ω_p / γ₀`:
1. Zero ellipticity (`ω_ell = 0`) is excluded (`False` — no nontrivial two-harmonic RWA subharmonic
   solution exists when `ω_ell = 0`);
2. For `ω_ell > 0`, `|hp| ≥ (α_min ω_p / γ₀) * max 1 (ω_p / (2 ω_ell))`;
3. For `0 < ω_ell ≤ (1/2) ω_{M,max}`, `|hp| ≥ (α_min ω_p / γ₀) * max 1 (ω_p / ω_{M,max})`. -/
theorem thm4_part4_rwa_floor_and_exclusion
    {hp αmin αmax ωp γ0 ωell ωMmax : ℝ} {a : ℤ → ℝ}
    (hsupp : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → a n = 0)
    (hαmin : 0 < αmin) (hωp : 0 < ωp) (hγ0 : 0 < γ0) (hωell_nn : 0 ≤ ωell)
    (ha_pos : 0 < ∑' n : ℤ, (a n) ^ 2)
    (hbranch1 : αmin * ωp / γ0 ≤ |hp|)
    (hbalance : αmin * ωp ^ 2 * (∑' n : ℤ, (a n) ^ 2) ≤
      γ0 * |hp| * (ωell * |jacobiQuadEll a| + αmax * ωp * |jacobiQuadAlp a|)) :
    (ωell ≠ 0) ∧
    (0 < ωell → |hp| ≥ (αmin * ωp / γ0) * max 1 (ωp / (2 * ωell))) ∧
    (0 < ωell → ωell ≤ (1 / 2 : ℝ) * ωMmax → |hp| ≥ (αmin * ωp / γ0) * max 1 (ωp / ωMmax)) := by
  have ⟨hEll, hAlp⟩ := thm4_part4_rwa_constants hsupp
  rw [hAlp, abs_zero, mul_zero, add_zero] at hbalance
  have hstep : αmin * ωp ^ 2 * (∑' n : ℤ, (a n) ^ 2) ≤
      γ0 * |hp| * (2 * ωell * (∑' n : ℤ, (a n) ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hEll hωell_nn
    have h2 : γ0 * |hp| * (ωell * |jacobiQuadEll a|) ≤
        γ0 * |hp| * (2 * ωell * (∑' n : ℤ, (a n) ^ 2)) := by
      have h3 : ωell * |jacobiQuadEll a| ≤ 2 * ωell * (∑' n : ℤ, (a n) ^ 2) := by linarith
      exact mul_le_mul_of_nonneg_left h3 (mul_nonneg hγ0.le (abs_nonneg hp))
    exact hbalance.trans h2
  have hcancel : αmin * ωp ^ 2 ≤ γ0 * |hp| * (2 * ωell) := by nlinarith [hstep, ha_pos]
  have hne : ωell ≠ 0 := by
    intro h0; rw [h0] at hcancel
    have : 0 < αmin * ωp ^ 2 := by positivity
    linarith
  have hfloor : 0 < ωell → |hp| ≥ (αmin * ωp / γ0) * max 1 (ωp / (2 * ωell)) := by
    intro hωell
    rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le (by linarith) ?_
    rw [div_mul_div_comm, show αmin * ωp * ωp = αmin * ωp ^ 2 by ring,
      div_le_iff₀ (by positivity : 0 < γ0 * (2 * ωell))]
    linarith
  refine ⟨hne, hfloor, fun hωell hiso => ?_⟩
  have hMpos : 0 < ωMmax := by linarith
  have hfrac : ωp / ωMmax ≤ ωp / (2 * ωell) :=
    div_le_div_of_nonneg_left hωp.le (by positivity) (by linarith)
  calc (αmin * ωp / γ0) * max 1 (ωp / ωMmax)
      ≤ (αmin * ωp / γ0) * max 1 (ωp / (2 * ωell)) := by gcongr
    _ ≤ |hp| := hfloor hωell

/-- **Theorem 4, Part 4 (General Bounded `T_p`-Periodic Waveform Floor)**:
From Cauchy–Schwarz on `α_min ‖∂_t m‖² ≤ γ₀ ‖h_p‖_∞ ‖m‖ ‖∂_t m‖` and the antiperiodic Wirtinger
inequality `‖∂_t m‖ ≥ (ω_p / 2) ‖m‖` (with `‖∂_t m‖ > 0`), deduce `‖h_p‖_∞ ≥ (1/2) α_min ω_p / γ₀`. -/
theorem thm4_part4_general_waveform_floor
    {hpInf αmin ωp γ0 normM normDtM : ℝ}
    (hαmin : 0 < αmin) (_hωp : 0 < ωp) (hγ0 : 0 < γ0)
    (hnormM : 0 ≤ normM) (hnormDtM : 0 < normDtM)
    (hbalance : αmin * normDtM ^ 2 ≤ γ0 * hpInf * normM * normDtM)
    (hwirtinger : (ωp / 2) * normM ≤ normDtM) :
    (1 / 2 : ℝ) * αmin * ωp / γ0 ≤ hpInf := by
  have h1 : αmin * normDtM ≤ γ0 * hpInf * normM := by nlinarith
  have h2 : αmin * ((ωp / 2) * normM) ≤ γ0 * hpInf * normM :=
    (mul_le_mul_of_nonneg_left hwirtinger hαmin.le).trans h1
  have hnormM_pos : 0 < normM := by
    by_contra hnot
    have hle : normM ≤ 0 := le_of_not_gt hnot
    have h0 : normM = 0 := le_antisymm hle hnormM
    rw [h0, mul_zero] at h1
    nlinarith
  rw [div_le_iff₀ hγ0]
  nlinarith

end MagnonLaws.Theorem4
