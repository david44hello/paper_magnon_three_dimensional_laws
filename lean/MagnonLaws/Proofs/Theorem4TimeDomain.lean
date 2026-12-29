-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Prod
public import MagnonLaws.Proofs.Theorem4Suhl

/-!
# Time-Domain Proof of Theorem 4, Part 2 (`thm:suhl`, Eq. `(6.3)`)

Derives the half-integer Fourier coefficients `c_n ∈ V`, reality conjugation `c_{-1-n} = conjOp (c_n)`,
`H¹` weighted Fourier summability (via Bessel's inequality and Fubini integration by parts on
`H¹([0, 2 T_p]; ℋ)` — requiring NO `C¹` assumption!), nontriviality (via Fourier completeness on
`AddCircle T_p`), and the coupled weak-form harmonic mode equations directly from a time-domain weak
`T_p`-antiperiodic solution `S : AntiperiodicFloquetSolution ℋ V` of linearized damped LLG Eq. `(6.1)`,
then invokes `Theorem4.thm4_part2_strict_threshold` to prove `S.αmin * S.ωp / S.γ0 < S.hpInf`.
-/

@[expose] public section

noncomputable section

namespace MagnonLaws.Theorem4TimeDomain

open MeasureTheory Set Filter Topology

section TimeDomainDerivation

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def Tp (S : AntiperiodicFloquetSolution ℋ V) : ℝ := 2 * Real.pi / S.ωp
private def L2 (S : AntiperiodicFloquetSolution ℋ V) : ℝ := 4 * Real.pi / S.ωp

private lemma Tp_pos (S : AntiperiodicFloquetSolution ℋ V) : 0 < Tp S :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) S.hωp

private lemma L2_eq (S : AntiperiodicFloquetSolution ℋ V) : L2 S = 2 * Tp S := by
  dsimp only [L2, Tp]; ring

private lemma L2_pos (S : AntiperiodicFloquetSolution ℋ V) : 0 < L2 S := by
  rw [L2_eq]; exact mul_pos (by norm_num) (Tp_pos S)

private def modeFreq (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) : ℝ :=
  ((n : ℝ) + 1 / 2) * S.ωp

private def modeExp (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (modeFreq S n : ℂ) * (t : ℂ))

private def modeExpPos (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (modeFreq S n : ℂ) * (t : ℂ))

private lemma norm_modeExp (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (t : ℝ) :
    ‖modeExp S n t‖ = 1 := by
  dsimp only [modeExp]
  have h : -Complex.I * (modeFreq S n : ℂ) * (t : ℂ) = ((-(modeFreq S n * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_modeExpPos (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (t : ℝ) :
    ‖modeExpPos S n t‖ = 1 := by
  dsimp only [modeExpPos]
  have h : Complex.I * (modeFreq S n : ℂ) * (t : ℂ) = ((modeFreq S n * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma modeExp_L2 (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    modeExp S n (L2 S) = 1 := by
  dsimp only [modeExp, modeFreq, L2]
  have hω : (S.ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hωp.ne'
  have harg : -Complex.I * ((((n : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * ((4 * Real.pi / S.ωp : ℝ) : ℂ) =
      ((-(2 * n + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hω]; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma modeExp_Tp_shift (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (t : ℝ) :
    modeExp S n (t + Tp S) = -modeExp S n t := by
  dsimp only [modeExp, modeFreq, Tp]
  have hω : (S.ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hωp.ne'
  have hsplit : -Complex.I * ((((n : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * ((t + 2 * Real.pi / S.ωp : ℝ) : ℂ) =
      -Complex.I * ((((n : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * (t : ℂ) +
      (((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I) := by
    push_cast; field_simp [hω]; ring
  rw [hsplit, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]
  ring

private lemma clm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →L[ℂ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma rclm_intervalIntegrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun t => L (f t)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma intervalIntegral_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := intervalIntegrable_finset_sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [intervalIntegral.integral_add h1 h2, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private lemma m_integrableOn (S : AntiperiodicFloquetSolution ℋ V) :
    IntegrableOn S.m (Set.Icc 0 (L2 S)) := by
  have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) + ‖S.m t‖ ^ 2) (Set.Icc 0 (L2 S)) :=
    (integrableOn_const (by simp : volume (Set.Icc (0 : ℝ) (L2 S)) ≠ ⊤)).add S.hm_L2
  refine hdom.mono' S.hm_meas (ae_of_all _ fun t => ?_)
  nlinarith [sq_nonneg (‖S.m t‖ - 1)]

private lemma m'_integrableOn (S : AntiperiodicFloquetSolution ℋ V) :
    IntegrableOn S.m' (Set.Icc 0 (L2 S)) := by
  have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) + ‖S.m' t‖ ^ 2) (Set.Icc 0 (L2 S)) :=
    (integrableOn_const (by simp : volume (Set.Icc (0 : ℝ) (L2 S)) ≠ ⊤)).add S.hm'_L2
  refine hdom.mono' S.hm'_meas (ae_of_all _ fun t => ?_)
  nlinarith [sq_nonneg (‖S.m' t‖ - 1)]

private lemma m_intervalIntegrable (S : AntiperiodicFloquetSolution ℋ V) :
    IntervalIntegrable S.m volume 0 (L2 S) :=
  (m_integrableOn S).mono_set (by rw [Set.uIcc_of_le (L2_pos S).le]) |>.intervalIntegrable

private lemma m'_intervalIntegrable (S : AntiperiodicFloquetSolution ℋ V) :
    IntervalIntegrable S.m' volume 0 (L2 S) :=
  (m'_integrableOn S).mono_set (by rw [Set.uIcc_of_le (L2_pos S).le]) |>.intervalIntegrable

private lemma modeExp_smul_m_intervalIntegrable (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    IntervalIntegrable (fun t => modeExp S n t • S.m t) volume 0 (L2 S) := by
  have hcont : Continuous (modeExp S n) := by unfold modeExp; fun_prop
  exact (m_intervalIntegrable S).continuousOn_smul hcont.continuousOn

private lemma modeExp_smul_m'_intervalIntegrable (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    IntervalIntegrable (fun t => modeExp S n t • S.m' t) volume 0 (L2 S) := by
  have hcont : Continuous (modeExp S n) := by unfold modeExp; fun_prop
  exact (m'_intervalIntegrable S).continuousOn_smul hcont.continuousOn

/-- Half-integer Fourier coefficient `cV n ∈ V` (`H¹` form domain). -/
private def cV (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) : V :=
  ((1 / L2 S : ℝ) : ℂ) • ∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.m t

/-- Half-integer Fourier coefficient `c n = ι (cV n) ∈ ℋ` (`L²`). -/
private def c (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) : ℋ :=
  S.ι (cV S n)

/-- Half-integer Fourier coefficient of the weak derivative `m'`. -/
private def d (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) : ℋ :=
  ((1 / L2 S : ℝ) : ℂ) • ∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.m' t

/-- Continuity of `mH : ℝ → ℋ` on all of `ℝ` (from `S.hmH_AC` on `[0, 2 T_p]` and `T_p`-antiperiodicity). -/
private lemma mH_continuous (S : AntiperiodicFloquetSolution ℋ V) :
    Continuous S.mH := by
  have hTp : 0 < Tp S := Tp_pos S
  have hL : 0 < L2 S := L2_pos S
  have hprim : ContinuousOn (fun t : ℝ => S.mH 0 + ∫ s in (0 : ℝ)..t, S.m' s) (Set.Icc 0 (L2 S)) := by
    have h1 : ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, S.m' s) (Set.uIcc 0 (L2 S)) :=
      intervalIntegral.continuousOn_primitive_interval (by rw [Set.uIcc_of_le hL.le]; exact m'_integrableOn S)
    rw [Set.uIcc_of_le hL.le] at h1
    exact continuousOn_const.add h1
  have hcont_Icc : ContinuousOn S.mH (Set.Icc 0 (L2 S)) := by
    refine hprim.congr fun t ht => ?_
    dsimp only
    have := S.hmH_AC t ht
    rw [← this, add_sub_cancel]
  rw [continuous_iff_continuousAt]
  intro t
  set k : ℤ := ⌊t / Tp S⌋
  have hk_lo : (k : ℝ) * Tp S ≤ t := by
    have := Int.floor_le (t / Tp S)
    exact (le_div_iff₀ hTp).mp this
  have hk_hi : t < ((k : ℝ) + 1) * Tp S := by
    have := Int.lt_floor_add_one (t / Tp S)
    exact (div_lt_iff₀ hTp).mp this
  have hex_shift : ∃ j : ℤ, t - (j : ℝ) * Tp S ∈ Set.Ioo (0 : ℝ) (L2 S) := by
    by_cases h0 : (k : ℝ) * Tp S < t
    · refine ⟨k, sub_pos.mpr h0, ?_⟩
      rw [L2_eq]; linarith
    · refine ⟨k - 1, ?_, ?_⟩
      · push_cast; linarith
      · rw [L2_eq]; push_cast; linarith
  obtain ⟨j, hj⟩ := hex_shift
  have hanti_int : ∀ (n : ℤ) (x : ℝ), S.mH (x + (n : ℝ) * Tp S) = (((-1 : ℝ) ^ n : ℝ) : ℂ) • S.mH x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; simp
    | succ i ih =>
      intro x
      have harg : x + (((i : ℤ) + 1 : ℤ) : ℝ) * Tp S = (x + ((i : ℤ) : ℝ) * Tp S) + 2 * Real.pi / S.ωp := by
        dsimp only [Tp]; push_cast; ring
      rw [harg, S.hmH_anti, ih x, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      push_cast; simp [neg_smul]
    | pred i ih =>
      intro x
      have h := S.hmH_anti (x + ((-i - 1 : ℤ) : ℝ) * Tp S)
      have harg : x + ((-i - 1 : ℤ) : ℝ) * Tp S + 2 * Real.pi / S.ωp = x + ((-i : ℤ) : ℝ) * Tp S := by
        dsimp only [Tp]; push_cast; ring
      rw [harg, ih x] at h
      have hneg := congrArg Neg.neg h
      rw [neg_neg] at hneg
      rw [← hneg, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      push_cast; simp [neg_smul]
  have hshift_eq : S.mH = fun x => (((-1 : ℝ) ^ j : ℝ) : ℂ) • S.mH (x - (j : ℝ) * Tp S) := by
    ext x
    have hx : x = (x - (j : ℝ) * Tp S) + (j : ℝ) * Tp S := by ring
    conv_lhs => rw [hx, hanti_int j]
  rw [hshift_eq]
  have hcont_at : ContinuousAt S.mH (t - (j : ℝ) * Tp S) :=
    hcont_Icc.continuousAt (Icc_mem_nhds hj.1 hj.2)
  have hsub_cont : ContinuousAt (fun x : ℝ => x - (j : ℝ) * Tp S) t :=
    (continuous_id.sub continuous_const).continuousAt
  have hcomp : ContinuousAt (fun x : ℝ => S.mH (x - (j : ℝ) * Tp S)) t :=
    ContinuousAt.comp (g := S.mH) (f := fun x : ℝ => x - (j : ℝ) * Tp S) hcont_at hsub_cont
  exact hcomp.const_smul _

private lemma c_eq_integral (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    c S n = ((1 / L2 S : ℝ) : ℂ) • ∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.mH t := by
  dsimp only [c, cV]
  rw [map_smul, ← S.ι.intervalIntegral_comp_comm (modeExp_smul_m_intervalIntegrable S n)]
  congr 1
  rw [intervalIntegral.integral_of_le (L2_pos S).le, intervalIntegral.integral_of_le (L2_pos S).le]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self S.hm_ae] with t ht
  rw [map_smul, ht]

/-- **Derived `B64` (`hreal`)**: reality of `mH(t)` forces `c(-1 - n) = conjOp (c n)`. -/
private lemma c_real (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    c S (-1 - n) = S.conjOp (c S n) := by
  rw [c_eq_integral S (-1 - n), c_eq_integral S n]
  have hint : IntervalIntegrable (fun t => modeExp S n t • S.mH t) volume 0 (L2 S) :=
    ((by unfold modeExp; fun_prop : Continuous (modeExp S n)).smul (mH_continuous S)).intervalIntegrable _ _
  rw [S.hconj_smul, Complex.star_def, Complex.conj_ofReal, ← S.conjOp.intervalIntegral_comp_comm hint]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [S.hconj_smul, S.hmH_real t]
  congr 1
  dsimp only [modeExp, modeFreq]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  push_cast; ring

/-- **Fubini Integration by Parts for `H¹` (`AC`) functions**:
`d n = (i ω_n) • c n` derived directly from `S.hmH_AC` (`m' ∈ L²`, NO `C¹` assumption!). -/
private lemma d_eq_I_mul_c (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) :
    d S n = (Complex.I * (modeFreq S n : ℂ)) • c S n := by
  have hL : 0 < L2 S := L2_pos S
  set ω : ℝ := modeFreq S n
  set e : ℝ → ℂ := modeExp S n
  set e' : ℝ → ℂ := fun t => (-Complex.I * (ω : ℂ)) * e t
  have he_deriv : ∀ t : ℝ, HasDerivAt e (e' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => -Complex.I * (ω : ℂ) * (s : ℂ)) (-Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using h1.const_mul (-Complex.I * (ω : ℂ))
    have hexp := (Complex.hasDerivAt_exp _).comp t hlin
    convert hexp using 1
    · ext s; simp [e, modeExp, ω]
    · dsimp only [e, e', modeExp, ω]; ring
  have he_cont : Continuous e := by unfold e modeExp; fun_prop
  have he'_cont : Continuous e' := continuous_const.mul he_cont
  -- `mH (L2 S) = mH 0` by applying `hmH_anti` twice!
  have hmL : S.mH (L2 S) = S.mH 0 := by
    have h1 : L2 S = (0 + 2 * Real.pi / S.ωp) + 2 * Real.pi / S.ωp := by dsimp only [L2]; ring
    rw [h1, S.hmH_anti, S.hmH_anti, neg_neg]
  have hint_m'_zero : ∫ s in (0 : ℝ)..(L2 S), S.m' s = 0 := by
    rw [← S.hmH_AC (L2 S) ⟨hL.le, le_rfl⟩, hmL, sub_self]
  -- Core Fubini identity on `Ioc 0 (L2 S) × Ioc 0 (L2 S)`!
  set μ := volume.restrict (Set.Ioc (0 : ℝ) (L2 S))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hm'_int_μ : Integrable S.m' μ :=
    (m'_integrableOn S).mono_set Set.Ioc_subset_Icc_self
  let Fcur : ℝ → ℝ → ℋ := fun t s => if s ≤ t then e' t • S.m' s else 0
  have hF_int : Integrable (Function.uncurry Fcur) (μ.prod μ) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hbase : Integrable (fun p : ℝ × ℝ => e' p.1 • S.m' p.2) (μ.prod μ) := by
      have h1 : Integrable e' μ := he'_cont.integrableOn_Ioc
      have h2 : Integrable (fun p : ℝ × ℝ => ‖e' p.1‖ * ‖S.m' p.2‖) (μ.prod μ) :=
        h1.norm.mul_prod hm'_int_μ.norm
      refine h2.mono' ((he'_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).smul
          (hm'_int_μ.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)) (ae_of_all _ fun p => ?_)
      simp [norm_smul]
    exact hbase.indicator hmeas_set |>.congr (ae_of_all _ fun p => by simp [Fcur, Function.uncurry, Set.indicator])
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hLHS : (∫ t, (∫ s, Fcur t s ∂μ) ∂μ) =
      ∫ t in (0 : ℝ)..(L2 S), e' t • (S.mH t - S.mH 0) := by
    rw [intervalIntegral.integral_of_le hL.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht_cc : t ∈ Set.Icc (0 : ℝ) (L2 S) := Set.Ioc_subset_Icc_self ht
    rw [S.hmH_AC t ht_cc, intervalIntegral.integral_of_le ht.1.le]
    have hpull : (∫ s, Fcur t s ∂μ) = e' t • ∫ s in Set.Ioc 0 t, S.m' s := by
      have h1 : (∫ s, Fcur t s ∂μ) = ∫ s in Set.Ioc 0 (L2 S), (Set.Ioc 0 t).indicator (fun s => e' t • S.m' s) s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        dsimp only [Fcur]
        by_cases hst : s ≤ t
        · simp [hst, hs.1]
        · simp [hst]
      rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right ht.2), MeasureTheory.integral_smul]
    exact hpull
  have hRHS : (∫ s, (∫ t, Fcur t s ∂μ) ∂μ) = -(∫ s in (0 : ℝ)..(L2 S), e s • S.m' s) := by
    have hinner : ∀ s ∈ Set.Ioc (0 : ℝ) (L2 S),
        (∫ t, Fcur t s ∂μ) = (e (L2 S) - e s) • S.m' s := by
      intro s hs
      have h1 : (∫ t, Fcur t s ∂μ) = (∫ t in Set.Ioc 0 (L2 S), (Set.Icc s (L2 S)).indicator e' t) • S.m' s := by
        rw [← integral_smul_const]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        dsimp only [Fcur]
        by_cases hst : s ≤ t
        · simp [hst, ht.2]
        · simp [hst]
      rw [h1, MeasureTheory.setIntegral_indicator measurableSet_Icc,
        show Set.Ioc 0 (L2 S) ∩ Set.Icc s (L2 S) = Set.Icc s (L2 S) by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]; constructor
          · exact fun h => h.2
          · exact fun h => ⟨⟨hs.1.trans_le h.1, h.2⟩, h⟩,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he_deriv t)
          (he'_cont.intervalIntegrable _ _)]
    have h2 : (∫ s, (∫ t, Fcur t s ∂μ) ∂μ) =
        ∫ s in Set.Ioc (0 : ℝ) (L2 S), (e (L2 S) • S.m' s - e s • S.m' s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [hinner s hs, sub_smul]
    rw [h2, ← intervalIntegral.integral_of_le hL.le]
    have hsmul_int : IntervalIntegrable (fun x => e (L2 S) • S.m' x) volume 0 (L2 S) :=
      (m'_intervalIntegrable S).smul (e (L2 S))
    rw [intervalIntegral.integral_sub hsmul_int (modeExp_smul_m'_intervalIntegrable S n),
      intervalIntegral.integral_smul, hint_m'_zero, smul_zero, zero_sub]
  have hconst_zero : (∫ t in (0 : ℝ)..(L2 S), e' t • S.mH 0) = 0 := by
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he_deriv t)
        (he'_cont.intervalIntegrable _ _)]
    have he0 : e 0 = 1 := by simp [e, modeExp]
    have heL : e (L2 S) = 1 := modeExp_L2 S n
    rw [heL, he0, sub_self, zero_smul]
  have hmH_int : IntervalIntegrable (fun t => modeExp S n t • S.mH t) volume 0 (L2 S) :=
    (he_cont.smul (mH_continuous S)).intervalIntegrable _ _
  have he'm_int : IntervalIntegrable (fun t => e' t • S.mH t) volume 0 (L2 S) := by
    have h : (fun t => e' t • S.mH t) = fun t => (-Complex.I * (ω : ℂ)) • (modeExp S n t • S.mH t) := by
      ext t; dsimp only [e', e]; rw [smul_smul]
    rw [h]; exact hmH_int.smul _
  have he'c_int : IntervalIntegrable (fun t => e' t • S.mH 0) volume 0 (L2 S) :=
    (he'_cont.smul continuous_const).intervalIntegrable _ _
  have hcomb : (∫ t in (0 : ℝ)..(L2 S), e' t • S.mH t) = -(∫ s in (0 : ℝ)..(L2 S), e s • S.m' s) := by
    have hsub : (∫ t in (0 : ℝ)..(L2 S), e' t • (S.mH t - S.mH 0)) =
        (∫ t in (0 : ℝ)..(L2 S), e' t • S.mH t) - (∫ t in (0 : ℝ)..(L2 S), e' t • S.mH 0) := by
      rw [← intervalIntegral.integral_sub he'm_int he'c_int]
      exact intervalIntegral.integral_congr fun t _ => smul_sub _ _ _
    rw [hconst_zero, sub_zero] at hsub
    rw [← hsub, ← hLHS, hswap, hRHS]
  have hpull_e' : (∫ t in (0 : ℝ)..(L2 S), e' t • S.mH t) =
      (-Complex.I * (ω : ℂ)) • ∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.mH t := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [e', e]; rw [smul_smul]
  rw [hpull_e'] at hcomb
  dsimp only [d]
  rw [c_eq_integral S n]
  have hneg : (∫ s in (0 : ℝ)..(L2 S), e s • S.m' s) =
      (Complex.I * (ω : ℂ)) • ∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.mH t := by
    have h1 := congrArg Neg.neg hcomb
    simpa only [neg_neg, ← neg_smul, neg_mul] using h1.symm
  dsimp only [e] at hneg
  rw [hneg, smul_comm]

/-- Orthogonality of half-integer Fourier modes on `[0, L2 S]`. -/
private lemma modeExp_ortho (S : AntiperiodicFloquetSolution ℋ V) (n k : ℤ) :
    (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * modeExpPos S k t) =
      if n = k then ((L2 S : ℝ) : ℂ) else 0 := by
  by_cases hnk : n = k
  · subst hnk; simp only [ite_true]
    have h1 : ∀ t : ℝ, modeExp S n t * modeExpPos S n t = 1 := fun t => by
      dsimp only [modeExp, modeExpPos]
      rw [← Complex.exp_add]; simp
    simp_rw [h1, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
  · simp only [hnk, ite_false]
    set a : ℂ := Complex.I * ((((k - n : ℤ) : ℝ) * S.ωp : ℝ) : ℂ)
    have ha : a ≠ 0 := by
      dsimp only [a]
      refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ S.hωp.ne'))
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hnk))
    have hfun : (fun t : ℝ => modeExp S n t * modeExpPos S k t) = fun t : ℝ => Complex.exp (a * (t : ℂ)) := by
      ext t; dsimp only [modeExp, modeExpPos, modeFreq, a]
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfun]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => a⁻¹ * Complex.exp (a * (s : ℂ)))
        (Complex.exp (a * (t : ℂ))) t := by
      intro t
      have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
        have := hof.const_mul a
        rwa [mul_one] at this
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (a * (s : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t :=
        (Complex.hasDerivAt_exp (a * (t : ℂ))).comp t hlin
      have hmul := hexp.const_mul a⁻¹
      convert hmul using 1
      field_simp [ha]
    have hcont : Continuous (fun t : ℝ => Complex.exp (a * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
    have hexpL : Complex.exp (a * ((L2 S : ℝ) : ℂ)) = 1 := by
      dsimp only [a, L2]
      have hω : (S.ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hωp.ne'
      have harg : Complex.I * ((((k - n : ℤ) : ℝ) * S.ωp : ℝ) : ℂ) * ((4 * Real.pi / S.ωp : ℝ) : ℂ) =
          (((2 * (k - n) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hω]; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexpL, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- **Derived `B66` (`hH1`)**: Bessel's inequality on `m' ∈ L²([0, 2 T_p]; ℋ)` combined with
`d n = (i ω_n) • c n` proves `Summable (fun n : ℤ => ((n : ℝ) + 1 / 2) ^ 2 * ‖c n‖ ^ 2)`. -/
private lemma c_H1_summable (S : AntiperiodicFloquetSolution ℋ V) :
    Summable (fun n : ℤ => ((n : ℝ) + 1 / 2) ^ 2 * ‖c S n‖ ^ 2) := by
  have hL : 0 < L2 S := L2_pos S
  have hm'2_int : IntervalIntegrable (fun t => ‖S.m' t‖ ^ 2) volume 0 (L2 S) :=
    S.hm'_L2.mono_set (by rw [Set.uIcc_of_le hL.le]; rfl) |>.intervalIntegrable
  -- First prove `Summable (fun n : ℤ => ‖d S n‖ ^ 2)` by Bessel's inequality!
  have hd_summ : Summable (fun n : ℤ => ‖d S n‖ ^ 2) := by
    refine summable_of_sum_le (fun n => sq_nonneg _)
      (c := (1 / L2 S) * ∫ t in (0 : ℝ)..(L2 S), ‖S.m' t‖ ^ 2) fun F => ?_
    let g : ℝ → ℋ := fun t => ∑ n ∈ F, modeExpPos S n t • d S n
    have hg_cont : Continuous g := by
      unfold g modeExpPos; fun_prop
    -- `0 ≤ ∫_0^L ‖m' t - g t‖^2 = ∫_0^L ‖m' t‖^2 - 2 Re ∫ ⟨g t, m' t⟩ + ∫_0^L ‖g t‖^2`.
    have hinner_gm : (∫ t in (0 : ℝ)..(L2 S), inner ℂ (g t) (S.m' t)) =
        ((L2 S : ℝ) : ℂ) * ∑ n ∈ F, ((‖d S n‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : (fun t => inner ℂ (g t) (S.m' t)) =
          fun t => ∑ n ∈ F, inner ℂ (d S n) (modeExp S n t • S.m' t) := by
        ext t; dsimp only [g]; rw [sum_inner]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [inner_smul_left, inner_smul_right]
        congr 1; dsimp only [modeExp, modeExpPos]
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [h1, intervalIntegral_sum F]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hcomm := (innerSL ℂ (d S n)).intervalIntegral_comp_comm (modeExp_smul_m'_intervalIntegrable S n)
        simp only [innerSL_apply_apply] at hcomm
        rw [hcomm]
        have hd_mul : (∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.m' t) = ((L2 S : ℝ) : ℂ) • d S n := by
          dsimp only [d]; rw [smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel hL.ne',
            Complex.ofReal_one, one_smul]
        rw [hd_mul, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap, Complex.ofReal_pow]
      · intro n _
        exact clm_intervalIntegrable (innerSL ℂ (d S n)) (modeExp_smul_m'_intervalIntegrable S n)
    have hnorm_g : (∫ t in (0 : ℝ)..(L2 S), ‖g t‖ ^ 2) = L2 S * ∑ n ∈ F, ‖d S n‖ ^ 2 := by
      have hC : (∫ t in (0 : ℝ)..(L2 S), inner ℂ (g t) (g t)) =
          ((L2 S : ℝ) : ℂ) * ∑ n ∈ F, ((‖d S n‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : (fun t => inner ℂ (g t) (g t)) =
            fun t => ∑ n ∈ F, ∑ k ∈ F, (modeExp S n t * modeExpPos S k t) * inner ℂ (d S n) (d S k) := by
          ext t; dsimp only [g]; rw [sum_inner]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_left, inner_smul_right]
          have hconj : starRingEnd ℂ (modeExpPos S n t) = modeExp S n t := by
            dsimp only [modeExp, modeExpPos]
            rw [← Complex.exp_conj]; congr 1
            simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
          rw [hconj]; ring
        rw [h1, intervalIntegral_sum F]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [intervalIntegral_sum F]
          · simp_rw [intervalIntegral.integral_mul_const, modeExp_ortho S n]
            rw [Finset.sum_eq_single n]
            · simp only [ite_true, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
                ← Complex.ofReal_pow]
            · intro k _ hkn; simp [Ne.symm hkn]
            · intro hnot; exact absurd hn hnot
          · intro k _
            exact ((by unfold modeExp modeExpPos; fun_prop :
              Continuous fun t => modeExp S n t * modeExpPos S k t * inner ℂ (d S n) (d S k)).intervalIntegrable _ _)
        · intro n _
          exact ((by unfold modeExp modeExpPos; fun_prop :
            Continuous fun t => ∑ k ∈ F, modeExp S n t * modeExpPos S k t * inner ℂ (d S n) (d S k)).intervalIntegrable _ _)
      have hre := congrArg Complex.re hC
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm ((hg_cont.inner hg_cont).intervalIntegrable (μ := volume) 0 (L2 S))
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm] at hre
      have hL_eq : (∫ t in (0 : ℝ)..(L2 S), (inner ℂ (g t) (g t)).re) =
          ∫ t in (0 : ℝ)..(L2 S), ‖g t‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [inner_self_eq_norm_sq_to_K]
        simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hL_eq, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      exact hre
    have hre_gm : (∫ t in (0 : ℝ)..(L2 S), (inner ℂ (g t) (S.m' t)).re) =
        L2 S * ∑ n ∈ F, ‖d S n‖ ^ 2 := by
      have hgm_int : IntervalIntegrable (fun t => inner ℂ (g t) (S.m' t)) volume 0 (L2 S) := by
        have h1 : (fun t => inner ℂ (g t) (S.m' t)) =
            fun t => ∑ n ∈ F, inner ℂ (d S n) (modeExp S n t • S.m' t) := by
          ext t; dsimp only [g]; rw [sum_inner]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [inner_smul_left, inner_smul_right]
          congr 1; dsimp only [modeExp, modeExpPos]
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [h1]
        exact intervalIntegrable_finset_sum F fun n _ =>
          clm_intervalIntegrable (innerSL ℂ (d S n)) (modeExp_smul_m'_intervalIntegrable S n)
      have hre := congrArg Complex.re hinner_gm
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm hgm_int
      simp only [Complex.reCLM_apply] at hcomm
      rw [← hcomm, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      exact hre
    have hdiff_nn : 0 ≤ ∫ t in (0 : ℝ)..(L2 S), ‖S.m' t - g t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hL.le fun t _ => sq_nonneg _
    have hgm_re_int : IntervalIntegrable (fun t => (inner ℂ (g t) (S.m' t)).re) volume 0 (L2 S) := by
      have h1 : (fun t => inner ℂ (g t) (S.m' t)) =
          fun t => ∑ n ∈ F, inner ℂ (d S n) (modeExp S n t • S.m' t) := by
        ext t; dsimp only [g]; rw [sum_inner]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [inner_smul_left, inner_smul_right]
        congr 1; dsimp only [modeExp, modeExpPos]
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hint : IntervalIntegrable (fun t => inner ℂ (g t) (S.m' t)) volume 0 (L2 S) := by
        rw [h1]
        exact intervalIntegrable_finset_sum F fun n _ =>
          clm_intervalIntegrable (innerSL ℂ (d S n)) (modeExp_smul_m'_intervalIntegrable S n)
      exact rclm_intervalIntegrable Complex.reCLM hint
    have hexp : (∫ t in (0 : ℝ)..(L2 S), ‖S.m' t - g t‖ ^ 2) =
        (∫ t in (0 : ℝ)..(L2 S), ‖S.m' t‖ ^ 2) - 2 * (∫ t in (0 : ℝ)..(L2 S), (inner ℂ (g t) (S.m' t)).re) +
        (∫ t in (0 : ℝ)..(L2 S), ‖g t‖ ^ 2) := by
      have hpt : ∀ t : ℝ, ‖S.m' t - g t‖ ^ 2 = ‖S.m' t‖ ^ 2 - 2 * (inner ℂ (g t) (S.m' t)).re + ‖g t‖ ^ 2 := by
        intro t
        rw [norm_sub_sq (𝕜 := ℂ) (S.m' t) (g t), RCLike.re_eq_complex_re,
          ← Complex.conj_re, inner_conj_symm]
      simp_rw [hpt]
      have hg2_int : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 (L2 S) :=
        (by fun_prop : Continuous fun t => ‖g t‖ ^ 2).intervalIntegrable 0 (L2 S)
      rw [intervalIntegral.integral_add (hm'2_int.sub (hgm_re_int.const_mul 2)) hg2_int,
        intervalIntegral.integral_sub hm'2_int (hgm_re_int.const_mul 2),
        intervalIntegral.integral_const_mul]
    rw [hexp, hre_gm, hnorm_g] at hdiff_nn
    rw [one_div_mul_eq_div, le_div_iff₀ hL]
    linarith
  -- Convert `‖d n‖² = ω_p² * (n + 1/2)² * ‖c n‖²`!
  have hconv : (fun n : ℤ => ((n : ℝ) + 1 / 2) ^ 2 * ‖c S n‖ ^ 2) =
      fun n => (1 / S.ωp ^ 2) * ‖d S n‖ ^ 2 := by
    ext n
    rw [d_eq_I_mul_c S n, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp only [modeFreq]
    field_simp [S.hωp.ne']
  rw [hconv]
  exact hd_summ.mul_left _

/-- **Derived `B65` (`hnontrivial`)**: nontriviality of `mH` forces `∃ n : ℤ, c n ≠ 0`
via Fourier completeness on `AddCircle (Tp S)` (`hasSum_fourier_series_apply_of_summable`). -/
private lemma c_nontrivial (S : AntiperiodicFloquetSolution ℋ V) :
    ∃ n : ℤ, c S n ≠ 0 := by
  by_contra hall0
  push Not at hall0
  have hTp : 0 < Tp S := Tp_pos S
  have : Fact (0 < Tp S) := ⟨hTp⟩
  have hm_cont : Continuous S.mH := mH_continuous S
  have hall_zero : ∀ t : ℝ, S.mH t = 0 := by
    intro t0
    set w : ℋ := S.mH t0
    let g : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * (t : ℂ)) * inner ℂ w (S.mH t)
    have hg_cont : Continuous g :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (-Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * (t : ℂ))).mul
        (continuous_const.inner hm_cont)
    have hg_per : Function.Periodic g (Tp S) := by
      intro t
      dsimp only [g]
      have hanti : S.mH (t + Tp S) = -S.mH t := S.hmH_anti t
      rw [hanti, inner_neg_right]
      have hexp : Complex.exp (-Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * ((t + Tp S : ℝ) : ℂ)) =
          -Complex.exp (-Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * (t : ℂ)) := by
        dsimp only [Tp]
        have hω : (S.ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hωp.ne'
        have harg : -Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * ((t + 2 * Real.pi / S.ωp : ℝ) : ℂ) =
            -Complex.I * ((S.ωp / 2 : ℝ) : ℂ) * (t : ℂ) - Real.pi * Complex.I := by
          push_cast; field_simp [hω]; ring
        rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
      rw [hexp]; ring
    let Gmap : C(AddCircle (Tp S), ℂ) :=
      ⟨hg_per.lift, continuous_quot_lift _ hg_cont⟩
    have hfc_zero : ∀ n : ℤ, AddCircle.fourierCoeff Gmap n = 0 := by
      intro n
      rw [AddCircle.fourierCoeff_eq_intervalIntegral Gmap n 0, zero_add]
      have hintegrand : ∀ t : ℝ,
          AddCircle.fourier (-n) (t : AddCircle (Tp S)) • Gmap (t : AddCircle (Tp S)) =
          modeExp S n t * inner ℂ w (S.mH t) := by
        intro t
        rw [AddCircle.fourier_coe_apply, smul_eq_mul]
        change Complex.exp (2 * Real.pi * Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ) / ((Tp S : ℝ) : ℂ)) * g t = _
        dsimp only [g, modeExp, modeFreq, Tp]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        have hω : (S.ωp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.hωp.ne'
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hω, hpi]; ring
      simp_rw [hintegrand]
      have hper_f : Function.Periodic (fun t : ℝ => modeExp S n t * inner ℂ w (S.mH t)) (Tp S) := by
        intro t
        dsimp only
        have hanti : S.mH (t + Tp S) = -S.mH t := S.hmH_anti t
        rw [modeExp_Tp_shift S n t, hanti, inner_neg_right]; ring
      have hcont_f : Continuous (fun t : ℝ => modeExp S n t * inner ℂ w (S.mH t)) :=
        (by unfold modeExp; fun_prop : Continuous (modeExp S n)).mul (continuous_const.inner hm_cont)
      have h2int : (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ w (S.mH t)) =
          2 * ∫ t in (0 : ℝ)..(Tp S), modeExp S n t * inner ℂ w (S.mH t) := by
        rw [L2_eq, two_mul, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_f.intervalIntegrable 0 (Tp S)) (hcont_f.intervalIntegrable (Tp S) (Tp S + Tp S))]
        have hshift : (∫ t in (Tp S)..(Tp S + Tp S), modeExp S n t * inner ℂ w (S.mH t)) =
            ∫ t in (0 : ℝ)..(Tp S), modeExp S n t * inner ℂ w (S.mH t) := by
          have hcomp := intervalIntegral.integral_comp_add_right
            (fun t => modeExp S n t * inner ℂ w (S.mH t)) (Tp S) (a := 0) (b := Tp S)
          simp only [zero_add] at hcomp
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun t _ => hper_f t
        rw [hshift]; ring
      have hcn_zero : (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ w (S.mH t)) = 0 := by
        have h1 : inner ℂ w (c S n) = 0 := by rw [hall0 n, inner_zero_right]
        rw [c_eq_integral S n, inner_smul_right] at h1
        have hL_ne : ((1 / L2 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero (L2_pos S).ne')
        have h2 : inner ℂ w (∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.mH t) = 0 :=
          (mul_eq_zero.mp h1).resolve_left hL_ne
        have hint_mH : IntervalIntegrable (fun t => modeExp S n t • S.mH t) volume 0 (L2 S) :=
          ((by unfold modeExp; fun_prop : Continuous (modeExp S n)).smul hm_cont).intervalIntegrable _ _
        have hcomm := (innerSL ℂ w).intervalIntegral_comp_comm hint_mH
        simp only [innerSL_apply_apply, inner_smul_right] at hcomm
        rwa [← hcomm] at h2
      rw [h2int] at hcn_zero
      have hTp_zero : (∫ t in (0 : ℝ)..(Tp S), modeExp S n t * inner ℂ w (S.mH t)) = 0 :=
        (mul_eq_zero.mp hcn_zero).resolve_left (by norm_num)
      rw [hTp_zero, smul_zero]
    have hsumm : Summable (AddCircle.fourierCoeff Gmap) := by
      rw [show AddCircle.fourierCoeff Gmap = 0 from funext hfc_zero]
      exact summable_zero
    have hsum := AddCircle.hasSum_fourier_series_apply_of_summable hsumm (t0 : AddCircle (Tp S))
    have hzero_sum : (fun i => AddCircle.fourierCoeff Gmap i • AddCircle.fourier i (t0 : AddCircle (Tp S))) = fun _ => 0 := by
      ext i; simp [hfc_zero i]
    rw [hzero_sum] at hsum
    have hGt0 : Gmap (t0 : AddCircle (Tp S)) = 0 := hsum.unique hasSum_zero
    change g t0 = 0 at hGt0
    dsimp only [g] at hGt0
    have hinner0 : inner ℂ w (S.mH t0) = 0 :=
      (mul_eq_zero.mp hGt0).resolve_left (Complex.exp_ne_zero _)
    exact inner_self_eq_zero.mp hinner0
  obtain ⟨t0, ht0⟩ := S.hmH_nontrivial
  exact ht0 (hall_zero t0)

/-- **Derived `B67` (`hmode_weak`)**: multiplying the time-domain weak PDE `S.hpde_weak w` by
`modeExp S n t` and integrating over `[0, 2 T_p]` yields the exact coupled harmonic mode equation! -/
private lemma mode_weak_eq (S : AntiperiodicFloquetSolution ℋ V) (n : ℤ) (w : V) :
    inner ℂ w (S.h0 (cV S n)) +
      ((modeFreq S n : ℝ) : ℂ) * inner ℂ (S.ι w) (S.G (c S n)) +
      (Complex.I * ((modeFreq S n : ℝ) : ℂ)) * inner ℂ (S.ι w) (S.Dα (c S n)) +
      ((1 / 2 : ℝ) : ℂ) * inner ℂ (S.ι w) (S.F (c S (n - 1) + c S (n + 1))) = 0 := by
  have hL : 0 < L2 S := L2_pos S
  have hmH_cont : Continuous S.mH := mH_continuous S
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 (L2 S))),
      modeExp S n t * (inner ℂ w (S.h0 (S.m t)) +
        inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t)) +
        (Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t))) = 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self (S.hpde_weak w)] with t ht
    rw [ht, mul_zero]
  have hint_zero : (∫ t in (0 : ℝ)..(L2 S),
      modeExp S n t * (inner ℂ w (S.h0 (S.m t)) +
        inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t)) +
        (Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) = 0 := by
    rw [intervalIntegral.integral_of_le hL.le]
    exact MeasureTheory.integral_eq_zero_of_ae hae
  have hT1_int : IntervalIntegrable (fun t => modeExp S n t * inner ℂ w (S.h0 (S.m t))) volume 0 (L2 S) := by
    have h1 : (fun t => modeExp S n t * inner ℂ w (S.h0 (S.m t))) =
        fun t => inner ℂ w (S.h0 (modeExp S n t • S.m t)) := by
      ext t; simp [map_smul, inner_smul_right]
    rw [h1]
    exact clm_intervalIntegrable (innerSL ℂ w) (clm_intervalIntegrable S.h0 (modeExp_smul_m_intervalIntegrable S n))
  have hT2_int : IntervalIntegrable
      (fun t => modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t))) volume 0 (L2 S) := by
    let T : ℋ →L[ℂ] ℂ := (innerSL ℂ (S.ι w)).comp ((-Complex.I) • S.G + S.Dα)
    have h1 : (fun t => modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t))) =
        fun t => T (modeExp S n t • S.m' t) := by
      ext t; rw [map_smul, smul_eq_mul]; rfl
    rw [h1]
    exact clm_intervalIntegrable T (modeExp_smul_m'_intervalIntegrable S n)
  have hcos_id : ∀ t : ℝ,
      modeExp S n t * (Real.cos (S.ωp * t) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * (modeExp S (n - 1) t + modeExp S (n + 1) t) := by
    intro t
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
    dsimp only [modeExp, modeFreq]
    rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -Complex.I * ((((n : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * (t : ℂ) +
        (S.ωp : ℂ) * (t : ℂ) * Complex.I =
        -Complex.I * (((((n - 1 : ℤ) : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * (t : ℂ) := by
      push_cast; ring
    have h2 : -Complex.I * ((((n : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * (t : ℂ) +
        -((S.ωp : ℂ) * (t : ℂ)) * Complex.I =
        -Complex.I * (((((n + 1 : ℤ) : ℝ) + 1 / 2) * S.ωp : ℝ) : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [h1, h2]; push_cast; ring
  have hmH_exp_int : ∀ k : ℤ, IntervalIntegrable (fun t => modeExp S k t • S.mH t) volume 0 (L2 S) :=
    fun k => ((by unfold modeExp; fun_prop : Continuous (modeExp S k)).smul hmH_cont).intervalIntegrable _ _
  have hT3_int : IntervalIntegrable
      (fun t => modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) volume 0 (L2 S) := by
    let U : ℋ →L[ℂ] ℂ := (innerSL ℂ (S.ι w)).comp S.F
    have h1 : (fun t => modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) =
        fun t => ((1 / 2 : ℝ) : ℂ) * (U (modeExp S (n - 1) t • S.mH t) + U (modeExp S (n + 1) t • S.mH t)) := by
      ext t; rw [← mul_assoc, hcos_id t]; dsimp only [U]; simp [map_smul]; ring
    rw [h1]
    exact ((clm_intervalIntegrable U (hmH_exp_int (n - 1))).add
      (clm_intervalIntegrable U (hmH_exp_int (n + 1)))).const_mul _
  have hsplit : (∫ t in (0 : ℝ)..(L2 S),
      modeExp S n t * (inner ℂ w (S.h0 (S.m t)) +
        inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t)) +
        (Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) =
      (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ w (S.h0 (S.m t))) +
      (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t))) +
      (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) := by
    have hfn : ∀ t, modeExp S n t * (inner ℂ w (S.h0 (S.m t)) +
        inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t)) +
        (Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t))) =
        modeExp S n t * inner ℂ w (S.h0 (S.m t)) +
        modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t)) +
        modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t))) := fun t => by ring
    simp_rw [hfn]
    rw [intervalIntegral.integral_add (hT1_int.add hT2_int) hT3_int,
      intervalIntegral.integral_add hT1_int hT2_int]
  rw [hsplit] at hint_zero
  have h1 : ((1 / L2 S : ℝ) : ℂ) * (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ w (S.h0 (S.m t))) =
      inner ℂ w (S.h0 (cV S n)) := by
    let T1 : V →L[ℂ] ℂ := (innerSL ℂ w).comp S.h0
    have hrew : (fun t => modeExp S n t * inner ℂ w (S.h0 (S.m t))) = fun t => T1 (modeExp S n t • S.m t) := by
      ext t; dsimp only [T1]; simp [map_smul]
    rw [hrew, T1.intervalIntegral_comp_comm (modeExp_smul_m_intervalIntegrable S n)]
    dsimp only [T1, cV]; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right]
  have h2 : ((1 / L2 S : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t))) =
      ((modeFreq S n : ℝ) : ℂ) * inner ℂ (S.ι w) (S.G (c S n)) +
      (Complex.I * ((modeFreq S n : ℝ) : ℂ)) * inner ℂ (S.ι w) (S.Dα (c S n)) := by
    let T2 : ℋ →L[ℂ] ℂ := (innerSL ℂ (S.ι w)).comp ((-Complex.I) • S.G + S.Dα)
    have hrew : (fun t => modeExp S n t * inner ℂ (S.ι w) ((-Complex.I) • S.G (S.m' t) + S.Dα (S.m' t))) =
        fun t => T2 (modeExp S n t • S.m' t) := by
      ext t; rw [map_smul, smul_eq_mul]; rfl
    rw [hrew, T2.intervalIntegral_comp_comm (modeExp_smul_m'_intervalIntegrable S n)]
    have hmul : ((1 / L2 S : ℝ) : ℂ) * T2 (∫ t in (0 : ℝ)..(L2 S), modeExp S n t • S.m' t) =
        T2 (d S n) := by
      dsimp only [d]; rw [map_smul, smul_eq_mul]
    rw [hmul, d_eq_I_mul_c S n]
    have hT2_eval : ∀ x : ℋ, T2 x = inner ℂ (S.ι w) ((-Complex.I) • S.G x + S.Dα x) := fun _ => rfl
    rw [hT2_eval, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
    have hII : -Complex.I * (Complex.I * (modeFreq S n : ℂ)) = (modeFreq S n : ℂ) := by
      calc -Complex.I * (Complex.I * (modeFreq S n : ℂ))
          = -(Complex.I * Complex.I) * (modeFreq S n : ℂ) := by ring
        _ = (modeFreq S n : ℂ) := by rw [Complex.I_mul_I]; ring
    linear_combination inner ℂ (S.ι w) (S.G (c S n)) * hII
  have h3 : ((1 / L2 S : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..(L2 S), modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) =
      ((1 / 2 : ℝ) : ℂ) * inner ℂ (S.ι w) (S.F (c S (n - 1) + c S (n + 1))) := by
    let U : ℋ →L[ℂ] ℂ := (innerSL ℂ (S.ι w)).comp S.F
    have hrew : (fun t => modeExp S n t * ((Real.cos (S.ωp * t) : ℂ) * inner ℂ (S.ι w) (S.F (S.mH t)))) =
        fun t => ((1 / 2 : ℝ) : ℂ) * (U (modeExp S (n - 1) t • S.mH t) + U (modeExp S (n + 1) t • S.mH t)) := by
      ext t; rw [← mul_assoc, hcos_id t]; dsimp only [U]; simp [map_smul]; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (clm_intervalIntegrable U (hmH_exp_int (n - 1)))
        (clm_intervalIntegrable U (hmH_exp_int (n + 1))),
      U.intervalIntegral_comp_comm (hmH_exp_int (n - 1)),
      U.intervalIntegral_comp_comm (hmH_exp_int (n + 1))]
    have hmul : ((1 / L2 S : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) *
        (U (∫ t in (0 : ℝ)..(L2 S), modeExp S (n - 1) t • S.mH t) +
         U (∫ t in (0 : ℝ)..(L2 S), modeExp S (n + 1) t • S.mH t))) =
        ((1 / 2 : ℝ) : ℂ) * (U (c S (n - 1)) + U (c S (n + 1))) := by
      rw [c_eq_integral S (n - 1), c_eq_integral S (n + 1)]
      simp only [map_smul, smul_eq_mul]; ring
    rw [hmul]
    dsimp only [U]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_add, inner_add_right]
  have htot := congrArg (((1 / L2 S : ℝ) : ℂ) * ·) hint_zero
  rw [mul_zero, mul_add, mul_add, h1, h2, h3] at htot
  linear_combination htot

/-- **Theorem 4, Part 2 (Time-Domain Strict No-RWA Subharmonic Threshold Eq. `(6.3)`)**:
Every nontrivial `T_p`-antiperiodic weak solution `S : AntiperiodicFloquetSolution ℋ V` of the
time-domain linearized damped LLG equation Eq. `(6.1)` on `H¹_loc(ℝ; ℋ) ∩ L²_loc(ℝ; V)` satisfies
the STRICT inequality `S.αmin * S.ωp / S.γ0 < S.hpInf`. -/
theorem thm4_part2_strict_threshold_timeDomain (S : AntiperiodicFloquetSolution ℋ V) :
    S.αmin * S.ωp / S.γ0 < S.hpInf := by
  let Vsub : Submodule ℂ ℋ := LinearMap.range S.ι.toLinearMap
  have hV_dense : Dense (Vsub : Set ℋ) := S.hι_dense
  let eV : V ≃ₗ[ℂ] Vsub := LinearEquiv.ofInjective S.ι.toLinearMap S.hι_inj
  have heV_apply : ∀ v : V, ((eV v : Vsub) : ℋ) = S.ι v := fun _ => rfl
  have hG_neg_sa : IsSelfAdjoint (-S.G) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hsymm : ∀ x y : ℋ, inner ℂ (S.G x) y = inner ℂ x (S.G y) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.hG_sa
    intro x y
    change inner ℂ (-(S.G x)) y = inner ℂ x (-(S.G y))
    rw [inner_neg_left, inner_neg_right, hsymm x y]
  have hh0_symm : ∀ u v : V, inner ℂ (S.h0 u) v = inner ℂ u (S.h0 v) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp S.hh0_sa
  let Fsol : HalfIntegerFloquetSolution ℋ :=
    { ωp := S.ωp
      hωp := S.hωp
      αmin := S.αmin
      hαmin := S.hαmin
      αmax := S.αmax
      hαle := S.hαle
      γ0 := S.γ0
      hγ0 := S.hγ0
      hpInf := S.hpInf
      hhpInf := S.hhpInf
      V := Vsub
      hV_dense := hV_dense
      c := c S
      hc_mem := fun n => ⟨cV S n, rfl⟩
      conjOp := S.conjOp
      hconj_norm := S.hconj_norm
      hreal := c_real S
      hnontrivial := c_nontrivial S
      hH1 := c_H1_summable S
      h0Form := fun u v => inner ℂ (eV.symm u) (S.h0 (eV.symm v))
      hh0Form_herm := fun u v => by
        rw [← inner_conj_symm, hh0_symm]
      hh0Form_zero_right := fun w => by
        simp only [map_zero, inner_zero_right]
      G := -S.G
      hG_sa := hG_neg_sa
      Dα := S.Dα
      hDα_sa := S.hDα_sa
      hDα_lower := S.hDα_lower
      hDα_upper := S.hDα_upper
      F := S.F
      hF_sa := S.hF_sa
      hF_norm := S.hF_norm
      hF_conj := S.hF_conj
      hmode_weak := fun n w => by
        have hcn : eV.symm ⟨c S n, ⟨cV S n, rfl⟩⟩ = cV S n :=
          eV.symm_apply_apply (cV S n)
        have hw_eq : S.ι (eV.symm w) = (w : ℋ) := by
          have := eV.apply_symm_apply w
          exact congrArg Subtype.val this
        have hmode := mode_weak_eq S n (eV.symm w)
        rw [hw_eq] at hmode
        rw [hcn]
        have hnegG : (-S.G) (c S n) = -(S.G (c S n)) := rfl
        rw [hnegG, inner_neg_right, mul_neg, sub_neg_eq_add]
        exact hmode }
  exact Theorem4.thm4_part2_strict_threshold Fsol

end TimeDomainDerivation

end MagnonLaws.Theorem4TimeDomain
