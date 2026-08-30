/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.HypercontractiveApplications
import FABL.Chapter05.BiasedMajorityGaussianLimit
import FABL.Chapter05.GaussianIsoperimetricAsymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian quadrant asymptotics

Book item: Exercise 9.24 and equation (9.17).

For a fixed positive correlation below one, this module evaluates the weighted bivariate Gaussian
tail integral in (9.17), compares the common-threshold quadrant probability with the corresponding
power of its one-dimensional mass, and records the book's soft-power asymptotic using a logarithmic
power-law interface.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology

namespace FABL

/-- Regard a positive correlation as an element of the full open correlation interval. -/
def positiveCorrelation (ρ : Ioo (0 : ℝ) 1) : Ioo (-1 : ℝ) 1 :=
  ⟨ρ, by constructor <;> linarith [ρ.2.1, ρ.2.2]⟩

/-- Conditional variance `1-ρ²` of the second coordinate given the first. -/
def correlationResidualVariance (ρ : Ioo (0 : ℝ) 1) : ℝ≥0 :=
  ⟨1 - (ρ : ℝ) ^ 2, by nlinarith [ρ.2.1, ρ.2.2]⟩

@[simp] theorem coe_correlationResidualVariance (ρ : Ioo (0 : ℝ) 1) :
    (correlationResidualVariance ρ : ℝ) = 1 - (ρ : ℝ) ^ 2 :=
  rfl

theorem correlationResidualVariance_pos (ρ : Ioo (0 : ℝ) 1) :
    0 < (correlationResidualVariance ρ : ℝ) := by
  change 0 < 1 - (ρ : ℝ) ^ 2
  nlinarith [ρ.2.1, ρ.2.2]

theorem correlationResidualVariance_ne_zero (ρ : Ioo (0 : ℝ) 1) :
    correlationResidualVariance ρ ≠ 0 := by
  exact_mod_cast (correlationResidualVariance_pos ρ).ne'

/-- The bivariate standard-Gaussian density with correlation `ρ`, factored into the first
marginal and the conditional second-coordinate density. -/
noncomputable def correlatedGaussianDensity
    (ρ : Ioo (0 : ℝ) 1) (z₁ z₂ : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z₁ *
    gaussianPDFReal ((ρ : ℝ) * z₁) (correlationResidualVariance ρ) z₂

theorem correlatedGaussianDensity_nonneg
    (ρ : Ioo (0 : ℝ) 1) (z₁ z₂ : ℝ) :
    0 ≤ correlatedGaussianDensity ρ z₁ z₂ :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)

theorem correlatedGaussianDensity_pos
    (ρ : Ioo (0 : ℝ) 1) (z₁ z₂ : ℝ) :
    0 < correlatedGaussianDensity ρ z₁ z₂ :=
  mul_pos (gaussianPDFReal_pos 0 1 z₁ (by norm_num))
    (gaussianPDFReal_pos ((ρ : ℝ) * z₁) (correlationResidualVariance ρ) z₂
      (correlationResidualVariance_ne_zero ρ))

private theorem hasDerivAt_gaussianPDFReal_posVariance
    (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v)
      (-(x - μ) / (v : ℝ) * gaussianPDFReal μ v x) x := by
  rw [show gaussianPDFReal μ v = fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ))) by
    funext y
    rfl]
  have hinner : HasDerivAt
      (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * (v : ℝ)))
      (-(x - μ) / (v : ℝ)) x := by
    rw [show (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * (v : ℝ))) =
        fun y ↦ -(1 / (2 * (v : ℝ))) * (y - μ) ^ 2 by
      funext y
      ring]
    apply ((((hasDerivAt_id x).sub_const μ).pow 2).const_mul
      (-(1 / (2 * (v : ℝ))))).congr_deriv
    simp only [id_eq]
    field_simp [hv.ne']
    ring
  exact (hinner.exp.const_mul
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹).congr_deriv (by ring)

private theorem tendsto_gaussianPDFReal_posVariance_atTop
    (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    Tendsto (gaussianPDFReal μ v) atTop (𝓝 0) := by
  rw [show gaussianPDFReal μ v = fun y : ℝ ↦
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(y - μ) ^ 2 / (2 * (v : ℝ))) by
    funext y
    rfl]
  have hshift : Tendsto (fun y : ℝ ↦ y - μ) atTop atTop :=
    by simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-μ) tendsto_id
  have hsquare : Tendsto (fun y : ℝ ↦ (y - μ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hshift
  have hneg : Tendsto (fun y : ℝ ↦ -(y - μ) ^ 2 / (2 * (v : ℝ)))
      atTop atBot := by
    have hdenom : 0 < 2 * (v : ℝ) := by positivity
    have hconst : -(1 / (2 * (v : ℝ))) < 0 :=
      neg_neg_of_pos (one_div_pos.mpr hdenom)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hsquare.const_mul_atTop_of_neg hconst
  simpa only [Function.comp_apply, mul_zero] using
    (Real.tendsto_exp_atBot.comp hneg).const_mul
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

private theorem integrable_centered_mul_gaussianPDFReal
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x : ℝ ↦ (x - μ) * gaussianPDFReal μ v x) := by
  have hcentered : Integrable (fun x : ℝ ↦ x - μ) (gaussianReal μ v) :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) (1 : ℝ≥0)).integrable
      (by norm_num)).sub (integrable_const μ)
  rw [gaussianReal_of_var_ne_zero μ hv] at hcentered
  have hconverted :=
    (integrable_withDensity_iff
      (measurable_gaussianPDF μ v)
      (Eventually.of_forall fun _ ↦ lt_top_iff_ne_top.mpr gaussianPDF_ne_top)).mp hcentered
  simpa only [gaussianPDF,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg μ v _)] using hconverted

/-- First centered moment of a positive-variance Gaussian upper tail. -/
theorem integral_Ioi_centered_mul_gaussianPDFReal
    (μ t : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    (∫ x : ℝ in Ioi t, (x - μ) * gaussianPDFReal μ v x) =
      (v : ℝ) * gaussianPDFReal μ v t := by
  let F : ℝ → ℝ := fun x ↦ -(v : ℝ) * gaussianPDFReal μ v x
  have hderiv : ∀ x ∈ Ici t,
      HasDerivAt F ((x - μ) * gaussianPDFReal μ v x) x := by
    intro x _
    apply ((hasDerivAt_gaussianPDFReal_posVariance μ hv x).const_mul
      (-(v : ℝ))).congr_deriv
    field_simp [hv.ne']
  have hint : IntegrableOn
      (fun x : ℝ ↦ (x - μ) * gaussianPDFReal μ v x) (Ioi t) :=
    (integrable_centered_mul_gaussianPDFReal μ (by exact_mod_cast hv.ne')).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using
      (tendsto_gaussianPDFReal_posVariance_atTop μ hv).const_mul (-(v : ℝ))
  have hfund := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa [F] using hfund

theorem correlatedGaussianDensity_formula
    (ρ : Ioo (0 : ℝ) 1) (z₁ z₂ : ℝ) :
    correlatedGaussianDensity ρ z₁ z₂ =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (2 * Real.pi * (1 - (ρ : ℝ) ^ 2)))⁻¹ *
          Real.exp
            (-(z₁ ^ 2 - 2 * (ρ : ℝ) * z₁ * z₂ + z₂ ^ 2) /
              (2 * (1 - (ρ : ℝ) ^ 2))) := by
  unfold correlatedGaussianDensity
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
    coe_correlationResidualVariance]
  rw [show
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z₁ ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi * (1 - (ρ : ℝ) ^ 2)))⁻¹ *
            Real.exp (-(z₂ - (ρ : ℝ) * z₁) ^ 2 /
              (2 * (1 - (ρ : ℝ) ^ 2)))) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (2 * Real.pi * (1 - (ρ : ℝ) ^ 2)))⁻¹ *
            (Real.exp (-z₁ ^ 2 / 2) *
              Real.exp (-(z₂ - (ρ : ℝ) * z₁) ^ 2 /
                (2 * (1 - (ρ : ℝ) ^ 2)))) by ring]
  rw [← Real.exp_add]
  congr 1
  have hv : 1 - (ρ : ℝ) ^ 2 ≠ 0 :=
    (correlationResidualVariance_pos ρ).ne'
  field_simp [hv]
  ring

theorem correlatedGaussianDensity_comm
    (ρ : Ioo (0 : ℝ) 1) (z₁ z₂ : ℝ) :
    correlatedGaussianDensity ρ z₁ z₂ =
      correlatedGaussianDensity ρ z₂ z₁ := by
  rw [correlatedGaussianDensity_formula, correlatedGaussianDensity_formula]
  congr 3
  ring

/-- Integrating the conditional centered factor in the second coordinate removes one factor of
the residual variance. -/
theorem integral_Ioi_second_centered_mul_correlatedGaussianDensity
    (ρ : Ioo (0 : ℝ) 1) (z₁ t : ℝ) :
    (∫ z₂ : ℝ in Ioi t,
      (z₂ - (ρ : ℝ) * z₁) * correlatedGaussianDensity ρ z₁ z₂) =
      (1 - (ρ : ℝ) ^ 2) * correlatedGaussianDensity ρ z₁ t := by
  rw [show (fun z₂ : ℝ ↦
      (z₂ - (ρ : ℝ) * z₁) * correlatedGaussianDensity ρ z₁ z₂) =
      fun z₂ ↦ gaussianPDFReal 0 1 z₁ *
        ((z₂ - (ρ : ℝ) * z₁) *
          gaussianPDFReal ((ρ : ℝ) * z₁)
            (correlationResidualVariance ρ) z₂) by
    funext z₂
    simp [correlatedGaussianDensity]
    ring]
  rw [integral_const_mul,
    integral_Ioi_centered_mul_gaussianPDFReal
      ((ρ : ℝ) * z₁) t (correlationResidualVariance_pos ρ)]
  change gaussianPDFReal 0 1 z₁ *
      ((1 - (ρ : ℝ) ^ 2) *
        gaussianPDFReal ((ρ : ℝ) * z₁) (correlationResidualVariance ρ) t) = _
  simp only [correlatedGaussianDensity]
  ring

/-- The symmetric first-coordinate version of the preceding integral. -/
theorem integral_Ioi_first_centered_mul_correlatedGaussianDensity
    (ρ : Ioo (0 : ℝ) 1) (z₂ t : ℝ) :
    (∫ z₁ : ℝ in Ioi t,
      (z₁ - (ρ : ℝ) * z₂) * correlatedGaussianDensity ρ z₁ z₂) =
      (1 - (ρ : ℝ) ^ 2) * correlatedGaussianDensity ρ t z₂ := by
  rw [show (fun z₁ : ℝ ↦
      (z₁ - (ρ : ℝ) * z₂) * correlatedGaussianDensity ρ z₁ z₂) =
      fun z₁ ↦ (z₁ - (ρ : ℝ) * z₂) * correlatedGaussianDensity ρ z₂ z₁ by
    funext z₁
    rw [correlatedGaussianDensity_comm]]
  rw [show (fun z₁ : ℝ ↦
      (z₁ - (ρ : ℝ) * z₂) * correlatedGaussianDensity ρ z₂ z₁) =
      fun z₁ ↦ gaussianPDFReal 0 1 z₂ *
        ((z₁ - (ρ : ℝ) * z₂) *
          gaussianPDFReal ((ρ : ℝ) * z₂)
            (correlationResidualVariance ρ) z₁) by
    funext z₁
    simp [correlatedGaussianDensity]
    ring]
  rw [integral_const_mul,
    integral_Ioi_centered_mul_gaussianPDFReal
      ((ρ : ℝ) * z₂) t (correlationResidualVariance_pos ρ)]
  change gaussianPDFReal 0 1 z₂ *
      ((1 - (ρ : ℝ) ^ 2) *
        gaussianPDFReal ((ρ : ℝ) * z₂) (correlationResidualVariance ρ) t) = _
  rw [correlatedGaussianDensity_comm]
  simp only [correlatedGaussianDensity]
  ring

/-- The weighted double tail integral in equation (9.17), before evaluating the density at the
corner. -/
theorem gaussian_weighted_quadrant_integral_eq_variance_sq_mul_density
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    (∫ z₁ : ℝ in Ioi t, ∫ z₂ : ℝ in Ioi t,
      (z₂ - (ρ : ℝ) * z₁) * (z₁ - (ρ : ℝ) * t) *
        correlatedGaussianDensity ρ z₁ z₂) =
      (1 - (ρ : ℝ) ^ 2) ^ 2 * correlatedGaussianDensity ρ t t := by
  calc
    (∫ z₁ : ℝ in Ioi t, ∫ z₂ : ℝ in Ioi t,
        (z₂ - (ρ : ℝ) * z₁) * (z₁ - (ρ : ℝ) * t) *
          correlatedGaussianDensity ρ z₁ z₂) =
        ∫ z₁ : ℝ in Ioi t,
          (z₁ - (ρ : ℝ) * t) *
            (∫ z₂ : ℝ in Ioi t,
              (z₂ - (ρ : ℝ) * z₁) *
                correlatedGaussianDensity ρ z₁ z₂) := by
      apply integral_congr_ae
      filter_upwards [] with z₁
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z₂
      ring
    _ = ∫ z₁ : ℝ in Ioi t,
        (z₁ - (ρ : ℝ) * t) *
          ((1 - (ρ : ℝ) ^ 2) *
            correlatedGaussianDensity ρ z₁ t) := by
      apply integral_congr_ae
      filter_upwards [] with z₁
      rw [integral_Ioi_second_centered_mul_correlatedGaussianDensity]
    _ = (1 - (ρ : ℝ) ^ 2) *
        (∫ z₁ : ℝ in Ioi t,
          (z₁ - (ρ : ℝ) * t) *
            correlatedGaussianDensity ρ z₁ t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z₁
      ring
    _ = (1 - (ρ : ℝ) ^ 2) *
        ((1 - (ρ : ℝ) ^ 2) * correlatedGaussianDensity ρ t t) := by
      rw [integral_Ioi_first_centered_mul_correlatedGaussianDensity]
    _ = (1 - (ρ : ℝ) ^ 2) ^ 2 * correlatedGaussianDensity ρ t t := by ring

theorem variance_sq_mul_correlatedGaussianDensity_diagonal
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    (1 - (ρ : ℝ) ^ 2) ^ 2 * correlatedGaussianDensity ρ t t =
      Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 3 / (2 * Real.pi) *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) := by
  rw [correlatedGaussianDensity_formula]
  have hvpos : 0 < 1 - (ρ : ℝ) ^ 2 := correlationResidualVariance_pos ρ
  have htwopi : 0 < 2 * Real.pi := by positivity
  have hsqrtv : 0 < Real.sqrt (1 - (ρ : ℝ) ^ 2) := Real.sqrt_pos.2 hvpos
  have hsqrtpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 htwopi
  have hsqrtMul :
      Real.sqrt (2 * Real.pi * (1 - (ρ : ℝ) ^ 2)) =
        Real.sqrt (2 * Real.pi) * Real.sqrt (1 - (ρ : ℝ) ^ 2) := by
    rw [Real.sqrt_mul htwopi.le]
  have hsqrtvSq : Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 2 =
      1 - (ρ : ℝ) ^ 2 := Real.sq_sqrt hvpos.le
  have hsqrtpiSq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt htwopi.le
  have hsqrtvFourth : Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 4 =
      (1 - (ρ : ℝ) ^ 2) ^ 2 := by
    calc
      Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 4 =
          (Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 2) ^ 2 := by ring
      _ = (1 - (ρ : ℝ) ^ 2) ^ 2 := by rw [hsqrtvSq]
  have hexponent :
      -(t ^ 2 - 2 * (ρ : ℝ) * t * t + t ^ 2) /
          (2 * (1 - (ρ : ℝ) ^ 2)) =
        -t ^ 2 / (1 + (ρ : ℝ)) := by
    have hρm : (1 : ℝ) - ρ ≠ 0 := by linarith [ρ.2.2]
    have hρp : (1 : ℝ) + ρ ≠ 0 := by linarith [ρ.2.1]
    field_simp [hρm, hρp]
    ring
  rw [hsqrtMul, hexponent]
  field_simp [hsqrtv.ne', hsqrtpi.ne']
  rw [hsqrtpiSq, hsqrtvFourth]
  ring

/-- Exercise 9.24(b), equation (9.17). -/
theorem gaussian_weighted_quadrant_integral
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    (∫ z₁ : ℝ in Ioi t, ∫ z₂ : ℝ in Ioi t,
      (z₂ - (ρ : ℝ) * z₁) * (z₁ - (ρ : ℝ) * t) *
        correlatedGaussianDensity ρ z₁ z₂) =
      Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 3 / (2 * Real.pi) *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) := by
  rw [gaussian_weighted_quadrant_integral_eq_variance_sq_mul_density,
    variance_sq_mul_correlatedGaussianDensity_diagonal]

/-! ## Quadrant bounds -/

/-- Common-threshold bivariate Gaussian upper-tail probability. -/
noncomputable def gaussianQuadrantAtThreshold
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) : ℝ :=
  gaussianQuadrantProbability (positiveCorrelation ρ)
    (standardGaussianUpperTailOpen (OrderDual.toDual t))

theorem gaussianQuadrantAtThreshold_eq_measure
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    gaussianQuadrantAtThreshold ρ t =
      (correlatedGaussianMeasure (ρ : ℝ) : Measure CorrelationPlane).real
        (gaussianUpperRightQuadrant t) := by
  unfold gaussianQuadrantAtThreshold gaussianQuadrantProbability
  congr 2
  exact standardGaussianUpperQuantile_upperTail t

/-- The Gaussian limit of Small-Set Expansion gives the sharp power upper bound. -/
theorem gaussianQuadrantAtThreshold_le_tail_rpow
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    gaussianQuadrantAtThreshold ρ t ≤
      standardGaussianUpperTail t ^ (2 / (1 + (ρ : ℝ)) : ℝ) := by
  let a : ℝ := 2 / (1 + (ρ : ℝ))
  have hineq : ∀ m : ℕ,
      noiseStability (ρ : ℝ) ⟨by linarith [ρ.2.1], ρ.2.2.le⟩
          (hammingUpperTailIndicator t (m + 1)) ≤
        (mean (hammingUpperTailIndicator t (m + 1))) ^ a := by
    intro m
    apply smallSetExpansion (hammingUpperTailIndicator t (m + 1))
      (mean (hammingUpperTailIndicator t (m + 1))) (ρ : ℝ)
    · intro x
      unfold hammingUpperTailIndicator
      split <;> simp
    · rfl
    · exact ⟨ρ.2.1.le, ρ.2.2.le⟩
  have hleft : Tendsto
      (fun m : ℕ ↦
        noiseStability (ρ : ℝ) ⟨by linarith [ρ.2.1], ρ.2.2.le⟩
          (hammingUpperTailIndicator t (m + 1)))
      atTop (𝓝 (gaussianQuadrantAtThreshold ρ t)) := by
    simpa only [Function.comp_def, gaussianQuadrantAtThreshold,
      positiveCorrelation] using
      (tendsto_noiseStability_hammingUpperTailIndicator t
        (positiveCorrelation ρ)).comp (tendsto_add_atTop_nat 1)
  have hmean : Tendsto (fun m : ℕ ↦
      mean (hammingUpperTailIndicator t (m + 1))) atTop
      (𝓝 (standardGaussianUpperTail t)) := by
    simpa only [mean] using tendsto_expect_hammingUpperTailIndicator t
  have hright : Tendsto (fun m : ℕ ↦
      (mean (hammingUpperTailIndicator t (m + 1))) ^ a) atTop
      (𝓝 (standardGaussianUpperTail t ^ a)) :=
    hmean.rpow_const (Or.inl (standardGaussianUpperTail_pos t).ne')
  exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hineq)

/-- Conditional threshold slope `(1-ρ)/sqrt(1-ρ²)`. -/
noncomputable def gaussianConditionalSlope (ρ : Ioo (0 : ℝ) 1) : ℝ :=
  (1 - (ρ : ℝ)) / Real.sqrt (1 - (ρ : ℝ) ^ 2)

theorem gaussianConditionalSlope_pos (ρ : Ioo (0 : ℝ) 1) :
    0 < gaussianConditionalSlope ρ := by
  unfold gaussianConditionalSlope
  exact div_pos (by linarith [ρ.2.2])
    (Real.sqrt_pos.2 (correlationResidualVariance_pos ρ))

theorem sqrt_residual_mul_gaussianConditionalSlope
    (ρ : Ioo (0 : ℝ) 1) :
    Real.sqrt (1 - (ρ : ℝ) ^ 2) * gaussianConditionalSlope ρ =
      1 - (ρ : ℝ) := by
  unfold gaussianConditionalSlope
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ (1 - (ρ : ℝ))
    (Real.sqrt_ne_zero'.mpr (correlationResidualVariance_pos ρ))

theorem gaussianQuadrantAtThreshold_ge_rectangle
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    (gaussianReal 0 1).real (Ioo t (t + 1 / t)) *
        standardGaussianUpperTail (gaussianConditionalSlope ρ * t) ≤
      gaussianQuadrantAtThreshold ρ t := by
  rw [gaussianQuadrantAtThreshold_eq_measure]
  change
    (gaussianReal 0 1).real (Ioo t (t + 1 / t)) *
        standardGaussianUpperTail (gaussianConditionalSlope ρ * t) ≤
      ((((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (gaussianCorrelationMap (ρ : ℝ))).real
          (gaussianUpperRightQuadrant t))
  rw [map_measureReal_apply (continuous_gaussianCorrelationMap (ρ : ℝ)).measurable
    (isOpen_gaussianUpperRightQuadrant t).measurableSet]
  rw [standardGaussianUpperTail_eq_measureReal_Ioi]
  have hproduct :
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
          (Ioo t (t + 1 / t) ×ˢ Ioi (gaussianConditionalSlope ρ * t)) =
        (gaussianReal 0 1).real (Ioo t (t + 1 / t)) *
          (gaussianReal 0 1).real (Ioi (gaussianConditionalSlope ρ * t)) := by
    unfold Measure.real
    rw [Measure.prod_prod, ENNReal.toReal_mul]
  rw [← hproduct]
  apply measureReal_mono (h₂ := by finiteness)
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  constructor
  · exact hu.1
  · change t < (ρ : ℝ) * u +
      Real.sqrt (1 - (ρ : ℝ) ^ 2) * v
    have hρu : (ρ : ℝ) * t < (ρ : ℝ) * u :=
      mul_lt_mul_of_pos_left hu.1 ρ.2.1
    have hsv :
        Real.sqrt (1 - (ρ : ℝ) ^ 2) *
            (gaussianConditionalSlope ρ * t) <
          Real.sqrt (1 - (ρ : ℝ) ^ 2) * v :=
      mul_lt_mul_of_pos_left hv
        (Real.sqrt_pos.2 (correlationResidualVariance_pos ρ))
    rw [← mul_assoc,
      sqrt_residual_mul_gaussianConditionalSlope] at hsv
    nlinarith

theorem standardGaussian_measureReal_Ioo_eq_integral
    (a b : ℝ) :
    (gaussianReal 0 1).real (Ioo a b) =
      ∫ x : ℝ in Ioo a b, gaussianPDFReal 0 1 x := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num)]
  rw [ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioo fun x _ ↦
    gaussianPDFReal_nonneg 0 1 x

theorem standardGaussianDensity_antitone_of_nonneg
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hy : 0 ≤ y := hx.trans hxy
  nlinarith [sq_le_sq₀ hx hy |>.2 hxy]

theorem density_endpoint_div_le_standardGaussian_interval
    {t : ℝ} (ht : 0 < t) :
    gaussianPDFReal 0 1 (t + 1 / t) / t ≤
      (gaussianReal 0 1).real (Ioo t (t + 1 / t)) := by
  rw [standardGaussian_measureReal_Ioo_eq_integral]
  have hlength : 0 ≤ t + 1 / t - t := by
    rw [show t + 1 / t - t = 1 / t by ring]
    exact (one_div_pos.mpr ht).le
  calc
    gaussianPDFReal 0 1 (t + 1 / t) / t =
        ∫ _x : ℝ in Ioo t (t + 1 / t),
          gaussianPDFReal 0 1 (t + 1 / t) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal hlength]
      simp only [smul_eq_mul]
      ring
    _ ≤ ∫ x : ℝ in Ioo t (t + 1 / t), gaussianPDFReal 0 1 x := by
      have hconstInt : Integrable
          (fun _x : ℝ ↦ gaussianPDFReal 0 1 (t + 1 / t))
          (volume.restrict (Ioo t (t + 1 / t))) := by
        exact integrableOn_const
          (by rw [Real.volume_Ioo]; finiteness) (by finiteness)
      have hdensityInt : Integrable (gaussianPDFReal 0 1)
          (volume.restrict (Ioo t (t + 1 / t))) :=
        (integrable_gaussianPDFReal 0 1).integrableOn
      apply integral_mono_ae
        (μ := volume.restrict (Ioo t (t + 1 / t)))
        hconstInt hdensityInt
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact standardGaussianDensity_antitone_of_nonneg
        (x := x) (y := t + 1 / t) (ht.le.trans hx.1.le) hx.2.le

theorem exp_neg_three_halves_mul_density_le_shifted_density
    {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(3 : ℝ) / 2) * gaussianPDFReal 0 1 t ≤
      gaussianPDFReal 0 1 (t + 1 / t) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have htsq : 1 ≤ t ^ 2 := by nlinarith
  have hinvSq : 1 / t ^ 2 ≤ 1 := by
    exact (div_le_one (sq_pos_of_pos htpos)).2 htsq
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [show Real.exp (-(3 : ℝ) / 2) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(3 : ℝ) / 2) * Real.exp (-t ^ 2 / 2)) by ring,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hshiftSq : (t + 1 / t) ^ 2 = t ^ 2 + 2 + 1 / t ^ 2 := by
    field_simp [htpos.ne']
    ring
  rw [hshiftSq]
  nlinarith

theorem exp_neg_three_halves_mul_density_div_le_standardGaussian_interval
    {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-(3 : ℝ) / 2) * gaussianPDFReal 0 1 t / t ≤
      (gaussianReal 0 1).real (Ioo t (t + 1 / t)) := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  exact (div_le_div_of_nonneg_right
      (exp_neg_three_halves_mul_density_le_shifted_density ht) htpos.le).trans
    (density_endpoint_div_le_standardGaussian_interval htpos)

theorem gaussianConditionalSlope_sq (ρ : Ioo (0 : ℝ) 1) :
    gaussianConditionalSlope ρ ^ 2 =
      (1 - (ρ : ℝ)) / (1 + (ρ : ℝ)) := by
  unfold gaussianConditionalSlope
  have hvpos := correlationResidualVariance_pos ρ
  have hsqrtSq : Real.sqrt (1 - (ρ : ℝ) ^ 2) ^ 2 =
      1 - (ρ : ℝ) ^ 2 := Real.sq_sqrt hvpos.le
  have hρm : (1 : ℝ) - ρ ≠ 0 := by linarith [ρ.2.2]
  have hρp : (1 : ℝ) + ρ ≠ 0 := by linarith [ρ.2.1]
  have hvne : (1 : ℝ) - ρ ^ 2 ≠ 0 := by
    exact (correlationResidualVariance_pos ρ).ne'
  rw [div_pow, hsqrtSq]
  field_simp [hvne, hρm, hρp]
  ring

theorem one_add_gaussianConditionalSlope_sq
    (ρ : Ioo (0 : ℝ) 1) :
    1 + gaussianConditionalSlope ρ ^ 2 =
      2 / (1 + (ρ : ℝ)) := by
  rw [gaussianConditionalSlope_sq]
  field_simp [show (1 : ℝ) + ρ ≠ 0 by linarith [ρ.2.1]]
  ring

/-- A fully explicit lower bound obtained from the source rectangle and both elementary Mills
bounds. -/
theorem gaussianQuadrantAtThreshold_lower_mills
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) :
    (Real.exp (-(3 : ℝ) / 2) * gaussianPDFReal 0 1 t / t) *
        ((gaussianConditionalSlope ρ * t) /
            (1 + (gaussianConditionalSlope ρ * t) ^ 2) *
          gaussianPDFReal 0 1 (gaussianConditionalSlope ρ * t)) ≤
      gaussianQuadrantAtThreshold ρ t := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcpos : 0 < gaussianConditionalSlope ρ := gaussianConditionalSlope_pos ρ
  have hctpos : 0 < gaussianConditionalSlope ρ * t := mul_pos hcpos htpos
  have hinterval :=
    exp_neg_three_halves_mul_density_div_le_standardGaussian_interval ht
  have htail := density_mul_t_div_one_add_sq_le_standardGaussianUpperTail hctpos
  calc
    _ ≤ (gaussianReal 0 1).real (Ioo t (t + 1 / t)) *
        standardGaussianUpperTail (gaussianConditionalSlope ρ * t) := by
      apply mul_le_mul hinterval htail
      · exact mul_nonneg
          (div_nonneg hctpos.le (by positivity))
          (gaussianPDFReal_nonneg 0 1 _)
      · exact measureReal_nonneg
    _ ≤ gaussianQuadrantAtThreshold ρ t :=
      gaussianQuadrantAtThreshold_ge_rectangle ρ t

theorem standardGaussianDensity_mul_slope_density
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) :
    gaussianPDFReal 0 1 t *
        gaussianPDFReal 0 1 (gaussianConditionalSlope ρ * t) =
      (2 * Real.pi)⁻¹ * Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [show
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(gaussianConditionalSlope ρ * t) ^ 2 / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
          (Real.exp (-t ^ 2 / 2) *
            Real.exp (-(gaussianConditionalSlope ρ * t) ^ 2 / 2)) by ring,
    ← Real.exp_add]
  have htwopi : 0 ≤ 2 * Real.pi := by positivity
  rw [inv_pow, Real.sq_sqrt htwopi]
  congr 1
  rw [mul_pow, gaussianConditionalSlope_sq]
  congr 1
  have hρp : (1 : ℝ) + ρ ≠ 0 := by linarith [ρ.2.1]
  field_simp [hρp]
  ring

theorem gaussianConditionalSlope_div_large_denominator_le
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) :
    gaussianConditionalSlope ρ /
        ((1 + gaussianConditionalSlope ρ ^ 2) * t ^ 2) ≤
      gaussianConditionalSlope ρ /
        (1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2) := by
  have hcpos := gaussianConditionalSlope_pos ρ
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsmall : 0 < 1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2 := by positivity
  have hlarge : 0 < (1 + gaussianConditionalSlope ρ ^ 2) * t ^ 2 := by positivity
  rw [div_le_div_iff₀ hlarge hsmall]
  have htsq : 1 ≤ t ^ 2 := by nlinarith
  nlinarith [sq_nonneg (gaussianConditionalSlope ρ)]

/-- Positive constant in the explicit lower polylogarithmic-factor bound. -/
noncomputable def gaussianQuadrantLowerConstant
    (ρ : Ioo (0 : ℝ) 1) : ℝ :=
  Real.exp (-(3 : ℝ) / 2) * gaussianConditionalSlope ρ /
    ((1 + gaussianConditionalSlope ρ ^ 2) * (2 * Real.pi))

theorem gaussianQuadrantLowerConstant_pos (ρ : Ioo (0 : ℝ) 1) :
    0 < gaussianQuadrantLowerConstant ρ := by
  unfold gaussianQuadrantLowerConstant
  exact div_pos
    (mul_pos (Real.exp_pos _) (gaussianConditionalSlope_pos ρ))
    (mul_pos (by positivity) (by positivity))

/-- Threshold-domain lower bound.  The `t⁻²` loss becomes a power of
`log (1/μ)` after substituting the Gaussian upper quantile. -/
theorem gaussianQuadrantAtThreshold_lower_exp_div_sq
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) :
    gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 ≤
      gaussianQuadrantAtThreshold ρ t := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hrational := gaussianConditionalSlope_div_large_denominator_le ρ ht
  have hdensity := standardGaussianDensity_mul_slope_density ρ t
  have hmid :
      gaussianQuadrantLowerConstant ρ *
          Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 ≤
        Real.exp (-(3 : ℝ) / 2) *
          (gaussianConditionalSlope ρ /
            (1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2)) *
          (gaussianPDFReal 0 1 t *
            gaussianPDFReal 0 1 (gaussianConditionalSlope ρ * t)) := by
    rw [hdensity]
    unfold gaussianQuadrantLowerConstant
    have htwopi : 0 < 2 * Real.pi := by positivity
    have hexp : 0 ≤ Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) := (Real.exp_pos _).le
    have hscale : 0 ≤ Real.exp (-(3 : ℝ) / 2) *
        ((2 * Real.pi)⁻¹ * Real.exp (-t ^ 2 / (1 + (ρ : ℝ)))) := by positivity
    calc
      Real.exp (-(3 : ℝ) / 2) * gaussianConditionalSlope ρ /
            ((1 + gaussianConditionalSlope ρ ^ 2) * (2 * Real.pi)) *
          Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 =
          (Real.exp (-(3 : ℝ) / 2) *
            ((2 * Real.pi)⁻¹ *
              Real.exp (-t ^ 2 / (1 + (ρ : ℝ))))) *
            (gaussianConditionalSlope ρ /
              ((1 + gaussianConditionalSlope ρ ^ 2) * t ^ 2)) := by
        field_simp [htpos.ne', htwopi.ne']
      _ ≤ (Real.exp (-(3 : ℝ) / 2) *
            ((2 * Real.pi)⁻¹ *
              Real.exp (-t ^ 2 / (1 + (ρ : ℝ))))) *
            (gaussianConditionalSlope ρ /
              (1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hrational hscale
      _ = Real.exp (-(3 : ℝ) / 2) *
          (gaussianConditionalSlope ρ /
            (1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2)) *
          ((2 * Real.pi)⁻¹ *
            Real.exp (-t ^ 2 / (1 + (ρ : ℝ)))) := by ring
  apply hmid.trans
  have hlower := gaussianQuadrantAtThreshold_lower_mills ρ ht
  calc
    Real.exp (-(3 : ℝ) / 2) *
          (gaussianConditionalSlope ρ /
            (1 + gaussianConditionalSlope ρ ^ 2 * t ^ 2)) *
          (gaussianPDFReal 0 1 t *
            gaussianPDFReal 0 1 (gaussianConditionalSlope ρ * t)) =
        (Real.exp (-(3 : ℝ) / 2) * gaussianPDFReal 0 1 t / t) *
          ((gaussianConditionalSlope ρ * t) /
              (1 + (gaussianConditionalSlope ρ * t) ^ 2) *
            gaussianPDFReal 0 1 (gaussianConditionalSlope ρ * t)) := by
      field_simp [htpos.ne']
    _ ≤ gaussianQuadrantAtThreshold ρ t := hlower

/-! ## Logarithmic power-law interface -/

/-- A positive function has soft power-law exponent `a` at zero when its logarithm divided by the
logarithm of the small parameter tends to `a`.  This is the precise meaning of the book's
`\widetilde Θ(μ^a)` notation. -/
def HasSoftPowerAtZero (F : Ioo (0 : ℝ) 1 → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun μ ↦ Real.log (F μ) / Real.log (μ : ℝ))
    (atBot : Filter (Ioo (0 : ℝ) 1)) (𝓝 a)

theorem tendsto_log_standardGaussianUpperTail_div_sq :
    Tendsto (fun t : ℝ ↦
      Real.log (standardGaussianUpperTail t) / t ^ 2)
      atTop (𝓝 (-(1 : ℝ) / 2)) := by
  have hdenom : ∀ᶠ t : ℝ in atTop, t ^ 2 / 2 ≠ 0 := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
    exact div_ne_zero (pow_ne_zero 2 ht) (by norm_num)
  have hratio :=
    (Asymptotics.isEquivalent_iff_tendsto_one hdenom).1
      log_inv_standardGaussianUpperTail_isEquivalent_sq
  have hscaled := hratio.const_mul (-(1 : ℝ) / 2)
  have hscaled' : Tendsto (fun t : ℝ ↦
      (-(1 : ℝ) / 2) *
        (Real.log (1 / standardGaussianUpperTail t) / (t ^ 2 / 2)))
      atTop (𝓝 (-(1 : ℝ) / 2)) := by
    simpa using hscaled
  apply hscaled'.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  rw [show Real.log (standardGaussianUpperTail t) =
      -Real.log (1 / standardGaussianUpperTail t) by
    rw [one_div, Real.log_inv]
    ring]
  field_simp [ht]

theorem tendsto_log_div_sq_atTop :
    Tendsto (fun t : ℝ ↦ Real.log t / t ^ 2) atTop (𝓝 0) := by
  have hlogDiv : Tendsto (fun t : ℝ ↦ Real.log t / t)
      atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hproduct : Tendsto (fun t : ℝ ↦
      (Real.log t / t) * t⁻¹) atTop (𝓝 0) := by
    simpa using hlogDiv.mul tendsto_inv_atTop_zero
  apply hproduct.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  field_simp [ht]

theorem tendsto_const_div_sq_atTop (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c / t ^ 2) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul c

theorem log_gaussianQuadrantLowerScale
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    Real.log (gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) =
      Real.log (gaussianQuadrantLowerConstant ρ) -
        t ^ 2 / (1 + (ρ : ℝ)) - 2 * Real.log t := by
  have hC := (gaussianQuadrantLowerConstant_pos ρ).ne'
  have hexp := (Real.exp_pos (-t ^ 2 / (1 + (ρ : ℝ)))).ne'
  rw [Real.log_div (mul_ne_zero hC hexp) (sq_pos_of_pos ht).ne',
    Real.log_mul hC hexp, Real.log_exp, Real.log_pow]
  ring

theorem tendsto_log_gaussianQuadrantLowerScale_div_tailLog
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦
      Real.log (gaussianQuadrantLowerConstant ρ *
          Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) /
        Real.log (standardGaussianUpperTail t))
      atTop (𝓝 (2 / (1 + (ρ : ℝ)))) := by
  have hnum : Tendsto (fun t : ℝ ↦
      Real.log (gaussianQuadrantLowerConstant ρ *
          Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) / t ^ 2)
      atTop (𝓝 (-(1 / (1 + (ρ : ℝ))))) := by
    have hconst := tendsto_const_div_sq_atTop
      (Real.log (gaussianQuadrantLowerConstant ρ))
    have hlog := tendsto_log_div_sq_atTop.const_mul 2
    have hsum : Tendsto (fun t : ℝ ↦
      Real.log (gaussianQuadrantLowerConstant ρ) / t ^ 2 -
          1 / (1 + (ρ : ℝ)) -
            2 * (Real.log t / t ^ 2)) atTop
        (𝓝 (-(1 / (1 + (ρ : ℝ))))) := by
      have hmiddle : Tendsto (fun _t : ℝ ↦ 1 / (1 + (ρ : ℝ)))
          atTop (𝓝 (1 / (1 + (ρ : ℝ)))) := tendsto_const_nhds
      have htmp := (hconst.sub hmiddle).sub hlog
      simpa only [zero_sub, sub_zero, mul_zero] using htmp
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [log_gaussianQuadrantLowerScale ρ ht]
    field_simp [ht.ne']
  have hden := tendsto_log_standardGaussianUpperTail_div_sq
  have hquot := hnum.div hden (by norm_num : (-(1 : ℝ) / 2) ≠ 0)
  have hlimit : -(1 / (1 + (ρ : ℝ))) / (-(1 : ℝ) / 2) =
      2 / (1 + (ρ : ℝ)) := by ring
  rw [hlimit] at hquot
  apply hquot.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  have hlog : Real.log (standardGaussianUpperTail t) ≠ 0 :=
    (Real.log_neg (standardGaussianUpperTail_pos t)
      (standardGaussianUpperTail_lt_one t)).ne
  change
    (Real.log (gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) / t ^ 2) /
      (Real.log (standardGaussianUpperTail t) / t ^ 2) =
    Real.log (gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) /
      Real.log (standardGaussianUpperTail t)
  field_simp [ht, hlog]

theorem tendsto_log_gaussianQuadrantAtThreshold_div_tailLog
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦
      Real.log (gaussianQuadrantAtThreshold ρ t) /
        Real.log (standardGaussianUpperTail t))
      atTop (𝓝 (2 / (1 + (ρ : ℝ)))) := by
  let a : ℝ := 2 / (1 + (ρ : ℝ))
  have hlowerLimit : Tendsto (fun _t : ℝ ↦ a) atTop (𝓝 a) :=
    tendsto_const_nhds
  have hupperLimit := tendsto_log_gaussianQuadrantLowerScale_div_tailLog ρ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowerLimit hupperLimit
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htailPos := standardGaussianUpperTail_pos t
    have htailLt := standardGaussianUpperTail_lt_one t
    have hlogNeg : Real.log (standardGaussianUpperTail t) < 0 :=
      Real.log_neg htailPos htailLt
    have hscalePos : 0 < gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 := by
      exact div_pos
        (mul_pos (gaussianQuadrantLowerConstant_pos ρ) (Real.exp_pos _))
        (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht))
    have hquadrantPos : 0 < gaussianQuadrantAtThreshold ρ t :=
      hscalePos.trans_le (gaussianQuadrantAtThreshold_lower_exp_div_sq ρ ht)
    have hbound := gaussianQuadrantAtThreshold_le_tail_rpow ρ t
    have hlogBound : Real.log (gaussianQuadrantAtThreshold ρ t) ≤
        a * Real.log (standardGaussianUpperTail t) := by
      rw [← Real.log_rpow htailPos a]
      exact Real.log_le_log hquadrantPos hbound
    exact (le_div_iff_of_neg hlogNeg).2 hlogBound
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have htailPos := standardGaussianUpperTail_pos t
    have htailLt := standardGaussianUpperTail_lt_one t
    have hlogNeg : Real.log (standardGaussianUpperTail t) < 0 :=
      Real.log_neg htailPos htailLt
    have hscalePos : 0 < gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 := by
      exact div_pos
        (mul_pos (gaussianQuadrantLowerConstant_pos ρ) (Real.exp_pos _))
        (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ht))
    have hquadrantPos : 0 < gaussianQuadrantAtThreshold ρ t :=
      hscalePos.trans_le (gaussianQuadrantAtThreshold_lower_exp_div_sq ρ ht)
    have hlogBound :
        Real.log (gaussianQuadrantLowerConstant ρ *
            Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2) ≤
          Real.log (gaussianQuadrantAtThreshold ρ t) :=
      Real.log_le_log hscalePos
        (gaussianQuadrantAtThreshold_lower_exp_div_sq ρ ht)
    apply (div_le_iff_of_neg hlogNeg).2
    rw [div_mul_cancel₀ _ hlogNeg.ne]
    exact hlogBound

/-- Exercise 9.24's main soft-power conclusion:
`Λρ(μ) = \widetilde Θ(μ^(2/(1+ρ)))` as `μ → 0⁺`. -/
theorem gaussianQuadrantProbability_hasSoftPower
    (ρ : Ioo (0 : ℝ) 1) :
    HasSoftPowerAtZero
      (gaussianQuadrantProbability (positiveCorrelation ρ))
      (2 / (1 + (ρ : ℝ))) := by
  have h := (tendsto_log_gaussianQuadrantAtThreshold_div_tailLog ρ).comp
    tendsto_standardGaussianUpperQuantile_atBot
  apply h.congr'
  exact Eventually.of_forall fun μ ↦ by
    have hopen : standardGaussianUpperTailOpen
        (OrderDual.toDual (standardGaussianUpperQuantile μ)) = μ := by
      apply Subtype.ext
      exact standardGaussianUpperTail_quantile μ
    simp only [Function.comp_apply, gaussianQuadrantAtThreshold, hopen,
      standardGaussianUpperTail_quantile]

/-- Exact normalization turning the Mills upper scale into the exponential scale used in the
lower bound. -/
theorem normalized_mills_power_eq_exp_div_sq
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.pi) ^ (2 / (1 + (ρ : ℝ)) : ℝ) *
        (gaussianPDFReal 0 1 t / t) ^ (2 / (1 + (ρ : ℝ)) : ℝ) /
          t ^ (2 - 2 / (1 + (ρ : ℝ)) : ℝ) =
      Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 := by
  let a : ℝ := 2 / (1 + (ρ : ℝ))
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (by norm_num) (by linarith [ρ.2.1])
  have hexp : 0 < Real.exp (-t ^ 2 / 2) := Real.exp_pos _
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  change s ^ a * (s⁻¹ * Real.exp (-t ^ 2 / 2) / t) ^ a /
      t ^ (2 - a) = _
  rw [Real.div_rpow (mul_nonneg (inv_nonneg.mpr hs.le) hexp.le) ht.le,
    Real.mul_rpow (inv_nonneg.mpr hs.le) hexp.le,
    Real.inv_rpow hs.le, ← Real.exp_mul]
  rw [show s ^ a * ((s ^ a)⁻¹ *
      Real.exp (-t ^ 2 / 2 * a) / t ^ a) =
      Real.exp (-t ^ 2 / 2 * a) / t ^ a by
    field_simp [(Real.rpow_pos_of_pos hs a).ne']]
  rw [div_div, ← Real.rpow_add ht]
  have hsum : a + (2 - a) = 2 := by ring
  rw [hsum, Real.rpow_two]
  have hexponent : -t ^ 2 / 2 * a = -t ^ 2 / (1 + (ρ : ℝ)) := by
    dsimp [a]
    ring
  rw [hexponent]

/-- Constant in the `μ`-domain polylogarithmic lower bound. -/
noncomputable def gaussianQuadrantPolylogConstant
    (ρ : Ioo (0 : ℝ) 1) : ℝ :=
  gaussianQuadrantLowerConstant ρ *
    Real.sqrt (2 * Real.pi) ^ (2 / (1 + (ρ : ℝ)) : ℝ)

theorem gaussianQuadrantPolylogConstant_pos (ρ : Ioo (0 : ℝ) 1) :
    0 < gaussianQuadrantPolylogConstant ρ := by
  unfold gaussianQuadrantPolylogConstant
  exact mul_pos (gaussianQuadrantLowerConstant_pos ρ)
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Explicit lower polylog-factor bound in threshold coordinates. -/
theorem gaussianQuadrantAtThreshold_lower_tail_rpow_div_quantilePower
    (ρ : Ioo (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) :
    gaussianQuadrantPolylogConstant ρ *
        standardGaussianUpperTail t ^ (2 / (1 + (ρ : ℝ)) : ℝ) /
          t ^ (2 - 2 / (1 + (ρ : ℝ)) : ℝ) ≤
      gaussianQuadrantAtThreshold ρ t := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let a : ℝ := 2 / (1 + (ρ : ℝ))
  have ha : 0 ≤ a := by
    dsimp [a]
    exact (div_pos (by norm_num) (by linarith [ρ.2.1])).le
  have hmills := standardGaussianUpperTail_le_density_div htpos
  have hrpow : standardGaussianUpperTail t ^ a ≤
      (gaussianPDFReal 0 1 t / t) ^ a :=
    Real.rpow_le_rpow (standardGaussianUpperTail_pos t).le hmills ha
  have hdenom : 0 < t ^ (2 - a) := Real.rpow_pos_of_pos htpos _
  have hconst : 0 ≤ gaussianQuadrantPolylogConstant ρ :=
    (gaussianQuadrantPolylogConstant_pos ρ).le
  calc
    gaussianQuadrantPolylogConstant ρ * standardGaussianUpperTail t ^ a /
          t ^ (2 - a) ≤
        gaussianQuadrantPolylogConstant ρ *
            (gaussianPDFReal 0 1 t / t) ^ a / t ^ (2 - a) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow hconst) hdenom.le
    _ = gaussianQuadrantLowerConstant ρ *
        Real.exp (-t ^ 2 / (1 + (ρ : ℝ))) / t ^ 2 := by
      rw [show gaussianQuadrantPolylogConstant ρ *
          (gaussianPDFReal 0 1 t / t) ^ a / t ^ (2 - a) =
          gaussianQuadrantLowerConstant ρ *
            (Real.sqrt (2 * Real.pi) ^ a *
              (gaussianPDFReal 0 1 t / t) ^ a / t ^ (2 - a)) by
        unfold gaussianQuadrantPolylogConstant
        ring]
      rw [normalized_mills_power_eq_exp_div_sq ρ htpos]
      ring
    _ ≤ gaussianQuadrantAtThreshold ρ t :=
      gaussianQuadrantAtThreshold_lower_exp_div_sq ρ ht

/-- Exercise 9.24's two-sided `μ`-scale bounds.  The only loss from the sharp power is the
explicit quantile power, hence a power of `log (1/μ)`. -/
theorem eventually_gaussianQuadrantProbability_polylog_bounds
    (ρ : Ioo (0 : ℝ) 1) :
    ∀ᶠ μ : Ioo (0 : ℝ) 1 in atBot,
      gaussianQuadrantPolylogConstant ρ *
          (μ : ℝ) ^ (2 / (1 + (ρ : ℝ)) : ℝ) /
            standardGaussianUpperQuantile μ ^
              (2 - 2 / (1 + (ρ : ℝ)) : ℝ) ≤
        gaussianQuadrantProbability (positiveCorrelation ρ) μ ∧
      gaussianQuadrantProbability (positiveCorrelation ρ) μ ≤
        (μ : ℝ) ^ (2 / (1 + (ρ : ℝ)) : ℝ) := by
  filter_upwards
    [tendsto_standardGaussianUpperQuantile_atBot.eventually_ge_atTop (1 : ℝ)]
    with μ hμ
  have hopen : standardGaussianUpperTailOpen
      (OrderDual.toDual (standardGaussianUpperQuantile μ)) = μ := by
    apply Subtype.ext
    exact standardGaussianUpperTail_quantile μ
  constructor
  · simpa only [gaussianQuadrantAtThreshold, hopen,
      standardGaussianUpperTail_quantile] using
      gaussianQuadrantAtThreshold_lower_tail_rpow_div_quantilePower ρ hμ
  · simpa only [gaussianQuadrantAtThreshold, hopen,
      standardGaussianUpperTail_quantile] using
      gaussianQuadrantAtThreshold_le_tail_rpow ρ
        (standardGaussianUpperQuantile μ)

/-! ## The exceptional one-dimensional tail -/

/-- The exceptional tail from Exercise 9.24(c), in threshold coordinates. -/
noncomputable def gaussianBadTailAtThreshold
    (ρ : Ioo (0 : ℝ) 1) (t : ℝ) : ℝ :=
  standardGaussianUpperTail ((t - 1) / (ρ : ℝ))

theorem tendsto_shift_div_correlation_atTop
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ (t - 1) / (ρ : ℝ)) atTop atTop := by
  have hshift : Tendsto (fun t : ℝ ↦ t - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
  exact Tendsto.atTop_div_const ρ.2.1 hshift

theorem tendsto_shift_div_correlation_sq_div_sq
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ (((t - 1) / (ρ : ℝ)) ^ 2) / t ^ 2)
      atTop (𝓝 (1 / (ρ : ℝ) ^ 2)) := by
  have hone : Tendsto (fun _t : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have honeMinus : Tendsto (fun t : ℝ ↦ 1 - t⁻¹) atTop (𝓝 1) := by
    simpa using hone.sub tendsto_inv_atTop_zero
  have hsq := (honeMinus.pow 2).div_const ((ρ : ℝ) ^ 2)
  have hsq' : Tendsto (fun t : ℝ ↦ (1 - t⁻¹) ^ 2 / (ρ : ℝ) ^ 2)
      atTop (𝓝 (1 / (ρ : ℝ) ^ 2)) := by simpa using hsq
  apply hsq'.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  field_simp [ht, ρ.2.1.ne']

theorem tendsto_log_gaussianBadTail_div_sq
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦ Real.log (gaussianBadTailAtThreshold ρ t) / t ^ 2)
      atTop (𝓝 (-(1 / (2 * (ρ : ℝ) ^ 2)))) := by
  have hshift := tendsto_shift_div_correlation_atTop ρ
  have htail := tendsto_log_standardGaussianUpperTail_div_sq.comp hshift
  have hsq := tendsto_shift_div_correlation_sq_div_sq ρ
  have hmul := htail.mul hsq
  have hlimit : (-(1 : ℝ) / 2) * (1 / (ρ : ℝ) ^ 2) =
      -(1 / (2 * (ρ : ℝ) ^ 2)) := by ring
  rw [hlimit] at hmul
  apply hmul.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ),
    hshift.eventually_ne_atTop (0 : ℝ)] with t ht hs
  have ht1 : t - 1 ≠ 0 := by
    intro hzero
    apply hs
    rw [hzero, zero_div]
  unfold gaussianBadTailAtThreshold
  change
    (Real.log (standardGaussianUpperTail ((t - 1) / (ρ : ℝ))) /
        ((t - 1) / (ρ : ℝ)) ^ 2) *
      (((t - 1) / (ρ : ℝ)) ^ 2 / t ^ 2) =
    Real.log (standardGaussianUpperTail ((t - 1) / (ρ : ℝ))) / t ^ 2
  field_simp [ht, hs, ht1, ρ.2.1.ne']

theorem tendsto_log_gaussianBadTail_div_tailLog
    (ρ : Ioo (0 : ℝ) 1) :
    Tendsto (fun t : ℝ ↦
      Real.log (gaussianBadTailAtThreshold ρ t) /
        Real.log (standardGaussianUpperTail t))
      atTop (𝓝 (1 / (ρ : ℝ) ^ 2)) := by
  have hnum := tendsto_log_gaussianBadTail_div_sq ρ
  have hden := tendsto_log_standardGaussianUpperTail_div_sq
  have hquot := hnum.div hden (by norm_num : (-(1 : ℝ) / 2) ≠ 0)
  have hlimit : -(1 / (2 * (ρ : ℝ) ^ 2)) / (-(1 : ℝ) / 2) =
      1 / (ρ : ℝ) ^ 2 := by ring
  rw [hlimit] at hquot
  apply hquot.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  have hlog : Real.log (standardGaussianUpperTail t) ≠ 0 :=
    (Real.log_neg (standardGaussianUpperTail_pos t)
      (standardGaussianUpperTail_lt_one t)).ne
  change
    (Real.log (gaussianBadTailAtThreshold ρ t) / t ^ 2) /
      (Real.log (standardGaussianUpperTail t) / t ^ 2) =
    Real.log (gaussianBadTailAtThreshold ρ t) /
      Real.log (standardGaussianUpperTail t)
  field_simp [ht, hlog]

/-- Exceptional-tail probability as a function of the one-dimensional mass `μ`. -/
noncomputable def gaussianBadTailProbability
    (ρ : Ioo (0 : ℝ) 1) (μ : Ioo (0 : ℝ) 1) : ℝ :=
  gaussianBadTailAtThreshold ρ (standardGaussianUpperQuantile μ)

/-- Exercise 9.24(c): the exceptional tail has soft exponent `1/ρ²`. -/
theorem gaussianBadTailProbability_hasSoftPower
    (ρ : Ioo (0 : ℝ) 1) :
    HasSoftPowerAtZero (gaussianBadTailProbability ρ) (1 / (ρ : ℝ) ^ 2) := by
  have h := (tendsto_log_gaussianBadTail_div_tailLog ρ).comp
    tendsto_standardGaussianUpperQuantile_atBot
  apply h.congr'
  exact Eventually.of_forall fun μ ↦ by
    simp only [Function.comp_apply, gaussianBadTailProbability]
    rw [standardGaussianUpperTail_quantile]

theorem mainPower_lt_badTailPower (ρ : Ioo (0 : ℝ) 1) :
    2 / (1 + (ρ : ℝ)) < 1 / (ρ : ℝ) ^ 2 := by
  have hleft : 0 < 1 - (ρ : ℝ) := by linarith [ρ.2.2]
  have hright : 0 < 1 + 2 * (ρ : ℝ) := by linarith [ρ.2.1]
  have hdenom : 0 < 1 + (ρ : ℝ) := by linarith [ρ.2.1]
  rw [div_lt_div_iff₀ hdenom
    (sq_pos_of_pos ρ.2.1)]
  nlinarith [mul_pos hleft hright]

/-- Exercise 9.24(c): the exceptional tail is little-o of the main
`μ^(2/(1+ρ))` scale. -/
theorem gaussianBadTailProbability_isLittleO_mainPower
    (ρ : Ioo (0 : ℝ) 1) :
    Asymptotics.IsLittleO (atBot : Filter (Ioo (0 : ℝ) 1))
      (gaussianBadTailProbability ρ)
      (fun μ ↦ (μ : ℝ) ^ (2 / (1 + (ρ : ℝ)) : ℝ)) := by
  let a : ℝ := 2 / (1 + (ρ : ℝ))
  let b : ℝ := 1 / (ρ : ℝ) ^ 2
  let c : ℝ := (a + b) / 2
  have hab : a < b := mainPower_lt_badTailPower ρ
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hsoft := gaussianBadTailProbability_hasSoftPower ρ
  have hratio : ∀ᶠ μ : Ioo (0 : ℝ) 1 in atBot,
      c < Real.log (gaussianBadTailProbability ρ μ) / Real.log (μ : ℝ) :=
    (tendsto_order.1 hsoft).1 _ hcb
  rw [Asymptotics.isLittleO_iff_tendsto (fun μ hzero ↦ by
    exact ((Real.rpow_pos_of_pos μ.2.1 a).ne' hzero).elim)]
  have hcoe : Tendsto (fun μ : Ioo (0 : ℝ) 1 ↦ (μ : ℝ)) atBot (𝓝 0) := by
    have hreal : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    simpa only [id_eq] using
      (tendsto_comp_coe_Ioo_atBot (f := id)
        (show (0 : ℝ) < 1 by norm_num)).2 hreal
  have hpower : Tendsto (fun μ : Ioo (0 : ℝ) 1 ↦
      (μ : ℝ) ^ (c - a)) atBot (𝓝 0) :=
    hcoe.rpow_const_nhds_zero (sub_pos.mpr hac)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds :
      Tendsto (fun _μ : Ioo (0 : ℝ) 1 ↦ (0 : ℝ)) atBot (𝓝 0))
    hpower
  · exact Eventually.of_forall fun μ ↦
      div_nonneg (standardGaussianUpperTail_pos _).le
        (Real.rpow_nonneg μ.2.1.le a)
  · filter_upwards [hratio] with μ hμ
    have hμlog : Real.log (μ : ℝ) < 0 := Real.log_neg μ.2.1 μ.2.2
    have hbadPos : 0 < gaussianBadTailProbability ρ μ :=
      standardGaussianUpperTail_pos _
    have hlog : Real.log (gaussianBadTailProbability ρ μ) <
        c * Real.log (μ : ℝ) :=
      (lt_div_iff_of_neg hμlog).1 hμ
    have hbad : gaussianBadTailProbability ρ μ < (μ : ℝ) ^ c := by
      rw [Real.rpow_def_of_pos μ.2.1]
      rw [← Real.exp_log hbadPos]
      apply Real.exp_lt_exp.mpr
      nlinarith
    have hdiv : gaussianBadTailProbability ρ μ / (μ : ℝ) ^ a ≤
        (μ : ℝ) ^ c / (μ : ℝ) ^ a :=
      div_le_div_of_nonneg_right hbad.le (Real.rpow_nonneg μ.2.1.le a)
    change gaussianBadTailProbability ρ μ / (μ : ℝ) ^ a ≤
      (μ : ℝ) ^ (c - a)
    rw [Real.rpow_sub μ.2.1]
    exact hdiv

end FABL
