/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.Reasonableness
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Finset Set MeasureTheory ProbabilityTheory
open intervalIntegral
open scoped BigOperators BooleanCube ENNReal Interval

/-!
# Continuous examples of reasonable random variables

Book item: the standard Gaussian and uniform-interval parts of Example 9.2.

The chapter's main probability API is finite `PMF`.  These two genuinely continuous examples use
the corresponding narrow measure-theoretic moment predicate instead of changing the finite API
used by the remaining chapter.
-/

@[expose] public section

namespace FABL

/-- Measure-theoretic extension of Definition 9.1 for the continuous examples in the book. -/
def IsReasonableMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℝ) (X : Ω → ℝ) : Prop :=
  (∫ x, X x ^ 4 ∂μ) ≤ B * (∫ x, X x ^ 2 ∂μ) ^ 2

/-- The standard Gaussian has second moment one. -/
theorem standardGaussian_secondMoment :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
  have hmeas : AEMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    measurable_id.aemeasurable
  rw [variance_eq_integral hmeas] at hvar
  simpa using hvar

/-- First derivative in the elementary moment-generating-function computation. -/
theorem deriv_exp_half_sq :
    deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) =
      fun t ↦ t * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_fun_id, Nat.cast_ofNat,
    deriv_fun_pow, Nat.add_one_sub_one, pow_one,
    deriv_id'', mul_one]
  ring

/-- Second derivative in the standard-Gaussian moment computation. -/
theorem deriv_t_mul_exp_half_sq :
    deriv (fun t : ℝ ↦ t * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_id'', deriv_exp_half_sq]
  ring

/-- Third derivative in the standard-Gaussian moment computation. -/
theorem deriv_one_add_sq_mul_exp_half_sq :
    deriv (fun t : ℝ ↦ (1 + t ^ 2) * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_exp_half_sq]
  have hpoly : deriv (fun s : ℝ ↦ 1 + s ^ 2) t = 2 * t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)
    rw [show (fun s : ℝ ↦ 1 + s ^ 2) = (fun _ ↦ (1 : ℝ)) + id ^ 2 by
      funext s
      rfl]
    rw [h.deriv]
    norm_num
  rw [hpoly]
  ring

/-- Fourth derivative in the standard-Gaussian moment computation. -/
theorem deriv_three_mul_add_cube_mul_exp_half_sq :
    deriv (fun t : ℝ ↦ (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t ↦ (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_exp_half_sq]
  have hpoly : deriv (fun s : ℝ ↦ 3 * s + s ^ 3) t = 3 + 3 * t ^ 2 := by
    have h := ((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)
    rw [show (fun s : ℝ ↦ 3 * s + s ^ 3) =
        (fun s : ℝ ↦ 3 * id s) + id ^ 3 by
      funext s
      rfl]
    rw [h.deriv]
    norm_num
  rw [hpoly]
  ring

/-- The standard Gaussian has fourth moment three. -/
theorem standardGaussian_fourthMoment :
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) = 3 := by
  rw [show (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) =
      iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 1)) 0 by
    rw [iteratedDeriv_mgf_zero] <;> simp]
  rw [mgf_fun_id_gaussianReal]
  simp only [NNReal.coe_one, zero_mul, zero_add, one_mul]
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero]
  change deriv (deriv (deriv (deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2))))) 0 = 3
  rw [deriv_exp_half_sq, deriv_t_mul_exp_half_sq,
    deriv_one_add_sq_mul_exp_half_sq, deriv_three_mul_add_cube_mul_exp_half_sq]
  norm_num

/-- Example 9.2: a standard Gaussian is `3`-reasonable. -/
theorem standardGaussian_isThreeReasonable :
    IsReasonableMeasure (gaussianReal 0 1) 3 (fun x : ℝ ↦ x) := by
  rw [IsReasonableMeasure, standardGaussian_secondMoment,
    standardGaussian_fourthMoment]
  norm_num

/-- The normalized `m`-th moment of the uniform law on `[-1,1]`. -/
noncomputable def uniformIntervalMoment (m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, x ^ m

/-- The uniform probability measure on the interval `[-1,1]`. -/
noncomputable def uniformIntervalMeasure : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1)

/-- Integration against the uniform interval measure is normalized interval integration. -/
theorem integral_pow_uniformIntervalMeasure (m : ℕ) :
    (∫ x : ℝ, x ^ m ∂uniformIntervalMeasure) = uniformIntervalMoment m := by
  unfold uniformIntervalMeasure ProbabilityTheory.cond uniformIntervalMoment
  rw [MeasureTheory.integral_smul_measure]
  rw [Real.volume_Icc]
  norm_num
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  convert (integral_pow (a := (-1 : ℝ)) (b := 1) (n := m)) using 1
  norm_num

/-- The uniform law on `[-1,1]` has second moment `1/3`. -/
theorem uniformIntervalMoment_two : uniformIntervalMoment 2 = 1 / 3 := by
  rw [uniformIntervalMoment, integral_pow]
  norm_num

/-- The uniform law on `[-1,1]` has fourth moment `1/5`. -/
theorem uniformIntervalMoment_four : uniformIntervalMoment 4 = 1 / 5 := by
  rw [uniformIntervalMoment, integral_pow]
  norm_num

/-- The normalized interval moments satisfy the sharp `9/5` reasonableness identity. -/
theorem uniformInterval_isNineFifthsReasonable :
    uniformIntervalMoment 4 ≤ (9 / 5 : ℝ) * uniformIntervalMoment 2 ^ 2 := by
  rw [uniformIntervalMoment_two, uniformIntervalMoment_four]
  norm_num

/-- Example 9.2: the uniform probability law on `[-1,1]` is `9/5`-reasonable. -/
theorem uniformIntervalMeasure_isNineFifthsReasonable :
    IsReasonableMeasure uniformIntervalMeasure (9 / 5 : ℝ) (fun x : ℝ ↦ x) := by
  rw [IsReasonableMeasure, integral_pow_uniformIntervalMeasure,
    integral_pow_uniformIntervalMeasure]
  exact uniformInterval_isNineFifthsReasonable

end FABL
