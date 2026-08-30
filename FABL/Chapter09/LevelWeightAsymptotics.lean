/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.HypercontractiveApplications
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Set Filter
open scoped BigOperators BooleanCube Topology Real

/-!
# Uniform smallness of low-degree Fourier weight

Book item: Exercise 9.19.

The proof uses the general level-`k` estimate at the fixed correlation `1/4`.  This gives a
comfortable rational exponent gap at the book's decimal constant `.373`, avoiding any reliance
on floating-point computation.
-/

@[expose] public section

namespace FABL

/-- A convenient rigorous upper bound for `log 4`. -/
theorem log_four_lt_seven_fifths : Real.log 4 < (7 / 5 : ℝ) := by
  rw [Real.log_four_eq]
  nlinarith [Real.log_two_lt_d9]

/-- The `.373` cutoff leaves a uniform exponent gap of at least `1/20`. -/
theorem exercise9_19_exponent_bound :
    (21 / 20 : ℝ) ≤
      8 / 5 - (373 / 1000 : ℝ) * Real.log 4 := by
  nlinarith [log_four_lt_seven_fifths]

/-- Exercise 9.19's quantitative bound, uniform in the dimension, Boolean function, and admissible
degree: `W^{≤k}[f] ≤ α^(21/20)`. -/
theorem exercise9_19_quantitative
    {n : ℕ} (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (k : ℕ)
    (hk : (k : ℝ) ≤ (373 / 1000 : ℝ) * Real.log (1 / α)) :
    fourierWeightAtMost k f ≤ α ^ (21 / 20 : ℝ) := by
  have hraw := fourierWeightAtMost_le_invPow_mul_rpow
    k f α (1 / 4 : ℝ) hvalues hmean (by constructor <;> norm_num)
  norm_num at hraw
  have hlogα : Real.log (1 / α) = -Real.log α := by
    rw [one_div, Real.log_inv]
  have hlog4pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hklog : (k : ℝ) * Real.log 4 ≤
      (373 / 1000 : ℝ) * Real.log (1 / α) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hk hlog4pos
  have hfour : (4 : ℝ) ^ k ≤
      α ^ (-(373 / 1000 : ℝ) * Real.log 4) := by
    rw [← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos hα0]
    apply Real.exp_le_exp.mpr
    rw [hlogα] at hklog
    nlinarith
  have hcombine : (4 : ℝ) ^ k * α ^ (8 / 5 : ℝ) ≤
      α ^ (8 / 5 - (373 / 1000 : ℝ) * Real.log 4) := by
    calc
      (4 : ℝ) ^ k * α ^ (8 / 5 : ℝ) ≤
          α ^ (-(373 / 1000 : ℝ) * Real.log 4) * α ^ (8 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hα0.le _)
      _ = α ^ (8 / 5 - (373 / 1000 : ℝ) * Real.log 4) := by
        rw [← Real.rpow_add hα0]
        congr 1
        ring
  have hexponent :
      α ^ (8 / 5 - (373 / 1000 : ℝ) * Real.log 4) ≤
        α ^ (21 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hα0 hα1 exercise9_19_exponent_bound
  exact hraw.trans (hcombine.trans hexponent)

/-- The scalar majorant in Exercise 9.19 is little-oh of `α` as `α → 0⁺`. -/
theorem rpow_twentyone_twentieth_isLittleO :
    (fun α : ℝ ↦ α ^ (21 / 20 : ℝ)) =o[𝓝[>] 0] fun α ↦ α := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds
    have hpow := hid.rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 20)
    apply hpow.congr'
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [← Real.rpow_sub_one hα.ne' (21 / 20 : ℝ)]
    congr 1
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α) hzero
    exact (hα.ne' hzero).elim

/-- Exercise 9.19 in explicit uniform little-oh form: for every multiplier `ε`, the same
neighborhood of zero works simultaneously for every dimension, indicator function, and degree
satisfying the book's `.373 log (1/α)` cutoff. -/
theorem exercise9_19_uniform_littleO :
    ∀ ε > 0, ∀ᶠ α in 𝓝[>] (0 : ℝ),
      α ≤ 1 →
      ∀ (n : ℕ) (f : {−1,1}^[n] → ℝ) (k : ℕ),
        (∀ x, f x = 0 ∨ f x = 1) → mean f = α →
        (k : ℝ) ≤ (373 / 1000 : ℝ) * Real.log (1 / α) →
        fourierWeightAtMost k f ≤ ε * α := by
  intro ε hε
  have hbound := rpow_twentyone_twentieth_isLittleO.bound hε
  filter_upwards [hbound, self_mem_nhdsWithin] with α hbound (hα : 0 < α)
  intro hα1 n f k hvalues hmean hk
  have hquant := exercise9_19_quantitative f α hα hα1 hvalues hmean k hk
  apply hquant.trans
  rw [Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg hα.le (21 / 20 : ℝ))] at hbound
  have hnormAlpha : ‖α‖ = α := Real.norm_of_nonneg hα.le
  rw [hnormAlpha] at hbound
  exact hbound

end FABL
