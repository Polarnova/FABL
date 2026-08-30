/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.HypercontractiveApplications
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hypercontractivity operator and norm exercises

Book items: Exercises 9.8 and 9.14, together with their degree-projection and
numerical-comparison support lemmas.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real

namespace FABL

variable {n : ℕ}

/-! ## Degree truncation: Exercise 9.8 -/

/-- Fourier projection through degree `k`. -/
noncomputable def degreeTruncation (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    {−1,1}^[n] → ℝ :=
  fun x ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
    fourierCoeff f S * monomial S x

/-- Degree truncation retains exactly the coefficients through level `k`. -/
theorem fourierCoeff_degreeTruncation
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (T : Finset (Fin n)) :
    fourierCoeff (degreeTruncation k f) T =
      if T.card ≤ k then fourierCoeff f T else 0 := by
  classical
  unfold fourierCoeff degreeTruncation
  calc
    (𝔼 x, (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
        fourierCoeff f S * monomial S x) * monomial T x) =
        𝔼 x, ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
          (fourierCoeff f S * monomial S x) * monomial T x := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
        𝔼 x, (fourierCoeff f S * monomial S x) * monomial T x := by
      rw [Finset.expect_sum_comm]
    _ = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card ≤ k),
        fourierCoeff f S * (if S = T then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← expect_monomial_mul S T, Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = if T.card ≤ k then fourierCoeff f T else 0 := by
      by_cases hT : T.card ≤ k <;> simp [hT]

/-- The Fourier degree of a truncation is at most its cutoff. -/
theorem fourierDegree_degreeTruncation_le
    (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    fourierDegree (degreeTruncation k f) ≤ k := by
  apply (fourierDegree_le_iff _ _).2
  intro S hS
  rw [fourierCoeff_degreeTruncation, if_neg (not_le.mpr hS)]

/-- Degree truncation is self-adjoint under the uniform inner product. -/
theorem degreeTruncation_selfAdjoint
    (k : ℕ) (f g : {−1,1}^[n] → ℝ) :
    uniformInner (degreeTruncation k f) g =
      uniformInner f (degreeTruncation k g) := by
  rw [plancherel, plancherel]
  simp_rw [fourierCoeff_degreeTruncation]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S.card ≤ k <;> simp [hS, mul_comm]

/-- Orthogonal degree truncation contracts `L²`. -/
theorem uniformLpNorm_two_degreeTruncation_le
    (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 2 (degreeTruncation k f) ≤ uniformLpNorm 2 f := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 2 f)
  rw [uniformLpNorm_two_sq_eq_uniformInner, parseval,
    uniformLpNorm_two_sq_eq_uniformInner, parseval]
  simp_rw [fourierCoeff_degreeTruncation]
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : S.card ≤ k <;> simp [hS, sq_nonneg]

/-- Exercise 9.8(a): degree truncation on `L^q`, `q ≥ 2`. -/
theorem degreeTruncation_norm_le_of_two_le
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (q : ℝ) (hq : 2 ≤ q) :
    uniformLpNorm q (degreeTruncation k f) ≤
      Real.sqrt (q - 1) ^ k * uniformLpNorm q f := by
  calc
    uniformLpNorm q (degreeTruncation k f) ≤
        Real.sqrt (q - 1) ^ k * uniformLpNorm 2 (degreeTruncation k f) :=
      lowDegree_uniformLpNorm_le q hq _ k (fourierDegree_degreeTruncation_le k f)
    _ ≤ Real.sqrt (q - 1) ^ k * uniformLpNorm 2 f :=
      mul_le_mul_of_nonneg_left (uniformLpNorm_two_degreeTruncation_le k f)
        (pow_nonneg (Real.sqrt_nonneg _) _)
    _ ≤ Real.sqrt (q - 1) ^ k * uniformLpNorm q f :=
      mul_le_mul_of_nonneg_left
        (uniformLpNorm_mono 2 q (by norm_num) hq f)
        (pow_nonneg (Real.sqrt_nonneg _) _)

/-- The stronger `L²`-to-`L^q` form of Exercise 9.8(a). -/
theorem degreeTruncation_norm_le_two_of_two_le
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (q : ℝ) (hq : 2 ≤ q) :
    uniformLpNorm q (degreeTruncation k f) ≤
      Real.sqrt (q - 1) ^ k * uniformLpNorm 2 f := by
  exact (lowDegree_uniformLpNorm_le q hq _ k
    (fourierDegree_degreeTruncation_le k f)).trans
      (mul_le_mul_of_nonneg_left
        (uniformLpNorm_two_degreeTruncation_le k f)
        (pow_nonneg (Real.sqrt_nonneg _) _))

/-- Exercise 9.8(b): degree truncation on `L^q`, `1 < q ≤ 2`. -/
theorem degreeTruncation_norm_le_of_one_lt_le_two
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (q : ℝ)
    (hq1 : 1 < q) (hq2 : q ≤ 2) :
    uniformLpNorm q (degreeTruncation k f) ≤
      (1 / Real.sqrt (q - 1)) ^ k * uniformLpNorm q f := by
  let r : ℝ := q / (q - 1)
  have hqr : q.HolderConjugate r := Real.HolderConjugate.conjExponent hq1
  have hr2 : 2 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ (sub_pos.mpr hq1)]
    linarith
  have hbound (g : {−1,1}^[n] → ℝ) :
      uniformLpNorm r (degreeTruncation k g) ≤
        Real.sqrt (r - 1) ^ k * uniformLpNorm r g :=
    degreeTruncation_norm_le_of_two_le k g r hr2
  have hdual := selfAdjoint_dual_bound
    r r q q (Real.sqrt (r - 1) ^ k) hqr.symm hqr.symm
    (degreeTruncation k) (degreeTruncation_selfAdjoint k) hbound f
  have hrSub : r - 1 = (q - 1)⁻¹ := by
    dsimp [r]
    field_simp [sub_ne_zero.mpr (ne_of_gt hq1)]
    ring
  have hroot : Real.sqrt (r - 1) = 1 / Real.sqrt (q - 1) := by
    rw [hrSub, Real.sqrt_inv, one_div]
  rwa [hroot] at hdual

/-- A function of Fourier degree at most `k` is fixed by degree truncation at `k`. -/
theorem degreeTruncation_eq_self_of_fourierDegree_le
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (hdegree : fourierDegree f ≤ k) :
    degreeTruncation k f = f := by
  funext x
  rw [fourier_expansion (degreeTruncation k f) x, fourier_expansion f x]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_degreeTruncation]
  by_cases hS : S.card ≤ k
  · simp [hS]
  · have hcoeff : fourierCoeff f S = 0 :=
      (fourierDegree_le_iff f k).1 hdegree S (lt_of_not_ge hS)
    simp [hS, hcoeff]

/-! ## The weak low-degree inequality: Exercise 9.14 -/

/-- Exercise 9.14's weak low-degree estimate.  The real-valued formulation starts at
`p > 1`; at `p = 1` the displayed constant is infinite rather than a real number. -/
theorem lowDegree_uniformLpNorm_two_le_weak
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2)
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k) :
    uniformLpNorm 2 f ≤
      (1 / Real.sqrt (p - 1)) ^ k * uniformLpNorm p f := by
  let r : ℝ := p / (p - 1)
  have hpr : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp1
  have hr2 : 2 ≤ r := by
    dsimp [r]
    rw [le_div_iff₀ (sub_pos.mpr hp1)]
    linarith
  have hbound (g : {−1,1}^[n] → ℝ) :
      uniformLpNorm r (degreeTruncation k g) ≤
        Real.sqrt (r - 1) ^ k * uniformLpNorm 2 g :=
    degreeTruncation_norm_le_two_of_two_le k g r hr2
  have hdual := selfAdjoint_dual_bound
    2 r 2 p (Real.sqrt (r - 1) ^ k)
    Real.HolderConjugate.two_two hpr.symm
    (degreeTruncation k) (degreeTruncation_selfAdjoint k) hbound f
  rw [degreeTruncation_eq_self_of_fourierDegree_le k f hdegree] at hdual
  have hrSub : r - 1 = (p - 1)⁻¹ := by
    dsimp [r]
    field_simp [sub_ne_zero.mpr (ne_of_gt hp1)]
    ring
  have hroot : Real.sqrt (r - 1) = 1 / Real.sqrt (p - 1) := by
    rw [hrSub, Real.sqrt_inv, one_div]
  rwa [hroot] at hdual

/-- The strict logarithmic estimate behind the comparison in Exercise 9.14. -/
theorem two_mul_one_sub_div_one_add_lt_neg_log
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (1 - x) / (1 + x) < -Real.log x := by
  let y : ℝ := (1 - x) / (1 + x)
  have hden : 0 < 1 + x := by linarith
  have hy0 : 0 < y := div_pos (sub_pos.mpr hx1) hden
  have hy1 : y < 1 := by
    dsimp [y]
    rw [div_lt_one hden]
    linarith
  have hseries := Real.sum_range_le_log_div hy0.le hy1 2
  have hycube : 0 < y ^ 3 / 3 := by positivity
  have hylt : y < 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
    calc
      y < y + y ^ 3 / 3 := lt_add_of_pos_right _ hycube
      _ = ∑ i ∈ range 2, y ^ (2 * i + 1) / (2 * i + 1) := by
        norm_num [sum_range_succ]
      _ ≤ 1 / 2 * Real.log ((1 + y) / (1 - y)) := hseries
  have hratio : (1 + y) / (1 - y) = 1 / x := by
    dsimp [y]
    field_simp [hx0.ne', hden.ne']
    ring
  rw [hratio, Real.log_div one_ne_zero hx0.ne', Real.log_one] at hylt
  dsimp [y] at hylt
  calc
    2 * (1 - x) / (1 + x) = 2 * ((1 - x) / (1 + x)) := by ring
    _ < -Real.log x := by linarith

/-- Exercise 9.14: the sharp exponential constant is strictly better than the weak
degree-truncation constant for every `1 < p < 2`. -/
theorem exp_two_div_sub_one_lt_inv_sqrt_sub_one
    (p : ℝ) (hp1 : 1 < p) (hp2 : p < 2) :
    Real.exp (2 / p - 1) < 1 / Real.sqrt (p - 1) := by
  let x : ℝ := p - 1
  have hx0 : 0 < x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hlog := two_mul_one_sub_div_one_add_lt_neg_log x hx0 hx1
  have hexponent : 2 / p - 1 = (1 - x) / (1 + x) := by
    dsimp [x]
    field_simp [ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1) hp1)]
    ring
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hhalf : (1 - x) / (1 + x) < -Real.log x / 2 := by
    have hlog' : 2 * ((1 - x) / (1 + x)) < -Real.log x := by
      rw [← show 2 * (1 - x) / (1 + x) =
        2 * ((1 - x) / (1 + x)) by ring]
      exact hlog
    linarith
  apply (Real.lt_log_iff_exp_lt (one_div_pos.mpr hsqrt)).mp
  rw [Real.log_div one_ne_zero hsqrt.ne', Real.log_one, Real.log_sqrt hx0.le]
  rw [hexponent]
  linarith

end FABL
