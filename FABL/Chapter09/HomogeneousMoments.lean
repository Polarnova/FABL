/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.SmallSetExpansion

/-!
# Fourier sparsity and homogeneous moment bounds

Book item: Exercise 9.34.  This module is also the home for the homogeneous
moment and matching-combinatorics exercises 9.3 and 9.35--9.38 as they are
closed.
-/

open Finset
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- The number of nonzero subset-indexed Fourier coefficients. -/
noncomputable def fourierSparsity (f : {−1,1}^[n] → ℝ) : ℕ :=
  (fourierSupport f).card

/-- Fourier expansion restricted to nonzero coefficients. -/
theorem fourier_expansion_support
    (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    f x = ∑ S ∈ fourierSupport f, fourierCoeff f S * monomial S x := by
  calc
    f x = ∑ S, fourierCoeff f S * monomial S x := fourier_expansion f x
    _ = ∑ S ∈ fourierSupport f, fourierCoeff f S * monomial S x := by
      symm
      apply Finset.sum_subset (by simp)
      intro S _ hS
      have hz : fourierCoeff f S = 0 := by
        by_contra hne
        exact hS (by simp [hne])
      simp [hz]

/-- Parseval restricted to the Fourier support. -/
theorem sum_sq_fourierCoeff_support
    (f : {−1,1}^[n] → ℝ) :
    ∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2 = 𝔼 x, f x ^ 2 := by
  calc
    ∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2 =
        ∑ S, fourierCoeff f S ^ 2 := by
      apply Finset.sum_subset (by simp)
      intro S _ hS
      have hz : fourierCoeff f S = 0 := by
        by_contra hne
        exact hS (by simp [hne])
      simp [hz]
    _ = 𝔼 x, f x ^ 2 := by
      rw [← parseval]
      simp only [uniformInner, RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
        starRingEnd_apply, star_trivial]
      apply Finset.expect_congr rfl
      intro x _
      ring

/-- Pointwise Cauchy--Schwarz bound by Fourier sparsity. -/
theorem sq_le_fourierSparsity_mul_secondMoment
    (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    f x ^ 2 ≤ (fourierSparsity f : ℝ) * (𝔼 y, f y ^ 2) := by
  rw [fourier_expansion_support f x]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (fourierSupport f)
    (fourierCoeff f) (fun S ↦ monomial S x)
  calc
    (∑ S ∈ fourierSupport f, fourierCoeff f S * monomial S x) ^ 2 ≤
        (∑ S ∈ fourierSupport f, fourierCoeff f S ^ 2) *
          ∑ S ∈ fourierSupport f, monomial S x ^ 2 := hcs
    _ = (fourierSparsity f : ℝ) * (𝔼 y, f y ^ 2) := by
      rw [sum_sq_fourierCoeff_support]
      simp_rw [monomial_sq]
      simp [fourierSparsity, mul_comm]

/-- Exercise 9.34 in fourth-moment form. -/
theorem fourthMoment_le_fourierSparsity_mul_secondMoment_sq
    (f : {−1,1}^[n] → ℝ) :
    (𝔼 x, f x ^ 4) ≤
      (fourierSparsity f : ℝ) * (𝔼 x, f x ^ 2) ^ 2 := by
  calc
    (𝔼 x, f x ^ 4) = 𝔼 x, f x ^ 2 * f x ^ 2 := by
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ ≤ 𝔼 x, ((fourierSparsity f : ℝ) * (𝔼 y, f y ^ 2)) * f x ^ 2 := by
      apply Finset.expect_le_expect
      intro x _
      exact mul_le_mul_of_nonneg_right
        (sq_le_fourierSparsity_mul_secondMoment f x) (sq_nonneg (f x))
    _ = (fourierSparsity f : ℝ) * (𝔼 x, f x ^ 2) ^ 2 := by
      rw [← Finset.mul_expect]
      ring

/-- O'Donnell, Exercise 9.34. -/
theorem uniformLpNorm_four_le_fourierSparsity_rpow_mul_two
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 f ≤
      Real.rpow (fourierSparsity f : ℝ) (1 / 4 : ℝ) * uniformLpNorm 2 f := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _ ) _) (uniformLpNorm_nonneg 2 f))
  rw [uniformLpNorm_four_pow_eq_expect_fourth, mul_pow]
  have hs : 0 ≤ (fourierSparsity f : ℝ) := Nat.cast_nonneg _
  have hrpow : Real.rpow (fourierSparsity f : ℝ) (1 / 4 : ℝ) ^ 4 =
      (fourierSparsity f : ℝ) := by
    norm_num [one_div]
    simpa using Real.rpow_inv_natCast_pow hs (by norm_num : (4 : ℕ) ≠ 0)
  change (𝔼 x, f x ^ 4) ≤
    Real.rpow (fourierSparsity f : ℝ) (1 / 4 : ℝ) ^ 4 *
      uniformLpNorm 2 f ^ 4
  rw [hrpow, show uniformLpNorm 2 f ^ 4 = (𝔼 x, f x ^ 2) ^ 2 by
    rw [← uniformLpNorm_two_sq_eq_expect_sq]
    ring]
  exact fourthMoment_le_fourierSparsity_mul_secondMoment_sq f

end FABL
