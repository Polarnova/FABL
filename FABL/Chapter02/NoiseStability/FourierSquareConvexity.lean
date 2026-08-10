/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter02.NoiseStability.FourierFormulas
import Mathlib.Analysis.Convex.Jensen

/-!
# Convex Fourier-square functionals

Book item: Exercise 2.48.

This is the canonical Chapter 2 support result later used by the Unique-Games reduction in
Exercise 7.30. It covers variance, level weights, influences, total influence, stable influence,
and nonnegative-parameter noise stability by specializing the nonnegative Fourier weights.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Fourier coefficients preserve affine combinations of real-valued cube functions. -/
theorem fourierCoeff_affineCombination (θ : ℝ)
    (f g : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ θ * f x + (1 - θ) * g x) S =
      θ * fourierCoeff f S + (1 - θ) * fourierCoeff g S := by
  unfold fourierCoeff
  simp_rw [add_mul]
  rw [Finset.expect_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_expect, ← Finset.mul_expect]

/-- A finite Fourier-square functional with an arbitrary coefficient on each frequency. -/
noncomputable def fourierSquareFunctional
    (c : Finset (Fin n) → ℝ) (f : {−1,1}^[n] → ℝ) : ℝ :=
  ∑ S, c S * fourierCoeff f S ^ 2

/-- O'Donnell, Exercise 2.48: every Fourier-square functional with nonnegative coefficients is
convex. -/
theorem fourierSquareFunctional_affine_le
    (c : Finset (Fin n) → ℝ) (hc : ∀ S, 0 ≤ c S)
    (f g : {−1,1}^[n] → ℝ) (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    fourierSquareFunctional c (fun x ↦ θ * f x + (1 - θ) * g x) ≤
      θ * fourierSquareFunctional c f + (1 - θ) * fourierSquareFunctional c g := by
  rw [fourierSquareFunctional, fourierSquareFunctional, fourierSquareFunctional,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  rw [fourierCoeff_affineCombination]
  have hconvex :
      (θ * fourierCoeff f S + (1 - θ) * fourierCoeff g S) ^ 2 ≤
        θ * fourierCoeff f S ^ 2 + (1 - θ) * fourierCoeff g S ^ 2 := by
    nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2),
      sq_nonneg (fourierCoeff f S - fourierCoeff g S)]
  have hweighted := mul_le_mul_of_nonneg_left hconvex (hc S)
  nlinarith

/-- A nonnegative Fourier-square functional is convex on the real cube-function space. -/
theorem convexOn_fourierSquareFunctional
    (c : Finset (Fin n) → ℝ) (hc : ∀ S, 0 ≤ c S) :
    ConvexOn ℝ Set.univ (fourierSquareFunctional c) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst b
  change fourierSquareFunctional c (fun x ↦ a * f x + (1 - a) * g x) ≤
    a * fourierSquareFunctional c f +
      (1 - a) * fourierSquareFunctional c g
  exact fourierSquareFunctional_affine_le c hc f g a ⟨ha, by linarith⟩

/-- Jensen's inequality for a nonnegative Fourier-square functional under a finite uniform
average. -/
theorem fourierSquareFunctional_uniformExpectation_le
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : Finset (Fin n) → ℝ) (hc : ∀ S, 0 ≤ c S)
    (functions : ι → {−1,1}^[n] → ℝ) :
    fourierSquareFunctional c (fun x ↦ 𝔼 index, functions index x) ≤
      𝔼 index, fourierSquareFunctional c (functions index) := by
  classical
  let weight : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hweight_nonneg : ∀ index ∈ (Finset.univ : Finset ι), 0 ≤ weight index := by
    intro index _
    positivity
  have hweight_sum : ∑ index ∈ (Finset.univ : Finset ι), weight index = 1 := by
    simp [weight, hcard]
  have hjensen := (convexOn_fourierSquareFunctional c hc).map_sum_le
    (p := functions) hweight_nonneg hweight_sum
    (fun index _ ↦ Set.mem_univ (functions index))
  have hfunctions :
      (∑ index, weight index • functions index) =
        fun x ↦ 𝔼 index, functions index x := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [weight, div_eq_mul_inv]
    rw [← Finset.mul_sum, mul_comm]
  have hvalues :
      (∑ index, weight index • fourierSquareFunctional c (functions index)) =
        𝔼 index, fourierSquareFunctional c (functions index) := by
    rw [Fintype.expect_eq_sum_div_card]
    change (∑ index,
        (Fintype.card ι : ℝ)⁻¹ * fourierSquareFunctional c (functions index)) =
      (∑ index, fourierSquareFunctional c (functions index)) /
        (Fintype.card ι : ℝ)
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  rw [hfunctions, hvalues] at hjensen
  exact hjensen

end FABL
