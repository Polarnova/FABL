/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.SmallSetExpansion

/-!
# Explicit stable-hypercube edge weights

Book item: Remark 9.11.

This module completes the stable-hypercube description by evaluating the product noise kernel in
terms of Hamming distance and by recording the standard continuous-time reparameterization
`rho = exp (-t)`.
-/

open Finset Set
open scoped BigOperators BooleanCube ENNReal Real Topology

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- At noise rate `delta`, a coordinate is unchanged with mass `1-delta` and flipped with mass
`delta`. -/
theorem coordinateNoisePMF_noisy_apply_toReal
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (x y : Sign) :
    (coordinateNoisePMF (1 - 2 * δ) (one_sub_two_mul_mem_Icc δ hδ) x y).toReal =
      if x = y then 1 - δ else δ := by
  let p := correlationKeepProbability (1 - 2 * δ) (one_sub_two_mul_mem_Icc δ hδ)
  have hp : p ≤ 1 := correlationKeepProbability_le_one _ _
  have hpcoe : (p : ℝ) = 1 - δ := by
    dsimp [p, correlationKeepProbability]
    change (1 + (1 - 2 * δ)) / 2 = 1 - δ
    ring
  have hsame : (p : ENNReal).toReal = 1 - δ := by
    simpa using hpcoe
  have hflip : (1 - (p : ENNReal)).toReal = δ := by
    rw [ENNReal.toReal_sub_of_le]
    · simp only [ENNReal.toReal_one]
      rw [hsame]
      ring
    · exact_mod_cast hp
    · norm_num
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    rcases Int.units_eq_one_or y with rfl | rfl <;>
    unfold coordinateNoisePMF <;>
    rw [PMF.map_apply] <;>
    simp only [PMF.ofFintype_apply, tsum_fintype] <;>
    rw [Fintype.sum_bool] <;>
    simp only [Bool.cond_true, Bool.cond_false, if_true, neg_neg] <;>
    norm_num [p] <;>
    first | exact hsame | exact hflip

/-- The explicit Hamming-distance mass formula for the `delta`-noisy transition kernel. -/
theorem noiseKernel_noisy_apply_toReal
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    (noiseKernel (1 - 2 * δ) (one_sub_two_mul_mem_Icc δ hδ) x y).toReal =
      δ ^ hammingDist x y * (1 - δ) ^ (n - hammingDist x y) := by
  classical
  unfold noiseKernel
  rw [independentProductPMF_apply, ENNReal.toReal_prod]
  simp_rw [coordinateNoisePMF_noisy_apply_toReal δ hδ]
  rw [show (∏ i : Fin n, if x i = y i then 1 - δ else δ) =
      (∏ i ∈ (Finset.univ : Finset (Fin n)) with x i ≠ y i, δ) *
        ∏ i ∈ (Finset.univ : Finset (Fin n)) with ¬ x i ≠ y i, (1 - δ) by
    rw [Finset.prod_ite, mul_comm]
    rw [show (Finset.univ.filter fun i : Fin n ↦ ¬x i = y i) =
        Finset.univ.filter fun i ↦ x i ≠ y i by
      ext i
      simp]
    rw [show (Finset.univ.filter fun i : Fin n ↦ x i = y i) =
        Finset.univ.filter fun i ↦ ¬x i ≠ y i by
      ext i
      simp]]
  rw [Finset.prod_const, Finset.prod_const]
  rw [show #{i : Fin n | x i ≠ y i} = hammingDist x y by rfl]
  congr 2
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ x i ≠ y i)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  change hammingDist x y + #{i : Fin n | ¬x i ≠ y i} = n at hcard
  omega

/-- Remark 9.11's explicit undirected edge weight. -/
theorem noisyHypercubeUndirectedEdgeWeight_eq_hamming
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    stableHypercubeUndirectedEdgeWeight (1 - 2 * δ)
        (one_sub_two_mul_mem_Icc δ hδ) x y =
      2 ^ (1 - (n : ℤ)) *
        δ ^ hammingDist x y * (1 - δ) ^ (n - hammingDist x y) := by
  rw [stableHypercubeUndirectedEdgeWeight_eq_two_mul,
    stableHypercubeEdgeWeight_eq_uniform_mul_transition,
    noiseKernel_noisy_apply_toReal δ hδ]
  simp only [uniformPMF, PMF.uniformOfFintype_apply, Fintype.card_pi,
    Fintype.card_units_int]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num [zpow_sub₀]
  ring

/-- The continuous-time parameter associated to a positive stable correlation. -/
noncomputable def stableHypercubeContinuousTime (rho : ℝ) : ℝ :=
  Real.log (1 / rho)

/-- The parameterization `t = log (1/rho)` is equivalent to `rho = exp (-t)`. -/
theorem exp_neg_stableHypercubeContinuousTime
    (rho : ℝ) (hrho : 0 < rho) :
    Real.exp (-stableHypercubeContinuousTime rho) = rho := by
  unfold stableHypercubeContinuousTime
  rw [Real.exp_neg, Real.exp_log]
  · field_simp
  · positivity

end FABL
