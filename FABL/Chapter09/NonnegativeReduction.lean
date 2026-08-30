/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.NoiseOperatorExercises

/-!
# Reduction to nonnegative functions

Book item: Exercise 9.7.

This module upgrades the previously proved `(2,4)` instance to arbitrary positive finite
exponents.  It uses positivity of the noise kernel, pointwise domination
`|T_rho f| ≤ T_rho |f|`, and monotonicity of finite uniform `L^q` norms under pointwise absolute
value domination.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Taking pointwise absolute values does not change a positive finite uniform `L^p` norm. -/
theorem uniformLpNorm_abs
    {Ω : Type*} [Fintype Ω] (p : ℝ) (f : Ω → ℝ) :
    uniformLpNorm p (fun x ↦ |f x|) = uniformLpNorm p f := by
  unfold uniformLpNorm
  apply congrArg (fun z : ℝ ↦ z ^ p⁻¹)
  apply Finset.expect_congr rfl
  intro x _
  rw [abs_abs]

/-- Exercise 9.7 for arbitrary positive finite exponents: it is enough to prove a noise-operator
norm inequality on nonnegative functions. -/
theorem exercise9_7_nonnegative_reduction
    (p q rho : ℝ) (_hp : 0 < p) (hq : 0 < q)
    (hrho : rho ∈ Set.Icc (-1 : ℝ) 1)
    (h_nonnegative : ∀ g : {−1,1}^[n] → ℝ,
      (∀ x, 0 ≤ g x) →
      uniformLpNorm q (noiseOperator rho g) ≤ uniformLpNorm p g)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q (noiseOperator rho f) ≤ uniformLpNorm p f := by
  let absF : {−1,1}^[n] → ℝ := fun x ↦ |f x|
  have habsNonneg : ∀ x, 0 ≤ absF x := fun x ↦ abs_nonneg (f x)
  calc
    uniformLpNorm q (noiseOperator rho f) ≤
        uniformLpNorm q (noiseOperator rho absF) := by
      apply uniformLpNorm_le_of_abs_le q hq
      intro x
      rw [abs_of_nonneg (noiseOperator_nonneg rho hrho absF habsNonneg x)]
      exact abs_noiseOperator_le_noiseOperator_abs rho hrho f x
    _ ≤ uniformLpNorm p absF := h_nonnegative absF habsNonneg
    _ = uniformLpNorm p f := uniformLpNorm_abs p f

end FABL
