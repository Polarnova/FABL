/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.DecisionTreeInequalities
public import FABL.Chapter04.KKL

/-!
# A large singleton coefficient for monotone functions

Book item: Exercise 9.33.  The book's exponential asymptotic is represented by the stronger
explicit KKL edge-isoperimetric expression.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- A nonconstant monotone Boolean function has a singleton coefficient attaining its maximum
influence and satisfying the explicit edge-KKL lower bound. -/
theorem exists_singletonCoeff_ge_edgeKKL
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    ∃ i : Fin n,
      9 * Real.rpow 9 (-(totalInfluence f.toReal / variance f.toReal)) /
          (totalInfluence f.toReal / variance f.toReal) ^ 2 ≤
        fourierCoeff f.toReal {i} := by
  have hn : 0 < n := dimension_pos_of_nonconstant hnonconst
  have hnonReal : IsNonconstantProductFunction f.toReal := by
    obtain ⟨x, y, hxy⟩ := hnonconst
    refine ⟨x, y, ?_⟩
    intro h
    exact hxy (signValue_injective h)
  have hfull : PMFHasFullSupport (uniformPMF Sign) := by
    intro x
    simp [uniformPMF, PMF.uniformOfFintype_apply]
  have hvarProduct : 0 < productVariance (uniformPMF Sign) f.toReal :=
    productVariance_pos_of_nonconstant hfull hnonReal
  have hvar : 0 < variance f.toReal := by
    simpa [productVariance_uniformSign] using hvarProduct
  obtain ⟨i, hi⟩ := exists_booleanInfluence_eq_maximumInfluence f hn
  refine ⟨i, ?_⟩
  rw [← influence_eq_fourierCoeff_singleton_of_monotone f hmono i,
    ← booleanInfluence_eq_influence_toReal, hi]
  exact edgeKKL f hvar

/-- Exercise 9.33 in squared-coefficient form, with `|S| = 1`. -/
theorem exists_nonempty_singleton_fourierCoeff_sq_ge_edgeKKL_sq
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    ∃ S : Finset (Fin n),
      S ≠ ∅ ∧ S.card ≤ 1 ∧
      (9 * Real.rpow 9 (-(totalInfluence f.toReal / variance f.toReal)) /
          (totalInfluence f.toReal / variance f.toReal) ^ 2) ^ 2 ≤
        fourierCoeff f.toReal S ^ 2 := by
  obtain ⟨i, hi⟩ := exists_singletonCoeff_ge_edgeKKL f hmono hnonconst
  have hleft : 0 ≤
      9 * Real.rpow 9 (-(totalInfluence f.toReal / variance f.toReal)) /
        (totalInfluence f.toReal / variance f.toReal) ^ 2 := by
    exact div_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      (sq_nonneg _)
  refine ⟨{i}, by simp, by simp, ?_⟩
  exact pow_le_pow_left₀ hleft hi 2

end FABL
