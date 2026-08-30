/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas
public import FABL.Chapter05.Peres

/-!
# Linear thresholds on product spaces

Book item: Exercise 8.34.  The selector-to-binary-LTF reduction is formalized exactly.  The
printed coupling claim is false with the book's Definition 8.26; an explicit one-coordinate
counterexample is included rather than turning the false formula into an assumption.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- An additive degree-one threshold representation on a finite product space. -/
def IsProductLinearThreshold
    {Ω : Type*} [Fintype Ω]
    (f : (Fin n → Ω) → Sign) : Prop :=
  ∃ (a₀ : ℝ) (a : Fin n → Ω → ℝ),
    ∀ x, f x = thresholdSign (a₀ + ∑ i, a i (x i))

/-- Select coordinate `i` from the plus or minus sample according to a sign string. -/
def selectProductInput
    {Ω : Type*} (plus minus : Fin n → Ω) (x : {−1,1}^[n]) : Fin n → Ω :=
  fun i ↦ if x i = 1 then plus i else minus i

/-- A one-coordinate score selected from two fixed values is affine in the selecting sign. -/
theorem selectedScore_eq_midpoint_add_difference
    {Ω : Type*} (a : Ω → ℝ) (plus minus : Ω) (x : Sign) :
    a (if x = 1 then plus else minus) =
      (a plus + a minus) / 2 + (a plus - a minus) / 2 * signValue x := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp [signValue] <;> ring

/-- Exercise 8.34(b): fixing the two product samples turns a product-space LTF into an ordinary
binary linear threshold function. -/
theorem isLinearThreshold_selectProductInput
    {Ω : Type*} [Fintype Ω]
    (f : (Fin n → Ω) → Sign) (hf : IsProductLinearThreshold f)
    (plus minus : Fin n → Ω) :
    IsLinearThreshold (fun x : {−1,1}^[n] ↦ f (selectProductInput plus minus x)) := by
  obtain ⟨a₀, a, hf⟩ := hf
  refine ⟨a₀ + ∑ i, (a i (plus i) + a i (minus i)) / 2,
    (fun i ↦ (a i (plus i) - a i (minus i)) / 2), ?_⟩
  intro x
  change f (selectProductInput plus minus x) = _
  rw [hf]
  congr 1
  simp_rw [selectProductInput, selectedScore_eq_midpoint_add_difference]
  rw [Finset.sum_add_distrib]
  ring

/-- The one-coordinate selector used to test the printed coupling assertion. -/
def boolSampleSelectedBySign (plus minus : Bool) (x : Sign) : Bool :=
  if x = 1 then plus else minus

/-- Agreement probability produced by the printed selector construction at binary correlation
zero, using two independent uniform Boolean samples. -/
noncomputable def printedSelectorAgreementAtZero : ℝ :=
  pmfExpectation (uniformPMF Bool) fun plus ↦
    pmfExpectation (uniformPMF Bool) fun minus ↦
      pmfExpectation (uniformPMF Sign) fun x ↦
        pmfExpectation (uniformPMF Sign) fun y ↦
          if boolSampleSelectedBySign plus minus x =
              boolSampleSelectedBySign plus minus y then 1 else 0

/-- The actual agreement probability for Definition 8.26 at product correlation zero. -/
noncomputable def productBoolAgreementAtZero : ℝ :=
  pmfExpectation (uniformPMF Bool) fun x ↦
    pmfExpectation
      (productCoordinateNoisePMF (uniformPMF Bool) (0 : ℝ) (by norm_num) x)
      fun y ↦ if x = y then 1 else 0

theorem printedSelectorAgreementAtZero_eq_three_fourths :
    printedSelectorAgreementAtZero = 3 / 4 := by
  unfold printedSelectorAgreementAtZero
  simp_rw [pmfExpectation_uniformPMF_eq_expect]
  simp_rw [expect_sign]
  norm_num [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, Fintype.sum_bool,
    boolSampleSelectedBySign]

theorem productBoolAgreementAtZero_eq_one_half :
    productBoolAgreementAtZero = 1 / 2 := by
  unfold productBoolAgreementAtZero
  simp_rw [pmfExpectation_productCoordinateNoisePMF]
  simp_rw [pmfExpectation_uniformPMF_eq_expect]
  norm_num [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]

/-- Exercise 8.34(a), as printed with the same correlation parameter on both sides, is false:
already at `rho = 0` its selector construction has agreement probability `3/4`, whereas the
Definition 8.26 product pair has agreement probability `1/2`. -/
theorem printed_product_selector_coupling_false :
    printedSelectorAgreementAtZero ≠ productBoolAgreementAtZero := by
  rw [printedSelectorAgreementAtZero_eq_three_fourths,
    productBoolAgreementAtZero_eq_one_half]
  norm_num

end FABL
