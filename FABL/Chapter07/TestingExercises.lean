/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.PCPP

/-!
# Local-testing exercises

Book items: Exercise 7.2.

The two halves of a length-`2n` word are kept in the canonical Mathlib equivalence
`Fin n × Fin 2 ≃ Fin (n * 2)`; no parallel string representation is introduced.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Exercise 7.2 -/

/-- The two coordinates in the `i`th pair of a length-`2n` word. -/
def equalityPairIndex (i : Fin n) (side : Fin 2) : Fin (n * 2) :=
  finProdFinEquiv (i, side)

/-- Exercise 7.2's equality property on the two length-`n` halves of a word. -/
def IsEqualPairString (w : Fin (n * 2) → Bool) : Prop :=
  ∀ i, w (equalityPairIndex i 0) = w (equalityPairIndex i 1)

def equalityPairTranscriptAccept (values : Fin 2 → Option Bool) : Bool :=
  match values 0, values 1 with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- The two-query equality tester samples one pair and compares its two entries. -/
@[reducible] noncomputable def equalityPairStringTester (n : ℕ) [NeZero n] :
    NonadaptiveStringTester Bool (n * 2) 2 where
  Seed := Fin n
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n)
  queries i := ![some (equalityPairIndex i 0), some (equalityPairIndex i 1)]
  accept _ := equalityPairTranscriptAccept

/-- Rejection is exactly the density of unequal pairs. -/
theorem equalityPairStringTester_rejectionProbability [NeZero n]
    (w : Fin (n * 2) → Bool) :
    (equalityPairStringTester n).rejectionProbability w =
      uniformProbability fun i : Fin n ↦
        w (equalityPairIndex i 0) ≠ w (equalityPairIndex i 1) := by
  classical
  rw [NonadaptiveFunctionTester.rejectionProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (equalityPairStringTester n).distribution =
    uniformPMF (equalityPairStringTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [equalityPairStringTester, NonadaptiveFunctionTester.transcript_apply,
    equalityPairTranscriptAccept, Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, decide_eq_true_eq]
  rw [uniformProbability]
  calc
    1 - (𝔼 i : Fin n,
        if w (equalityPairIndex i 0) = w (equalityPairIndex i 1) then (1 : ℝ) else 0) =
        (𝔼 _i : Fin n, (1 : ℝ)) -
          (𝔼 i : Fin n,
            if w (equalityPairIndex i 0) = w (equalityPairIndex i 1) then (1 : ℝ) else 0) := by
      simp
    _ = 𝔼 i : Fin n,
        ((1 : ℝ) -
          if w (equalityPairIndex i 0) = w (equalityPairIndex i 1) then 1 else 0) := by
      rw [Finset.expect_sub_distrib]
    _ = 𝔼 i : Fin n,
        if w (equalityPairIndex i 0) ≠ w (equalityPairIndex i 1) then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro i _
      by_cases h : w (equalityPairIndex i 0) = w (equalityPairIndex i 1) <;> simp [h]

/-- Repair a word by copying the first entry of each pair to its second entry. -/
def equalityPairRepair (w : Fin (n * 2) → Bool) : Fin (n * 2) → Bool :=
  fun j ↦ w (equalityPairIndex (finProdFinEquiv.symm j).1 0)

/-- The repaired word belongs to the equality property. -/
theorem equalityPairRepair_mem (w : Fin (n * 2) → Bool) :
    IsEqualPairString (equalityPairRepair w) := by
  intro i
  simp [equalityPairRepair, equalityPairIndex]

@[simp] theorem equalityPairRepair_pair (w : Fin (n * 2) → Bool)
    (i : Fin n) (side : Fin 2) :
    equalityPairRepair w (equalityPairIndex i side) =
      w (equalityPairIndex i 0) := by
  simp [equalityPairRepair, equalityPairIndex]

/-- Repairing changes exactly one coordinate in every unequal pair. -/
theorem two_mul_relativeHammingDist_equalityPairRepair [NeZero n]
    (w : Fin (n * 2) → Bool) :
    2 * relativeHammingDist w (equalityPairRepair w) =
      uniformProbability fun i : Fin n ↦
        w (equalityPairIndex i 0) ≠ w (equalityPairIndex i 1) := by
  classical
  rw [← uniformProbability_ne_eq_relativeHammingDist]
  unfold uniformProbability
  rw [show (𝔼 j : Fin (n * 2),
      if w j ≠ equalityPairRepair w j then (1 : ℝ) else 0) =
      𝔼 p : Fin n × Fin 2,
        if w (finProdFinEquiv p) ≠ equalityPairRepair w (finProdFinEquiv p)
          then (1 : ℝ) else 0 by
    exact (Fintype.expect_equiv finProdFinEquiv
      (fun p : Fin n × Fin 2 ↦
        if w (finProdFinEquiv p) ≠ equalityPairRepair w (finProdFinEquiv p)
          then (1 : ℝ) else 0)
      (fun j : Fin (n * 2) ↦ if w j ≠ equalityPairRepair w j then (1 : ℝ) else 0)
      (fun _ ↦ rfl)).symm]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [show ∀ (i : Fin n) (side : Fin 2),
      equalityPairRepair w (finProdFinEquiv (i, side)) =
        w (equalityPairIndex i 0) by
    intro i side
    exact equalityPairRepair_pair w i side]
  change 2 * (𝔼 i : Fin n, 𝔼 side : Fin 2,
      if w (equalityPairIndex i side) ≠
          w (equalityPairIndex i 0) then (1 : ℝ) else 0) = _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro i _
  rw [Fintype.expect_eq_sum_div_card]
  norm_num
  by_cases h : w (equalityPairIndex i 1) = w (equalityPairIndex i 0)
  · simp [h]
  · have h' : w (equalityPairIndex i 0) ≠ w (equalityPairIndex i 1) := Ne.symm h
    simp [h, h']

/-- Exercise 7.2: equality of two length-`n` Boolean strings has a two-query local tester
with rejection rate one. -/
theorem equalityPairStringTester_isLocalTester [NeZero n] :
    IsLocalStringTester (equalityPairStringTester n) IsEqualPairString 1 := by
  letI : NeZero (n * 2) := ⟨Nat.mul_ne_zero (NeZero.ne n) (by norm_num)⟩
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w hw
    have hreject : (equalityPairStringTester n).rejectionProbability w = 0 := by
      rw [equalityPairStringTester_rejectionProbability, uniformProbability]
      apply Finset.expect_eq_zero
      intro i _
      simp [hw i]
    rw [NonadaptiveFunctionTester.rejectionProbability] at hreject
    linarith
  · intro ε hε w hfar
    have hdist := hfar (equalityPairRepair w) (equalityPairRepair_mem w)
    rw [IsFar] at hdist
    rw [equalityPairStringTester_rejectionProbability,
      ← two_mul_relativeHammingDist_equalityPairRepair]
    nlinarith [hε.1]

end FABL
