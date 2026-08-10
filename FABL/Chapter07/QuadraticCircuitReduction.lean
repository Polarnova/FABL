/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.CNFReductions
public import FABL.Chapter07.QuadraticPCPP
public import FABL.Chapter07.PCPPThreeQuery

/-!
# Quadratic reduction for Boolean circuits

Book items: Exercise 7.18(e) and the semantic PCPP construction in Theorem 7.19.

The reduction uses one explicit homogenizing coordinate, one coordinate for every circuit input,
and one coordinate for every gate.  The constant coordinate is itself constrained by a homogeneous
quadratic equation, so the satisfiability equivalence does not assume a distinguished scalar.
-/

open Finset Set
open scoped BigOperators BooleanCube Matrix

set_option autoImplicit false

@[expose] public section

namespace FABL

variable {n N : ℕ}

/-! ## Sparse homogeneous equations -/

/-- A homogeneous quadratic equation assembled from a list of unit-coefficient monomials. -/
def homogeneousQuadraticEquationOfTerms
    (terms : List (Fin N × Fin N)) (rhs : 𝔽₂) :
    HomogeneousQuadraticEquation N where
  coefficients := (terms.map fun term ↦ Matrix.single term.1 term.2 1).sum
  rhs := rhs

/-- Pairing a unit matrix with a self outer product selects the corresponding monomial. -/
theorem binaryMatrixPairing_single
    (i j : Fin N) (z : F₂Cube N) :
    binaryMatrixPairing (Matrix.single i j 1) (rankOneSelfMatrix z) = z i * z j := by
  classical
  simp only [binaryMatrixPairing, Matrix.single_apply, rankOneSelfMatrix,
    one_mul, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      have hjb : j ≠ b := Ne.symm hbj
      simp [hjb]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  · intro a _ hai
    have hia : i ≠ a := Ne.symm hai
    simp [hia]
  · intro h
    exact (h (Finset.mem_univ i)).elim

/-- The Frobenius pairing distributes over addition in its coefficient argument. -/
theorem binaryMatrixPairing_add_left
    (A B : Matrix (Fin N) (Fin N) 𝔽₂) (z : F₂Cube N) :
    binaryMatrixPairing (A + B) (rankOneSelfMatrix z) =
      binaryMatrixPairing A (rankOneSelfMatrix z) +
        binaryMatrixPairing B (rankOneSelfMatrix z) := by
  simp [binaryMatrixPairing, add_mul, Finset.sum_add_distrib]

/-- Pairing the sum of sparse unit matrices evaluates the corresponding monomial list. -/
theorem binaryMatrixPairing_sum_single
    (terms : List (Fin N × Fin N)) (z : F₂Cube N) :
    binaryMatrixPairing
        (terms.map fun term ↦ Matrix.single term.1 term.2 1).sum
        (rankOneSelfMatrix z) =
      (terms.map fun term ↦ z term.1 * z term.2).sum := by
  induction terms with
  | nil => simp [binaryMatrixPairing]
  | cons term terms ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [binaryMatrixPairing_add_left, binaryMatrixPairing_single, ih]

/-- Satisfaction of a sparse equation is evaluation of its displayed monomial list. -/
theorem homogeneousQuadraticEquationOfTerms_satisfiedBy_iff
    (terms : List (Fin N × Fin N)) (rhs : 𝔽₂) (z : F₂Cube N) :
    (homogeneousQuadraticEquationOfTerms terms rhs).SatisfiedBy z ↔
      (terms.map fun term ↦ z term.1 * z term.2).sum = rhs := by
  rw [HomogeneousQuadraticEquation.SatisfiedBy,
    homogeneousQuadraticEquationOfTerms, binaryMatrixPairing_sum_single]

namespace BooleanCircuit

/-! ## Circuit coordinates and equations -/

/-- One constant, all inputs, and all gate values form the quadratic witness. -/
def circuitQuadraticVariableCount (C : BooleanCircuit n) : ℕ :=
  1 + (n + C.gateCount)

/-- The explicit homogenizing coordinate. -/
def circuitQuadraticConstantIndex (C : BooleanCircuit n) :
    Fin (circuitQuadraticVariableCount C) :=
  finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin (n + C.gateCount))

/-- The quadratic coordinate assigned to an input wire. -/
def circuitQuadraticInputIndex (C : BooleanCircuit n) (i : Fin n) :
    Fin (circuitQuadraticVariableCount C) :=
  finSumFinEquiv (Sum.inr
    (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin C.gateCount)))

/-- The quadratic coordinate assigned to a gate output. -/
def circuitQuadraticGateIndex (C : BooleanCircuit n) (i : Fin C.gateCount) :
    Fin (circuitQuadraticVariableCount C) :=
  finSumFinEquiv (Sum.inr
    (finSumFinEquiv (Sum.inr i : Fin n ⊕ Fin C.gateCount)))

/-- The canonical extension of a circuit input by the constant and evaluated gate values. -/
def circuitQuadraticWitness (C : BooleanCircuit n) (w : Fin n → Bool) :
    F₂Cube (circuitQuadraticVariableCount C) :=
  fun index ↦
    match finSumFinEquiv.symm index with
    | Sum.inl _ => 1
    | Sum.inr remainder =>
        match finSumFinEquiv.symm remainder with
        | Sum.inl input => pcppBoolF₂Equiv (w input)
        | Sum.inr gate => pcppBoolF₂Equiv (C.evalGate w gate)

@[simp] theorem circuitQuadraticWitness_constant
    (C : BooleanCircuit n) (w : Fin n → Bool) :
    circuitQuadraticWitness C w C.circuitQuadraticConstantIndex = 1 := by
  simp [circuitQuadraticWitness, circuitQuadraticConstantIndex]

@[simp] theorem circuitQuadraticWitness_input
    (C : BooleanCircuit n) (w : Fin n → Bool) (i : Fin n) :
    circuitQuadraticWitness C w (C.circuitQuadraticInputIndex i) =
      pcppBoolF₂Equiv (w i) := by
  simp [circuitQuadraticWitness, circuitQuadraticInputIndex]

@[simp] theorem circuitQuadraticWitness_gate
    (C : BooleanCircuit n) (w : Fin n → Bool) (i : Fin C.gateCount) :
    circuitQuadraticWitness C w (C.circuitQuadraticGateIndex i) =
      pcppBoolF₂Equiv (C.evalGate w i) := by
  simp [circuitQuadraticWitness, circuitQuadraticGateIndex]

@[simp] theorem pcppBoolF₂Equiv_or (a b : Bool) :
    pcppBoolF₂Equiv (a || b) =
      pcppBoolF₂Equiv a + pcppBoolF₂Equiv b +
        pcppBoolF₂Equiv a * pcppBoolF₂Equiv b := by
  cases a <;> cases b <;> norm_num

/-- The equation fixing the homogenizing coordinate to one. -/
def circuitQuadraticConstantEquation (C : BooleanCircuit n) :
    HomogeneousQuadraticEquation C.circuitQuadraticVariableCount :=
  homogeneousQuadraticEquationOfTerms [(C.circuitQuadraticConstantIndex,
    C.circuitQuadraticConstantIndex)] 1

/-- The homogeneous quadratic equation encoding one circuit gate. -/
def circuitQuadraticGateEquation (C : BooleanCircuit n) (i : Fin C.gateCount) :
    HomogeneousQuadraticEquation C.circuitQuadraticVariableCount :=
  let constant := C.circuitQuadraticConstantIndex
  let output := C.circuitQuadraticGateIndex i
  match C.gates i with
  | .input input =>
      homogeneousQuadraticEquationOfTerms
        [(output, constant), (C.circuitQuadraticInputIndex input, constant)] 0
  | .const false =>
      homogeneousQuadraticEquationOfTerms [(output, constant)] 0
  | .const true =>
      homogeneousQuadraticEquationOfTerms [(output, constant), (constant, constant)] 0
  | .neg source =>
      homogeneousQuadraticEquationOfTerms
        [(output, constant),
          (C.circuitQuadraticGateIndex (C.previousGateIndex i source), constant),
          (constant, constant)] 0
  | .and left right =>
      homogeneousQuadraticEquationOfTerms
        [(output, constant),
          (C.circuitQuadraticGateIndex (C.previousGateIndex i left),
            C.circuitQuadraticGateIndex (C.previousGateIndex i right))] 0
  | .or left right =>
      homogeneousQuadraticEquationOfTerms
        [(output, constant),
          (C.circuitQuadraticGateIndex (C.previousGateIndex i left), constant),
          (C.circuitQuadraticGateIndex (C.previousGateIndex i right), constant),
          (C.circuitQuadraticGateIndex (C.previousGateIndex i left),
            C.circuitQuadraticGateIndex (C.previousGateIndex i right))] 0

/-- The final equation requires the circuit output gate to evaluate to true. -/
def circuitQuadraticOutputEquation (C : BooleanCircuit n) :
    HomogeneousQuadraticEquation C.circuitQuadraticVariableCount :=
  homogeneousQuadraticEquationOfTerms
    [(C.circuitQuadraticGateIndex C.output, C.circuitQuadraticConstantIndex),
      (C.circuitQuadraticConstantIndex, C.circuitQuadraticConstantIndex)] 0

/-- The homogeneous quadratic system consisting of the constant, gate, and output equations. -/
def circuitQuadraticSystem (C : BooleanCircuit n) :
    HomogeneousQuadraticSystem C.circuitQuadraticVariableCount :=
  C.circuitQuadraticConstantEquation ::
    (List.ofFn fun i : Fin C.gateCount ↦ C.circuitQuadraticGateEquation i) ++
      [C.circuitQuadraticOutputEquation]

/-- Recover the original input coordinates from an arbitrary alleged quadratic witness. -/
def circuitQuadraticInput (C : BooleanCircuit n)
    (z : F₂Cube C.circuitQuadraticVariableCount) : Fin n → Bool :=
  fun i ↦ pcppBoolF₂Equiv.symm (z (C.circuitQuadraticInputIndex i))

@[simp] theorem pcppBoolF₂Equiv_circuitQuadraticInput
    (C : BooleanCircuit n) (z : F₂Cube C.circuitQuadraticVariableCount) (i : Fin n) :
    pcppBoolF₂Equiv (C.circuitQuadraticInput z i) =
      z (C.circuitQuadraticInputIndex i) := by
  simp [circuitQuadraticInput]

/-! ## Correctness of the finite reduction -/

theorem circuitQuadraticConstantEquation_witness
    (C : BooleanCircuit n) (w : Fin n → Bool) :
    C.circuitQuadraticConstantEquation.SatisfiedBy (C.circuitQuadraticWitness w) := by
  rw [circuitQuadraticConstantEquation,
    homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
  simp

theorem circuitQuadraticGateEquation_witness
    (C : BooleanCircuit n) (w : Fin n → Bool) (i : Fin C.gateCount) :
    (C.circuitQuadraticGateEquation i).SatisfiedBy (C.circuitQuadraticWitness w) := by
  rw [circuitQuadraticGateEquation]
  match hgate : C.gates i with
  | .input input =>
      rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
      simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
        circuitQuadraticWitness_input, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, mul_one]
      rw [C.evalGate_eq_input w i input hgate]
      cases w input <;> norm_num
  | .const value =>
      cases value
      · rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
        simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
        rw [C.evalGate_eq_const w i false hgate]
        norm_num
      · rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
        simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
        rw [C.evalGate_eq_const w i true hgate]
        norm_num
  | .neg source =>
      rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
      simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
      rw [C.evalGate_eq_neg w i source hgate, pcppBoolF₂Equiv_not]
      cases C.evalGate w (C.previousGateIndex i source) <;> norm_num
  | .and left right =>
      rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
      simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
      rw [C.evalGate_eq_and w i left right hgate, pcppBoolF₂Equiv_and]
      cases C.evalGate w (C.previousGateIndex i left) <;>
        cases C.evalGate w (C.previousGateIndex i right) <;> norm_num
  | .or left right =>
      rw [homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
      simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
      rw [C.evalGate_eq_or w i left right hgate, pcppBoolF₂Equiv_or]
      cases C.evalGate w (C.previousGateIndex i left) <;>
        cases C.evalGate w (C.previousGateIndex i right) <;> norm_num

theorem circuitQuadraticOutputEquation_witness
    (C : BooleanCircuit n) (w : Fin n → Bool) (hw : C.acceptedProperty w) :
    C.circuitQuadraticOutputEquation.SatisfiedBy (C.circuitQuadraticWitness w) := by
  rw [circuitQuadraticOutputEquation,
    homogeneousQuadraticEquationOfTerms_satisfiedBy_iff]
  simp only [circuitQuadraticWitness_gate, circuitQuadraticWitness_constant,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
  rw [BooleanCircuit.acceptedProperty, BooleanCircuit.eval] at hw
  rw [hw]
  norm_num

theorem circuitQuadraticWitness_satisfies
    (C : BooleanCircuit n) (w : Fin n → Bool) (hw : C.acceptedProperty w) :
    SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem
      (C.circuitQuadraticWitness w) := by
  intro equation hequation
  rw [circuitQuadraticSystem, List.mem_append] at hequation
  rcases hequation with hgate | houtput
  · rw [List.mem_cons] at hgate
    rcases hgate with rfl | hgate
    · exact C.circuitQuadraticConstantEquation_witness w
    · rw [List.mem_ofFn] at hgate
      obtain ⟨i, rfl⟩ := hgate
      exact C.circuitQuadraticGateEquation_witness w i
  · simp only [List.mem_singleton] at houtput
    subst equation
    exact C.circuitQuadraticOutputEquation_witness w hw

theorem circuitQuadraticConstant_eq_one_of_satisfies
    (C : BooleanCircuit n) (z : F₂Cube C.circuitQuadraticVariableCount)
    (hz : SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem z) :
    z C.circuitQuadraticConstantIndex = 1 := by
  have hequation := hz C.circuitQuadraticConstantEquation (by
    simp [circuitQuadraticSystem])
  rw [circuitQuadraticConstantEquation,
    homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hequation
  calc
    z C.circuitQuadraticConstantIndex =
        z C.circuitQuadraticConstantIndex ^ 2 :=
      (ZMod.pow_card (z C.circuitQuadraticConstantIndex)).symm
    _ = 1 := by simpa [pow_two] using hequation

theorem circuitQuadraticGateValue_eq_evalGate_of_satisfies
    (C : BooleanCircuit n) (z : F₂Cube C.circuitQuadraticVariableCount)
    (hz : SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem z)
    (i : Fin C.gateCount) :
    z (C.circuitQuadraticGateIndex i) =
      pcppBoolF₂Equiv (C.evalGate (C.circuitQuadraticInput z) i) := by
  have hconstant := C.circuitQuadraticConstant_eq_one_of_satisfies z hz
  have hgateValue : ∀ k : ℕ, ∀ hk : k < C.gateCount,
      z (C.circuitQuadraticGateIndex ⟨k, hk⟩) =
        pcppBoolF₂Equiv
          (C.evalGate (C.circuitQuadraticInput z) ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        let gate : Fin C.gateCount := ⟨k, hk⟩
        have hequation := hz (C.circuitQuadraticGateEquation gate) (by
          simp [circuitQuadraticSystem])
        match hgate : C.gates gate with
        | .input input =>
            rw [circuitQuadraticGateEquation, hgate,
              homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hconstant, mul_one] at hequation
            have hvalue :
                z (C.circuitQuadraticGateIndex gate) =
                  z (C.circuitQuadraticInputIndex input) := by
              exact (eq_neg_of_add_eq_zero_left hequation).trans (CharTwo.neg_eq _)
            rw [C.evalGate_eq_input (C.circuitQuadraticInput z) gate input hgate,
              pcppBoolF₂Equiv_circuitQuadraticInput]
            exact hvalue
        | .const value =>
            cases value
            · rw [circuitQuadraticGateEquation, hgate,
                homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, hconstant, mul_one] at hequation
              rw [C.evalGate_eq_const (C.circuitQuadraticInput z) gate false hgate]
              simpa using hequation
            · rw [circuitQuadraticGateEquation, hgate,
                homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, hconstant, mul_one] at hequation
              rw [C.evalGate_eq_const (C.circuitQuadraticInput z) gate true hgate]
              have hvalue := eq_neg_of_add_eq_zero_left hequation
              rw [CharTwo.neg_eq] at hvalue
              simpa using hvalue
        | .neg source =>
            have hsource := ih source.1 source.2 (source.2.trans hk)
            have hsource' :
                z (C.circuitQuadraticGateIndex (C.previousGateIndex gate source)) =
                  pcppBoolF₂Equiv
                    (C.evalGate (C.circuitQuadraticInput z)
                      (C.previousGateIndex gate source)) := by
              simpa [previousGateIndex] using hsource
            rw [circuitQuadraticGateEquation, hgate,
              homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hconstant, mul_one] at hequation
            rw [C.evalGate_eq_neg (C.circuitQuadraticInput z) gate source hgate,
              pcppBoolF₂Equiv_not]
            rw [hsource'] at hequation
            have hvalue :
                z (C.circuitQuadraticGateIndex gate) =
                  pcppBoolF₂Equiv
                      (C.evalGate (C.circuitQuadraticInput z)
                        (C.previousGateIndex gate source)) + 1 := by
              apply (eq_neg_of_add_eq_zero_left ?_).trans (CharTwo.neg_eq _)
              simpa [add_assoc] using hequation
            exact hvalue
        | .and left right =>
            have hleft := ih left.1 left.2 (left.2.trans hk)
            have hright := ih right.1 right.2 (right.2.trans hk)
            have hleft' :
                z (C.circuitQuadraticGateIndex (C.previousGateIndex gate left)) =
                  pcppBoolF₂Equiv
                    (C.evalGate (C.circuitQuadraticInput z)
                      (C.previousGateIndex gate left)) := by
              simpa [previousGateIndex] using hleft
            have hright' :
                z (C.circuitQuadraticGateIndex (C.previousGateIndex gate right)) =
                  pcppBoolF₂Equiv
                    (C.evalGate (C.circuitQuadraticInput z)
                      (C.previousGateIndex gate right)) := by
              simpa [previousGateIndex] using hright
            rw [circuitQuadraticGateEquation, hgate,
              homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hconstant, mul_one] at hequation
            rw [C.evalGate_eq_and (C.circuitQuadraticInput z) gate left right hgate,
              pcppBoolF₂Equiv_and]
            rw [hleft', hright'] at hequation
            exact (eq_neg_of_add_eq_zero_left hequation).trans (CharTwo.neg_eq _)
        | .or left right =>
            have hleft := ih left.1 left.2 (left.2.trans hk)
            have hright := ih right.1 right.2 (right.2.trans hk)
            have hleft' :
                z (C.circuitQuadraticGateIndex (C.previousGateIndex gate left)) =
                  pcppBoolF₂Equiv
                    (C.evalGate (C.circuitQuadraticInput z)
                      (C.previousGateIndex gate left)) := by
              simpa [previousGateIndex] using hleft
            have hright' :
                z (C.circuitQuadraticGateIndex (C.previousGateIndex gate right)) =
                  pcppBoolF₂Equiv
                    (C.evalGate (C.circuitQuadraticInput z)
                      (C.previousGateIndex gate right)) := by
              simpa [previousGateIndex] using hright
            rw [circuitQuadraticGateEquation, hgate,
              homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at hequation
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              add_zero, hconstant, mul_one] at hequation
            rw [C.evalGate_eq_or (C.circuitQuadraticInput z) gate left right hgate,
              pcppBoolF₂Equiv_or]
            rw [hleft', hright'] at hequation
            apply (eq_neg_of_add_eq_zero_left ?_).trans (CharTwo.neg_eq _)
            simpa [add_assoc] using hequation
  exact hgateValue i.1 i.2

theorem circuitQuadraticInput_accepted_of_satisfies
    (C : BooleanCircuit n) (z : F₂Cube C.circuitQuadraticVariableCount)
    (hz : SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem z) :
    C.acceptedProperty (C.circuitQuadraticInput z) := by
  have hconstant := C.circuitQuadraticConstant_eq_one_of_satisfies z hz
  have houtput := hz C.circuitQuadraticOutputEquation (by
    simp [circuitQuadraticSystem])
  rw [circuitQuadraticOutputEquation,
    homogeneousQuadraticEquationOfTerms_satisfiedBy_iff] at houtput
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, hconstant, mul_one] at houtput
  have hgate := C.circuitQuadraticGateValue_eq_evalGate_of_satisfies z hz C.output
  rw [hgate] at houtput
  have hvalue := eq_neg_of_add_eq_zero_left houtput
  rw [CharTwo.neg_eq] at hvalue
  rw [BooleanCircuit.acceptedProperty, BooleanCircuit.eval]
  apply pcppBoolF₂Equiv.injective
  simpa using hvalue

/-- Exercise 7.18(e), pointwise form: an input is accepted exactly when it has a satisfying
quadratic extension agreeing on every original input coordinate. -/
theorem acceptedProperty_iff_exists_satisfyingQuadraticExtension
    (C : BooleanCircuit n) (w : Fin n → Bool) :
    C.acceptedProperty w ↔
      ∃ z : F₂Cube C.circuitQuadraticVariableCount,
        SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem z ∧
          ∀ i, z (C.circuitQuadraticInputIndex i) = pcppBoolF₂Equiv (w i) := by
  constructor
  · intro hw
    exact ⟨C.circuitQuadraticWitness w,
      C.circuitQuadraticWitness_satisfies w hw,
      C.circuitQuadraticWitness_input w⟩
  · rintro ⟨z, hz, hinput⟩
    have haccepted := C.circuitQuadraticInput_accepted_of_satisfies z hz
    have heq : C.circuitQuadraticInput z = w := by
      funext i
      apply pcppBoolF₂Equiv.injective
      rw [pcppBoolF₂Equiv_circuitQuadraticInput, hinput]
    simpa [heq] using haccepted

/-- Exercise 7.18(e): circuit satisfiability is equivalent to satisfiability of the canonical
homogeneous quadratic system. -/
theorem satisfiable_iff_exists_satisfiesCircuitQuadraticSystem
    (C : BooleanCircuit n) :
    C.Satisfiable ↔
      ∃ z : F₂Cube C.circuitQuadraticVariableCount,
        SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem z := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨C.circuitQuadraticWitness w,
      C.circuitQuadraticWitness_satisfies w hw⟩
  · rintro ⟨z, hz⟩
    exact ⟨C.circuitQuadraticInput z,
      C.circuitQuadraticInput_accepted_of_satisfies z hz⟩

@[simp] theorem circuitQuadraticSystem_length (C : BooleanCircuit n) :
    C.circuitQuadraticSystem.length = C.gateCount + 2 := by
  simp [circuitQuadraticSystem]

@[simp] theorem circuitQuadraticVariableCount_eq (C : BooleanCircuit n) :
    C.circuitQuadraticVariableCount = n + C.gateCount + 1 := by
  simp [circuitQuadraticVariableCount, Nat.add_assoc, Nat.add_comm]

/-- Dense coefficient-table size of the reduced quadratic system. -/
def circuitQuadraticSystemDenseSize (C : BooleanCircuit n) : ℕ :=
  C.circuitQuadraticSystem.length *
    C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount

/-- The canonical circuit-to-quadratic reduction has cubic dense output size. -/
theorem circuitQuadraticSystemDenseSize_le_cube (C : BooleanCircuit n) :
    C.circuitQuadraticSystemDenseSize ≤ (n + C.gateCount + 2) ^ 3 := by
  have hequations : C.gateCount + 2 ≤ n + C.gateCount + 2 := by omega
  have hvariables : C.circuitQuadraticVariableCount ≤ n + C.gateCount + 2 := by
    rw [circuitQuadraticVariableCount_eq]
    omega
  rw [circuitQuadraticSystemDenseSize, circuitQuadraticSystem_length, pow_succ, pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul hequations hvariables) hvariables

/-- The zero-input endpoint is the single empty assignment and requires no positivity assumption. -/
theorem zeroInput_satisfiable_iff (C : BooleanCircuit 0) :
    C.Satisfiable ↔ C.acceptedProperty (fun input ↦ Fin.elim0 input) := by
  constructor
  · rintro ⟨w, hw⟩
    simpa only [Subsingleton.elim w (fun input ↦ Fin.elim0 input)] using hw
  · intro hw
    exact ⟨fun input ↦ Fin.elim0 input, hw⟩

/-! ## Circuit-facing four-query PCPP -/

/-- The quadratic witness dimension is positive because it contains the homogenizing coordinate. -/
instance circuitQuadraticVariableCount_neZero (C : BooleanCircuit n) :
    NeZero C.circuitQuadraticVariableCount :=
  ⟨by simp [circuitQuadraticVariableCount]⟩

/-- Length of the extension assignment followed by the two quadratic-character tables. -/
def circuitQuadraticPCPPProofLength (C : BooleanCircuit n) : ℕ :=
  C.circuitQuadraticVariableCount +
    (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount))

/-- Address of an extension-assignment bit in the circuit PCPP proof. -/
def circuitQuadraticExtensionProofIndex (C : BooleanCircuit n)
    (i : Fin C.circuitQuadraticVariableCount) : Fin C.circuitQuadraticPCPPProofLength :=
  Fin.castAdd
    (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) i

/-- Address of an inner homogeneous-quadratic proof bit in the circuit PCPP proof. -/
def circuitQuadraticInnerProofIndex (C : BooleanCircuit n)
    (i : Fin (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount))) :
    Fin C.circuitQuadraticPCPPProofLength :=
  Fin.natAdd C.circuitQuadraticVariableCount i

/-- Extract the alleged extension assignment from a circuit PCPP proof. -/
def circuitQuadraticExtensionProof (C : BooleanCircuit n)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool) :
    Fin C.circuitQuadraticVariableCount → Bool :=
  fun i ↦ proof (C.circuitQuadraticExtensionProofIndex i)

/-- Extract the two inner character tables from a circuit PCPP proof. -/
def circuitQuadraticInnerProof (C : BooleanCircuit n)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool) :
    Fin (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) → Bool :=
  fun i ↦ proof (C.circuitQuadraticInnerProofIndex i)

/-- Concatenate a Boolean extension assignment with its inner homogeneous-quadratic proof. -/
def joinCircuitQuadraticProof (C : BooleanCircuit n)
    (extension : Fin C.circuitQuadraticVariableCount → Bool)
    (innerProof : Fin (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) → Bool) :
    Fin C.circuitQuadraticPCPPProofLength → Bool :=
  fun index ↦
    match finSumFinEquiv.symm index with
    | Sum.inl i => extension i
    | Sum.inr i => innerProof i

@[simp] theorem circuitQuadraticExtensionProof_join
    (C : BooleanCircuit n)
    (extension : Fin C.circuitQuadraticVariableCount → Bool)
    (innerProof : Fin (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) → Bool) :
    C.circuitQuadraticExtensionProof
        (C.joinCircuitQuadraticProof extension innerProof) = extension := by
  funext i
  simp [circuitQuadraticExtensionProof, circuitQuadraticExtensionProofIndex,
    joinCircuitQuadraticProof]

@[simp] theorem circuitQuadraticInnerProof_join
    (C : BooleanCircuit n)
    (extension : Fin C.circuitQuadraticVariableCount → Bool)
    (innerProof : Fin (2 ^ C.circuitQuadraticVariableCount +
      2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) → Bool) :
    C.circuitQuadraticInnerProof
        (C.joinCircuitQuadraticProof extension innerProof) = innerProof := by
  funext i
  simp [circuitQuadraticInnerProof, circuitQuadraticInnerProofIndex,
    joinCircuitQuadraticProof]

/-- The canonical proof contains the evaluated extension and both of its character tables. -/
noncomputable def encodeCircuitQuadraticPCPPProof
    (C : BooleanCircuit n) (w : Fin n → Bool) :
    Fin C.circuitQuadraticPCPPProofLength → Bool :=
  C.joinCircuitQuadraticProof
    ((pcppBoolCubeEquiv C.circuitQuadraticVariableCount).symm
      (C.circuitQuadraticWitness w))
    (encodeHomogeneousQuadraticProof (C.circuitQuadraticWitness w))

/-- Embed every inner verifier address into the proof region of the circuit verifier. -/
def circuitQuadraticInnerVerifierAddress (C : BooleanCircuit n) :
    Sum (Fin C.circuitQuadraticVariableCount)
        (Fin (2 ^ C.circuitQuadraticVariableCount +
          2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount))) →
      Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)
  | Sum.inl i => Sum.inr (C.circuitQuadraticExtensionProofIndex i)
  | Sum.inr i => Sum.inr (C.circuitQuadraticInnerProofIndex i)

/-- The four-query homogeneous-system verifier transported into the circuit proof region. -/
noncomputable def circuitQuadraticInnerFunctionTester (C : BooleanCircuit n) :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)) Bool 4 :=
  reindexDomainFunctionTester C.circuitQuadraticInnerVerifierAddress
    (homogeneousQuadraticPCPPSystem C.circuitQuadraticSystem).verifier

/-- The transported verifier sees exactly the extracted extension and inner proof. -/
theorem circuitQuadraticInnerFunctionTester_acceptanceProbability
    (C : BooleanCircuit n) (w : Fin n → Bool)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool) :
    C.circuitQuadraticInnerFunctionTester.acceptanceProbability
        (inputProofWord w proof) =
      (homogeneousQuadraticPCPPSystem C.circuitQuadraticSystem).acceptanceProbability
        (C.circuitQuadraticExtensionProof proof)
        (C.circuitQuadraticInnerProof proof) := by
  rw [circuitQuadraticInnerFunctionTester,
    reindexDomainFunctionTester_acceptanceProbability,
    PCPPSystem.acceptanceProbability]
  congr 1
  funext address
  rcases address with i | i
  · rfl
  · rfl

/-- Address of a linear truth-table bit inside the full circuit PCPP proof. -/
def circuitQuadraticLinearProofIndex (C : BooleanCircuit n)
    (i : Fin (2 ^ C.circuitQuadraticVariableCount)) :
    Fin C.circuitQuadraticPCPPProofLength :=
  C.circuitQuadraticInnerProofIndex (quadraticLinearProofIndex i)

/-- Three-query consistency between a circuit input and local correction of the alleged
extension character, with the requested character point selected by the explicit input index. -/
@[reducible] noncomputable def circuitQuadraticInputConsistencyThreeTester
    (C : BooleanCircuit n) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)) Bool 3 where
  Seed := Fin n × F₂Cube C.circuitQuadraticVariableCount
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n × F₂Cube C.circuitQuadraticVariableCount)
  queries seed :=
    let i := seed.1
    let y := seed.2
    ![some (Sum.inl i),
      some (Sum.inr (C.circuitQuadraticLinearProofIndex
        (f₂CubeIndexEquiv C.circuitQuadraticVariableCount y))),
      some (Sum.inr (C.circuitQuadraticLinearProofIndex
        (f₂CubeIndexEquiv C.circuitQuadraticVariableCount
          (f₂StandardBasis (C.circuitQuadraticInputIndex i) + y))))]
  accept _ := affineConsistencyTranscriptAccept

/-- Pad the circuit input-consistency branch to the common width four. -/
noncomputable def circuitQuadraticInputConsistencyFunctionTester
    (C : BooleanCircuit n) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)) Bool 4 :=
  padThreeQueryFunctionTester C.circuitQuadraticInputConsistencyThreeTester

/-- The circuit consistency branch averages the mapped local-correction success probabilities. -/
theorem circuitQuadraticInputConsistencyFunctionTester_acceptanceProbability
    (C : BooleanCircuit n) [NeZero n] (w : Fin n → Bool)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool) :
    C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
        (inputProofWord w proof) =
      𝔼 i : Fin n,
        affineCoordinateCorrectionProbability
          (f₂CubeProofFunction
            (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
          (C.circuitQuadraticInputIndex i) (w i) := by
  classical
  rw [circuitQuadraticInputConsistencyFunctionTester,
    padThreeQueryFunctionTester_acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show C.circuitQuadraticInputConsistencyThreeTester.distribution =
    uniformPMF C.circuitQuadraticInputConsistencyThreeTester.Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [circuitQuadraticInputConsistencyThreeTester,
    affineConsistencyTranscriptAccept,
    NonadaptiveFunctionTester.transcript_apply, Fin.isValue, Matrix.cons_val_zero,
    Option.map_some, Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq,
    inputProofWord]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro i _
  rw [affineCoordinateCorrectionProbability, uniformProbability]
  rfl

/-- A corrected extension coordinate rejects a disagreeing original input bit with probability at
least one half. -/
theorem half_bool_mismatch_le_mappedAffineCorrection_rejection
    (f : F₂Cube N → Sign) (coordinate : Fin N) (bit bit₀ : Bool)
    (hcorrect : 1 / 2 ≤
      affineCoordinateCorrectionProbability f coordinate bit₀) :
    (if bit ≠ bit₀ then (1 / 2 : ℝ) else 0) ≤
      1 - affineCoordinateCorrectionProbability f coordinate bit := by
  by_cases hsame : bit = bit₀
  · simp only [hsame, ne_eq, not_true_eq_false, if_false]
    exact sub_nonneg.mpr (affineCoordinateCorrectionProbability_le_one f coordinate bit₀)
  · let output : F₂Cube N → Sign := fun y ↦
      localCorrection f (f₂StandardBasis coordinate) y
    have hpartition :
        uniformProbability (fun y ↦ output y = 1) +
          uniformProbability (fun y ↦ output y = -1) = 1 :=
      uniformProbability_sign_eq_one_add_neg_one_eq_one output
    rw [if_pos hsame]
    cases hbit : bit <;> cases hbit₀ : bit₀
    · exact False.elim (hsame (by rw [hbit, hbit₀]))
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = 1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = -1) := by
        simpa [affineCoordinateCorrectionProbability, output, hbit₀] using hcorrect
      linarith
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = -1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = 1) := by
        simpa [affineCoordinateCorrectionProbability, output, hbit₀] using hcorrect
      linarith
    · exact False.elim (hsame (by rw [hbit, hbit₀]))

/-- Mapped coordinate correction lower-bounds consistency rejection by half the original-input
distance. -/
theorem half_relativeHammingDist_le_circuitQuadraticInputConsistency_rejection
    (C : BooleanCircuit n) [NeZero n]
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool)
    (w w₀ : Fin n → Bool)
    (hcorrect : ∀ i, 1 / 2 ≤
      affineCoordinateCorrectionProbability
        (f₂CubeProofFunction
          (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
        (C.circuitQuadraticInputIndex i) (w₀ i)) :
    (1 / 2 : ℝ) * relativeHammingDist w w₀ ≤
      1 - C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
        (inputProofWord w proof) := by
  rw [C.circuitQuadraticInputConsistencyFunctionTester_acceptanceProbability]
  rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability,
    Finset.mul_expect]
  calc
    (𝔼 i : Fin n, (1 / 2 : ℝ) * if w i ≠ w₀ i then 1 else 0) ≤
        𝔼 i : Fin n,
          (1 - affineCoordinateCorrectionProbability
            (f₂CubeProofFunction
              (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
            (C.circuitQuadraticInputIndex i) (w i)) := by
      apply Finset.expect_le_expect
      intro i _
      simpa [mul_ite] using
        half_bool_mismatch_le_mappedAffineCorrection_rejection
          (f₂CubeProofFunction
            (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
          (C.circuitQuadraticInputIndex i) (w i) (w₀ i) (hcorrect i)
    _ = 1 - 𝔼 i : Fin n,
        affineCoordinateCorrectionProbability
          (f₂CubeProofFunction
            (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
          (C.circuitQuadraticInputIndex i) (w i) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]

/-- The transported inner branch accepts the canonical evaluated extension perfectly. -/
theorem circuitQuadraticInnerFunctionTester_complete
    (C : BooleanCircuit n) (w : Fin n → Bool) (hw : C.acceptedProperty w) :
    C.circuitQuadraticInnerFunctionTester.acceptanceProbability
        (inputProofWord w (C.encodeCircuitQuadraticPCPPProof w)) = 1 := by
  rw [C.circuitQuadraticInnerFunctionTester_acceptanceProbability]
  simp only [encodeCircuitQuadraticPCPPProof,
    circuitQuadraticExtensionProof_join, circuitQuadraticInnerProof_join]
  let z := C.circuitQuadraticWitness w
  let extension :=
    (pcppBoolCubeEquiv C.circuitQuadraticVariableCount).symm z
  have hextension : IsBoolHomogeneousQuadraticSystem
      C.circuitQuadraticSystem extension := by
    change SatisfiesHomogeneousQuadraticSystem C.circuitQuadraticSystem
      (pcppBoolCubeEquiv C.circuitQuadraticVariableCount extension)
    simpa [extension, z] using C.circuitQuadraticWitness_satisfies w hw
  simpa [extension, z] using
    homogeneousQuadraticPCPPSystem_complete
      C.circuitQuadraticSystem extension hextension

/-- The canonical character of the evaluated extension passes mapped input consistency
perfectly. -/
theorem circuitQuadraticInputConsistencyFunctionTester_complete
    (C : BooleanCircuit n) [NeZero n]
    (w : Fin n → Bool) :
    C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
        (inputProofWord w (C.encodeCircuitQuadraticPCPPProof w)) = 1 := by
  classical
  rw [C.circuitQuadraticInputConsistencyFunctionTester_acceptanceProbability]
  simp only [encodeCircuitQuadraticPCPPProof, circuitQuadraticInnerProof_join,
    f₂CubeProofFunction_quadraticLinearProofTable,
    quadraticLinearProofFunction_encodeHomogeneousQuadraticProof]
  calc
    (𝔼 i : Fin n,
        affineCoordinateCorrectionProbability
          (fun x ↦ signEncode (f₂DotProduct (C.circuitQuadraticWitness w) x))
          (C.circuitQuadraticInputIndex i) (w i)) =
        𝔼 _i : Fin n, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro i _
      rw [affineCoordinateCorrectionProbability, uniformProbability]
      calc
        (𝔼 y : F₂Cube C.circuitQuadraticVariableCount,
            if localCorrection (f₂SignCharacter (C.circuitQuadraticWitness w))
                (f₂StandardBasis (C.circuitQuadraticInputIndex i)) y =
              pcppBoolSignEquiv (w i)
            then (1 : ℝ) else 0) =
            𝔼 _y : F₂Cube C.circuitQuadraticVariableCount, (1 : ℝ) := by
          apply Finset.expect_congr rfl
          intro y _
          rw [localCorrection_f₂SignCharacter,
            f₂SignCharacter_standardBasis,
            pcppBoolSignEquiv_eq_signEncode,
            C.circuitQuadraticWitness_input]
          simp
        _ = 1 := Fintype.expect_const 1
    _ = 1 := Fintype.expect_const 1

/-- The circuit verifier uniformly mixes the quadratic-system branch with original-input
consistency. -/
noncomputable def circuitQuadraticFourQueryFunctionTester
    (C : BooleanCircuit n) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)) Bool 4 :=
  uniformMixtureFunctionTester two_pos
    ![C.circuitQuadraticInnerFunctionTester,
      C.circuitQuadraticInputConsistencyFunctionTester]

/-- Circuit-facing four-query PCPP system obtained from the homogeneous quadratic reduction. -/
noncomputable def circuitQuadraticFourQueryPCPPSystem
    (C : BooleanCircuit n) [NeZero n] :
    PCPPSystem Bool n C.circuitQuadraticPCPPProofLength 4 where
  verifier := C.circuitQuadraticFourQueryFunctionTester

/-- The circuit verifier acceptance probability is the mean of its two branches. -/
theorem circuitQuadraticFourQueryPCPPSystem_acceptanceProbability
    (C : BooleanCircuit n) [NeZero n]
    (w : Fin n → Bool)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool) :
    C.circuitQuadraticFourQueryPCPPSystem.acceptanceProbability w proof =
      (C.circuitQuadraticInnerFunctionTester.acceptanceProbability
          (inputProofWord w proof) +
        C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
          (inputProofWord w proof)) / 2 := by
  rw [PCPPSystem.acceptanceProbability, circuitQuadraticFourQueryPCPPSystem,
    circuitQuadraticFourQueryFunctionTester,
    uniformMixtureFunctionTester_acceptanceProbability,
    Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_two]

/-- The canonical extension and its two character tables give perfect completeness. -/
theorem circuitQuadraticFourQueryPCPPSystem_complete
    (C : BooleanCircuit n) [NeZero n]
    (w : Fin n → Bool) (hw : C.acceptedProperty w) :
    C.circuitQuadraticFourQueryPCPPSystem.acceptanceProbability w
        (C.encodeCircuitQuadraticPCPPProof w) = 1 := by
  rw [C.circuitQuadraticFourQueryPCPPSystem_acceptanceProbability,
    C.circuitQuadraticInnerFunctionTester_complete w hw,
    C.circuitQuadraticInputConsistencyFunctionTester_complete w]
  norm_num

/-- Universal rejection rate inherited from the quadratic PCPP after the two-way mixture. -/
noncomputable def circuitQuadraticPCPPRejectionRate : ℝ := 1 / 200000

/-- High overall acceptance gives the inner quadratic and mapped-consistency lower bounds used by
the circuit soundness proof. -/
theorem circuitQuadraticFourQueryPCPPSystem_component_acceptanceProbability_ge
    (C : BooleanCircuit n) [NeZero n]
    (ε : ℝ) (w : Fin n → Bool)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool)
    (haccept : 1 - circuitQuadraticPCPPRejectionRate * ε ≤
      C.circuitQuadraticFourQueryPCPPSystem.acceptanceProbability w proof) :
    1 - homogeneousQuadraticPCPPRejectionRate * ε ≤
        C.circuitQuadraticInnerFunctionTester.acceptanceProbability
          (inputProofWord w proof) ∧
      1 - homogeneousQuadraticPCPPRejectionRate * ε ≤
        C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
          (inputProofWord w proof) := by
  let tests : Fin 2 → NonadaptiveFunctionTester
      (Sum (Fin n) (Fin C.circuitQuadraticPCPPProofLength)) Bool 4 :=
    ![C.circuitQuadraticInnerFunctionTester,
      C.circuitQuadraticInputConsistencyFunctionTester]
  rw [PCPPSystem.acceptanceProbability, circuitQuadraticFourQueryPCPPSystem] at haccept
  have hoverall :
      1 - (homogeneousQuadraticPCPPRejectionRate / (2 : ℕ)) * ε ≤
        (uniformMixtureFunctionTester two_pos tests).acceptanceProbability
          (inputProofWord w proof) := by
    norm_num [circuitQuadraticFourQueryFunctionTester,
      circuitQuadraticPCPPRejectionRate,
      homogeneousQuadraticPCPPRejectionRate] at haccept ⊢
    exact haccept
  have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
    two_pos tests (inputProofWord w proof)
      homogeneousQuadraticPCPPRejectionRate ε hoverall
  exact ⟨by simpa [tests] using hcomponent (0 : Fin 2),
    by simpa [tests] using hcomponent (1 : Fin 2)⟩

/-- High circuit-verifier acceptance recovers a nearby accepted input without a dimension loss. -/
theorem circuitQuadraticFourQueryPCPPSystem_close_of_acceptanceProbability_ge
    (C : BooleanCircuit n) [NeZero n]
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Bool)
    (proof : Fin C.circuitQuadraticPCPPProofLength → Bool)
    (haccept : 1 - circuitQuadraticPCPPRejectionRate * ε ≤
      C.circuitQuadraticFourQueryPCPPSystem.acceptanceProbability w proof) :
    IsCloseToProperty ε w C.acceptedProperty := by
  classical
  obtain ⟨hinner, hconsistency⟩ :=
    C.circuitQuadraticFourQueryPCPPSystem_component_acceptanceProbability_ge
      ε w proof haccept
  rw [C.circuitQuadraticInnerFunctionTester_acceptanceProbability] at hinner
  obtain ⟨γ, hγ, hlinearClose, _hmatrixClose⟩ :=
    homogeneousQuadraticPCPPSystem_character_witness_of_acceptanceProbability_ge
      C.circuitQuadraticSystem ε hε
      (C.circuitQuadraticExtensionProof proof)
      (C.circuitQuadraticInnerProof proof) hinner
  let w₀ : Fin n → Bool := C.circuitQuadraticInput γ
  have hw₀ : C.acceptedProperty w₀ :=
    C.circuitQuadraticInput_accepted_of_satisfies γ hγ
  have hcorrect (i : Fin n) :
      1 / 2 ≤ affineCoordinateCorrectionProbability
        (f₂CubeProofFunction
          (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
        (C.circuitQuadraticInputIndex i) (w₀ i) := by
    have hlocal := quadraticLinearProof_localCorrectionProbability_ge
      (C.circuitQuadraticInnerProof proof) γ ((3 / 1000 : ℝ) * ε)
      hlinearClose (C.circuitQuadraticInputIndex i)
    simpa [w₀, circuitQuadraticInput, pcppBoolCubeEquiv] using
      (show (1 / 2 : ℝ) ≤
          affineCoordinateCorrectionProbability
            (f₂CubeProofFunction
              (quadraticLinearProofTable (C.circuitQuadraticInnerProof proof)))
            (C.circuitQuadraticInputIndex i)
            (((pcppBoolCubeEquiv C.circuitQuadraticVariableCount).symm γ)
              (C.circuitQuadraticInputIndex i)) by
        nlinarith [hlocal, hε.2])
  have hdistance :=
    C.half_relativeHammingDist_le_circuitQuadraticInputConsistency_rejection
      proof w w₀ hcorrect
  have hrejection :
      1 - C.circuitQuadraticInputConsistencyFunctionTester.acceptanceProbability
          (inputProofWord w proof) ≤
        homogeneousQuadraticPCPPRejectionRate * ε := by
    linarith
  refine ⟨w₀, hw₀, ?_⟩
  unfold IsClose
  have hdistance' := hdistance.trans hrejection
  norm_num [homogeneousQuadraticPCPPRejectionRate] at hdistance'
  nlinarith [hdistance', hε.1]

/-- Exercise 7.18(e): the canonical circuit reduction yields a four-query PCPP with universal
positive rate and exact exponential proof layout. -/
theorem circuitQuadraticFourQueryPCPPSystem_isPCPP
    (C : BooleanCircuit n) [NeZero n] :
    IsPCPP C.circuitQuadraticFourQueryPCPPSystem
      C.acceptedProperty circuitQuadraticPCPPRejectionRate := by
  apply isPCPP_of_exists_close_of_acceptanceProbability_ge
  · norm_num [circuitQuadraticPCPPRejectionRate]
  · intro w hw
    exact ⟨C.encodeCircuitQuadraticPCPPProof w,
      C.circuitQuadraticFourQueryPCPPSystem_complete w hw⟩
  · exact C.circuitQuadraticFourQueryPCPPSystem_close_of_acceptanceProbability_ge

/-- Circuit-facing semantic four-query PCPP description. -/
noncomputable def circuitQuadraticFourQueryPCPPDescription
    (C : BooleanCircuit n) [NeZero n] :
    PCPPDescription n C.acceptedProperty where
  proofLength := C.circuitQuadraticPCPPProofLength
  queryCount := 4
  system := C.circuitQuadraticFourQueryPCPPSystem
  rejectionRate := circuitQuadraticPCPPRejectionRate
  isPCPP := C.circuitQuadraticFourQueryPCPPSystem_isPCPP

/-- The four-query description has exactly the extension-plus-two-tables proof length. -/
@[simp] theorem circuitQuadraticFourQueryPCPPDescription_proofLength
    (C : BooleanCircuit n) [NeZero n] :
    C.circuitQuadraticFourQueryPCPPDescription.proofLength =
      C.circuitQuadraticVariableCount +
        (2 ^ C.circuitQuadraticVariableCount +
          2 ^ (C.circuitQuadraticVariableCount * C.circuitQuadraticVariableCount)) := rfl

/-- The exact four-query proof length is at most three copies of a single exponential whose
exponent is the square of the linear reduction size. -/
theorem circuitQuadraticPCPPProofLength_le_three_mul_two_pow_square
    (C : BooleanCircuit n) :
    C.circuitQuadraticPCPPProofLength ≤
      3 * 2 ^ ((n + C.gateCount + 1) ^ 2) := by
  let N := C.circuitQuadraticVariableCount
  have hNpos : 0 < N := by simp [N]
  have hNleSq : N ≤ N * N := by nlinarith
  have hNlePow : N ≤ 2 ^ (N * N) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) hNleSq)
  have hpowLe : 2 ^ N ≤ 2 ^ (N * N) :=
    Nat.pow_le_pow_right (by omega) hNleSq
  change N + (2 ^ N + 2 ^ (N * N)) ≤ _
  rw [show n + C.gateCount + 1 = N by
    simp [N, Nat.add_assoc], pow_two]
  omega

/-- At zero input length the circuit property is either universal or empty. -/
theorem acceptedProperty_zero_universal_or_empty (C : BooleanCircuit 0) :
    (∀ w, C.acceptedProperty w) ∨ (∀ w, ¬C.acceptedProperty w) := by
  let emptyInput : Fin 0 → Bool := fun i ↦ Fin.elim0 i
  by_cases h : C.acceptedProperty emptyInput
  · left
    intro w
    simpa only [Subsingleton.elim w emptyInput] using h
  · right
    intro w hw
    exact h (by simpa only [Subsingleton.elim w emptyInput] using hw)

/-- Every circuit dimension is covered: zero inputs are classified explicitly, and positive
inputs receive the circuit-facing four-query description. -/
theorem circuitQuadraticFourQueryPCPPDescription_or_zero
    {n : ℕ} (C : BooleanCircuit n) :
    (n = 0 ∧
      ((∀ w, C.acceptedProperty w) ∨ (∀ w, ¬C.acceptedProperty w))) ∨
      ∃ h : NeZero n,
        Nonempty (@PCPPDescription n h C.acceptedProperty) := by
  by_cases hn : n = 0
  · left
    subst n
    exact ⟨rfl, C.acceptedProperty_zero_universal_or_empty⟩
  · right
    let h : NeZero n := ⟨hn⟩
    exact ⟨h, ⟨@circuitQuadraticFourQueryPCPPDescription n C h⟩⟩

/-! ## Theorem 7.19: canonical three-query composition -/

/-- Apply Exercise 7.12 to the circuit-facing four-query PCPP. -/
noncomputable def circuitQuadraticThreeQueryPCPPDescription
    (C : BooleanCircuit n) [NeZero n] :
  PCPPDescription n C.acceptedProperty :=
  threeQueryPCPPDescription C.circuitQuadraticFourQueryPCPPDescription (by
    change 0 < 4
    norm_num)

/-- The composed verifier makes exactly three queries. -/
@[simp] theorem circuitQuadraticThreeQueryPCPPDescription_queryCount
    (C : BooleanCircuit n) [NeZero n] :
    C.circuitQuadraticThreeQueryPCPPDescription.queryCount = 3 := rfl

/-- The universal rejection rate after the canonical four-to-three-query conversion. -/
@[simp] theorem circuitQuadraticThreeQueryPCPPDescription_rejectionRate
    (C : BooleanCircuit n) [NeZero n] :
    C.circuitQuadraticThreeQueryPCPPDescription.rejectionRate =
      (1 / 12800000 : ℝ) := by
  rw [circuitQuadraticThreeQueryPCPPDescription,
    threeQueryPCPPDescription_rejectionRate]
  norm_num [circuitQuadraticFourQueryPCPPDescription,
    circuitQuadraticPCPPRejectionRate]

/-- Exact proof-length accounting for the circuit PCPP after Exercise 7.12. -/
theorem circuitQuadraticThreeQueryPCPPDescription_proofLength
    (C : BooleanCircuit n) [NeZero n] :
    C.circuitQuadraticThreeQueryPCPPDescription.proofLength =
      C.circuitQuadraticPCPPProofLength +
        64 * C.circuitQuadraticFourQueryPCPPSystem.descriptionSize := by
  rw [circuitQuadraticThreeQueryPCPPDescription,
    threeQueryPCPPDescription_proofLength]
  rfl

end BooleanCircuit

/-! ## Finite description-size bounds -/

/-- The explicit split-character seed space embeds each of its three factors into the ambient
binary cube. -/
theorem splitCharacterSeed_card_le_three_cube_powers
    {d : ℕ} {H : Submodule 𝔽₂ (F₂Cube d)}
    (split : BinarySubspaceSplit H) :
    Fintype.card (SplitCharacterSeed split) ≤ 2 ^ (3 * d) := by
  classical
  letI : Fintype H := split.subspaceFintype
  have hcomplementInjection : Function.Injective
      (fun x : F₂Cube split.dimension ↦ split.point (0 : H) x) := by
    intro x y hxy
    have hpairs : ((0 : H), x) = ((0 : H), y) := split.equiv.injective hxy
    exact congrArg Prod.snd hpairs
  have hcomplement :
      Fintype.card (F₂Cube split.dimension) ≤ 2 ^ d := by
    calc
      Fintype.card (F₂Cube split.dimension) ≤ Fintype.card (F₂Cube d) :=
        Fintype.card_le_of_injective _ hcomplementInjection
      _ = 2 ^ d := by simp
  have hsubspace : Fintype.card H ≤ 2 ^ d := by
    calc
      Fintype.card H ≤ Fintype.card (F₂Cube d) :=
        Fintype.card_le_of_injective (fun h : H ↦ (h : F₂Cube d)) Subtype.coe_injective
      _ = 2 ^ d := by simp
  change Fintype.card
    ((F₂Cube split.dimension × F₂Cube split.dimension) × H) ≤ _
  rw [Fintype.card_prod, Fintype.card_prod]
  calc
    (Fintype.card (F₂Cube split.dimension) *
        Fintype.card (F₂Cube split.dimension)) * Fintype.card H ≤
        ((2 ^ d) * (2 ^ d)) * (2 ^ d) :=
      Nat.mul_le_mul (Nat.mul_le_mul hcomplement hcomplement) hsubspace
    _ = 2 ^ (3 * d) := by
      rw [show 3 * d = d + d + d by omega, pow_add, pow_add]

/-- The conditional simultaneous-equation character tester still has at most three ambient-cube
factors in its seed space. -/
theorem linearizedQuadraticSystemCharacterTester_seed_card_le
    {d : ℕ} (L : HomogeneousQuadraticSystem d) :
    Fintype.card (linearizedQuadraticSystemCharacterTester L).Seed ≤
      2 ^ (3 * (d * d)) := by
  classical
  by_cases hsolv : ∃ a, SatisfiesLinearizedQuadraticSystem L a
  · rw [linearizedQuadraticSystemCharacterTester, dif_pos hsolv]
    change Fintype.card
      (SplitCharacterSeed
        (binarySubspaceSplit (perpendicularSubspace
          (homogeneousQuadraticSystemDirection L)))) ≤ _
    exact splitCharacterSeed_card_le_three_cube_powers _
  · rw [linearizedQuadraticSystemCharacterTester, dif_neg hsolv]
    change Fintype.card Unit ≤ 2 ^ (3 * (d * d))
    simpa using Nat.one_le_two_pow

/-- The three explicit seed families of the quadratic pair tester have exponential cardinality in
a quadratic polynomial of the ambient dimension. -/
theorem quadraticCharacterPairTester_seed_card_le (d : ℕ) :
    Fintype.card (quadraticCharacterPairTester d).Seed ≤
      3 * 2 ^ (3 * (d + 1) ^ 2) := by
  classical
  rw [quadraticCharacterPairTester]
  change Fintype.card (Σ i : Fin 3,
    (![quadraticPairLinearBLRTester d, quadraticPairMatrixBLRTester d,
      quadraticPairRankOneTester d] i).Seed) ≤ _
  rw [Fintype.card_sigma]
  calc
    (∑ i : Fin 3, Fintype.card
        (![quadraticPairLinearBLRTester d, quadraticPairMatrixBLRTester d,
          quadraticPairRankOneTester d] i).Seed) ≤
        ∑ _i : Fin 3, 2 ^ (3 * (d + 1) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      fin_cases i
      · change Fintype.card (F₂Cube d × F₂Cube d) ≤ _
        rw [Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      · change Fintype.card (F₂Cube (d * d) × F₂Cube (d * d)) ≤ _
        rw [Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
      · change Fintype.card
          ((F₂Cube d × F₂Cube d) × F₂Cube (d * d)) ≤ _
        rw [Fintype.card_prod, Fintype.card_prod]
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
        rw [← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = 3 * 2 ^ (3 * (d + 1) ^ 2) := by simp

/-- The input/linear-table consistency seed has a uniform exponential bound. -/
theorem affineConsistencyFunctionTester_seed_card_le (d : ℕ) [NeZero d] :
    Fintype.card (affineConsistencyFunctionTester d).Seed ≤
      2 ^ (3 * (d + 1) ^ 2) := by
  change Fintype.card (Fin d × F₂Cube d) ≤ _
  rw [Fintype.card_prod]
  simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have hd : d ≤ 2 ^ d := Nat.lt_two_pow_self.le
  calc
    d * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ hd
    _ = 2 ^ (d + d) := by rw [pow_add]
    _ ≤ 2 ^ (3 * (d + 1) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Domain and alphabet transports preserve the pair tester's seed bound. -/
theorem quadraticPairProofFunctionTester_seed_card_le (d : ℕ) :
    Fintype.card (quadraticPairProofFunctionTester d).Seed ≤
      3 * 2 ^ (3 * (d + 1) ^ 2) := by
  change Fintype.card (quadraticCharacterPairTester d).Seed ≤ _
  exact quadraticCharacterPairTester_seed_card_le d

/-- Domain, alphabet, and query-padding transports preserve the simultaneous-equation seed
bound. -/
theorem quadraticSystemProofFunctionTester_seed_card_le
    {d : ℕ} (L : HomogeneousQuadraticSystem d) :
    Fintype.card (quadraticSystemProofFunctionTester L).Seed ≤
      2 ^ (3 * (d + 1) ^ 2) := by
  change Fintype.card (linearizedQuadraticSystemCharacterTester L).Seed ≤ _
  exact (linearizedQuadraticSystemCharacterTester_seed_card_le L).trans
    (Nat.pow_le_pow_right (by omega) (by nlinarith))

/-- Reindexing and padding preserve the quadratic input-consistency seed bound. -/
theorem quadraticInputConsistencyFunctionTester_seed_card_le
    (d : ℕ) [NeZero d] :
    Fintype.card (quadraticInputConsistencyFunctionTester d).Seed ≤
      2 ^ (3 * (d + 1) ^ 2) := by
  change Fintype.card (affineConsistencyFunctionTester d).Seed ≤ _
  exact affineConsistencyFunctionTester_seed_card_le d

/-- The complete homogeneous-quadratic verifier has at most five copies of the common
exponential seed bound. -/
theorem homogeneousQuadraticPCPPSystem_descriptionSize_le
    {d : ℕ} (L : HomogeneousQuadraticSystem d) [NeZero d] :
    (homogeneousQuadraticPCPPSystem L).descriptionSize ≤
      5 * 2 ^ (3 * (d + 1) ^ 2) := by
  rw [PCPPSystem.descriptionSize, homogeneousQuadraticPCPPSystem,
    homogeneousQuadraticProofFunctionTester]
  change Fintype.card (Σ i : Fin 3,
    (![quadraticPairProofFunctionTester d,
      quadraticSystemProofFunctionTester L,
      quadraticInputConsistencyFunctionTester d] i).Seed) ≤ _
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  change Fintype.card (quadraticPairProofFunctionTester d).Seed +
      Fintype.card (quadraticSystemProofFunctionTester L).Seed +
      Fintype.card (quadraticInputConsistencyFunctionTester d).Seed ≤ _
  have hpair := quadraticPairProofFunctionTester_seed_card_le d
  have hsystem := quadraticSystemProofFunctionTester_seed_card_le L
  have hconsistency := quadraticInputConsistencyFunctionTester_seed_card_le d
  omega

/-- The mapped original-input consistency branch has one input coordinate and one ambient-cube
point in its seed. -/
theorem BooleanCircuit.circuitQuadraticInputConsistencyFunctionTester_seed_card_le
    (C : BooleanCircuit n) [NeZero n] :
    Fintype.card C.circuitQuadraticInputConsistencyFunctionTester.Seed ≤
      2 ^ (3 * (C.circuitQuadraticVariableCount + 1) ^ 2) := by
  change Fintype.card (Fin n × F₂Cube C.circuitQuadraticVariableCount) ≤ _
  rw [Fintype.card_prod]
  simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have hn : n ≤ C.circuitQuadraticVariableCount := by
    unfold BooleanCircuit.circuitQuadraticVariableCount
    omega
  have hN : C.circuitQuadraticVariableCount ≤
      2 ^ C.circuitQuadraticVariableCount := Nat.lt_two_pow_self.le
  calc
    n * 2 ^ C.circuitQuadraticVariableCount ≤
        C.circuitQuadraticVariableCount * 2 ^ C.circuitQuadraticVariableCount :=
      Nat.mul_le_mul_right _ hn
    _ ≤ 2 ^ C.circuitQuadraticVariableCount *
        2 ^ C.circuitQuadraticVariableCount := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (C.circuitQuadraticVariableCount +
        C.circuitQuadraticVariableCount) := by rw [pow_add]
    _ ≤ 2 ^ (3 * (C.circuitQuadraticVariableCount + 1) ^ 2) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- The actual four-query circuit verifier has at most six copies of the common exponential
seed bound. -/
theorem BooleanCircuit.circuitQuadraticFourQueryPCPPSystem_descriptionSize_le
    (C : BooleanCircuit n) [NeZero n] :
    C.circuitQuadraticFourQueryPCPPSystem.descriptionSize ≤
      6 * 2 ^ (3 * (C.circuitQuadraticVariableCount + 1) ^ 2) := by
  rw [PCPPSystem.descriptionSize,
    BooleanCircuit.circuitQuadraticFourQueryPCPPSystem,
    BooleanCircuit.circuitQuadraticFourQueryFunctionTester]
  change Fintype.card (Σ i : Fin 2,
    (![C.circuitQuadraticInnerFunctionTester,
      C.circuitQuadraticInputConsistencyFunctionTester] i).Seed) ≤ _
  rw [Fintype.card_sigma, Fin.sum_univ_two]
  change Fintype.card
      (homogeneousQuadraticPCPPSystem C.circuitQuadraticSystem).verifier.Seed +
    Fintype.card C.circuitQuadraticInputConsistencyFunctionTester.Seed ≤ _
  have hinner := homogeneousQuadraticPCPPSystem_descriptionSize_le
    C.circuitQuadraticSystem
  rw [PCPPSystem.descriptionSize] at hinner
  have hconsistency :=
    C.circuitQuadraticInputConsistencyFunctionTester_seed_card_le
  omega

/-- The pure four-query semantic reduction supplied by the finite circuit-to-quadratic
construction. -/
noncomputable def circuitQuadraticFourQuerySemanticPCPPReduction :
    SemanticPCPPReduction :=
  fun C ↦ C.circuitQuadraticFourQueryPCPPDescription

/-- Every output of the four-query semantic reduction has positive query count. -/
theorem circuitQuadraticFourQuerySemanticPCPPReduction_queryCount_pos
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    0 < (circuitQuadraticFourQuerySemanticPCPPReduction C).queryCount := by
  norm_num [circuitQuadraticFourQuerySemanticPCPPReduction,
    BooleanCircuit.circuitQuadraticFourQueryPCPPDescription]

/-- Theorem 7.19's semantic three-query PCPP reduction for Boolean circuits. -/
noncomputable def quadraticCircuitSemanticPCPPReduction :
    SemanticPCPPReduction :=
  semanticPCPPReductionToThreeQueries
    circuitQuadraticFourQuerySemanticPCPPReduction
    circuitQuadraticFourQuerySemanticPCPPReduction_queryCount_pos

/-- Theorem 7.19 has three queries and a universal positive rejection rate. -/
theorem quadraticCircuitSemanticPCPPReduction_resources
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    (quadraticCircuitSemanticPCPPReduction C).queryCount = 3 ∧
      (quadraticCircuitSemanticPCPPReduction C).rejectionRate =
        (1 / 12800000 : ℝ) := by
  constructor
  · rfl
  · exact C.circuitQuadraticThreeQueryPCPPDescription_rejectionRate

/-- Theorem 7.19 retains the exact finite proof-length formula from Exercise 7.12. -/
theorem quadraticCircuitSemanticPCPPReduction_proofLength
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    (quadraticCircuitSemanticPCPPReduction C).proofLength =
      C.circuitQuadraticPCPPProofLength +
        64 * C.circuitQuadraticFourQueryPCPPSystem.descriptionSize :=
  C.circuitQuadraticThreeQueryPCPPDescription_proofLength

/-- Theorem 7.19's three-query proof length is bounded by a single exponential in an explicit
quadratic polynomial of the input length plus circuit gate count. -/
theorem quadraticCircuitSemanticPCPPReduction_proofLength_le_explicit
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    (quadraticCircuitSemanticPCPPReduction C).proofLength ≤
      2 ^ (12 * (n + C.gateCount + 2) ^ 2) := by
  let N := C.circuitQuadraticVariableCount
  let B := 2 ^ (3 * (N + 1) ^ 2)
  have hfourRaw := C.circuitQuadraticPCPPProofLength_le_three_mul_two_pow_square
  have hsmallExponent : (n + C.gateCount + 1) ^ 2 ≤ 3 * (N + 1) ^ 2 := by
    have hbase : n + C.gateCount + 1 ≤ N + 1 := by
      simp only [N, BooleanCircuit.circuitQuadraticVariableCount]
      omega
    exact (Nat.pow_le_pow_left hbase 2).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hfour : C.circuitQuadraticPCPPProofLength ≤ 3 * B := by
    exact hfourRaw.trans (Nat.mul_le_mul_left 3
      (Nat.pow_le_pow_right (by omega) hsmallExponent))
  have hdescription :
      C.circuitQuadraticFourQueryPCPPSystem.descriptionSize ≤ 6 * B :=
    C.circuitQuadraticFourQueryPCPPSystem_descriptionSize_le
  rw [quadraticCircuitSemanticPCPPReduction_proofLength]
  calc
    C.circuitQuadraticPCPPProofLength +
        64 * C.circuitQuadraticFourQueryPCPPSystem.descriptionSize ≤
        3 * B + 64 * (6 * B) :=
      Nat.add_le_add hfour (Nat.mul_le_mul_left 64 hdescription)
    _ ≤ 512 * B := by omega
    _ = 2 ^ (3 * (N + 1) ^ 2 + 9) := by
      simp only [B, show 512 = 2 ^ 9 by norm_num, pow_add]
      rw [Nat.mul_comm]
    _ ≤ 2 ^ (12 * (n + C.gateCount + 2) ^ 2) := by
      apply Nat.pow_le_pow_right (by omega)
      have hone : 1 ≤ (n + C.gateCount + 2) ^ 2 :=
        Nat.one_le_pow 2 _ (by omega)
      rw [show N + 1 = n + C.gateCount + 2 by
        simp only [N, BooleanCircuit.circuitQuadraticVariableCount]
        omega]
      omega

/-- The narrow machine boundary for Theorem 7.19: implementations certify the already-proved
semantic construction through the existing output-sensitive Exercise 7.12 adapter. -/
abbrev QuadraticCircuitOutputSensitiveAdapter
    (circuitEncoding : BooleanCircuitEncoding) :=
  ThreeQueryOutputSensitiveAdapter circuitEncoding
    circuitQuadraticFourQuerySemanticPCPPReduction
    circuitQuadraticFourQuerySemanticPCPPReduction_queryCount_pos

/-- An output-sensitive implementation computes exactly the canonical three-query semantics. -/
theorem QuadraticCircuitOutputSensitiveAdapter.semantic_eq_canonical
    {circuitEncoding : BooleanCircuitEncoding}
    (adapter : QuadraticCircuitOutputSensitiveAdapter circuitEncoding)
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    adapter.outputSensitive.semantic C = quadraticCircuitSemanticPCPPReduction C :=
  adapter.semantic_eq C

end FABL
