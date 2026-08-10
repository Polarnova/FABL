/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.DictatorTesting

/-!
# Probabilistically checkable proofs of proximity

Book items: Definitions 7.10, 7.11, 7.13, Equation (7.2), and the semantic part of
Definition 7.17.

The tester and PCPP semantics are finite and pure. General Boolean circuits are intrinsically
acyclic ordered DAGs. Machine encodings and the output-sensitive running-time requirement of
Definition 7.17 live in the separate complexity boundary.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

universe u

/-! ## String testers -/

/-- O'Donnell, Definition 7.10: an `r`-query tester for a length-`n` string over `Alphabet`. -/
abbrev NonadaptiveStringTester (Alphabet : Type u) (n r : ℕ) :=
  NonadaptiveFunctionTester (Fin n) Alphabet r

/-- O'Donnell, Definition 7.11: local testing of a finite-alphabet string property. -/
abbrev IsLocalStringTester
    {Alphabet : Type u} [DecidableEq Alphabet] {n r : ℕ} [NeZero n]
    (T : NonadaptiveStringTester Alphabet n r)
    (P : (Fin n → Alphabet) → Prop) (rate : ℝ) : Prop :=
  IsLocalTester T P rate

/-! ## PCPP semantics -/

/-- Concatenate an alleged input and a proof without hiding the two regions behind arithmetic
casts. -/
def inputProofWord {Alphabet : Type u} {n ℓ : ℕ}
    (w : Fin n → Alphabet) (proof : Fin ℓ → Alphabet) :
    Sum (Fin n) (Fin ℓ) → Alphabet :=
  Sum.elim w proof

/-- A finite `r`-query verifier for a length-`n` input and a length-`ℓ` proof. -/
structure PCPPSystem (Alphabet : Type u) (n ℓ r : ℕ) where
  /-- The verifier queries the disjoint input/proof address space. -/
  verifier : NonadaptiveFunctionTester (Sum (Fin n) (Fin ℓ)) Alphabet r

namespace PCPPSystem

variable {Alphabet : Type u} {n ℓ r : ℕ}

/-- Acceptance probability of a PCPP verifier on an alleged input and proof. -/
noncomputable def acceptanceProbability (V : PCPPSystem Alphabet n ℓ r)
    (w : Fin n → Alphabet) (proof : Fin ℓ → Alphabet) : ℝ :=
  V.verifier.acceptanceProbability (inputProofWord w proof)

/-- Rejection probability of a PCPP verifier on an alleged input and proof. -/
noncomputable def rejectionProbability (V : PCPPSystem Alphabet n ℓ r)
    (w : Fin n → Alphabet) (proof : Fin ℓ → Alphabet) : ℝ :=
  1 - V.acceptanceProbability w proof

end PCPPSystem

/-- O'Donnell, Definition 7.13: perfect-completeness PCPP with linear proximity soundness.

The distance condition quantifies only over the alleged input `w`; no distance is imposed on the
proof. The universal formulation also handles an empty property honestly. -/
def IsPCPP
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet]
    {n ℓ r : ℕ} [NeZero n]
    (V : PCPPSystem Alphabet n ℓ r)
    (P : (Fin n → Alphabet) → Prop) (rate : ℝ) : Prop :=
  0 < rate ∧
    (∀ w, P w → ∃ proof, V.acceptanceProbability w proof = 1) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ w,
        (∀ w', P w' → IsFar ε w w') →
          ∀ proof, rate * ε < V.rejectionProbability w proof

/-- High verifier acceptance yields a close property member whenever the property is nonempty. -/
theorem IsPCPP.exists_close_of_acceptanceProbability_ge
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet]
    {n ℓ r : ℕ} [NeZero n]
    {V : PCPPSystem Alphabet n ℓ r}
    {P : (Fin n → Alphabet) → Prop} {rate ε : ℝ}
    (hV : IsPCPP V P rate) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Alphabet) (proof : Fin ℓ → Alphabet)
    (haccept : 1 - rate * ε ≤ V.acceptanceProbability w proof) :
    IsCloseToProperty ε w P := by
  classical
  by_contra hclose
  have hfar : ∀ w', P w' → IsFar ε w w' := by
    intro w' hw'
    rw [IsFar]
    exact lt_of_not_ge fun hdist ↦ hclose ⟨w', hw', hdist⟩
  have hsound := hV.2.2 ε hε w hfar proof
  rw [PCPPSystem.rejectionProbability] at hsound
  linarith

/-- The high-acceptance implication is sufficient for PCPP soundness. -/
theorem isPCPP_of_exists_close_of_acceptanceProbability_ge
    {Alphabet : Type u} [Fintype Alphabet] [DecidableEq Alphabet]
    {n ℓ r : ℕ} [NeZero n]
    (V : PCPPSystem Alphabet n ℓ r)
    (P : (Fin n → Alphabet) → Prop) (rate : ℝ) (hrate : 0 < rate)
    (hcomplete : ∀ w, P w → ∃ proof, V.acceptanceProbability w proof = 1)
    (hclose : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ w proof,
      1 - rate * ε ≤ V.acceptanceProbability w proof →
        IsCloseToProperty ε w P) :
    IsPCPP V P rate := by
  refine ⟨hrate, hcomplete, ?_⟩
  intro ε hε w hfar proof
  rw [PCPPSystem.rejectionProbability]
  by_contra hsound
  have haccept : 1 - rate * ε ≤ V.acceptanceProbability w proof := by
    linarith
  obtain ⟨w', hw', hdist⟩ := hclose ε hε w proof haccept
  exact (not_lt_of_ge hdist) (hfar w' hw')

/-! ## General Boolean circuits -/

/-- One gate in a topologically ordered Boolean DAG. A gate at position `i` can reference only
the preceding `i` gates. -/
inductive OrderedBooleanGate (n : ℕ) (i : ℕ) where
  /-- Read an input bit. -/
  | input (inputIndex : Fin n)
  /-- A Boolean constant. -/
  | const (value : Bool)
  /-- Negation of an earlier gate. -/
  | neg (source : Fin i)
  /-- Conjunction of two earlier gates. -/
  | and (left right : Fin i)
  /-- Disjunction of two earlier gates. -/
  | or (left right : Fin i)

/-- A finite, single-output, topologically ordered Boolean DAG.

The dependent gate table makes cyclic or forward references unrepresentable. Sharing is retained,
so `gateCount` is the circuit size rather than the size of an unfolded formula. -/
structure BooleanCircuit (n : ℕ) where
  /-- Number of gates. -/
  gateCount : ℕ
  /-- Gate at each position in topological order. -/
  gates : (i : Fin gateCount) → OrderedBooleanGate n i.1
  /-- Distinguished output gate. Its type forces every circuit to contain a gate. -/
  output : Fin gateCount

namespace BooleanCircuit

variable {n : ℕ}

/-- Evaluate a gate of an ordered Boolean DAG. -/
def evalGate (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) : Bool :=
  match C.gates i with
  | .input j => input j
  | .const value => value
  | .neg source => !(C.evalGate input ⟨source.1, source.2.trans i.2⟩)
  | .and left right =>
      C.evalGate input ⟨left.1, left.2.trans i.2⟩ &&
        C.evalGate input ⟨right.1, right.2.trans i.2⟩
  | .or left right =>
      C.evalGate input ⟨left.1, left.2.trans i.2⟩ ||
        C.evalGate input ⟨right.1, right.2.trans i.2⟩
termination_by i.1

/-- Evaluate the output gate of a Boolean circuit. -/
def eval (C : BooleanCircuit n) (input : Fin n → Bool) : Bool :=
  C.evalGate input C.output

/-- Circuit size in Definition 7.17. -/
def size (C : BooleanCircuit n) : ℕ :=
  C.gateCount

/-- O'Donnell, Equation (7.2): the string property accepted by a circuit. -/
def acceptedProperty (C : BooleanCircuit n) (input : Fin n → Bool) : Prop :=
  C.eval input = true

end BooleanCircuit

/-- A semantic PCPP description for a string property. The separate complexity adapter encodes
this data and certifies the output-sensitive runtime of a reduction which produces it. -/
structure PCPPDescription (n : ℕ) [NeZero n] (P : (Fin n → Bool) → Prop) where
  /-- Proof length. -/
  proofLength : ℕ
  /-- Query count. -/
  queryCount : ℕ
  /-- Finite verifier. -/
  system : PCPPSystem Bool n proofLength queryCount
  /-- Rejection rate. -/
  rejectionRate : ℝ
  /-- The verifier has the stated PCPP semantics. -/
  isPCPP : IsPCPP system P rejectionRate

/-- The pure semantic layer of a PCPP reduction, before machine encoding and runtime charges. -/
abbrev SemanticPCPPReduction :=
  {n : ℕ} → [NeZero n] → (C : BooleanCircuit n) → PCPPDescription n C.acceptedProperty

end FABL
