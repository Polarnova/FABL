/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.PCPP

/-!
# Acceptance gaps of finite PCPP verifiers

Book item: the finite semantic gap in Exercise 7.19.
-/

open Finset Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

@[expose] public section

namespace FABL

namespace PCPPSystem

variable {n proofLength queryCount : ℕ} [NeZero n]

/-- A maximizing input/proof pair for a finite Boolean PCPP verifier. -/
noncomputable def optimalInputProof
    (V : PCPPSystem Bool n proofLength queryCount) :
    (Fin n → Bool) × (Fin proofLength → Bool) :=
  Classical.choose (Finite.exists_max fun pair :
    (Fin n → Bool) × (Fin proofLength → Bool) ↦
      V.acceptanceProbability pair.1 pair.2)

/-- Maximum verifier acceptance over all alleged inputs and proofs. -/
noncomputable def optimumAcceptance
    (V : PCPPSystem Bool n proofLength queryCount) : ℝ :=
  V.acceptanceProbability V.optimalInputProof.1 V.optimalInputProof.2

omit [NeZero n] in
theorem acceptanceProbability_le_optimumAcceptance
    (V : PCPPSystem Bool n proofLength queryCount)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool) :
    V.acceptanceProbability w proof ≤ V.optimumAcceptance :=
  Classical.choose_spec
    (Finite.exists_max fun pair :
      (Fin n → Bool) × (Fin proofLength → Bool) ↦
        V.acceptanceProbability pair.1 pair.2) (w, proof)

omit [NeZero n] in
theorem optimumAcceptance_le_one
    (V : PCPPSystem Bool n proofLength queryCount) :
    V.optimumAcceptance ≤ 1 :=
  V.verifier.acceptanceProbability_le_one _

/-- An empty tested property forces rejection strictly above the PCPP rate at distance one. -/
theorem rejectionProbability_gt_rate_of_property_empty
    (V : PCPPSystem Bool n proofLength queryCount)
    (P : (Fin n → Bool) → Prop) (rate : ℝ)
    (hV : IsPCPP V P rate) (hempty : ∀ w, ¬ P w)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool) :
    rate < V.rejectionProbability w proof := by
  simpa using hV.2.2 1 ⟨by norm_num, by norm_num⟩ w
    (fun w' hw' ↦ (hempty w' hw').elim) proof

end PCPPSystem

namespace BooleanCircuit

variable {n : ℕ}

/-- A Boolean circuit has a satisfying input. -/
def Satisfiable (C : BooleanCircuit n) : Prop :=
  ∃ w, C.acceptedProperty w

/-- A Boolean circuit has no satisfying input. -/
def Unsatisfiable (C : BooleanCircuit n) : Prop :=
  ∀ w, ¬ C.acceptedProperty w

theorem not_satisfiable_iff_unsatisfiable (C : BooleanCircuit n) :
    ¬ C.Satisfiable ↔ C.Unsatisfiable := by
  simp [Satisfiable, Unsatisfiable]

end BooleanCircuit

namespace PCPPDescription

variable {n : ℕ} [NeZero n] {C : BooleanCircuit n}

/-- Exercise 7.19, completeness: a satisfying circuit gives verifier optimum one. -/
theorem optimumAcceptance_eq_one_of_satisfiable
    (D : PCPPDescription n C.acceptedProperty) (hC : C.Satisfiable) :
    D.system.optimumAcceptance = 1 := by
  obtain ⟨w, hw⟩ := hC
  obtain ⟨proof, hproof⟩ := D.isPCPP.2.1 w hw
  apply le_antisymm D.system.optimumAcceptance_le_one
  rw [← hproof]
  exact D.system.acceptanceProbability_le_optimumAcceptance w proof

/-- Exercise 7.19, soundness: an unsatisfiable circuit gives a strict optimum gap equal to the
PCPP rejection rate. -/
theorem optimumAcceptance_lt_one_sub_rate_of_unsatisfiable
    (D : PCPPDescription n C.acceptedProperty) (hC : C.Unsatisfiable) :
    D.system.optimumAcceptance < 1 - D.rejectionRate := by
  have hreject := D.system.rejectionProbability_gt_rate_of_property_empty
    C.acceptedProperty D.rejectionRate D.isPCPP hC
    D.system.optimalInputProof.1 D.system.optimalInputProof.2
  rw [PCPPSystem.rejectionProbability] at hreject
  simpa [PCPPSystem.optimumAcceptance] using sub_lt_sub_left hreject 1

end PCPPDescription

end FABL
