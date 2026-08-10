/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.CSP
public import FABL.Chapter06.LearningAndTesting.DerandomizedBLRProgram

/-!
# Elementary CSP approximation examples

Book items: Remark 7.25 and Example 7.32 (the constant-assignment half-approximation for
Max-E3-Lin).
-/

open Finset
open scoped BigOperators BooleanCube

set_option autoImplicit false

@[expose] public section

namespace FABL

universe u

local instance : DecidableEq maxE3LinTemplate.Predicate := ZMod.decidableEq 2

/-! ## Remark 7.25 -/

/-- The two ordered endpoints of a Max-Cut constraint. -/
def maxCutConstraintScope {V : Type u}
    (c : CSPConstraint maxCutTemplate V) : Fin 2 ↪ V := by
  rcases c with ⟨predicate, scope⟩
  rcases predicate
  exact scope

/-- A Max-Cut constraint cannot be a self-loop because its scope is an embedding. -/
theorem maxCutConstraint_scope_ne {V : Type u}
    (c : CSPConstraint maxCutTemplate V) :
    maxCutConstraintScope c 0 ≠ maxCutConstraintScope c 1 := by
  intro h
  have : (0 : Fin 2) = 1 := (maxCutConstraintScope c).injective h
  omega

/-- Every declared vertex of a Max-Cut instance is incident to some edge. -/
theorem maxCutInstance_exists_incident_constraint {V : Type u}
    (P : CSPInstance maxCutTemplate V) (v : V) :
    ∃ c ∈ P.constraints,
      v = maxCutConstraintScope c 0 ∨ v = maxCutConstraintScope c 1 := by
  obtain ⟨c, hc, i, hi⟩ := P.participates v
  rcases c with ⟨predicate, scope⟩
  rcases predicate
  fin_cases i
  · exact ⟨⟨(), scope⟩, hc, Or.inl hi.symm⟩
  · exact ⟨⟨(), scope⟩, hc, Or.inr hi.symm⟩

/-- The canonical two-vertex Max-Cut edge. -/
def twoVertexMaxCutConstraint : CSPConstraint maxCutTemplate (Fin 2) where
  predicate := ()
  scope := Function.Embedding.refl _

/-- A Max-Cut instance containing two parallel copies of the same edge. -/
def parallelEdgeMaxCutInstance : CSPInstance maxCutTemplate (Fin 2) where
  constraints := {twoVertexMaxCutConstraint, twoVertexMaxCutConstraint}
  constraints_nonempty := by simp
  participates v := by
    refine ⟨twoVertexMaxCutConstraint, by simp, ?_⟩
    exact ⟨v, rfl⟩

theorem parallelEdgeMaxCutInstance_card :
    parallelEdgeMaxCutInstance.constraints.card = 2 := by
  rfl

/-! ## Example 7.32 -/

/-- The constant assignment with label `b`. -/
def e3LinConstantAssignment {V : Type u} (b : 𝔽₂) : V → 𝔽₂ :=
  fun _ ↦ b

/-- A constant Max-E3-Lin assignment satisfies exactly the constraints whose right-hand side is
that constant. -/
theorem satisfiedIndicator_e3LinConstantAssignment {V : Type u}
    (c : CSPConstraint maxE3LinTemplate V) (b : 𝔽₂) :
    c.satisfiedIndicator (e3LinConstantAssignment b) =
      if c.predicate = b then 1 else 0 := by
  classical
  have hthree : b + b + b = b := by
    have htwo : (2 : 𝔽₂) = 0 := CharP.cast_eq_zero 𝔽₂ 2
    calc
      b + b + b = (2 : 𝔽₂) * b + b := by ring
      _ = b := by rw [htwo]; simp
  unfold CSPConstraint.satisfiedIndicator
  change (if decide (b + b + b = (show 𝔽₂ from c.predicate)) then 1 else 0) =
    if c.predicate = b then 1 else 0
  rw [hthree]
  simp only [decide_eq_true_eq]
  by_cases h : c.predicate = b
  · simp [h]
  · have hrev : b ≠ (show 𝔽₂ from c.predicate) := fun hb ↦ h hb.symm
    simp [h, hrev]

/-- For every three-variable linear equation, exactly one of the all-zero and all-one
assignments satisfies it. -/
theorem satisfiedIndicator_zero_add_one_e3Lin {V : Type u}
    (c : CSPConstraint maxE3LinTemplate V) :
    c.satisfiedIndicator (e3LinConstantAssignment 0) +
        c.satisfiedIndicator (e3LinConstantAssignment 1) = 1 := by
  rw [satisfiedIndicator_e3LinConstantAssignment,
    satisfiedIndicator_e3LinConstantAssignment]
  let rhs : 𝔽₂ := c.predicate
  change (if rhs = 0 then 1 else 0) + (if rhs = 1 then 1 else 0) = 1
  obtain ⟨rhsBit, hbit⟩ := boolF₂Equiv.surjective rhs
  rw [← hbit]
  have hfalse : boolF₂Equiv false = 0 := rfl
  have htrue : boolF₂Equiv true = 1 := rfl
  cases rhsBit <;> simp [hfalse, htrue]

private theorem sum_satisfiedIndicators_zero_add_one_e3Lin {V : Type u}
    (constraints : Multiset (CSPConstraint maxE3LinTemplate V)) :
    (constraints.map fun c ↦
        c.satisfiedIndicator (e3LinConstantAssignment 0)).sum +
      (constraints.map fun c ↦
        c.satisfiedIndicator (e3LinConstantAssignment 1)).sum = constraints.card := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons c constraints ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      rw [Nat.add_add_add_comm, satisfiedIndicator_zero_add_one_e3Lin, ih]
      omega

/-- Across an instance, the satisfaction counts of the all-zero and all-one assignments sum to
the number of constraints. -/
theorem satisfiedCount_zero_add_one_e3Lin {V : Type u}
    (P : CSPInstance maxE3LinTemplate V) :
    P.satisfiedCount (e3LinConstantAssignment 0) +
        P.satisfiedCount (e3LinConstantAssignment 1) = P.constraints.card := by
  exact sum_satisfiedIndicators_zero_add_one_e3Lin P.constraints

/-- One of the two constant assignments has value at least one half. -/
theorem exists_constantAssignment_value_ge_half_e3Lin {V : Type u}
    (P : CSPInstance maxE3LinTemplate V) :
    ∃ b : 𝔽₂, 1 / 2 ≤ P.value (e3LinConstantAssignment b) := by
  by_contra h
  push Not at h
  have hzero := h 0
  have hone := h 1
  unfold CSPInstance.value at hzero hone
  have hcard : (0 : ℚ) < P.constraints.card := by
    exact_mod_cast Multiset.card_pos.mpr P.constraints_nonempty
  have hsum :
      ((P.satisfiedCount (e3LinConstantAssignment 0) : ℕ) : ℚ) +
          P.satisfiedCount (e3LinConstantAssignment 1) = P.constraints.card := by
    exact_mod_cast satisfiedCount_zero_add_one_e3Lin P
  have hzero' :
      (P.satisfiedCount (e3LinConstantAssignment 0) : ℚ) <
        (1 / 2 : ℚ) * P.constraints.card :=
    (div_lt_iff₀ hcard).mp hzero
  have hone' :
      (P.satisfiedCount (e3LinConstantAssignment 1) : ℚ) <
        (1 / 2 : ℚ) * P.constraints.card :=
    (div_lt_iff₀ hcard).mp hone
  linarith

/-- Label of the better of the all-zero and all-one assignments. -/
def betterE3LinConstantLabel {V : Type u}
    (P : CSPInstance maxE3LinTemplate V) : 𝔽₂ :=
  if P.value (e3LinConstantAssignment 0) ≤
      P.value (e3LinConstantAssignment 1) then 1 else 0

/-- The constant assignment selected by comparing the two objective values. -/
def betterE3LinConstantAssignment {V : Type u}
    (P : CSPInstance maxE3LinTemplate V) : V → 𝔽₂ :=
  e3LinConstantAssignment (betterE3LinConstantLabel P)

/-- The explicit better-constant assignment attains value at least one half. -/
theorem betterE3LinConstantAssignment_value_ge_half {V : Type u}
    (P : CSPInstance maxE3LinTemplate V) :
    1 / 2 ≤ P.value (betterE3LinConstantAssignment P) := by
  obtain ⟨b, hb⟩ := exists_constantAssignment_value_ge_half_e3Lin P
  obtain ⟨bit, hbit⟩ := boolF₂Equiv.surjective b
  have hfalse : boolF₂Equiv false = 0 := rfl
  have htrue : boolF₂Equiv true = 1 := rfl
  by_cases hbetter : P.value (e3LinConstantAssignment 0) ≤
      P.value (e3LinConstantAssignment 1)
  · change 1 / 2 ≤ P.value (e3LinConstantAssignment
        (if P.value (e3LinConstantAssignment 0) ≤
          P.value (e3LinConstantAssignment 1) then 1 else 0))
    rw [if_pos hbetter]
    rcases bit with _ | _
    · rw [← hbit, hfalse] at hb
      exact hb.trans hbetter
    · simpa [← hbit, htrue] using hb
  · change 1 / 2 ≤ P.value (e3LinConstantAssignment
        (if P.value (e3LinConstantAssignment 0) ≤
          P.value (e3LinConstantAssignment 1) then 1 else 0))
    rw [if_neg hbetter]
    rcases bit with _ | _
    · simpa [← hbit, hfalse] using hb
    · rw [← hbit, htrue] at hb
      exact hb.trans (le_of_not_ge hbetter)

/-- Example 7.32: every Max-E3-Lin instance has optimum at least one half, witnessed by an
all-zero or all-one assignment. -/
theorem half_le_optimum_maxE3Lin {V : Type u} [Finite V]
    (P : CSPInstance maxE3LinTemplate V) :
    1 / 2 ≤ P.optimum := by
  exact (betterE3LinConstantAssignment_value_ge_half P).trans
    (P.value_le_optimum (betterE3LinConstantAssignment P))

end FABL
