/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter06.LearningAndTesting.MatrixExponentSolver
import FABL.Chapter07.CSPExamples

/-!
# Gaussian elimination for bounded-arity linear CSPs

Book item: the Max-`r`-Lin Gaussian-elimination clause of Example 7.32.

Constraints are transported to the executable `F₂LinearEquation` representation already used in
Chapter 6.  The established forward-elimination and back-substitution correctness theorem then
produces a satisfying assignment whenever one exists; its existing operation counter supplies the
polynomial finite-work bound.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

namespace FABL

universe u

/-- A positive arity at most `r`, together with the right-hand side of a binary linear equation. -/
structure MaxLinearPredicate (r : ℕ) where
  /-- Arity, represented as a natural strictly below `r + 1`. -/
  arityIndex : Fin (r + 1)
  /-- Linear constraints contain at least one variable. -/
  arity_pos : 0 < arityIndex
  /-- Right-hand side of the equation. -/
  rhs : 𝔽₂
deriving Fintype

/-- The finite family of all positive-arity binary linear equations using at most `r` distinct
variables. -/
def maxLinearTemplate (r : ℕ) : CSPTemplate 𝔽₂ where
  Predicate := MaxLinearPredicate r
  arity predicate := predicate.arityIndex
  eval predicate values := decide (∑ i, values i = predicate.rhs)

namespace CSPConstraint

variable {r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Global linear equation obtained from a scoped Max-`r`-Lin constraint. -/
def toF₂LinearEquation (constraint : CSPConstraint (maxLinearTemplate r) V) :
    F₂LinearEquation V where
  coefficient variableName :=
    if variableName ∈ Finset.univ.image constraint.scope then 1 else 0
  constant := constraint.predicate.rhs

/-- The global equation evaluates to the sum of the assignment on the constraint scope. -/
theorem eval_toF₂LinearEquation
    (constraint : CSPConstraint (maxLinearTemplate r) V)
    (assignment : V → 𝔽₂) :
    constraint.toF₂LinearEquation.eval assignment =
      ∑ i, assignment (constraint.scope i) := by
  classical
  unfold F₂LinearEquation.eval toF₂LinearEquation
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.filter (fun variableName : V =>
        variableName ∈ Finset.univ.image constraint.scope) =
        Finset.univ.image constraint.scope := by
    ext variableName
    simp
  rw [hfilter, Finset.sum_image]
  exact constraint.scope.injective.injOn

/-- Satisfaction of the transported equation is exactly satisfaction of the original CSP
constraint. -/
theorem isSatisfied_toF₂LinearEquation_iff
    (constraint : CSPConstraint (maxLinearTemplate r) V)
    (assignment : V → 𝔽₂) :
    constraint.toF₂LinearEquation.IsSatisfied assignment ↔
      constraint.Satisfied assignment := by
  rw [F₂LinearEquation.IsSatisfied, eval_toF₂LinearEquation]
  change (∑ i, assignment (constraint.scope i)) = constraint.predicate.rhs ↔
    decide ((∑ i, assignment (constraint.scope i)) = constraint.predicate.rhs) = true
  simp

end CSPConstraint

namespace CSPInstance

variable {r : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Row list supplied to Chapter 6's executable Gaussian solver. -/
noncomputable def linearRows (problem : CSPInstance (maxLinearTemplate r) V) :
    List (F₂LinearEquation V) :=
  problem.constraints.toList.map CSPConstraint.toF₂LinearEquation

/-- Simultaneous satisfaction of the transported rows is exactly full satisfaction of the CSP
instance. -/
theorem satisfiesRows_linearRows_iff
    (problem : CSPInstance (maxLinearTemplate r) V)
    (assignment : V → 𝔽₂) :
    F₂SatisfiesRows problem.linearRows assignment ↔
      problem.FullySatisfied assignment := by
  constructor
  · intro h constraint hconstraint
    apply (CSPConstraint.isSatisfied_toF₂LinearEquation_iff constraint assignment).1
    apply h constraint.toF₂LinearEquation
    exact List.mem_map.mpr
      ⟨constraint, Multiset.mem_toList.mpr hconstraint, rfl⟩
  · intro h equation hequation
    obtain ⟨constraint, hconstraint, rfl⟩ := List.mem_map.mp hequation
    apply (CSPConstraint.isSatisfied_toF₂LinearEquation_iff constraint assignment).2
    exact h constraint (Multiset.mem_toList.mp hconstraint)

/-- Assignment returned by the established Chapter 6 Gaussian solver. -/
noncomputable def gaussianAssignment [Encodable V]
    (problem : CSPInstance (maxLinearTemplate r) V) : V → 𝔽₂ :=
  solveF₂Rows problem.linearRows

/-- Gaussian elimination fully satisfies every satisfiable Max-`r`-Lin instance. -/
theorem gaussianAssignment_fullySatisfied_of_satisfiable [Encodable V]
    (problem : CSPInstance (maxLinearTemplate r) V)
    (hproblem : problem.Satisfiable) :
    problem.FullySatisfied problem.gaussianAssignment := by
  rw [← problem.satisfiesRows_linearRows_iff]
  apply solveF₂Rows_satisfies_of_exists
  obtain ⟨assignment, hassignment⟩ :=
    problem.satisfiable_iff_exists_fullySatisfied.mp hproblem
  exact ⟨assignment,
    (problem.satisfiesRows_linearRows_iff assignment).2 hassignment⟩

/-- Example 7.32: Gaussian elimination is a `(1,1)` Max-`r`-Lin approximation in the exact
finite semantic sense. -/
theorem gaussianAssignment_value_eq_one_of_satisfiable [Encodable V]
    (problem : CSPInstance (maxLinearTemplate r) V)
    (hproblem : problem.Satisfiable) :
    problem.value problem.gaussianAssignment = 1 :=
  (problem.value_eq_one_iff_fullySatisfied problem.gaussianAssignment).2
    (problem.gaussianAssignment_fullySatisfied_of_satisfiable hproblem)

/-- Charged work for dense row construction followed by the same forward elimination and back
substitution executed by the canonical Chapter 6 solver backend. -/
noncomputable def gaussianEliminationWork [Encodable V]
    (problem : CSPInstance (maxLinearTemplate r) V) : ℕ :=
  problem.constraints.card * (Fintype.card V + 1) +
    cubicF₂LinearSolverBackend.work problem.linearRows

/-- Dense row construction, forward elimination, and back substitution obey the displayed
cubic charged-work bound. -/
theorem gaussianEliminationWork_le [Encodable V]
    (problem : CSPInstance (maxLinearTemplate r) V) :
    problem.gaussianEliminationWork ≤
      problem.constraints.card * (Fintype.card V + 1) +
        Fintype.card V * problem.constraints.card * (Fintype.card V + 2) +
          Fintype.card V * (Fintype.card V + 1) := by
  have hsolver := cubicF₂LinearSolverBackend_work_le problem.linearRows
  have hsolver' : cubicF₂LinearSolverBackend.work problem.linearRows ≤
      Fintype.card V * problem.constraints.card * (Fintype.card V + 2) +
        Fintype.card V * (Fintype.card V + 1) := by
    simpa [linearRows] using hsolver
  unfold gaussianEliminationWork
  calc
    problem.constraints.card * (Fintype.card V + 1) +
        cubicF₂LinearSolverBackend.work problem.linearRows ≤
      problem.constraints.card * (Fintype.card V + 1) +
        (Fintype.card V * problem.constraints.card * (Fintype.card V + 2) +
          Fintype.card V * (Fintype.card V + 1)) :=
      Nat.add_le_add_left hsolver' _
    _ = _ := by omega

end CSPInstance

end FABL
