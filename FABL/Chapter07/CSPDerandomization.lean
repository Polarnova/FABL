/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter07.CSPAlgorithms
import FABL.Chapter07.LinearCSPAlgorithms

/-!
# Uniform Max-linear assignments and efficient conditional expectations

Book items: Exercises 7.20(b) and 7.21.

This module extends the exact-three-variable calculation to every positive-arity binary linear
constraint and isolates the algorithmic boundary of conditional-expectation derandomization.  The
semantic construction, correctness theorem, and finite work budget are pure.  A caller-supplied
encoded family connects that construction to CSLib only when it supplies a polynomial-time map
whose output is certified on canonical encodings.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

namespace FABL

universe u v

/-! ## Exercise 7.20(b): positive-arity Max-linear constraints -/

private theorem expect_f₂_add_eq (offset rhs : 𝔽₂) :
    (𝔼 head : 𝔽₂, if head + offset = rhs then (1 : ℚ) else 0) = 1 / 2 := by
  have heq : ∀ head : 𝔽₂, head + offset = rhs ↔ head = rhs - offset := by
    intro head
    constructor
    · intro h
      calc
        head = (head + offset) - offset := (add_sub_cancel_right head offset).symm
        _ = rhs - offset := congrArg (· - offset) h
    · intro h
      rw [h, sub_add_cancel]
  simp_rw [heq]
  simp

/-- Every positive-arity binary linear equation is satisfied by exactly one half of its input
tuples under the uniform distribution. -/
theorem expect_maxLinearPredicate {r : ℕ} (predicate : MaxLinearPredicate r) :
    (𝔼 values : Fin predicate.arityIndex → 𝔽₂,
      if (maxLinearTemplate r).eval predicate values then (1 : ℚ) else 0) = 1 / 2 := by
  rcases predicate with ⟨⟨arity, harityBound⟩, harityPos, rhs⟩
  cases arity with
  | zero => simp at harityPos
  | succ k =>
      calc
        _ = 𝔼 pair : 𝔽₂ × (Fin k → 𝔽₂),
            if pair.1 + ∑ i, pair.2 i = rhs then (1 : ℚ) else 0 := by
          apply Fintype.expect_equiv
            (Fin.consEquiv (fun _ : Fin (k + 1) ↦ 𝔽₂)).symm
          intro values
          simp [maxLinearTemplate, Fin.sum_univ_succ]
          rfl
        _ = 𝔼 head : 𝔽₂, 𝔼 tail : Fin k → 𝔽₂,
            if head + ∑ i, tail i = rhs then (1 : ℚ) else 0 := by
          rw [← Finset.univ_product_univ, Finset.expect_product]
        _ = 𝔼 tail : Fin k → 𝔽₂, 𝔼 head : 𝔽₂,
            if head + ∑ i, tail i = rhs then (1 : ℚ) else 0 := by
          exact Finset.expect_comm Finset.univ Finset.univ _
        _ = 𝔼 _tail : Fin k → 𝔽₂, (1 / 2 : ℚ) := by
          apply Finset.expect_congr rfl
          intro tail _
          exact expect_f₂_add_eq (∑ i, tail i) rhs
        _ = 1 / 2 := Fintype.expect_const _

/-- Split a global assignment into a Max-linear constraint's scoped coordinates and all
remaining coordinates. -/
private noncomputable def maxLinearScopeSplitEquiv
    {r : ℕ} {V : Type u} [Fintype V]
    (constraint : CSPConstraint (maxLinearTemplate r) V) :
    (V → 𝔽₂) ≃
      (Fin constraint.predicate.arityIndex → 𝔽₂) ×
        ({variableName : V // variableName ∉ Set.range constraint.scope} → 𝔽₂) := by
  classical
  exact
    (Equiv.piEquivPiSubtypeProd
      (fun variableName ↦ variableName ∈ Set.range constraint.scope)
      (fun _ ↦ 𝔽₂)).trans
      (Equiv.prodCongr
        (Equiv.arrowCongr constraint.scope.toEquivRange.symm (Equiv.refl 𝔽₂))
        (Equiv.refl _))

private theorem maxLinearScopeSplitEquiv_fst_apply
    {r : ℕ} {V : Type u} [Fintype V]
    (constraint : CSPConstraint (maxLinearTemplate r) V)
    (assignment : V → 𝔽₂) (i : Fin constraint.predicate.arityIndex) :
    (maxLinearScopeSplitEquiv constraint assignment).1 i =
      assignment (constraint.scope i) := by
  classical
  simp only [maxLinearScopeSplitEquiv, Equiv.trans_apply,
    Equiv.piEquivPiSubtypeProd_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.arrowCongr_apply, Function.comp_apply]
  change assignment ↑(constraint.scope.toEquivRange.symm.symm i) =
    assignment (constraint.scope i)
  rw [Equiv.symm_symm, Function.Embedding.toEquivRange_apply]

/-- A uniformly random global assignment satisfies every fixed positive-arity Max-`r`-Lin
constraint with probability one half. -/
theorem expect_satisfiedIndicator_maxLinear
    {r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (constraint : CSPConstraint (maxLinearTemplate r) V) :
    (𝔼 assignment : V → 𝔽₂,
      (constraint.satisfiedIndicator assignment : ℚ)) = 1 / 2 := by
  classical
  let R := {variableName : V // variableName ∉ Set.range constraint.scope}
  calc
    _ = 𝔼 pair :
          (Fin constraint.predicate.arityIndex → 𝔽₂) × (R → 𝔽₂),
        if (maxLinearTemplate r).eval constraint.predicate pair.1
          then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (maxLinearScopeSplitEquiv constraint)
      intro assignment
      have hscope : (maxLinearScopeSplitEquiv constraint assignment).1 =
          fun i ↦ assignment (constraint.scope i) := by
        funext i
        exact maxLinearScopeSplitEquiv_fst_apply constraint assignment i
      rw [hscope]
      simp [CSPConstraint.satisfiedIndicator, Function.comp_def]
    _ = 𝔼 values : Fin constraint.predicate.arityIndex → 𝔽₂,
        𝔼 _rest : R → 𝔽₂,
          if (maxLinearTemplate r).eval constraint.predicate values
            then (1 : ℚ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 values : Fin constraint.predicate.arityIndex → 𝔽₂,
          if (maxLinearTemplate r).eval constraint.predicate values
            then (1 : ℚ) else 0 := by simp
    _ = 1 / 2 := expect_maxLinearPredicate constraint.predicate

private theorem expect_satisfiedIndicators_maxLinear
    {r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (constraints : Multiset (CSPConstraint (maxLinearTemplate r) V)) :
    (𝔼 assignment : V → 𝔽₂,
      (((constraints.map fun constraint ↦
        constraint.satisfiedIndicator assignment).sum : ℕ) : ℚ)) =
      (constraints.card : ℚ) * (1 / 2) := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons constraint constraints ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
        Multiset.card_cons, Nat.cast_one]
      rw [Finset.expect_add_distrib, expect_satisfiedIndicator_maxLinear, ih]
      ring

/-- Exercise 7.20(b), general form: every positive-arity Max-`r`-Lin instance has uniform
expected value exactly one half.  Taking `r = 3` is the book's Max-3-Lin assertion. -/
theorem expect_value_maxLinear
    {r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (problem : CSPInstance (maxLinearTemplate r) V) :
    (𝔼 assignment : V → 𝔽₂, problem.value assignment) = 1 / 2 := by
  simp only [CSPInstance.value, CSPInstance.satisfiedCount]
  rw [← Finset.expect_div, expect_satisfiedIndicators_maxLinear]
  have hcard : (problem.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast
      (fun h ↦ problem.constraints_nonempty (Multiset.card_eq_zero.mp h) :
        problem.constraints.card ≠ 0)
  field_simp [hcard]

/-- The PMF semantics of the coordinatewise uniform randomized assignment has Max-`r`-Lin value
exactly one half. -/
theorem uniformRandomizedAssignment_expectedValue_maxLinear
    {r : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    (problem : CSPInstance (maxLinearTemplate r) V) :
    pmfExpectation (uniformRandomizedAssignment V 𝔽₂).sampleLaw
      (fun assignment ↦ (problem.value assignment : ℝ)) = 1 / 2 := by
  rw [uniformRandomizedAssignment_sampleLaw,
    pmfExpectation_uniformPMF_eq_expect]
  have h := congrArg (algebraMap ℚ ℝ) (expect_value_maxLinear problem)
  rw [map_expect] at h
  norm_num at h
  exact h

/-- Exercise 7.20(b): every Max-`r`-Lin instance, hence every Max-3-Lin instance, has optimum at
least one half. -/
theorem half_le_optimum_maxLinear
    {r : ℕ} {V : Type u} [Finite V]
    (problem : CSPInstance (maxLinearTemplate r) V) :
    1 / 2 ≤ problem.optimum := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  rw [← expect_value_maxLinear problem, Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card (V → 𝔽₂))).2
  calc
    ∑ assignment : V → 𝔽₂, problem.value assignment ≤
        ∑ _assignment : V → 𝔽₂, problem.optimum := by
      exact Finset.sum_le_sum fun assignment _ ↦ problem.value_le_optimum assignment
    _ = problem.optimum * Fintype.card (V → 𝔽₂) := by
      simp [mul_comm]

/-! ## Exercise 7.21: the pure derandomization pipeline -/

private theorem bind_replace_independentProductPMF
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (law : V → PMF D) (variableName : V) :
    (law variableName).bind (fun label ↦
      independentProductPMF (Function.update law variableName (PMF.pure label))) =
      independentProductPMF law := by
  classical
  apply PMF.ext
  intro assignment
  rw [PMF.bind_apply]
  simp only [tsum_fintype, independentProductPMF_apply]
  rw [Finset.sum_eq_single (assignment variableName)]
  · rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (Finset.mem_univ variableName)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem
        (Finset.mem_univ variableName)]
    simp only [Function.update_apply, if_true, PMF.pure_apply_self, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro coordinate hcoordinate
    have hne : coordinate ≠ variableName := by
      simpa using (Finset.mem_sdiff.mp hcoordinate).2
    simp [hne]
  · intro label _ hlabel
    have hpure : PMF.pure label (assignment variableName) = 0 := by
      simp [Ne.symm hlabel]
    have hfactor :
        (Function.update law variableName (PMF.pure label)) variableName
          (assignment variableName) = 0 := by
      simpa using hpure
    rw [Finset.prod_eq_zero (Finset.mem_univ variableName) hfactor, mul_zero]
  · simp

private theorem pmfExpectation_replace_independentProductPMF
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]
    (law : V → PMF D) (variableName : V) (payoff : (V → D) → ℝ) :
    pmfExpectation (law variableName) (fun label ↦
        pmfExpectation
          (independentProductPMF
            (Function.update law variableName (PMF.pure label))) payoff) =
      pmfExpectation (independentProductPMF law) payoff := by
  rw [← pmfExpectation_bind, bind_replace_independentProductPMF]

private theorem independentProductPMF_pure
    {V D : Type*} [Fintype V] [Fintype D] (assignment : V → D) :
    independentProductPMF (fun variableName ↦
      PMF.pure (assignment variableName)) = PMF.pure assignment := by
  classical
  apply PMF.ext
  intro values
  rw [independentProductPMF_apply]
  by_cases hvalues : values = assignment
  · subst values
    simp
  · have hcoordinate : ∃ variableName,
        values variableName ≠ assignment variableName := by
      simpa only [not_forall] using (mt funext hvalues)
    obtain ⟨variableName, hvariableName⟩ := hcoordinate
    have hfactor :
        PMF.pure (assignment variableName) (values variableName) = 0 := by
      simp [hvariableName]
    rw [Finset.prod_eq_zero (Finset.mem_univ variableName) hfactor]
    simp [hvalues]

/-- Replace one marginal by a deterministic label. -/
noncomputable def replaceMarginal {V D : Type*} [DecidableEq V]
    (law : V → PMF D) (variableName : V) (label : D) : V → PMF D :=
  Function.update law variableName (PMF.pure label)

namespace CSPTemplate

/-- Every predicate arity is bounded by the maximum arity of its finite template. -/
theorem arity_le_maxArity {D : Type u} (template : CSPTemplate D)
    (predicate : template.Predicate) :
    template.arity predicate ≤ template.maxArity := by
  classical
  exact Finset.le_sup (f := template.arity) (Finset.mem_univ predicate)

end CSPTemplate

namespace CSPConstraint

variable {D : Type u} [Fintype D] {template : CSPTemplate D}
  {V : Type v}

/-- Local table entries plus their aggregation, charged when evaluating one constraint. -/
def localTableWork (constraint : CSPConstraint template V) : ℕ :=
  Fintype.card D ^ template.arity constraint.predicate + 1

/-- Expected indicator of one constraint, computed solely from the marginal tables on its
scope. -/
noncomputable def localExpectedIndicator
    (constraint : CSPConstraint template V) (law : V → PMF D) : ℝ :=
  pmfExpectation
    (independentProductPMF fun position ↦ law (constraint.scope position))
    (fun values ↦ if template.eval constraint.predicate values then 1 else 0)

/-- Replacing a variable outside a constraint's scope leaves its local table unchanged. -/
theorem localExpectedIndicator_replace_of_not_mem
    [DecidableEq V]
    (constraint : CSPConstraint template V) (law : V → PMF D)
    (variableName : V) (label : D)
    (hvariable : variableName ∉ Set.range constraint.scope) :
    constraint.localExpectedIndicator
        (replaceMarginal law variableName label) =
      constraint.localExpectedIndicator law := by
  unfold localExpectedIndicator replaceMarginal
  congr 2
  funext position
  have hne : constraint.scope position ≠ variableName := by
    intro h
    exact hvariable ⟨position, h⟩
  simp [hne]

/-- For a variable occurring in the scope, averaging the local table after deterministically
fixing that variable recovers the original local expectation. -/
theorem average_localExpectedIndicator_replace
    [DecidableEq V]
    (constraint : CSPConstraint template V) (law : V → PMF D)
    (variableName : V) (hvariable : variableName ∈ Set.range constraint.scope) :
    pmfExpectation (law variableName) (fun label ↦
        constraint.localExpectedIndicator
          (replaceMarginal law variableName label)) =
      constraint.localExpectedIndicator law := by
  classical
  let position : Fin (template.arity constraint.predicate) :=
    constraint.scope.toEquivRange.symm ⟨variableName, hvariable⟩
  have hscope : constraint.scope position = variableName := by
    exact congrArg Subtype.val
      (constraint.scope.toEquivRange.apply_symm_apply ⟨variableName, hvariable⟩)
  let scopedLaw : Fin (template.arity constraint.predicate) → PMF D :=
    fun index ↦ law (constraint.scope index)
  have hreplace (label : D) :
      (fun index ↦
          replaceMarginal law variableName label (constraint.scope index)) =
        Function.update scopedLaw position (PMF.pure label) := by
    funext index
    by_cases hindex : index = position
    · subst index
      simp [replaceMarginal, scopedLaw, hscope]
    · have hne : constraint.scope index ≠ variableName := by
        intro h
        apply hindex
        exact constraint.scope.injective (h.trans hscope.symm)
      simp [replaceMarginal, scopedLaw, hindex, hne]
  let payoff :
      (Fin (template.arity constraint.predicate) → D) → ℝ :=
    fun values ↦ if template.eval constraint.predicate values then 1 else 0
  calc
    pmfExpectation (law variableName) (fun label ↦
        constraint.localExpectedIndicator
          (replaceMarginal law variableName label)) =
        pmfExpectation (scopedLaw position) (fun label ↦
          pmfExpectation
            (independentProductPMF
              (Function.update scopedLaw position (PMF.pure label))) payoff) := by
      rw [show scopedLaw position = law variableName by simp [scopedLaw, hscope]]
      apply congrArg (pmfExpectation (law variableName))
      funext label
      simp only [localExpectedIndicator, payoff]
      rw [hreplace]
    _ = pmfExpectation (independentProductPMF scopedLaw) payoff :=
      pmfExpectation_replace_independentProductPMF scopedLaw position payoff
    _ = constraint.localExpectedIndicator law := rfl

/-- Under deterministic marginals, a local expectation is the ordinary satisfaction
indicator. -/
theorem localExpectedIndicator_pure
    (constraint : CSPConstraint template V) (assignment : V → D) :
    constraint.localExpectedIndicator (fun variableName ↦
        PMF.pure (assignment variableName)) =
      (constraint.satisfiedIndicator assignment : ℝ) := by
  classical
  unfold localExpectedIndicator CSPConstraint.satisfiedIndicator
  rw [independentProductPMF_pure]
  rw [pmfExpectation_pure]
  simp [Function.comp_def]

end CSPConstraint

namespace CSPInstance

variable {D : Type u} {template : CSPTemplate D} {V : Type v}

/-- Unnormalized randomized satisfaction count, evaluated as a sum of scope-local tables. -/
noncomputable def localExpectedCount
    [Fintype D]
    (problem : CSPInstance template V) (law : V → PMF D) : ℝ :=
  (problem.constraints.map fun constraint ↦
    constraint.localExpectedIndicator law).sum

/-- Randomized CSP value in the book's constraint-local semantics. -/
noncomputable def localExpectedValue
    [Fintype D]
    (problem : CSPInstance template V) (law : V → PMF D) : ℝ :=
  problem.localExpectedCount law / problem.constraints.card

/-- A deterministic family of marginals has exactly the ordinary CSP value. -/
theorem localExpectedValue_pure
    [Fintype D]
    (problem : CSPInstance template V) (assignment : V → D) :
    problem.localExpectedValue
        (fun variableName ↦ PMF.pure (assignment variableName)) =
      (problem.value assignment : ℝ) := by
  unfold localExpectedValue localExpectedCount CSPInstance.value
    CSPInstance.satisfiedCount
  have hcount :
      ((problem.constraints.map fun constraint ↦
          constraint.localExpectedIndicator
            (fun variableName ↦ PMF.pure (assignment variableName))).sum : ℝ) =
        ((problem.constraints.map fun constraint ↦
          constraint.satisfiedIndicator assignment).sum : ℕ) := by
    induction problem.constraints using Multiset.induction_on with
    | empty => simp
    | @cons constraint constraints ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [constraint.localExpectedIndicator_pure]
        norm_num at ih ⊢
        exact_mod_cast ih
  rw [hcount]
  norm_num

/-- Constraints whose scopes contain a given variable. -/
def affectedConstraints [DecidableEq V]
    (problem : CSPInstance template V) (variableName : V) :
    Multiset (CSPConstraint template V) :=
  problem.constraints.filter fun constraint ↦
    variableName ∈ Set.range constraint.scope

/-- Constraints whose scopes do not contain a given variable. -/
def unaffectedConstraints [DecidableEq V]
    (problem : CSPInstance template V) (variableName : V) :
    Multiset (CSPConstraint template V) :=
  problem.constraints.filter fun constraint ↦
    variableName ∉ Set.range constraint.scope

/-- The affected and unaffected multisets form an exact partition of the instance. -/
theorem affectedConstraints_add_unaffectedConstraints
    [DecidableEq V]
    (problem : CSPInstance template V) (variableName : V) :
    problem.affectedConstraints variableName +
      problem.unaffectedConstraints variableName = problem.constraints := by
  simpa [affectedConstraints, unaffectedConstraints] using
    (Multiset.filter_add_not
      (p := fun constraint : CSPConstraint template V ↦
        variableName ∈ Set.range constraint.scope) problem.constraints)

/-- Candidate conditional count computed only from constraints containing the variable being
fixed. -/
noncomputable def affectedConditionalCount
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) (label : D) : ℝ :=
  (problem.affectedConstraints variableName).map
      (fun constraint ↦ constraint.localExpectedIndicator
        (replaceMarginal law variableName label)) |>.sum

/-- Averaging the affected-only candidate counts recovers the current affected count. -/
theorem average_affectedConditionalCount
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) :
    pmfExpectation (law variableName)
        (problem.affectedConditionalCount law variableName) =
      ((problem.affectedConstraints variableName).map
        (fun constraint ↦ constraint.localExpectedIndicator law)).sum := by
  classical
  let constraints := problem.affectedConstraints variableName
  have huses : ∀ constraint ∈ constraints,
      variableName ∈ Set.range constraint.scope := by
    intro constraint hconstraint
    exact (Multiset.mem_filter.mp hconstraint).2
  change pmfExpectation (law variableName) (fun label ↦
      (constraints.map fun constraint ↦ constraint.localExpectedIndicator
        (replaceMarginal law variableName label)).sum) =
    (constraints.map fun constraint ↦ constraint.localExpectedIndicator law).sum
  revert huses
  induction constraints using Multiset.induction_on with
  | empty => intro _; simp [pmfExpectation_const]
  | @cons constraint constraints ih =>
      intro huses
      have hconstraint := huses constraint (by simp)
      have hremaining : ∀ remaining ∈ constraints,
          variableName ∈ Set.range remaining.scope := by
        intro remaining hremaining
        exact huses remaining (by simp [hremaining])
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [pmfExpectation_add,
        constraint.average_localExpectedIndicator_replace law variableName
          hconstraint,
        ih hremaining]

/-- Averaging one deterministic replacement recovers the complete local expected count. -/
theorem average_localExpectedCount_replace
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) :
    pmfExpectation (law variableName) (fun label ↦
        problem.localExpectedCount
          (replaceMarginal law variableName label)) =
      problem.localExpectedCount law := by
  classical
  let unaffected : ℝ :=
    ((problem.unaffectedConstraints variableName).map fun constraint ↦
      constraint.localExpectedIndicator law).sum
  have hunaffected (label : D) :
      ((problem.unaffectedConstraints variableName).map fun constraint ↦
          constraint.localExpectedIndicator
            (replaceMarginal law variableName label)).sum = unaffected := by
    unfold unaffected
    congr 1
    apply Multiset.map_congr rfl
    intro constraint hconstraint
    exact constraint.localExpectedIndicator_replace_of_not_mem law variableName label
      (Multiset.mem_filter.mp hconstraint).2
  have hcount (label : D) :
      problem.localExpectedCount (replaceMarginal law variableName label) =
        problem.affectedConditionalCount law variableName label + unaffected := by
    unfold localExpectedCount affectedConditionalCount
    rw [← problem.affectedConstraints_add_unaffectedConstraints variableName]
    simp only [Multiset.map_add, Multiset.sum_add]
    rw [hunaffected]
  calc
    pmfExpectation (law variableName) (fun label ↦
        problem.localExpectedCount
          (replaceMarginal law variableName label)) =
        pmfExpectation (law variableName) (fun label ↦
          problem.affectedConditionalCount law variableName label + unaffected) := by
      apply congrArg (pmfExpectation (law variableName))
      funext label
      exact hcount label
    _ = pmfExpectation (law variableName)
          (problem.affectedConditionalCount law variableName) +
        pmfExpectation (law variableName) (fun _ ↦ unaffected) :=
      pmfExpectation_add _ _ _
    _ = ((problem.affectedConstraints variableName).map fun constraint ↦
          constraint.localExpectedIndicator law).sum + unaffected := by
      rw [problem.average_affectedConditionalCount law variableName,
        pmfExpectation_const]
    _ = problem.localExpectedCount law := by
      unfold localExpectedCount unaffected
      rw [← problem.affectedConstraints_add_unaffectedConstraints variableName]
      simp

/-- Averaging one deterministic replacement recovers the complete local expected value. -/
theorem average_localExpectedValue_replace
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) :
    pmfExpectation (law variableName) (fun label ↦
        problem.localExpectedValue
          (replaceMarginal law variableName label)) =
      problem.localExpectedValue law := by
  unfold localExpectedValue
  simp_rw [div_eq_mul_inv]
  rw [pmfExpectation_mul_const,
    problem.average_localExpectedCount_replace law variableName]

private theorem pmfExpectation_value_eq_localExpectedValue_of_pure_off
    [Fintype D] [Fintype V] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableNames : List V)
    (hpure : ∀ variableName, variableName ∉ variableNames →
      ∃ label, law variableName = PMF.pure label) :
    pmfExpectation (independentProductPMF law)
        (fun assignment ↦ (problem.value assignment : ℝ)) =
      problem.localExpectedValue law := by
  induction variableNames generalizing law with
  | nil =>
      have hall : ∀ variableName, ∃ label,
          law variableName = PMF.pure label := by
        intro variableName
        exact hpure variableName (by simp)
      choose assignment hlaw using hall
      have hlawFunction : law = fun variableName ↦
          PMF.pure (assignment variableName) := by
        funext variableName
        exact hlaw variableName
      rw [hlawFunction, independentProductPMF_pure, pmfExpectation_pure,
        problem.localExpectedValue_pure]
  | cons variableName remaining ih =>
      rw [← pmfExpectation_replace_independentProductPMF law variableName
          (fun assignment ↦ (problem.value assignment : ℝ)),
        ← problem.average_localExpectedValue_replace law variableName]
      apply congrArg (pmfExpectation (law variableName))
      funext label
      apply ih (replaceMarginal law variableName label)
      intro coordinate hcoordinate
      by_cases hsame : coordinate = variableName
      · subst coordinate
        exact ⟨label, by simp [replaceMarginal]⟩
      · obtain ⟨existing, hexisting⟩ := hpure coordinate (by
          simp [hsame, hcoordinate])
        exact ⟨existing, by simpa [replaceMarginal, hsame] using hexisting⟩

/-- The constraint-local expectation is exactly the canonical independent-assignment expected
payoff. -/
theorem expectedPayoff_eq_localExpectedValue
    [Fintype D] [Fintype V] [DecidableEq V]
    (problem : CSPInstance template V)
    (assignment : FiniteRandomizedAssignment V D) :
    assignment.expectedPayoff (fun values ↦ (problem.value values : ℝ)) =
      problem.localExpectedValue assignment.law := by
  change pmfExpectation (independentProductPMF assignment.law)
      (fun values ↦ (problem.value values : ℝ)) = _
  exact problem.pmfExpectation_value_eq_localExpectedValue_of_pure_off
    assignment.law Finset.univ.toList (by simp)

/-- The best affected-only label. -/
noncomputable def bestLocalLabel [Nonempty D]
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) : D :=
  finiteMaximizer (problem.affectedConditionalCount law variableName)

private theorem pmfExpectation_le_bestLocalLabel [Nonempty D]
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) :
    pmfExpectation (law variableName)
        (problem.affectedConditionalCount law variableName) ≤
      problem.affectedConditionalCount law variableName
        (problem.bestLocalLabel law variableName) := by
  calc
    pmfExpectation (law variableName)
        (problem.affectedConditionalCount law variableName) ≤
        pmfExpectation (law variableName) (fun _ ↦
          problem.affectedConditionalCount law variableName
            (problem.bestLocalLabel law variableName)) :=
      pmfExpectation_mono _ fun label ↦
        le_finiteMaximizer
          (problem.affectedConditionalCount law variableName) label
    _ = _ := pmfExpectation_const _ _

/-- Fixing the best affected-only label never decreases the complete local expected value. -/
theorem localExpectedValue_le_replace_bestLocalLabel [Nonempty D]
    [Fintype D] [DecidableEq V]
    (problem : CSPInstance template V) (law : V → PMF D)
    (variableName : V) :
    problem.localExpectedValue law ≤
      problem.localExpectedValue
        (replaceMarginal law variableName
          (problem.bestLocalLabel law variableName)) := by
  classical
  have hbest :
      ((problem.affectedConstraints variableName).map fun constraint ↦
        constraint.localExpectedIndicator law).sum ≤
        ((problem.affectedConstraints variableName).map fun constraint ↦
          constraint.localExpectedIndicator
            (replaceMarginal law variableName
              (problem.bestLocalLabel law variableName))).sum := by
    rw [← problem.average_affectedConditionalCount law variableName]
    exact problem.pmfExpectation_le_bestLocalLabel law variableName
  have hunaffected :
      ((problem.unaffectedConstraints variableName).map fun constraint ↦
          constraint.localExpectedIndicator
            (replaceMarginal law variableName
              (problem.bestLocalLabel law variableName))).sum =
        ((problem.unaffectedConstraints variableName).map fun constraint ↦
          constraint.localExpectedIndicator law).sum := by
    congr 1
    apply Multiset.map_congr rfl
    intro constraint hconstraint
    exact constraint.localExpectedIndicator_replace_of_not_mem law variableName _
      (Multiset.mem_filter.mp hconstraint).2
  have hpartition := problem.affectedConstraints_add_unaffectedConstraints variableName
  unfold localExpectedValue localExpectedCount
  rw [← hpartition]
  simp only [Multiset.map_add, Multiset.sum_add]
  rw [hunaffected]
  exact div_le_div_of_nonneg_right (add_le_add hbest le_rfl)
    (by positivity)

end CSPInstance

/-- A finite randomized CSP input with its variable count exposed.  The probability laws remain
semantic data; a machine-level application below supplies a separately encoded input type. -/
structure FiniteRandomizedCSPInput
    {D : Type u} [Fintype D] (template : CSPTemplate D) where
  /-- Number of variables. -/
  variableCount : ℕ
  /-- CSP instance on the canonical finite variable type. -/
  problem : CSPInstance template (Fin variableCount)
  /-- Canonical finite randomized assignment supplying every marginal label law. -/
  randomizedAssignment : FiniteRandomizedAssignment (Fin variableCount) D

/-- Pure state threaded through the scope-local variable-fixing recursion. -/
structure LocalConditionalExpectationState
    (V : Type v) (D : Type u) where
  /-- Current marginal table. -/
  law : V → PMF D
  /-- Labels selected so far; unvisited coordinates retain the injected default. -/
  assignment : V → D
  /-- Work charged by the constructors already executed. -/
  work : ℕ

namespace CSPInstance

variable {D : Type u} [Fintype D] {template : CSPTemplate D}
  {V : Type v} [DecidableEq V]

/-- Work charged by one real controller step: scan every label and only the constraints affected
by the selected variable, evaluating each bounded-arity local table. -/
noncomputable def localConditionalStepWork
    (problem : CSPInstance template V) (variableName : V) : ℕ :=
  Fintype.card D *
    ((problem.affectedConstraints variableName).map
      (fun constraint ↦ constraint.localTableWork)).sum

/-- One constructor of the scope-local conditional-expectation controller. -/
noncomputable def localConditionalStep
    [Nonempty D]
    (problem : CSPInstance template V)
    (state : LocalConditionalExpectationState V D) (variableName : V) :
    LocalConditionalExpectationState V D :=
  let label := problem.bestLocalLabel state.law variableName
  { law := replaceMarginal state.law variableName label
    assignment := Function.update state.assignment variableName label
    work := state.work + problem.localConditionalStepWork variableName }

/-- Execute the actual charged controller over a list of variables. -/
noncomputable def runLocalConditionalSteps
    [Nonempty D]
    (problem : CSPInstance template V) :
    List V → LocalConditionalExpectationState V D →
      LocalConditionalExpectationState V D
  | [], state => state
  | variableName :: remaining, state =>
      problem.runLocalConditionalSteps remaining
        (problem.localConditionalStep state variableName)

/-- Recursive execution adds exactly the constructor charges that it executes. -/
theorem runLocalConditionalSteps_work
    [Nonempty D]
    (problem : CSPInstance template V) (variableNames : List V)
    (state : LocalConditionalExpectationState V D) :
    (problem.runLocalConditionalSteps variableNames state).work =
      state.work + (variableNames.map problem.localConditionalStepWork).sum := by
  induction variableNames generalizing state with
  | nil => simp [runLocalConditionalSteps]
  | cons variableName remaining ih =>
      rw [runLocalConditionalSteps, ih]
      simp [localConditionalStep, add_assoc]

/-- Every recursive controller step preserves or increases the complete randomized value. -/
theorem localExpectedValue_le_runLocalConditionalSteps
    [Nonempty D]
    (problem : CSPInstance template V) (variableNames : List V)
    (state : LocalConditionalExpectationState V D) :
    problem.localExpectedValue state.law ≤
      problem.localExpectedValue
        (problem.runLocalConditionalSteps variableNames state).law := by
  induction variableNames generalizing state with
  | nil => simp [runLocalConditionalSteps]
  | cons variableName remaining ih =>
      exact (problem.localExpectedValue_le_replace_bestLocalLabel
        state.law variableName).trans
          (ih (problem.localConditionalStep state variableName))

private theorem runLocalConditionalSteps_preserves_of_not_mem
    [Nonempty D]
    (problem : CSPInstance template V) (variableNames : List V)
    (state : LocalConditionalExpectationState V D) (variableName : V)
    (hvariable : variableName ∉ variableNames) :
    (problem.runLocalConditionalSteps variableNames state).law variableName =
        state.law variableName ∧
      (problem.runLocalConditionalSteps variableNames state).assignment variableName =
        state.assignment variableName := by
  induction variableNames generalizing state with
  | nil => simp [runLocalConditionalSteps]
  | cons head remaining ih =>
      have hparts : variableName ≠ head ∧ variableName ∉ remaining := by
        simpa using hvariable
      have hne : variableName ≠ head := hparts.1
      have htail : variableName ∉ remaining := hparts.2
      simpa [runLocalConditionalSteps, localConditionalStep, replaceMarginal, hne] using
        ih (problem.localConditionalStep state head) htail

/-- Every visited coordinate exits the recursive trace with a pure marginal equal to its recorded
ordinary label. -/
theorem runLocalConditionalSteps_law_eq_pure_assignment
    [Nonempty D]
    (problem : CSPInstance template V) (variableNames : List V)
    (state : LocalConditionalExpectationState V D) (variableName : V)
    (hvariable : variableName ∈ variableNames) :
    (problem.runLocalConditionalSteps variableNames state).law variableName =
      PMF.pure
        ((problem.runLocalConditionalSteps variableNames state).assignment variableName) := by
  induction variableNames generalizing state with
  | nil => simp at hvariable
  | cons head remaining ih =>
      by_cases htail : variableName ∈ remaining
      · exact ih (problem.localConditionalStep state head) htail
      · have heq : variableName = head := by simpa [htail] using hvariable
        subst variableName
        obtain ⟨hlaw, hassignment⟩ :=
          problem.runLocalConditionalSteps_preserves_of_not_mem remaining
            (problem.localConditionalStep state head) head htail
        change
          (problem.runLocalConditionalSteps remaining
              (problem.localConditionalStep state head)).law head =
            PMF.pure
              ((problem.runLocalConditionalSteps remaining
                (problem.localConditionalStep state head)).assignment head)
        rw [hlaw, hassignment]
        simp [localConditionalStep, replaceMarginal]

end CSPInstance

namespace FiniteRandomizedCSPInput

variable {D : Type u} [Fintype D] {template : CSPTemplate D}

/-- Expected value of the canonical independent finite randomized assignment. -/
noncomputable def expectedValue (input : FiniteRandomizedCSPInput template) : ℝ :=
  input.randomizedAssignment.expectedPayoff
    (fun assignment ↦ (input.problem.value assignment : ℝ))

/-- The canonical independent-assignment payoff is the controller's sum of local tables. -/
theorem expectedValue_eq_localExpectedValue
    (input : FiniteRandomizedCSPInput template) :
    input.expectedValue =
      input.problem.localExpectedValue input.randomizedAssignment.law := by
  exact input.problem.expectedPayoff_eq_localExpectedValue
    input.randomizedAssignment

/-- Initial state of the real local controller. -/
noncomputable def initialLocalState
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    LocalConditionalExpectationState (Fin input.variableCount) D where
  law := input.randomizedAssignment.law
  assignment := fun _ ↦ Classical.choice inferInstance
  work := 0

/-- Complete charged scope-local controller, visiting every variable exactly once. -/
noncomputable def localController
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    LocalConditionalExpectationState (Fin input.variableCount) D :=
  input.problem.runLocalConditionalSteps Finset.univ.toList input.initialLocalState

/-- Exact work computed by the recursive controller trace. -/
noncomputable def conditionalExpectationWork (input : FiniteRandomizedCSPInput template) : ℕ :=
  (∑ variableName : Fin input.variableCount,
    input.problem.localConditionalStepWork variableName)

/-- The controller's work field is definitionally the sum of its executed step charges. -/
theorem localController_work_eq_conditionalExpectationWork
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    input.localController.work = input.conditionalExpectationWork := by
  rw [localController, input.problem.runLocalConditionalSteps_work]
  simp [initialLocalState, conditionalExpectationWork]

/-- The fixed-template quadratic polynomial which majorizes the actual charged trace. -/
noncomputable def conditionalExpectationWorkPolynomial : Polynomial ℕ :=
  Polynomial.C
      (Fintype.card D * (Fintype.card D ^ template.maxArity + 1)) *
    Polynomial.X ^ 2

/-- The actual recursive trace has a fixed-template polynomial work bound. -/
theorem conditionalExpectationWork_le_polynomial
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    input.conditionalExpectationWork ≤
      (conditionalExpectationWorkPolynomial (D := D) (template := template)).eval
        (input.variableCount + input.problem.constraints.card) := by
  let coefficient :=
    Fintype.card D * (Fintype.card D ^ template.maxArity + 1)
  calc
    input.conditionalExpectationWork ≤
        input.variableCount *
          (coefficient * input.problem.constraints.card) := by
      unfold conditionalExpectationWork
      calc
        ∑ variableName : Fin input.variableCount,
            input.problem.localConditionalStepWork variableName ≤
            ∑ _variableName : Fin input.variableCount,
              coefficient * input.problem.constraints.card := by
          apply Finset.sum_le_sum
          intro variableName _
          unfold CSPInstance.localConditionalStepWork
          let tableBound := Fintype.card D ^ template.maxArity + 1
          have hcard :
              (input.problem.affectedConstraints variableName).card ≤
                input.problem.constraints.card :=
            Multiset.card_le_card
              (Multiset.filter_le _ input.problem.constraints)
          have htables :
              ((input.problem.affectedConstraints variableName).map
                  (fun constraint ↦ constraint.localTableWork)).sum ≤
                (input.problem.affectedConstraints variableName).card *
                  tableBound := by
            have h := Multiset.sum_le_card_nsmul
              ((input.problem.affectedConstraints variableName).map
                (fun constraint ↦ constraint.localTableWork)) tableBound
              (by
                intro work hwork
                obtain ⟨constraint, _, rfl⟩ := Multiset.mem_map.mp hwork
                unfold CSPConstraint.localTableWork tableBound
                exact Nat.add_le_add_right
                  (Nat.pow_le_pow_right Fintype.card_pos
                    (template.arity_le_maxArity constraint.predicate)) 1)
            simpa [nsmul_eq_mul] using h
          calc
            Fintype.card D *
                ((input.problem.affectedConstraints variableName).map
                  (fun constraint ↦ constraint.localTableWork)).sum ≤
                Fintype.card D *
                  ((input.problem.affectedConstraints variableName).card *
                    tableBound) := Nat.mul_le_mul_left _ htables
            _ = (Fintype.card D *
                  (Fintype.card D ^ template.maxArity + 1)) *
                    (input.problem.affectedConstraints variableName).card := by ring
            _ ≤ (Fintype.card D *
                  (Fintype.card D ^ template.maxArity + 1)) *
                    input.problem.constraints.card :=
              Nat.mul_le_mul_left _ hcard
            _ = coefficient * input.problem.constraints.card := rfl
        _ = input.variableCount *
            (coefficient * input.problem.constraints.card) := by simp
    _ = coefficient *
        (input.variableCount * input.problem.constraints.card) := by ring
    _ ≤ coefficient *
        (input.variableCount + input.problem.constraints.card) ^ 2 := by
      apply Nat.mul_le_mul_left
      calc
        input.variableCount * input.problem.constraints.card ≤
            (input.variableCount + input.problem.constraints.card) *
              (input.variableCount + input.problem.constraints.card) :=
          Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    _ = _ := by simp [conditionalExpectationWorkPolynomial, coefficient]

/-- The pure controller output together with the work generated by its recursive trace. -/
structure ConditionalExpectationPlan
    (input : FiniteRandomizedCSPInput template) where
  /-- Ordinary assignment returned by the controller. -/
  assignment : Fin input.variableCount → D
  /-- Work computed by the same controller execution. -/
  work : ℕ

/-- Project the real controller trace to its book-facing output and resources. -/
noncomputable def conditionalExpectationPlan
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    ConditionalExpectationPlan input where
  assignment := input.localController.assignment
  work := input.localController.work

/-- Exercise 7.21: the scope-local controller's final ordinary assignment has value at least the
initial randomized assignment. -/
theorem expectedValue_le_conditionalExpectationPlan
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    input.expectedValue ≤
      (input.problem.value input.conditionalExpectationPlan.assignment : ℝ) := by
  have hmonotone := input.problem.localExpectedValue_le_runLocalConditionalSteps
    Finset.univ.toList input.initialLocalState
  have hpure : input.localController.law =
      fun variableName ↦ PMF.pure (input.localController.assignment variableName) := by
    funext variableName
    exact input.problem.runLocalConditionalSteps_law_eq_pure_assignment
      Finset.univ.toList input.initialLocalState variableName (by simp)
  change input.problem.localExpectedValue input.randomizedAssignment.law ≤
    input.problem.localExpectedValue input.localController.law at hmonotone
  rw [hpure, input.problem.localExpectedValue_pure] at hmonotone
  rw [input.expectedValue_eq_localExpectedValue]
  simpa [conditionalExpectationPlan] using hmonotone

/-- The plan work is the exact recursive trace work and obeys its polynomial majorant. -/
theorem conditionalExpectationPlan_work_le_polynomial
    [Nonempty D]
    (input : FiniteRandomizedCSPInput template) :
    input.conditionalExpectationPlan.work ≤
      (conditionalExpectationWorkPolynomial (D := D) (template := template)).eval
        (input.variableCount + input.problem.constraints.card) := by
  rw [conditionalExpectationPlan,
    input.localController_work_eq_conditionalExpectationWork]
  exact input.conditionalExpectationWork_le_polynomial

end FiniteRandomizedCSPInput

/-! ## The encoded CSLib boundary -/

/-- A finite assignment packaged with its variable count for one uniform output codec. -/
structure PackedFiniteAssignment (D : Type u) where
  /-- Number of variables. -/
  variableCount : ℕ
  /-- Assigned label of every variable. -/
  assignment : Fin variableCount → D

namespace FiniteRandomizedCSPInput

variable {D : Type u} [Fintype D] {template : CSPTemplate D}

/-- Forget the work certificate and package the plan as the machine's semantic output. -/
noncomputable def ConditionalExpectationPlan.toPackedAssignment
    {input : FiniteRandomizedCSPInput template}
    (plan : ConditionalExpectationPlan input) : PackedFiniteAssignment D where
  variableCount := input.variableCount
  assignment := plan.assignment

end FiniteRandomizedCSPInput

/-- The narrow CSLib implementation boundary for Exercise 7.21.

`EncodedInput` contains only the caller's genuinely serializable instances.  Its semantic map may
land in arbitrary finite randomized CSP data without assigning a binary codec to all real-valued
PMFs.  The sole implementation obligation is exact output agreement on canonical inputs;
the approximation guarantee is proved separately from the pure controller theorem. -/
structure ConditionalExpectationPolytimeAdapter
    {D : Type u} [Fintype D] [Nonempty D]
    (template : CSPTemplate D) (EncodedInput : Type v)
    (inputEncoding : BinaryEncoding EncodedInput)
    (outputEncoding : BinaryEncoding (PackedFiniteAssignment D))
    (semantic : EncodedInput → FiniteRandomizedCSPInput template) where
  /-- Certified CSLib polynomial-time implementation on binary strings. -/
  algorithm : PolytimeMap
  /-- Exact output on every canonical encoded input. -/
  algorithm_encode : ∀ input,
    algorithm (inputEncoding.encode input) =
      outputEncoding.encode
        ((semantic input).conditionalExpectationPlan.toPackedAssignment)

namespace ConditionalExpectationPolytimeAdapter

variable {D : Type u} [Fintype D] [Nonempty D]
  {template : CSPTemplate D} {EncodedInput : Type v}
  {inputEncoding : BinaryEncoding EncodedInput}
  {outputEncoding : BinaryEncoding (PackedFiniteAssignment D)}
  {semantic : EncodedInput → FiniteRandomizedCSPInput template}

/-- The polynomial-time machine's output decodes to the pure controller output. -/
theorem decode_algorithm
    (adapter : ConditionalExpectationPolytimeAdapter template EncodedInput
      inputEncoding outputEncoding semantic)
    (input : EncodedInput) :
    outputEncoding.decode (adapter.algorithm (inputEncoding.encode input)) =
      some ((semantic input).conditionalExpectationPlan.toPackedAssignment) := by
  rw [adapter.algorithm_encode, outputEncoding.decode_encode]

/-- Exercise 7.21 at the encoded boundary: the decoded polynomial-time output is exactly the
ordinary assignment whose value is at least the randomized expected value.  No correctness fact
is supplied as an adapter field. -/
theorem decoded_output_value_ge_expected
    (adapter : ConditionalExpectationPolytimeAdapter template EncodedInput
      inputEncoding outputEncoding semantic)
    (input : EncodedInput) :
    outputEncoding.decode (adapter.algorithm (inputEncoding.encode input)) =
        some ((semantic input).conditionalExpectationPlan.toPackedAssignment) ∧
      (semantic input).expectedValue ≤
        ((semantic input).problem.value
          (semantic input).conditionalExpectationPlan.assignment : ℝ) :=
  ⟨adapter.decode_algorithm input,
    (semantic input).expectedValue_le_conditionalExpectationPlan⟩

/-- The end-to-end certificate combines the decoded CSLib output, its pure value guarantee, and
the explicit fixed-template quadratic semantic work bound. -/
theorem decoded_output_correct_and_work_le_polynomial
    (adapter : ConditionalExpectationPolytimeAdapter template EncodedInput
      inputEncoding outputEncoding semantic)
    (input : EncodedInput) :
    (outputEncoding.decode (adapter.algorithm (inputEncoding.encode input)) =
          some ((semantic input).conditionalExpectationPlan.toPackedAssignment) ∧
        (semantic input).expectedValue ≤
          ((semantic input).problem.value
            (semantic input).conditionalExpectationPlan.assignment : ℝ)) ∧
      (semantic input).conditionalExpectationPlan.work ≤
        (FiniteRandomizedCSPInput.conditionalExpectationWorkPolynomial
          (D := D) (template := template)).eval
          ((semantic input).variableCount +
            (semantic input).problem.constraints.card) :=
  ⟨adapter.decoded_output_value_ge_expected input,
    (semantic input).conditionalExpectationPlan_work_le_polynomial⟩

end ConditionalExpectationPolytimeAdapter

end FABL
