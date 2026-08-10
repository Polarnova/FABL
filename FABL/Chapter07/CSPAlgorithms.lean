/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.Complexity
public import FABL.Chapter07.HastadTests
public import FABL.Chapter06.LearningAndTesting.DerandomizedBLRProgram

/-!
# Finite CSP algorithms and reductions

Book items: Exercises 7.10(b), 7.14, 7.20(a)--(b), 7.21, and 7.28(a)--(c).

The finite sampling, conditional-expectation, and predicate-replacement arguments are proved
inside Lean.  Whenever the book additionally asserts polynomial running time, the semantic
construction is connected to `CSLib` only through an explicit `PolytimeMap` implementation
certificate; finite computability is never identified with polynomial-time computability.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

@[expose] public section

namespace FABL

/-! ## Exercise 7.10(b): the encoded self-reduction boundary -/

namespace EncodedMaximizationProblem

/-- The exact `(1,1)` promise: valid instances of optimum one versus valid instances of optimum
strictly below one. -/
def exactOnePromise (problem : EncodedMaximizationProblem) : BinaryPromiseProblem where
  yesInstances := {input | input ∈ problem.instances ∧ problem.optimum input = 1}
  noInstances := {input | input ∈ problem.instances ∧ problem.optimum input < 1}
  disjoint := Set.disjoint_left.2 fun _input hyes hno ↦ by
    change _input ∈ problem.instances ∧ problem.optimum _input = 1 at hyes
    change _input ∈ problem.instances ∧ problem.optimum _input < 1 at hno
    rw [hyes.2] at hno
    exact (lt_irrefl (1 : ℚ)) hno.2

end EncodedMaximizationProblem

/-- The narrow encoded witness for the variable-fixing self-reduction in Exercise 7.10(b).

For a concrete Max-CSP template, closure under restriction to nonconstant predicates supplies
the semantic restricted instances.  This structure records only the remaining encoding-specific
content: one polynomial-time reconstruction map and its exact interaction with a correct
`(1,1)` distinguisher. -/
structure OneOneRestrictionSearch (problem : EncodedMaximizationProblem) where
  /-- Reconstruct a solution by making the polynomially many restriction queries. -/
  reconstruct : PolytimeMap → PolytimeMap
  /-- Reconstruction always produces a feasible solution on a valid instance. -/
  feasible : ∀ decision input, input ∈ problem.instances →
    problem.Feasible input (reconstruct decision input)
  /-- Max-CSP objective values, including the optimum, are normalized by one. -/
  optimum_le_one : ∀ input, input ∈ problem.instances → problem.optimum input ≤ 1
  /-- Correct exact-one answers preserve value one throughout the restriction sequence. -/
  value_eq_one : ∀ decision,
    decision.DistinguishesPromise problem.exactOnePromise →
      ∀ input, input ∈ problem.instances → problem.optimum input = 1 →
        problem.value input (reconstruct decision input) = 1

namespace OneOneRestrictionSearch

/-- O'Donnell, Exercise 7.10(b): an encoded polynomial-time variable-fixing self-reduction
converts an efficient exact `(1,1)` distinguisher into an efficient `(1,1)` approximation. -/
theorem approximationOfDistinguisher {problem : EncodedMaximizationProblem}
    (search : OneOneRestrictionSearch problem) (decision : PolytimeMap)
    (hdecision : decision.DistinguishesPromise problem.exactOnePromise) :
    (search.reconstruct decision).IsThresholdApproximation problem 1 1 := by
  intro input hinput
  refine ⟨search.feasible decision input hinput, ?_⟩
  intro hoptimum
  rw [search.value_eq_one decision hdecision input hinput
    (le_antisymm (search.optimum_le_one input hinput) hoptimum)]

end OneOneRestrictionSearch

/-! ## Exercise 7.14: satisfiable Max-Cut -/

section MaxCut

variable {V : Type*} [Finite V]

/-- The canonical finite Max-Cut search result.  Its efficient implementation is kept separate
in `MaxCutPolytimeSearch`. -/
noncomputable def maxCutSatisfyingAssignment
    (P : CSPInstance maxCutTemplate V) : V → Sign :=
  P.optimalAssignment

/-- O'Donnell, Exercise 7.14, finite correctness: on a satisfiable Max-Cut instance the selected
bipartition cuts every edge. -/
theorem maxCutSatisfyingAssignment_fullySatisfied
    (P : CSPInstance maxCutTemplate V) (hP : P.Satisfiable) :
    P.FullySatisfied (maxCutSatisfyingAssignment P) := by
  apply (P.value_eq_one_iff_fullySatisfied (maxCutSatisfyingAssignment P)).mp
  exact hP

/-- Binary presentation of a fixed finite-variable Max-Cut problem. -/
noncomputable def encodedMaxCutProblem
    (instanceEncoding : BinaryEncoding (CSPInstance maxCutTemplate V))
    (assignmentEncoding : BinaryEncoding (V → Sign)) : EncodedMaximizationProblem where
  instances := instanceEncoding.language
  Feasible input output :=
    (instanceEncoding.decode input).isSome ∧
      (assignmentEncoding.decode output).isSome
  value input output :=
    match instanceEncoding.decode input, assignmentEncoding.decode output with
    | some P, some assignment => P.value assignment
    | _, _ => 0
  optimum input :=
    match instanceEncoding.decode input with
    | some P => P.optimum
    | none => 0
  value_le_optimum := by
    intro input output hinput hfeasible
    simp only [BinaryEncoding.language] at hinput
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hinput
    obtain ⟨assignment, hAssignment⟩ := Option.isSome_iff_exists.mp hfeasible.2
    simp [hP, hAssignment, CSPInstance.value_le_optimum]

/-- The explicit CSLib boundary for Exercise 7.14: a polynomial-time machine computes the
canonical all-cut assignment on canonical encodings. -/
structure MaxCutPolytimeSearch
    (instanceEncoding : BinaryEncoding (CSPInstance maxCutTemplate V))
    (assignmentEncoding : BinaryEncoding (V → Sign)) where
  /-- Certified polynomial-time binary-string implementation. -/
  algorithm : PolytimeMap
  /-- Exact behavior on canonical instances. -/
  algorithm_encode : ∀ P,
    algorithm (instanceEncoding.encode P) =
      assignmentEncoding.encode (maxCutSatisfyingAssignment P)

namespace MaxCutPolytimeSearch

/-- The certified Max-Cut search machine is an efficient `(1,1)` approximation: whenever the
encoded instance is satisfiable, its output decodes to a bipartition cutting every edge. -/
theorem isThresholdApproximation
    {instanceEncoding : BinaryEncoding (CSPInstance maxCutTemplate V)}
    {assignmentEncoding : BinaryEncoding (V → Sign)}
    (search : MaxCutPolytimeSearch instanceEncoding assignmentEncoding) :
    search.algorithm.IsThresholdApproximation
      (encodedMaxCutProblem instanceEncoding assignmentEncoding) 1 1 := by
  intro input hinput
  change (instanceEncoding.decode input).isSome = true at hinput
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hinput
  have hcanonical : instanceEncoding.encode P = input :=
    instanceEncoding.encode_decode hP
  subst input
  rw [search.algorithm_encode]
  constructor
  · exact ⟨by simp [instanceEncoding.decode_encode],
      by simp [assignmentEncoding.decode_encode]⟩
  · intro hoptimum
    simp only [encodedMaxCutProblem, instanceEncoding.decode_encode] at hoptimum
    have hsat : P.Satisfiable :=
      le_antisymm P.optimum_le_one hoptimum
    have hfull := maxCutSatisfyingAssignment_fullySatisfied P hsat
    simp [encodedMaxCutProblem, instanceEncoding.decode_encode,
      assignmentEncoding.decode_encode,
      (P.value_eq_one_iff_fullySatisfied (maxCutSatisfyingAssignment P)).2 hfull]

end MaxCutPolytimeSearch

end MaxCut

/-! ## Exercises 7.20(a) and 7.21: sampling and conditional expectations -/

/-- A finite randomized assignment gives one finite distribution per variable. -/
structure FiniteRandomizedAssignment (V D : Type*) [Fintype V] [Fintype D] where
  /-- Marginal law of each variable. -/
  law : V → PMF D

namespace FiniteRandomizedAssignment

variable {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D]

/-- Independent sampling produces an ordinary assignment. -/
noncomputable def sampleLaw (assignment : FiniteRandomizedAssignment V D) : PMF (V → D) :=
  independentProductPMF assignment.law

/-- Expected payoff of a randomized assignment. -/
noncomputable def expectedPayoff (assignment : FiniteRandomizedAssignment V D)
    (payoff : (V → D) → ℝ) : ℝ :=
  pmfExpectation assignment.sampleLaw payoff

/-- O'Donnell, Exercise 7.20(a): sampling the independently distributed labels is a randomized
algorithm outputting ordinary assignments with exactly the randomized assignment's expected
value. -/
theorem expectedPayoff_sample
    (assignment : FiniteRandomizedAssignment V D) (payoff : (V → D) → ℝ) :
    pmfExpectation assignment.sampleLaw payoff = assignment.expectedPayoff payoff :=
  rfl

end FiniteRandomizedAssignment

/-- Independent sampling in a fixed variable order.  This recursive presentation exposes the
successive conditional distributions used by Exercise 7.21. -/
noncomputable def orderedProductPMF {D : Type*} [Fintype D] :
    (n : ℕ) → (Fin n → PMF D) → PMF (Fin n → D)
  | 0, _ => PMF.pure fun i ↦ Fin.elim0 i
  | n + 1, law =>
      (law 0).bind fun head =>
        (orderedProductPMF n fun i ↦ law i.succ).map (Fin.cons head)

/-- A maximizing point of a real-valued function on a nonempty finite type. -/
noncomputable def finiteMaximizer {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (f : Ω → ℝ) : Ω :=
  Classical.choose (Finite.exists_max f)

theorem le_finiteMaximizer {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (f : Ω → ℝ) (x : Ω) : f x ≤ f (finiteMaximizer f) :=
  Classical.choose_spec (Finite.exists_max f) x

private theorem pmfExpectation_le_finiteMaximizer
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : PMF Ω) (f : Ω → ℝ) :
    pmfExpectation p f ≤ f (finiteMaximizer f) := by
  calc
    pmfExpectation p f ≤ pmfExpectation p (fun _ ↦ f (finiteMaximizer f)) :=
      pmfExpectation_mono p fun x ↦ le_finiteMaximizer f x
    _ = f (finiteMaximizer f) := pmfExpectation_const _ _

/-- Fix variables from left to right, each time choosing a label maximizing the conditional
expected final payoff. -/
noncomputable def conditionalExpectationAssignment {D : Type*} [Fintype D] [Nonempty D] :
    (n : ℕ) → (Fin n → PMF D) → ((Fin n → D) → ℝ) → (Fin n → D)
  | 0, _, _ => fun i ↦ Fin.elim0 i
  | n + 1, law, payoff =>
      let tailLaw : Fin n → PMF D := fun i ↦ law i.succ
      let conditionalValue : D → ℝ := fun head ↦
        pmfExpectation (orderedProductPMF n tailLaw)
          (fun tail ↦ payoff (Fin.cons head tail))
      let head := finiteMaximizer conditionalValue
      Fin.cons head
        (conditionalExpectationAssignment n tailLaw
          (fun tail ↦ payoff (Fin.cons head tail)))

/-- O'Donnell, Exercise 7.21: the finite method of conditional expectations fixes the variables
one at a time and returns an ordinary assignment whose payoff is at least the original independent
randomized assignment's expected payoff. -/
theorem pmfExpectation_le_conditionalExpectationAssignment
    {D : Type*} [Fintype D] [Nonempty D]
    (n : ℕ) (law : Fin n → PMF D) (payoff : (Fin n → D) → ℝ) :
    pmfExpectation (orderedProductPMF n law) payoff ≤
      payoff (conditionalExpectationAssignment n law payoff) := by
  induction n with
  | zero =>
      let empty : Fin 0 → D := fun i ↦ Fin.elim0 i
      rw [show payoff = fun _ ↦ payoff empty by
        funext assignment
        rw [show assignment = empty from Subsingleton.elim _ _]]
      change pmfExpectation (orderedProductPMF 0 law)
        (fun _ ↦ payoff empty) ≤ payoff empty
      exact (pmfExpectation_const (orderedProductPMF 0 law) (payoff empty)).le
  | succ n ih =>
      let tailLaw : Fin n → PMF D := fun i ↦ law i.succ
      let conditionalValue : D → ℝ := fun head ↦
        pmfExpectation (orderedProductPMF n tailLaw)
          (fun tail ↦ payoff (Fin.cons head tail))
      rw [orderedProductPMF, pmfExpectation_bind]
      simp_rw [pmfExpectation_map]
      change pmfExpectation (law 0) conditionalValue ≤ _
      calc
        pmfExpectation (law 0) conditionalValue ≤
            conditionalValue (finiteMaximizer conditionalValue) :=
          pmfExpectation_le_finiteMaximizer _ _
        _ ≤ payoff
            (conditionalExpectationAssignment (n + 1) law payoff) := by
          simpa [conditionalExpectationAssignment, tailLaw, conditionalValue] using
            ih tailLaw
              (fun tail ↦ payoff (Fin.cons (finiteMaximizer conditionalValue) tail))

/-! ## Exercise 7.20(b): uniform assignments -/

/-- The coordinatewise product of uniform finite laws is the uniform law on assignments. -/
theorem independentProductPMF_uniform
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] :
    independentProductPMF (fun _ : V ↦ uniformPMF D) = uniformPMF (V → D) := by
  classical
  ext assignment
  simp [uniformPMF, PMF.uniformOfFintype_apply, Fintype.card_pi,
    ENNReal.inv_pow]

/-- The uniform randomized assignment. -/
noncomputable def uniformRandomizedAssignment
    (V D : Type*) [Fintype V] [Fintype D] [Nonempty D] :
    FiniteRandomizedAssignment V D where
  law _ := uniformPMF D

@[simp] theorem uniformRandomizedAssignment_sampleLaw
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] :
    (uniformRandomizedAssignment V D).sampleLaw = uniformPMF (V → D) :=
  independentProductPMF_uniform

/-- Split an assignment into the coordinates used by one constraint and the unused variables. -/
private noncomputable def cspScopeSplitEquiv
    {D V : Type*} [Fintype V] {Ψ : CSPTemplate D}
    (c : CSPConstraint Ψ V) :
    (V → D) ≃
      (Fin (Ψ.arity c.predicate) → D) ×
        ({variableName : V // variableName ∉ Set.range c.scope} → D) := by
  classical
  exact
    (Equiv.piEquivPiSubtypeProd (fun variableName ↦ variableName ∈ Set.range c.scope)
      (fun _ ↦ D)).trans
      (Equiv.prodCongr
        (Equiv.arrowCongr c.scope.toEquivRange.symm (Equiv.refl D))
        (Equiv.refl _))

private theorem cspScopeSplitEquiv_fst_apply
    {D V : Type*} [Fintype V] {Ψ : CSPTemplate D}
    (c : CSPConstraint Ψ V) (assignment : V → D)
    (i : Fin (Ψ.arity c.predicate)) :
    (cspScopeSplitEquiv c assignment).1 i = assignment (c.scope i) := by
  classical
  simp only [cspScopeSplitEquiv, Equiv.trans_apply,
    Equiv.piEquivPiSubtypeProd_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.arrowCongr_apply, Function.comp_apply]
  change assignment ↑(c.scope.toEquivRange.symm.symm i) = assignment (c.scope i)
  rw [Equiv.symm_symm, Function.Embedding.toEquivRange_apply]

/-- Explicit decomposition of a three-tuple into its three coordinates. -/
def finThreeArrowEquiv (D : Type*) : (Fin 3 → D) ≃ D × D × D where
  toFun values := (values 0, values 1, values 2)
  invFun values := ![values.1, values.2.1, values.2.2]
  left_inv values := by
    funext i
    fin_cases i <;> rfl
  right_inv values := rfl

@[simp] theorem boolF₂Equiv_false : boolF₂Equiv false = 0 := by
  rfl

@[simp] theorem boolF₂Equiv_true : boolF₂Equiv true = 1 := by
  rfl

/-- A uniformly random assignment satisfies a fixed exact three-variable equation over `𝔽₂`
with probability `1/2`. -/
theorem expect_e3LinPredicate (rhs : 𝔽₂) :
    (𝔼 values : Fin 3 → 𝔽₂,
      if maxE3LinTemplate.eval rhs values then (1 : ℚ) else 0) = 1 / 2 := by
  obtain ⟨rhsBit, rfl⟩ := boolF₂Equiv.surjective rhs
  calc
    _ = 𝔼 values : Fin 3 → Bool,
        if maxE3LinTemplate.eval (boolF₂Equiv rhsBit)
          (fun i ↦ boolF₂Equiv (values i)) then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (boolVectorF₂CubeEquiv 3).symm
      intro values
      simp [boolVectorF₂CubeEquiv]
    _ = 1 / 2 := by
      calc
        _ = 𝔼 values : Bool × Bool × Bool,
            if maxE3LinTemplate.eval (boolF₂Equiv rhsBit)
              ![boolF₂Equiv values.1, boolF₂Equiv values.2.1,
                boolF₂Equiv values.2.2] then (1 : ℚ) else 0 := by
          apply Fintype.expect_equiv (finThreeArrowEquiv Bool)
          intro values
          rfl
        _ = 𝔼 first : Bool, 𝔼 second : Bool, 𝔼 third : Bool,
            if maxE3LinTemplate.eval (boolF₂Equiv rhsBit)
              ![boolF₂Equiv first, boolF₂Equiv second, boolF₂Equiv third]
              then (1 : ℚ) else 0 := by
          rw [← Finset.univ_product_univ, Finset.expect_product]
          apply Finset.expect_congr rfl
          intro first _
          rw [← Finset.univ_product_univ, Finset.expect_product]
        _ = 1 / 2 := by
          have hzero :
              #{x ∈ ({true, false} : Finset Bool) | boolF₂Equiv x = 0} = 1 := by
            norm_num [Finset.filter_insert, Finset.filter_singleton,
              boolF₂Equiv_false,
              boolF₂Equiv_true]
          have hone :
              #{x ∈ ({true, false} : Finset Bool) | boolF₂Equiv x = 1} = 1 := by
            norm_num [Finset.filter_insert, Finset.filter_singleton,
              boolF₂Equiv_false,
              boolF₂Equiv_true]
          have hplus :
              #{x ∈ ({true, false} : Finset Bool) | 1 + boolF₂Equiv x = 0} = 1 := by
            norm_num [Finset.filter_insert, Finset.filter_singleton,
              boolF₂Equiv_false,
              boolF₂Equiv_true]
          cases rhsBit <;>
            norm_num [Finset.expect, Finset.sum_insert, maxE3LinTemplate,
              boolF₂Equiv_false, boolF₂Equiv_true] <;>
            simp [maxE3LinTemplate, hzero, hone, hplus] <;>
            norm_num [NNRat.smul_def]

/-- Distinctness of a constraint scope makes its three labels independent under a uniform global
assignment, so each Max-E3-Lin constraint has expected indicator `1/2`. -/
theorem expect_satisfiedIndicator_maxE3Lin
    {V : Type*} [Fintype V] [DecidableEq V]
    (c : CSPConstraint maxE3LinTemplate V) :
    (𝔼 assignment : V → 𝔽₂, (c.satisfiedIndicator assignment : ℚ)) = 1 / 2 := by
  classical
  let R := {variableName : V // variableName ∉ Set.range c.scope}
  calc
    _ = 𝔼 pair : (Fin 3 → 𝔽₂) × (R → 𝔽₂),
        if maxE3LinTemplate.eval c.predicate pair.1 then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (cspScopeSplitEquiv c)
      intro assignment
      have hsplit : (cspScopeSplitEquiv c assignment).1 =
          fun i ↦ assignment (c.scope i) := by
        funext i
        exact cspScopeSplitEquiv_fst_apply c assignment i
      rw [hsplit]
      simp [CSPConstraint.satisfiedIndicator, Function.comp_def]
    _ = 𝔼 values : Fin 3 → 𝔽₂, 𝔼 _rest : R → 𝔽₂,
        if maxE3LinTemplate.eval c.predicate values then (1 : ℚ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 values : Fin 3 → 𝔽₂,
        if maxE3LinTemplate.eval c.predicate values then (1 : ℚ) else 0 := by simp
    _ = 1 / 2 := expect_e3LinPredicate c.predicate

private theorem expect_satisfiedIndicators_maxE3Lin
    {V : Type*} [Fintype V] [DecidableEq V]
    (constraints : Multiset (CSPConstraint maxE3LinTemplate V)) :
    (𝔼 assignment : V → 𝔽₂,
      (((constraints.map fun c ↦ c.satisfiedIndicator assignment).sum : ℕ) : ℚ)) =
        (constraints.card : ℚ) * (1 / 2) := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons c constraints ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
        Multiset.card_cons, Nat.cast_one]
      rw [Finset.expect_add_distrib, expect_satisfiedIndicator_maxE3Lin, ih]
      ring

/-- The expected value of a Max-E3-Lin instance under a uniform assignment is `1/2`. -/
theorem expect_value_maxE3Lin
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : CSPInstance maxE3LinTemplate V) :
    (𝔼 assignment : V → 𝔽₂, P.value assignment) = 1 / 2 := by
  simp only [CSPInstance.value, CSPInstance.satisfiedCount]
  rw [← Finset.expect_div, expect_satisfiedIndicators_maxE3Lin]
  have hcard : (P.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast (fun h ↦ P.constraints_nonempty (Multiset.card_eq_zero.mp h) :
      P.constraints.card ≠ 0)
  field_simp [hcard]

/-- O'Donnell, Exercise 7.20(b), E3-Sat clause: independent unbiased Boolean labels have expected
Max-E3-Sat value exactly `7/8`, hence meet the output threshold for every optimum trigger `β`. -/
theorem uniformRandomizedAssignment_expectedValue_maxE3Sat
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : CSPInstance maxE3SatTemplate V) :
    pmfExpectation (uniformRandomizedAssignment V Bool).sampleLaw
      (fun assignment ↦ (P.value assignment : ℝ)) = 7 / 8 := by
  rw [uniformRandomizedAssignment_sampleLaw,
    pmfExpectation_uniformPMF_eq_expect]
  have h := congrArg (algebraMap ℚ ℝ) (expect_value_maxE3Sat P)
  rw [map_expect] at h
  norm_num at h
  exact h

/-- O'Donnell, Exercise 7.20(b), Max-3-Lin clause: independent unbiased `𝔽₂` labels have expected
value exactly `1/2`, hence meet the output threshold for every optimum trigger `β`. -/
theorem uniformRandomizedAssignment_expectedValue_maxE3Lin
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : CSPInstance maxE3LinTemplate V) :
    pmfExpectation (uniformRandomizedAssignment V 𝔽₂).sampleLaw
      (fun assignment ↦ (P.value assignment : ℝ)) = 1 / 2 := by
  rw [uniformRandomizedAssignment_sampleLaw,
    pmfExpectation_uniformPMF_eq_expect]
  have h := congrArg (algebraMap ℚ ℝ) (expect_value_maxE3Lin P)
  rw [map_expect] at h
  norm_num at h
  exact h

/-! ## Exercise 7.28(a)--(b): replacing E3-Lin equations by E3-Sat clauses -/

/-- The four Boolean triples of even parity. -/
def evenBooleanTriple (clause : Fin 4) : Fin 3 → Bool :=
  ![![false, false, false], ![false, true, true],
    ![true, false, true], ![true, true, false]] clause

/-- The four assignments which falsify a fixed E3-Lin equation, written as E3-Sat negation
vectors.  An E3-Sat clause is false exactly when its input equals its negation vector. -/
def e3LinClauseNegation (rhs : 𝔽₂) (clause : Fin 4) (i : Fin 3) : Bool :=
  ((Bool.not (boolF₂Equiv.symm rhs)) && decide (i = 0)).xor
    (evenBooleanTriple clause i)

/-- O'Donnell, Exercise 7.28(a), exact local count: an assignment satisfying the equation
satisfies all four replacement clauses, while a falsifying assignment satisfies exactly three. -/
theorem sum_e3LinReplacementClauses (rhs : 𝔽₂) (values : Fin 3 → Bool) :
    (∑ clause : Fin 4,
      if e3SatPredicate (e3LinClauseNegation rhs clause) values then 1 else 0) =
      3 + if maxE3LinTemplate.eval rhs (fun i ↦ boolF₂Equiv (values i)) then 1 else 0 := by
  rw [Fin.sum_univ_four]
  obtain ⟨rhsBit, rfl⟩ := boolF₂Equiv.surjective rhs
  have hvalues : values = ![values 0, values 1, values 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hvalues]
  cases rhsBit <;>
    cases h0 : values 0 <;> cases h1 : values 1 <;> cases h2 : values 2 <;>
      norm_num [e3LinClauseNegation, evenBooleanTriple,
        e3SatPredicate, maxE3LinTemplate, boolF₂Equiv, h0, h1, h2] <;> decide

/-- One of the four E3-Sat constraints replacing an E3-Lin constraint. -/
def e3LinConstraintToE3Sat {V : Type*}
    (constraint : CSPConstraint maxE3LinTemplate V) (clause : Fin 4) :
    CSPConstraint maxE3SatTemplate V where
  predicate := e3LinClauseNegation constraint.predicate clause
  scope := constraint.scope

/-- The four-clause multiset replacing one E3-Lin constraint. -/
def e3LinConstraintClauses {V : Type*}
    (constraint : CSPConstraint maxE3LinTemplate V) :
    Multiset (CSPConstraint maxE3SatTemplate V) :=
  (Finset.univ : Finset (Fin 4)).val.map (e3LinConstraintToE3Sat constraint)

@[simp] theorem card_e3LinConstraintClauses {V : Type*}
    (constraint : CSPConstraint maxE3LinTemplate V) :
    (e3LinConstraintClauses constraint).card = 4 := by
  simp [e3LinConstraintClauses]

private theorem sum_satisfiedIndicator_e3LinConstraintClauses
    {V : Type*} (constraint : CSPConstraint maxE3LinTemplate V)
    (assignment : V → Bool) :
    ((e3LinConstraintClauses constraint).map fun c ↦
      c.satisfiedIndicator assignment).sum =
      3 + constraint.satisfiedIndicator
        (fun variableName ↦ boolF₂Equiv (assignment variableName)) := by
  change (∑ clause : Fin 4,
      if e3SatPredicate (e3LinClauseNegation constraint.predicate clause)
        (fun i ↦ assignment (constraint.scope i)) then 1 else 0) =
    3 + if maxE3LinTemplate.eval constraint.predicate
      (fun i ↦ boolF₂Equiv (assignment (constraint.scope i))) then 1 else 0
  exact sum_e3LinReplacementClauses constraint.predicate
    (fun i ↦ assignment (constraint.scope i))

/-- Replace every E3-Lin constraint by its four E3-Sat clauses. -/
def e3LinConstraintsToE3Sat {V : Type*}
    (constraints : Multiset (CSPConstraint maxE3LinTemplate V)) :
    Multiset (CSPConstraint maxE3SatTemplate V) :=
  constraints.bind e3LinConstraintClauses

@[simp] theorem card_e3LinConstraintsToE3Sat {V : Type*}
    (constraints : Multiset (CSPConstraint maxE3LinTemplate V)) :
    (e3LinConstraintsToE3Sat constraints).card = 4 * constraints.card := by
  induction constraints using Multiset.induction_on with
  | empty => simp [e3LinConstraintsToE3Sat]
  | @cons constraint constraints ih =>
      simp [e3LinConstraintsToE3Sat]
      omega

/-- O'Donnell, Exercise 7.28(a): the four-clause replacement of an E3-Lin instance. -/
def e3LinToE3Sat {V : Type*}
    (P : CSPInstance maxE3LinTemplate V) : CSPInstance maxE3SatTemplate V where
  constraints := e3LinConstraintsToE3Sat P.constraints
  constraints_nonempty := by
    intro hzero
    have hcard := congrArg Multiset.card hzero
    simp only [card_e3LinConstraintsToE3Sat, Multiset.card_zero] at hcard
    have : P.constraints.card = 0 := by omega
    exact P.constraints_nonempty (Multiset.card_eq_zero.mp this)
  participates := by
    intro variableName
    obtain ⟨constraint, hconstraint, hscope⟩ := P.participates variableName
    refine ⟨e3LinConstraintToE3Sat constraint 0, ?_, ?_⟩
    · rw [e3LinConstraintsToE3Sat, Multiset.mem_bind]
      exact ⟨constraint, hconstraint, by
        simp [e3LinConstraintClauses]⟩
    · exact hscope

private theorem satisfiedCount_e3LinConstraintsToE3Sat
    {V : Type*}
    (constraints : Multiset (CSPConstraint maxE3LinTemplate V))
    (assignment : V → Bool) :
    ((e3LinConstraintsToE3Sat constraints).map fun c ↦
      c.satisfiedIndicator assignment).sum =
      3 * constraints.card +
        (constraints.map fun c ↦ c.satisfiedIndicator
          (fun variableName ↦ boolF₂Equiv (assignment variableName))).sum := by
  induction constraints using Multiset.induction_on with
  | empty => simp [e3LinConstraintsToE3Sat]
  | @cons constraint constraints ih =>
      simp only [e3LinConstraintsToE3Sat, Multiset.cons_bind, Multiset.map_add,
        Multiset.sum_add, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      rw [sum_satisfiedIndicator_e3LinConstraintClauses]
      change (3 + constraint.satisfiedIndicator
          (fun variableName ↦ boolF₂Equiv (assignment variableName))) +
          ((e3LinConstraintsToE3Sat constraints).map fun c ↦
            c.satisfiedIndicator assignment).sum = _
      rw [ih]
      omega

/-- Transport a Boolean assignment coordinatewise to `𝔽₂`. -/
def boolAssignmentToF₂ {V : Type*} (assignment : V → Bool) : V → 𝔽₂ :=
  fun variableName ↦ boolF₂Equiv (assignment variableName)

/-- Transport an `𝔽₂` assignment coordinatewise to Booleans. -/
def f₂AssignmentToBool {V : Type*} (assignment : V → 𝔽₂) : V → Bool :=
  fun variableName ↦ boolF₂Equiv.symm (assignment variableName)

@[simp] theorem boolAssignmentToF₂_f₂AssignmentToBool
    {V : Type*} (assignment : V → 𝔽₂) :
    boolAssignmentToF₂ (f₂AssignmentToBool assignment) = assignment := by
  funext variableName
  exact boolF₂Equiv.apply_symm_apply (assignment variableName)

@[simp] theorem f₂AssignmentToBool_boolAssignmentToF₂
    {V : Type*} (assignment : V → Bool) :
    f₂AssignmentToBool (boolAssignmentToF₂ assignment) = assignment := by
  funext variableName
  exact boolF₂Equiv.symm_apply_apply (assignment variableName)

/-- Exercise 7.28(a), normalized form: the four-clause replacement has value
`3/4 + value/4` on every corresponding assignment. -/
theorem value_e3LinToE3Sat
    {V : Type*} (P : CSPInstance maxE3LinTemplate V) (assignment : V → Bool) :
    (e3LinToE3Sat P).value assignment =
      3 / 4 + P.value (boolAssignmentToF₂ assignment) / 4 := by
  have hassignment :
      boolAssignmentToF₂ assignment =
        (fun variableName ↦ boolF₂Equiv (assignment variableName)) := rfl
  rw [hassignment]
  rw [CSPInstance.value, CSPInstance.value, CSPInstance.satisfiedCount,
    CSPInstance.satisfiedCount]
  simp only [e3LinToE3Sat]
  rw [satisfiedCount_e3LinConstraintsToE3Sat,
    card_e3LinConstraintsToE3Sat]
  have hcard : (P.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast (fun h ↦ P.constraints_nonempty (Multiset.card_eq_zero.mp h) :
      P.constraints.card ≠ 0)
  push_cast
  field_simp [hcard]

/-- Exercise 7.28(a), optimum form: the replacement preserves the exact affine relation between
the two optimum values. -/
theorem optimum_e3LinToE3Sat
    {V : Type*} [Finite V] (P : CSPInstance maxE3LinTemplate V) :
    (e3LinToE3Sat P).optimum = 3 / 4 + P.optimum / 4 := by
  apply le_antisymm
  · obtain ⟨assignment, hassignment⟩ :=
      (e3LinToE3Sat P).exists_value_eq_optimum
    rw [← hassignment, value_e3LinToE3Sat]
    gcongr
    exact P.value_le_optimum (boolAssignmentToF₂ assignment)
  · obtain ⟨assignment, hassignment⟩ := P.exists_value_eq_optimum
    calc
      3 / 4 + P.optimum / 4 =
          (e3LinToE3Sat P).value (f₂AssignmentToBool assignment) := by
        rw [value_e3LinToE3Sat,
          boolAssignmentToF₂_f₂AssignmentToBool, hassignment]
      _ ≤ (e3LinToE3Sat P).optimum :=
        (e3LinToE3Sat P).value_le_optimum _

/-- Exercise 7.28(b), output transfer: an E3-Sat solution of value at least `7/8 + δ`
induces an E3-Lin solution of value at least `1/2 + δ`. -/
theorem half_add_delta_le_e3LinValue_of_sevenEighths_add_delta_le
    {V : Type*} (P : CSPInstance maxE3LinTemplate V) (assignment : V → Bool)
    {δ : ℚ} (hδ : 0 ≤ δ)
    (hvalue : 7 / 8 + δ ≤ (e3LinToE3Sat P).value assignment) :
    1 / 2 + δ ≤ P.value (boolAssignmentToF₂ assignment) := by
  rw [value_e3LinToE3Sat] at hvalue
  linarith

/-- Exercise 7.28(b), trigger transfer: optimum at least `1-δ` for E3-Lin implies optimum at
least `1-δ` for its four-clause E3-Sat replacement. -/
theorem one_sub_delta_le_e3SatOptimum_of_e3Lin
    {V : Type*} [Finite V] (P : CSPInstance maxE3LinTemplate V)
    {δ : ℚ} (hδ : 0 ≤ δ) (hoptimum : 1 - δ ≤ P.optimum) :
    1 - δ ≤ (e3LinToE3Sat P).optimum := by
  rw [optimum_e3LinToE3Sat]
  linarith

/-- Apply an E3-Sat assignment algorithm to the four-clause replacement and reinterpret its
Boolean output as an `𝔽₂` assignment. -/
noncomputable def e3LinAlgorithmOfE3Sat {V : Type*}
    (algorithm : CSPInstance maxE3SatTemplate V → V → Bool) :
    CSPInstance maxE3LinTemplate V → V → 𝔽₂ :=
  fun P ↦ boolAssignmentToF₂ (algorithm (e3LinToE3Sat P))

/-- O'Donnell, Exercise 7.28(b), finite algorithmic form: an E3-Sat threshold algorithm with
parameters `(7/8+δ, 1-δ)` yields an E3-Lin threshold algorithm with parameters
`(1/2+δ, 1-δ)`. -/
theorem e3LinAlgorithmOfE3Sat_isApproximation
    {V : Type*} [Finite V] (algorithm : CSPInstance maxE3SatTemplate V → V → Bool)
    {δ : ℚ} (hδ : 0 ≤ δ)
    (halgorithm : ∀ Q : CSPInstance maxE3SatTemplate V,
      1 - δ ≤ Q.optimum → 7 / 8 + δ ≤ Q.value (algorithm Q)) :
    ∀ P : CSPInstance maxE3LinTemplate V,
      1 - δ ≤ P.optimum →
        1 / 2 + δ ≤ P.value (e3LinAlgorithmOfE3Sat algorithm P) := by
  intro P hoptimum
  apply half_add_delta_le_e3LinValue_of_sevenEighths_add_delta_le
    P (algorithm (e3LinToE3Sat P)) hδ
  exact halgorithm (e3LinToE3Sat P)
    (one_sub_delta_le_e3SatOptimum_of_e3Lin P hδ hoptimum)

/-- Encoding-specific polynomial-time witness for Exercise 7.28(b).  The finite value and optimum
fields are discharged by `value_e3LinToE3Sat` and `optimum_e3LinToE3Sat` once concrete codecs are
chosen; the two maps retain the actual CSLib polynomial-time certificates. -/
structure E3LinE3SatPolytimeAdapter
    (linProblem satProblem : EncodedMaximizationProblem) (δ : ℚ) where
  /-- Encode the four-clause replacement. -/
  reduceInstance : PolytimeMap
  /-- Reinterpret a Boolean assignment as an `𝔽₂` assignment. -/
  recoverAssignment : PolytimeMap
  /-- Well-formed E3-Lin instances map to well-formed E3-Sat instances. -/
  mapsInstance : ∀ input, input ∈ linProblem.instances →
    reduceInstance input ∈ satProblem.instances
  /-- Recovered feasible assignments remain feasible. -/
  recoversFeasible : ∀ input, input ∈ linProblem.instances → ∀ solution,
    satProblem.Feasible (reduceInstance input) solution →
      linProblem.Feasible input (recoverAssignment solution)
  /-- The completeness trigger is preserved by the four-clause replacement. -/
  transfersOptimum : ∀ input, input ∈ linProblem.instances →
    1 - δ ≤ linProblem.optimum input →
      1 - δ ≤ satProblem.optimum (reduceInstance input)
  /-- The E3-Sat output threshold transfers to the stated E3-Lin threshold. -/
  transfersValue : ∀ input, input ∈ linProblem.instances → ∀ solution,
    7 / 8 + δ ≤ satProblem.value (reduceInstance input) solution →
      1 / 2 + δ ≤ linProblem.value input (recoverAssignment solution)

namespace E3LinE3SatPolytimeAdapter

/-- Exercise 7.28(b) at the CSLib boundary: composing the two certified maps with an encoded
E3-Sat approximation gives the encoded E3-Lin approximation. -/
theorem transferApproximation
    {linProblem satProblem : EncodedMaximizationProblem} {δ : ℚ}
    (adapter : E3LinE3SatPolytimeAdapter linProblem satProblem δ)
    (algorithm : PolytimeMap)
    (halgorithm : algorithm.IsThresholdApproximation
      satProblem (7 / 8 + δ) (1 - δ)) :
    PolytimeMap.IsThresholdApproximation
      ((adapter.recoverAssignment.comp algorithm).comp adapter.reduceInstance)
      linProblem (1 / 2 + δ) (1 - δ) := by
  intro input hinput
  have htarget := halgorithm (adapter.reduceInstance input)
    (adapter.mapsInstance input hinput)
  constructor
  · exact adapter.recoversFeasible input hinput (algorithm (adapter.reduceInstance input))
      htarget.1
  · intro hoptimum
    exact adapter.transfersValue input hinput (algorithm (adapter.reduceInstance input))
      (htarget.2 (adapter.transfersOptimum input hinput hoptimum))

end E3LinE3SatPolytimeAdapter

/-! ## Exercise 7.28(c): predicate replacement for dictator tests -/

/-- The four sign triples whose coordinate product is one. -/
def evenSignTriple (clause : Fin 4) : Fin 3 → Sign :=
  ![![(1 : Sign), 1, 1], ![(1 : Sign), -1, -1],
    ![(-1 : Sign), 1, -1], ![(-1 : Sign), -1, 1]] clause

/-- The four sign assignments falsifying the equation `y₀y₁y₂=b`. -/
def e3LinFalsifyingSign (b : Sign) (clause : Fin 4) (i : Fin 3) : Sign :=
  if i = 0 then -b * evenSignTriple clause i else evenSignTriple clause i

/-- A three-literal E3-Sat clause over the sign alphabet; its unique falsifying assignment is
the supplied sign vector. -/
abbrev e3SatSignClause (falsifying : Fin 3 → Sign) : SignPredicate where
  arity := 3
  accepts values := decide
    (values 0 ≠ falsifying 0 ∨ values 1 ≠ falsifying 1 ∨
      values 2 ≠ falsifying 2)

/-- The finite sign-domain E3-Sat predicate family. -/
def maxE3SatSignPredicates : Set SignPredicate :=
  Set.range e3SatSignClause

theorem maxE3SatSignPredicates_finite : maxE3SatSignPredicates.Finite :=
  Set.finite_range e3SatSignClause

/-- The pointwise four-clause identity underlying Exercise 7.28(c). -/
theorem sum_e3SatSignReplacementClauses (b : Sign) (values : Fin 3 → Sign) :
    (∑ clause : Fin 4,
      if (e3SatSignClause (e3LinFalsifyingSign b clause)).accepts values
        then (1 : ℝ) else 0) =
      3 + if (e3LinPredicate b).accepts values then (1 : ℝ) else 0 := by
  rw [Fin.sum_univ_four]
  rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or (values 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (values 1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (values 2) with h2 | h2 <;>
          norm_num [e3SatSignClause, e3LinFalsifyingSign,
            evenSignTriple, e3LinPredicate, h0, h1, h2,
            Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail] <;>
          simp_all [e3LinPredicate] <;> norm_num

/-- Averaging the four replacement clauses transforms randomized predicate value by the affine
map `v ↦ 3/4 + v/4`. -/
theorem expect_e3SatSignClause_randomizedValue
    (b : Sign) (μ : Fin 3 → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    (𝔼 clause : Fin 4,
      (e3SatSignClause (e3LinFalsifyingSign b clause)).randomizedValue μ hμ) =
      3 / 4 + (e3LinPredicate b).randomizedValue μ hμ / 4 := by
  change (𝔼 clause : Fin 4,
      pmfExpectation
        (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
        (fun values ↦
          if (e3SatSignClause (e3LinFalsifyingSign b clause)).accepts values
            then (1 : ℝ) else 0)) =
    3 / 4 +
      pmfExpectation
        (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
        (fun values ↦ if decide (values 0 * values 1 * values 2 = b)
          then (1 : ℝ) else 0) / 4
  let p : Fin 3 → PMF Sign := fun i ↦ signPMFOfMean (μ i) (hμ i)
  rw [fintypeExpectation_pmfExpectation_comm]
  change pmfExpectation (independentProductPMF p)
      (fun values ↦ 𝔼 clause : Fin 4,
        if (e3SatSignClause (e3LinFalsifyingSign b clause)).accepts values
          then (1 : ℝ) else 0) = _
  have hpointwise : (fun values : Fin 3 → Sign ↦
      𝔼 clause : Fin 4,
        if (e3SatSignClause (e3LinFalsifyingSign b clause)).accepts values
          then (1 : ℝ) else 0) =
      fun values ↦ 3 / 4 +
        (if decide (values 0 * values 1 * values 2 = b)
          then (1 : ℝ) else 0) / 4 := by
    funext values
    rw [Fintype.expect_eq_sum_div_card, sum_e3SatSignReplacementClauses]
    simp only [e3LinPredicate]
    norm_num
    ring
  rw [hpointwise, pmfExpectation_add, pmfExpectation_const]
  rw [show (fun values : Fin 3 → Sign ↦
      (if decide (values 0 * values 1 * values 2 = b)
        then (1 : ℝ) else 0) / 4) =
      fun values ↦ (1 / 4 : ℝ) *
        (if decide (values 0 * values 1 * values 2 = b)
          then (1 : ℝ) else 0) by
      funext values
      ring]
  rw [pmfExpectation_const_mul]
  ring

/-- An E3-Lin tester with its right-hand side and three queries exposed in the data. -/
structure E3LinSignTester (n : ℕ) where
  /-- Finite seed type. -/
  Seed : Type
  /-- Finiteness of the seed type. -/
  seedFintype : Fintype Seed
  /-- Seed distribution. -/
  seedLaw : PMF Seed
  /-- Equation right-hand side selected by a seed. -/
  rhs : Seed → Sign
  /-- Three queries selected by a seed. -/
  queries : Seed → Fin 3 → {−1,1}^[n]

attribute [instance] E3LinSignTester.seedFintype

namespace E3LinSignTester

/-- Forget the exposed E3-Lin presentation and obtain the general tester interface. -/
def toSignTester {n : ℕ} (T : E3LinSignTester n) : SignTester n where
  Seed := T.Seed
  seedFintype := T.seedFintype
  seedLaw := T.seedLaw
  check seed :=
    { predicate := e3LinPredicate (T.rhs seed)
      queries := T.queries seed }

/-- Replace each E3-Lin check by a uniformly selected one of its four E3-Sat clauses. -/
noncomputable def toE3SatTester {n : ℕ} (T : E3LinSignTester n) : SignTester n where
  Seed := T.Seed × Fin 4
  seedFintype := inferInstance
  seedLaw := T.seedLaw.bind fun seed ↦
    (uniformPMF (Fin 4)).map fun clause ↦ (seed, clause)
  check seedClause :=
    { predicate := e3SatSignClause
        (e3LinFalsifyingSign (T.rhs seedClause.1) seedClause.2)
      queries := T.queries seedClause.1 }

theorem toE3SatTester_usesMaxE3Sat {n : ℕ} (T : E3LinSignTester n) :
    T.toE3SatTester.UsesPredicates maxE3SatSignPredicates := by
  rintro ⟨seed, clause⟩
  exact ⟨e3LinFalsifyingSign (T.rhs seed) clause, rfl⟩

/-- Tester acceptance obeys the same affine transformation as each predicate. -/
theorem acceptanceProbability_toE3SatTester {n : ℕ}
    (T : E3LinSignTester n) (f : BoundedCubeFunction n) :
    T.toE3SatTester.acceptanceProbability f =
      3 / 4 + T.toSignTester.acceptanceProbability f / 4 := by
  let seedValue : T.Seed → ℝ := fun seed ↦
    (e3LinPredicate (T.rhs seed)).randomizedValue
      (fun i ↦ f (T.queries seed i))
      (fun i ↦ f.mem_Icc (T.queries seed i))
  have hseed (seed : T.Seed) :
      pmfExpectation (uniformPMF (Fin 4))
          (fun clause ↦
            (T.toE3SatTester.check (seed, clause)).randomizedValue f) =
        3 / 4 + seedValue seed / 4 := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    let means : Fin 3 → ℝ := fun i ↦ f (T.queries seed i)
    let hmeans : ∀ i, means i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ f.mem_Icc (T.queries seed i)
    change (𝔼 clause : Fin 4,
        (e3SatSignClause (e3LinFalsifyingSign (T.rhs seed) clause)).randomizedValue
          means hmeans) =
      3 / 4 + seedValue seed / 4
    dsimp only [seedValue]
    change (𝔼 clause : Fin 4,
        (e3SatSignClause (e3LinFalsifyingSign (T.rhs seed) clause)).randomizedValue
          means hmeans) =
      3 / 4 +
        (e3LinPredicate (T.rhs seed)).randomizedValue
          means hmeans / 4
    exact expect_e3SatSignClause_randomizedValue _ means hmeans
  rw [SignTester.acceptanceProbability, toE3SatTester, pmfExpectation_bind]
  simp_rw [pmfExpectation_map, Function.comp_def]
  change pmfExpectation T.seedLaw
      (fun seed ↦ pmfExpectation (uniformPMF (Fin 4))
        (fun clause ↦
          (T.toE3SatTester.check (seed, clause)).randomizedValue f)) = _
  rw [show (fun seed : T.Seed ↦
      pmfExpectation (uniformPMF (Fin 4))
        (fun clause ↦
          (T.toE3SatTester.check (seed, clause)).randomizedValue f)) =
      fun seed ↦ 3 / 4 +
        seedValue seed / 4 by
      funext seed
      exact hseed seed]
  rw [show (fun seed : T.Seed ↦
      3 / 4 + seedValue seed / 4) =
      fun seed ↦ (3 / 4 : ℝ) + (1 / 4) *
        seedValue seed by
      funext seed
      ring]
  rw [pmfExpectation_add, pmfExpectation_const, pmfExpectation_const_mul]
  rw [show T.toSignTester.acceptanceProbability f =
      pmfExpectation T.seedLaw seedValue by
    rfl]
  ring

end E3LinSignTester

/-- Affine rescaling of the soundness error in the four-clause test. -/
noncomputable def e3SatReplacementError (error : ℝ → ℝ) (ε : ℝ) : ℝ :=
  error ε / 4

/-- O'Donnell, Exercise 7.28(c), exact affine form: an `(α,β)` E3-Lin test gives an
`(3/4+α/4, 3/4+β/4)` E3-Sat test. -/
theorem e3LinDictatorTest_to_e3Sat_affine
    {α β : ℝ} {error : ℝ → ℝ}
    (T : (n : ℕ) → 0 < n → E3LinSignTester n)
    (h : IsDictatorVsNoNotablesTest maxE3LinPredicates α β error
      (fun n hn ↦ (T n hn).toSignTester)) :
    IsDictatorVsNoNotablesTest maxE3SatSignPredicates
      (3 / 4 + α / 4) (3 / 4 + β / 4) (e3SatReplacementError error)
      (fun n hn ↦ (T n hn).toE3SatTester) := by
  refine
    { predicateSet_finite := maxE3SatSignPredicates_finite
      alpha_pos := by linarith [h.alpha_pos]
      alpha_lt_beta := by linarith [h.alpha_lt_beta]
      beta_le_one := by linarith [h.beta_le_one]
      error_mem_Icc := ?_
      error_tendsto_zero := ?_
      usesPredicates := ?_
      dictator_complete := ?_
      noNotables_sound := ?_ }
  · intro ε hε
    have herr := h.error_mem_Icc ε hε
    change error ε / 4 ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num at * <;> nlinarith
  · change Filter.Tendsto (fun ε ↦ error ε / 4)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)
    simpa only [zero_div] using h.error_tendsto_zero.div_const (4 : ℝ)
  · intro n hn
    exact (T n hn).toE3SatTester_usesMaxE3Sat
  · intro n hn i
    rw [(T n hn).acceptanceProbability_toE3SatTester]
    have hdictator := h.dictator_complete n hn i
    linarith
  · intro n hn ε hε f hsmall
    rw [(T n hn).acceptanceProbability_toE3SatTester]
    have hsound := h.noNotables_sound n hn ε hε f hsmall
    dsimp [e3SatReplacementError]
    linarith

/-- O'Donnell, Exercise 7.28(c), book parameters: when the retained completeness parameter is
strictly above `3/4+α/4`, the affine E3-Sat test may be stated as a
`(3/4+α/4,β)` test. -/
theorem e3LinDictatorTest_to_e3Sat
    {α β : ℝ} {error : ℝ → ℝ}
    (T : (n : ℕ) → 0 < n → E3LinSignTester n)
    (h : IsDictatorVsNoNotablesTest maxE3LinPredicates α β error
      (fun n hn ↦ (T n hn).toSignTester))
    (hgap : 3 / 4 + α / 4 < β) :
    IsDictatorVsNoNotablesTest maxE3SatSignPredicates
      (3 / 4 + α / 4) β (e3SatReplacementError error)
      (fun n hn ↦ (T n hn).toE3SatTester) := by
  have haffine := e3LinDictatorTest_to_e3Sat_affine T h
  refine
    { predicateSet_finite := haffine.predicateSet_finite
      alpha_pos := haffine.alpha_pos
      alpha_lt_beta := hgap
      beta_le_one := h.beta_le_one
      error_mem_Icc := haffine.error_mem_Icc
      error_tendsto_zero := haffine.error_tendsto_zero
      usesPredicates := haffine.usesPredicates
      dictator_complete := ?_
      noNotables_sound := haffine.noNotables_sound }
  intro n hn i
  have hcomplete := haffine.dictator_complete n hn i
  have hβ : β ≤ 3 / 4 + β / 4 := by linarith [h.beta_le_one]
  exact hβ.trans hcomplete

end FABL
