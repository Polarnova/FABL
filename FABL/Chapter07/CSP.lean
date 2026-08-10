/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter01.FunctionsAsMultilinearPolynomials
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Combinatorics.Optimization.ValuedCSP

/-!
# Constraint satisfaction problems

Book items: Example 7.21, Definitions 7.22, 7.24, 7.26, 7.28, the tester--CSP
correspondence following Definition 7.28, and Proposition 7.36.

A predicate is represented by a member of a finite type. Constraints use embeddings as scopes,
so the book's requirement that the variables in a scope be distinct is intrinsic. The underlying
Mathlib `ValuedCSP` assigns cost zero to a satisfied predicate and cost one to an unsatisfied one;
the book's maximized value is the complementary normalized cost.
-/

open Finset Function
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

universe u v

/-! ## Definitions 7.22 and 7.24 -/

/-- O'Donnell, Definition 7.22: a finite family of predicates over a domain `D`.

Using a finite index type avoids imposing decidable equality on dependent function values while
still presenting exactly a finite collection of predicate types. -/
structure CSPTemplate (D : Type u) where
  /-- Names of the allowed predicates. -/
  Predicate : Type v
  /-- The predicate family is finite. -/
  [fintypePredicate : Fintype Predicate]
  /-- Arity of an allowed predicate. -/
  arity : Predicate → ℕ
  /-- Evaluation of an allowed predicate; `true` means that the constraint is satisfied. -/
  eval : (p : Predicate) → (Fin (arity p) → D) → Bool

attribute [instance] CSPTemplate.fintypePredicate

namespace CSPTemplate

variable {D : Type u} (Ψ : CSPTemplate D)

/-- Maximum arity of the predicates in a finite CSP template. -/
def maxArity : ℕ :=
  Finset.univ.sup Ψ.arity

/-- The zero-one cost complementary to a CSP predicate. -/
def unsatisfiedCost (p : Ψ.Predicate) (x : Fin (Ψ.arity p) → D) : ℕ :=
  if Ψ.eval p x then 0 else 1

/-- The Mathlib valued-CSP template obtained by charging one for an unsatisfied constraint. -/
def toValuedCSP : ValuedCSP D ℕ :=
  {f | ∃ p : Ψ.Predicate, f = ⟨Ψ.arity p, Ψ.unsatisfiedCost p⟩}

theorem maxArity_eq_of_forall_arity_eq [Nonempty Ψ.Predicate] {r : ℕ}
    (h : ∀ p, Ψ.arity p = r) : Ψ.maxArity = r := by
  classical
  apply le_antisymm
  · exact Finset.sup_le fun p _ ↦ (h p).le
  · obtain ⟨p⟩ := ‹Nonempty Ψ.Predicate›
    simpa [maxArity, h] using
      (Finset.le_sup (f := Ψ.arity) (Finset.mem_univ p))

end CSPTemplate

/-- One constraint of a Max-CSP instance. Its embedding-valued scope makes repeated variables
unrepresentable. -/
structure CSPConstraint {D : Type u} (Ψ : CSPTemplate D) (V : Type v) where
  /-- Predicate applied by this constraint. -/
  predicate : Ψ.Predicate
  /-- Ordered tuple of pairwise-distinct variables. -/
  scope : Fin (Ψ.arity predicate) ↪ V

namespace CSPConstraint

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}

/-- An assignment satisfies a constraint when its predicate evaluates to true. -/
def Satisfied (c : CSPConstraint Ψ V) (assignment : V → D) : Prop :=
  Ψ.eval c.predicate (assignment ∘ c.scope) = true

/-- Indicator of a satisfied constraint. -/
def satisfiedIndicator (c : CSPConstraint Ψ V) (assignment : V → D) : ℕ :=
  if Ψ.eval c.predicate (assignment ∘ c.scope) then 1 else 0

/-- Indicator of an unsatisfied constraint. -/
def unsatisfiedIndicator (c : CSPConstraint Ψ V) (assignment : V → D) : ℕ :=
  if Ψ.eval c.predicate (assignment ∘ c.scope) then 0 else 1

/-- Interpret a book constraint as a term of Mathlib's cost-minimizing `ValuedCSP`. -/
def toValuedTerm (c : CSPConstraint Ψ V) : Ψ.toValuedCSP.Term V where
  n := Ψ.arity c.predicate
  f := Ψ.unsatisfiedCost c.predicate
  inΓ := ⟨c.predicate, rfl⟩
  app := c.scope

@[simp] theorem evalSolution_toValuedTerm
    (c : CSPConstraint Ψ V) (assignment : V → D) :
    c.toValuedTerm.evalSolution assignment = c.unsatisfiedIndicator assignment := by
  simp [ValuedCSP.Term.evalSolution, toValuedTerm, CSPTemplate.unsatisfiedCost,
    unsatisfiedIndicator]

theorem satisfiedIndicator_add_unsatisfiedIndicator
    (c : CSPConstraint Ψ V) (assignment : V → D) :
    c.satisfiedIndicator assignment + c.unsatisfiedIndicator assignment = 1 := by
  by_cases h : Ψ.eval c.predicate (assignment ∘ c.scope) <;>
    simp [satisfiedIndicator, unsatisfiedIndicator, h]

end CSPConstraint

/-- O'Donnell, Definition 7.24: a nonempty multiset of constraints in which every declared
variable participates. -/
structure CSPInstance {D : Type u} (Ψ : CSPTemplate D) (V : Type v) where
  /-- Constraint multiset; multiplicity records integer weights. -/
  constraints : Multiset (CSPConstraint Ψ V)
  /-- Normalized value requires at least one constraint. -/
  constraints_nonempty : constraints ≠ 0
  /-- Every declared variable occurs in some constraint scope. -/
  participates : ∀ variableName : V, ∃ constraint ∈ constraints,
    variableName ∈ Set.range constraint.scope

namespace CSPInstance

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}

/-- The underlying Mathlib valued-CSP instance. -/
def toValuedInstance (P : CSPInstance Ψ V) : Ψ.toValuedCSP.Instance V :=
  P.constraints.map CSPConstraint.toValuedTerm

/-- Number of satisfied constraints, including multiplicity. -/
def satisfiedCount (P : CSPInstance Ψ V) (assignment : V → D) : ℕ :=
  (P.constraints.map fun c ↦ c.satisfiedIndicator assignment).sum

/-- Number of unsatisfied constraints, expressed through Mathlib's `ValuedCSP` evaluator. -/
def unsatisfiedCost (P : CSPInstance Ψ V) (assignment : V → D) : ℕ :=
  P.toValuedInstance.evalSolution assignment

theorem unsatisfiedCost_eq_sum (P : CSPInstance Ψ V) (assignment : V → D) :
    P.unsatisfiedCost assignment =
      (P.constraints.map fun c ↦ c.unsatisfiedIndicator assignment).sum := by
  simp [unsatisfiedCost, toValuedInstance, ValuedCSP.Instance.evalSolution,
    Multiset.map_map]

private theorem sum_indicators_eq_card
    (constraints : Multiset (CSPConstraint Ψ V)) (assignment : V → D) :
    (constraints.map fun c ↦ c.satisfiedIndicator assignment).sum +
        (constraints.map fun c ↦ c.unsatisfiedIndicator assignment).sum = constraints.card := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons c constraints ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      have hc := c.satisfiedIndicator_add_unsatisfiedIndicator assignment
      omega

theorem satisfiedCount_add_unsatisfiedCost
    (P : CSPInstance Ψ V) (assignment : V → D) :
    P.satisfiedCount assignment + P.unsatisfiedCost assignment = P.constraints.card := by
  rw [unsatisfiedCost_eq_sum]
  exact sum_indicators_eq_card P.constraints assignment

/-- O'Donnell, Definition 7.26: the fraction of constraints satisfied by an assignment. -/
def value (P : CSPInstance Ψ V) (assignment : V → D) : ℚ :=
  (P.satisfiedCount assignment : ℚ) / P.constraints.card

theorem value_eq_one_sub_unsatisfiedCost_div
    (P : CSPInstance Ψ V) (assignment : V → D) :
    P.value assignment =
      1 - (P.unsatisfiedCost assignment : ℚ) / P.constraints.card := by
  have hcard : (P.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast (fun h ↦ P.constraints_nonempty (Multiset.card_eq_zero.mp h) :
      P.constraints.card ≠ 0)
  rw [value]
  apply (div_eq_iff hcard).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hcard]
  have hsum :
      (P.satisfiedCount assignment : ℚ) + P.unsatisfiedCost assignment =
        P.constraints.card := by
    exact_mod_cast P.satisfiedCount_add_unsatisfiedCost assignment
  linarith

theorem value_nonneg (P : CSPInstance Ψ V) (assignment : V → D) :
    0 ≤ P.value assignment := by
  exact div_nonneg (by positivity) (by positivity)

theorem value_le_one (P : CSPInstance Ψ V) (assignment : V → D) :
    P.value assignment ≤ 1 := by
  rw [P.value_eq_one_sub_unsatisfiedCost_div]
  exact sub_le_self _ (div_nonneg (by positivity) (by positivity))

/-- All constraints in an instance are satisfied by an assignment. -/
def FullySatisfied (P : CSPInstance Ψ V) (assignment : V → D) : Prop :=
  ∀ constraint ∈ P.constraints, constraint.Satisfied assignment

private theorem forall_satisfied_iff_sum_unsatisfied_eq_zero
    (constraints : Multiset (CSPConstraint Ψ V)) (assignment : V → D) :
    (∀ constraint ∈ constraints, constraint.Satisfied assignment) ↔
      (constraints.map fun c ↦ c.unsatisfiedIndicator assignment).sum = 0 := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons c constraints ih =>
      rw [Multiset.forall_mem_cons, Multiset.map_cons, Multiset.sum_cons,
        Nat.add_eq_zero_iff, ← ih]
      simp [CSPConstraint.unsatisfiedIndicator, CSPConstraint.Satisfied]

theorem fullySatisfied_iff_unsatisfiedCost_eq_zero
    (P : CSPInstance Ψ V) (assignment : V → D) :
    P.FullySatisfied assignment ↔ P.unsatisfiedCost assignment = 0 := by
  rw [unsatisfiedCost_eq_sum]
  exact forall_satisfied_iff_sum_unsatisfied_eq_zero P.constraints assignment

theorem value_eq_one_iff_fullySatisfied
    (P : CSPInstance Ψ V) (assignment : V → D) :
    P.value assignment = 1 ↔ P.FullySatisfied assignment := by
  have hcard : (P.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast (fun h ↦ P.constraints_nonempty (Multiset.card_eq_zero.mp h) :
      P.constraints.card ≠ 0)
  rw [P.value_eq_one_sub_unsatisfiedCost_div, sub_eq_self, div_eq_zero_iff]
  simp only [hcard, or_false]
  constructor
  · intro h
    apply (P.fullySatisfied_iff_unsatisfiedCost_eq_zero assignment).mpr
    exact_mod_cast h
  · intro h
    exact_mod_cast (P.fullySatisfied_iff_unsatisfiedCost_eq_zero assignment).mp h

section Optimum

variable [Finite D] [Nonempty D] [Finite V]

/-- A maximizing assignment, whose existence is supplied by finite extrema. -/
noncomputable def optimalAssignment (P : CSPInstance Ψ V) : V → D :=
  Classical.choose (Finite.exists_max P.value)

/-- O'Donnell, Definition 7.26: maximum value over all assignments. -/
noncomputable def optimum (P : CSPInstance Ψ V) : ℚ :=
  P.value P.optimalAssignment

theorem value_le_optimum (P : CSPInstance Ψ V) (assignment : V → D) :
    P.value assignment ≤ P.optimum :=
  Classical.choose_spec (Finite.exists_max P.value) assignment

theorem exists_value_eq_optimum (P : CSPInstance Ψ V) :
    ∃ assignment : V → D, P.value assignment = P.optimum :=
  ⟨P.optimalAssignment, rfl⟩

theorem optimum_nonneg (P : CSPInstance Ψ V) : 0 ≤ P.optimum :=
  P.value_nonneg P.optimalAssignment

theorem optimum_le_one (P : CSPInstance Ψ V) : P.optimum ≤ 1 :=
  P.value_le_one P.optimalAssignment

/-- An instance is satisfiable when its optimum value is one. -/
def Satisfiable (P : CSPInstance Ψ V) : Prop :=
  P.optimum = 1

theorem satisfiable_iff_exists_fullySatisfied (P : CSPInstance Ψ V) :
    P.Satisfiable ↔ ∃ assignment : V → D, P.FullySatisfied assignment := by
  constructor
  · intro h
    exact ⟨P.optimalAssignment,
      (P.value_eq_one_iff_fullySatisfied P.optimalAssignment).mp h⟩
  · rintro ⟨assignment, h⟩
    apply le_antisymm P.optimum_le_one
    rw [← (P.value_eq_one_iff_fullySatisfied assignment).mpr h]
    exact P.value_le_optimum assignment

end Optimum

end CSPInstance

/-! ## Finite uniform testers as CSP instances -/

/-- A finite uniform string tester whose queries are distinct and collectively cover its declared
variables. These are exactly the hypotheses needed for the tester-to-CSP direction under
Definition 7.24. -/
structure UniformStringTester {D : Type u} (Ψ : CSPTemplate D) (V : Type v) where
  /-- Uniform finite random seed. -/
  Seed : Type*
  /-- The seed space is finite. -/
  [fintypeSeed : Fintype Seed]
  /-- A uniform seed can be drawn. -/
  [nonemptySeed : Nonempty Seed]
  /-- Predicate selected by a seed. -/
  predicate : Seed → Ψ.Predicate
  /-- Ordered tuple of distinct queries selected by a seed. -/
  scope : (seed : Seed) → Fin (Ψ.arity (predicate seed)) ↪ V
  /-- Every declared string coordinate is queried for at least one seed. -/
  covers : ∀ variableName : V, ∃ seed, variableName ∈ Set.range (scope seed)

attribute [instance] UniformStringTester.fintypeSeed UniformStringTester.nonemptySeed

namespace UniformStringTester

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}

/-- Constraint selected by a tester seed. -/
def constraint (T : UniformStringTester Ψ V) (seed : T.Seed) : CSPConstraint Ψ V where
  predicate := T.predicate seed
  scope := T.scope seed

/-- Enumerating the uniform seeds produces a genuine CSP multiset, retaining duplicate
constraints when different seeds make the same test. -/
def toCSPInstance (T : UniformStringTester Ψ V) : CSPInstance Ψ V where
  constraints := (Finset.univ : Finset T.Seed).1.map T.constraint
  constraints_nonempty := by
    obtain ⟨seed⟩ := T.nonemptySeed
    intro h
    have hmem : T.constraint seed ∈
        (Finset.univ : Finset T.Seed).1.map T.constraint :=
      Multiset.mem_map.mpr ⟨seed, by simp, rfl⟩
    simp [h] at hmem
  participates := by
    intro variableName
    obtain ⟨seed, hseed⟩ := T.covers variableName
    exact ⟨T.constraint seed, Multiset.mem_map.mpr ⟨seed, by simp, rfl⟩, hseed⟩

/-- Acceptance probability of a finite uniform tester on a fixed assignment. -/
def acceptance (T : UniformStringTester Ψ V) (assignment : V → D) : ℚ :=
  𝔼 seed : T.Seed,
    if Ψ.eval (T.predicate seed) (assignment ∘ T.scope seed) then (1 : ℚ) else 0

/-- The tester's acceptance probability is exactly the value of its associated CSP assignment. -/
theorem acceptance_eq_value (T : UniformStringTester Ψ V) (assignment : V → D) :
    T.acceptance assignment = T.toCSPInstance.value assignment := by
  classical
  rw [acceptance, Fintype.expect_eq_sum_div_card]
  unfold CSPInstance.value CSPInstance.satisfiedCount toCSPInstance
  simp only [Multiset.map_map, Multiset.card_map]
  apply congrArg₂ (fun x y : ℚ ↦ x / y)
  · simp [CSPConstraint.satisfiedIndicator, constraint]
    rfl
  · rfl

end UniformStringTester

/-! ## Example 7.21 predicate families -/

/-- The single inequality predicate used by Max-Cut. -/
def maxCutTemplate : CSPTemplate Sign where
  Predicate := Unit
  arity _ := 2
  eval _ x := decide (x 0 ≠ x 1)

/-- The single inequality predicate used by Max-3-Coloring. -/
def maxThreeColoringTemplate : CSPTemplate (Fin 3) where
  Predicate := Unit
  arity _ := 2
  eval _ x := decide (x 0 ≠ x 1)

/-- The two possible right-hand sides of an exact three-variable equation over `𝔽₂`. -/
def maxE3LinTemplate : CSPTemplate 𝔽₂ where
  Predicate := 𝔽₂
  arity _ := 3
  eval rhs x := decide (x 0 + x 1 + x 2 = rhs)

/-- A three-literal disjunction, with one negation bit for each literal. -/
def e3SatPredicate (negated values : Fin 3 → Bool) : Bool :=
  (negated 0).xor (values 0) ||
    (negated 1).xor (values 1) ||
      (negated 2).xor (values 2)

/-- Flipping the coordinates selected by a literal-sign vector is a permutation of Boolean
assignments. -/
private def e3SatNegationEquiv (negated : Fin 3 → Bool) :
    (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun values i := (negated i).xor (values i)
  invFun values i := (negated i).xor (values i)
  left_inv values := by
    funext i
    change (negated i).xor ((negated i).xor (values i)) = values i
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  right_inv values := by
    funext i
    change (negated i).xor ((negated i).xor (values i)) = values i
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem expect_plainE3SatIndicator :
    (𝔼 values : Fin 3 → Bool,
      if values 0 || values 1 || values 2 then (1 : ℚ) else 0) = 7 / 8 := by
  norm_num [Fintype.expect_eq_sum_div_card]
  decide

/-- A uniformly random assignment satisfies each fixed exact-three-literal clause with
probability `7/8`. -/
theorem expect_e3SatPredicate (negated : Fin 3 → Bool) :
    (𝔼 values : Fin 3 → Bool,
      if e3SatPredicate negated values then (1 : ℚ) else 0) = 7 / 8 := by
  calc
    _ = 𝔼 values : Fin 3 → Bool,
        if values 0 || values 1 || values 2 then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (e3SatNegationEquiv negated)
      intro values
      rfl
    _ = 7 / 8 := expect_plainE3SatIndicator

/-- The eight exact-three-literal predicates used by Max-E3-Sat. -/
def maxE3SatTemplate : CSPTemplate Bool where
  Predicate := Fin 3 → Bool
  arity _ := 3
  eval := e3SatPredicate

/-- Split a Boolean assignment into the three coordinates of an E3-Sat constraint and all
remaining coordinates. -/
private noncomputable def e3SatScopeSplitEquiv {V : Type v} [Fintype V]
    (c : CSPConstraint maxE3SatTemplate V) :
    (V → Bool) ≃
      (Fin 3 → Bool) × ({variableName : V // variableName ∉ Set.range c.scope} → Bool) := by
  classical
  exact
    (Equiv.piEquivPiSubtypeProd (fun variableName ↦ variableName ∈ Set.range c.scope)
      (fun _ ↦ Bool)).trans
      (Equiv.prodCongr
        (Equiv.arrowCongr c.scope.toEquivRange.symm (Equiv.refl Bool))
        (Equiv.refl _))

private theorem e3SatScopeSplitEquiv_fst_apply {V : Type v} [Fintype V]
    (c : CSPConstraint maxE3SatTemplate V)
    (assignment : V → Bool) (i : Fin 3) :
    (e3SatScopeSplitEquiv c assignment).1 i = assignment (c.scope i) := by
  classical
  simp only [e3SatScopeSplitEquiv, Equiv.trans_apply,
    Equiv.piEquivPiSubtypeProd_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.arrowCongr_apply, Function.comp_apply]
  change assignment ↑(c.scope.toEquivRange.symm.symm i) = assignment (c.scope i)
  rw [Equiv.symm_symm, Function.Embedding.toEquivRange_apply]

/-- The expected satisfaction indicator of one E3-Sat constraint under a uniform assignment is
`7/8`. Distinctness of the three coordinates is supplied by the constraint's embedded scope. -/
theorem expect_satisfiedIndicator_maxE3Sat {V : Type v} [Fintype V] [DecidableEq V]
    (c : CSPConstraint maxE3SatTemplate V) :
    (𝔼 assignment : V → Bool, (c.satisfiedIndicator assignment : ℚ)) = 7 / 8 := by
  classical
  let R := {variableName : V // variableName ∉ Set.range c.scope}
  calc
    _ = 𝔼 pair : (Fin 3 → Bool) × (R → Bool),
        if e3SatPredicate c.predicate pair.1 then (1 : ℚ) else 0 := by
      apply Fintype.expect_equiv (e3SatScopeSplitEquiv c)
      intro assignment
      have hsplit : (e3SatScopeSplitEquiv c assignment).1 =
          fun i ↦ assignment (c.scope i) := by
        funext i
        exact e3SatScopeSplitEquiv_fst_apply c assignment i
      rw [hsplit]
      simp [CSPConstraint.satisfiedIndicator, maxE3SatTemplate, Function.comp_def]
    _ = 𝔼 values : Fin 3 → Bool, 𝔼 _rest : R → Bool,
        if e3SatPredicate c.predicate values then (1 : ℚ) else 0 := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 values : Fin 3 → Bool,
        if e3SatPredicate c.predicate values then (1 : ℚ) else 0 := by simp
    _ = 7 / 8 := expect_e3SatPredicate c.predicate

private theorem expect_satisfiedIndicators_maxE3Sat {V : Type v} [Fintype V]
    [DecidableEq V] (constraints : Multiset (CSPConstraint maxE3SatTemplate V)) :
    (𝔼 assignment : V → Bool,
      (((constraints.map fun c ↦ c.satisfiedIndicator assignment).sum : ℕ) : ℚ)) =
        (constraints.card : ℚ) * (7 / 8) := by
  induction constraints using Multiset.induction_on with
  | empty => simp
  | @cons c constraints ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
        Multiset.card_cons, Nat.cast_one]
      rw [Finset.expect_add_distrib, expect_satisfiedIndicator_maxE3Sat, ih]
      ring

/-- O'Donnell, Proposition 7.36: the expected value of an E3-Sat instance under a uniformly
random assignment is `7/8`. -/
theorem expect_value_maxE3Sat {V : Type v} [Fintype V] [DecidableEq V]
    (P : CSPInstance maxE3SatTemplate V) :
    (𝔼 assignment : V → Bool, P.value assignment) = 7 / 8 := by
  simp only [CSPInstance.value, CSPInstance.satisfiedCount]
  rw [← Finset.expect_div]
  rw [expect_satisfiedIndicators_maxE3Sat]
  have hcard : (P.constraints.card : ℚ) ≠ 0 := by
    exact_mod_cast (fun h ↦ P.constraints_nonempty (Multiset.card_eq_zero.mp h) :
      P.constraints.card ≠ 0)
  field_simp [hcard]

/-- In particular, every E3-Sat instance has an assignment satisfying at least a `7/8`
fraction of its constraints. -/
theorem seven_eighths_le_optimum_maxE3Sat {V : Type v} [Finite V]
    (P : CSPInstance maxE3SatTemplate V) : 7 / 8 ≤ P.optimum := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  rw [← expect_value_maxE3Sat P, Fintype.expect_eq_sum_div_card]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card (V → Bool))).2
  calc
    ∑ assignment : V → Bool, P.value assignment ≤
        ∑ _assignment : V → Bool, P.optimum := by
      exact Finset.sum_le_sum fun assignment _ ↦ P.value_le_optimum assignment
    _ = P.optimum * Fintype.card (V → Bool) := by
      simp [mul_comm]

/-- Predicate names for clauses of width one, two, or three. -/
abbrev MaxThreeSatPredicate := Σ n : Fin 3, Fin (n.1 + 1) → Bool

/-- Disjunction of a nonempty tuple of literals. -/
def maxThreeSatPredicateEval (p : MaxThreeSatPredicate)
    (values : Fin (p.1.1 + 1) → Bool) : Bool :=
  (List.ofFn fun i ↦ (p.2 i).xor (values i)).any id

/-- The fourteen width-at-most-three clause predicates used by Max-3-Sat. -/
def maxThreeSatTemplate : CSPTemplate Bool where
  Predicate := MaxThreeSatPredicate
  arity p := p.1.1 + 1
  eval := maxThreeSatPredicateEval

@[simp] theorem maxArity_maxCutTemplate : maxCutTemplate.maxArity = 2 := by
  simp [CSPTemplate.maxArity, maxCutTemplate]

@[simp] theorem maxArity_maxThreeColoringTemplate :
    maxThreeColoringTemplate.maxArity = 2 := by
  simp [CSPTemplate.maxArity, maxThreeColoringTemplate]

@[simp] theorem maxArity_maxE3LinTemplate : maxE3LinTemplate.maxArity = 3 := by
  have hp : Nonempty maxE3LinTemplate.Predicate := by
    change Nonempty 𝔽₂
    infer_instance
  letI := hp
  exact maxE3LinTemplate.maxArity_eq_of_forall_arity_eq fun _ ↦ rfl

@[simp] theorem maxArity_maxE3SatTemplate : maxE3SatTemplate.maxArity = 3 := by
  letI : Nonempty maxE3SatTemplate.Predicate := ⟨fun _ ↦ false⟩
  exact maxE3SatTemplate.maxArity_eq_of_forall_arity_eq fun _ ↦ rfl

end FABL
