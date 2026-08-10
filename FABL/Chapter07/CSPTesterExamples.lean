/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter01.BLR
public import FABL.Chapter01.CubeCardinality
public import FABL.Chapter07.CSP
public import FABL.Chapter07.PCPPConstructions

/-!
# Tester instances as constraint systems

Book item: Example 7.29.

The common predicate template below consists of affine equations over `𝔽₂` with at most three
distinct variables.  Example 7.15 and BLR are transported to that template through explicit
injective scopes; repeated BLR queries are cancelled before the CSP constraint is formed.
-/

open Finset Function
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

universe u

variable {m n : ℕ} {V : Type u}

/-! ## Affine equations of arity at most three -/

/-- An affine equation over `𝔽₂` with at most three distinct variables. -/
structure MaxThreeLinPredicate where
  /-- Number of variables occurring in the equation. -/
  arityIndex : Fin 4
  /-- Right-hand side of the equation. -/
  rhs : 𝔽₂
deriving DecidableEq, Fintype

/-- The mixed-arity Max-3-Lin template used by Example 7.29. -/
def maxAtMostThreeLinTemplate : CSPTemplate 𝔽₂ where
  Predicate := MaxThreeLinPredicate
  arity predicate := predicate.arityIndex
  eval predicate values := decide (∑ i, values i = predicate.rhs)

@[simp] theorem maxAtMostThreeLinTemplate_arity
    (predicate : MaxThreeLinPredicate) :
    maxAtMostThreeLinTemplate.arity predicate = predicate.arityIndex := rfl

@[simp] theorem maxArity_maxAtMostThreeLinTemplate :
    maxAtMostThreeLinTemplate.maxArity = 3 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro predicate _
    change predicate.arityIndex.val ≤ 3
    have := predicate.arityIndex.isLt
    omega
  · let predicate : MaxThreeLinPredicate := ⟨⟨3, by omega⟩, 0⟩
    unfold CSPTemplate.maxArity
    exact Finset.le_sup (f := maxAtMostThreeLinTemplate.arity)
      (Finset.mem_univ predicate)

/-- In characteristic two, a three-term homogeneous equation is the corresponding affine
equation solved for its final variable. -/
theorem f₂_add_add_eq_zero_iff_eq_add (a b c : 𝔽₂) :
    a + b + c = 0 ↔ c = a + b := by
  constructor
  · intro h
    have hc : c = -(a + b) := eq_neg_of_add_eq_zero_right h
    simpa only [ZMod.neg_eq_self_mod_two] using hc
  · intro h
    rw [h]
    simpa only [ZMod.neg_eq_self_mod_two] using neg_add_cancel (a + b)

/-! ## Example 7.15 as Max-3-Lin -/

/-- The `2(m+2)-1` input-and-proof variables of Example 7.15. -/
abbrev OddWeightPartialSumVariable (m : ℕ) := Fin (m + 2) ⊕ Fin (m + 1)

/-- Predicate selected by an endpoint or recurrence check of Example 7.15. -/
def oddWeightPartialSumCSPPredicate (seed : OddWeightPartialSumCheckSeed m) :
    MaxThreeLinPredicate :=
  match seed with
  | Sum.inl false => ⟨⟨3, by omega⟩, 0⟩
  | Sum.inl true => ⟨⟨1, by omega⟩, 1⟩
  | Sum.inr _ => ⟨⟨3, by omega⟩, 0⟩

/-- The three distinct variables in the first partial-sum equation. -/
def oddWeightPartialSumFirstCSPScope (m : ℕ) :
    Fin 3 ↪ OddWeightPartialSumVariable m where
  toFun := ![Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, Sum.inr ⟨0, by omega⟩]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij ⊢

/-- The single variable in the final partial-sum equation. -/
def oddWeightPartialSumFinalCSPScope (m : ℕ) :
    Fin 1 ↪ OddWeightPartialSumVariable m where
  toFun _ := Sum.inr (Fin.last m)
  inj' i j _ := Fin.eq_of_val_eq (by omega)

/-- The three distinct variables in one recurrence equation. -/
def oddWeightPartialSumStepCSPScope (k : Fin m) :
    Fin 3 ↪ OddWeightPartialSumVariable m where
  toFun := ![Sum.inr k.castSucc, Sum.inl ⟨k.1 + 2, by omega⟩, Sum.inr k.succ]
  inj' := by
    have hne : k.castSucc ≠ k.succ := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- The distinct variables used by an endpoint or recurrence equation of Example 7.15. -/
def oddWeightPartialSumCSPScope (seed : OddWeightPartialSumCheckSeed m) :
    Fin (maxAtMostThreeLinTemplate.arity (oddWeightPartialSumCSPPredicate seed)) ↪
      OddWeightPartialSumVariable m :=
  match seed with
  | Sum.inl false => oddWeightPartialSumFirstCSPScope m
  | Sum.inl true => oddWeightPartialSumFinalCSPScope m
  | Sum.inr k => oddWeightPartialSumStepCSPScope k

/-- The uniform constraint tester underlying Example 7.15. -/
noncomputable def oddWeightPartialSumUniformStringTester (m : ℕ) :
    UniformStringTester maxAtMostThreeLinTemplate (OddWeightPartialSumVariable m) where
  Seed := OddWeightPartialSumCheckSeed m
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  predicate := oddWeightPartialSumCSPPredicate
  scope := oddWeightPartialSumCSPScope
  covers := by
    intro v
    cases v with
    | inl inputIndex =>
      refine Fin.cases ?_ (fun tail ↦ ?_) inputIndex
      · refine ⟨Sum.inl false, ?_⟩
        change Sum.inl (0 : Fin (m + 2)) ∈
          Set.range (oddWeightPartialSumFirstCSPScope m)
        exact ⟨0, rfl⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) tail
        · refine ⟨Sum.inl false, ?_⟩
          change Sum.inl (1 : Fin (m + 2)) ∈
            Set.range (oddWeightPartialSumFirstCSPScope m)
          exact ⟨1, rfl⟩
        · refine ⟨Sum.inr k, ?_⟩
          change Sum.inl (Fin.succ (Fin.succ k)) ∈
            Set.range (oddWeightPartialSumStepCSPScope k)
          exact ⟨1, rfl⟩
    | inr proofIndex =>
      refine Fin.cases ?_ (fun k ↦ ?_) proofIndex
      · refine ⟨Sum.inl false, ?_⟩
        change Sum.inr (0 : Fin (m + 1)) ∈
          Set.range (oddWeightPartialSumFirstCSPScope m)
        exact ⟨2, rfl⟩
      · refine ⟨Sum.inr k, ?_⟩
        change Sum.inr k.succ ∈ Set.range (oddWeightPartialSumStepCSPScope k)
        exact ⟨2, rfl⟩

/-- Interpret an input and proof as the `𝔽₂` assignment used by the Max-3-Lin instance. -/
def oddWeightPartialSumCSPAssignment
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    OddWeightPartialSumVariable m → 𝔽₂
  | Sum.inl i => pcppBoolF₂Equiv (w i)
  | Sum.inr i => pcppBoolF₂Equiv (proof i)

/-- Every Max-3-Lin constraint is exactly the corresponding endpoint or recurrence check. -/
theorem oddWeightPartialSumCSPPredicate_eval
    (seed : OddWeightPartialSumCheckSeed m)
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    maxAtMostThreeLinTemplate.eval (oddWeightPartialSumCSPPredicate seed)
        (oddWeightPartialSumCSPAssignment w proof ∘ oddWeightPartialSumCSPScope seed) =
      decide (OddWeightPartialSumCheckHolds seed w proof) := by
  rcases seed with seed | k
  · cases seed
    · change decide ((∑ i : Fin 3,
          oddWeightPartialSumCSPAssignment w proof
            (oddWeightPartialSumFirstCSPScope m i)) = 0) =
        decide (pcppBoolF₂Equiv (proof 0) =
          pcppBoolF₂Equiv (w 0) + pcppBoolF₂Equiv (w 1))
      simp [Fin.sum_univ_three, oddWeightPartialSumFirstCSPScope,
        oddWeightPartialSumCSPAssignment, f₂_add_add_eq_zero_iff_eq_add]
    · change decide ((∑ i : Fin 1,
          oddWeightPartialSumCSPAssignment w proof
            (oddWeightPartialSumFinalCSPScope m i)) = 1) =
        decide (pcppBoolF₂Equiv (proof (Fin.last m)) = 1)
      simp [oddWeightPartialSumFinalCSPScope,
        oddWeightPartialSumCSPAssignment]
  · change decide ((∑ i : Fin 3,
        oddWeightPartialSumCSPAssignment w proof
          (oddWeightPartialSumStepCSPScope k i)) = 0) =
      decide (pcppBoolF₂Equiv (proof k.succ) =
        pcppBoolF₂Equiv (proof k.castSucc) +
          pcppBoolF₂Equiv (w ⟨k.1 + 2, by omega⟩))
    simp [Fin.sum_univ_three, oddWeightPartialSumStepCSPScope,
      oddWeightPartialSumCSPAssignment, f₂_add_add_eq_zero_iff_eq_add]

/-- The CSP attached to Example 7.15 has exactly `2n-1` variables when `n=m+2`. -/
theorem card_oddWeightPartialSumVariable (m : ℕ) :
    Fintype.card (OddWeightPartialSumVariable m) = 2 * (m + 2) - 1 := by
  simp [OddWeightPartialSumVariable]
  omega

/-- Enumerating Example 7.15's checks produces a Max-3-Lin instance with the same value. -/
theorem oddWeightPartialSumUniformStringTester_acceptance_eq_value
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    (oddWeightPartialSumUniformStringTester m).acceptance
        (oddWeightPartialSumCSPAssignment w proof) =
      (oddWeightPartialSumUniformStringTester m).toCSPInstance.value
        (oddWeightPartialSumCSPAssignment w proof) :=
  UniformStringTester.acceptance_eq_value _ _

/-- The uniform CSP acceptance integrand is exactly the PCPP's endpoint/recurrence predicate. -/
theorem oddWeightPartialSumUniformStringTester_acceptance_eq_expect
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    (oddWeightPartialSumUniformStringTester m).acceptance
        (oddWeightPartialSumCSPAssignment w proof) =
      𝔼 seed : OddWeightPartialSumCheckSeed m,
        if OddWeightPartialSumCheckHolds seed w proof then (1 : ℚ) else 0 := by
  classical
  unfold UniformStringTester.acceptance
  change (𝔼 seed : OddWeightPartialSumCheckSeed m,
      if maxAtMostThreeLinTemplate.eval (oddWeightPartialSumCSPPredicate seed)
          (oddWeightPartialSumCSPAssignment w proof ∘
            oddWeightPartialSumCSPScope seed) then (1 : ℚ) else 0) = _
  apply Finset.expect_congr rfl
  intro seed _
  rw [oddWeightPartialSumCSPPredicate_eval]
  simp

/-! ## BLR as Max-3-Lin -/

/-- The three BLR query positions before repeated variables are cancelled. -/
def blrQueryTriple (x y : F₂Cube n) : Fin 3 → F₂Cube n :=
  ![x, y, x + y]

/-- Exactly the cases in which the three BLR query positions are not distinct. -/
def BLRQueriesCollide (x y : F₂Cube n) : Prop :=
  x = 0 ∨ y = 0 ∨ x = y

noncomputable instance blrQueriesCollideDecidable (x y : F₂Cube n) :
    Decidable (BLRQueriesCollide x y) := Classical.propDecidable _

instance blrAcceptsDecidable (f : F₂Cube n → 𝔽₂) (x y : F₂Cube n) :
    Decidable (blrAccepts f x y) := by
  unfold blrAccepts
  infer_instance

/-- Cancellation leaves only the truth-table variable at zero in every collision case. -/
def blrZeroCSPScope (n : ℕ) : Fin 1 ↪ F₂Cube n where
  toFun _ := 0
  inj' i j _ := Fin.eq_of_val_eq (by omega)

@[simp] theorem blrZeroCSPScope_apply (i : Fin 1) :
    blrZeroCSPScope n i = 0 := rfl

/-- In the noncollision case, the three original BLR queries form an injective scope. -/
def blrDistinctCSPScope (x y : F₂Cube n) (h : ¬ BLRQueriesCollide x y) :
    Fin 3 ↪ F₂Cube n where
  toFun := blrQueryTriple x y
  inj' := by
    have hx : x ≠ 0 := fun hx ↦ h (Or.inl hx)
    have hy : y ≠ 0 := fun hy ↦ h (Or.inr (Or.inl hy))
    have hxy : x ≠ y := fun hxy ↦ h (Or.inr (Or.inr hxy))
    have hxsum : x ≠ x + y := by
      intro heq
      have hcancel : (0 : F₂Cube n) = y :=
        add_left_cancel (show x + 0 = x + y by simpa using heq)
      exact hy hcancel.symm
    have hysum : y ≠ x + y := by
      intro heq
      have hcancel : (0 : F₂Cube n) = x :=
        add_left_cancel (show y + 0 = y + x by simpa [add_comm] using heq)
      exact hx hcancel.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [blrQueryTriple, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]

@[simp] theorem blrDistinctCSPScope_zero
    (x y : F₂Cube n) (h : ¬ BLRQueriesCollide x y) :
    blrDistinctCSPScope x y h 0 = x := rfl

@[simp] theorem blrDistinctCSPScope_one
    (x y : F₂Cube n) (h : ¬ BLRQueriesCollide x y) :
    blrDistinctCSPScope x y h 1 = y := rfl

@[simp] theorem blrDistinctCSPScope_two
    (x y : F₂Cube n) (h : ¬ BLRQueriesCollide x y) :
    blrDistinctCSPScope x y h 2 = x + y := rfl

/-- The injective affine constraint obtained by cancelling repeated BLR query variables. -/
noncomputable def blrCSPConstraint (x y : F₂Cube n) :
    CSPConstraint maxAtMostThreeLinTemplate (F₂Cube n) := by
  classical
  by_cases h : BLRQueriesCollide x y
  · exact { predicate := ⟨⟨1, by omega⟩, 0⟩, scope := blrZeroCSPScope n }
  · exact { predicate := ⟨⟨3, by omega⟩, 0⟩, scope := blrDistinctCSPScope x y h }

/-- Predicate selected after BLR collision cancellation. -/
noncomputable def blrCSPPredicate (x y : F₂Cube n) : MaxThreeLinPredicate :=
  (blrCSPConstraint x y).predicate

/-- Injective scope selected after BLR collision cancellation. -/
noncomputable def blrCSPScope (x y : F₂Cube n) :
    Fin (maxAtMostThreeLinTemplate.arity (blrCSPPredicate x y)) ↪ F₂Cube n :=
  (blrCSPConstraint x y).scope

theorem blrCSPConstraint_eq_zero_of_collision {x y : F₂Cube n}
    (h : BLRQueriesCollide x y) :
    blrCSPConstraint x y =
      { predicate := ⟨⟨1, by omega⟩, 0⟩, scope := blrZeroCSPScope n } := by
  simp [blrCSPConstraint, h]

theorem blrCSPConstraint_eq_distinct_of_not_collision {x y : F₂Cube n}
    (h : ¬ BLRQueriesCollide x y) :
    blrCSPConstraint x y =
      { predicate := ⟨⟨3, by omega⟩, 0⟩, scope := blrDistinctCSPScope x y h } := by
  simp [blrCSPConstraint, h]

/-- Every element of `𝔽₂` is its own additive inverse. -/
theorem f₂_add_self (a : 𝔽₂) : a + a = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using neg_add_cancel a

/-- Every vector over `𝔽₂` is its own additive inverse. -/
theorem f₂Cube_add_self (x : F₂Cube n) : x + x = 0 := by
  ext i
  exact f₂_add_self (x i)

/-- Evaluate one affine constraint on an assignment.  Packaging the dependent predicate/scope
pair behind this total function makes cancellation compositional. -/
def maxAtMostThreeLinConstraintEval
    (constraint : CSPConstraint maxAtMostThreeLinTemplate V)
    (assignment : V → 𝔽₂) : Bool :=
  maxAtMostThreeLinTemplate.eval constraint.predicate
    (assignment ∘ constraint.scope)

/-- Evaluating the cancelled injective constraint is equivalent to the original BLR equation. -/
theorem blrCSPPredicate_eval (f : F₂Cube n → 𝔽₂) (x y : F₂Cube n) :
    maxAtMostThreeLinTemplate.eval (blrCSPPredicate x y)
        (f ∘ blrCSPScope x y) = decide (blrAccepts f x y) := by
  classical
  change maxAtMostThreeLinConstraintEval (blrCSPConstraint x y) f =
    decide (blrAccepts f x y)
  by_cases hx : x = 0
  · subst x
    have hcoll : BLRQueriesCollide (0 : F₂Cube n) y := Or.inl rfl
    rw [blrCSPConstraint_eq_zero_of_collision hcoll]
    simp only [maxAtMostThreeLinConstraintEval, maxAtMostThreeLinTemplate]
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_one]
    change decide (f 0 = 0) = decide (blrAccepts f 0 y)
    simp [blrAccepts]
  by_cases hy : y = 0
  · subst y
    have hcoll : BLRQueriesCollide x (0 : F₂Cube n) := Or.inr (Or.inl rfl)
    rw [blrCSPConstraint_eq_zero_of_collision hcoll]
    simp only [maxAtMostThreeLinConstraintEval, maxAtMostThreeLinTemplate]
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_one]
    change decide (f 0 = 0) = decide (blrAccepts f x 0)
    simp [blrAccepts]
  by_cases hxy : x = y
  · subst y
    have hcoll : BLRQueriesCollide x x := Or.inr (Or.inr rfl)
    rw [blrCSPConstraint_eq_zero_of_collision hcoll]
    simp only [maxAtMostThreeLinConstraintEval, maxAtMostThreeLinTemplate]
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_one]
    change decide (f 0 = 0) = decide (blrAccepts f x x)
    apply Bool.decide_congr
    unfold blrAccepts
    rw [show x + x = 0 from f₂Cube_add_self x]
    rw [show f x + f x = 0 from f₂_add_self (f x)]
    simp [eq_comm]
  · have hdistinct : ¬ BLRQueriesCollide x y := by
      simp [BLRQueriesCollide, hx, hy, hxy]
    rw [blrCSPConstraint_eq_distinct_of_not_collision hdistinct]
    simp only [maxAtMostThreeLinConstraintEval, maxAtMostThreeLinTemplate]
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_three]
    change decide (f x + f y + f (x + y) = 0) =
      decide (blrAccepts f x y)
    apply Bool.decide_congr
    simpa [blrAccepts, eq_comm] using
      f₂_add_add_eq_zero_iff_eq_add (f x) (f y) (f (x + y))

/-- A coordinate basis vector in `𝔽₂ⁿ`. -/
def f₂CoordinateVector (i : Fin n) : F₂Cube n :=
  fun j ↦ if j = i then 1 else 0

@[simp] theorem f₂CoordinateVector_apply_self (i : Fin n) :
    f₂CoordinateVector i i = 1 := by
  simp [f₂CoordinateVector]

theorem f₂CoordinateVector_ne_zero (i : Fin n) : f₂CoordinateVector i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp at hi

theorem f₂CoordinateVector_ne_of_ne {i j : Fin n} (hij : i ≠ j) :
    f₂CoordinateVector i ≠ f₂CoordinateVector j := by
  intro h
  have hi := congrFun h i
  simp [f₂CoordinateVector, hij] at hi

/-- For `n≥2`, cancellation still leaves every truth-table variable in some BLR constraint. -/
noncomputable def blrUniformStringTester (n : ℕ) (hn : 2 ≤ n) :
    UniformStringTester maxAtMostThreeLinTemplate (F₂Cube n) where
  Seed := F₂Cube n × F₂Cube n
  fintypeSeed := inferInstance
  nonemptySeed := inferInstance
  predicate seed := blrCSPPredicate seed.1 seed.2
  scope seed := blrCSPScope seed.1 seed.2
  covers := by
    intro z
    by_cases hz : z = 0
    · subst z
      refine ⟨(0, 0), ?_⟩
      change (0 : F₂Cube n) ∈ Set.range (blrCSPConstraint 0 0).scope
      have hcoll : BLRQueriesCollide (0 : F₂Cube n) 0 := Or.inl rfl
      rw [blrCSPConstraint_eq_zero_of_collision hcoll]
      change (0 : F₂Cube n) ∈ Set.range (blrZeroCSPScope n)
      exact ⟨0, rfl⟩
    · let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨1, by omega⟩
      let e₀ := f₂CoordinateVector i₀
      let e₁ := f₂CoordinateVector i₁
      let y := if z = e₀ then e₁ else e₀
      have hi : i₀ ≠ i₁ := by
        exact ne_of_lt (show i₀ < i₁ by simp [i₀, i₁])
      have he₀ : e₀ ≠ 0 := f₂CoordinateVector_ne_zero i₀
      have he₁ : e₁ ≠ 0 := f₂CoordinateVector_ne_zero i₁
      have he : e₀ ≠ e₁ := f₂CoordinateVector_ne_of_ne hi
      have hy : y ≠ 0 := by
        by_cases hze : z = e₀ <;> simp [y, hze, he₀, he₁]
      have hzy : z ≠ y := by
        by_cases hze : z = e₀
        · simp [y, hze, he]
        · simp [y, hze]
      have hdistinct : ¬ BLRQueriesCollide z y := by
        simp [BLRQueriesCollide, hz, hy, hzy]
      refine ⟨(z, y), ?_⟩
      change z ∈ Set.range (blrCSPConstraint z y).scope
      rw [blrCSPConstraint_eq_distinct_of_not_collision hdistinct]
      change z ∈ Set.range (blrDistinctCSPScope z y hdistinct)
      exact ⟨0, rfl⟩

/-- The BLR CSP has one truth-table variable for each point of `𝔽₂ⁿ`. -/
theorem card_blrTruthTableVariables (n : ℕ) :
    Fintype.card (F₂Cube n) = 2 ^ n := card_f₂Cube n

/-- The cancelled BLR tester's acceptance is exactly its Max-3-Lin instance value. -/
theorem blrUniformStringTester_acceptance_eq_value
    (hn : 2 ≤ n) (f : F₂Cube n → 𝔽₂) :
    (blrUniformStringTester n hn).acceptance f =
      (blrUniformStringTester n hn).toCSPInstance.value f :=
  UniformStringTester.acceptance_eq_value _ _

/-- The finite uniform acceptance integrand of the CSP is the named BLR acceptance predicate. -/
theorem blrUniformStringTester_acceptance_eq_expect
    (hn : 2 ≤ n) (f : F₂Cube n → 𝔽₂) :
    (blrUniformStringTester n hn).acceptance f =
      𝔼 x : F₂Cube n, 𝔼 y : F₂Cube n,
        if blrAccepts f x y then (1 : ℚ) else 0 := by
  classical
  unfold UniformStringTester.acceptance
  change (𝔼 seed : F₂Cube n × F₂Cube n,
      if maxAtMostThreeLinTemplate.eval (blrCSPPredicate seed.1 seed.2)
          (f ∘ blrCSPScope seed.1 seed.2) then (1 : ℚ) else 0) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  rw [blrCSPPredicate_eval]
  simp

end FABL
