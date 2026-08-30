/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas
public import FABL.Chapter08.BiasedAnalysis
public import FABL.Chapter08.RandomizedDecisionTreeComplexity
public import FABL.Chapter03.LearningTheory.LowDegree

/-!
# Decision-tree inequalities on finite product spaces

Book items: Theorem 8.66, Lemma 8.69, the OS and OSSS inequalities, the machine-independent
part of Remark 8.68, and Exercises 8.41, 8.44(a,c), 8.45, and 8.46.  Exercise 8.44(b), which
uses Midrijānis's external theorem, supplies no assumption to this module.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-! ## Lemma 8.69 -/

/-- Lemma 8.69 in its projection form.  The first term is the covariance of the independently
averaged coordinate restrictions appearing in the book. -/
theorem productCovariance_eq_projection_covariance_add_laplacian
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (j : Fin n) :
    productCovariance π f g =
      productCovariance π (coordinateProjection π j f) (coordinateProjection π j g) +
        productInner π n (productCoordinateLaplacian π j f)
          (productCoordinateLaplacian π j g) := by
  classical
  rw [B.covariance_eq_sum_fourierCoeff_mul,
    B.covariance_eq_sum_fourierCoeff_mul, B.plancherel]
  simp_rw [B.fourierCoeff_coordinateProjection,
    B.fourierCoeff_productCoordinateLaplacian]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha0 : a = B.zeroMultiIndex n
  · subst a
    simp [FiniteFourierBasis.zeroMultiIndex]
  · by_cases haj : a j = B.zeroIndex <;> simp [ha0, haj]

/-- Covariance is inner product minus the product of means. -/
theorem productCovariance_eq_inner_sub_mean_mul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f g : ProductL2 Ω n) :
    productCovariance π f g =
      productInner π n f g - productMean π f * productMean π g := by
  unfold productCovariance productInner pmfInner productMean
  rw [show (fun x ↦
      (f x - pmfExpectation (productProbabilityPMF π n) f) *
        (g x - pmfExpectation (productProbabilityPMF π n) g)) =
      (fun x ↦ f x * g x) +
        (-pmfExpectation (productProbabilityPMF π n) g) • f +
        (-pmfExpectation (productProbabilityPMF π n) f) • g +
        (fun _ ↦ pmfExpectation (productProbabilityPMF π n) f *
          pmfExpectation (productProbabilityPMF π n) g) by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring,
    pmfExpectation_add_fun, pmfExpectation_add_fun,
    pmfExpectation_add_fun, pmfExpectation_smul_fun,
    pmfExpectation_smul_fun, pmfExpectation_const]
  ring

/-- Average a two-variable finite function under two independent copies of `π`. -/
noncomputable def independentPairExpectation
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (h : Ω → Ω → ℝ) : ℝ :=
  pmfExpectation π fun ω ↦ pmfExpectation π fun ω' ↦ h ω ω'

/-- Covariance averaged over two independent coordinate restrictions. -/
noncomputable def restrictionCovarianceAverage
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f g : ProductL2 Ω n) (j : Fin n) : ℝ :=
  independentPairExpectation π fun ω ω' ↦
    productCovariance π
      (fun x ↦ f (replaceCoordinate x j ω))
      (fun x ↦ g (replaceCoordinate x j ω'))

/-- A finite expectation commutes with another finite expectation. -/
theorem pmfExpectation_comm
    {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (π : PMF Ω) (ν : PMF Ξ) (h : Ω → Ξ → ℝ) :
    pmfExpectation π (fun x ↦ pmfExpectation ν (h x)) =
      pmfExpectation ν (fun y ↦ pmfExpectation π (fun x ↦ h x y)) := by
  unfold pmfExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The independent restriction average in Lemma 8.69 equals covariance of coordinate
projections. -/
theorem restrictionCovarianceAverage_eq_projection_covariance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (j : Fin n) :
    restrictionCovarianceAverage π f g j =
      productCovariance π (coordinateProjection π j f) (coordinateProjection π j g) := by
  classical
  unfold restrictionCovarianceAverage independentPairExpectation
  simp_rw [productCovariance_eq_inner_sub_mean_mul]
  have hinner : pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
      productInner π n
        (fun x ↦ f (replaceCoordinate x j ω))
        (fun x ↦ g (replaceCoordinate x j ω')))) =
      productInner π n (coordinateProjection π j f) (coordinateProjection π j g) := by
    unfold productInner pmfInner
    calc
      pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
          pmfExpectation (productProbabilityPMF π n) (fun x ↦
            f (replaceCoordinate x j ω) * g (replaceCoordinate x j ω')))) =
          pmfExpectation π (fun ω ↦
            pmfExpectation (productProbabilityPMF π n) (fun x ↦
              pmfExpectation π (fun ω' ↦
                f (replaceCoordinate x j ω) * g (replaceCoordinate x j ω')))) := by
        apply congrArg (pmfExpectation π)
        funext ω
        exact pmfExpectation_comm π (productProbabilityPMF π n) _
      _ = pmfExpectation π (fun ω ↦
          pmfExpectation (productProbabilityPMF π n) (fun x ↦
            f (replaceCoordinate x j ω) * coordinateProjection π j g x)) := by
        apply congrArg (pmfExpectation π)
        funext ω
        apply congrArg (pmfExpectation (productProbabilityPMF π n))
        funext x
        rw [pmfExpectation_const_mul, ← coordinateProjection_apply]
      _ = pmfExpectation (productProbabilityPMF π n) (fun x ↦
          pmfExpectation π (fun ω ↦
            f (replaceCoordinate x j ω) * coordinateProjection π j g x)) :=
        pmfExpectation_comm π (productProbabilityPMF π n) _
      _ = pmfExpectation (productProbabilityPMF π n) (fun x ↦
          coordinateProjection π j f x * coordinateProjection π j g x) := by
        apply congrArg (pmfExpectation (productProbabilityPMF π n))
        funext x
        rw [pmfExpectation_mul_const, ← coordinateProjection_apply]
  have hfmean : pmfExpectation π (fun ω ↦
      productMean π (fun x ↦ f (replaceCoordinate x j ω))) = productMean π f := by
    unfold productMean
    calc
      pmfExpectation π (fun ω ↦ pmfExpectation (productProbabilityPMF π n)
          (fun x ↦ f (replaceCoordinate x j ω))) =
          pmfExpectation (productProbabilityPMF π n) (fun x ↦
            pmfExpectation π (fun ω ↦ f (replaceCoordinate x j ω))) :=
        pmfExpectation_comm π (productProbabilityPMF π n) _
      _ = productMean π (coordinateProjection π j f) := by
        unfold productMean
        apply congrArg (pmfExpectation (productProbabilityPMF π n))
        funext x
        exact (coordinateProjection_apply π j f x).symm
      _ = productMean π f := by
        unfold coordinateProjection
        exact B.productMean_projectOnCoordinates (Finset.univ.erase j) f
  have hgmean : pmfExpectation π (fun ω ↦
      productMean π (fun x ↦ g (replaceCoordinate x j ω))) = productMean π g := by
    unfold productMean
    calc
      pmfExpectation π (fun ω ↦ pmfExpectation (productProbabilityPMF π n)
          (fun x ↦ g (replaceCoordinate x j ω))) =
          pmfExpectation (productProbabilityPMF π n) (fun x ↦
            pmfExpectation π (fun ω ↦ g (replaceCoordinate x j ω))) :=
        pmfExpectation_comm π (productProbabilityPMF π n) _
      _ = productMean π (coordinateProjection π j g) := by
        unfold productMean
        apply congrArg (pmfExpectation (productProbabilityPMF π n))
        funext x
        exact (coordinateProjection_apply π j g x).symm
      _ = productMean π g := by
        unfold coordinateProjection
        exact B.productMean_projectOnCoordinates (Finset.univ.erase j) g
  have hmeanProduct : pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
      productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
        productMean π (fun x ↦ g (replaceCoordinate x j ω')))) =
      productMean π f * productMean π g := by
    calc
      pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
          productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
            productMean π (fun x ↦ g (replaceCoordinate x j ω')))) =
          pmfExpectation π (fun ω ↦
            productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
              productMean π g) := by
        apply congrArg (pmfExpectation π)
        funext ω
        rw [pmfExpectation_const_mul, hgmean]
      _ = productMean π f * productMean π g := by
        rw [pmfExpectation_mul_const, hfmean]
  change pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
      productInner π n
          (fun x ↦ f (replaceCoordinate x j ω))
          (fun x ↦ g (replaceCoordinate x j ω')) -
        productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
          productMean π (fun x ↦ g (replaceCoordinate x j ω')))) =
    productInner π n (coordinateProjection π j f) (coordinateProjection π j g) -
      productMean π (coordinateProjection π j f) *
        productMean π (coordinateProjection π j g)
  calc
    pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
        productInner π n
            (fun x ↦ f (replaceCoordinate x j ω))
            (fun x ↦ g (replaceCoordinate x j ω')) -
          productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
            productMean π (fun x ↦ g (replaceCoordinate x j ω')))) =
        pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
          productInner π n
            (fun x ↦ f (replaceCoordinate x j ω))
            (fun x ↦ g (replaceCoordinate x j ω')))) -
        pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
          productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
            productMean π (fun x ↦ g (replaceCoordinate x j ω')))) := by
      rw [show (fun ω ↦ pmfExpectation π (fun ω' ↦
          productInner π n
              (fun x ↦ f (replaceCoordinate x j ω))
              (fun x ↦ g (replaceCoordinate x j ω')) -
            productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
              productMean π (fun x ↦ g (replaceCoordinate x j ω')))) =
        (fun ω ↦ pmfExpectation π (fun ω' ↦
          productInner π n
            (fun x ↦ f (replaceCoordinate x j ω))
            (fun x ↦ g (replaceCoordinate x j ω')))) -
        (fun ω ↦ pmfExpectation π (fun ω' ↦
          productMean π (fun x ↦ f (replaceCoordinate x j ω)) *
            productMean π (fun x ↦ g (replaceCoordinate x j ω')))) by
        funext ω
        exact pmfExpectation_sub_general π _ _]
      exact pmfExpectation_sub_general π _ _
    _ = productInner π n (coordinateProjection π j f) (coordinateProjection π j g) -
        productMean π f * productMean π g := by rw [hinner, hmeanProduct]
    _ = productInner π n (coordinateProjection π j f) (coordinateProjection π j g) -
        productMean π (coordinateProjection π j f) *
          productMean π (coordinateProjection π j g) := by
      have hpf : productMean π (coordinateProjection π j f) = productMean π f := by
        unfold coordinateProjection
        exact B.productMean_projectOnCoordinates (Finset.univ.erase j) f
      have hpg : productMean π (coordinateProjection π j g) = productMean π g := by
        unfold coordinateProjection
        exact B.productMean_projectOnCoordinates (Finset.univ.erase j) g
      rw [hpf, hpg]

/-- Lemma 8.69 exactly in the book's independently restricted form. -/
theorem productCovariance_eq_restrictionAverage_add_laplacian
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (j : Fin n) :
    productCovariance π f g = restrictionCovarianceAverage π f g j +
      productInner π n (productCoordinateLaplacian π j f)
        (productCoordinateLaplacian π j g) := by
  rw [restrictionCovarianceAverage_eq_projection_covariance B]
  exact productCovariance_eq_projection_covariance_add_laplacian B f g j

/-! ## Deterministic query probabilities -/

namespace FiniteDecisionTree

variable {Ω α : Type*} {n : ℕ}

/-- A tree's trace is unchanged when two inputs agree on every still-available coordinate. -/
theorem queryTrace_eq_of_agreeOn {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) {x y : Fin n → Ω}
    (hxy : ∀ i ∈ available, x i = y i) :
    T.queryTrace x = T.queryTrace y := by
  induction T with
  | leaf value => rfl
  | @query available coordinate hcoordinate child ih =>
      have hcoord : x coordinate = y coordinate := hxy coordinate hcoordinate
      simp only [queryTrace, hcoord, List.cons.injEq, true_and]
      apply ih (y coordinate)
      intro i hi
      exact hxy i (Finset.mem_of_mem_erase hi)

/-- Evaluation is unchanged when two inputs agree on every available coordinate. -/
theorem eval_eq_of_agreeOn {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) {x y : Fin n → Ω}
    (hxy : ∀ i ∈ available, x i = y i) :
    T.eval x = T.eval y := by
  induction T with
  | leaf value => rfl
  | @query available coordinate hcoordinate child ih =>
      have hcoord : x coordinate = y coordinate := hxy coordinate hcoordinate
      simp only [eval, hcoord]
      apply ih (y coordinate)
      intro i hi
      exact hxy i (Finset.mem_of_mem_erase hi)

/-- A tree cannot query a coordinate absent from its available-coordinate index. -/
theorem not_queries_of_not_mem_available {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω)
    {i : Fin n} (hi : i ∉ available) :
    i ∉ T.queryTrace x := by
  intro htrace
  exact hi (T.queryTrace_subset_available x i htrace)

/-- Query behaviour of a tree is unchanged by replacing an unavailable coordinate. -/
theorem queries_replaceCoordinate_of_not_mem {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω)
    {j : Fin n} (hj : j ∉ available) (ω : Ω) (i : Fin n) :
    (i ∈ T.queryTrace (replaceCoordinate x j ω)) ↔ i ∈ T.queryTrace x := by
  rw [T.queryTrace_eq_of_agreeOn]
  intro k hk
  have hkj : k ≠ j := fun h ↦ hj (h ▸ hk)
  simp [replaceCoordinate, Function.update_of_ne hkj]

/-- Recursively defined probability that a deterministic tree queries coordinate `i`. -/
noncomputable def structuralQueryProbability [Fintype Ω]
    (π : PMF Ω) {available : Finset (Fin n)} :
    FiniteDecisionTree Ω α n available → Fin n → ℝ
  | .leaf _, _ => 0
  | .query coordinate _ child, i =>
      if i = coordinate then 1
      else pmfExpectation π fun ω ↦ structuralQueryProbability π (child ω) i

/-- Distributional query probability defined directly from the product input law. -/
noncomputable def deterministicQueryProbability [Fintype Ω]
    (π : PMF Ω) {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (i : Fin n) : ℝ :=
  productMean π fun x ↦ if i ∈ T.queryTrace x then 1 else 0

/-- Integrating a family along the coordinate chosen from the input is the same as first
integrating the coordinate, provided each section ignores that coordinate. -/
theorem productMean_diagonal_section
    [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    (j : Fin n) (h : Ω → ProductL2 Ω n)
    (hignore : ∀ ω x, h ω (replaceCoordinate x j ω) = h ω x) :
    productMean π (fun x ↦ h (x j) x) =
      pmfExpectation π (fun ω ↦ productMean π (h ω)) := by
  let diagonal : ProductL2 Ω n := fun x ↦ h (x j) x
  calc
    productMean π diagonal =
        productMean π (coordinateProjection π j diagonal) := by
      unfold coordinateProjection
      exact (B.productMean_projectOnCoordinates (Finset.univ.erase j) diagonal).symm
    _ = productMean π (fun x ↦ pmfExpectation π (fun ω ↦ h ω x)) := by
      apply congrArg (productMean π)
      funext x
      rw [coordinateProjection_apply]
      apply congrArg (pmfExpectation π)
      funext ω
      simp only [diagonal, replaceCoordinate, Function.update_self]
      exact hignore ω x
    _ = pmfExpectation π (fun ω ↦ productMean π (h ω)) := by
      unfold productMean
      exact (pmfExpectation_comm π (productProbabilityPMF π n)
        (fun ω x ↦ h ω x)).symm

/-- The recursive and product-law definitions of deterministic query probability agree. -/
theorem deterministicQueryProbability_eq_structural
    [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (i : Fin n) :
    deterministicQueryProbability π T i = structuralQueryProbability π T i := by
  induction T generalizing i with
  | leaf value =>
      simp only [deterministicQueryProbability, structuralQueryProbability,
        queryTrace, List.not_mem_nil, ↓reduceIte, productMean]
      exact pmfExpectation_const _ 0
  | @query available coordinate hcoordinate child ih =>
      by_cases hic : i = coordinate
      · subst i
        simp only [deterministicQueryProbability, structuralQueryProbability,
          queryTrace, List.mem_cons, true_or, ↓reduceIte, productMean]
        exact pmfExpectation_const _ 1
      · rw [structuralQueryProbability, if_neg hic]
        change productMean π (fun x ↦
          if i ∈ coordinate :: (child (x coordinate)).queryTrace x then 1 else 0) = _
        simp only [List.mem_cons, hic, false_or]
        let h : Ω → ProductL2 Ω n := fun ω x ↦
          if i ∈ (child ω).queryTrace x then 1 else 0
        calc
          productMean π (fun x ↦ if i ∈ (child (x coordinate)).queryTrace x
              then 1 else 0) = productMean π (fun x ↦ h (x coordinate) x) := rfl
          _ = pmfExpectation π (fun ω ↦ productMean π (h ω)) := by
            apply productMean_diagonal_section B coordinate h
            intro ω x
            have hiff := (child ω).queries_replaceCoordinate_of_not_mem x
              (Finset.notMem_erase coordinate available) ω i
            simp only [h]
            by_cases hi : i ∈ (child ω).queryTrace (replaceCoordinate x coordinate ω)
            · rw [if_pos hi, if_pos (hiff.mp hi)]
            · rw [if_neg hi, if_neg (fun hx ↦ hi (hiff.mpr hx))]
          _ = pmfExpectation π (fun ω ↦ structuralQueryProbability π (child ω) i) := by
            apply congrArg (pmfExpectation π)
            funext ω
            simpa [deterministicQueryProbability, h] using ih ω i

/-- A complete deterministic tree's structural query probability agrees with the indicator
expectation used by `RandomizedDecisionTree`. -/
theorem complete_structuralQueryProbability_eq
    [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    (T : FiniteAlphabetDecisionTree Ω α n) (i : Fin n) :
    structuralQueryProbability π T i =
      productMean π (fun x ↦ if T.Queries i x then 1 else 0) := by
  rw [← T.deterministicQueryProbability_eq_structural B]
  rfl

/-- Structural query probability is zero outside the available-coordinate set. -/
theorem structuralQueryProbability_eq_zero_of_not_mem [Fintype Ω]
    (π : PMF Ω) {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) {i : Fin n} (hi : i ∉ available) :
    structuralQueryProbability π T i = 0 := by
  induction T with
  | leaf value => rfl
  | @query available coordinate hcoordinate child ih =>
      rw [structuralQueryProbability, if_neg (fun hEq : i = coordinate ↦
        hi (hEq ▸ hcoordinate))]
      rw [show (fun ω ↦ structuralQueryProbability π (child ω) i) =
          (fun _ ↦ (0 : ℝ)) by
        funext ω
        exact ih ω (fun himem ↦ hi (Finset.mem_of_mem_erase himem)),
        pmfExpectation_const]

end FiniteDecisionTree

/-! ## Restriction identities used in the tree induction -/

/-- Fix one coordinate of a product-space function. -/
def fixProductCoordinate
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) (j : Fin n) (ω : Ω) :
    ProductL2 Ω n :=
  fun x ↦ f (replaceCoordinate x j ω)

/-- Averaging a fixed-coordinate restriction recovers the original product mean. -/
theorem pmfExpectation_productMean_fixProductCoordinate
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (j : Fin n) :
    pmfExpectation π (fun ω ↦ productMean π (fixProductCoordinate f j ω)) =
      productMean π f := by
  unfold fixProductCoordinate productMean
  calc
    pmfExpectation π (fun ω ↦ pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ f (replaceCoordinate x j ω))) =
        pmfExpectation (productProbabilityPMF π n) (fun x ↦
          pmfExpectation π (fun ω ↦ f (replaceCoordinate x j ω))) :=
      pmfExpectation_comm π (productProbabilityPMF π n) _
    _ = productMean π (coordinateProjection π j f) := by
      unfold productMean
      apply congrArg (pmfExpectation (productProbabilityPMF π n))
      funext x
      exact (coordinateProjection_apply π j f x).symm
    _ = productMean π f := by
      unfold coordinateProjection
      exact B.productMean_projectOnCoordinates (Finset.univ.erase j) f

/-- Fixing coordinate `j` commutes with projection in a distinct coordinate `i`. -/
theorem coordinateProjection_fixProductCoordinate
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) {i j : Fin n} (hij : i ≠ j) (ω : Ω) :
    coordinateProjection π i (fixProductCoordinate f j ω) =
      fixProductCoordinate (coordinateProjection π i f) j ω := by
  funext x
  unfold coordinateProjection projectOnCoordinates fixProductCoordinate
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext y
  congr 1
  funext k
  by_cases hkj : k = j
  · subst k
    simp [replaceCoordinate, mergeOnCoordinates, Ne.symm hij]
  · by_cases hki : k = i
    · subst k
      simp [replaceCoordinate, mergeOnCoordinates, hij]
    · simp [replaceCoordinate, mergeOnCoordinates, hkj, hki]

/-- Fixing `j` commutes with the coordinate-`i` Laplacian when `i ≠ j`. -/
theorem productCoordinateLaplacian_fixProductCoordinate
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) {i j : Fin n} (hij : i ≠ j) (ω : Ω) :
    productCoordinateLaplacian π i (fixProductCoordinate f j ω) =
      fixProductCoordinate (productCoordinateLaplacian π i f) j ω := by
  unfold productCoordinateLaplacian
  rw [coordinateProjection_fixProductCoordinate π f hij]
  rfl

/-- Averaging the influence of restrictions in a distinct coordinate recovers the original
influence. -/
theorem pmfExpectation_productInfluence_fixProductCoordinate
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (g : ProductL2 Ω n) {i j : Fin n} (hij : i ≠ j) :
    pmfExpectation π (fun ω ↦
      productInfluence π (fixProductCoordinate g j ω) i) =
      productInfluence π g i := by
  simp_rw [productInfluence, productCoordinateLaplacian_fixProductCoordinate π g hij]
  simp only [productInner, pmfInner_eq_expect]
  simp_rw [← pow_two]
  change pmfExpectation π (fun ω ↦ productMean π
      (fixProductCoordinate (fun x ↦ productCoordinateLaplacian π i g x ^ 2) j ω)) =
    productMean π (fun x ↦ productCoordinateLaplacian π i g x ^ 2)
  exact pmfExpectation_productMean_fixProductCoordinate B _ j

/-- A restriction of a sign-range function again has sign range. -/
theorem hasSignRange_fixProductCoordinate
    {Ω : Type*} {n : ℕ} {f : ProductL2 Ω n} (hf : HasSignRange f)
    (j : Fin n) (ω : Ω) :
    HasSignRange (fixProductCoordinate f j ω) :=
  fun _ ↦ hf _

/-- The cross Laplacian inner product can move the Laplacian from the first argument to the
second. -/
theorem FiniteFourierBasis.productInner_laplacian_laplacian_eq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (j : Fin n) :
    productInner π n (productCoordinateLaplacian π j f)
        (productCoordinateLaplacian π j g) =
      productInner π n f (productCoordinateLaplacian π j g) := by
  rw [B.plancherel, B.plancherel]
  simp_rw [B.fourierCoeff_productCoordinateLaplacian]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a j = B.zeroIndex <;> simp [ha]

/-- The root Laplacian term in the OSSS induction is at most the corresponding influence. -/
theorem FiniteFourierBasis.productInner_laplacian_laplacian_le_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (hf : HasSignRange f) (hg : HasSignRange g)
    (j : Fin n) :
    productInner π n (productCoordinateLaplacian π j f)
        (productCoordinateLaplacian π j g) ≤ productInfluence π g j := by
  rw [B.productInner_laplacian_laplacian_eq]
  calc
    productInner π n f (productCoordinateLaplacian π j g) ≤
        productMean π (fun x ↦ |productCoordinateLaplacian π j g x|) := by
      unfold productInner pmfInner productMean
      apply pmfExpectation_mono
      intro x
      rcases hf x with hx | hx <;> rw [hx]
      · simpa using neg_le_abs (productCoordinateLaplacian π j g x)
      · simpa using le_abs_self (productCoordinateLaplacian π j g x)
    _ = productLaplacianL1 π g j := rfl
    _ = productInfluence π g j :=
      B.productLaplacianL1_eq_influence_of_hasSignRange g hg j

/-! ## The OSSS inequality -/

/-- A constant first argument has zero covariance. -/
theorem productCovariance_const_left
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (c : ℝ) (g : ProductL2 Ω n) :
    productCovariance π (fun _ ↦ c) g = 0 := by
  unfold productCovariance productMean
  rw [pmfExpectation_const]
  simpa using pmfExpectation_const (productProbabilityPMF π n) 0

/-- Strong covariance form of OSSS for one deterministic tree. -/
theorem FiniteDecisionTree.osss_covariance_structural
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω ℝ n available)
    {f g : ProductL2 Ω n} (hT : T.Computes f)
    (hf : HasSignRange f) (hg : HasSignRange g) :
    productCovariance π f g ≤
      ∑ i, T.structuralQueryProbability π i * productInfluence π g i := by
  classical
  induction T generalizing f g with
  | leaf value =>
      have hfun : f = fun _ ↦ value := hT.symm
      rw [hfun, productCovariance_const_left]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by simp [FiniteDecisionTree.structuralQueryProbability])
          (productInfluence_nonneg π g i)
  | @query available coordinate hcoordinate child ih =>
      have hchild (ω : Ω) : (child ω).Computes (fixProductCoordinate f coordinate ω) := by
        funext x
        have hparent := congrFun hT (replaceCoordinate x coordinate ω)
        have heval : (child ω).eval x =
            (child ω).eval (replaceCoordinate x coordinate ω) := by
          apply (child ω).eval_eq_of_agreeOn
          intro i hi
          have hic : i ≠ coordinate := Finset.ne_of_mem_erase hi
          simp [replaceCoordinate, Function.update_of_ne hic]
        rw [heval]
        simpa [FiniteDecisionTree.eval, fixProductCoordinate, replaceCoordinate] using hparent
      have hrestricted : restrictionCovarianceAverage π f g coordinate ≤
          ∑ i, (if i = coordinate then 0 else
            (pmfExpectation π fun ω ↦
              (child ω).structuralQueryProbability π i) * productInfluence π g i) := by
        unfold restrictionCovarianceAverage independentPairExpectation
        calc
          pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
              productCovariance π (fixProductCoordinate f coordinate ω)
                (fixProductCoordinate g coordinate ω'))) ≤
              pmfExpectation π (fun ω ↦ pmfExpectation π (fun ω' ↦
                ∑ i, (child ω).structuralQueryProbability π i *
                  productInfluence π (fixProductCoordinate g coordinate ω') i)) := by
            apply pmfExpectation_mono
            intro ω
            apply pmfExpectation_mono
            intro ω'
            exact ih ω (hchild ω)
              (hasSignRange_fixProductCoordinate hf coordinate ω)
              (hasSignRange_fixProductCoordinate hg coordinate ω')
          _ = ∑ i, (if i = coordinate then 0 else
              (pmfExpectation π fun ω ↦
                (child ω).structuralQueryProbability π i) *
                  productInfluence π g i) := by
            simp_rw [pmfExpectation_sum]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hic : i = coordinate
            · subst i
              have hzero (ω : Ω) :
                  (child ω).structuralQueryProbability π coordinate = 0 :=
                (child ω).structuralQueryProbability_eq_zero_of_not_mem π
                  (Finset.notMem_erase coordinate available)
              simp_rw [hzero]
              simp only [zero_mul]
              rw [pmfExpectation_const, pmfExpectation_const]
              simp
            · simp_rw [pmfExpectation_const_mul]
              rw [pmfExpectation_productInfluence_fixProductCoordinate B g hic]
              rw [pmfExpectation_mul_const]
              simp [hic]
      rw [productCovariance_eq_restrictionAverage_add_laplacian B f g coordinate]
      have hlap := B.productInner_laplacian_laplacian_le_influence
        f g hf hg coordinate
      calc
        restrictionCovarianceAverage π f g coordinate +
            productInner π n (productCoordinateLaplacian π coordinate f)
              (productCoordinateLaplacian π coordinate g) ≤
            (∑ i, if i = coordinate then 0 else
              (pmfExpectation π fun ω ↦
                (child ω).structuralQueryProbability π i) *
                  productInfluence π g i) + productInfluence π g coordinate :=
          add_le_add hrestricted hlap
        _ = ∑ i, FiniteDecisionTree.structuralQueryProbability π
              (FiniteDecisionTree.query coordinate hcoordinate child) i *
                productInfluence π g i := by
          simp_rw [FiniteDecisionTree.structuralQueryProbability]
          simp only [ite_mul, one_mul]
          rw [Finset.sum_ite, Finset.sum_ite]
          have hone : (∑ x : Fin n with x = coordinate,
              productInfluence π g x) = productInfluence π g coordinate := by
            apply Finset.sum_eq_single coordinate
            · intro x hx hne
              have heq : x = coordinate := (Finset.mem_filter.mp hx).2
              exact (hne heq).elim
            · simp
          rw [hone]
          simp only [Finset.sum_const_zero, zero_add]
          ring

/-- Deterministic OSSS covariance bound using the distributional query probabilities. -/
theorem FiniteDecisionTree.osss_covariance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (T : FiniteAlphabetDecisionTree Ω ℝ n)
    {f g : ProductL2 Ω n} (hT : T.Computes f)
    (hf : HasSignRange f) (hg : HasSignRange g) :
    productCovariance π f g ≤
      ∑ i, T.deterministicQueryProbability π i * productInfluence π g i := by
  simpa only [T.deterministicQueryProbability_eq_structural B] using
    T.osss_covariance_structural B hT hf hg

/-- A randomized tree's query probability is the seed average of deterministic structural
query probabilities. -/
theorem RandomizedDecisionTree.queryProbability_eq_seed_structural
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {α : Type*} {n : ℕ}
    {f : (Fin n → Ω) → α} (T : RandomizedDecisionTree Ω α n f) (i : Fin n) :
    T.queryProbability π i =
      pmfExpectation T.seedLaw (fun seed ↦
        (T.tree seed).structuralQueryProbability π i) := by
  unfold RandomizedDecisionTree.queryProbability
  unfold RandomizedDecisionTree.queryProbabilityOnInput
  rw [pmfExpectation_comm]
  apply congrArg (pmfExpectation T.seedLaw)
  funext seed
  rw [← (T.tree seed).deterministicQueryProbability_eq_structural B]
  rfl

/-- OSSS in its stronger covariance form for the existing finite randomized-tree model. -/
theorem RandomizedDecisionTree.osss_covariance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) (g : ProductL2 Ω n) (hg : HasSignRange g) :
    productCovariance π f g ≤
      ∑ i, T.queryProbability π i * productInfluence π g i := by
  calc
    productCovariance π f g =
        pmfExpectation T.seedLaw (fun _ ↦ productCovariance π f g) :=
      (pmfExpectation_const _ _).symm
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦
        ∑ i, (T.tree seed).structuralQueryProbability π i *
          productInfluence π g i) := by
      apply pmfExpectation_mono
      intro seed
      exact (T.tree seed).osss_covariance_structural B (T.computes seed) hf hg
    _ = ∑ i, T.queryProbability π i * productInfluence π g i := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pmfExpectation_mul_const, T.queryProbability_eq_seed_structural B]

/-- Self-covariance is variance. -/
theorem productCovariance_self
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) :
    productCovariance π f f = productVariance π f := by
  unfold productCovariance productVariance
  congr 1
  funext x
  ring

/-- The OSSS inequality. -/
theorem RandomizedDecisionTree.osss
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) :
    productVariance π f ≤
      ∑ i, T.queryProbability π i * productInfluence π f i := by
  rw [← productCovariance_self]
  exact T.osss_covariance B hf f hf

/-! ## Consequences: maximum influence and revealment -/

/-- Maximum coordinate influence, with the empty-dimensional value defined as zero. -/
noncomputable def maximumProductInfluence
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (productInfluence π f)
  else 0

theorem maximumProductInfluence_nonneg
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) :
    0 ≤ maximumProductInfluence π f := by
  rw [maximumProductInfluence]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (productInfluence_nonneg π f i).trans
      (Finset.le_sup' (productInfluence π f) hi)
  · exact le_rfl

theorem productInfluence_le_maximum
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    productInfluence π f i ≤ maximumProductInfluence π f := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [maximumProductInfluence, dif_pos h]
  exact Finset.le_sup' (productInfluence π f) (Finset.mem_univ i)

/-- OSSS with all influences replaced by their maximum. -/
theorem RandomizedDecisionTree.variance_le_maxInfluence_mul_averageCost
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) :
    productVariance π f ≤ maximumProductInfluence π f * T.averageCost π := by
  calc
    productVariance π f ≤
        ∑ i, T.queryProbability π i * productInfluence π f i := T.osss B hf
    _ ≤ ∑ i, T.queryProbability π i * maximumProductInfluence π f := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (productInfluence_le_maximum π f i)
        (T.queryProbability_nonneg π i)
    _ = maximumProductInfluence π f * T.averageCost π := by
      rw [← Finset.sum_mul, T.sum_queryProbability_eq_averageCost]
      ring

/-- OSSS with all query probabilities replaced by revealment. -/
theorem RandomizedDecisionTree.variance_le_revealment_mul_totalInfluence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) :
    productVariance π f ≤ T.revealment π * productTotalInfluence π f := by
  calc
    productVariance π f ≤
        ∑ i, T.queryProbability π i * productInfluence π f i := T.osss B hf
    _ ≤ ∑ i, T.revealment π * productInfluence π f i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (T.queryProbability_le_revealment π i)
        (productInfluence_nonneg π f i)
    _ = T.revealment π * productTotalInfluence π f := by
      unfold productTotalInfluence
      rw [Finset.mul_sum]

/-- Exercise 8.44(a), for each computing randomized tree. -/
theorem RandomizedDecisionTree.variance_div_averageCost_le_maxInfluence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) (hcost : 0 < T.averageCost π) :
    productVariance π f / T.averageCost π ≤ maximumProductInfluence π f := by
  rw [div_le_iff₀ hcost]
  simpa [mul_comm] using T.variance_le_maxInfluence_mul_averageCost B hf

/-- Exercise 8.44(c), for each computing randomized tree. -/
theorem RandomizedDecisionTree.variance_div_revealment_le_totalInfluence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) (hreveal : 0 < T.revealment π) :
    productVariance π f / T.revealment π ≤ productTotalInfluence π f := by
  rw [div_le_iff₀ hreveal]
  simpa [mul_comm] using T.variance_le_revealment_mul_totalInfluence B hf

/-- Poincaré inequality on a finite product space. -/
theorem FiniteFourierBasis.productVariance_le_productTotalInfluence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productVariance π f ≤ productTotalInfluence π f := by
  rw [B.variance_eq_sum_sq_fourierCoeff,
    B.productTotalInfluence_eq_sum_order_mul_sq_fourierCoeff]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a = B.zeroMultiIndex n
  · subst a
    have hsupport : multiIndexSupport B.zeroIndex (B.zeroMultiIndex n) = ∅ := by
      ext i
      simp [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex]
    simp [hsupport, multiIndexOrder]
  · have hsupport : multiIndexSupport B.zeroIndex a ≠ ∅ := by
      intro hsupport
      apply ha
      funext i
      change a i = B.zeroIndex
      by_contra hai
      have hi : i ∈ multiIndexSupport B.zeroIndex a := by
        simp [multiIndexSupport, hai]
      rw [hsupport] at hi
      simp at hi
    have horder : 1 ≤ multiIndexOrder B.zeroIndex a := by
      rw [Nat.one_le_iff_ne_zero, multiIndexOrder, Finset.card_ne_zero]
      exact Finset.nonempty_iff_ne_empty.mpr hsupport
    rw [if_pos ha]
    have horderReal : (1 : ℝ) ≤ multiIndexOrder B.zeroIndex a := by
      exact_mod_cast horder
    nlinarith [sq_nonneg (B.fourierCoeff f a)]

/-! ## The OS score martingale -/

/-- Sum of standardized queried bits along a deterministic tree path. -/
noncomputable def FiniteDecisionTree.biasedQueryScore
    {α : Type*} {n : ℕ} (p : ℝ) {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign α n available) (x : SignCube n) : ℝ :=
  ∑ i ∈ T.querySet x, biasedStandardizedSign p (x i)

/-- A query score ignores every unavailable coordinate. -/
theorem FiniteDecisionTree.biasedQueryScore_replaceCoordinate_of_not_mem
    {α : Type*} {n : ℕ} (p : ℝ) {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign α n available) (x : SignCube n)
    {j : Fin n} (hj : j ∉ available) (ω : Sign) :
    T.biasedQueryScore p (replaceCoordinate x j ω) = T.biasedQueryScore p x := by
  unfold FiniteDecisionTree.biasedQueryScore
  have htrace := T.queryTrace_eq_of_agreeOn
    (x := replaceCoordinate x j ω) (y := x) (by
      intro i hi
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp [replaceCoordinate, Function.update_of_ne hij])
  have hset : T.querySet (replaceCoordinate x j ω) = T.querySet x := by
    unfold FiniteDecisionTree.querySet
    rw [htrace]
  rw [hset]
  apply Finset.sum_congr rfl
  intro i hi
  have hiAvail : i ∈ available :=
    T.queryTrace_subset_available x i (by simpa [FiniteDecisionTree.querySet] using hi)
  have hij : i ≠ j := fun h ↦ hj (h ▸ hiAvail)
  simp [replaceCoordinate, Function.update_of_ne hij]

/-- At a query node, the score is the root standardized bit plus the child score. -/
theorem FiniteDecisionTree.biasedQueryScore_query
    {α : Type*} {n : ℕ} (p : ℝ) {available : Finset (Fin n)}
    (coordinate : Fin n) (hcoordinate : coordinate ∈ available)
    (child : Sign → FiniteDecisionTree Sign α n (available.erase coordinate))
    (x : SignCube n) :
    (FiniteDecisionTree.query coordinate hcoordinate child).biasedQueryScore p x =
      biasedStandardizedSign p (x coordinate) +
        (child (x coordinate)).biasedQueryScore p x := by
  unfold FiniteDecisionTree.biasedQueryScore FiniteDecisionTree.querySet
  simp only [FiniteDecisionTree.queryTrace, List.toFinset_cons]
  rw [Finset.sum_insert]
  intro hmem
  exact (child (x coordinate)).not_queries_of_not_mem_available x
    (Finset.notMem_erase coordinate available) (by simpa using hmem)

/-- The OS query score is centered. -/
theorem FiniteDecisionTree.productMean_biasedQueryScore
    {α : Type*} {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign α n available) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) (T.biasedQueryScore p) = 0 := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  induction T with
  | leaf value =>
      unfold productMean
      change pmfExpectation (productProbabilityPMF law n) (fun _ ↦ (0 : ℝ)) = 0
      exact pmfExpectation_const _ 0
  | @query available coordinate hcoordinate child ih =>
      let h : Sign → ProductL2 Sign n := fun ω x ↦
        biasedStandardizedSign p ω + (child ω).biasedQueryScore p x
      rw [show (FiniteDecisionTree.query coordinate hcoordinate child).biasedQueryScore p =
          fun x ↦ h (x coordinate) x by
        funext x
        exact FiniteDecisionTree.biasedQueryScore_query p coordinate hcoordinate child x]
      calc
        productMean law (fun x ↦ h (x coordinate) x) =
            pmfExpectation law (fun ω ↦ productMean law (h ω)) := by
          apply FiniteDecisionTree.productMean_diagonal_section B coordinate h
          intro ω x
          simp only [h]
          rw [(child ω).biasedQueryScore_replaceCoordinate_of_not_mem p x
            (Finset.notMem_erase coordinate available) ω]
        _ = pmfExpectation law (biasedStandardizedSign p) := by
          apply congrArg (pmfExpectation law)
          funext ω
          unfold productMean
          rw [show h ω = (fun _ ↦ biasedStandardizedSign p ω) +
              (child ω).biasedQueryScore p by rfl,
            pmfExpectation_add_fun, pmfExpectation_const]
          have hmeanChild : pmfExpectation (productProbabilityPMF law n)
              ((child ω).biasedQueryScore p) = 0 := by
            simpa [law, productMean] using ih ω
          rw [hmeanChild, add_zero]
        _ = 0 := pmfExpectation_biasedStandardizedSign p hp

/-- The query score's second moment is the sum of structural query probabilities. -/
theorem FiniteDecisionTree.productSecondMoment_biasedQueryScore
    {α : Type*} {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign α n available) :
    productSecondMoment (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (T.biasedQueryScore p) =
      ∑ i, T.structuralQueryProbability
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) i := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  induction T with
  | leaf value =>
      simp [productSecondMoment, FiniteDecisionTree.biasedQueryScore,
        FiniteDecisionTree.querySet, FiniteDecisionTree.queryTrace,
        FiniteDecisionTree.structuralQueryProbability, pmfExpectation_const]
  | @query available coordinate hcoordinate child ih =>
      let h : Sign → ProductL2 Sign n := fun ω x ↦
        (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x) ^ 2
      unfold productSecondMoment
      rw [show (fun x ↦
          (FiniteDecisionTree.query coordinate hcoordinate child).biasedQueryScore p x ^ 2) =
          fun x ↦ h (x coordinate) x by
        funext x
        rw [FiniteDecisionTree.biasedQueryScore_query]]
      change productMean law (fun x ↦ h (x coordinate) x) = _
      rw [FiniteDecisionTree.productMean_diagonal_section B coordinate h]
      · rw [show (fun ω ↦ productMean law (h ω)) =
            (fun ω ↦ biasedStandardizedSign p ω ^ 2 +
              ∑ i, (child ω).structuralQueryProbability law i) by
          funext ω
          unfold h productMean
          rw [show (fun x ↦
              (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x) ^ 2) =
              (fun _ ↦ biasedStandardizedSign p ω ^ 2) +
                (2 * biasedStandardizedSign p ω) • (child ω).biasedQueryScore p +
                (fun x ↦ (child ω).biasedQueryScore p x ^ 2) by
            funext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring,
            pmfExpectation_add_fun, pmfExpectation_add_fun,
            pmfExpectation_const, pmfExpectation_smul_fun]
          have hmeanChild : pmfExpectation (productProbabilityPMF law n)
              ((child ω).biasedQueryScore p) = 0 := by
            simpa [law, productMean] using
              FiniteDecisionTree.productMean_biasedQueryScore p hp (child ω)
          have hsecondChild : pmfExpectation (productProbabilityPMF law n)
              (fun x ↦ (child ω).biasedQueryScore p x ^ 2) =
              ∑ i, (child ω).structuralQueryProbability law i := by
            simpa [law, productSecondMoment] using ih ω
          rw [hmeanChild, hsecondChild]
          ring]
        change pmfExpectation law (fun ω ↦ biasedStandardizedSign p ω ^ 2 +
            ∑ i, (child ω).structuralQueryProbability law i) =
          ∑ i, FiniteDecisionTree.structuralQueryProbability law
            (FiniteDecisionTree.query coordinate hcoordinate child) i
        rw [show (fun ω ↦ biasedStandardizedSign p ω ^ 2 +
            ∑ i, (child ω).structuralQueryProbability law i) =
            (fun ω ↦ biasedStandardizedSign p ω ^ 2) +
              (fun ω ↦ ∑ i, (child ω).structuralQueryProbability law i) by rfl,
          pmfExpectation_add_fun,
          pmfExpectation_biasedStandardizedSign_sq p hp,
          pmfExpectation_sum]
        change 1 + ∑ i, pmfExpectation law (fun ω ↦
            (child ω).structuralQueryProbability law i) =
          ∑ i, (if i = coordinate then 1 else
            pmfExpectation law (fun ω ↦
              (child ω).structuralQueryProbability law i))
        rw [Finset.sum_ite]
        have hone : (∑ i : Fin n with i = coordinate, (1 : ℝ)) = 1 := by
          apply Finset.sum_eq_single coordinate
          · intro i hi hne
            exact (hne (Finset.mem_filter.mp hi).2).elim
          · simp
        rw [hone]
        have hzero : (pmfExpectation law fun ω ↦
            (child ω).structuralQueryProbability law coordinate) = 0 := by
          rw [show (fun ω ↦ (child ω).structuralQueryProbability law coordinate) =
              (fun _ ↦ (0 : ℝ)) by
            funext ω
            exact (child ω).structuralQueryProbability_eq_zero_of_not_mem law
              (Finset.notMem_erase coordinate available),
            pmfExpectation_const]
        have hfilter : (Finset.univ : Finset (Fin n)).filter
            (fun i ↦ ¬i = coordinate) = Finset.univ.erase coordinate := by
          ext i
          simp [eq_comm]
        rw [hfilter]
        have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
          (fun i ↦ pmfExpectation law (fun ω ↦
            (child ω).structuralQueryProbability law i))
          (Finset.mem_univ coordinate)
        rw [hzero, add_zero] at hsum
        exact congrArg (fun z : ℝ ↦ 1 + z) hsum.symm
      · intro ω x
        simp only [h]
        rw [(child ω).biasedQueryScore_replaceCoordinate_of_not_mem p x
          (Finset.notMem_erase coordinate available) ω]

/-- Sum of all singleton biased basis functions. -/
noncomputable def biasedLinearScore {n : ℕ} (p : ℝ) (x : SignCube n) : ℝ :=
  ∑ i, biasedStandardizedSign p (x i)

/-- Split the full singleton score at one coordinate. -/
theorem biasedLinearScore_eq_coordinate_add_erase {n : ℕ}
    (p : ℝ) (x : SignCube n) (i : Fin n) :
    biasedLinearScore p x = biasedStandardizedSign p (x i) +
      ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
        biasedStandardizedSign p (x j) := by
  unfold biasedLinearScore
  exact (Finset.add_sum_erase Finset.univ
    (fun j ↦ biasedStandardizedSign p (x j)) (Finset.mem_univ i)).symm

/-- A coordinate-insensitive factor is orthogonal to the standardized bit in that coordinate. -/
theorem productMean_mul_standardizedSign_eq_zero_of_ignore
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h : ProductL2 Sign n) (i : Fin n)
    (hignore : ∀ x ω, h (replaceCoordinate x i ω) = h x) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ h x * biasedStandardizedSign p (x i)) = 0 := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  let q : ProductL2 Sign n := fun x ↦ h x * biasedStandardizedSign p (x i)
  calc
    productMean law q = productMean law (coordinateProjection law i q) := by
      unfold coordinateProjection
      exact (B.productMean_projectOnCoordinates (Finset.univ.erase i) q).symm
    _ = productMean law 0 := by
      apply congrArg (productMean law)
      funext x
      rw [coordinateProjection_apply]
      change pmfExpectation law (fun ω ↦ q (replaceCoordinate x i ω)) = (0 : ℝ)
      rw [show (fun ω ↦ q (replaceCoordinate x i ω)) =
          fun ω ↦ h x * biasedStandardizedSign p ω by
        funext ω
        unfold q
        simp only [replaceCoordinate, Function.update_self]
        change h (replaceCoordinate x i ω) * biasedStandardizedSign p ω =
          h x * biasedStandardizedSign p ω
        rw [hignore x ω],
        pmfExpectation_const_mul,
        pmfExpectation_biasedStandardizedSign p hp, mul_zero]
    _ = 0 := by
      unfold productMean
      exact pmfExpectation_const _ 0

/-- A computing tree may replace the full singleton score by its adaptive query score inside
correlation with the computed function. -/
theorem FiniteDecisionTree.productMean_mul_biasedLinearScore_eq_queryScore
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign ℝ n available)
    {f : ProductL2 Sign n} (hT : T.Computes f) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (fun x ↦ f x * biasedLinearScore p x) =
      productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (fun x ↦ f x * T.biasedQueryScore p x) := by
  classical
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  induction T generalizing f with
  | leaf value =>
      have hfconst : f = fun _ ↦ value := hT.symm
      rw [hfconst]
      have hlinear : productMean law (biasedLinearScore (n := n) p) = 0 := by
        unfold biasedLinearScore productMean
        rw [pmfExpectation_sum]
        apply Finset.sum_eq_zero
        intro i _
        have hzero := productMean_mul_standardizedSign_eq_zero_of_ignore
          p hp (fun _ : SignCube n ↦ (1 : ℝ)) i (by simp)
        simpa [productMean] using hzero
      rw [show (fun x ↦ value * biasedLinearScore p x) =
          value • biasedLinearScore p by ext; simp,
        productMean_smul, hlinear, mul_zero]
      unfold FiniteDecisionTree.biasedQueryScore FiniteDecisionTree.querySet
      simp [FiniteDecisionTree.queryTrace, productMean, pmfExpectation_const]
  | @query available coordinate hcoordinate child ih =>
      have hchild (ω : Sign) : (child ω).Computes (fixProductCoordinate f coordinate ω) := by
        funext x
        have hparent := congrFun hT (replaceCoordinate x coordinate ω)
        have heval : (child ω).eval x =
            (child ω).eval (replaceCoordinate x coordinate ω) := by
          apply (child ω).eval_eq_of_agreeOn
          intro i hi
          have hic : i ≠ coordinate := Finset.ne_of_mem_erase hi
          simp [replaceCoordinate, Function.update_of_ne hic]
        rw [heval]
        simpa [FiniteDecisionTree.eval, fixProductCoordinate, replaceCoordinate] using hparent
      let without : ProductL2 Sign n := fun x ↦
        ∑ i ∈ (Finset.univ : Finset (Fin n)).erase coordinate,
          biasedStandardizedSign p (x i)
      let leftSection : Sign → ProductL2 Sign n := fun ω x ↦
        fixProductCoordinate f coordinate ω x *
          (biasedStandardizedSign p ω + without x)
      let rightSection : Sign → ProductL2 Sign n := fun ω x ↦
        fixProductCoordinate f coordinate ω x *
          (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x)
      have hleft : productMean law (fun x ↦ f x * biasedLinearScore p x) =
          pmfExpectation law (fun ω ↦ productMean law (leftSection ω)) := by
        rw [show (fun x ↦ f x * biasedLinearScore p x) =
            fun x ↦ leftSection (x coordinate) x by
          funext x
          rw [biasedLinearScore_eq_coordinate_add_erase p x coordinate]
          simp [leftSection, without, fixProductCoordinate, replaceCoordinate]]
        apply FiniteDecisionTree.productMean_diagonal_section B coordinate leftSection
        intro ω x
        simp only [leftSection, fixProductCoordinate]
        rw [show without (replaceCoordinate x coordinate ω) = without x by
          unfold without
          apply Finset.sum_congr rfl
          intro i hi
          have hic : i ≠ coordinate := Finset.ne_of_mem_erase hi
          simp [replaceCoordinate, Function.update_of_ne hic]]
        simp [replaceCoordinate]
      have hright : productMean law (fun x ↦ f x *
          (FiniteDecisionTree.query coordinate hcoordinate child).biasedQueryScore p x) =
          pmfExpectation law (fun ω ↦ productMean law (rightSection ω)) := by
        rw [show (fun x ↦ f x *
            (FiniteDecisionTree.query coordinate hcoordinate child).biasedQueryScore p x) =
            fun x ↦ rightSection (x coordinate) x by
          funext x
          rw [FiniteDecisionTree.biasedQueryScore_query]
          simp [rightSection, fixProductCoordinate, replaceCoordinate]]
        apply FiniteDecisionTree.productMean_diagonal_section B coordinate rightSection
        intro ω x
        simp only [rightSection, fixProductCoordinate]
        rw [(child ω).biasedQueryScore_replaceCoordinate_of_not_mem p x
          (Finset.notMem_erase coordinate available) ω]
        simp [replaceCoordinate]
      rw [hleft, hright]
      apply congrArg (pmfExpectation law)
      funext ω
      let fω := fixProductCoordinate f coordinate ω
      have horth : productMean law
          (fun x ↦ fω x * biasedStandardizedSign p (x coordinate)) = 0 := by
        apply productMean_mul_standardizedSign_eq_zero_of_ignore p hp fω coordinate
        intro x value
        simp [fω, fixProductCoordinate, replaceCoordinate, Function.update_idem]
      have hIH := ih ω (hchild ω)
      have hfullSplit : productMean law (fun x ↦ fω x * biasedLinearScore p x) =
          productMean law (fun x ↦ fω x * without x) := by
        rw [show (fun x ↦ fω x * biasedLinearScore p x) =
            (fun x ↦ fω x * biasedStandardizedSign p (x coordinate)) +
              (fun x ↦ fω x * without x) by
          funext x
          rw [biasedLinearScore_eq_coordinate_add_erase p x coordinate]
          simp only [without, Pi.add_apply]
          ring,
          productMean, pmfExpectation_add_fun]
        have horthRaw : pmfExpectation (productProbabilityPMF law n)
            (fun x ↦ fω x * biasedStandardizedSign p (x coordinate)) = 0 := by
          simpa [productMean] using horth
        rw [horthRaw, zero_add]
        rfl
      rw [hfullSplit] at hIH
      unfold leftSection rightSection
      change productMean law (fun x ↦ fω x *
          (biasedStandardizedSign p ω + without x)) =
        productMean law (fun x ↦ fω x *
          (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x))
      calc
        productMean law (fun x ↦ fω x *
            (biasedStandardizedSign p ω + without x)) =
            biasedStandardizedSign p ω * productMean law fω +
              productMean law (fun x ↦ fω x * without x) := by
          unfold productMean
          rw [show (fun x ↦ fω x *
              (biasedStandardizedSign p ω + without x)) =
              (biasedStandardizedSign p ω) • fω +
                (fun x ↦ fω x * without x) by
            funext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring,
            pmfExpectation_add_fun, pmfExpectation_smul_fun]
        _ = biasedStandardizedSign p ω * productMean law fω +
              productMean law (fun x ↦ fω x * (child ω).biasedQueryScore p x) := by
          rw [hIH]
        _ = productMean law (fun x ↦ fω x *
            (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x)) := by
          unfold productMean
          rw [show (fun x ↦ fω x *
              (biasedStandardizedSign p ω + (child ω).biasedQueryScore p x)) =
              (biasedStandardizedSign p ω) • fω +
                (fun x ↦ fω x * (child ω).biasedQueryScore p x) by
            funext x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring,
            pmfExpectation_add_fun, pmfExpectation_smul_fun]

/-! ## The OS inequality -/

/-- Weighted Cauchy--Schwarz for the product PMF. -/
theorem productInner_sq_le_secondMoment_mul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f g : ProductL2 Ω n) :
    productInner π n f g ^ 2 ≤ productSecondMoment π f * productSecondMoment π g := by
  classical
  let w : (Fin n → Ω) → ℝ := fun x ↦
    Real.sqrt ((productProbabilityPMF π n x).toReal)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n → Ω))
    (fun x ↦ w x * f x) (fun x ↦ w x * g x)
  unfold productInner pmfInner productSecondMoment pmfExpectation
  have hleft : (∑ x, (productProbabilityPMF π n x).toReal * (f x * g x)) =
      ∑ x, (w x * f x) * (w x * g x) := by
    apply Finset.sum_congr rfl
    intro x _
    have hw : 0 ≤ (productProbabilityPMF π n x).toReal := ENNReal.toReal_nonneg
    rw [show (w x * f x) * (w x * g x) = w x ^ 2 * (f x * g x) by ring,
      Real.sq_sqrt hw]
  have hfSum : (∑ x, (productProbabilityPMF π n x).toReal * f x ^ 2) =
      ∑ x, (w x * f x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    have hw : 0 ≤ (productProbabilityPMF π n x).toReal := ENNReal.toReal_nonneg
    rw [show (w x * f x) ^ 2 = w x ^ 2 * f x ^ 2 by ring,
      Real.sq_sqrt hw]
  have hgSum : (∑ x, (productProbabilityPMF π n x).toReal * g x ^ 2) =
      ∑ x, (w x * g x) ^ 2 := by
    apply Finset.sum_congr rfl
    intro x _
    have hw : 0 ≤ (productProbabilityPMF π n x).toReal := ENNReal.toReal_nonneg
    rw [show (w x * g x) ^ 2 = w x ^ 2 * g x ^ 2 by ring,
      Real.sq_sqrt hw]
  rw [hleft, hfSum, hgSum]
  exact hcs

/-- Sum of singleton biased coefficients is correlation with the full singleton score. -/
theorem sum_biasedFourierCoeff_singleton_eq
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : ProductL2 Sign n) :
    (∑ i, biasedFourierCoeff p hp f {i}) =
      productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (fun x ↦ f x * biasedLinearScore p x) := by
  simp_rw [biasedFourierCoeff_eq_expect]
  unfold productMean biasedLinearScore
  rw [← pmfExpectation_sum]
  apply congrArg (pmfExpectation (productProbabilityPMF
    (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n))
  funext x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [biasedMonomial_apply, Finset.prod_singleton]

/-- Sum of structural query probabilities is deterministic average query cost. -/
theorem FiniteDecisionTree.sum_structuralQueryProbability_eq_averageCost
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (T : FiniteAlphabetDecisionTree Ω α n) :
    (∑ i, T.structuralQueryProbability π i) =
      RandomizedDecisionTree.deterministicAverageCost π T := by
  simp_rw [← T.deterministicQueryProbability_eq_structural B]
  unfold FiniteDecisionTree.deterministicQueryProbability
  unfold RandomizedDecisionTree.deterministicAverageCost
  simp only [productMean]
  rw [← pmfExpectation_sum]
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext x
  exact T.sum_queryIndicator_eq_queryCount x

/-- Squared OS inequality for one deterministic computing tree. -/
theorem FiniteDecisionTree.os_sq
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (T : FiniteAlphabetDecisionTree Sign ℝ n)
    {f : ProductL2 Sign n} (hT : T.Computes f) :
    (∑ i, biasedFourierCoeff p hp f {i}) ^ 2 ≤
      productSecondMoment (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f *
        RandomizedDecisionTree.deterministicAverageCost
          (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) T := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  rw [sum_biasedFourierCoeff_singleton_eq]
  rw [T.productMean_mul_biasedLinearScore_eq_queryScore p hp hT]
  change productInner law n f (T.biasedQueryScore p) ^ 2 ≤ _
  calc
    productInner law n f (T.biasedQueryScore p) ^ 2 ≤
        productSecondMoment law f *
          productSecondMoment law (T.biasedQueryScore p) :=
      productInner_sq_le_secondMoment_mul law f _
    _ = productSecondMoment law f *
        RandomizedDecisionTree.deterministicAverageCost law T := by
      rw [T.productSecondMoment_biasedQueryScore p hp,
        T.sum_structuralQueryProbability_eq_averageCost B]

/-- OS inequality for every randomized computing tree. -/
theorem RandomizedDecisionTree.os_sq
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f : ProductL2 Sign n} (T : RandomizedDecisionTree Sign ℝ n f) :
    (∑ i, biasedFourierCoeff p hp f {i}) ^ 2 ≤
      productSecondMoment (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f *
        T.averageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  obtain ⟨seed, hseed⟩ := T.exists_deterministic_averageCost_le law
  calc
    (∑ i, biasedFourierCoeff p hp f {i}) ^ 2 ≤
        productSecondMoment law f *
          RandomizedDecisionTree.deterministicAverageCost law (T.tree seed) :=
      (T.tree seed).os_sq p hp (T.computes seed)
    _ ≤ productSecondMoment law f * T.averageCost law :=
      mul_le_mul_of_nonneg_left hseed (by
        unfold productSecondMoment
        exact pmfExpectation_nonneg _ fun x ↦ sq_nonneg _)

/-- Unsquared OS inequality in the book's norm form. -/
theorem RandomizedDecisionTree.os
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {f : ProductL2 Sign n} (T : RandomizedDecisionTree Sign ℝ n f) :
    (∑ i, biasedFourierCoeff p hp f {i}) ≤
      Real.sqrt (productSecondMoment
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f) *
      Real.sqrt (T.averageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let a := ∑ i, biasedFourierCoeff p hp f {i}
  let b := Real.sqrt (productSecondMoment law f) * Real.sqrt (T.averageCost law)
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsquare : a ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by
      unfold productSecondMoment
      exact pmfExpectation_nonneg _ fun x ↦ sq_nonneg _),
      Real.sq_sqrt (T.averageCost_nonneg law)]
    exact T.os_sq p hp
  exact le_trans (le_abs_self a) ((sq_le_sq₀ (abs_nonneg a) hb).mp (by
    simpa [sq_abs] using hsquare))

/-- Boolean functions, viewed as real sign-valued functions, have sign range and second moment
one. -/
theorem hasSignRange_toReal {n : ℕ} (f : BooleanFunction n) :
    HasSignRange f.toReal := by
  intro x
  rcases Int.units_eq_one_or (f x) with hx | hx
  · right
    simp [BooleanFunction.toReal, hx]
  · left
    simp [BooleanFunction.toReal, hx]

/-- OS inequality, monotone corollary. -/
theorem RandomizedDecisionTree.totalInfluence_le_sigma_mul_sqrt_averageCost
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f)
    (T : RandomizedDecisionTree Sign ℝ n f.toReal) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤
      biasSigma p * Real.sqrt
        (T.averageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  have hsum : productTotalInfluence law f.toReal =
      biasSigma p * ∑ i, biasedFourierCoeff p hp f.toReal {i} := by
    unfold productTotalInfluence
    calc
      (∑ i, productInfluence law f.toReal i) =
          ∑ i, biasSigma p * biasedFourierCoeff p hp f.toReal {i} := by
        apply Finset.sum_congr rfl
        intro i _
        simpa [law] using
          productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone
            p hp f hf i
      _ = biasSigma p * ∑ i, biasedFourierCoeff p hp f.toReal {i} := by
        rw [Finset.mul_sum]
  rw [hsum]
  have hos := T.os p hp
  have hsecond : productSecondMoment law f.toReal = 1 :=
    pmfExpectation_sq_eq_one_of_hasSignRange
      (productProbabilityPMF law n) (hasSignRange_toReal f)
  rw [hsecond, Real.sqrt_one, one_mul] at hos
  exact mul_le_mul_of_nonneg_left hos (biasSigma_pos p hp).le

/-! ## Exercise 8.45 -/

/-- Every influence of a sign-range function is at most one. -/
theorem FiniteFourierBasis.productInfluence_le_one_of_hasSignRange
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) (i : Fin n) :
    productInfluence π f i ≤ 1 := by
  rw [B.productInfluence_eq_sum_sq_fourierCoeff]
  calc
    (∑ a with a i ≠ B.zeroIndex, B.fourierCoeff f a ^ 2) ≤
        ∑ a, B.fourierCoeff f a ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro a _ _
      exact sq_nonneg _
    _ = productSecondMoment π f := (B.parseval f).symm
    _ = 1 := pmfExpectation_sq_eq_one_of_hasSignRange
      (productProbabilityPMF π n) hf

/-- Exercise 8.45(a) for one deterministic tree. -/
theorem FiniteDecisionTree.influence_le_structuralQueryProbability
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω ℝ n available)
    {f : ProductL2 Ω n} (hT : T.Computes f) (hf : HasSignRange f)
    (i : Fin n) :
    productInfluence π f i ≤ T.structuralQueryProbability π i := by
  induction T generalizing f i with
  | leaf value =>
      have hfun : f = fun _ ↦ value := hT.symm
      rw [hfun]
      have hproj : coordinateProjection π i (fun _ : Fin n → Ω ↦ value) =
          (fun _ ↦ value) := by
        unfold coordinateProjection
        apply projectOnCoordinates_eq_self_of_dependsOnly π
        intro x y hxy
        rfl
      rw [FiniteDecisionTree.structuralQueryProbability, productInfluence,
        productCoordinateLaplacian, hproj, sub_self]
      simp [productInner, pmfInner, pmfExpectation_const]
  | @query available coordinate hcoordinate child ih =>
      have hchild (ω : Ω) : (child ω).Computes (fixProductCoordinate f coordinate ω) := by
        funext x
        have hparent := congrFun hT (replaceCoordinate x coordinate ω)
        have heval : (child ω).eval x =
            (child ω).eval (replaceCoordinate x coordinate ω) := by
          apply (child ω).eval_eq_of_agreeOn
          intro j hj
          have hjc : j ≠ coordinate := Finset.ne_of_mem_erase hj
          simp [replaceCoordinate, Function.update_of_ne hjc]
        rw [heval]
        simpa [FiniteDecisionTree.eval, fixProductCoordinate, replaceCoordinate] using hparent
      by_cases hic : i = coordinate
      · subst i
        rw [FiniteDecisionTree.structuralQueryProbability, if_pos rfl]
        exact B.productInfluence_le_one_of_hasSignRange f hf coordinate
      · rw [FiniteDecisionTree.structuralQueryProbability, if_neg hic]
        rw [← pmfExpectation_productInfluence_fixProductCoordinate B f hic]
        apply pmfExpectation_mono
        intro ω
        exact ih ω (hchild ω)
          (hasSignRange_fixProductCoordinate hf coordinate ω) i

/-- Exercise 8.45(a) for a randomized tree. -/
theorem RandomizedDecisionTree.influence_le_queryProbability
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) (i : Fin n) :
    productInfluence π f i ≤ T.queryProbability π i := by
  rw [T.queryProbability_eq_seed_structural B]
  calc
    productInfluence π f i = pmfExpectation T.seedLaw (fun _ ↦
        productInfluence π f i) := (pmfExpectation_const _ _).symm
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦
        (T.tree seed).structuralQueryProbability π i) := by
      apply pmfExpectation_mono
      intro seed
      exact (T.tree seed).influence_le_structuralQueryProbability
        B (T.computes seed) hf i

/-- Product laws with identical marginals are invariant under coordinate permutations. -/
theorem productProbabilityPMF_permuteInput
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    productProbabilityPMF π n (fun i ↦ x (σ i)) = productProbabilityPMF π n x := by
  simp only [productProbabilityPMF_apply]
  exact σ.prod_comp Finset.univ (fun i ↦ π (x i)) (by simp)

/-- Coordinate permutation equivalence on an arbitrary product alphabet. -/
def productInputPermEquiv
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Ω) ≃ (Fin n → Ω) where
  toFun := fun x i ↦ x (σ i)
  invFun := fun x i ↦ x (σ.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Product expectation is invariant under coordinate permutations. -/
theorem productMean_comp_permuteInput
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (h : (Fin n → Ω) → ℝ) :
    productMean π (h ∘ fun x i ↦ x (σ i)) = productMean π h := by
  classical
  unfold productMean pmfExpectation
  apply Fintype.sum_equiv (productInputPermEquiv σ)
  intro x
  change ((productProbabilityPMF π n) x).toReal * h (fun i ↦ x (σ i)) =
    ((productProbabilityPMF π n) (fun i ↦ x (σ i))).toReal *
      h (fun i ↦ x (σ i))
  rw [productProbabilityPMF_permuteInput]

/-- Biased monomials reindex under coordinate permutations. -/
theorem biasedMonomial_permuteInput
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (x : SignCube n) :
    biasedMonomial p hp S (permuteInput σ x) =
      biasedMonomial p hp (permuteFinset σ S) x := by
  simp [biasedMonomial_apply, permuteInput, permuteFinset]

/-- Biased Fourier coefficients reindex under coordinate permutations. -/
theorem biasedFourierCoeff_comp_permuteInput
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (σ : Equiv.Perm (Fin n)) (f : ProductL2 Sign n) (S : Finset (Fin n)) :
    biasedFourierCoeff p hp (f ∘ permuteInput σ) S =
      biasedFourierCoeff p hp f (permuteFinset σ.symm S) := by
  unfold biasedFourierCoeff FiniteFourierBasis.fourierCoeff
  unfold pmfExpectation
  apply Fintype.sum_equiv (permuteInputEquiv σ)
  intro x
  change ((productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n) x).toReal *
      (f (permuteInput σ x) * biasedMonomial p hp S x) =
    ((productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n)
      (permuteInput σ x)).toReal *
      (f (permuteInput σ x) *
        biasedMonomial p hp (permuteFinset σ.symm S) (permuteInput σ x))
  have hmass : productProbabilityPMF
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n (permuteInput σ x) =
      productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n x := by
    simpa [permuteInput] using productProbabilityPMF_permuteInput
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) σ x
  rw [hmass]
  congr 2
  rw [biasedMonomial_permuteInput, permuteFinset_symm]

/-- Transitive symmetry makes biased singleton coefficients equal. -/
theorem biasedFourierCoeff_singleton_eq_of_transitiveSymmetric
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : IsTransitiveSymmetric f) (i j : Fin n) :
    biasedFourierCoeff p hp f.toReal {i} = biasedFourierCoeff p hp f.toReal {j} := by
  classical
  rcases hf i j with ⟨σ, hσ, hsymm⟩
  have hcomp : f.toReal ∘ permuteInput σ = f.toReal := by
    funext x
    simp only [Function.comp_apply, BooleanFunction.toReal]
    rw [hsymm x]
  have hcoeff := biasedFourierCoeff_comp_permuteInput p hp σ f.toReal {j}
  rw [hcomp] at hcoeff
  have hpreimage : σ.symm j = i := by
    simpa using (congrArg σ.symm hσ).symm
  simpa [permuteFinset, hpreimage] using hcoeff.symm

/-- Transitive-symmetric monotone Boolean functions have equal biased influences. -/
theorem productInfluence_biased_eq_of_transitiveSymmetric_monotone
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hsymm : IsTransitiveSymmetric f) (hf : Monotone f)
    (i j : Fin n) :
    productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal j := by
  rw [productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone p hp f hf,
    productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone p hp f hf,
    biasedFourierCoeff_singleton_eq_of_transitiveSymmetric p hp f hsymm i j]

/-- Exercise 8.45(b) for an equal-query-profile tree, as supplied by the symmetrization in
Exercise 8.37. -/
theorem RandomizedDecisionTree.averageCost_ge_sqrt_variance_mul_card
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hmono : Monotone f)
    (hsymm : IsTransitiveSymmetric f)
    (T : RandomizedDecisionTree Sign ℝ n f.toReal)
    (hequal : T.HasEqualQueryProbabilities
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)) :
    Real.sqrt (productVariance
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal * n) ≤
      T.averageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  by_cases hn : n = 0
  · subst n
    simpa using T.averageCost_nonneg law
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hnpos⟩
    have hquery (i : Fin n) : T.queryProbability law i = T.queryProbability law i₀ :=
      hequal i i₀
    have hinf (i : Fin n) : productInfluence law f.toReal i =
        productInfluence law f.toReal i₀ := by
      simpa [law] using productInfluence_biased_eq_of_transitiveSymmetric_monotone
        p hp f hsymm hmono i i₀
    have hiq : productInfluence law f.toReal i₀ ≤ T.queryProbability law i₀ :=
      T.influence_le_queryProbability (biasedSiteFourierBasis p hp)
        (hasSignRange_toReal f) i₀
    have hosss := T.osss (biasedSiteFourierBasis p hp) (hasSignRange_toReal f)
    have hsum : (∑ i, T.queryProbability law i * productInfluence law f.toReal i) =
        (n : ℝ) * (T.queryProbability law i₀ * productInfluence law f.toReal i₀) := by
      calc
        (∑ i, T.queryProbability law i * productInfluence law f.toReal i) =
            ∑ _i : Fin n, T.queryProbability law i₀ *
              productInfluence law f.toReal i₀ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hquery i, hinf i]
        _ = (n : ℝ) * (T.queryProbability law i₀ *
            productInfluence law f.toReal i₀) := by simp
    rw [hsum] at hosss
    have haverage : T.averageCost law =
        (n : ℝ) * T.queryProbability law i₀ := by
      rw [← T.sum_queryProbability_eq_averageCost]
      calc
        (∑ i, T.queryProbability law i) =
            ∑ _i : Fin n, T.queryProbability law i₀ := by
          apply Finset.sum_congr rfl
          intro i _
          exact hquery i
        _ = (n : ℝ) * T.queryProbability law i₀ := by simp
    have hqnonneg := T.queryProbability_nonneg law i₀
    have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hquad : productVariance law f.toReal * n ≤ (T.averageCost law) ^ 2 := by
      rw [haverage]
      calc
        productVariance law f.toReal * n ≤
            ((n : ℝ) * (T.queryProbability law i₀ *
              productInfluence law f.toReal i₀)) * n :=
          mul_le_mul_of_nonneg_right hosss hnreal
        _ = ((n : ℝ) * n) * (T.queryProbability law i₀ *
            productInfluence law f.toReal i₀) := by ring
        _ ≤ ((n : ℝ) * n) * (T.queryProbability law i₀ *
            T.queryProbability law i₀) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hiq hqnonneg)
            (mul_nonneg hnreal hnreal)
        _ = ((n : ℝ) * T.queryProbability law i₀) ^ 2 := by ring
    have hprod : 0 ≤ productVariance law f.toReal * n :=
      mul_nonneg (by
        unfold productVariance
        exact pmfExpectation_nonneg _ fun x ↦ sq_nonneg _) hnreal
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (T.averageCost_nonneg law)).mp (by
      rw [Real.sq_sqrt hprod]
      exact hquad)

/-! ## Theorem 8.66 -/

/-- Variance is second moment minus squared mean. -/
theorem productVariance_eq_secondMoment_sub_mean_sq
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) :
    productVariance π f = productSecondMoment π f - productMean π f ^ 2 := by
  unfold productVariance productSecondMoment productMean
  rw [show (fun x ↦ (f x - pmfExpectation (productProbabilityPMF π n) f) ^ 2) =
      (fun x ↦ f x ^ 2) +
        (-2 * pmfExpectation (productProbabilityPMF π n) f) • f +
        (fun _ ↦ pmfExpectation (productProbabilityPMF π n) f ^ 2) by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring,
    pmfExpectation_add_fun, pmfExpectation_add_fun,
    pmfExpectation_smul_fun, pmfExpectation_const]
  ring

/-- A nonconstant cube function has positive dimension. -/
theorem dimension_pos_of_nonconstant {n : ℕ} {f : BooleanFunction n}
    (hf : IsNonconstantCubeFunction f) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  obtain ⟨x, y, hxy⟩ := hf
  apply hxy
  congr 1
  funext i
  exact Fin.elim0 i

/-- Theorem 8.66 for every randomized tree computing the function. -/
theorem RandomizedDecisionTree.averageCost_ge_critical_lowerBound
    {n : ℕ} (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f)
    (hsymm : IsTransitiveSymmetric f)
    (T : RandomizedDecisionTree Sign ℝ n f.toReal) :
    ((n : ℝ) / criticalSigma f hmono hnonconst) ^ (2 / 3 : ℝ) ≤
      T.averageCost
        (biasedSignPMF (criticalProbability f hmono hnonconst)
          ⟨(criticalProbability_mem_Ioo f hmono hnonconst).1.le,
            (criticalProbability_mem_Ioo f hmono hnonconst).2.le⟩) := by
  let pc := criticalProbability f hmono hnonconst
  have hpc : pc ∈ Set.Ioo (0 : ℝ) 1 :=
    criticalProbability_mem_Ioo f hmono hnonconst
  let law := biasedSignPMF pc ⟨hpc.1.le, hpc.2.le⟩
  let D := T.averageCost law
  let I := productTotalInfluence law f.toReal
  let σ := biasSigma pc
  have hnpos := dimension_pos_of_nonconstant hnonconst
  let i₀ : Fin n := ⟨0, hnpos⟩
  have hmean : productMean law f.toReal = 0 := by
    have hformula := productMean_toReal_eq_one_sub_two_mul_minusProbability
      (productProbabilityPMF law n) f
    change productMean law f.toReal = _ at hformula
    have hprob : pmfExpectation (productProbabilityPMF law n)
        (fun x ↦ if f x = -1 then (1 : ℝ) else 0) = 1 / 2 := by
      simpa [biasedMinusProbability, productMean, law, pc] using
        biasedMinusProbability_criticalProbability f hmono hnonconst
    rw [hprob] at hformula
    linarith
  have hsecond : productSecondMoment law f.toReal = 1 :=
    pmfExpectation_sq_eq_one_of_hasSignRange
      (productProbabilityPMF law n) (hasSignRange_toReal f)
  have hvar : productVariance law f.toReal = 1 := by
    rw [productVariance_eq_secondMoment_sub_mean_sq, hsecond, hmean]
    norm_num
  have hinf (i : Fin n) : productInfluence law f.toReal i =
      productInfluence law f.toReal i₀ := by
    simpa [law, pc] using
      productInfluence_biased_eq_of_transitiveSymmetric_monotone
        pc hpc f hsymm hmono i i₀
  have hI : I = (n : ℝ) * productInfluence law f.toReal i₀ := by
    unfold I productTotalInfluence
    calc
      (∑ i, productInfluence law f.toReal i) =
          ∑ _i : Fin n, productInfluence law f.toReal i₀ := by
        apply Finset.sum_congr rfl
        intro i _
        exact hinf i
      _ = (n : ℝ) * productInfluence law f.toReal i₀ := by simp
  have hweighted :
      (∑ i, T.queryProbability law i * productInfluence law f.toReal i) =
        productInfluence law f.toReal i₀ * D := by
    calc
      (∑ i, T.queryProbability law i * productInfluence law f.toReal i) =
          ∑ i, T.queryProbability law i * productInfluence law f.toReal i₀ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hinf i]
      _ = productInfluence law f.toReal i₀ * T.averageCost law := by
        rw [← Finset.sum_mul, T.sum_queryProbability_eq_averageCost]
        ring
      _ = productInfluence law f.toReal i₀ * D := rfl
  have hosss := T.osss (biasedSiteFourierBasis pc hpc) (hasSignRange_toReal f)
  rw [hvar, hweighted] at hosss
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnDI : (n : ℝ) ≤ D * I := by
    calc
      (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (productInfluence law f.toReal i₀ * D) :=
        mul_le_mul_of_nonneg_left hosss hnnonneg
      _ = D * I := by rw [hI]; ring
  have hos := T.totalInfluence_le_sigma_mul_sqrt_averageCost pc hpc f hmono
  change I ≤ σ * Real.sqrt D at hos
  have hD : 0 ≤ D := T.averageCost_nonneg law
  have hσ : 0 < σ := biasSigma_pos pc hpc
  have hnUpper : (n : ℝ) ≤ σ * D * Real.sqrt D := by
    calc
      (n : ℝ) ≤ D * I := hnDI
      _ ≤ D * (σ * Real.sqrt D) := mul_le_mul_of_nonneg_left hos hD
      _ = σ * D * Real.sqrt D := by ring
  have hcubic : (n : ℝ) ^ 2 ≤ σ ^ 2 * D ^ 3 := by
    have hsquare := (sq_le_sq₀ hnnonneg
      (mul_nonneg (mul_nonneg hσ.le hD) (Real.sqrt_nonneg D))).mpr hnUpper
    rw [mul_pow, mul_pow, Real.sq_sqrt hD] at hsquare
    nlinarith
  let x := (n : ℝ) / σ
  have hx : 0 ≤ x := div_nonneg hnnonneg hσ.le
  have hcube : x ^ 2 ≤ D ^ 3 := by
    change ((n : ℝ) / σ) ^ 2 ≤ D ^ 3
    have hσne : σ ≠ 0 := ne_of_gt hσ
    rw [div_pow]
    exact (div_le_iff₀ (sq_pos_of_pos hσ)).2 (by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcubic)
  let y := x ^ (2 / 3 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hycube : y ^ 3 = x ^ 2 := by
    calc
      y ^ 3 = x ^ ((2 / 3 : ℝ) * (3 : ℕ)) := by
        rw [Real.rpow_mul_natCast hx]
      _ = x ^ (2 : ℝ) := by norm_num
      _ = x ^ 2 := Real.rpow_natCast x 2
  have hyD : y ≤ D :=
    (pow_le_pow_iff_left₀ hy hD (by norm_num : (3 : ℕ) ≠ 0)).mp (by
      rw [hycube]
      exact hcube)
  simpa [criticalSigma, pc, σ, D, x, y] using hyD

/-- Theorem 8.66 in function-complexity form. -/
theorem critical_lowerBound_le_averageComplexity
    {n : ℕ} (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f)
    (hsymm : IsTransitiveSymmetric f) :
    ((n : ℝ) / criticalSigma f hmono hnonconst) ^ (2 / 3 : ℝ) ≤
      RandomizedDecisionTree.averageComplexity
        (biasedSignPMF (criticalProbability f hmono hnonconst)
          ⟨(criticalProbability_mem_Ioo f hmono hnonconst).1.le,
            (criticalProbability_mem_Ioo f hmono hnonconst).2.le⟩) f.toReal := by
  rw [RandomizedDecisionTree.averageComplexity]
  apply le_csInf
  · let T := RandomizedDecisionTree.ofDeterministic
      (FiniteDecisionTree.completeTree f.toReal)
      (FiniteDecisionTree.completeTree_computes f.toReal)
    exact ⟨T.averageCost _, T, rfl⟩
  · intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.averageCost_ge_critical_lowerBound f hmono hnonconst hsymm

/-! ## Exercise 8.41 -/

/-- A monotone Boolean function of deterministic decision-tree depth at most `k` has total
influence at most `√k`. -/
theorem totalInfluence_le_sqrt_deterministicDepth_of_monotone
    {n k : ℕ} (f : BooleanFunction n) (hf : Monotone f)
    (hdepth : FiniteDecisionTree.deterministicDepth f.toReal ≤ k) :
    totalInfluence f.toReal ≤ Real.sqrt k := by
  obtain ⟨tree, htree, htreeDepth⟩ :=
    FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth f.toReal
  let T := RandomizedDecisionTree.ofDeterministic tree htree
  let p : ℝ := 1 / 2
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [p]
    constructor <;> norm_num
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  have hos := T.totalInfluence_le_sigma_mul_sqrt_averageCost p hp f hf
  have hlaw : law = uniformPMF Sign := by
    simpa [law, p] using biasedSignPMF_one_half_eq_uniform
  have hsigma : biasSigma p = 1 := by
    norm_num [p, biasSigma, biasVarianceScale]
  change productTotalInfluence law f.toReal ≤
    biasSigma p * Real.sqrt (T.averageCost law) at hos
  rw [hlaw, productTotalInfluence_uniformSign_eq_totalInfluence, hsigma, one_mul] at hos
  have havg : T.averageCost (uniformPMF Sign) ≤ k := by
    calc
      T.averageCost (uniformPMF Sign) ≤ T.worstCaseCost :=
        T.averageCost_le_worstCaseCost _
      _ ≤ tree.depth :=
        RandomizedDecisionTree.worstCaseCost_ofDeterministic_le_depth tree htree
      _ = FiniteDecisionTree.deterministicDepth f.toReal := by exact_mod_cast htreeDepth
      _ ≤ k := by exact_mod_cast hdepth
  exact hos.trans (Real.sqrt_le_sqrt (by exact_mod_cast havg))

/-- Degree cutoff for the OS-based learner in Exercise 8.41. -/
noncomputable def monotoneDecisionTreeLearningDegree
    (k : ℕ) (ε : PositiveLearningParameter) : ℕ :=
  totalInfluenceLearningDegree (Real.sqrt k) ε

/-- Exercise 8.41: the Chapter 3 Low-Degree random-example learner applies with the
`O(√k/ε)` cutoff to monotone functions of deterministic decision-tree depth at most `k`. -/
theorem lowDegreeFourierEstimatorProgram_of_monotone_deterministicDepth_failure_le_one_tenth
    {n k : ℕ} (target : BooleanFunction n) (htarget : Monotone target)
    (hdepth : FiniteDecisionTree.deterministicDepth target.toReal ≤ k)
    (ε : PositiveLearningParameter) :
    LearningProgram.eventProbability
        (lowDegreeFourierEstimatorProgram n
          (monotoneDecisionTreeLearningDegree k ε) ε) target
        (fun outcome ↦
          (ε.1 : ℝ) < relativeHammingDist target outcome.1.evaluate) ≤
      (1 / 10 : ℝ) := by
  exact lowDegreeFourierEstimatorProgram_of_totalInfluence_failure_le_one_tenth
    target (Real.sqrt k) ε
      (totalInfluence_le_sqrt_deterministicDepth_of_monotone target htarget hdepth)

/-! ## Function-level forms of Exercise 8.44 and Remark 8.68 -/

/-- Nonconstancy on an arbitrary finite product alphabet. -/
def IsNonconstantProductFunction
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) : Prop :=
  ∃ x y, f x ≠ f y

/-- Full support turns extensional nonconstancy into strictly positive variance. -/
theorem productVariance_pos_of_nonconstant
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    (hπ : PMFHasFullSupport π) {n : ℕ}
    {f : ProductL2 Ω n} (hf : IsNonconstantProductFunction f) :
    0 < productVariance π f := by
  let centered : ProductL2 Ω n := fun x ↦ f x - productMean π f
  have hnonneg : 0 ≤ productVariance π f := by
    unfold productVariance
    exact pmfExpectation_nonneg _ fun x ↦ sq_nonneg _
  by_contra hnot
  have hzero : productVariance π f = 0 := le_antisymm (not_lt.mp hnot) hnonneg
  have hinner : pmfInner (productProbabilityPMF π n) centered centered = 0 := by
    rw [pmfInner_eq_expect]
    rw [show (fun x ↦ centered x * centered x) =
        (fun x ↦ (f x - productMean π f) ^ 2) by funext x; ring]
    exact hzero
  have hfull := productProbabilityPMF_hasFullSupport hπ n
  have hcentered := (pmfInner_self_eq_zero_iff hfull centered).mp hinner
  obtain ⟨x, y, hxy⟩ := hf
  apply hxy
  have hx := congrFun hcentered x
  have hy := congrFun hcentered y
  change f x - productMean π f = 0 at hx
  change f y - productMean π f = 0 at hy
  linarith

/-- Exercise 8.44(a): maximum influence lower-bounds variance divided by minimum average query
complexity. -/
theorem maximumProductInfluence_ge_variance_div_averageComplexity
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    (hπ : PMFHasFullSupport π)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (hnonconst : IsNonconstantProductFunction f) :
    productVariance π f / RandomizedDecisionTree.averageComplexity π f ≤
      maximumProductInfluence π f := by
  let V := productVariance π f
  let M := maximumProductInfluence π f
  let T₀ := RandomizedDecisionTree.ofDeterministic
    (FiniteDecisionTree.completeTree f) (FiniteDecisionTree.completeTree_computes f)
  have hV : 0 < V := productVariance_pos_of_nonconstant hπ hnonconst
  have hMnonneg : 0 ≤ M := maximumProductInfluence_nonneg π f
  have htree (T : RandomizedDecisionTree Ω ℝ n f) :
      V ≤ M * T.averageCost π := T.variance_le_maxInfluence_mul_averageCost B hf
  have hM : 0 < M := by
    by_contra hnot
    have hMzero : M = 0 := le_antisymm (not_lt.mp hnot) hMnonneg
    have := htree T₀
    rw [hMzero, zero_mul] at this
    linarith
  have hlower : V / M ≤ RandomizedDecisionTree.averageComplexity π f := by
    rw [RandomizedDecisionTree.averageComplexity]
    apply le_csInf
    · exact ⟨T₀.averageCost π, T₀, rfl⟩
    · intro cost hcost
      rcases hcost with ⟨T, rfl⟩
      exact (div_le_iff₀ hM).2 (by simpa [mul_comm] using htree T)
  have hcomplexity : 0 < RandomizedDecisionTree.averageComplexity π f :=
    (div_pos hV hM).trans_le hlower
  rw [div_le_iff₀ hcomplexity]
  have := (div_le_iff₀ hM).1 hlower
  nlinarith

/-- Exercise 8.44(c): total influence lower-bounds variance divided by minimum revealment. -/
theorem productTotalInfluence_ge_variance_div_functionRevealment
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    (hπ : PMFHasFullSupport π)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (hnonconst : IsNonconstantProductFunction f) :
    productVariance π f / RandomizedDecisionTree.functionRevealment π f ≤
      productTotalInfluence π f := by
  let V := productVariance π f
  let I := productTotalInfluence π f
  let T₀ := RandomizedDecisionTree.ofDeterministic
    (FiniteDecisionTree.completeTree f) (FiniteDecisionTree.completeTree_computes f)
  have hV : 0 < V := productVariance_pos_of_nonconstant hπ hnonconst
  have hVI : V ≤ I := B.productVariance_le_productTotalInfluence f
  have hI : 0 < I := hV.trans_le hVI
  have htree (T : RandomizedDecisionTree Ω ℝ n f) :
      V ≤ T.revealment π * I := T.variance_le_revealment_mul_totalInfluence B hf
  have hlower : V / I ≤ RandomizedDecisionTree.functionRevealment π f := by
    rw [RandomizedDecisionTree.functionRevealment]
    apply le_csInf
    · exact ⟨T₀.revealment π, T₀, rfl⟩
    · intro δ hδ
      rcases hδ with ⟨T, rfl⟩
      exact (div_le_iff₀ hI).2 (by simpa [mul_comm] using htree T)
  have hreveal : 0 < RandomizedDecisionTree.functionRevealment π f :=
    (div_pos hV hI).trans_le hlower
  rw [div_le_iff₀ hreveal]
  have := (div_le_iff₀ hI).1 hlower
  nlinarith

/-- Remark 8.68's machine-independent deterministic-depth consequence. -/
theorem maximumProductInfluence_ge_variance_div_deterministicDepth
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    (hπ : PMFHasFullSupport π)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (hnonconst : IsNonconstantProductFunction f) :
    productVariance π f / FiniteDecisionTree.deterministicDepth f ≤
      maximumProductInfluence π f := by
  obtain ⟨T, hT, hdepth⟩ :=
    FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth f
  let R := RandomizedDecisionTree.ofDeterministic T hT
  have hbound : productVariance π f ≤ maximumProductInfluence π f *
      FiniteDecisionTree.deterministicDepth f := by
    calc
      productVariance π f ≤ maximumProductInfluence π f * R.averageCost π :=
        R.variance_le_maxInfluence_mul_averageCost B hf
      _ ≤ maximumProductInfluence π f * R.worstCaseCost :=
        mul_le_mul_of_nonneg_left (R.averageCost_le_worstCaseCost π)
          (maximumProductInfluence_nonneg π f)
      _ ≤ maximumProductInfluence π f * T.depth :=
        mul_le_mul_of_nonneg_left
          (RandomizedDecisionTree.worstCaseCost_ofDeterministic_le_depth T hT)
          (maximumProductInfluence_nonneg π f)
      _ = maximumProductInfluence π f *
          FiniteDecisionTree.deterministicDepth f := by rw [hdepth]
  have hdt : 0 < (FiniteDecisionTree.deterministicDepth f : ℝ) := by
    by_contra h
    have hz : (FiniteDecisionTree.deterministicDepth f : ℝ) = 0 :=
      le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [hz, mul_zero] at hbound
    linarith [productVariance_pos_of_nonconstant hπ hnonconst]
  exact (div_le_iff₀ hdt).2 (by simpa [mul_comm] using hbound)

/-! ## Exercise 8.46: the error-based alternate proof -/

/-- Error probability of an arbitrary deterministic tree against a sign-range target. -/
noncomputable def FiniteDecisionTree.errorProbability
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω ℝ n available) (f : ProductL2 Ω n) : ℝ :=
  productMean π fun x ↦ if T.eval x ≠ f x then 1 else 0

/-- The smaller of the two target-label probabilities. -/
noncomputable def minimumSignProbability
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  min (productMean π fun x ↦ if f x = 1 then 1 else 0)
    (productMean π fun x ↦ if f x = -1 then 1 else 0)

private theorem disagreementIndicator_triangle (a b c : ℝ) :
    (if a ≠ c then (1 : ℝ) else 0) ≤
      (if a ≠ b then 1 else 0) + (if b ≠ c then 1 else 0) := by
  by_cases hab : a = b <;> by_cases hbc : b = c <;>
    by_cases hac : a = c <;> simp_all

/-- Exercise 8.46(a): following a random root edge increases error by at most half the root
coordinate's influence. -/
theorem FiniteDecisionTree.expected_child_error_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {available : Finset (Fin n)}
    (coordinate : Fin n) (hcoordinate : coordinate ∈ available)
    (child : Ω → FiniteDecisionTree Ω ℝ n (available.erase coordinate))
    (f : ProductL2 Ω n) (hf : HasSignRange f) :
    pmfExpectation π (fun ω ↦ (child ω).errorProbability π f) ≤
      (FiniteDecisionTree.query coordinate hcoordinate child).errorProbability π f +
        (1 / 2 : ℝ) * productInfluence π f coordinate := by
  let parent := FiniteDecisionTree.query coordinate hcoordinate child
  have heval (ω : Ω) (x : Fin n → Ω) :
      (child ω).eval x = parent.eval (replaceCoordinate x coordinate ω) := by
    have hsame : (child ω).eval x =
        (child ω).eval (replaceCoordinate x coordinate ω) := by
      apply (child ω).eval_eq_of_agreeOn
      intro i hi
      have hic : i ≠ coordinate := Finset.ne_of_mem_erase hi
      simp [replaceCoordinate, Function.update_of_ne hic]
    rw [hsame]
    simp [parent, FiniteDecisionTree.eval, replaceCoordinate]
  unfold FiniteDecisionTree.errorProbability
  calc
    pmfExpectation π (fun ω ↦ productMean π (fun x ↦
        if (child ω).eval x ≠ f x then 1 else 0)) =
        pmfExpectation π (fun ω ↦ productMean π (fun x ↦
          if parent.eval (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0)) := by
      apply congrArg (pmfExpectation π)
      funext ω
      apply congrArg (productMean π)
      funext x
      rw [heval]
    _ ≤ pmfExpectation π (fun ω ↦ productMean π (fun x ↦
        (if parent.eval (replaceCoordinate x coordinate ω) ≠
            f (replaceCoordinate x coordinate ω) then 1 else 0) +
          (if f (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0))) := by
      apply pmfExpectation_mono
      intro ω
      unfold productMean
      apply pmfExpectation_mono
      intro x
      exact disagreementIndicator_triangle _ _ _
    _ = parent.errorProbability π f +
        coordinateResamplingDisagreementProbability π f coordinate := by
      rw [show (fun ω ↦ productMean π (fun x ↦
          (if parent.eval (replaceCoordinate x coordinate ω) ≠
              f (replaceCoordinate x coordinate ω) then 1 else 0) +
            (if f (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0))) =
          (fun ω ↦ productMean π (fun x ↦
            if parent.eval (replaceCoordinate x coordinate ω) ≠
              f (replaceCoordinate x coordinate ω) then 1 else 0)) +
          (fun ω ↦ productMean π (fun x ↦
            if f (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0)) by
        funext ω
        unfold productMean
        exact pmfExpectation_add_fun _ _ _]
      rw [pmfExpectation_add_fun]
      congr 1
      · change pmfExpectation π (fun ω ↦ productMean π (fun x ↦
            if parent.eval (replaceCoordinate x coordinate ω) ≠
              f (replaceCoordinate x coordinate ω) then 1 else 0)) =
          productMean π (fun x ↦ if parent.eval x ≠ f x then 1 else 0)
        rw [show (fun ω ↦ productMean π (fun x ↦
            if parent.eval (replaceCoordinate x coordinate ω) ≠
              f (replaceCoordinate x coordinate ω) then 1 else 0)) =
          (fun ω ↦ productMean π (fixProductCoordinate
            (fun x ↦ if parent.eval x ≠ f x then 1 else 0) coordinate ω)) by rfl,
          pmfExpectation_productMean_fixProductCoordinate B]
      · unfold coordinateResamplingDisagreementProbability productMean
        calc
          pmfExpectation π (fun ω ↦ pmfExpectation (productProbabilityPMF π n)
              (fun x ↦ if f (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0)) =
              pmfExpectation (productProbabilityPMF π n) (fun x ↦
                pmfExpectation π (fun ω ↦
                  if f (replaceCoordinate x coordinate ω) ≠ f x then 1 else 0)) :=
            pmfExpectation_comm π (productProbabilityPMF π n) _
          _ = pmfExpectation (productProbabilityPMF π n) (fun x ↦
                pmfExpectation π (fun ω ↦
                  if f x ≠ f (replaceCoordinate x coordinate ω) then 1 else 0)) := by
            apply congrArg (pmfExpectation (productProbabilityPMF π n))
            funext x
            apply congrArg (pmfExpectation π)
            funext ω
            by_cases heq : f (replaceCoordinate x coordinate ω) = f x
            · have heq' : f x = f (replaceCoordinate x coordinate ω) := heq.symm
              rw [if_neg (fun h ↦ h heq), if_neg (fun h ↦ h heq')]
            · have heq' : ¬f x = f (replaceCoordinate x coordinate ω) :=
                fun h ↦ heq h.symm
              rw [if_pos heq, if_pos heq']
    _ = parent.errorProbability π f +
        (1 / 2 : ℝ) * productInfluence π f coordinate := by
      rw [B.productInfluence_eq_two_mul_resamplingDisagreement f hf]
      ring

/-- Exercise 8.46(b): every depth-zero deterministic tree incurs at least the minority-label
probability. -/
theorem FiniteDecisionTree.minimumSignProbability_le_error_leaf
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (value : ℝ) (f : ProductL2 Ω n) (hf : HasSignRange f) :
    minimumSignProbability π f ≤
      FiniteDecisionTree.errorProbability π
        (FiniteDecisionTree.leaf value : FiniteAlphabetDecisionTree Ω ℝ n) f := by
  unfold minimumSignProbability FiniteDecisionTree.errorProbability
  by_cases hvp : value = 1
  · subst value
    apply min_le_of_right_le
    apply le_of_eq
    apply congrArg (productMean π)
    funext x
    rcases hf x with hx | hx <;> simp [FiniteDecisionTree.eval, hx] <;> norm_num
  · by_cases hvm : value = -1
    · subst value
      apply min_le_of_left_le
      apply le_of_eq
      apply congrArg (productMean π)
      funext x
      rcases hf x with hx | hx <;> simp [FiniteDecisionTree.eval, hx] <;> norm_num
    · calc
        min (productMean π fun x ↦ if f x = 1 then 1 else 0)
            (productMean π fun x ↦ if f x = -1 then 1 else 0) ≤ 1 := by
          apply min_le_of_left_le
          calc
            productMean π (fun x ↦ if f x = 1 then 1 else 0) ≤
                productMean π (fun _ ↦ (1 : ℝ)) := by
              unfold productMean
              apply pmfExpectation_mono
              intro x
              split <;> norm_num
            _ = 1 := pmfExpectation_const _ _
        _ = productMean π (fun x ↦
            if (FiniteDecisionTree.leaf value : FiniteAlphabetDecisionTree Ω ℝ n).eval x ≠ f x
            then 1 else 0) := by
          symm
          unfold productMean
          rw [show (fun x ↦
              if (FiniteDecisionTree.leaf value : FiniteAlphabetDecisionTree Ω ℝ n).eval x ≠ f x
              then (1 : ℝ) else 0) = fun _ ↦ (1 : ℝ) by
            funext x
            simp only [FiniteDecisionTree.eval]
            rcases hf x with hx | hx <;> simp [hx, hvp, hvm],
            pmfExpectation_const]

/-- Exercise 8.46(c), deterministic induction. -/
theorem FiniteDecisionTree.half_weightedInfluence_ge_minProbability_sub_error
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω ℝ n available)
    (f : ProductL2 Ω n) (hf : HasSignRange f) :
    (1 / 2 : ℝ) *
        (∑ i, T.structuralQueryProbability π i * productInfluence π f i) ≥
      minimumSignProbability π f - T.errorProbability π f := by
  classical
  induction T with
  | leaf value =>
      simp only [FiniteDecisionTree.structuralQueryProbability, zero_mul,
        Finset.sum_const_zero, mul_zero]
      exact sub_nonpos.mpr
        (FiniteDecisionTree.minimumSignProbability_le_error_leaf π value f hf)
  | @query available coordinate hcoordinate child ih =>
      have hchild := FiniteDecisionTree.expected_child_error_le
        B coordinate hcoordinate child f hf
      have havgIH : minimumSignProbability π f -
          pmfExpectation π (fun ω ↦ (child ω).errorProbability π f) ≤
          (1 / 2 : ℝ) * pmfExpectation π (fun ω ↦
            ∑ i, (child ω).structuralQueryProbability π i *
              productInfluence π f i) := by
        calc
          minimumSignProbability π f -
              pmfExpectation π (fun ω ↦ (child ω).errorProbability π f) =
              pmfExpectation π (fun ω ↦
                minimumSignProbability π f - (child ω).errorProbability π f) := by
            rw [show (fun ω ↦ minimumSignProbability π f -
                (child ω).errorProbability π f) =
                (fun _ ↦ minimumSignProbability π f) -
                  (fun ω ↦ (child ω).errorProbability π f) by rfl,
              pmfExpectation_sub_general, pmfExpectation_const]
          _ ≤ pmfExpectation π (fun ω ↦ (1 / 2 : ℝ) *
              ∑ i, (child ω).structuralQueryProbability π i *
                productInfluence π f i) := by
            apply pmfExpectation_mono
            intro ω
            exact ih ω
          _ = (1 / 2 : ℝ) * pmfExpectation π (fun ω ↦
              ∑ i, (child ω).structuralQueryProbability π i *
                productInfluence π f i) := pmfExpectation_const_mul _ _ _
      have herror : minimumSignProbability π f -
          (FiniteDecisionTree.query coordinate hcoordinate child).errorProbability π f ≤
          (1 / 2 : ℝ) * (pmfExpectation π (fun ω ↦
            ∑ i, (child ω).structuralQueryProbability π i *
              productInfluence π f i) + productInfluence π f coordinate) := by
        linarith
      calc
        minimumSignProbability π f -
            (FiniteDecisionTree.query coordinate hcoordinate child).errorProbability π f ≤
            (1 / 2 : ℝ) * (pmfExpectation π (fun ω ↦
              ∑ i, (child ω).structuralQueryProbability π i *
                productInfluence π f i) + productInfluence π f coordinate) := herror
        _ = (1 / 2 : ℝ) *
            (∑ i, FiniteDecisionTree.structuralQueryProbability π
              (FiniteDecisionTree.query coordinate hcoordinate child) i *
                productInfluence π f i) := by
          congr 1
          rw [pmfExpectation_sum]
          simp_rw [pmfExpectation_mul_const]
          simp_rw [FiniteDecisionTree.structuralQueryProbability]
          simp only [ite_mul, one_mul]
          rw [Finset.sum_ite]
          have hone : (∑ i : Fin n with i = coordinate,
              productInfluence π f i) = productInfluence π f coordinate := by
            apply Finset.sum_eq_single coordinate
            · intro i hi hne
              exact (hne (Finset.mem_filter.mp hi).2).elim
            · simp
          rw [hone]
          have hzero : pmfExpectation π (fun ω ↦
              (child ω).structuralQueryProbability π coordinate) = 0 := by
            rw [show (fun ω ↦ (child ω).structuralQueryProbability π coordinate) =
                (fun _ ↦ (0 : ℝ)) by
              funext ω
              exact (child ω).structuralQueryProbability_eq_zero_of_not_mem π
                (Finset.notMem_erase coordinate available),
              pmfExpectation_const]
          have hfilter : (Finset.univ : Finset (Fin n)).filter
              (fun i ↦ ¬i = coordinate) = Finset.univ.erase coordinate := by
            ext i
            simp
          rw [hfilter]
          have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
            (fun i ↦ pmfExpectation π (fun ω ↦
              (child ω).structuralQueryProbability π i) * productInfluence π f i)
            (Finset.mem_univ coordinate)
          rw [hzero, zero_mul, add_zero] at hsum
          nlinarith

/-- A finite distribution of possibly erroneous deterministic trees. -/
structure PossiblyErroneousRandomizedTree
    (Ω : Type*) (α : Type*) (n : ℕ) where
  Seed : Type
  seedFintype : Fintype Seed
  seedNonempty : Nonempty Seed
  seedLaw : PMF Seed
  tree : Seed → FiniteAlphabetDecisionTree Ω α n

attribute [instance] PossiblyErroneousRandomizedTree.seedFintype
attribute [instance] PossiblyErroneousRandomizedTree.seedNonempty

namespace PossiblyErroneousRandomizedTree

/-- Error probability of a possibly erroneous randomized tree. -/
noncomputable def errorProbability
    {Ω : Type*} [Fintype Ω] {α : Type*} [DecidableEq α] {n : ℕ}
    (T : PossiblyErroneousRandomizedTree Ω α n) (π : PMF Ω)
    (f : (Fin n → Ω) → α) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦
    productMean π fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0

/-- Query probability of a possibly erroneous randomized tree. -/
noncomputable def queryProbability
    {Ω : Type*} [Fintype Ω] {α : Type*} {n : ℕ}
    (T : PossiblyErroneousRandomizedTree Ω α n) (π : PMF Ω) (i : Fin n) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦
    (T.tree seed).structuralQueryProbability π i

/-- Exercise 8.46(c), randomized form. -/
theorem half_weightedInfluence_ge_minProbability_sub_error
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (T : PossiblyErroneousRandomizedTree Ω ℝ n)
    (f : ProductL2 Ω n) (hf : HasSignRange f) :
    (1 / 2 : ℝ) * (∑ i, T.queryProbability π i * productInfluence π f i) ≥
      minimumSignProbability π f - T.errorProbability π f := by
  calc
    minimumSignProbability π f - T.errorProbability π f =
        pmfExpectation T.seedLaw (fun seed ↦
          minimumSignProbability π f - (T.tree seed).errorProbability π f) := by
      unfold errorProbability
      simp only [FiniteDecisionTree.errorProbability]
      symm
      calc
        pmfExpectation T.seedLaw (fun seed ↦ minimumSignProbability π f -
            productMean π (fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0)) =
            pmfExpectation T.seedLaw
              ((fun _ ↦ minimumSignProbability π f) -
                (fun seed ↦ productMean π
                  (fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0))) := rfl
        _ = pmfExpectation T.seedLaw (fun _ ↦ minimumSignProbability π f) -
            pmfExpectation T.seedLaw (fun seed ↦ productMean π
              (fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0)) :=
          pmfExpectation_sub_general _ _ _
        _ = minimumSignProbability π f -
            pmfExpectation T.seedLaw (fun seed ↦ productMean π
              (fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0)) := by
          rw [pmfExpectation_const]
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦ (1 / 2 : ℝ) *
        ∑ i, (T.tree seed).structuralQueryProbability π i *
          productInfluence π f i) := by
      apply pmfExpectation_mono
      intro seed
      exact (T.tree seed).half_weightedInfluence_ge_minProbability_sub_error B f hf
    _ = (1 / 2 : ℝ) * (∑ i, T.queryProbability π i *
        productInfluence π f i) := by
      rw [pmfExpectation_const_mul, pmfExpectation_sum]
      apply congrArg (fun z ↦ (1 / 2 : ℝ) * z)
      apply Finset.sum_congr rfl
      intro i _
      rw [pmfExpectation_mul_const]
      rfl

/-- Forget the zero-error certificate of an ordinary randomized decision tree. -/
def ofRandomizedDecisionTree
    {Ω : Type*} {α : Type*} {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) :
    PossiblyErroneousRandomizedTree Ω α n where
  Seed := T.Seed
  seedFintype := T.seedFintype
  seedNonempty := T.seedNonempty
  seedLaw := T.seedLaw
  tree := T.tree

theorem errorProbability_ofRandomizedDecisionTree_eq_zero
    {Ω : Type*} [Fintype Ω] {α : Type*} [DecidableEq α]
    {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    (ofRandomizedDecisionTree T).errorProbability π f = 0 := by
  unfold errorProbability ofRandomizedDecisionTree
  rw [show (fun seed ↦ productMean π (fun x ↦
      if (T.tree seed).eval x ≠ f x then 1 else 0)) = fun _ ↦ (0 : ℝ) by
    funext seed
    unfold productMean
    rw [show (fun x ↦ if (T.tree seed).eval x ≠ f x then (1 : ℝ) else 0) =
        fun _ ↦ (0 : ℝ) by
      funext x
      rw [congrFun (T.computes seed) x]
      simp,
      pmfExpectation_const],
    pmfExpectation_const]

theorem queryProbability_ofRandomizedDecisionTree
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    {α : Type*} {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) (i : Fin n) :
    (ofRandomizedDecisionTree T).queryProbability π i = T.queryProbability π i := by
  unfold queryProbability ofRandomizedDecisionTree
  exact (T.queryProbability_eq_seed_structural B i).symm

/-- Exercise 8.46(b) for a randomized depth-zero tree. -/
theorem minimumSignProbability_le_error_of_depth_zero
    {Ω : Type*} [Fintype Ω] {n : ℕ}
    (T : PossiblyErroneousRandomizedTree Ω ℝ n) (π : PMF Ω)
    (f : ProductL2 Ω n) (hf : HasSignRange f)
    (hdepth : ∀ seed, ∃ value,
      T.tree seed = (FiniteDecisionTree.leaf value :
        FiniteAlphabetDecisionTree Ω ℝ n)) :
    minimumSignProbability π f ≤ T.errorProbability π f := by
  unfold errorProbability
  calc
    minimumSignProbability π f =
        pmfExpectation T.seedLaw (fun _ ↦ minimumSignProbability π f) :=
      (pmfExpectation_const _ _).symm
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦
        productMean π (fun x ↦ if (T.tree seed).eval x ≠ f x then 1 else 0)) := by
      apply pmfExpectation_mono
      intro seed
      obtain ⟨value, hvalue⟩ := hdepth seed
      rw [hvalue]
      exact FiniteDecisionTree.minimumSignProbability_le_error_leaf π value f hf

end PossiblyErroneousRandomizedTree

/-- The minimum sign probability controls one quarter of the variance. -/
theorem productVariance_le_four_mul_minimumSignProbability
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) :
    productVariance π f ≤ 4 * minimumSignProbability π f := by
  let plus := productMean π fun x ↦ if f x = 1 then 1 else 0
  let minus := productMean π fun x ↦ if f x = -1 then 1 else 0
  have hplus : 0 ≤ plus := by
    unfold plus productMean
    exact pmfExpectation_nonneg _ fun x ↦ by split <;> norm_num
  have hminus : 0 ≤ minus := by
    unfold minus productMean
    exact pmfExpectation_nonneg _ fun x ↦ by split <;> norm_num
  have hsum : plus + minus = 1 := by
    unfold plus minus productMean
    rw [← pmfExpectation_add_fun]
    rw [show ((fun x ↦ if f x = 1 then (1 : ℝ) else 0) +
        (fun x ↦ if f x = -1 then 1 else 0)) = fun _ ↦ (1 : ℝ) by
      funext x
      rcases hf x with hx | hx <;> simp [hx] <;> norm_num,
      pmfExpectation_const]
  have hmean : productMean π f = plus - minus := by
    unfold plus minus productMean
    rw [← pmfExpectation_sub_general]
    apply congrArg (pmfExpectation (productProbabilityPMF π n))
    funext x
    rcases hf x with hx | hx <;> simp [hx] <;> norm_num
  have hsecond : productSecondMoment π f = 1 :=
    pmfExpectation_sq_eq_one_of_hasSignRange (productProbabilityPMF π n) hf
  rw [productVariance_eq_secondMoment_sub_mean_sq, hsecond, hmean]
  unfold minimumSignProbability
  change 1 - (plus - minus) ^ 2 ≤ 4 * min plus minus
  have hvar : 1 - (plus - minus) ^ 2 = 4 * plus * minus := by nlinarith
  rw [hvar]
  by_cases hle : plus ≤ minus
  · rw [min_eq_left hle]
    nlinarith
  · rw [min_eq_right (le_of_not_ge hle)]
    nlinarith

/-- Exercise 8.46(c): the alternate argument yields OSSS up to a factor of two for a
zero-error randomized tree. -/
theorem RandomizedDecisionTree.osss_up_to_two_from_error_induction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) :
    productVariance π f ≤
      2 * ∑ i, T.queryProbability π i * productInfluence π f i := by
  let R := PossiblyErroneousRandomizedTree.ofRandomizedDecisionTree T
  have halt := R.half_weightedInfluence_ge_minProbability_sub_error B f hf
  rw [PossiblyErroneousRandomizedTree.errorProbability_ofRandomizedDecisionTree_eq_zero,
    sub_zero] at halt
  have hquery (i : Fin n) : R.queryProbability π i = T.queryProbability π i :=
    PossiblyErroneousRandomizedTree.queryProbability_ofRandomizedDecisionTree B T i
  simp_rw [hquery] at halt
  have hvar := productVariance_le_four_mul_minimumSignProbability π f hf
  linarith

/-- Exercise 8.46(c): at variance one the exact OSSS constant is recovered. -/
theorem RandomizedDecisionTree.osss_of_variance_eq_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (T : RandomizedDecisionTree Ω ℝ n f)
    (hf : HasSignRange f) (_hvar : productVariance π f = 1) :
    productVariance π f ≤
      ∑ i, T.queryProbability π i * productInfluence π f i :=
  T.osss B hf

end FABL
