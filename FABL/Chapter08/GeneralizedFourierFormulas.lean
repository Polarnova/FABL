/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.ProductFourierBases
public import FABL.Chapter02.NoiseStability.StableInfluence

/-!
# Generalized Fourier formulas

Book items: Proposition 8.16, Definition 8.17, Remark 8.18, Proposition 8.19,
Corollaries 8.20--8.21, Definition 8.22, Propositions 8.23--8.24, Example 8.25,
Definitions 8.26--8.27, Propositions 8.28 and 8.31, Remark 8.29, Definition 8.30,
Definition 8.32, Proposition 8.33, and Exercises 8.6--8.13.

The constructions in this module are basis-free whenever the book's mathematics is basis-free:
coordinate projection, coordinate Laplacian, influence, product noise, stability, and degree are
defined from the finite PMF model. A `FiniteFourierBasis` is then used to prove their spectral
formulas and independence from the chosen basis. The final section records explicit compatibility
with FABL's canonical uniform sign-cube APIs from Chapters 1 and 2.
-/

open Finset
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Moments and Proposition 8.16 -/

/-- The zero multi-index of a single-site Fourier basis. -/
def FiniteFourierBasis.zeroMultiIndex
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (n : ℕ) : MultiIndex n ι :=
  fun _ ↦ B.zeroIndex

/-- Mean under a finite product law. -/
noncomputable def productMean
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) f

/-- Second moment under a finite product law. -/
noncomputable def productSecondMoment
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦ f x ^ 2

/-- Variance under a finite product law. -/
noncomputable def productVariance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦ (f x - productMean π f) ^ 2

/-- Covariance under a finite product law. -/
noncomputable def productCovariance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f g : ProductL2 Ω n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦
    (f x - productMean π f) * (g x - productMean π g)

/-- Finite PMF expectation preserves negation. -/
theorem pmfExpectation_neg_general
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) :
    pmfExpectation π (-f) = -pmfExpectation π f := by
  change pmfExpectation π (fun x ↦ -f x) = -pmfExpectation π f
  simpa using pmfExpectation_const_mul π (-1) f

/-- Finite PMF expectation preserves subtraction. -/
theorem pmfExpectation_sub_general
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f g : Ω → ℝ) :
    pmfExpectation π (f - g) = pmfExpectation π f - pmfExpectation π g := by
  change pmfExpectation π (fun x ↦ f x - g x) = _
  rw [show (fun x ↦ f x - g x) =
      (fun x ↦ f x + (-g x)) by funext x; ring,
    pmfExpectation_add]
  rw [show (fun x ↦ -g x) = -g by rfl, pmfExpectation_neg_general]
  ring

/-- PMF expectation preserves addition in the pointwise function module. -/
theorem pmfExpectation_add_fun
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f g : Ω → ℝ) :
    pmfExpectation π (f + g) = pmfExpectation π f + pmfExpectation π g := by
  change pmfExpectation π (fun x ↦ f x + g x) = _
  exact pmfExpectation_add _ _ _

/-- PMF expectation preserves scalar multiplication in the pointwise function module. -/
theorem pmfExpectation_smul_fun
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExpectation π (c • f) = c * pmfExpectation π f := by
  change pmfExpectation π (fun x ↦ c * f x) = _
  exact pmfExpectation_const_mul _ _ _

/-- Fourier coefficients preserve addition. -/
theorem FiniteFourierBasis.fourierCoeff_add
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (f + g) a = B.fourierCoeff f a + B.fourierCoeff g a := by
  unfold FiniteFourierBasis.fourierCoeff
  rw [show (fun x ↦ (f + g) x * B.productFunction a x) =
      (fun x ↦ f x * B.productFunction a x + g x * B.productFunction a x) by
    funext x
    simp only [Pi.add_apply]
    ring]
  exact pmfExpectation_add _ _ _

/-- Fourier coefficients preserve scalar multiplication. -/
theorem FiniteFourierBasis.fourierCoeff_smul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (c : ℝ) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (c • f) a = c * B.fourierCoeff f a := by
  unfold FiniteFourierBasis.fourierCoeff
  rw [show (fun x ↦ (c • f) x * B.productFunction a x) =
      (fun x ↦ c * (f x * B.productFunction a x)) by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring]
  exact pmfExpectation_const_mul _ _ _

/-- Fourier coefficients preserve subtraction. -/
theorem FiniteFourierBasis.fourierCoeff_sub
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (f - g) a = B.fourierCoeff f a - B.fourierCoeff g a := by
  rw [sub_eq_add_neg, B.fourierCoeff_add]
  rw [show (-g : ProductL2 Ω n) = (-1 : ℝ) • g by ext; simp,
    B.fourierCoeff_smul]
  ring

/-- The Fourier coefficient of the zero function is zero. -/
@[simp] theorem FiniteFourierBasis.fourierCoeff_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ} (a : MultiIndex n ι) :
    B.fourierCoeff (0 : ProductL2 Ω n) a = 0 := by
  unfold FiniteFourierBasis.fourierCoeff
  rw [show (fun x ↦ (0 : ProductL2 Ω n) x * B.productFunction a x) =
      (fun _ ↦ (0 : ℝ)) by funext x; simp]
  exact pmfExpectation_const _ 0

/-- A product basis vector has the corresponding Kronecker-delta Fourier coefficients. -/
theorem FiniteFourierBasis.fourierCoeff_productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (b a : MultiIndex n ι) :
    B.fourierCoeff (B.productFunction b) a = if b = a then 1 else 0 := by
  unfold FiniteFourierBasis.fourierCoeff
  exact B.productFunction_orthonormal b a

/-- Fourier coefficients commute with a proposition-valued conditional. -/
theorem FiniteFourierBasis.fourierCoeff_ite
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (P : Prop) [Decidable P] (f g : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (if P then f else g) a =
      if P then B.fourierCoeff f a else B.fourierCoeff g a := by
  by_cases hP : P <;> simp [hP]

/-- The product Fourier coefficient at the zero multi-index is the mean. -/
theorem FiniteFourierBasis.fourierCoeff_zeroMultiIndex
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    B.fourierCoeff f (B.zeroMultiIndex n) = productMean π f := by
  unfold FiniteFourierBasis.fourierCoeff productMean
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext x
  change f x * B.productFunction (fun _ ↦ B.zeroIndex) x = f x
  rw [B.productFunction_zero, mul_one]

/-- The coefficient of a constant function is supported only at the zero multi-index. -/
theorem FiniteFourierBasis.fourierCoeff_const
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (c : ℝ) (a : MultiIndex n ι) :
    B.fourierCoeff (fun _ ↦ c) a =
      if a = B.zeroMultiIndex n then c else 0 := by
  rw [show (fun _ : Fin n → Ω ↦ c) = c • (fun _ ↦ (1 : ℝ)) by ext; simp,
    B.fourierCoeff_smul]
  have hone : (fun _ : Fin n → Ω ↦ (1 : ℝ)) =
      B.productFunction (B.zeroMultiIndex n) := by
    funext x
    change 1 = B.productFunction (fun _ ↦ B.zeroIndex) x
    rw [B.productFunction_zero]
  rw [hone]
  unfold FiniteFourierBasis.fourierCoeff
  rw [B.productFunction_orthonormal]
  by_cases ha : a = B.zeroMultiIndex n
  · subst a
    simp
  · have hreverse : B.zeroMultiIndex n ≠ a := Ne.symm ha
    rw [if_neg ha, if_neg hreverse]
    ring

/-- Equality of all product Fourier coefficients determines the function. -/
theorem FiniteFourierBasis.fourierCoeff_injective
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ} :
    Function.Injective (B.fourierCoeff : ProductL2 Ω n → MultiIndex n ι → ℝ) := by
  intro f g h
  apply (B.productBasis n).repr.injective
  ext a
  rw [← B.fourierCoeff_eq_productBasis_repr,
    ← B.fourierCoeff_eq_productBasis_repr, h]

/-- Proposition 8.16, Plancherel: the weighted product inner product is the dot product of
Fourier coefficients. -/
theorem FiniteFourierBasis.plancherel
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) :
    productInner π n f g = ∑ a, B.fourierCoeff f a * B.fourierCoeff g a := by
  classical
  unfold productInner
  rw [pmfInner_eq_expect]
  calc
    pmfExpectation (productProbabilityPMF π n) (fun x ↦ f x * g x) =
        pmfExpectation (productProbabilityPMF π n)
          (fun x ↦ (∑ a, B.fourierCoeff f a * B.productFunction a x) * g x) := by
      apply congrArg (pmfExpectation (productProbabilityPMF π n))
      funext x
      rw [← B.fourier_expansion f x]
    _ = pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ ∑ a, B.fourierCoeff f a *
          (g x * B.productFunction a x)) := by
      apply congrArg (pmfExpectation (productProbabilityPMF π n))
      funext x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ a, B.fourierCoeff f a * B.fourierCoeff g a := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [pmfExpectation_const_mul]
      rfl

/-- Proposition 8.16, Parseval. -/
theorem FiniteFourierBasis.parseval
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productSecondMoment π f = ∑ a, B.fourierCoeff f a ^ 2 := by
  rw [productSecondMoment]
  rw [show (fun x ↦ f x ^ 2) = (fun x ↦ f x * f x) by
    funext x
    ring]
  rw [← pmfInner_eq_expect]
  change productInner π n f f = _
  rw [B.plancherel]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The coefficient of the centered function vanishes at zero and otherwise equals the original
coefficient. -/
theorem FiniteFourierBasis.fourierCoeff_centered
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (fun x ↦ f x - productMean π f) a =
      if a = B.zeroMultiIndex n then 0 else B.fourierCoeff f a := by
  rw [show (fun x ↦ f x - productMean π f) =
      f - (fun _ ↦ productMean π f) by rfl,
    B.fourierCoeff_sub, B.fourierCoeff_const]
  by_cases ha : a = B.zeroMultiIndex n
  · rw [if_pos ha, if_pos ha, ha, B.fourierCoeff_zeroMultiIndex]
    ring
  · simp [ha]

/-- Proposition 8.16, variance formula. -/
theorem FiniteFourierBasis.variance_eq_sum_sq_fourierCoeff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productVariance π f =
      ∑ a with a ≠ B.zeroMultiIndex n, B.fourierCoeff f a ^ 2 := by
  classical
  let centered : ProductL2 Ω n := fun x ↦ f x - productMean π f
  have hparseval := B.parseval centered
  change productSecondMoment π centered = _
  rw [hparseval]
  simp_rw [show ∀ a, B.fourierCoeff centered a =
      if a = B.zeroMultiIndex n then 0 else B.fourierCoeff f a by
    intro a
    exact B.fourierCoeff_centered f a]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = B.zeroMultiIndex n <;> simp [ha]

/-- Proposition 8.16, covariance formula. -/
theorem FiniteFourierBasis.covariance_eq_sum_fourierCoeff_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) :
    productCovariance π f g =
      ∑ a with a ≠ B.zeroMultiIndex n,
        B.fourierCoeff f a * B.fourierCoeff g a := by
  classical
  let fc : ProductL2 Ω n := fun x ↦ f x - productMean π f
  let gc : ProductL2 Ω n := fun x ↦ g x - productMean π g
  have hplancherel := B.plancherel fc gc
  change productInner π n fc gc = _
  rw [hplancherel]
  simp_rw [show ∀ a, B.fourierCoeff fc a =
      if a = B.zeroMultiIndex n then 0 else B.fourierCoeff f a by
    intro a
    exact B.fourierCoeff_centered f a]
  simp_rw [show ∀ a, B.fourierCoeff gc a =
      if a = B.zeroMultiIndex n then 0 else B.fourierCoeff g a by
    intro a
    exact B.fourierCoeff_centered g a]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a = B.zeroMultiIndex n <;> simp [ha]

/-! ## Coordinate projections -/

/-- Combine the retained coordinates of `x` on `J` with fresh coordinates from `y` outside
`J`. -/
def mergeOnCoordinates
    {Ω : Type*} {n : ℕ} (J : Finset (Fin n))
    (x y : Fin n → Ω) : Fin n → Ω :=
  fun i ↦ if i ∈ J then x i else y i

/-- A function depends only on coordinates in `J` when agreeing on `J` forces equal outputs. -/
def DependsOnlyOnCoordinates
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) (J : Finset (Fin n)) : Prop :=
  ∀ ⦃x y⦄, (∀ i ∈ J, x i = y i) → f x = f y

/-- O'Donnell, Definition 8.17: projection onto the coordinates `J`, obtained by rerandomizing
all coordinates outside `J`. -/
noncomputable def projectOnCoordinates
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  fun x ↦ pmfExpectation (productProbabilityPMF π n)
    (fun y ↦ f (mergeOnCoordinates J x y))

/-- Projection is additive. -/
theorem projectOnCoordinates_add
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (f g : ProductL2 Ω n) :
    projectOnCoordinates π J (f + g) =
      projectOnCoordinates π J f + projectOnCoordinates π J g := by
  funext x
  unfold projectOnCoordinates
  simp only [Pi.add_apply]
  exact pmfExpectation_add _ _ _

/-- Projection respects scalar multiplication. -/
theorem projectOnCoordinates_smul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (c : ℝ) (f : ProductL2 Ω n) :
    projectOnCoordinates π J (c • f) =
      c • projectOnCoordinates π J f := by
  funext x
  unfold projectOnCoordinates
  simp only [Pi.smul_apply, smul_eq_mul]
  exact pmfExpectation_const_mul _ _ _

/-- Projection commutes with a finite sum. -/
theorem projectOnCoordinates_sum
    {Ω κ : Type*} [Fintype Ω] [Fintype κ] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (f : κ → ProductL2 Ω n) :
    projectOnCoordinates π J (∑ k, f k) =
      ∑ k, projectOnCoordinates π J (f k) := by
  funext x
  unfold projectOnCoordinates
  rw [show (fun y ↦ (∑ k, f k) (mergeOnCoordinates J x y)) =
      (fun y ↦ ∑ k, f k (mergeOnCoordinates J x y)) by
    funext y
    simp]
  rw [pmfExpectation_sum]
  simp only [Finset.sum_apply]

/-- The output of coordinate projection depends only on retained coordinates. -/
theorem projectOnCoordinates_dependsOnly
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) :
    DependsOnlyOnCoordinates (projectOnCoordinates π J f) J := by
  intro x z hxz
  unfold projectOnCoordinates
  congr 1
  funext y
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [mergeOnCoordinates, hi, hxz i hi]
  · simp [mergeOnCoordinates, hi]

/-- Projection fixes every function already depending only on the retained coordinates. -/
theorem projectOnCoordinates_eq_self_of_dependsOnly
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    {J : Finset (Fin n)} {f : ProductL2 Ω n}
    (hf : DependsOnlyOnCoordinates f J) :
    projectOnCoordinates π J f = f := by
  funext x
  unfold projectOnCoordinates
  have hpoint : (fun y ↦ f (mergeOnCoordinates J x y)) = fun _ ↦ f x := by
    funext y
    apply hf
    intro i hi
    simp [mergeOnCoordinates, hi]
  rw [hpoint, pmfExpectation_const]

/-- The mean of a single-site Fourier basis function. -/
theorem FiniteFourierBasis.expect_basis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (a : ι) :
    pmfExpectation π (B.basis a) = if a = B.zeroIndex then 1 else 0 := by
  have horth := B.orthonormal a B.zeroIndex
  rw [B.basis_zero] at horth
  simpa using horth

/-- A multi-index support is contained in `J` exactly when every coordinate outside `J` has
the distinguished zero index. -/
theorem multiIndexSupport_subset_iff
    {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) (J : Finset (Fin n)) :
    multiIndexSupport zeroIndex a ⊆ J ↔
      ∀ i, i ∉ J → a i = zeroIndex := by
  constructor
  · intro h i hi
    by_contra hai
    have hisupport : i ∈ multiIndexSupport zeroIndex a := by
      simp [multiIndexSupport, hai]
    exact hi (h hisupport)
  · intro h i hi
    have hai : a i ≠ zeroIndex := by
      simpa [multiIndexSupport] using hi
    by_contra hiJ
    exact hai (h i hiJ)

/-- Proposition 8.19 on one basis vector: projection keeps precisely the product functions whose
support lies in the retained coordinate set. -/
theorem FiniteFourierBasis.projectOnCoordinates_productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (a : MultiIndex n ι) :
    projectOnCoordinates π J (B.productFunction a) =
      if multiIndexSupport B.zeroIndex a ⊆ J then B.productFunction a else 0 := by
  classical
  funext x
  unfold projectOnCoordinates
  rw [show (fun y ↦ B.productFunction a (mergeOnCoordinates J x y)) =
      (fun y ↦ ∏ i,
        if i ∈ J then B.basis (a i) (x i) else B.basis (a i) (y i)) by
    funext y
    simp only [FiniteFourierBasis.productFunction]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [mergeOnCoordinates, hi]]
  rw [productProbabilityPMF,
    pmfExpectation_independentProductPMF_prod
      (fun _ : Fin n ↦ π)
      (fun i y ↦ if i ∈ J then B.basis (a i) (x i) else B.basis (a i) y)]
  simp_rw [show ∀ i, pmfExpectation π
      (fun y ↦ if i ∈ J then B.basis (a i) (x i) else B.basis (a i) y) =
      if i ∈ J then B.basis (a i) (x i)
      else if a i = B.zeroIndex then 1 else 0 by
    intro i
    by_cases hi : i ∈ J
    · simp [hi, pmfExpectation_const]
    · simp [hi, B.expect_basis]]
  by_cases hsupport : multiIndexSupport B.zeroIndex a ⊆ J
  · rw [if_pos hsupport]
    have houtside := (multiIndexSupport_subset_iff B.zeroIndex a J).mp hsupport
    simp only [FiniteFourierBasis.productFunction]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp [hi]
    · simp [hi, houtside i hi, B.basis_zero]
  · rw [if_neg hsupport]
    obtain ⟨i, hiSupport, hiJ⟩ := Finset.not_subset.mp hsupport
    have hai : a i ≠ B.zeroIndex := (Finset.mem_filter.mp hiSupport).2
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hiJ, hai])

/-- Proposition 8.19: projection filters the Fourier expansion by support. -/
theorem FiniteFourierBasis.projectOnCoordinates_fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    projectOnCoordinates π J f x =
      ∑ a with multiIndexSupport B.zeroIndex a ⊆ J,
        B.fourierCoeff f a * B.productFunction a x := by
  classical
  have hf : f = ∑ a, B.fourierCoeff f a • B.productFunction a := by
    funext y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      B.fourier_expansion f y
  calc
    projectOnCoordinates π J f x =
        projectOnCoordinates π J
          (∑ a, B.fourierCoeff f a • B.productFunction a) x := by
      exact congrArg (fun h : ProductL2 Ω n ↦ projectOnCoordinates π J h x) hf
    _ = (∑ a, projectOnCoordinates π J
        (B.fourierCoeff f a • B.productFunction a)) x := by
      rw [projectOnCoordinates_sum]
    _ = (∑ a, B.fourierCoeff f a •
        projectOnCoordinates π J (B.productFunction a)) x := by
      have hsum :
          (∑ a, projectOnCoordinates π J
              (B.fourierCoeff f a • B.productFunction a)) =
            ∑ a, B.fourierCoeff f a •
              projectOnCoordinates π J (B.productFunction a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [projectOnCoordinates_smul]
      exact congrFun hsum x
    _ = ∑ a with multiIndexSupport B.zeroIndex a ⊆ J,
        B.fourierCoeff f a * B.productFunction a x := by
      simp_rw [B.projectOnCoordinates_productFunction]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply,
        Pi.zero_apply]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : multiIndexSupport B.zeroIndex a ⊆ J <;> simp [ha]

/-- The coefficient of a projection is retained exactly on supported multi-indices. -/
theorem FiniteFourierBasis.fourierCoeff_projectOnCoordinates
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (projectOnCoordinates π J f) a =
      if multiIndexSupport B.zeroIndex a ⊆ J then B.fourierCoeff f a else 0 := by
  classical
  let c : MultiIndex n ι → ℝ := fun b ↦
    if multiIndexSupport B.zeroIndex b ⊆ J then B.fourierCoeff f b else 0
  have hc : ∀ x, projectOnCoordinates π J f x =
      ∑ b, c b * B.productFunction b x := by
    intro x
    rw [B.projectOnCoordinates_fourier_expansion]
    simp [c, Finset.sum_filter]
  have hunique := B.fourier_expansion_unique (projectOnCoordinates π J f) c hc
  exact (congrFun hunique a).symm

/-- Exercise 8.7: coordinate projection is idempotent. -/
theorem projectOnCoordinates_idempotent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) :
    projectOnCoordinates π J (projectOnCoordinates π J f) =
      projectOnCoordinates π J f := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates]
  by_cases ha : multiIndexSupport B.zeroIndex a ⊆ J <;> simp [ha]

/-- Exercise 8.7: coordinate projection is self-adjoint. -/
theorem projectOnCoordinates_selfAdjoint
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (f g : ProductL2 Ω n) :
    productInner π n f (projectOnCoordinates π J g) =
      productInner π n (projectOnCoordinates π J f) g := by
  rw [B.plancherel, B.plancherel]
  apply Finset.sum_congr rfl
  intro a _
  rw [B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates]
  split_ifs <;> ring

/-- Corollary 8.20: a function depending only on `J` has no Fourier support outside `J`. -/
theorem FiniteFourierBasis.fourierCoeff_eq_zero_of_dependsOnly
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {J : Finset (Fin n)} {f : ProductL2 Ω n}
    (hf : DependsOnlyOnCoordinates f J) {a : MultiIndex n ι}
    (ha : ¬multiIndexSupport B.zeroIndex a ⊆ J) :
    B.fourierCoeff f a = 0 := by
  have hproj := projectOnCoordinates_eq_self_of_dependsOnly π hf
  have hcoeff := congrArg (fun g : ProductL2 Ω n ↦ B.fourierCoeff g a) hproj
  rw [B.fourierCoeff_projectOnCoordinates, if_neg ha] at hcoeff
  exact hcoeff.symm

/-- O'Donnell's `Eᵢ`: rerandomize coordinate `i` and retain every other coordinate. -/
noncomputable def coordinateProjection
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  projectOnCoordinates π (Finset.univ.erase i) f

/-- A support lies in the complement of `i` exactly when its `i`th entry is zero. -/
theorem multiIndexSupport_subset_erase_iff
    {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) (i : Fin n) :
    multiIndexSupport zeroIndex a ⊆ Finset.univ.erase i ↔ a i = zeroIndex := by
  rw [multiIndexSupport_subset_iff]
  constructor
  · intro h
    exact h i (by simp)
  · intro hai j hj
    by_contra hne
    have hjEq : j = i := by simpa using hj
    subst j
    exact hne hai

/-- Corollary 8.21: coordinate expectation retains precisely the coefficients with zero `i`th
entry. -/
theorem FiniteFourierBasis.coordinateProjection_fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    coordinateProjection π i f x =
      ∑ a with a i = B.zeroIndex,
        B.fourierCoeff f a * B.productFunction a x := by
  rw [coordinateProjection, B.projectOnCoordinates_fourier_expansion]
  congr 1
  ext a
  simp [multiIndexSupport_subset_erase_iff]

/-! ## Laplacians and influences -/

/-- O'Donnell, Definition 8.22: the coordinate Laplacian `Lᵢ = I - Eᵢ`. -/
noncomputable def productCoordinateLaplacian
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  f - coordinateProjection π i f

/-- Coordinate Laplacian is additive. -/
theorem productCoordinateLaplacian_add
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f g : ProductL2 Ω n) :
    productCoordinateLaplacian π i (f + g) =
      productCoordinateLaplacian π i f + productCoordinateLaplacian π i g := by
  rw [productCoordinateLaplacian, productCoordinateLaplacian,
    productCoordinateLaplacian, coordinateProjection, coordinateProjection,
    coordinateProjection, projectOnCoordinates_add]
  module

/-- Coordinate Laplacian respects scalar multiplication. -/
theorem productCoordinateLaplacian_smul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (c : ℝ) (f : ProductL2 Ω n) :
    productCoordinateLaplacian π i (c • f) =
      c • productCoordinateLaplacian π i f := by
  rw [productCoordinateLaplacian, productCoordinateLaplacian,
    coordinateProjection, coordinateProjection, projectOnCoordinates_smul]
  module

/-- O'Donnell, Definition 8.22: influence is the squared weighted norm of the coordinate
Laplacian. -/
noncomputable def productInfluence
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) : ℝ :=
  productInner π n (productCoordinateLaplacian π i f)
    (productCoordinateLaplacian π i f)

/-- O'Donnell, Definition 8.22: total influence. -/
noncomputable def productTotalInfluence
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  ∑ i, productInfluence π f i

/-- Coordinate projection retains a coefficient exactly when its `i`th index is zero. -/
theorem FiniteFourierBasis.fourierCoeff_coordinateProjection
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (coordinateProjection π i f) a =
      if a i = B.zeroIndex then B.fourierCoeff f a else 0 := by
  rw [coordinateProjection, B.fourierCoeff_projectOnCoordinates]
  simp only [multiIndexSupport_subset_erase_iff]

/-- Proposition 8.23: the coordinate Laplacian retains a coefficient exactly when its `i`th
index is nonzero. -/
theorem FiniteFourierBasis.fourierCoeff_productCoordinateLaplacian
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (productCoordinateLaplacian π i f) a =
      if a i ≠ B.zeroIndex then B.fourierCoeff f a else 0 := by
  rw [productCoordinateLaplacian, B.fourierCoeff_sub,
    B.fourierCoeff_coordinateProjection]
  by_cases ha : a i = B.zeroIndex <;> simp [ha]

/-- Proposition 8.23: Fourier expansion of the coordinate Laplacian. -/
theorem FiniteFourierBasis.productCoordinateLaplacian_fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    productCoordinateLaplacian π i f x =
      ∑ a with a i ≠ B.zeroIndex,
        B.fourierCoeff f a * B.productFunction a x := by
  rw [B.fourier_expansion (productCoordinateLaplacian π i f) x]
  simp_rw [B.fourierCoeff_productCoordinateLaplacian]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = B.zeroIndex <;> simp [ha]

/-- Proposition 8.23: spectral formula for coordinate influence. -/
theorem FiniteFourierBasis.productInfluence_eq_sum_sq_fourierCoeff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    productInfluence π f i =
      ∑ a with a i ≠ B.zeroIndex, B.fourierCoeff f a ^ 2 := by
  classical
  rw [productInfluence, B.plancherel]
  simp_rw [B.fourierCoeff_productCoordinateLaplacian]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = B.zeroIndex <;> simp [ha, pow_two]

/-- Definition 8.22's alternative formula `⟨f,Lᵢf⟩ = ‖Lᵢf‖₂²`. -/
theorem FiniteFourierBasis.productInner_laplacian_eq_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    productInner π n f (productCoordinateLaplacian π i f) =
      productInfluence π f i := by
  rw [B.plancherel, B.productInfluence_eq_sum_sq_fourierCoeff]
  simp_rw [B.fourierCoeff_productCoordinateLaplacian]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = B.zeroIndex <;> simp [ha, pow_two]

/-- The number of coordinates where a multi-index is nonzero is the sum of its nonzero
indicators. -/
theorem multiIndexOrder_cast_eq_sum_indicator
    {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) :
    (multiIndexOrder zeroIndex a : ℝ) =
      ∑ i, if a i ≠ zeroIndex then 1 else 0 := by
  classical
  change ((Finset.univ.filter fun i ↦ a i ≠ zeroIndex).card : ℝ) = _
  calc
    ((Finset.univ.filter fun i ↦ a i ≠ zeroIndex).card : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ a i ≠ zeroIndex), (1 : ℝ) := by simp
    _ = ∑ i, if a i ≠ zeroIndex then 1 else 0 := by
      rw [Finset.sum_filter]

/-- Proposition 8.23: total influence weights each Fourier coefficient by support size. -/
theorem FiniteFourierBasis.productTotalInfluence_eq_sum_order_mul_sq_fourierCoeff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productTotalInfluence π f =
      ∑ a, (multiIndexOrder B.zeroIndex a : ℝ) * B.fourierCoeff f a ^ 2 := by
  classical
  unfold productTotalInfluence
  simp_rw [B.productInfluence_eq_sum_sq_fourierCoeff, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [multiIndexOrder_cast_eq_sum_indicator, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : a i = B.zeroIndex <;> simp [ha]

/-- Influence is nonnegative. -/
theorem productInfluence_nonneg
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    0 ≤ productInfluence π f i :=
  pmfInner_self_nonneg _ _

/-- Exercise 8.8: every function splits into its coordinate projection and Laplacian. -/
theorem coordinateProjection_add_laplacian
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) :
    coordinateProjection π i f + productCoordinateLaplacian π i f = f := by
  unfold productCoordinateLaplacian
  module

/-- Exercise 8.8: the projection/Laplacian splitting is orthogonal. -/
theorem FiniteFourierBasis.productInner_eq_projection_add_laplacian
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (f g : ProductL2 Ω n) :
    productInner π n f g =
      productInner π n (coordinateProjection π i f) (coordinateProjection π i g) +
      productInner π n (productCoordinateLaplacian π i f)
        (productCoordinateLaplacian π i g) := by
  rw [B.plancherel, B.plancherel, B.plancherel]
  simp_rw [B.fourierCoeff_coordinateProjection,
    B.fourierCoeff_productCoordinateLaplacian]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a i = B.zeroIndex <;> simp [ha]

/-! ## Conditional-variance formula -/

/-- Replace coordinate `i` of `x` by `ω`. -/
def replaceCoordinate
    {Ω : Type*} {n : ℕ} (x : Fin n → Ω) (i : Fin n) (ω : Ω) : Fin n → Ω :=
  Function.update x i ω

/-- Projection onto all coordinates except `i` is the one-site expectation over a fresh value of
coordinate `i`. -/
theorem coordinateProjection_apply
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    coordinateProjection π i f x =
      pmfExpectation π (fun ω ↦ f (replaceCoordinate x i ω)) := by
  classical
  unfold coordinateProjection projectOnCoordinates
  let q : (j : Fin n) → Ω → ℝ := fun j ω ↦
    if j = i then f (replaceCoordinate x i ω) else 1
  have hmerge (y : Fin n → Ω) :
      mergeOnCoordinates (Finset.univ.erase i) x y = replaceCoordinate x i (y i) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [mergeOnCoordinates, replaceCoordinate]
    · simp [mergeOnCoordinates, replaceCoordinate, hji]
  have hprod (y : Fin n → Ω) :
      f (replaceCoordinate x i (y i)) = ∏ j, q j (y j) := by
    rw [Finset.prod_eq_single i]
    · simp [q]
    · intro j _ hji
      simp [q, hji]
    · simp
  simp_rw [hmerge, hprod]
  rw [productProbabilityPMF,
    pmfExpectation_independentProductPMF_prod (fun _ : Fin n ↦ π) q]
  rw [Finset.prod_eq_single i]
  · simp [q]
  · intro j _ hji
    simp [q, hji, pmfExpectation_const_one]
  · simp

/-- Conditional variance in coordinate `i`, with the other coordinates fixed by `x`. -/
noncomputable def coordinateConditionalVariance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) (x : Fin n → Ω) : ℝ :=
  let m := pmfExpectation π (fun ω ↦ f (replaceCoordinate x i ω))
  pmfExpectation π fun ω ↦ (f (replaceCoordinate x i ω) - m) ^ 2

/-- A real function has sign range when every value is `-1` or `1`. -/
def HasSignRange {Ω : Type*} (f : Ω → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

/-- The mean of a sign-range random variable lies in `[-1,1]`. -/
theorem pmfExpectation_mem_Icc_of_hasSignRange
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π f ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · rw [← pmfExpectation_const π (-1)]
    apply pmfExpectation_mono
    intro x
    rcases hf x with hx | hx <;> norm_num [hx]
  · rw [← pmfExpectation_const π 1]
    apply pmfExpectation_mono
    intro x
    rcases hf x with hx | hx <;> norm_num [hx]

/-- A sign-range random variable has second moment one. -/
theorem pmfExpectation_sq_eq_one_of_hasSignRange
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π (fun x ↦ f x ^ 2) = 1 := by
  have hpoint : (fun x ↦ f x ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext x
    rcases hf x with hx | hx <;> rw [hx] <;> norm_num
  rw [hpoint, pmfExpectation_const]

/-- For a sign-range variable, expected absolute deviation from its mean equals its variance. -/
theorem pmfExpectation_abs_sub_mean_eq_variance_of_hasSignRange
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π (fun x ↦ |f x - pmfExpectation π f|) =
      pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) := by
  let m := pmfExpectation π f
  have hm := pmfExpectation_mem_Icc_of_hasSignRange π hf
  have habs : (fun x ↦ |f x - m|) = fun x ↦ 1 - f x * m := by
    funext x
    rcases hf x with hx | hx
    · rw [hx]
      have hnonpos : -1 - m ≤ 0 := by linarith [hm.1]
      rw [abs_of_nonpos hnonpos]
      ring
    · rw [hx]
      have hnonneg : 0 ≤ 1 - m := by linarith [hm.2]
      rw [abs_of_nonneg hnonneg]
      ring
  have hleft : pmfExpectation π (fun x ↦ 1 - f x * m) = 1 - m ^ 2 := by
    rw [show (fun x ↦ 1 - f x * m) =
        (fun _ ↦ (1 : ℝ)) + (-m) • f by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring,
      pmfExpectation_add_fun, pmfExpectation_const, pmfExpectation_smul_fun]
    change 1 + -m * m = 1 - m ^ 2
    ring
  have hright : pmfExpectation π (fun x ↦ (f x - m) ^ 2) = 1 - m ^ 2 := by
    rw [show (fun x ↦ (f x - m) ^ 2) =
        (fun x ↦ f x ^ 2) + (-2 * m) • f + (fun _ ↦ m ^ 2) by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring,
      pmfExpectation_add_fun, pmfExpectation_add_fun,
      pmfExpectation_sq_eq_one_of_hasSignRange π hf,
      pmfExpectation_smul_fun, pmfExpectation_const]
    change 1 + (-2 * m) * m + m ^ 2 = 1 - m ^ 2
    ring
  rw [show pmfExpectation π (fun x ↦ |f x - pmfExpectation π f|) =
      pmfExpectation π (fun x ↦ |f x - m|) by rfl,
    habs, hleft]
  change 1 - m ^ 2 = pmfExpectation π (fun x ↦ (f x - m) ^ 2)
  exact hright.symm

/-- For two independent copies of a sign-range variable, disagreement probability is half its
variance. -/
theorem pmfExpectation_independent_disagreement_eq_half_variance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π (fun x ↦ pmfExpectation π (fun y ↦
      if f x ≠ f y then (1 : ℝ) else 0)) =
      (1 / 2 : ℝ) * pmfExpectation π
        (fun x ↦ (f x - pmfExpectation π f) ^ 2) := by
  let m := pmfExpectation π f
  have hindicator (x y : Ω) :
      (if f x ≠ f y then (1 : ℝ) else 0) = (1 - f x * f y) / 2 := by
    rcases hf x with hx | hx <;> rcases hf y with hy | hy <;>
      rw [hx, hy] <;> norm_num
  have hinner (x : Ω) :
      pmfExpectation π (fun y ↦ if f x ≠ f y then (1 : ℝ) else 0) =
        (1 - f x * m) / 2 := by
    apply Eq.trans (congrArg (pmfExpectation π) (by
      funext y
      exact hindicator x y))
    rw [show (fun y ↦ (1 - f x * f y) / 2) =
        (1 / 2 : ℝ) • ((fun _ ↦ (1 : ℝ)) + (-f x) • f) by
      funext y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring,
      pmfExpectation_smul_fun, pmfExpectation_add_fun,
      pmfExpectation_const, pmfExpectation_smul_fun]
    change (1 / 2 : ℝ) * (1 + -f x * m) = (1 - f x * m) / 2
    ring
  simp_rw [hinner]
  have houter : pmfExpectation π (fun x ↦ (1 - f x * m) / 2) =
      (1 - m ^ 2) / 2 := by
    rw [show (fun x ↦ (1 - f x * m) / 2) =
        (1 / 2 : ℝ) • ((fun _ ↦ (1 : ℝ)) + (-m) • f) by
      funext x
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring,
      pmfExpectation_smul_fun, pmfExpectation_add_fun,
      pmfExpectation_const, pmfExpectation_smul_fun]
    change (1 / 2 : ℝ) * (1 + -m * m) = (1 - m ^ 2) / 2
    ring
  rw [houter]
  have hvariance : pmfExpectation π (fun x ↦ (f x - m) ^ 2) = 1 - m ^ 2 := by
    rw [show (fun x ↦ (f x - m) ^ 2) =
        (fun x ↦ f x ^ 2) + (-2 * m) • f + (fun _ ↦ m ^ 2) by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring,
      pmfExpectation_add_fun, pmfExpectation_add_fun,
      pmfExpectation_sq_eq_one_of_hasSignRange π hf,
      pmfExpectation_smul_fun, pmfExpectation_const]
    change 1 + (-2 * m) * m + m ^ 2 = 1 - m ^ 2
    ring
  change (1 - m ^ 2) / 2 = (1 / 2 : ℝ) *
    pmfExpectation π (fun x ↦ (f x - m) ^ 2)
  rw [hvariance]
  ring

/-- Coordinate projection is unchanged when its queried coordinate is replaced. -/
theorem coordinateProjection_replaceCoordinate
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (f : ProductL2 Ω n) (x : Fin n → Ω) (ω : Ω) :
    coordinateProjection π i f (replaceCoordinate x i ω) =
      coordinateProjection π i f x := by
  unfold coordinateProjection
  apply projectOnCoordinates_dependsOnly π (Finset.univ.erase i) f
  intro j hj
  have hji : j ≠ i := by simpa using hj
  simp [replaceCoordinate, Function.update_of_ne hji]

/-- Pointwise conditional variance is the coordinate projection of the squared Laplacian. -/
theorem coordinateConditionalVariance_eq_coordinateProjection_sq_laplacian
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) (x : Fin n → Ω) :
    coordinateConditionalVariance π f i x =
      coordinateProjection π i
        (fun z ↦ productCoordinateLaplacian π i f z ^ 2) x := by
  rw [coordinateConditionalVariance, coordinateProjection_apply]
  simp only [productCoordinateLaplacian, Pi.sub_apply]
  have hm : pmfExpectation π (fun ω ↦ f (replaceCoordinate x i ω)) =
      coordinateProjection π i f x := by
    rw [← coordinateProjection_apply]
  rw [hm]
  apply congrArg (pmfExpectation π)
  funext ω
  rw [coordinateProjection_replaceCoordinate]

/-- Projection preserves the global mean. -/
theorem FiniteFourierBasis.productMean_projectOnCoordinates
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) :
    productMean π (projectOnCoordinates π J f) = productMean π f := by
  rw [← B.fourierCoeff_zeroMultiIndex,
    B.fourierCoeff_projectOnCoordinates]
  have hzero : multiIndexSupport B.zeroIndex (B.zeroMultiIndex n) = ∅ := by
    ext i
    simp [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex]
  rw [hzero, if_pos (Finset.empty_subset J), B.fourierCoeff_zeroMultiIndex]

/-- Proposition 8.24: influence is the expectation of the conditional coordinate variance. -/
theorem FiniteFourierBasis.productInfluence_eq_expect_coordinateConditionalVariance
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    productInfluence π f i =
      productMean π (coordinateConditionalVariance π f i) := by
  rw [show coordinateConditionalVariance π f i =
      coordinateProjection π i
        (fun z ↦ productCoordinateLaplacian π i f z ^ 2) by
    funext x
    exact coordinateConditionalVariance_eq_coordinateProjection_sq_laplacian π f i x]
  unfold coordinateProjection
  rw [B.productMean_projectOnCoordinates]
  unfold productInfluence productMean productInner
  rw [pmfInner_eq_expect]
  congr 1
  funext x
  ring

/-- The global weighted `L¹` norm of a coordinate Laplacian. -/
noncomputable def productLaplacianL1
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) : ℝ :=
  productMean π fun x ↦ |productCoordinateLaplacian π i f x|

/-- Conditional expected absolute Laplacian equals the conditional coordinate variance for a
sign-range function. -/
theorem coordinateProjection_abs_laplacian_eq_coordinateConditionalVariance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) (i : Fin n) :
    coordinateProjection π i
      (fun x ↦ |productCoordinateLaplacian π i f x|) =
        coordinateConditionalVariance π f i := by
  funext x
  rw [coordinateProjection_apply]
  let z : Ω → ℝ := fun ω ↦ f (replaceCoordinate x i ω)
  have hz : HasSignRange z := fun ω ↦ hf _
  have hmean : pmfExpectation π z = coordinateProjection π i f x := by
    exact (coordinateProjection_apply π i f x).symm
  change pmfExpectation π (fun ω ↦
    |f (replaceCoordinate x i ω) -
      coordinateProjection π i f (replaceCoordinate x i ω)|) = _
  simp_rw [coordinateProjection_replaceCoordinate π i f x]
  unfold coordinateConditionalVariance
  rw [← hmean]
  change pmfExpectation π (fun ω ↦ |z ω - pmfExpectation π z|) =
    pmfExpectation π (fun ω ↦ (z ω - pmfExpectation π z) ^ 2)
  exact pmfExpectation_abs_sub_mean_eq_variance_of_hasSignRange π hz

/-- Proposition 8.24, Boolean-valued case: influence is also the `L¹` norm of the coordinate
Laplacian. -/
theorem FiniteFourierBasis.productLaplacianL1_eq_influence_of_hasSignRange
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) (i : Fin n) :
    productLaplacianL1 π f i = productInfluence π f i := by
  unfold productLaplacianL1
  calc
    productMean π (fun x ↦ |productCoordinateLaplacian π i f x|) =
        productMean π (coordinateProjection π i
          (fun x ↦ |productCoordinateLaplacian π i f x|)) :=
      (B.productMean_projectOnCoordinates (Finset.univ.erase i) _).symm
    _ = productMean π (coordinateConditionalVariance π f i) := by
      rw [coordinateProjection_abs_laplacian_eq_coordinateConditionalVariance π f hf i]
    _ = productInfluence π f i :=
      (B.productInfluence_eq_expect_coordinateConditionalVariance f i).symm

/-- Probability that `f(x)` changes after independently resampling coordinate `i`. -/
noncomputable def coordinateResamplingDisagreementProbability
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) : ℝ :=
  productMean π fun x ↦ pmfExpectation π fun ω ↦
    if f x ≠ f (replaceCoordinate x i ω) then 1 else 0

/-- Projecting the resampling-disagreement function averages two independent copies of the
coordinate section. -/
theorem coordinateProjection_resamplingDisagreement_eq_half_variance
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) (i : Fin n) :
    coordinateProjection π i
      (fun x ↦ pmfExpectation π fun ω ↦
        if f x ≠ f (replaceCoordinate x i ω) then (1 : ℝ) else 0) =
      fun x ↦ (1 / 2 : ℝ) * coordinateConditionalVariance π f i x := by
  funext x
  rw [coordinateProjection_apply]
  let z : Ω → ℝ := fun ω ↦ f (replaceCoordinate x i ω)
  have hz : HasSignRange z := fun ω ↦ hf _
  change pmfExpectation π (fun ω' ↦ pmfExpectation π (fun ω ↦
    if f (replaceCoordinate x i ω') ≠
      f (replaceCoordinate (replaceCoordinate x i ω') i ω)
    then (1 : ℝ) else 0)) = _
  have hupdate (ω' ω : Ω) :
      replaceCoordinate (replaceCoordinate x i ω') i ω = replaceCoordinate x i ω := by
    unfold replaceCoordinate
    rw [Function.update_idem]
  simp_rw [hupdate]
  change pmfExpectation π (fun ω' ↦ pmfExpectation π (fun ω ↦
    if z ω' ≠ z ω then (1 : ℝ) else 0)) = _
  rw [pmfExpectation_independent_disagreement_eq_half_variance π hz]
  rfl

/-- Product mean respects scalar multiplication. -/
theorem productMean_smul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (c : ℝ) (f : ProductL2 Ω n) :
    productMean π (c • f) = c * productMean π f := by
  unfold productMean
  exact pmfExpectation_const_mul _ _ _

/-- Proposition 8.24, Boolean-valued case: influence is twice the coordinate-resampling
disagreement probability. -/
theorem FiniteFourierBasis.productInfluence_eq_two_mul_resamplingDisagreement
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hf : HasSignRange f) (i : Fin n) :
    productInfluence π f i =
      2 * coordinateResamplingDisagreementProbability π f i := by
  unfold coordinateResamplingDisagreementProbability
  calc
    productInfluence π f i =
        productMean π (coordinateConditionalVariance π f i) :=
      B.productInfluence_eq_expect_coordinateConditionalVariance f i
    _ = 2 * productMean π
        (coordinateProjection π i (fun x ↦ pmfExpectation π fun ω ↦
          if f x ≠ f (replaceCoordinate x i ω) then (1 : ℝ) else 0)) := by
      rw [coordinateProjection_resamplingDisagreement_eq_half_variance π f hf i]
      change productMean π (coordinateConditionalVariance π f i) =
        2 * productMean π ((1 / 2 : ℝ) • coordinateConditionalVariance π f i)
      rw [productMean_smul]
      ring
    _ = 2 * productMean π (fun x ↦ pmfExpectation π fun ω ↦
        if f x ≠ f (replaceCoordinate x i ω) then (1 : ℝ) else 0) := by
      unfold coordinateProjection
      rw [B.productMean_projectOnCoordinates]

/-! ## Coordinatewise noise operators (Exercise 8.11) -/

/-- The all-real spectral noise multiplier. It is introduced before the coordinatewise operators
because Exercise 8.11 identifies constant anisotropic parameters with this operator. -/
noncomputable def spectralProductNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  fun x ↦ ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
    B.fourierCoeff f a * B.productFunction a x

/-- Exercise 8.11: noise applied only to coordinate `i`, in the algebraic form
`Eᵢf + ρLᵢf = ρf + (1-ρ)Eᵢf`. -/
noncomputable def productSingleCoordinateNoiseOperator
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (ρ : ℝ) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  coordinateProjection π i f + ρ • productCoordinateLaplacian π i f

/-- The two affine formulas for one-coordinate noise agree. -/
theorem productSingleCoordinateNoiseOperator_eq
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (i : Fin n) (ρ : ℝ) (f : ProductL2 Ω n) :
    productSingleCoordinateNoiseOperator π i ρ f =
      ρ • f + (1 - ρ) • coordinateProjection π i f := by
  unfold productSingleCoordinateNoiseOperator productCoordinateLaplacian
  module

/-- Spectral action of one-coordinate noise. -/
theorem FiniteFourierBasis.fourierCoeff_productSingleCoordinateNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (ρ : ℝ) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (productSingleCoordinateNoiseOperator π i ρ f) a =
      (if a i = B.zeroIndex then 1 else ρ) * B.fourierCoeff f a := by
  rw [productSingleCoordinateNoiseOperator, B.fourierCoeff_add,
    B.fourierCoeff_smul, B.fourierCoeff_coordinateProjection,
    B.fourierCoeff_productCoordinateLaplacian]
  by_cases hai : a i = B.zeroIndex <;> simp [hai]

/-- Exercise 8.11(b): one-coordinate noise has the semigroup law. -/
theorem productSingleCoordinateNoiseOperator_semigroup
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (ρ σ : ℝ) (f : ProductL2 Ω n) :
    productSingleCoordinateNoiseOperator π i ρ
        (productSingleCoordinateNoiseOperator π i σ f) =
      productSingleCoordinateNoiseOperator π i (ρ * σ) f := by
  apply B.fourierCoeff_injective
  funext a
  simp_rw [B.fourierCoeff_productSingleCoordinateNoiseOperator]
  by_cases hai : a i = B.zeroIndex
  · simp [hai]
  · simp [hai]
    ring

/-- Exercise 8.11(b): coordinate noise operators on different coordinates commute. -/
theorem productSingleCoordinateNoiseOperator_comm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i j : Fin n) (ρ σ : ℝ) (f : ProductL2 Ω n) :
    productSingleCoordinateNoiseOperator π i ρ
        (productSingleCoordinateNoiseOperator π j σ f) =
      productSingleCoordinateNoiseOperator π j σ
        (productSingleCoordinateNoiseOperator π i ρ f) := by
  apply B.fourierCoeff_injective
  funext a
  simp_rw [B.fourierCoeff_productSingleCoordinateNoiseOperator]
  ring

/-- The anisotropic product-noise multiplier with one correlation parameter per coordinate. -/
noncomputable def anisotropicProductNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : Fin n → ℝ) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  fun x ↦ ∑ a,
    (∏ i, if a i = B.zeroIndex then 1 else ρ i) *
      B.fourierCoeff f a * B.productFunction a x

/-- Fourier coefficient of anisotropic product noise. -/
theorem FiniteFourierBasis.fourierCoeff_anisotropicProductNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : Fin n → ℝ) (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (anisotropicProductNoiseOperator B ρ f) a =
      (∏ i, if a i = B.zeroIndex then 1 else ρ i) * B.fourierCoeff f a := by
  let c : MultiIndex n ι → ℝ := fun b ↦
    (∏ i, if b i = B.zeroIndex then 1 else ρ i) * B.fourierCoeff f b
  have hc : ∀ x, anisotropicProductNoiseOperator B ρ f x =
      ∑ b, c b * B.productFunction b x := by
    intro x
    rfl
  have hunique := B.fourier_expansion_unique (anisotropicProductNoiseOperator B ρ f) c hc
  exact (congrFun hunique a).symm

/-- Exercise 8.11(c): equal coordinate parameters give the ordinary spectral noise operator. -/
theorem anisotropicProductNoiseOperator_const
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (f : ProductL2 Ω n) :
    anisotropicProductNoiseOperator B (fun _ ↦ ρ) f =
      spectralProductNoiseOperator B ρ f := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_anisotropicProductNoiseOperator]
  have hprod : (∏ i, if a i = B.zeroIndex then 1 else ρ) =
      ρ ^ multiIndexOrder B.zeroIndex a := by
    rw [show (fun i ↦ if a i = B.zeroIndex then 1 else ρ) =
        (fun i ↦ if i ∈ multiIndexSupport B.zeroIndex a then ρ else 1) by
      funext i
      simp [multiIndexSupport]]
    rw [Fintype.prod_ite_mem]
    simp [multiIndexOrder]
  rw [hprod]
  unfold spectralProductNoiseOperator
  have hcoeff : B.fourierCoeff (spectralProductNoiseOperator B ρ f) a =
      ρ ^ multiIndexOrder B.zeroIndex a * B.fourierCoeff f a := by
    let c : MultiIndex n ι → ℝ := fun b ↦
      ρ ^ multiIndexOrder B.zeroIndex b * B.fourierCoeff f b
    have hc : ∀ x, spectralProductNoiseOperator B ρ f x =
        ∑ b, c b * B.productFunction b x := by intro x; rfl
    exact (congrFun (B.fourier_expansion_unique
      (spectralProductNoiseOperator B ρ f) c hc) a).symm
  exact hcoeff.symm

/-- Exercise 8.11(c): setting only coordinate `i` to `ρ` gives the single-coordinate operator. -/
theorem anisotropicProductNoiseOperator_single
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (i : Fin n) (ρ : ℝ) (f : ProductL2 Ω n) :
    anisotropicProductNoiseOperator B (fun j ↦ if j = i then ρ else 1) f =
      productSingleCoordinateNoiseOperator π i ρ f := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_anisotropicProductNoiseOperator,
    B.fourierCoeff_productSingleCoordinateNoiseOperator]
  rw [Finset.prod_eq_single i]
  · by_cases hai : a i = B.zeroIndex <;> simp [hai]
  · intro j _ hji
    simp [hji]
  · simp

/-! ## Product noise and stability -/

/-- Bernoulli law used to decide whether a coordinate is retained or resampled. -/
noncomputable def productNoiseKeepPMF
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  let p := nonnegativeCorrelationProbability ρ hρ
  let hp : p ≤ 1 := nonnegativeCorrelationProbability_le_one ρ hρ
  PMF.ofFintype (fun retain : Bool ↦ cond retain p (1 - p)) (by simp [hp])

/-- Definition 8.26, one coordinate: retain `x` with probability `ρ`, otherwise draw afresh
from `π`. -/
noncomputable def productCoordinateNoisePMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Ω) : PMF Ω :=
  (productNoiseKeepPMF ρ hρ).bind fun retain ↦
    if retain then PMF.pure x else π

/-- Expectation under one-coordinate resampling is the expected convex combination. -/
theorem pmfExpectation_productCoordinateNoisePMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Ω) (f : Ω → ℝ) :
    pmfExpectation (productCoordinateNoisePMF π ρ hρ x) f =
      ρ * f x + (1 - ρ) * pmfExpectation π f := by
  let p := nonnegativeCorrelationProbability ρ hρ
  have hp : p ≤ 1 := nonnegativeCorrelationProbability_le_one ρ hρ
  have hpENN : (p : ENNReal) ≤ 1 := by exact_mod_cast hp
  have hpcoe : (p : ℝ) = ρ := rfl
  rw [productCoordinateNoisePMF, pmfExpectation_bind]
  change pmfExpectation (productNoiseKeepPMF ρ hρ)
    (fun retain ↦ pmfExpectation (if retain then PMF.pure x else π) f) = _
  have hpayoff :
      (fun retain : Bool ↦ pmfExpectation (if retain then PMF.pure x else π) f) =
      (fun retain : Bool ↦ if retain then f x else pmfExpectation π f) := by
    funext retain
    cases retain <;> simp [pmfExpectation_pure]
  rw [hpayoff]
  unfold productNoiseKeepPMF pmfExpectation
  simp only [PMF.ofFintype_apply, Fintype.sum_bool, Bool.cond_false,
    Bool.cond_true, ENNReal.coe_toReal, ↓reduceIte]
  rw [ENNReal.toReal_sub_of_le hpENN (by simp), ENNReal.toReal_one, hpcoe]
  rw [show (↑p : ENNReal).toReal = (p : ℝ) by simp, hpcoe]
  rw [if_neg (by decide : (false : Bool) ≠ true)]

/-- The one-coordinate noise law sends a basis function either to itself (at the zero index) or
to `ρ` times its value. -/
theorem FiniteFourierBasis.pmfExpectation_productCoordinateNoisePMF_basis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Ω) (a : ι) :
    pmfExpectation (productCoordinateNoisePMF π ρ hρ x) (B.basis a) =
      if a = B.zeroIndex then 1 else ρ * B.basis a x := by
  rw [pmfExpectation_productCoordinateNoisePMF, B.expect_basis]
  by_cases ha : a = B.zeroIndex
  · subst a
    simp [B.basis_zero]
  · simp [ha]

/-- Definition 8.26: independent coordinatewise product noise `Nρ(x)`. -/
noncomputable def productNoiseKernel
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Fin n → Ω) : PMF (Fin n → Ω) :=
  independentProductPMF fun i ↦ productCoordinateNoisePMF π ρ hρ (x i)

/-- Proposition 8.28 on a basis vector: product Fourier functions are eigenfunctions of product
noise, with eigenvalue `ρ ^ #α`. -/
theorem FiniteFourierBasis.pmfExpectation_productNoiseKernel_productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Ω) (a : MultiIndex n ι) :
    pmfExpectation (productNoiseKernel π ρ hρ x) (B.productFunction a) =
      ρ ^ multiIndexOrder B.zeroIndex a * B.productFunction a x := by
  classical
  rw [productNoiseKernel]
  change pmfExpectation
      (independentProductPMF fun i ↦ productCoordinateNoisePMF π ρ hρ (x i))
      (fun y ↦ ∏ i, B.basis (a i) (y i)) = _
  rw [pmfExpectation_independentProductPMF_prod
    (fun i : Fin n ↦ productCoordinateNoisePMF π ρ hρ (x i))
    (fun i y ↦ B.basis (a i) y)]
  simp_rw [B.pmfExpectation_productCoordinateNoisePMF_basis]
  calc
    (∏ i, if a i = B.zeroIndex then 1 else ρ * B.basis (a i) (x i)) =
        ∏ i, (if a i ≠ B.zeroIndex then ρ else 1) * B.basis (a i) (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hai : a i = B.zeroIndex
      · simp [hai, B.basis_zero]
      · simp [hai]
    _ = (∏ i, if a i ≠ B.zeroIndex then ρ else 1) *
        ∏ i, B.basis (a i) (x i) := Finset.prod_mul_distrib
    _ = ρ ^ multiIndexOrder B.zeroIndex a *
        ∏ i, B.basis (a i) (x i) := by
      congr 1
      rw [show (fun i ↦ if a i ≠ B.zeroIndex then ρ else 1) =
          (fun i ↦ if i ∈ multiIndexSupport B.zeroIndex a then ρ else 1) by
        funext i
        simp [multiIndexSupport]]
      rw [Fintype.prod_ite_mem]
      simp [multiIndexOrder]

/-- Definition 8.27: the product-space noise operator as conditional expectation. -/
noncomputable def productNoiseOperator
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) : ProductL2 Ω n :=
  fun x ↦ pmfExpectation (productNoiseKernel π ρ hρ x) f

/-- Product noise is additive. -/
theorem productNoiseOperator_add
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f g : ProductL2 Ω n) :
    productNoiseOperator π ρ hρ (f + g) =
      productNoiseOperator π ρ hρ f + productNoiseOperator π ρ hρ g := by
  funext x
  unfold productNoiseOperator
  simp only [Pi.add_apply]
  exact pmfExpectation_add _ _ _

/-- Product noise respects scalar multiplication. -/
theorem productNoiseOperator_smul
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (f : ProductL2 Ω n) :
    productNoiseOperator π ρ hρ (c • f) =
      c • productNoiseOperator π ρ hρ f := by
  funext x
  unfold productNoiseOperator
  simp only [Pi.smul_apply, smul_eq_mul]
  exact pmfExpectation_const_mul _ _ _

/-- Proposition 8.28: pointwise spectral expansion of the product noise operator. -/
theorem FiniteFourierBasis.productNoiseOperator_fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (x : Fin n → Ω) :
    productNoiseOperator π ρ hρ f x =
      ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
        B.fourierCoeff f a * B.productFunction a x := by
  classical
  unfold productNoiseOperator
  calc
    pmfExpectation (productNoiseKernel π ρ hρ x) f =
        pmfExpectation (productNoiseKernel π ρ hρ x)
          (fun y ↦ ∑ a, B.fourierCoeff f a * B.productFunction a y) := by
      apply congrArg (pmfExpectation (productNoiseKernel π ρ hρ x))
      funext y
      exact B.fourier_expansion f y
    _ = ∑ a, pmfExpectation (productNoiseKernel π ρ hρ x)
        (fun y ↦ B.fourierCoeff f a * B.productFunction a y) := by
      rw [pmfExpectation_sum]
    _ = ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
        B.fourierCoeff f a * B.productFunction a x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pmfExpectation_const_mul,
        B.pmfExpectation_productNoiseKernel_productFunction]
      ring

/-- The Fourier coefficient of product noise is multiplied by `ρ ^ #α`. -/
theorem FiniteFourierBasis.fourierCoeff_productNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (productNoiseOperator π ρ hρ f) a =
      ρ ^ multiIndexOrder B.zeroIndex a * B.fourierCoeff f a := by
  classical
  let c : MultiIndex n ι → ℝ := fun b ↦
    ρ ^ multiIndexOrder B.zeroIndex b * B.fourierCoeff f b
  have hc : ∀ x, productNoiseOperator π ρ hρ f x =
      ∑ b, c b * B.productFunction b x := by
    intro x
    rw [B.productNoiseOperator_fourier_expansion]
  have hunique := B.fourier_expansion_unique (productNoiseOperator π ρ hρ f) c hc
  exact (congrFun hunique a).symm

/-- Exercise 8.7: product noise is self-adjoint. -/
theorem productNoiseOperator_selfAdjoint
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f g : ProductL2 Ω n) :
    productInner π n f (productNoiseOperator π ρ hρ g) =
      productInner π n (productNoiseOperator π ρ hρ f) g := by
  rw [B.plancherel, B.plancherel]
  simp_rw [B.fourierCoeff_productNoiseOperator]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Definition 8.27: noise stability. -/
noncomputable def productNoiseStability
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) : ℝ :=
  productInner π n f (productNoiseOperator π ρ hρ f)

/-- Proposition 8.28: spectral formula for product-space noise stability. -/
theorem FiniteFourierBasis.productNoiseStability_eq_sum
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) :
    productNoiseStability π ρ hρ f =
      ∑ a, ρ ^ multiIndexOrder B.zeroIndex a * B.fourierCoeff f a ^ 2 := by
  rw [productNoiseStability, B.plancherel]
  simp_rw [B.fourierCoeff_productNoiseOperator]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- On `[0,1]`, the spectral extension agrees with the probabilistic product noise operator. -/
theorem spectralProductNoiseOperator_eq_productNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) :
    spectralProductNoiseOperator B ρ f = productNoiseOperator π ρ hρ f := by
  funext x
  exact (B.productNoiseOperator_fourier_expansion ρ hρ f x).symm

/-- The ordinary product noise operator obeys the semigroup law. -/
theorem productNoiseOperator_semigroup
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ σ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) :
    productNoiseOperator π ρ hρ (productNoiseOperator π σ hσ f) =
      productNoiseOperator π (ρ * σ)
        ⟨mul_nonneg hρ.1 hσ.1, mul_le_one₀ hρ.2 hσ.1 hσ.2⟩ f := by
  apply B.fourierCoeff_injective
  funext a
  simp_rw [B.fourierCoeff_productNoiseOperator]
  rw [mul_pow]
  ring

/-! ## Stable influences -/

/-- Definition 8.30, basis-free form: `ρ⁻¹ Stabρ[Lᵢf]` for `ρ ∈ (0,1]`. -/
noncomputable def productStableInfluence
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (i : Fin n) : ℝ :=
  ρ⁻¹ * productNoiseStability π ρ ⟨hρ.1.le, hρ.2⟩
    (productCoordinateLaplacian π i f)

/-- Total stable influence. -/
noncomputable def productTotalStableInfluence
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (f : ProductL2 Ω n) : ℝ :=
  ∑ i, productStableInfluence π ρ hρ f i

/-- The spectral stable-influence polynomial, defined for every real `ρ`. On `(0,1]` this is the
basis-free stable influence; at `ρ = 0` it gives Exercise 8.13's continuous extension. -/
noncomputable def stableInfluencePolynomial
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (f : ProductL2 Ω n) (i : Fin n) : ℝ :=
  ∑ a with a i ≠ B.zeroIndex,
    ρ ^ (multiIndexOrder B.zeroIndex a - 1) * B.fourierCoeff f a ^ 2

/-- A nonzero entry belongs to the support, so its multi-index has positive order. -/
theorem multiIndexOrder_pos_of_ne
    {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) (i : Fin n)
    (hai : a i ≠ zeroIndex) :
    0 < multiIndexOrder zeroIndex a := by
  rw [multiIndexOrder, Finset.card_pos]
  exact ⟨i, by simp [multiIndexSupport, hai]⟩

/-- Definition 8.30: the basis-free stable influence has the expected spectral formula. -/
theorem FiniteFourierBasis.productStableInfluence_eq_polynomial
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (i : Fin n) :
    productStableInfluence π ρ hρ f i = stableInfluencePolynomial B ρ f i := by
  classical
  rw [productStableInfluence, B.productNoiseStability_eq_sum, Finset.mul_sum]
  simp_rw [B.fourierCoeff_productCoordinateLaplacian]
  unfold stableInfluencePolynomial
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hai : a i = B.zeroIndex
  · simp [hai]
  · simp only [if_pos hai]
    have horder := multiIndexOrder_pos_of_ne B.zeroIndex a i hai
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt horder)
    rw [hk]
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [ne_of_gt hρ.1]

/-- Stable influence is nonnegative on `(0,1]`. -/
theorem productStableInfluence_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (i : Fin n) :
    0 ≤ productStableInfluence π ρ hρ f i := by
  rw [B.productStableInfluence_eq_polynomial]
  unfold stableInfluencePolynomial
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _)

/-- Total stable influence is the support-order weighted Fourier sum. -/
theorem FiniteFourierBasis.productTotalStableInfluence_eq_sum
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1)
    (f : ProductL2 Ω n) :
    productTotalStableInfluence π ρ hρ f =
      ∑ a, (multiIndexOrder B.zeroIndex a : ℝ) *
        ρ ^ (multiIndexOrder B.zeroIndex a - 1) * B.fourierCoeff f a ^ 2 := by
  classical
  unfold productTotalStableInfluence
  simp_rw [B.productStableInfluence_eq_polynomial, stableInfluencePolynomial,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [multiIndexOrder_cast_eq_sum_indicator, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hai : a i = B.zeroIndex <;> simp [hai]

/-- The stable-influence polynomial is continuous in the correlation parameter. -/
theorem continuous_stableInfluencePolynomial
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    Continuous fun ρ ↦ stableInfluencePolynomial B ρ f i := by
  unfold stableInfluencePolynomial
  fun_prop

/-- Exercise 8.13: at zero correlation, only order-one coefficients survive. -/
theorem FiniteFourierBasis.stableInfluencePolynomial_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    stableInfluencePolynomial B 0 f i =
      ∑ a with multiIndexOrder B.zeroIndex a = 1 ∧ a i ≠ B.zeroIndex,
        B.fourierCoeff f a ^ 2 := by
  classical
  unfold stableInfluencePolynomial
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hai : a i = B.zeroIndex
  · simp [hai]
  · have horder := multiIndexOrder_pos_of_ne B.zeroIndex a i hai
    by_cases hone : multiIndexOrder B.zeroIndex a = 1
    · simp [hai, hone]
    · have htwo : 0 < multiIndexOrder B.zeroIndex a - 1 := by omega
      simp [hai, hone, zero_pow htwo.ne']

/-- The continuous extension of stable influence tends to its order-one value as `ρ → 0`. -/
theorem FiniteFourierBasis.tendsto_stableInfluencePolynomial_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    Filter.Tendsto (fun ρ ↦ stableInfluencePolynomial B ρ f i)
      (nhds 0) (nhds (∑ a with multiIndexOrder B.zeroIndex a = 1 ∧
        a i ≠ B.zeroIndex, B.fourierCoeff f a ^ 2)) := by
  rw [← B.stableInfluencePolynomial_zero f i]
  exact (continuous_stableInfluencePolynomial B f i).continuousAt

/-- The total `(1-δ)`-stable influence is at most `1/δ` when variance is at most one. The
arithmetic kernel is reused from Chapter 2's `card_mul_one_sub_pow_le_inv`. -/
theorem FiniteFourierBasis.productTotalStableInfluence_one_sub_le_inv
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hvar : productVariance π f ≤ 1)
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    productTotalStableInfluence π (1 - δ)
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ f ≤ 1 / δ := by
  rw [B.productTotalStableInfluence_eq_sum]
  calc
    (∑ a, (multiIndexOrder B.zeroIndex a : ℝ) *
        (1 - δ) ^ (multiIndexOrder B.zeroIndex a - 1) *
          B.fourierCoeff f a ^ 2) ≤
        ∑ a, if a ≠ B.zeroMultiIndex n
          then (1 / δ) * B.fourierCoeff f a ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : a = B.zeroMultiIndex n
      · subst a
        simp [multiIndexOrder, multiIndexSupport,
          FiniteFourierBasis.zeroMultiIndex]
      · rw [if_pos ha]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have horder : 0 < multiIndexOrder B.zeroIndex a := by
          rw [multiIndexOrder, Finset.card_pos]
          by_contra hempty
          have hzero : a = B.zeroMultiIndex n := by
            funext i
            have : i ∉ multiIndexSupport B.zeroIndex a := fun hi ↦ hempty ⟨i, hi⟩
            simpa [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex] using this
          exact ha hzero
        exact card_mul_one_sub_pow_le_inv δ ⟨hδ.1, hδ.2.le⟩
          (multiIndexOrder B.zeroIndex a) horder
    _ = (1 / δ) * productVariance π f := by
      rw [B.variance_eq_sum_sq_fourierCoeff, Finset.mul_sum,
        Finset.sum_filter]
    _ ≤ (1 / δ) * 1 := by
      exact mul_le_mul_of_nonneg_left hvar (one_div_nonneg.mpr hδ.1.le)
    _ = 1 / δ := mul_one _

/-- Proposition 8.31: at most `1/(δ ε)` coordinates have stable influence at least `ε`. -/
theorem FiniteFourierBasis.card_stableInfluencePolynomial_ge_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hvar : productVariance π f ≤ 1)
    (δ ε : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ((Finset.univ.filter fun i : Fin n ↦
      ε ≤ stableInfluencePolynomial B (1 - δ) f i).card : ℝ) ≤
        1 / (δ * ε) := by
  let J := Finset.univ.filter fun i : Fin n ↦
    ε ≤ stableInfluencePolynomial B (1 - δ) f i
  have hρ : 1 - δ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hsum_lower : (J.card : ℝ) * ε ≤
      ∑ i ∈ J, stableInfluencePolynomial B (1 - δ) f i := by
    calc
      (J.card : ℝ) * ε = ∑ _i ∈ J, ε := by simp
      _ ≤ ∑ i ∈ J, stableInfluencePolynomial B (1 - δ) f i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hnonneg (i : Fin n) :
      0 ≤ stableInfluencePolynomial B (1 - δ) f i := by
    rw [← B.productStableInfluence_eq_polynomial (1 - δ) hρ]
    exact productStableInfluence_nonneg B (1 - δ) hρ f i
  have hsubset : ∑ i ∈ J, stableInfluencePolynomial B (1 - δ) f i ≤
      productTotalStableInfluence π (1 - δ) hρ f := by
    unfold productTotalStableInfluence
    simp_rw [B.productStableInfluence_eq_polynomial]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp [J])
      (fun i _ _ ↦ hnonneg i)
  have hbound : (J.card : ℝ) * ε ≤ 1 / δ :=
    hsum_lower.trans (hsubset.trans
      (B.productTotalStableInfluence_one_sub_le_inv f hvar δ hδ))
  change (J.card : ℝ) ≤ 1 / (δ * ε)
  rw [show 1 / (δ * ε) = (1 / δ) / ε by
    field_simp [ne_of_gt hδ.1, ne_of_gt hε.1]]
  exact (le_div_iff₀ hε.1).2 hbound

/-- Exercise 8.13, endpoint `δ = 1`: the same cardinal bound holds for the continuous
zero-correlation extension. -/
theorem FiniteFourierBasis.card_stableInfluencePolynomial_zero_ge_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (hvar : productVariance π f ≤ 1)
    (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ((Finset.univ.filter fun i : Fin n ↦
      ε ≤ stableInfluencePolynomial B 0 f i).card : ℝ) ≤ 1 / ε := by
  let J := Finset.univ.filter fun i : Fin n ↦ ε ≤ stableInfluencePolynomial B 0 f i
  have hsum_lower : (J.card : ℝ) * ε ≤
      ∑ i ∈ J, stableInfluencePolynomial B 0 f i := by
    calc
      (J.card : ℝ) * ε = ∑ _i ∈ J, ε := by simp
      _ ≤ ∑ i ∈ J, stableInfluencePolynomial B 0 f i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have htotal : (∑ i, stableInfluencePolynomial B 0 f i) ≤ 1 := by
    calc
      (∑ i, stableInfluencePolynomial B 0 f i) =
          ∑ a with multiIndexOrder B.zeroIndex a = 1,
            B.fourierCoeff f a ^ 2 := by
        simp_rw [B.stableInfluencePolynomial_zero, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        by_cases horder : multiIndexOrder B.zeroIndex a = 1
        · have hone : (∑ i, if a i ≠ B.zeroIndex then (1 : ℝ) else 0) = 1 := by
            rw [← multiIndexOrder_cast_eq_sum_indicator, horder]
            norm_num
          rw [if_pos horder]
          calc
            (∑ i, if multiIndexOrder B.zeroIndex a = 1 ∧ a i ≠ B.zeroIndex
                then B.fourierCoeff f a ^ 2 else 0) =
                ∑ i, (if a i ≠ B.zeroIndex then (1 : ℝ) else 0) *
                  B.fourierCoeff f a ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              by_cases hai : a i = B.zeroIndex <;> simp [hai, horder]
            _ = (∑ i, if a i ≠ B.zeroIndex then (1 : ℝ) else 0) *
                B.fourierCoeff f a ^ 2 := by rw [Finset.sum_mul]
            _ = B.fourierCoeff f a ^ 2 := by rw [hone, one_mul]
        · simp [horder]
      _ ≤ ∑ a with a ≠ B.zeroMultiIndex n, B.fourierCoeff f a ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          have horder : multiIndexOrder B.zeroIndex a = 1 :=
            (Finset.mem_filter.mp ha).2
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ a, ?_⟩
          intro hzero
          subst a
          simp [multiIndexOrder, multiIndexSupport,
            FiniteFourierBasis.zeroMultiIndex] at horder
        · intro a _ _
          exact sq_nonneg _
      _ = productVariance π f := (B.variance_eq_sum_sq_fourierCoeff f).symm
      _ ≤ 1 := hvar
  have hsubset : ∑ i ∈ J, stableInfluencePolynomial B 0 f i ≤
      ∑ i, stableInfluencePolynomial B 0 f i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (by simp [J])
    intro i _ _
    unfold stableInfluencePolynomial
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _)
  have hbound : (J.card : ℝ) * ε ≤ 1 :=
    hsum_lower.trans (hsubset.trans htotal)
  change (J.card : ℝ) ≤ 1 / ε
  exact (le_div_iff₀ hε.1).2 (by simpa using hbound)

/-! ## Basis-free degree -/

/-- A function is a sum of `k`-juntas when it is the sum of one term for each coordinate set,
with the `J` term depending only on `J` and vanishing when `|J| > k`. This is a finite,
basis-free formulation of Definition 8.32. -/
def IsSumOfJuntasAtMost
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) (k : ℕ) : Prop :=
  ∃ terms : Finset (Fin n) → ProductL2 Ω n,
    (∀ J, DependsOnlyOnCoordinates (terms J) J) ∧
    (∀ J, k < J.card → terms J = 0) ∧
    f = ∑ J, terms J

/-- Every function on `n` coordinates is a sum of `n`-juntas. -/
theorem isSumOfJuntasAtMost_dimension
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) :
    IsSumOfJuntasAtMost f n := by
  classical
  let terms : Finset (Fin n) → ProductL2 Ω n := fun J ↦
    if J = Finset.univ then f else 0
  refine ⟨terms, ?_, ?_, ?_⟩
  · intro J
    by_cases hJ : J = Finset.univ
    · subst J
      intro x y hxy
      congr 1
      funext i
      exact hxy i (Finset.mem_univ i)
    · simp [terms, hJ, DependsOnlyOnCoordinates]
  · intro J hcard
    have hle : J.card ≤ n := by
      simpa using Finset.card_le_univ J
    omega
  · rw [show (∑ J, terms J) = f by
      classical
      rw [Finset.sum_eq_single Finset.univ]
      · simp [terms]
      · intro J _ hJ
        simp [terms, hJ]
      · simp]

/-- O'Donnell, Definition 8.32: the least junta size whose junta sums contain `f`. -/
noncomputable def productDegree
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) : ℕ := by
  classical
  exact Nat.find ⟨n, isSumOfJuntasAtMost_dimension f⟩

/-- The defining witness for basis-free degree. -/
theorem isSumOfJuntasAtMost_productDegree
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) :
    IsSumOfJuntasAtMost f (productDegree f) :=
  by
    classical
    exact Nat.find_spec ⟨n, isSumOfJuntasAtMost_dimension f⟩

/-- Basis-free degree is minimal among all junta-sum bounds. -/
theorem productDegree_le_of_isSumOfJuntasAtMost
    {Ω : Type*} {n : ℕ} {f : ProductL2 Ω n} {k : ℕ}
    (hf : IsSumOfJuntasAtMost f k) :
    productDegree f ≤ k := by
  classical
  exact Nat.find_min' ⟨n, isSumOfJuntasAtMost_dimension f⟩ hf

/-- Fourier coefficients commute with a finite sum of functions. -/
theorem FiniteFourierBasis.fourierCoeff_sum
    {Ω κ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype κ] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : κ → ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (∑ j, f j) a = ∑ j, B.fourierCoeff (f j) a := by
  unfold FiniteFourierBasis.fourierCoeff
  rw [show (fun x ↦ (∑ j, f j) x * B.productFunction a x) =
      (fun x ↦ ∑ j, f j x * B.productFunction a x) by
    funext x
    rw [Finset.sum_apply, Finset.sum_mul]]
  rw [pmfExpectation_sum]

/-- A product Fourier function depends only on its multi-index support. -/
theorem FiniteFourierBasis.productFunction_dependsOnly_support
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (a : MultiIndex n ι) :
    DependsOnlyOnCoordinates (B.productFunction a)
      (multiIndexSupport B.zeroIndex a) := by
  intro x y hxy
  unfold FiniteFourierBasis.productFunction
  apply Finset.prod_congr rfl
  intro i _
  by_cases hai : a i = B.zeroIndex
  · simp [hai, B.basis_zero]
  · rw [hxy i (by simp [multiIndexSupport, hai])]

/-- The Fourier component whose multi-indices have exactly support `J`. -/
noncomputable def FiniteFourierBasis.fourierComponentAtSupport
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (J : Finset (Fin n)) : ProductL2 Ω n :=
  ∑ a with multiIndexSupport B.zeroIndex a = J,
    B.fourierCoeff f a • B.productFunction a

/-- A support component depends only on its named coordinate set. -/
theorem FiniteFourierBasis.fourierComponentAtSupport_dependsOnly
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (J : Finset (Fin n)) :
    DependsOnlyOnCoordinates (B.fourierComponentAtSupport f J) J := by
  intro x y hxy
  unfold FiniteFourierBasis.fourierComponentAtSupport
  rw [Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hsupport : multiIndexSupport B.zeroIndex a = J :=
    (Finset.mem_filter.mp ha).2
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  apply B.productFunction_dependsOnly_support a
  simpa [hsupport] using hxy

/-- Fourier coefficient of one exact-support component. -/
theorem FiniteFourierBasis.fourierCoeff_fourierComponentAtSupport
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (J : Finset (Fin n)) (a : MultiIndex n ι) :
    B.fourierCoeff (B.fourierComponentAtSupport f J) a =
      if multiIndexSupport B.zeroIndex a = J then B.fourierCoeff f a else 0 := by
  classical
  unfold FiniteFourierBasis.fourierComponentAtSupport
  rw [Finset.sum_filter, B.fourierCoeff_sum]
  simp_rw [B.fourierCoeff_ite, B.fourierCoeff_smul, B.fourierCoeff_zero,
    B.fourierCoeff_productFunction]
  by_cases ha : multiIndexSupport B.zeroIndex a = J
  · rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hba
      simp [hba]
    · simp
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hba : b = a
    · subst b
      simp [ha]
    · simp [hba]

/-- The exact-support components sum to the original function. -/
theorem FiniteFourierBasis.sum_fourierComponentAtSupport
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    ∑ J, B.fourierComponentAtSupport f J = f := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_sum]
  simp_rw [B.fourierCoeff_fourierComponentAtSupport]
  rw [Finset.sum_eq_single (multiIndexSupport B.zeroIndex a)]
  · simp
  · intro J _ hJ
    simp [Ne.symm hJ]
  · simp

/-- A support component vanishes when all coefficients on that support vanish. -/
theorem FiniteFourierBasis.fourierComponentAtSupport_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (J : Finset (Fin n))
    (hzero : ∀ a, multiIndexSupport B.zeroIndex a = J → B.fourierCoeff f a = 0) :
    B.fourierComponentAtSupport f J = 0 := by
  unfold FiniteFourierBasis.fourierComponentAtSupport
  apply Finset.sum_eq_zero
  intro a ha
  rw [hzero a (Finset.mem_filter.mp ha).2, zero_smul]

/-- A junta-sum bound forces all Fourier coefficients of larger support order to vanish. -/
theorem FiniteFourierBasis.fourierCoeff_eq_zero_of_isSumOfJuntasAtMost
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n k : ℕ}
    {f : ProductL2 Ω n} (hf : IsSumOfJuntasAtMost f k)
    (a : MultiIndex n ι) (ha : k < multiIndexOrder B.zeroIndex a) :
    B.fourierCoeff f a = 0 := by
  classical
  obtain ⟨terms, hdepends, hlarge, hsum⟩ := hf
  rw [hsum, B.fourierCoeff_sum]
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : k < J.card
  · rw [hlarge J hJ]
    exact B.fourierCoeff_zero a
  · apply B.fourierCoeff_eq_zero_of_dependsOnly (hdepends J)
    intro hsubset
    have hcard : multiIndexOrder B.zeroIndex a ≤ J.card := by
      rw [multiIndexOrder]
      exact Finset.card_le_card hsubset
    omega

/-- Conversely, a Fourier support-order bound gives a basis-free sum of `k`-juntas. -/
theorem FiniteFourierBasis.isSumOfJuntasAtMost_of_fourierCoeff_order
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n k : ℕ}
    (f : ProductL2 Ω n)
    (hcoeff : ∀ a, k < multiIndexOrder B.zeroIndex a → B.fourierCoeff f a = 0) :
    IsSumOfJuntasAtMost f k := by
  refine ⟨B.fourierComponentAtSupport f, B.fourierComponentAtSupport_dependsOnly f, ?_, ?_⟩
  · intro J hJ
    apply B.fourierComponentAtSupport_eq_zero
    intro a ha
    apply hcoeff a
    rw [multiIndexOrder, ha]
    exact hJ
  · exact (B.sum_fourierComponentAtSupport f).symm

/-- Spectral degree: maximum support order of a nonzero Fourier coefficient. -/
noncomputable def FiniteFourierBasis.spectralDegree
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) : ℕ :=
  (Finset.univ.filter fun a ↦ B.fourierCoeff f a ≠ 0).sup
    (multiIndexOrder B.zeroIndex)

/-- Spectral degree is at most `k` exactly when all coefficients above order `k` vanish. -/
theorem FiniteFourierBasis.spectralDegree_le_iff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) :
    B.spectralDegree f ≤ k ↔
      ∀ a, k < multiIndexOrder B.zeroIndex a → B.fourierCoeff f a = 0 := by
  classical
  constructor
  · intro hdegree a horder
    by_contra hcoeff
    have hmem : a ∈ Finset.univ.filter fun b ↦ B.fourierCoeff f b ≠ 0 := by
      simp [hcoeff]
    have hle : multiIndexOrder B.zeroIndex a ≤ B.spectralDegree f :=
      Finset.le_sup hmem
    omega
  · intro hcoeff
    unfold spectralDegree
    apply Finset.sup_le
    intro a ha
    have hne : B.fourierCoeff f a ≠ 0 := (Finset.mem_filter.mp ha).2
    by_contra horder
    exact hne (hcoeff a (by omega))

/-- Proposition 8.33: basis-free junta-sum degree equals maximum Fourier support order for every
product Fourier basis. -/
theorem FiniteFourierBasis.productDegree_eq_spectralDegree
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productDegree f = B.spectralDegree f := by
  apply Nat.le_antisymm
  · apply productDegree_le_of_isSumOfJuntasAtMost
    apply B.isSumOfJuntasAtMost_of_fourierCoeff_order
    exact (B.spectralDegree_le_iff f (B.spectralDegree f)).mp le_rfl
  · rw [B.spectralDegree_le_iff]
    exact B.fourierCoeff_eq_zero_of_isSumOfJuntasAtMost
      (isSumOfJuntasAtMost_productDegree f)

/-! ## Compatibility with the canonical uniform sign-cube API -/

/-- The independent product of uniform finite laws is the uniform law on the function space. -/
theorem productProbabilityPMF_uniform
    {V D : Type*} [Fintype V] [DecidableEq V] [Fintype D] [Nonempty D] :
    independentProductPMF (fun _ : V ↦ uniformPMF D) = uniformPMF (V → D) := by
  classical
  ext assignment
  simp [uniformPMF, PMF.uniformOfFintype_apply, Fintype.card_pi,
    ENNReal.inv_pow]

/-- In particular, the Chapter 8 product law agrees with the canonical uniform sign-cube law. -/
theorem productProbabilityPMF_uniformSign (n : ℕ) :
    productProbabilityPMF (uniformPMF Sign) n = uniformPMF {−1,1}^[n] := by
  exact productProbabilityPMF_uniform

/-- Binary multi-indices are equivalent to subsets through their nonzero supports. -/
def signMultiIndexEquivFinset (n : ℕ) :
    MultiIndex n (Fin 2) ≃ Finset (Fin n) where
  toFun := signMultiIndexSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv a := by
    funext i
    by_cases hai : a i = 0
    · simp [signMultiIndexSupport, multiIndexSupport, hai]
    · have hone : a i = 1 := Fin.eq_one_of_ne_zero (a i) hai
      simp [signMultiIndexSupport, multiIndexSupport, hone]
  right_inv S := by
    ext i
    simp [signMultiIndexSupport, multiIndexSupport]

/-- Product Fourier coefficients for the sign-site basis are exactly the existing subset-indexed
Walsh coefficients. -/
theorem signSiteFourierBasis_fourierCoeff_eq_fourierCoeff
    {n : ℕ} (f : {−1,1}^[n] → ℝ) (a : MultiIndex n (Fin 2)) :
    signSiteFourierBasis.fourierCoeff f a =
      fourierCoeff f (signMultiIndexSupport a) := by
  unfold FiniteFourierBasis.fourierCoeff fourierCoeff
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  rw [signSiteFourierBasis_productFunction_eq_monomial]

/-- The sign multi-index order is the cardinality of its subset support. -/
@[simp] theorem signMultiIndex_order (a : MultiIndex n (Fin 2)) :
    multiIndexOrder (0 : Fin 2) a = (signMultiIndexSupport a).card :=
  rfl

/-- Product mean under uniform signs is the existing canonical mean. -/
theorem productMean_uniformSign (f : {−1,1}^[n] → ℝ) :
    productMean (uniformPMF Sign) f = mean f := by
  unfold productMean mean
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect]

/-- Product second moment under uniform signs is the canonical normalized second moment. -/
theorem productSecondMoment_uniformSign (f : {−1,1}^[n] → ℝ) :
    productSecondMoment (uniformPMF Sign) f = 𝔼 x, f x ^ 2 := by
  unfold productSecondMoment
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect]

/-- Product variance specializes to Chapter 1's canonical variance. -/
theorem productVariance_uniformSign (f : {−1,1}^[n] → ℝ) :
    productVariance (uniformPMF Sign) f = variance f := by
  unfold productVariance variance
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect,
    productMean_uniformSign]

/-- Product covariance specializes to Chapter 1's canonical covariance. -/
theorem productCovariance_uniformSign (f g : {−1,1}^[n] → ℝ) :
    productCovariance (uniformPMF Sign) f g = covariance f g := by
  unfold productCovariance covariance
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect,
    productMean_uniformSign, productMean_uniformSign]

/-- The product weighted inner product under uniform signs is FABL's canonical normalized inner
product. -/
theorem productInner_uniformSign (f g : {−1,1}^[n] → ℝ) :
    productInner (uniformPMF Sign) n f g = ⟪f, g⟫ᵤ := by
  unfold productInner
  rw [pmfInner_eq_expect, productProbabilityPMF_uniformSign,
    pmfExpectation_uniformPMF_eq_expect, uniformInner,
    RCLike.wInner_cWeight_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp [RCLike.inner_apply, mul_comm]

/-- The one-site form of coordinate projection on the sign cube is the average of the two sign
restrictions. -/
theorem coordinateProjection_uniformSign_apply
    (i : Fin n) (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    coordinateProjection (uniformPMF Sign) i f x =
      (f (setCoordinate x i 1) + f (setCoordinate x i (-1))) / 2 := by
  rw [coordinateProjection_apply, pmfExpectation_uniformPMF_eq_expect]
  calc
    (𝔼 ω : Sign, f (replaceCoordinate x i ω)) =
        𝔼 j : Fin 2, f (replaceCoordinate x i (finTwoSignEquiv j)) := by
      symm
      apply Fintype.expect_equiv finTwoSignEquiv
      intro j
      rfl
    _ = (f (setCoordinate x i 1) + f (setCoordinate x i (-1))) / 2 := by
      norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two,
        finTwoSignEquiv, replaceCoordinate, setCoordinate]
      ring

/-- Remark 8.18: Chapter 8 coordinate projection is exactly Chapter 2's
`coordinateExpectation`. -/
theorem coordinateProjection_uniformSign_eq_coordinateExpectation
    (i : Fin n) (f : {−1,1}^[n] → ℝ) :
    coordinateProjection (uniformPMF Sign) i f = coordinateExpectation i f := by
  funext x
  rw [coordinateProjection_uniformSign_apply, coordinateExpectation_apply]

/-- Chapter 8 coordinate Laplacian specializes to the existing Chapter 2 Laplacian. -/
theorem productCoordinateLaplacian_uniformSign_eq_coordinateLaplacian
    (i : Fin n) (f : {−1,1}^[n] → ℝ) :
    productCoordinateLaplacian (uniformPMF Sign) i f = coordinateLaplacian i f := by
  rw [productCoordinateLaplacian, coordinateLaplacian]
  change f - coordinateProjection (uniformPMF Sign) i f =
    f - coordinateExpectation i f
  rw [coordinateProjection_uniformSign_eq_coordinateExpectation]

/-- Chapter 8 influence specializes to the canonical Chapter 2 influence without changing the
old API. -/
theorem productInfluence_uniformSign_eq_influence
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    productInfluence (uniformPMF Sign) f i = influence f i := by
  rw [productInfluence, productCoordinateLaplacian_uniformSign_eq_coordinateLaplacian,
    productInner_uniformSign]
  exact uniformInner_coordinateLaplacian_self_eq_influence f i

/-- Total influence also specializes definitionally through the coordinate bridge. -/
theorem productTotalInfluence_uniformSign_eq_totalInfluence
    (f : {−1,1}^[n] → ℝ) :
    productTotalInfluence (uniformPMF Sign) f = totalInfluence f := by
  unfold productTotalInfluence totalInfluence
  apply Finset.sum_congr rfl
  intro i _
  exact productInfluence_uniformSign_eq_influence f i

/-- The generic one-coordinate noise law specializes to the existing sign resampling law. -/
theorem productCoordinateNoisePMF_uniformSign
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : Sign) :
    productCoordinateNoisePMF (uniformPMF Sign) ρ hρ x =
      coordinateResamplingNoisePMF ρ hρ x := by
  rfl

/-- The generic product noise kernel specializes to Chapter 2's resampling kernel. -/
theorem productNoiseKernel_uniformSign
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x : {−1,1}^[n]) :
    productNoiseKernel (uniformPMF Sign) ρ hρ x =
      resamplingNoiseKernel ρ hρ x := by
  rfl

/-- The generic product noise operator is exactly Chapter 2's canonical Fourier multiplier on the
uniform sign cube. -/
theorem productNoiseOperator_uniformSign_eq_noiseOperator
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    productNoiseOperator (uniformPMF Sign) ρ hρ f = noiseOperator ρ f := by
  funext x
  unfold productNoiseOperator
  rw [productNoiseKernel_uniformSign,
    resamplingNoiseKernel_eq_noiseKernel,
    ← noiseOperator_apply_eq_pmfExpectation]

/-- Product noise stability specializes to Chapter 2's canonical stability. -/
theorem productNoiseStability_uniformSign_eq_noiseStability
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    productNoiseStability (uniformPMF Sign) ρ hρ f =
      noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f := by
  rw [productNoiseStability, productNoiseOperator_uniformSign_eq_noiseOperator,
    productInner_uniformSign, noiseStability_eq_uniformInner_noiseOperator]

/-- Example 8.25: either the conditional-variance formula or the six nonconstant first-coordinate
Fourier coefficients give influence `2 / 27` for the two-site point indicator. -/
theorem productInfluence_threePointBothCIndicator :
    productInfluence (uniformPMF ThreePoint) threePointBothCIndicator 0 =
      2 / 27 := by
  classical
  rw [threePointFourierBasis.productInfluence_eq_sum_sq_fourierCoeff]
  simp_rw [threePointBothCIndicator_fourierCoeff_table]
  rw [Finset.sum_filter]
  change (∑ a : Fin 2 → Fin 3,
    if a 0 ≠ 0 then
      (threePointCIndicatorCoeff (a 0) * threePointCIndicatorCoeff (a 1)) ^ 2
    else 0) = 2 / 27
  calc
    _ = ∑ p : Fin 3 × Fin 3,
        if p.1 ≠ 0 then
          (threePointCIndicatorCoeff p.1 * threePointCIndicatorCoeff p.2) ^ 2
        else 0 := by
      exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun a ↦ by
        simp
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        if i ≠ 0 then
          (threePointCIndicatorCoeff i * threePointCIndicatorCoeff j) ^ 2
        else 0 := Fintype.sum_prod_type _
    _ = 2 / 27 := by
      have hs2 : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs6 : Real.sqrt (6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      simp only [Fin.sum_univ_three, threePointCIndicatorCoeff]
      norm_num [show (2 : Fin 3) ≠ 0 by decide]
      ring_nf at ⊢ hs2 hs6
      nlinarith

end FABL
