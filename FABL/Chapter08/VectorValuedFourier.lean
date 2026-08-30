/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Vector-valued product Fourier analysis

Book item: Exercise 8.33.
-/

open Finset Set
open scoped BigOperators BooleanCube InnerProductSpace RealInnerProductSpace

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Expectation of a vector-valued function under a finite PMF. -/
noncomputable def pmfVectorExpectation
    {Ξ V : Type*} [Fintype Ξ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : PMF Ξ) (f : Ξ → V) : V :=
  ∑ x, (μ x).toReal • f x

/-- Scalarization commutes with finite vector expectation. -/
theorem real_inner_pmfVectorExpectation
    {Ξ V : Type*} [Fintype Ξ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : PMF Ξ) (v : V) (f : Ξ → V) :
    ⟪v, pmfVectorExpectation μ f⟫_ℝ =
      pmfExpectation μ (fun x ↦ ⟪v, f x⟫_ℝ) := by
  unfold pmfVectorExpectation pmfExpectation
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [real_inner_smul_right]

/-- Vector-valued Fourier coefficient on a product basis. -/
noncomputable def FiniteFourierBasis.vectorFourierCoeff
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : (Fin n → Ω) → V) (a : MultiIndex n ι) : V :=
  pmfVectorExpectation (productProbabilityPMF π n)
    (fun x ↦ B.productFunction a x • f x)

/-- Testing a vector coefficient against a vector gives the ordinary scalar Fourier
coefficient of the scalarized function. -/
theorem FiniteFourierBasis.real_inner_vectorFourierCoeff
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : (Fin n → Ω) → V) (a : MultiIndex n ι) (v : V) :
    ⟪v, B.vectorFourierCoeff f a⟫_ℝ =
      B.fourierCoeff (fun x ↦ ⟪v, f x⟫_ℝ) a := by
  rw [FiniteFourierBasis.vectorFourierCoeff, real_inner_pmfVectorExpectation]
  unfold FiniteFourierBasis.fourierCoeff
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext x
  rw [real_inner_smul_right]
  ring

/-- Vector-valued product Fourier expansion. -/
theorem FiniteFourierBasis.vector_fourier_expansion
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : (Fin n → Ω) → V) (x : Fin n → Ω) :
    f x = ∑ a, B.productFunction a x • B.vectorFourierCoeff f a := by
  let d : V := f x - ∑ a, B.productFunction a x • B.vectorFourierCoeff f a
  have hd : ⟪d, d⟫_ℝ = 0 := by
    have hscalar := B.fourier_expansion (fun y ↦ ⟪d, f y⟫_ℝ) x
    have hinner :
        ⟪d, ∑ a, B.productFunction a x • B.vectorFourierCoeff f a⟫_ℝ =
          ∑ a, B.fourierCoeff (fun y ↦ ⟪d, f y⟫_ℝ) a *
            B.productFunction a x := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [real_inner_smul_right, B.real_inner_vectorFourierCoeff]
      ring
    dsimp [d]
    rw [inner_sub_right, hinner]
    linarith
  have hd0 : d = 0 := inner_self_eq_zero.mp hd
  dsimp [d] at hd0
  exact sub_eq_zero.mp hd0

/-- Product inner product of two vector-valued functions. -/
noncomputable def productVectorInner
    {Ω V : Type*} [Fintype Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (π : PMF Ω) {n : ℕ}
    (f g : (Fin n → Ω) → V) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦ ⟪f x, g x⟫_ℝ

/-- Exercise 8.33, vector-valued Parseval identity. -/
theorem FiniteFourierBasis.vector_parseval
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : (Fin n → Ω) → V) :
    productVectorInner π f g =
      ∑ a, ⟪B.vectorFourierCoeff f a, B.vectorFourierCoeff g a⟫_ℝ := by
  unfold productVectorInner
  rw [show (fun x ↦ ⟪f x, g x⟫_ℝ) =
      (fun x ↦ ⟪f x, ∑ a, B.productFunction a x •
        B.vectorFourierCoeff g a⟫_ℝ) by
    funext x
    rw [← B.vector_fourier_expansion g x]]
  simp_rw [inner_sum, real_inner_smul_right]
  rw [pmfExpectation_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (fun x ↦ B.productFunction a x *
      ⟪f x, B.vectorFourierCoeff g a⟫_ℝ) =
      (fun x ↦ ⟪B.vectorFourierCoeff g a,
        B.productFunction a x • f x⟫_ℝ) by
    funext x
    rw [real_inner_smul_right, real_inner_comm]
    ]
  rw [← real_inner_pmfVectorExpectation]
  rw [real_inner_comm]
  rfl

/-- Two vectors are equal when all real inner products against them agree. -/
theorem eq_of_forall_real_inner_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (h : ∀ w : V, ⟪w, u⟫_ℝ = ⟪w, v⟫_ℝ) :
    u = v := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, h]
  exact sub_self _

/-- Conditional expectation of a vector-valued function under product noise. -/
noncomputable def vectorProductNoiseOperator
    {Ω V : Type*} [Fintype Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → V) : (Fin n → Ω) → V :=
  fun x ↦ pmfVectorExpectation (productNoiseKernel π ρ hρ x) f

/-- Scalarization of vector-valued noise is the ordinary scalar product-noise operator. -/
theorem real_inner_vectorProductNoiseOperator
    {Ω V : Type*} [Fintype Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → V) (v : V) (x : Fin n → Ω) :
    ⟪v, vectorProductNoiseOperator π ρ hρ f x⟫_ℝ =
      productNoiseOperator π ρ hρ (fun y ↦ ⟪v, f y⟫_ℝ) x := by
  unfold vectorProductNoiseOperator productNoiseOperator
  exact real_inner_pmfVectorExpectation _ _ _

/-- Vector Fourier coefficients diagonalize the vector-valued noise operator. -/
theorem FiniteFourierBasis.vectorFourierCoeff_vectorProductNoiseOperator
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → V) (a : MultiIndex n ι) :
    B.vectorFourierCoeff (vectorProductNoiseOperator π ρ hρ f) a =
      ρ ^ multiIndexOrder B.zeroIndex a • B.vectorFourierCoeff f a := by
  apply eq_of_forall_real_inner_eq
  intro v
  rw [B.real_inner_vectorFourierCoeff]
  have hscalar :
      (fun x ↦ ⟪v, vectorProductNoiseOperator π ρ hρ f x⟫_ℝ) =
        productNoiseOperator π ρ hρ (fun x ↦ ⟪v, f x⟫_ℝ) := by
    funext x
    exact real_inner_vectorProductNoiseOperator π ρ hρ f v x
  rw [hscalar, B.fourierCoeff_productNoiseOperator,
    real_inner_smul_right, B.real_inner_vectorFourierCoeff]

/-- Vector-valued noise stability under the product law. -/
noncomputable def productVectorNoiseStability
    {Ω V : Type*} [Fintype Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → V) : ℝ :=
  productVectorInner π f (vectorProductNoiseOperator π ρ hρ f)

/-- Spectral formula for vector-valued product noise stability. -/
theorem FiniteFourierBasis.productVectorNoiseStability_eq_sum
    {Ω V : Type*} [Fintype Ω] [Nonempty Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : PMF Ω} {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → V) :
    productVectorNoiseStability π ρ hρ f =
      ∑ a, ρ ^ multiIndexOrder B.zeroIndex a * ‖B.vectorFourierCoeff f a‖ ^ 2 := by
  rw [productVectorNoiseStability, B.vector_parseval]
  apply Finset.sum_congr rfl
  intro a _
  rw [B.vectorFourierCoeff_vectorProductNoiseOperator,
    real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The standard probability-simplex embedding of a finite alphabet. -/
def probabilitySimplexEmbedding
    (β : Type*) [Fintype β] [DecidableEq β] (σ : β) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 fun τ ↦ if τ = σ then (1 : ℝ) else 0

@[simp] theorem real_inner_probabilitySimplexEmbedding
    (β : Type*) [Fintype β] [DecidableEq β] (a b : β) :
    ⟪probabilitySimplexEmbedding β a,
      probabilitySimplexEmbedding β b⟫_ℝ = if a = b then 1 else 0 := by
  classical
  change (∑ τ : β,
    (if τ = b then (1 : ℝ) else 0) * (if τ = a then 1 else 0)) =
      if a = b then 1 else 0
  by_cases h : a = b
  · subst b
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro τ _
    by_cases hτa : τ = a
    · subst τ
      simp [h]
    · simp [hτa]

/-- Conditional probability that two outputs agree under product noise. -/
noncomputable def productNoiseAgreementProbability
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → β) : ℝ :=
  productMean π fun x ↦
    pmfExpectation (productNoiseKernel π ρ hρ x)
      (fun y ↦ if f x = f y then 1 else 0)

/-- Vector-valued noise stability of the simplex embedding. -/
noncomputable def simplexVectorNoiseStability
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → β) : ℝ :=
  productMean π fun x ↦
    pmfExpectation (productNoiseKernel π ρ hρ x)
      (fun y ↦ ⟪probabilitySimplexEmbedding β (f x),
        probabilitySimplexEmbedding β (f y)⟫_ℝ)

/-- The conditional simplex stability is the generic vector-valued product noise stability. -/
theorem simplexVectorNoiseStability_eq_productVectorNoiseStability
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → β) :
    simplexVectorNoiseStability π ρ hρ f =
      productVectorNoiseStability π ρ hρ
        (fun x ↦ probabilitySimplexEmbedding β (f x)) := by
  unfold simplexVectorNoiseStability productVectorNoiseStability productVectorInner
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext x
  rw [real_inner_vectorProductNoiseOperator]
  rfl

/-- Exercise 8.33: simplex-valued vector noise stability is exactly agreement probability. -/
theorem simplexVectorNoiseStability_eq_agreementProbability
    {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]
    (π : PMF Ω) {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → β) :
    simplexVectorNoiseStability π ρ hρ f =
      productNoiseAgreementProbability π ρ hρ f := by
  unfold simplexVectorNoiseStability productNoiseAgreementProbability
  apply congrArg (productMean π)
  funext x
  apply congrArg (pmfExpectation (productNoiseKernel π ρ hρ x))
  funext y
  rw [real_inner_probabilitySimplexEmbedding]

end FABL
