/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter02.NoiseStability.NoiseKernels
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fourier bases for finite product spaces

Book items: Definition 8.1, Example 8.2, Notation 8.3, Notation 8.4, Definition 8.5,
Fact 8.6, Definition 8.7, Example 8.8, Remark 8.9, Example 8.10, Definition 8.11,
Definition 8.12, Proposition 8.13, Definition 8.14, Example 8.15, and Exercises 8.2--8.5.

This module develops the weighted finite-product `L²` model used throughout Chapter 8. A
single-site Fourier basis has an arbitrary finite index type with a distinguished constant-one
index. Its product basis is constructed with Mathlib's finite-dimensional basis API, while all
probability calculations use the existing finite `PMF` expectation and independent-product law.
-/

open Finset
open scoped BigOperators BooleanCube RealInnerProductSpace

@[expose] public section

namespace FABL

/-! ## Finite full-support probability spaces -/

/-- O'Donnell, Definition 8.1: a finite probability mass function has full support when every
point has nonzero mass. -/
def PMFHasFullSupport {Ω : Type*} (π : PMF Ω) : Prop :=
  ∀ x, π x ≠ 0

/-- Every mass of a full-support finite PMF has strictly positive real value. -/
theorem PMFHasFullSupport.toReal_pos {Ω : Type*} {π : PMF Ω}
    (hπ : PMFHasFullSupport π) (x : Ω) : 0 < (π x).toReal :=
  ENNReal.toReal_pos (hπ x) (π.apply_ne_top x)

/-- O'Donnell, Definition 8.1: the product law `π⊗n` on `Ωⁿ`. -/
noncomputable def productProbabilityPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ) :
    PMF (Fin n → Ω) :=
  independentProductPMF fun _ ↦ π

/-- The product law evaluates as the product of its coordinate masses. -/
@[simp] theorem productProbabilityPMF_apply
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ) (x : Fin n → Ω) :
    productProbabilityPMF π n x = ∏ i, π (x i) := by
  rfl

/-- A finite independent product of a full-support law again has full support. -/
theorem productProbabilityPMF_hasFullSupport
    {Ω : Type*} [Fintype Ω] {π : PMF Ω} (hπ : PMFHasFullSupport π) (n : ℕ) :
    PMFHasFullSupport (productProbabilityPMF π n) := by
  intro x
  simp only [productProbabilityPMF_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hπ (x i)

/-- The real function space denoted `L²(Ωⁿ, π⊗n)` in Definition 8.1. The probability law is
kept explicit because the same finite function type may be studied under several laws. -/
abbrev ProductL2 (Ω : Type*) (n : ℕ) := (Fin n → Ω) → ℝ

/-- The PMF-weighted real inner product `⟨f,g⟩ = 𝔼[f g]`. -/
noncomputable def pmfInner {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (f g : Ω → ℝ) : ℝ :=
  pmfExpectation π fun x ↦ f x * g x

/-- The weighted inner product is exactly the existing finite PMF expectation. -/
theorem pmfInner_eq_expect {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (f g : Ω → ℝ) :
    pmfInner π f g = pmfExpectation π (fun x ↦ f x * g x) := by
  rfl

/-- The normalized weighted `Lᵖ` quantity from Notation 8.4. -/
noncomputable def pmfLpNorm {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (p : ℝ) (f : Ω → ℝ) : ℝ :=
  Real.rpow (pmfExpectation π fun x ↦ Real.rpow |f x| p) p⁻¹

/-- The weighted inner product is symmetric. -/
theorem pmfInner_symm {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (f g : Ω → ℝ) :
    pmfInner π f g = pmfInner π g f := by
  simp only [pmfInner_eq_expect]
  congr 1
  funext x
  exact mul_comm _ _

/-- The weighted inner product is additive in its first argument. -/
theorem pmfInner_add_left {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (f g h : Ω → ℝ) :
    pmfInner π (f + g) h = pmfInner π f h + pmfInner π g h := by
  simp only [pmfInner_eq_expect, Pi.add_apply]
  rw [show (fun x ↦ (f x + g x) * h x) =
      (fun x ↦ f x * h x + g x * h x) by funext x; ring]
  exact pmfExpectation_add π _ _

/-- The weighted inner product respects real scalar multiplication. -/
theorem pmfInner_smul_left {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (c : ℝ) (f g : Ω → ℝ) :
    pmfInner π (c • f) g = c * pmfInner π f g := by
  simp only [pmfInner_eq_expect, Pi.smul_apply, smul_eq_mul]
  rw [show (fun x ↦ (c * f x) * g x) = (fun x ↦ c * (f x * g x)) by
    funext x
    ring]
  exact pmfExpectation_const_mul π c _

/-- A weighted self-inner product is nonnegative. -/
theorem pmfInner_self_nonneg {Ω : Type*} [Fintype Ω]
    (π : PMF Ω) (f : Ω → ℝ) :
    0 ≤ pmfInner π f f := by
  rw [pmfInner_eq_expect]
  exact pmfExpectation_nonneg π fun x ↦ mul_self_nonneg (f x)

/-- Exercise 8.2: full support makes the weighted form positive definite. -/
theorem pmfInner_self_eq_zero_iff {Ω : Type*} [Fintype Ω]
    {π : PMF Ω} (hπ : PMFHasFullSupport π) (f : Ω → ℝ) :
    pmfInner π f f = 0 ↔ f = 0 := by
  classical
  rw [pmfInner_eq_expect]
  constructor
  · intro h
    unfold pmfExpectation at h
    funext x
    have hterm : (π x).toReal * (f x * f x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg (f y)))).mp h x
        (Finset.mem_univ x)
    have hweight : (π x).toReal ≠ 0 := ne_of_gt (hπ.toReal_pos x)
    have hsq : f x * f x = 0 := (mul_eq_zero.mp hterm).resolve_left hweight
    exact mul_self_eq_zero.mp hsq
  · rintro rfl
    simp [pmfExpectation_const]

/-- The inner product on `L²(Ωⁿ,π⊗n)`. -/
noncomputable def productInner
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (f g : ProductL2 Ω n) : ℝ :=
  pmfInner (productProbabilityPMF π n) f g

/-- The `Lᵖ` quantity on `L²(Ωⁿ,π⊗n)`. -/
noncomputable def productLpNorm
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (p : ℝ) (f : ProductL2 Ω n) : ℝ :=
  pmfLpNorm (productProbabilityPMF π n) p f

/-! ## Indicator and Fourier bases -/

/-- O'Donnell, Definition 8.5: the indicator basis of the finite function space. -/
noncomputable def indicatorBasis (Ω : Type*) [Finite Ω] :
    Module.Basis Ω ℝ (Ω → ℝ) :=
  Pi.basisFun ℝ Ω

/-- An indicator-basis vector is the corresponding point indicator. -/
theorem indicatorBasis_apply {Ω : Type*} [Finite Ω] [DecidableEq Ω]
    (x y : Ω) :
    indicatorBasis Ω x y = if y = x then 1 else 0 := by
  classical
  simp [indicatorBasis, Pi.single_apply, eq_comm]

/-- O'Donnell, Fact 8.6: the real function space on `Ω` has dimension `|Ω|`. -/
theorem finrank_real_fun_eq_card (Ω : Type*) [Fintype Ω] :
    Module.finrank ℝ (Ω → ℝ) = Fintype.card Ω := by
  exact Module.finrank_fintype_fun_eq_card ℝ

/-- O'Donnell, Definition 8.7: a single-site Fourier basis is an orthonormal basis whose
distinguished zero-indexed vector is the constant-one function. -/
structure FiniteFourierBasis
    (Ω : Type*) [Fintype Ω] [Nonempty Ω] (π : PMF Ω)
    (ι : Type*) [Fintype ι] [Nonempty ι] [DecidableEq ι] where
  /-- Index of the constant-one basis vector. -/
  zeroIndex : ι
  /-- The underlying algebraic basis. -/
  basis : Module.Basis ι ℝ (Ω → ℝ)
  /-- The zero-indexed basis vector is constant one. -/
  basis_zero : basis zeroIndex = fun _ ↦ 1
  /-- Orthonormality for the PMF-weighted inner product. -/
  orthonormal : ∀ a b,
    pmfExpectation π (fun x ↦ basis a x * basis b x) =
      if a = b then 1 else 0

/-- A finite family orthonormal for a PMF-weighted inner product is linearly independent. -/
theorem linearIndependent_of_pmf_orthonormal
    {Ω : Type*} [Fintype Ω] {π : PMF Ω}
    {ι : Type*} [Finite ι] [DecidableEq ι]
    (v : ι → Ω → ℝ)
    (horth : ∀ a b,
      pmfExpectation π (fun x ↦ v a x * v b x) = if a = b then 1 else 0) :
    LinearIndependent ℝ v := by
  classical
  letI := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hinner := congrArg
    (fun h : Ω → ℝ ↦ pmfExpectation π (fun x ↦ h x * v a x)) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    zero_mul, pmfExpectation_const] at hinner
  rw [show (fun x ↦ (∑ i, c i * v i x) * v a x) =
      (fun x ↦ ∑ i, c i * (v i x * v a x)) by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring] at hinner
  rw [pmfExpectation_sum] at hinner
  simp_rw [pmfExpectation_const_mul, horth] at hinner
  simpa using hinner

/-- A Fourier basis vector has coefficient one against itself and zero against every other
basis vector. -/
theorem FiniteFourierBasis.pmfInner_basis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (a b : ι) :
    pmfInner π (B.basis a) (B.basis b) = if a = b then 1 else 0 := by
  rw [pmfInner_eq_expect]
  exact B.orthonormal a b

/-! ## Existence of Fourier bases -/

/-- Multiplication by the square roots of the PMF masses identifies the weighted finite
function space linearly with the standard Euclidean space. -/
noncomputable def pmfSqrtScaleLinearEquiv
    {Ω : Type*} [Fintype Ω] {π : PMF Ω} (hπ : PMFHasFullSupport π) :
    (Ω → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Ω :=
  (LinearEquiv.piCongrRight fun x ↦
      (Units.mk0 (Real.sqrt (π x).toReal)
        (ne_of_gt (Real.sqrt_pos.2 (hπ.toReal_pos x)))).mulLeftLinearEquiv ℝ ℝ).trans
    (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm

/-- The square-root scaling equivalence acts coordinatewise. -/
@[simp] theorem pmfSqrtScaleLinearEquiv_apply
    {Ω : Type*} [Fintype Ω] {π : PMF Ω} (hπ : PMFHasFullSupport π)
    (f : Ω → ℝ) (x : Ω) :
    pmfSqrtScaleLinearEquiv hπ f x = Real.sqrt (π x).toReal * f x := by
  rfl

/-- Square-root scaling transports the PMF-weighted inner product to the standard Euclidean
inner product. -/
theorem inner_pmfSqrtScaleLinearEquiv
    {Ω : Type*} [Fintype Ω] {π : PMF Ω} (hπ : PMFHasFullSupport π)
    (f g : Ω → ℝ) :
    ⟪pmfSqrtScaleLinearEquiv hπ f, pmfSqrtScaleLinearEquiv hπ g⟫ =
      pmfInner π f g := by
  classical
  rw [PiLp.inner_apply, pmfInner, pmfExpectation]
  apply Finset.sum_congr rfl
  intro x _
  simp only [pmfSqrtScaleLinearEquiv_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  have hweight : 0 ≤ (π x).toReal := ENNReal.toReal_nonneg
  rw [show Real.sqrt (π x).toReal * g x *
      (Real.sqrt (π x).toReal * f x) =
      (Real.sqrt (π x).toReal) ^ 2 * (f x * g x) by ring]
  rw [Real.sq_sqrt hweight]

/-- O'Donnell, Remark 8.9: every finite full-support probability space has a Fourier basis
containing the constant-one function. -/
theorem exists_finiteFourierBasis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {π : PMF Ω}
    (hπ : PMFHasFullSupport π) :
    Nonempty (FiniteFourierBasis Ω π Ω) := by
  classical
  let zeroIndex : Ω := Classical.choice inferInstance
  let e : (Ω → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ Ω := pmfSqrtScaleLinearEquiv hπ
  let u : EuclideanSpace ℝ Ω := e (fun _ ↦ 1)
  have hu : ⟪u, u⟫ = 1 := by
    change ⟪pmfSqrtScaleLinearEquiv hπ (fun _ ↦ 1),
      pmfSqrtScaleLinearEquiv hπ (fun _ ↦ 1)⟫ = 1
    rw [inner_pmfSqrtScaleLinearEquiv]
    simp [pmfInner, pmfExpectation_const_one]
  have hnormu : ‖u‖ = 1 := by
    have hsquare : ‖u‖ * ‖u‖ = 1 := by
      rw [← real_inner_self_eq_norm_mul_norm, hu]
    nlinarith [norm_nonneg u]
  let v : Ω → EuclideanSpace ℝ Ω := fun _ ↦ u
  have hv : Orthonormal ℝ (({zeroIndex} : Set Ω).restrict v) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hnormu
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ Ω) = Fintype.card Ω)
  let rawBasis : Module.Basis Ω ℝ (Ω → ℝ) := b.toBasis.map e.symm
  refine ⟨{
    zeroIndex := zeroIndex
    basis := rawBasis
    basis_zero := ?_
    orthonormal := ?_ }⟩
  · change e.symm (b zeroIndex) = fun _ ↦ 1
    rw [hb zeroIndex (by simp)]
    change e.symm u = fun _ ↦ 1
    exact e.symm_apply_apply _
  · intro a c
    rw [← pmfInner_eq_expect, ← inner_pmfSqrtScaleLinearEquiv hπ]
    have horth := orthonormal_iff_ite.mp b.orthonormal a c
    have hea : pmfSqrtScaleLinearEquiv hπ (e.symm (b a)) = b a := by
      change e (e.symm (b a)) = b a
      exact e.apply_symm_apply _
    have hec : pmfSqrtScaleLinearEquiv hπ (e.symm (b c)) = b c := by
      change e (e.symm (b c)) = b c
      exact e.apply_symm_apply _
    simpa [rawBasis, hea, hec] using horth

/-! ## Multi-indices and product bases -/

/-- O'Donnell, Definition 8.11: an `n`-dimensional multi-index with entries in `ι`. -/
abbrev MultiIndex (n : ℕ) (ι : Type*) := Fin n → ι

/-- The support of a multi-index relative to a distinguished zero index. -/
def multiIndexSupport {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i ≠ zeroIndex

/-- O'Donnell's `#α`, the number of nonzero coordinates in a multi-index. -/
def multiIndexOrder {n : ℕ} {ι : Type*} [DecidableEq ι]
    (zeroIndex : ι) (a : MultiIndex n ι) : ℕ :=
  (multiIndexSupport zeroIndex a).card

/-- O'Donnell's bounded natural multi-indices `𝔼ⁿ_{<m}`. -/
abbrev BoundedMultiIndex (n m : ℕ) := MultiIndex n (Fin m)

/-- O'Donnell's `|α|`, the sum of the entries of a bounded natural multi-index. -/
def boundedMultiIndexWeight {n m : ℕ} (a : BoundedMultiIndex n m) : ℕ :=
  ∑ i, (a i : ℕ)

/-- O'Donnell, Definition 8.12: product of the single-site Fourier functions indexed by a
multi-index. -/
noncomputable def FiniteFourierBasis.productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    {n : ℕ} (a : MultiIndex n ι) (x : Fin n → Ω) : ℝ :=
  ∏ i, B.basis (a i) (x i)

/-- The zero multi-index denotes the constant-one function. -/
@[simp] theorem FiniteFourierBasis.productFunction_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ} (x : Fin n → Ω) :
    B.productFunction (fun _ ↦ B.zeroIndex) x = 1 := by
  simp [FiniteFourierBasis.productFunction, B.basis_zero]

/-- Proposition 8.13, orthonormality part: products of single-site Fourier functions are
orthonormal under the product law. -/
theorem FiniteFourierBasis.productFunction_orthonormal
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι)
    {n : ℕ} (a b : MultiIndex n ι) :
    pmfExpectation (productProbabilityPMF π n)
      (fun x ↦ B.productFunction a x * B.productFunction b x) =
        if a = b then 1 else 0 := by
  classical
  rw [show (fun x ↦ B.productFunction a x * B.productFunction b x) =
      (fun x ↦ ∏ i, B.basis (a i) (x i) * B.basis (b i) (x i)) by
    funext x
    simp only [FiniteFourierBasis.productFunction]
    exact (Finset.prod_mul_distrib ..).symm]
  rw [productProbabilityPMF,
    pmfExpectation_independentProductPMF_prod
      (fun _ : Fin n ↦ π)
      (fun i x ↦ B.basis (a i) x * B.basis (b i) x)]
  simp_rw [B.orthonormal]
  by_cases h : a = b
  · subst b
    simp
  · simp only [if_false, h]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      simpa [Function.ne_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- An orthonormal finite family is linearly independent; this is the linear-independence step
in Proposition 8.13. -/
theorem FiniteFourierBasis.productFunction_linearIndependent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (n : ℕ) :
    LinearIndependent ℝ (B.productFunction (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hinner := congrArg
    (fun h : (Fin n → Ω) → ℝ ↦
      pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ h x * B.productFunction a x)) hc
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    zero_mul, pmfExpectation_const] at hinner
  rw [show (fun x ↦ (∑ i, c i * B.productFunction i x) * B.productFunction a x) =
      (fun x ↦ ∑ i, c i *
        (B.productFunction i x * B.productFunction a x)) by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring] at hinner
  rw [pmfExpectation_sum] at hinner
  simp_rw [pmfExpectation_const_mul, B.productFunction_orthonormal] at hinner
  simpa using hinner

/-- O'Donnell, Proposition 8.13: the product functions form a basis of the full product
function space. -/
noncomputable def FiniteFourierBasis.productBasis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (n : ℕ) :
    Module.Basis (MultiIndex n ι) ℝ (ProductL2 Ω n) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank (B.productFunction_linearIndependent n)
  have hcard : Fintype.card ι = Fintype.card Ω := by
    simpa [Module.finrank_fintype_fun_eq_card] using
      (Module.finrank_eq_card_basis B.basis).symm
  simp [Module.finrank_fintype_fun_eq_card, hcard]

/-- The product basis evaluates to the defining product function. -/
@[simp] theorem FiniteFourierBasis.productBasis_apply
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) (n : ℕ) (a : MultiIndex n ι) :
    B.productBasis n a = B.productFunction a := by
  classical
  simp [FiniteFourierBasis.productBasis]

/-! ## Fourier coefficients and expansion -/

/-- O'Donnell, Definition 8.14: Fourier coefficient on a product-basis multi-index. -/
noncomputable def FiniteFourierBasis.fourierCoeff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (a : MultiIndex n ι) : ℝ :=
  pmfExpectation (productProbabilityPMF π n)
    (fun x ↦ f x * B.productFunction a x)

/-- Exercise 8.3: the Fourier coefficient is the weighted inner product with the basis vector. -/
theorem FiniteFourierBasis.fourierCoeff_eq_pmfInner
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff f a =
      pmfInner (productProbabilityPMF π n) f (B.productFunction a) := by
  rw [pmfInner_eq_expect]
  rfl

/-- Exercise 8.3 and Definition 8.14: weighted-inner-product coefficients coincide with the
algebraic coordinates of the product basis. -/
theorem FiniteFourierBasis.fourierCoeff_eq_productBasis_repr
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff f a = (B.productBasis n).repr f a := by
  classical
  let c : MultiIndex n ι → ℝ := fun b ↦ (B.productBasis n).repr f b
  have hrepr : (∑ b, c b • B.productFunction b) = f := by
    simpa [c] using (B.productBasis n).sum_repr f
  have hinner := congrArg
    (fun h : ProductL2 Ω n ↦
      pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ h x * B.productFunction a x)) hrepr
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hinner
  rw [show (fun x ↦ (∑ b, c b * B.productFunction b x) * B.productFunction a x) =
      (fun x ↦ ∑ b, c b *
        (B.productFunction b x * B.productFunction a x)) by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring] at hinner
  rw [pmfExpectation_sum] at hinner
  simp_rw [pmfExpectation_const_mul, B.productFunction_orthonormal] at hinner
  simpa [FiniteFourierBasis.fourierCoeff, c] using hinner.symm

/-- O'Donnell, Definition 8.14: every function has its product Fourier expansion. -/
theorem FiniteFourierBasis.fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (x : Fin n → Ω) :
    f x = ∑ a, B.fourierCoeff f a * B.productFunction a x := by
  classical
  have h := congrFun ((B.productBasis n).sum_repr f) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    B.productBasis_apply] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro a _
  rw [B.fourierCoeff_eq_productBasis_repr]

/-- The coefficients in the product Fourier expansion are unique. -/
theorem FiniteFourierBasis.fourier_expansion_unique
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (c : MultiIndex n ι → ℝ)
    (hc : ∀ x, f x = ∑ a, c a * B.productFunction a x) :
    c = B.fourierCoeff f := by
  classical
  funext a
  have hfun : (∑ b, c b • B.productFunction b) = f := by
    funext x
    simp [hc x]
  have hfunBasis : (∑ b, c b • B.productBasis n b) = f := by
    simpa only [B.productBasis_apply] using hfun
  have hrepr := (B.productBasis n).repr_sum_self c
  rw [hfunBasis] at hrepr
  have hcoord := congrFun hrepr a
  rw [B.fourierCoeff_eq_productBasis_repr]
  exact hcoord.symm

/-! ## The uniform sign cube -/

/-- An explicit enumeration of the two signs, used only to discharge finite example
computations. -/
def finTwoSignEquiv : Fin 2 ≃ Sign where
  toFun i := if i = 0 then -1 else 1
  invFun x := if x = -1 then 0 else 1
  left_inv i := by
    fin_cases i <;> simp
  right_inv x := by
    rcases Int.units_eq_one_or x with rfl | rfl <;> simp

/-- The two single-site Fourier functions on a uniformly random sign. -/
def signSiteFourierFunction (j : Fin 2) (x : Sign) : ℝ :=
  if j = 0 then 1 else signValue x

/-- The constant function and the sign function are orthonormal under the uniform sign law. -/
theorem signSiteFourierFunction_orthonormal (a b : Fin 2) :
    pmfExpectation (uniformPMF Sign)
      (fun x ↦ signSiteFourierFunction a x * signSiteFourierFunction b x) =
        if a = b then 1 else 0 := by
  rw [pmfExpectation_uniformPMF_eq_expect]
  calc
    (𝔼 x : Sign, signSiteFourierFunction a x * signSiteFourierFunction b x) =
        𝔼 i : Fin 2,
          signSiteFourierFunction a (finTwoSignEquiv i) *
            signSiteFourierFunction b (finTwoSignEquiv i) := by
      symm
      apply Fintype.expect_equiv finTwoSignEquiv
      intro i
      rfl
    _ = if a = b then 1 else 0 := by
      fin_cases a <;> fin_cases b <;>
        norm_num [Fintype.expect_eq_sum_div_card, signSiteFourierFunction,
          finTwoSignEquiv, signValue]

/-- The single-site Fourier basis for a uniformly random sign. -/
noncomputable def signSiteBasis : Module.Basis (Fin 2) ℝ (Sign → ℝ) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_pmf_orthonormal signSiteFourierFunction
      signSiteFourierFunction_orthonormal)
  simp [Module.finrank_fintype_fun_eq_card, Sign]

/-- The sign-site basis evaluates as the explicit constant/sign family. -/
@[simp] theorem signSiteBasis_apply (j : Fin 2) :
    signSiteBasis j = signSiteFourierFunction j := by
  classical
  simp [signSiteBasis]

/-- O'Donnell, Example 8.8: the single-site Fourier basis for the uniform sign law. -/
noncomputable def signSiteFourierBasis :
    FiniteFourierBasis Sign (uniformPMF Sign) (Fin 2) where
  zeroIndex := 0
  basis := signSiteBasis
  basis_zero := by
    funext x
    simp [signSiteFourierFunction]
  orthonormal := by
    intro a b
    simpa using signSiteFourierFunction_orthonormal a b

/-- The subset of coordinates where a binary multi-index is nonzero. -/
def signMultiIndexSupport {n : ℕ} (a : MultiIndex n (Fin 2)) : Finset (Fin n) :=
  multiIndexSupport (0 : Fin 2) a

/-- A binary-indexed product Fourier function is the usual sign-cube parity monomial. -/
theorem signSiteFourierBasis_productFunction_eq_monomial
    {n : ℕ} (a : MultiIndex n (Fin 2)) (x : {−1,1}^[n]) :
    signSiteFourierBasis.productFunction a x = monomial (signMultiIndexSupport a) x := by
  classical
  rw [FiniteFourierBasis.productFunction, monomial]
  calc
    (∏ i, signSiteFourierBasis.basis (a i) (x i)) =
        ∏ i, if i ∈ signMultiIndexSupport a then signValue (x i) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : a i = 0
      · simp [signSiteFourierBasis, signSiteBasis, signSiteFourierFunction,
          signMultiIndexSupport, multiIndexSupport, hi]
      · have hai : a i = 1 := Fin.eq_one_of_ne_zero (a i) hi
        simp [signSiteFourierBasis, signSiteBasis, signSiteFourierFunction,
          signMultiIndexSupport, multiIndexSupport, hai]
    _ = ∏ i ∈ signMultiIndexSupport a, signValue (x i) := by
      exact Fintype.prod_ite_mem _ _

/-- Example 8.8 in product-basis form: binary product basis vectors are the parity functions. -/
theorem signSiteFourierBasis_productBasis_eq_monomial
    {n : ℕ} (a : MultiIndex n (Fin 2)) :
    signSiteFourierBasis.productBasis n a = monomial (signMultiIndexSupport a) := by
  funext x
  rw [FiniteFourierBasis.productBasis_apply,
    signSiteFourierBasis_productFunction_eq_monomial]

/-! ## The uniform three-point example -/

/-- The abstract three-point space `{a,b,c}` from Examples 8.2, 8.10, and 8.15. -/
inductive ThreePoint where
  | a
  | b
  | c
  deriving DecidableEq, Fintype

instance : Nonempty ThreePoint := ⟨.a⟩

/-- Explicit enumeration of the three-point space. -/
def finThreePointEquiv : Fin 3 ≃ ThreePoint where
  toFun
    | 0 => .a
    | 1 => .b
    | 2 => .c
  invFun
    | .a => 0
    | .b => 1
    | .c => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem card_threePoint : Fintype.card ThreePoint = 3 := by
  rw [← Fintype.card_congr finThreePointEquiv]
  exact Fintype.card_fin 3

/-- Example 8.10's three explicit single-site Fourier functions. -/
noncomputable def threePointFourierFunction (j : Fin 3) (x : ThreePoint) : ℝ :=
  match j, x with
  | 0, _ => 1
  | 1, .a => Real.sqrt 2
  | 1, .b => -(Real.sqrt 2) / 2
  | 1, .c => -(Real.sqrt 2) / 2
  | 2, .a => 0
  | 2, .b => Real.sqrt 6 / 2
  | 2, .c => -(Real.sqrt 6) / 2

/-- Exercise 8.4: the three functions in Example 8.10 are orthonormal. -/
theorem threePointFourierFunction_orthonormal (a b : Fin 3) :
    pmfExpectation (uniformPMF ThreePoint)
      (fun x ↦ threePointFourierFunction a x * threePointFourierFunction b x) =
        if a = b then 1 else 0 := by
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  rw [pmfExpectation_uniformPMF_eq_expect]
  calc
    (𝔼 x : ThreePoint,
        threePointFourierFunction a x * threePointFourierFunction b x) =
        𝔼 i : Fin 3,
          threePointFourierFunction a (finThreePointEquiv i) *
            threePointFourierFunction b (finThreePointEquiv i) := by
      symm
      apply Fintype.expect_equiv finThreePointEquiv
      intro i
      rfl
    _ = if a = b then 1 else 0 := by
      fin_cases a <;> fin_cases b <;>
        simp [Fintype.expect_eq_sum_div_card, threePointFourierFunction,
          finThreePointEquiv, Fin.sum_univ_three] <;>
        nlinarith

/-- The explicit Example 8.10 family as an algebraic basis. -/
noncomputable def threePointBasis : Module.Basis (Fin 3) ℝ (ThreePoint → ℝ) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_pmf_orthonormal threePointFourierFunction
      threePointFourierFunction_orthonormal)
  simp [Module.finrank_fintype_fun_eq_card, card_threePoint]

/-- The three-point basis evaluates as the explicit functions in Example 8.10. -/
@[simp] theorem threePointBasis_apply (j : Fin 3) :
    threePointBasis j = threePointFourierFunction j := by
  classical
  simp [threePointBasis]

/-- O'Donnell, Example 8.10: a Fourier basis on the uniform three-point space. -/
noncomputable def threePointFourierBasis :
    FiniteFourierBasis ThreePoint (uniformPMF ThreePoint) (Fin 3) where
  zeroIndex := 0
  basis := threePointBasis
  basis_zero := by
    funext x
    cases x <;> simp [threePointFourierFunction]
  orthonormal := by
    intro a b
    simpa using threePointFourierFunction_orthonormal a b

/-- Indicator of the point `c` in the uniform three-point space. -/
def threePointCIndicator (x : ThreePoint) : ℝ :=
  if x = .c then 1 else 0

/-- The one-site Fourier coefficients of the indicator of `c`. -/
noncomputable def threePointCIndicatorCoeff (j : Fin 3) : ℝ :=
  match j with
  | 0 => 1 / 3
  | 1 => -(Real.sqrt 2) / 6
  | 2 => -(Real.sqrt 6) / 6

/-- The one-site coefficient computation underlying Exercise 8.5. -/
theorem threePointCIndicator_coefficient (j : Fin 3) :
    pmfExpectation (uniformPMF ThreePoint)
      (fun x ↦ threePointCIndicator x * threePointBasis j x) =
        threePointCIndicatorCoeff j := by
  rw [pmfExpectation_uniformPMF_eq_expect]
  calc
    (𝔼 x : ThreePoint, threePointCIndicator x * threePointBasis j x) =
        𝔼 i : Fin 3,
          threePointCIndicator (finThreePointEquiv i) *
            threePointBasis j (finThreePointEquiv i) := by
      symm
      apply Fintype.expect_equiv finThreePointEquiv
      intro i
      rfl
    _ = threePointCIndicatorCoeff j := by
      fin_cases j <;>
        simp [Fintype.expect_eq_sum_div_card, threePointCIndicator,
          threePointCIndicatorCoeff, threePointFourierFunction, finThreePointEquiv,
          Fin.sum_univ_three] <;>
        ring

/-- Example 8.15's function: one exactly when both inputs are `c`. -/
def threePointBothCIndicator (x : Fin 2 → ThreePoint) : ℝ :=
  ∏ i, threePointCIndicator (x i)

/-- The coefficient table in Example 8.15 factorizes into its two one-site coefficients. -/
theorem threePointBothCIndicator_fourierCoeff (a : MultiIndex 2 (Fin 3)) :
    threePointFourierBasis.fourierCoeff threePointBothCIndicator a =
      ∏ i, threePointCIndicatorCoeff (a i) := by
  classical
  rw [FiniteFourierBasis.fourierCoeff, productProbabilityPMF]
  rw [show (fun x ↦ threePointBothCIndicator x *
      threePointFourierBasis.productFunction a x) =
      (fun x ↦ ∏ i,
        threePointCIndicator (x i) * threePointBasis (a i) (x i)) by
    funext x
    simp only [threePointBothCIndicator, FiniteFourierBasis.productFunction,
      threePointFourierBasis]
    exact (Finset.prod_mul_distrib ..).symm]
  rw [pmfExpectation_independentProductPMF_prod
    (fun _ : Fin 2 ↦ uniformPMF ThreePoint)
    (fun i x ↦ threePointCIndicator x * threePointBasis (a i) x)]
  apply Finset.prod_congr rfl
  intro i _
  exact threePointCIndicator_coefficient (a i)

/-- Exercise 8.5: the coefficient function in Example 8.15, in the displayed two-coordinate
table. -/
theorem threePointBothCIndicator_fourierCoeff_table :
    threePointFourierBasis.fourierCoeff threePointBothCIndicator =
      fun a ↦ threePointCIndicatorCoeff (a 0) * threePointCIndicatorCoeff (a 1) := by
  funext a
  rw [threePointBothCIndicator_fourierCoeff]
  simp [Fin.prod_univ_two]

/-- Exercise 8.5: the exact Fourier expansion asserted in Example 8.15. -/
theorem threePointBothCIndicator_fourier_expansion (x : Fin 2 → ThreePoint) :
    threePointBothCIndicator x =
      ∑ a : MultiIndex 2 (Fin 3),
        (threePointCIndicatorCoeff (a 0) * threePointCIndicatorCoeff (a 1)) *
          threePointFourierBasis.productFunction a x := by
  calc
    threePointBothCIndicator x =
        ∑ a, threePointFourierBasis.fourierCoeff threePointBothCIndicator a *
          threePointFourierBasis.productFunction a x :=
      threePointFourierBasis.fourier_expansion threePointBothCIndicator x
    _ = ∑ a,
        (threePointCIndicatorCoeff (a 0) * threePointCIndicatorCoeff (a 1)) *
          threePointFourierBasis.productFunction a x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [congrFun threePointBothCIndicator_fourierCoeff_table a]

end FABL
