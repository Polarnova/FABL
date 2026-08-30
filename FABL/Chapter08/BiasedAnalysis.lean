/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas

/-!
# Biased Fourier analysis

Book items: Definitions 8.39--8.40, Examples 8.41--8.42, Notation 8.43,
Definition 8.44, Proposition 8.45, Definition 8.46, Example 8.47,
the Margulis--Russo Formula, Remark 8.48, the internally proved majority part of
Example 8.49 (balance and critical probability), Definition 8.50, and Exercise 8.27.

The externally sourced clique/connectivity threshold asymptotics in Example 8.49 are deliberately
absent from the production dependency closure. The graph-property implementation below closes the
finite encoding and the edge-majority/parity structural examples; the remaining named graph
predicates stay book-facing Blueprint statements until their independent graph-theory development
is supplied. Exercises 8.23--8.26 and 8.28--8.31 are not claimed by this module.

The biased sign law is the existing one-coordinate resampling law at mean
`1 - 2p`.  The Fourier basis is obtained as a two-vector specialization of
the general finite-product basis from Section 8.1.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- O'Donnell, Definition 8.39: `q = 1 - p`. -/
def biasComplement (p : ℝ) : ℝ := 1 - p

/-- O'Donnell, Definition 8.39: the mean `μ = q - p = 1 - 2p`. -/
def biasMean (p : ℝ) : ℝ := 1 - 2 * p

/-- O'Donnell, Definition 8.39: the variance scale `σ² = 4p(1-p)`. -/
def biasVarianceScale (p : ℝ) : ℝ := 4 * p * (1 - p)

/-- O'Donnell, Definition 8.39: `σ = √(4p(1-p))`. -/
noncomputable def biasSigma (p : ℝ) : ℝ := Real.sqrt (biasVarianceScale p)

theorem biasMean_mem_Icc (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    biasMean p ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor <;> simp only [biasMean] <;> linarith [hp.1, hp.2]

theorem biasVarianceScale_nonneg (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ biasVarianceScale p := by
  unfold biasVarianceScale
  exact mul_nonneg (mul_nonneg (by norm_num) hp.1) (sub_nonneg.mpr hp.2)

theorem biasSigma_sq (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    biasSigma p ^ 2 = biasVarianceScale p := by
  exact Real.sq_sqrt (biasVarianceScale_nonneg p hp)

theorem biasSigma_pos (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < biasSigma p := by
  rw [biasSigma]
  exact Real.sqrt_pos.2 <| by
    unfold biasVarianceScale
    exact mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)

/-- The book's `πₚ`: a sign is `-1` with probability `p` and `+1` with probability `1-p`. -/
noncomputable def biasedSignPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Sign :=
  coordinateNoisePMF (biasMean p) (biasMean_mem_Icc p hp) 1

theorem biasedSignPMF_apply_one (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    biasedSignPMF p hp 1 =
      (correlationKeepProbability (biasMean p) (biasMean_mem_Icc p hp) : ENNReal) := by
  classical
  simp [biasedSignPMF, coordinateNoisePMF, Finset.sum_filter]

theorem biasedSignPMF_apply_neg_one (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    biasedSignPMF p hp (-1) =
      1 - (correlationKeepProbability (biasMean p) (biasMean_mem_Icc p hp) : ENNReal) := by
  classical
  simp [biasedSignPMF, coordinateNoisePMF, Finset.sum_filter]

/-- Point masses of the biased sign law, expressed as real probabilities. -/
theorem biasedSignPMF_apply_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : Sign) :
    ((biasedSignPMF p hp x).toReal : ℝ) =
      if x = 1 then 1 - p else p := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · rw [biasedSignPMF_apply_one]
    change (1 + biasMean p) / 2 = 1 - p
    rw [biasMean]
    ring
  · rw [biasedSignPMF_apply_neg_one]
    have hr : correlationKeepProbability (biasMean p) (biasMean_mem_Icc p hp) ≤ 1 :=
      correlationKeepProbability_le_one _ _
    have hrENN :
        (correlationKeepProbability (biasMean p) (biasMean_mem_Icc p hp) : ENNReal) ≤ 1 := by
      exact_mod_cast hr
    rw [ENNReal.toReal_sub_of_le hrENN (by simp), ENNReal.toReal_one, ENNReal.coe_toReal]
    change 1 - (1 + biasMean p) / 2 = p
    simp [biasMean]
    ring

/-- The biased sign law has full support for `0 < p < 1`. -/
theorem biasedSignPMF_hasFullSupport (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    PMFHasFullSupport (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) := by
  intro x hx
  have hreal := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_zero, biasedSignPMF_apply_toReal] at hreal
  rcases Int.units_eq_one_or x with rfl | rfl
  · simp only [if_pos] at hreal
    linarith [hp.2]
  · simp only [if_neg (by norm_num : (-1 : Sign) ≠ 1)] at hreal
    linarith [hp.1]

/-- The biased sign has mean `μ = 1 - 2p`. -/
theorem pmfExpectation_biasedSignPMF_signValue
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p hp) signValue = biasMean p := by
  exact pmfExpectation_coordinateNoisePMF_signValue (biasMean p)
    (biasMean_mem_Icc p hp) 1 |>.trans (by simp)

/-- Definition 8.39's normalized centered one-bit function. -/
noncomputable def biasedStandardizedSign
    (p : ℝ) (x : Sign) : ℝ :=
  (signValue x - biasMean p) / biasSigma p

theorem biasedStandardizedSign_one_eq
    (p : ℝ) :
    biasedStandardizedSign p 1 = 2 * p / biasSigma p := by
  unfold biasedStandardizedSign biasMean
  simp

theorem biasedStandardizedSign_neg_one_eq
    (p : ℝ) :
    biasedStandardizedSign p (-1) = -2 * (1 - p) / biasSigma p := by
  unfold biasedStandardizedSign biasMean
  simp
  ring

/-- Definition 8.39's displayed value `φ(1) = √(p/q)`. -/
theorem biasedStandardizedSign_one_eq_sqrt
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    biasedStandardizedSign p 1 = Real.sqrt (p / (1 - p)) := by
  rw [biasedStandardizedSign_one_eq]
  apply (sq_eq_sq₀
    (div_nonneg (mul_nonneg (by norm_num) hp.1.le) (biasSigma_pos p hp).le)
    (Real.sqrt_nonneg _)).mp
  rw [div_pow, biasSigma_sq p ⟨hp.1.le, hp.2.le⟩,
    Real.sq_sqrt (div_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))]
  have hp0 : p ≠ 0 := ne_of_gt hp.1
  have hq0 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp.2)
  unfold biasVarianceScale
  field_simp [hp0, hq0]
  ring

/-- Definition 8.39's displayed value `φ(-1) = -√(q/p)`. -/
theorem biasedStandardizedSign_neg_one_eq_neg_sqrt
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    biasedStandardizedSign p (-1) = -Real.sqrt ((1 - p) / p) := by
  rw [biasedStandardizedSign_neg_one_eq]
  apply neg_injective
  rw [show -(-2 * (1 - p) / biasSigma p) = 2 * (1 - p) / biasSigma p by ring]
  simp only [neg_neg]
  apply (sq_eq_sq₀
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hp.2.le))
      (biasSigma_pos p hp).le)
    (Real.sqrt_nonneg _)).mp
  rw [div_pow, biasSigma_sq p ⟨hp.1.le, hp.2.le⟩,
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hp.2.le) hp.1.le)]
  have hp0 : p ≠ 0 := ne_of_gt hp.1
  have hq0 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp.2)
  unfold biasVarianceScale
  field_simp [hp0, hq0]
  ring

/-- The standardized sign has mean zero. -/
theorem pmfExpectation_biasedStandardizedSign
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (biasedStandardizedSign p) = 0 := by
  unfold biasedStandardizedSign
  rw [show (fun x : Sign ↦ (signValue x - biasMean p) / biasSigma p) =
      fun x ↦ (biasSigma p)⁻¹ * signValue x +
        (-(biasSigma p)⁻¹ * biasMean p) by
    funext x
    simp [div_eq_mul_inv]
    ring]
  rw [pmfExpectation_add, pmfExpectation_const_mul, pmfExpectation_const]
  rw [pmfExpectation_biasedSignPMF_signValue]
  ring

/-- The standardized sign has second moment one. -/
theorem pmfExpectation_biasedStandardizedSign_sq
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ biasedStandardizedSign p x ^ 2) = 1 := by
  classical
  unfold pmfExpectation
  rw [show (Finset.univ : Finset Sign) = {1, -1} by ext x; simp [Int.units_eq_one_or]]
  rw [Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}), Finset.sum_singleton]
  rw [biasedSignPMF_apply_toReal, biasedSignPMF_apply_toReal]
  simp only [if_pos, if_neg (by norm_num : (-1 : Sign) ≠ 1),
    biasedStandardizedSign, signValue_one, signValue_neg_one]
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  simp only [div_pow]
  rw [biasSigma_sq p ⟨hp.1.le, hp.2.le⟩]
  unfold biasMean biasVarianceScale
  have hscale : 4 * p * (1 - p) ≠ 0 := by
    have hpos : 0 < 4 * p * (1 - p) :=
      mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)
    exact ne_of_gt hpos
  have hden : p - p ^ 2 ≠ 0 := by
    have hpos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    nlinarith
  have hprod : p * (1 - p) ≠ 0 :=
    ne_of_gt (mul_pos hp.1 (sub_pos.mpr hp.2))
  field_simp [hscale]
  rw [div_eq_iff hprod]
  ring

/-- The two one-site functions `1, φ` from Definition 8.39. -/
noncomputable def biasedSiteFourierFunction
    (p : ℝ) (j : Fin 2) (x : Sign) : ℝ :=
  if j = 0 then 1 else biasedStandardizedSign p x

/-- The biased one-site family is orthonormal. -/
theorem biasedSiteFourierFunction_orthonormal
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (a b : Fin 2) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ biasedSiteFourierFunction p a x * biasedSiteFourierFunction p b x) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b
  · simp [biasedSiteFourierFunction, pmfExpectation_const]
  · simp [biasedSiteFourierFunction, pmfExpectation_biasedStandardizedSign p hp]
  · simp [biasedSiteFourierFunction, pmfExpectation_biasedStandardizedSign p hp]
  · simpa [biasedSiteFourierFunction, pow_two] using
      pmfExpectation_biasedStandardizedSign_sq p hp

/-- The algebraic basis underlying the biased one-site Fourier basis. -/
noncomputable def biasedSiteBasis (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Module.Basis (Fin 2) ℝ (Sign → ℝ) := by
  classical
  apply basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_of_pmf_orthonormal (biasedSiteFourierFunction p)
      (biasedSiteFourierFunction_orthonormal p hp))
  simp [Module.finrank_fintype_fun_eq_card, Sign]

@[simp] theorem biasedSiteBasis_apply
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 2) :
    biasedSiteBasis p hp j = biasedSiteFourierFunction p j := by
  classical
  simp [biasedSiteBasis]

/-- O'Donnell, Definitions 8.39--8.40: the biased single-site Fourier basis. -/
noncomputable def biasedSiteFourierBasis
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    FiniteFourierBasis Sign (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) (Fin 2) where
  zeroIndex := 0
  basis := biasedSiteBasis p hp
  basis_zero := by funext x; simp [biasedSiteFourierFunction]
  orthonormal := by
    intro a b
    simpa only [biasedSiteBasis_apply] using
      biasedSiteFourierFunction_orthonormal p hp a b

/-- The binary multi-index associated with a subset. -/
def subsetMultiIndex {n : ℕ} (S : Finset (Fin n)) : MultiIndex n (Fin 2) :=
  fun i ↦ if i ∈ S then 1 else 0

@[simp] theorem subsetMultiIndex_eq_zero_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    subsetMultiIndex S i = 0 ↔ i ∉ S := by
  by_cases hi : i ∈ S <;> simp [subsetMultiIndex, hi]

theorem subsetMultiIndex_injective {n : ℕ} : Function.Injective (@subsetMultiIndex n) := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [subsetMultiIndex, hS, hT] at hi ⊢

@[simp] theorem signMultiIndexSupport_subsetMultiIndex
    {n : ℕ} (S : Finset (Fin n)) :
    signMultiIndexSupport (subsetMultiIndex S) = S := by
  ext i
  simp [signMultiIndexSupport, multiIndexSupport, subsetMultiIndex]

@[simp] theorem subsetMultiIndex_signMultiIndexSupport
    {n : ℕ} (a : MultiIndex n (Fin 2)) :
    subsetMultiIndex (signMultiIndexSupport a) = a := by
  funext i
  have hv : (a i).val = 0 ∨ (a i).val = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (a i).isLt)
  rcases hv with hv | hv
  · have h : a i = 0 := Fin.ext hv
    simp [subsetMultiIndex, signMultiIndexSupport, multiIndexSupport, h]
  · have h : a i = 1 := Fin.ext hv
    simp [subsetMultiIndex, signMultiIndexSupport, multiIndexSupport, h]

/-- Subsets and binary multi-indices are equivalent. -/
def finsetEquivBinaryMultiIndex (n : ℕ) :
    Finset (Fin n) ≃ MultiIndex n (Fin 2) where
  toFun := subsetMultiIndex
  invFun := signMultiIndexSupport
  left_inv := signMultiIndexSupport_subsetMultiIndex
  right_inv := subsetMultiIndex_signMultiIndexSupport

/-- O'Donnell, Definition 8.40: the biased monomial `φ_S`. -/
noncomputable def biasedMonomial
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset (Fin n)) (x : {−1,1}^[n]) : ℝ :=
  (biasedSiteFourierBasis p hp).productFunction (subsetMultiIndex S) x

/-- O'Donnell, Definition 8.40: the `p`-biased Fourier coefficient. -/
noncomputable def biasedFourierCoeff
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) : ℝ :=
  (biasedSiteFourierBasis p hp).fourierCoeff f (subsetMultiIndex S)

/-- The biased monomial is the product of standardized signs on `S`. -/
theorem biasedMonomial_apply
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset (Fin n)) (x : {−1,1}^[n]) :
    biasedMonomial p hp S x = ∏ i ∈ S, biasedStandardizedSign p (x i) := by
  classical
  rw [biasedMonomial, FiniteFourierBasis.productFunction]
  simp only [biasedSiteFourierBasis, biasedSiteBasis_apply,
    biasedSiteFourierFunction, subsetMultiIndex]
  calc
    (∏ i, if (if i ∈ S then (1 : Fin 2) else 0) = 0 then
        1 else biasedStandardizedSign p (x i)) =
        ∏ i, if i ∈ S then biasedStandardizedSign p (x i) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
    _ = ∏ i ∈ S, biasedStandardizedSign p (x i) := by simp

/-- Biased Fourier coefficients are weighted correlations with `φ_S`. -/
theorem biasedFourierCoeff_eq_expect
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p hp f S =
      pmfExpectation (productProbabilityPMF
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n)
        (fun x ↦ f x * biasedMonomial p hp S x) := by
  rfl

/-- O'Donnell, Definition 8.40: the biased Fourier expansion. -/
theorem biased_fourier_expansion
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    f x = ∑ S, biasedFourierCoeff p hp f S * biasedMonomial p hp S x := by
  classical
  rw [(biasedSiteFourierBasis p hp).fourier_expansion f x]
  symm
  apply Fintype.sum_equiv (finsetEquivBinaryMultiIndex n)
  intro S
  rfl

/-- Example 8.41: a dictator has constant and singleton biased-Fourier parts. -/
theorem signValue_eq_biasMean_add_sigma_mul_biasedMonomial_singleton
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin n) (x : {−1,1}^[n]) :
    signValue (x i) = biasMean p + biasSigma p * biasedMonomial p hp {i} x := by
  rw [biasedMonomial_apply]
  simp only [Finset.prod_singleton]
  unfold biasedStandardizedSign
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  field_simp
  ring

/-- Example 8.41: the exact biased Fourier coefficient table of a dictator. -/
theorem biasedFourierCoeff_dictator
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin n) (S : Finset (Fin n)) :
    biasedFourierCoeff p hp (fun x ↦ signValue (x i)) S =
      if S = ∅ then biasMean p else if S = {i} then biasSigma p else 0 := by
  let B := biasedSiteFourierBasis p hp
  have hfun : (fun x : {−1,1}^[n] ↦ signValue (x i)) =
      (fun _ ↦ biasMean p) + biasSigma p • biasedMonomial p hp {i} := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact signValue_eq_biasMean_add_sigma_mul_biasedMonomial_singleton p hp i x
  unfold biasedFourierCoeff
  rw [hfun, B.fourierCoeff_add, B.fourierCoeff_const,
    B.fourierCoeff_smul]
  change (if subsetMultiIndex S = B.zeroMultiIndex n then biasMean p else 0) +
      biasSigma p * B.fourierCoeff (B.productFunction (subsetMultiIndex {i}))
        (subsetMultiIndex S) = _
  rw [B.fourierCoeff_productFunction]
  have hzero : subsetMultiIndex S = B.zeroMultiIndex n ↔ S = ∅ := by
    change subsetMultiIndex S = subsetMultiIndex ∅ ↔ S = ∅
    exact subsetMultiIndex_injective.eq_iff
  have hsingle : subsetMultiIndex {i} = subsetMultiIndex S ↔ S = {i} := by
    rw [subsetMultiIndex_injective.eq_iff, eq_comm]
  simp only [hzero, hsingle]
  by_cases hS0 : S = ∅
  · subst S
    simp
  · by_cases hSi : S = {i} <;> simp [hS0, hSi]

/-- Example 8.41's three coefficient clauses as separate reusable statements. -/
theorem biasedFourierCoeff_dictator_empty
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n) :
    biasedFourierCoeff p hp (fun x ↦ signValue (x i)) ∅ = biasMean p := by
  simp [biasedFourierCoeff_dictator p hp i]

theorem biasedFourierCoeff_dictator_singleton
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n) :
    biasedFourierCoeff p hp (fun x ↦ signValue (x i)) {i} = biasSigma p := by
  simp [biasedFourierCoeff_dictator p hp i]

theorem biasedFourierCoeff_dictator_other
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n)
    (S : Finset (Fin n)) (hS0 : S ≠ ∅) (hSi : S ≠ {i}) :
    biasedFourierCoeff p hp (fun x ↦ signValue (x i)) S = 0 := by
  simp [biasedFourierCoeff_dictator p hp i, hS0, hSi]

/-- O'Donnell, Notation 8.43: view a fixed cube function under the `p`-biased product law.
The underlying function is unchanged; the explicit `p` and proof arguments prevent the law from
being hidden at API boundaries. -/
def biasedView
    (p : ℝ) (_hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) : ProductL2 Sign n :=
  f

@[simp] theorem biasedView_apply
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    biasedView p hp f x = f x :=
  rfl

/-- The public Notation 8.43 bridge preserves the expected biased coefficient API. -/
theorem biasedFourierCoeff_biasedView
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    biasedFourierCoeff p hp (biasedView p hp f) S = biasedFourierCoeff p hp f S :=
  rfl

/-- O'Donnell, Example 8.42: the first bit selects the second or third bit. -/
def selectionFunction (x : {−1,1}^[3]) : Sign :=
  if x 0 = -1 then x 1 else x 2

/-- Example 8.42's exact biased Fourier expansion, stated pointwise. -/
theorem selectionFunction_biased_expansion
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (x : {−1,1}^[3]) :
    signValue (selectionFunction x) =
      biasMean p +
        ((1 / 2 : ℝ) - biasMean p / 2) * biasSigma p *
          biasedMonomial p hp {1} x +
        ((1 / 2 : ℝ) + biasMean p / 2) * biasSigma p *
          biasedMonomial p hp {2} x -
        (1 / 2 : ℝ) * biasSigma p ^ 2 * biasedMonomial p hp {0, 1} x +
        (1 / 2 : ℝ) * biasSigma p ^ 2 * biasedMonomial p hp {0, 2} x := by
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  have hs2 := biasSigma_sq p ⟨hp.1.le, hp.2.le⟩
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [selectionFunction, h0, h1, h2, biasedMonomial_apply,
          biasedStandardizedSign] <;>
        field_simp [hs] <;>
        simp [biasMean, biasVarianceScale] at hs2 ⊢ <;>
        nlinarith

/-- O'Donnell, Definition 8.44: the biased discrete derivative. -/
noncomputable def biasedDiscreteDerivative
    (p : ℝ) (i : Fin n) (f : {−1,1}^[n] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ biasSigma p *
    (f (setCoordinate x i 1) - f (setCoordinate x i (-1))) / 2

/-- The biased derivative is `σ` times the canonical discrete derivative. -/
theorem biasedDiscreteDerivative_eq_sigma_mul
    (p : ℝ) (i : Fin n) (f : {−1,1}^[n] → ℝ) :
    biasedDiscreteDerivative p i f =
      fun x ↦ biasSigma p * discreteDerivative i f x := by
  funext x
  simp [biasedDiscreteDerivative, discreteDerivative_apply]
  ring

theorem biasSigma_mul_standardizedSign_difference_div_two
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    biasSigma p *
      (biasedStandardizedSign p 1 - biasedStandardizedSign p (-1)) / 2 = 1 := by
  rw [biasedStandardizedSign_one_eq, biasedStandardizedSign_neg_one_eq]
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  field_simp [hs]
  ring

/-- Definition 8.44: the biased derivative deletes a present basis coordinate and kills an
absent one. -/
theorem biasedDiscreteDerivative_biasedMonomial
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin n) (S : Finset (Fin n)) (x : {−1,1}^[n]) :
    biasedDiscreteDerivative p i (biasedMonomial p hp S) x =
      if i ∈ S then biasedMonomial p hp (S.erase i) x else 0 := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hprod (b : Sign) :
        ∏ j ∈ S.erase i, biasedStandardizedSign p (setCoordinate x i b j) =
          ∏ j ∈ S.erase i, biasedStandardizedSign p (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [setCoordinate_apply_of_ne x (Finset.ne_of_mem_erase hj)]
    rw [biasedDiscreteDerivative, biasedMonomial_apply, biasedMonomial_apply,
      ← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    simp only [setCoordinate_apply_self, hprod]
    rw [show biasSigma p *
        (biasedStandardizedSign p 1 * (∏ j ∈ S.erase i, biasedStandardizedSign p (x j)) -
          biasedStandardizedSign p (-1) *
            (∏ j ∈ S.erase i, biasedStandardizedSign p (x j))) / 2 =
        (biasSigma p *
          (biasedStandardizedSign p 1 - biasedStandardizedSign p (-1)) / 2) *
            (∏ j ∈ S.erase i, biasedStandardizedSign p (x j)) by ring]
    rw [biasSigma_mul_standardizedSign_difference_div_two p hp, one_mul]
    rw [biasedMonomial_apply]
  · rw [if_neg hi]
    have hprod (b : Sign) :
        ∏ j ∈ S, biasedStandardizedSign p (setCoordinate x i b j) =
          ∏ j ∈ S, biasedStandardizedSign p (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : j ≠ i := by
        intro h
        subst j
        exact hi hj
      rw [setCoordinate_apply_of_ne x hne]
    simp [biasedDiscreteDerivative, biasedMonomial_apply, hprod]

/-- Definition 8.44: the Fourier expansion of the biased derivative. -/
theorem biasedDiscreteDerivative_eq_fourier_sum
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) (x : {−1,1}^[n]) :
    biasedDiscreteDerivative p i f x =
      ∑ S with i ∈ S,
        biasedFourierCoeff p hp f S * biasedMonomial p hp (S.erase i) x := by
  classical
  rw [biasedDiscreteDerivative, biased_fourier_expansion p hp f,
    biased_fourier_expansion p hp f]
  calc
    biasSigma p *
        ((∑ S, biasedFourierCoeff p hp f S *
            biasedMonomial p hp S (setCoordinate x i 1)) -
          ∑ S, biasedFourierCoeff p hp f S *
            biasedMonomial p hp S (setCoordinate x i (-1))) / 2 =
        ∑ S, biasedFourierCoeff p hp f S *
          biasedDiscreteDerivative p i (biasedMonomial p hp S) x := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro S _
      rw [biasedDiscreteDerivative]
      ring
    _ = ∑ S with i ∈ S,
        biasedFourierCoeff p hp f S * biasedMonomial p hp (S.erase i) x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      rw [biasedDiscreteDerivative_biasedMonomial]
      split_ifs <;> ring

/-! ## Influences under the biased law -/

/-- Expectation under the one-site biased sign law is the explicit two-point weighted average. -/
theorem pmfExpectation_biasedSignPMF
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (g : Sign → ℝ) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) g =
      (1 - p) * g 1 + p * g (-1) := by
  classical
  unfold pmfExpectation
  rw [show (Finset.univ : Finset Sign) = {1, -1} by
    ext x
    simp [Int.units_eq_one_or]]
  rw [Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
    Finset.sum_singleton, biasedSignPMF_apply_toReal,
    biasedSignPMF_apply_toReal]
  simp

/-- Pointwise form of Proposition 8.45: the conditional coordinate variance of a Boolean
function is `σ²` exactly when the coordinate is pivotal. -/
theorem coordinateConditionalVariance_biasedSignPMF_toReal
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) (x : {−1,1}^[n]) :
    coordinateConditionalVariance (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        f.toReal i x =
      biasSigma p ^ 2 *
        (if f x ≠ f (flipCoordinate x i) then (1 : ℝ) else 0) := by
  let xplus := setCoordinate x i 1
  let xminus := setCoordinate x i (-1)
  have hplusSet : replaceCoordinate x i 1 = xplus := rfl
  have hminusSet : replaceCoordinate x i (-1) = xminus := rfl
  rcases Int.units_eq_one_or (f xplus) with hfp | hfp <;>
    rcases Int.units_eq_one_or (f xminus) with hfm | hfm <;>
      rcases Int.units_eq_one_or (x i) with hxi | hxi
  all_goals
    have hxself : setCoordinate x i (x i) = x := setCoordinate_eq_self x i
    have hxcurrent : (if x i = 1 then xplus else xminus) = x := by
      rcases Int.units_eq_one_or (x i) with hx | hx
      · simpa [hx, xplus] using hxself
      · simpa [hx, xminus] using hxself
    have hfx : f x = if x i = 1 then f xplus else f xminus := by
      by_cases hxone : x i = 1
      · have hxpeq : xplus = x := by
          simpa [xplus, hxone] using hxself
        simp [hxone, hxpeq]
      · have hxneg : x i = -1 := (Int.units_eq_one_or (x i)).resolve_left hxone
        have hxmeq : xminus = x := by
          simpa [xminus, hxneg] using hxself
        simp [hxone, hxmeq]
    have hflip :
        flipCoordinate x i = if x i = 1 then xminus else xplus := by
      funext j
      by_cases hji : j = i
      · subst j
        rcases Int.units_eq_one_or (x i) with hx | hx <;>
          simp [flipCoordinate, xplus, xminus, setCoordinate, hx]
      · simp [flipCoordinate, xplus, xminus, setCoordinate,
          Function.update_of_ne hji, hxi]
    unfold coordinateConditionalVariance
    rw [pmfExpectation_biasedSignPMF p hp]
    simp only [hplusSet, hminusSet]
    rw [pmfExpectation_biasedSignPMF p hp]
    simp only [hplusSet, hminusSet]
    simp [BooleanFunction.toReal, hfp, hfm, hxi, hfx, xplus, xminus, hflip,
      biasSigma_sq p ⟨hp.1.le, hp.2.le⟩, biasVarianceScale] <;>
      ring

/-- Probability that flipping coordinate `i` changes a Boolean function under the biased product
law. -/
noncomputable def biasedFlipProbability
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) : ℝ :=
  productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) fun x ↦
    if f x ≠ f (flipCoordinate x i) then 1 else 0

/-- Proposition 8.45: generalized influence equals `σ²` times deterministic-flip
probability. -/
theorem productInfluence_biased_eq_sigma_sq_mul_flipProbability
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) :
    productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      biasSigma p ^ 2 * biasedFlipProbability p hp f i := by
  let B := biasedSiteFourierBasis p hp
  rw [B.productInfluence_eq_expect_coordinateConditionalVariance]
  unfold biasedFlipProbability productMean
  rw [show coordinateConditionalVariance
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      fun x ↦ biasSigma p ^ 2 *
        (if f x ≠ f (flipCoordinate x i) then (1 : ℝ) else 0) by
    funext x
    exact coordinateConditionalVariance_biasedSignPMF_toReal p hp f i x]
  exact pmfExpectation_const_mul _ _ _

/-- Biased sensitivity is the number of pivotal coordinates at an input. -/
noncomputable def biasedSensitivity
    (f : BooleanFunction n) (x : {−1,1}^[n]) : ℕ :=
  (Finset.univ.filter fun i ↦ f x ≠ f (flipCoordinate x i)).card

/-- The real cast of biased sensitivity is the sum of pivotality indicators. -/
theorem biasedSensitivity_cast
    (f : BooleanFunction n) (x : {−1,1}^[n]) :
    (biasedSensitivity f x : ℝ) =
      ∑ i, if f x ≠ f (flipCoordinate x i) then 1 else 0 := by
  classical
  unfold biasedSensitivity
  calc
    ((Finset.univ.filter fun i ↦ f x ≠ f (flipCoordinate x i)).card : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i ↦ f x ≠ f (flipCoordinate x i)),
          (1 : ℝ) := by simp
    _ = ∑ i, if f x ≠ f (flipCoordinate x i) then 1 else 0 := by
      rw [Finset.sum_filter]

/-- Proposition 8.45: total influence is `σ²` times expected sensitivity. -/
theorem productTotalInfluence_biased_eq_sigma_sq_mul_expect_sensitivity
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal =
      biasSigma p ^ 2 *
        productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
          (fun x ↦ (biasedSensitivity f x : ℝ)) := by
  unfold productTotalInfluence
  simp_rw [productInfluence_biased_eq_sigma_sq_mul_flipProbability p hp]
  rw [← Finset.mul_sum]
  unfold biasedFlipProbability productMean
  rw [← pmfExpectation_sum]
  apply congrArg (fun z ↦ biasSigma p ^ 2 * z)
  apply congrArg (pmfExpectation
    (productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n))
  funext x
  exact (biasedSensitivity_cast f x).symm

/-- Flip probability is the biased expectation of the squared canonical discrete derivative. -/
theorem biasedFlipProbability_eq_expect_sq_discreteDerivative
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) :
    biasedFlipProbability p hp f i =
      productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (fun x ↦ discreteDerivative i f.toReal x ^ 2) := by
  unfold biasedFlipProbability productMean
  apply congrArg (pmfExpectation _)
  funext x
  rw [sq_discreteDerivative_toReal_eq_pivotalIndicator]
  simp [pivotalIndicator, IsPivotal]

/-- The singleton biased Fourier coefficient is `σ` times the biased mean of the canonical
discrete derivative. -/
theorem biasedFourierCoeff_singleton_eq_sigma_mul_expect_discreteDerivative
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    biasedFourierCoeff p hp f {i} =
      biasSigma p *
        productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
          (discreteDerivative i f) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  let h : ProductL2 Sign n := fun x ↦ f x * biasedMonomial p hp {i} x
  have hprojection : coordinateProjection law i h =
      biasSigma p • discreteDerivative i f := by
    funext x
    rw [coordinateProjection_apply, pmfExpectation_biasedSignPMF p hp]
    simp only [h, replaceCoordinate, biasedMonomial_apply, Finset.prod_singleton]
    simp only [Function.update_self]
    rw [biasedStandardizedSign_one_eq, biasedStandardizedSign_neg_one_eq]
    have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
    have hs2 := biasSigma_sq p ⟨hp.1.le, hp.2.le⟩
    simp only [Pi.smul_apply, smul_eq_mul, discreteDerivative_apply]
    field_simp [hs]
    rw [hs2]
    unfold biasVarianceScale
    simp only [setCoordinate]
    ring
  unfold biasedFourierCoeff FiniteFourierBasis.fourierCoeff productMean
  change pmfExpectation (productProbabilityPMF law n) h =
    biasSigma p * pmfExpectation (productProbabilityPMF law n) (discreteDerivative i f)
  calc
    pmfExpectation (productProbabilityPMF law n) h =
        productMean law (coordinateProjection law i h) := by
      simpa [law, B, productMean, coordinateProjection] using
        ((biasedSiteFourierBasis p hp).productMean_projectOnCoordinates
          (Finset.univ.erase i) h).symm
    _ = productMean law (biasSigma p • discreteDerivative i f) := by rw [hprojection]
    _ = biasSigma p * productMean law (discreteDerivative i f) :=
      productMean_smul law (biasSigma p) _

/-- Proposition 8.45, monotone case: influence is `σ` times the singleton coefficient. -/
theorem productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) :
    productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      biasSigma p * biasedFourierCoeff p hp f.toReal {i} := by
  rw [productInfluence_biased_eq_sigma_sq_mul_flipProbability p hp f i,
    biasedFlipProbability_eq_expect_sq_discreteDerivative p hp f i]
  have hsq : (fun x ↦ discreteDerivative i f.toReal x ^ 2) =
      discreteDerivative i f.toReal := by
    funext x
    exact sq_discreteDerivative_toReal_eq_self_of_monotone f hf i x
  rw [hsq,
    biasedFourierCoeff_singleton_eq_sigma_mul_expect_discreteDerivative p hp f.toReal i]
  ring

/-! ## Encoded finite graph properties -/

/-- Definition 8.46: an undirected loopless edge is a two-element set of vertices. -/
abbrev GraphEdge (v : ℕ) := {e : Finset (Fin v) // e.card = 2}

/-- Definition 8.46: an encoded graph records whether each possible edge is present. -/
abbrev EncodedGraph (v : ℕ) := GraphEdge v → Bool

/-- Relabeling vertices induces an equivalence of the possible edges. -/
def graphEdgePermEquiv {v : ℕ} (σ : Equiv.Perm (Fin v)) :
    GraphEdge v ≃ GraphEdge v :=
  σ.finsetCongr.subtypeEquiv fun e ↦ by simp

/-- Relabel an encoded graph by a vertex permutation. -/
def permuteEncodedGraph {v : ℕ} (σ : Equiv.Perm (Fin v))
    (G : EncodedGraph v) : EncodedGraph v :=
  G ∘ (graphEdgePermEquiv σ).symm

/-- Definition 8.46: a graph property is invariant under all vertex relabelings. -/
def IsGraphProperty {v : ℕ} (P : EncodedGraph v → Bool) : Prop :=
  ∀ σ G, P (permuteEncodedGraph σ G) = P G

/-- Coordinatewise inclusion of edge sets. -/
def EncodedGraphLE {v : ℕ} (G H : EncodedGraph v) : Prop :=
  ∀ e, G e = true → H e = true

/-- A graph predicate is monotone when adding edges cannot change true to false. -/
def IsMonotoneGraphProperty {v : ℕ} (P : EncodedGraph v → Bool) : Prop :=
  ∀ ⦃G H⦄, EncodedGraphLE G H → P G = true → P H = true

/-- Number of present edges. -/
def encodedGraphEdgeCount {v : ℕ} (G : EncodedGraph v) : ℕ :=
  ∑ e, if G e then 1 else 0

/-- Relabeling preserves the number of edges. -/
theorem encodedGraphEdgeCount_permute {v : ℕ}
    (σ : Equiv.Perm (Fin v)) (G : EncodedGraph v) :
    encodedGraphEdgeCount (permuteEncodedGraph σ G) = encodedGraphEdgeCount G := by
  unfold encodedGraphEdgeCount permuteEncodedGraph
  change (∑ e, if G ((graphEdgePermEquiv σ).symm e) then 1 else 0) =
    ∑ e, if G e then 1 else 0
  apply Fintype.sum_equiv (graphEdgePermEquiv σ).symm
  intro e
  rfl

/-- Example 8.47: the edge-majority predicate. -/
def edgeMajorityGraphProperty {v : ℕ} (G : EncodedGraph v) : Bool :=
  decide (Fintype.card (GraphEdge v) ≤ 2 * encodedGraphEdgeCount G)

/-- Example 8.47: edge majority is a graph property. -/
theorem edgeMajority_isGraphProperty (v : ℕ) :
    IsGraphProperty (@edgeMajorityGraphProperty v) := by
  intro σ G
  simp [edgeMajorityGraphProperty, encodedGraphEdgeCount_permute]

/-- Example 8.47: parity of the number of graph edges. -/
def edgeParityGraphProperty {v : ℕ} (G : EncodedGraph v) : Bool :=
  decide (Odd (encodedGraphEdgeCount G))

/-- Example 8.47: edge parity is a graph property. -/
theorem edgeParity_isGraphProperty (v : ℕ) :
    IsGraphProperty (@edgeParityGraphProperty v) := by
  intro σ G
  simp [edgeParityGraphProperty, encodedGraphEdgeCount_permute]

/-- Edge majority is monotone under addition of edges. -/
theorem edgeMajority_isMonotoneGraphProperty (v : ℕ) :
    IsMonotoneGraphProperty (@edgeMajorityGraphProperty v) := by
  intro G H hGH hG
  simp only [edgeMajorityGraphProperty, decide_eq_true_eq] at hG ⊢
  have hcount : encodedGraphEdgeCount G ≤ encodedGraphEdgeCount H := by
    unfold encodedGraphEdgeCount
    apply Finset.sum_le_sum
    intro e _
    by_cases hGe : G e = true
    · have hHe := hGH e hGe
      simp [hGe, hHe]
    · cases hGb : G e <;> simp_all
  exact hG.trans (Nat.mul_le_mul_left 2 hcount)

/-- Boolean edge-presence law: `true` has probability `p`. -/
noncomputable def biasedBoolPMF
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  (biasedSignPMF p hp).map fun x ↦ decide (x = (-1 : Sign))

/-- Definition 8.46: the finite Erdős--Rényi product law `G(v,p)`. -/
noncomputable def erdosRenyiPMF
    (v : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF (EncodedGraph v) :=
  independentProductPMF fun _ : GraphEdge v ↦ biasedBoolPMF p hp

/-- Definition 8.46's structural statement: graph properties are transitive-symmetric under the
vertex-permutation action on edge coordinates. -/
theorem graphProperty_invariant
    {v : ℕ} {P : EncodedGraph v → Bool} (hP : IsGraphProperty P)
    (σ : Equiv.Perm (Fin v)) (G : EncodedGraph v) :
    P (permuteEncodedGraph σ G) = P G :=
  hP σ G

/-! ## Margulis--Russo calculus -/

/-- Uniform Walsh monomials have moment `μ^|S|` under the `p`-biased product law. -/
theorem productMean_biasedSignPMF_monomial
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) :
    productMean (biasedSignPMF p hp) (monomial S) =
      biasMean p ^ S.card := by
  classical
  let law := biasedSignPMF p hp
  let q : (i : Fin n) → Sign → ℝ := fun i x ↦ if i ∈ S then signValue x else 1
  have hmonomial : (monomial S : {−1,1}^[n] → ℝ) = fun x ↦ ∏ i, q i (x i) := by
    funext x
    rw [monomial]
    simp [q]
  unfold productMean
  rw [hmonomial, productProbabilityPMF,
    pmfExpectation_independentProductPMF_prod (fun _ : Fin n ↦ law) q]
  have hfactor (i : Fin n) : pmfExpectation law (q i) =
      if i ∈ S then biasMean p else 1 := by
    by_cases hi : i ∈ S
    · simp [q, hi, law, pmfExpectation_biasedSignPMF_signValue]
    · simp [q, hi, pmfExpectation_const]
  simp_rw [hfactor]
  rw [Fintype.prod_ite_mem]
  simp

/-- The finite polynomial giving `𝔼[f]` as a function of the common coordinate mean `μ`. -/
noncomputable def biasedExpectationPolynomial
    (f : {−1,1}^[n] → ℝ) (μ : ℝ) : ℝ :=
  ∑ S, μ ^ S.card * fourierCoeff f S

/-- Evaluation of the expectation polynomial at `μ = 1-2p` is the actual biased
expectation. -/
theorem biasedExpectationPolynomial_biasMean
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    biasedExpectationPolynomial f (biasMean p) =
      productMean (biasedSignPMF p hp) f := by
  classical
  let law := biasedSignPMF p hp
  unfold biasedExpectationPolynomial productMean
  calc
    (∑ S, biasMean p ^ S.card * fourierCoeff f S) =
        ∑ S, fourierCoeff f S *
          pmfExpectation (productProbabilityPMF law n) (monomial S) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← productMean_biasedSignPMF_monomial p hp S]
      change productMean (biasedSignPMF p hp) (monomial S) *
        fourierCoeff f S = fourierCoeff f S *
          productMean law (monomial S)
      simp [law, mul_comm]
    _ = pmfExpectation (productProbabilityPMF law n)
        (fun x ↦ ∑ S, fourierCoeff f S * monomial S x) := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [pmfExpectation_const_mul]
    _ = pmfExpectation (productProbabilityPMF law n) f := by
      apply congrArg (pmfExpectation (productProbabilityPMF law n))
      funext x
      exact (fourier_expansion f x).symm

/-- The derivative of the finite expectation polynomial. -/
theorem hasDerivAt_biasedExpectationPolynomial
    (f : {−1,1}^[n] → ℝ) (μ : ℝ) :
    HasDerivAt (biasedExpectationPolynomial f)
      (∑ S, (S.card : ℝ) * μ ^ (S.card - 1) * fourierCoeff f S) μ := by
  unfold biasedExpectationPolynomial
  apply HasDerivAt.fun_sum
  intro S _
  simpa [mul_assoc] using
    (hasDerivAt_pow S.card μ).mul_const (fourierCoeff f S)

/-- Biased expectation of a canonical discrete derivative in uniform Fourier coordinates. -/
theorem productMean_biasedSignPMF_discreteDerivative
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (discreteDerivative i f) =
      ∑ S with i ∈ S,
        fourierCoeff f S * biasMean p ^ (S.card - 1) := by
  classical
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  unfold productMean
  have hfun : discreteDerivative i f = fun x ↦
      ∑ S, if i ∈ S then fourierCoeff f S * monomial (S.erase i) x else 0 := by
    funext x
    rw [discreteDerivative_eq_fourier_sum, Finset.sum_filter]
  rw [hfun, pmfExpectation_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    rw [pmfExpectation_const_mul]
    rw [show pmfExpectation (productProbabilityPMF law n) (monomial (S.erase i)) =
        productMean law (monomial (S.erase i)) by rfl,
      productMean_biasedSignPMF_monomial p ⟨hp.1.le, hp.2.le⟩,
      Finset.card_erase_of_mem hi]
  · simp [hi, pmfExpectation_const]

/-- Summing biased derivative means gives the formal derivative of the expectation
polynomial. -/
theorem sum_productMean_biasedSignPMF_discreteDerivative
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    ∑ i, productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (discreteDerivative i f) =
      ∑ S, (S.card : ℝ) * biasMean p ^ (S.card - 1) * fourierCoeff f S := by
  classical
  simp_rw [productMean_biasedSignPMF_discreteDerivative p hp f,
    Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [show (∑ i, if i ∈ S then
      fourierCoeff f S * biasMean p ^ (S.card - 1) else 0) =
      (S.card : ℝ) *
        (fourierCoeff f S * biasMean p ^ (S.card - 1)) by
    calc
      (∑ i, if i ∈ S then fourierCoeff f S * biasMean p ^ (S.card - 1) else 0) =
          ∑ i ∈ S, fourierCoeff f S * biasMean p ^ (S.card - 1) := by
        simp [Finset.sum_ite_mem]
      _ = (S.card : ℝ) *
          (fourierCoeff f S * biasMean p ^ (S.card - 1)) := by simp]
  ring

/-- Margulis--Russo Formula (8.8): exact derivative with respect to `μ`. -/
theorem hasDerivAt_biasedExpectationPolynomial_eq_singletons
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    HasDerivAt (biasedExpectationPolynomial f)
      ((biasSigma p)⁻¹ * ∑ i, biasedFourierCoeff p hp f {i})
      (biasMean p) := by
  have hbase := hasDerivAt_biasedExpectationPolynomial f (biasMean p)
  convert hbase using 1
  rw [← sum_productMean_biasedSignPMF_discreteDerivative p hp f]
  simp_rw [biasedFourierCoeff_singleton_eq_sigma_mul_expect_discreteDerivative p hp f]
  rw [← Finset.mul_sum]
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  field_simp [hs]

/-- The probability that a Boolean function has sign `-1`, under the actual biased law. -/
noncomputable def biasedMinusProbability
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : BooleanFunction n) : ℝ :=
  productMean (biasedSignPMF p hp) fun x ↦ if f x = -1 then 1 else 0

/-- A globally defined finite polynomial for the biased `-1` probability. -/
noncomputable def biasedMinusProbabilityPolynomial
    (f : BooleanFunction n) (p : ℝ) : ℝ :=
  (1 - biasedExpectationPolynomial f.toReal (biasMean p)) / 2

/-- Expected sign equals one minus twice the probability of sign `-1`. -/
theorem productMean_toReal_eq_one_sub_two_mul_minusProbability
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (f : Ω → Sign) :
    pmfExpectation law (fun x ↦ signValue (f x)) =
      1 - 2 * pmfExpectation law (fun x ↦ if f x = -1 then 1 else 0) := by
  have hpoint : (fun x ↦ signValue (f x)) =
    (fun _ ↦ (1 : ℝ)) + (-2 : ℝ) •
        (fun x ↦ if f x = -1 then (1 : ℝ) else 0) := by
    funext x
    rcases Int.units_eq_one_or (f x) with hx | hx
    · simp [hx]
    · simp [hx]
      norm_num
  rw [hpoint, pmfExpectation_add_fun, pmfExpectation_const,
    pmfExpectation_smul_fun]
  ring

/-- The probability polynomial agrees with the actual biased probability throughout `[0,1]`. -/
theorem biasedMinusProbabilityPolynomial_eq
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (f : BooleanFunction n) :
    biasedMinusProbabilityPolynomial f p = biasedMinusProbability p hp f := by
  unfold biasedMinusProbabilityPolynomial biasedMinusProbability
  rw [biasedExpectationPolynomial_biasMean p hp]
  have hsign := productMean_toReal_eq_one_sub_two_mul_minusProbability
    (productProbabilityPMF (biasedSignPMF p hp) n) f
  change (1 - productMean (biasedSignPMF p hp) f.toReal) / 2 = _
  unfold productMean at hsign ⊢
  have hsign' :
      pmfExpectation (productProbabilityPMF (biasedSignPMF p hp) n) f.toReal =
        1 - 2 * pmfExpectation (productProbabilityPMF (biasedSignPMF p hp) n)
          (fun x ↦ if f x = -1 then 1 else 0) := by
    change pmfExpectation (productProbabilityPMF (biasedSignPMF p hp) n)
      (fun x ↦ signValue (f x)) = _
    exact hsign
  rw [hsign']
  ring

/-- The `p`-derivative of the `-1` probability polynomial is the Margulis--Russo singleton
sum. -/
theorem hasDerivAt_biasedMinusProbabilityPolynomial
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) :
    HasDerivAt (biasedMinusProbabilityPolynomial f)
      ((biasSigma p)⁻¹ * ∑ i, biasedFourierCoeff p hp f.toReal {i}) p := by
  have harg : HasDerivAt biasMean (-2) p := by
    change HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) p
    simpa using ((hasDerivAt_id p).const_mul 2).const_sub 1
  have hcomp :=
    (hasDerivAt_biasedExpectationPolynomial_eq_singletons p hp f.toReal).comp p harg
  have hresult := ((hasDerivAt_const p 1).sub hcomp).div_const 2
  change HasDerivAt
    (fun t ↦ (1 - biasedExpectationPolynomial f.toReal (biasMean t)) / 2) _ p
  convert hresult using 1 <;> try rfl
  ring

/-- Margulis--Russo Formula (8.9): for monotone Boolean functions the `p`-derivative is
`I[f]/σ²`. -/
theorem hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) :
    HasDerivAt (biasedMinusProbabilityPolynomial f)
      (productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal /
        biasSigma p ^ 2) p := by
  have hbase := hasDerivAt_biasedMinusProbabilityPolynomial p hp f
  convert hbase using 1
  have hinf :
      productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal =
        biasSigma p * ∑ i, biasedFourierCoeff p hp f.toReal {i} := by
    unfold productTotalInfluence
    simp_rw [productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone p hp f hf]
    rw [Finset.mul_sum]
  rw [hinf]
  have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
  field_simp [hs]

/-- A cube function is nonconstant when it takes two distinct values. -/
def IsNonconstantCubeFunction {α : Type*} (f : {−1,1}^[n] → α) : Prop :=
  ∃ x y, f x ≠ f y

/-- Product-space Poincaré inequality specialized to the biased sign basis. -/
theorem productVariance_le_productTotalInfluence_biased
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    productVariance (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f ≤
      productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f := by
  let B := biasedSiteFourierBasis p hp
  rw [B.variance_eq_sum_sq_fourierCoeff,
    B.productTotalInfluence_eq_sum_order_mul_sq_fourierCoeff,
    Finset.sum_filter]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a = B.zeroMultiIndex n
  · subst a
    simp [multiIndexOrder, multiIndexSupport,
      FiniteFourierBasis.zeroMultiIndex]
  · rw [if_pos ha]
    have horder : 1 ≤ multiIndexOrder B.zeroIndex a := by
      rw [multiIndexOrder, Finset.one_le_card]
      by_contra hempty
      have hzero : a = B.zeroMultiIndex n := by
        funext i
        have hi : i ∉ multiIndexSupport B.zeroIndex a := fun hi ↦ hempty ⟨i, hi⟩
        simpa [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex] using hi
      exact ha hzero
    have horderReal : (1 : ℝ) ≤ multiIndexOrder B.zeroIndex a := by
      exact_mod_cast horder
    exact (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right horderReal
        (sq_nonneg (B.fourierCoeff f a)))

/-- A nonconstant Boolean function has positive variance under every full-support biased law. -/
theorem productVariance_biased_pos_of_nonconstant
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : IsNonconstantCubeFunction f) :
    0 < productVariance (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let centered : ProductL2 Sign n := fun x ↦ f.toReal x - productMean law f.toReal
  have hnonneg : 0 ≤ productVariance law f.toReal := by
    unfold productVariance
    exact pmfExpectation_nonneg _ fun x ↦ sq_nonneg _
  by_contra hnot
  have hzero : productVariance law f.toReal = 0 := le_antisymm (not_lt.mp hnot) hnonneg
  have hinner : pmfInner (productProbabilityPMF law n) centered centered = 0 := by
    rw [pmfInner_eq_expect]
    rw [show (fun x ↦ centered x * centered x) =
        (fun x ↦ (f.toReal x - productMean law f.toReal) ^ 2) by
      funext x
      ring]
    exact hzero
  have hfull : PMFHasFullSupport (productProbabilityPMF law n) :=
    productProbabilityPMF_hasFullSupport (biasedSignPMF_hasFullSupport p hp) n
  have hcentered := (pmfInner_self_eq_zero_iff hfull centered).mp hinner
  obtain ⟨x, y, hxy⟩ := hf
  apply hxy
  have hx := congrFun hcentered x
  have hy := congrFun hcentered y
  change signValue (f x) - productMean law f.toReal = 0 at hx
  change signValue (f y) - productMean law f.toReal = 0 at hy
  apply signValue_injective
  linarith

/-- A nonconstant Boolean function has strictly positive total influence under the biased law. -/
theorem productTotalInfluence_biased_pos_of_nonconstant
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : IsNonconstantCubeFunction f) :
    0 < productTotalInfluence
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal :=
  (productVariance_biased_pos_of_nonconstant p hp f hf).trans_le
    (productVariance_le_productTotalInfluence_biased p hp f.toReal)

/-- The biased `-1` probability polynomial is continuous. -/
theorem continuous_biasedMinusProbabilityPolynomial
    (f : BooleanFunction n) :
    Continuous (biasedMinusProbabilityPolynomial f) := by
  unfold biasedMinusProbabilityPolynomial biasedExpectationPolynomial biasMean
  fun_prop

/-- Remark 8.48: the probability polynomial of a nonconstant monotone Boolean function is
strictly increasing on `[0,1]`. -/
theorem strictMonoOn_biasedMinusProbabilityPolynomial
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    StrictMonoOn (biasedMinusProbabilityPolynomial f) (Set.Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (continuous_biasedMinusProbabilityPolynomial f).continuousOn
  intro p hp
  have hp' : p ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [interior_Icc, zero_lt_one] using hp
  rw [(hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
    p hp' f hmono).deriv]
  exact div_pos (productTotalInfluence_biased_pos_of_nonconstant p hp' f hnonconst)
    (sq_pos_of_pos (biasSigma_pos p hp'))

/-- Remark 8.48 stated for the actual biased probabilities at two parameters. -/
theorem biasedMinusProbability_strictMono
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f)
    {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p < q) :
    biasedMinusProbability p hp f < biasedMinusProbability q hq f := by
  rw [← biasedMinusProbabilityPolynomial_eq p hp,
    ← biasedMinusProbabilityPolynomial_eq q hq]
  exact strictMonoOn_biasedMinusProbabilityPolynomial f hmono hnonconst hp hq hpq

/-- A nonconstant monotone Boolean function takes the two opposite values at the extremal
inputs. -/
theorem monotone_nonconstant_extreme_values
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    f (fun _ ↦ -1) = -1 ∧ f (fun _ ↦ 1) = 1 := by
  constructor
  · rcases Int.units_eq_one_or (f (fun _ ↦ -1)) with hbad | hgood
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnonconst
      apply hxy
      have hxle : (fun _ : Fin n ↦ (-1 : Sign)) ≤ x := fun i ↦ neg_one_le_sign (x i)
      have hyle : (fun _ : Fin n ↦ (-1 : Sign)) ≤ y := fun i ↦ neg_one_le_sign (y i)
      have hx := hmono hxle
      have hy := hmono hyle
      rw [hbad] at hx hy
      exact (sign_eq_one_of_one_le (f x) hx).trans
        (sign_eq_one_of_one_le (f y) hy).symm
    · exact hgood
  · rcases Int.units_eq_one_or (f (fun _ ↦ 1)) with hgood | hbad
    · exact hgood
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnonconst
      apply hxy
      have hxle : x ≤ (fun _ : Fin n ↦ (1 : Sign)) := fun i ↦ sign_le_one (x i)
      have hyle : y ≤ (fun _ : Fin n ↦ (1 : Sign)) := fun i ↦ sign_le_one (y i)
      have hx := hmono hxle
      have hy := hmono hyle
      rw [hbad] at hx hy
      exact (sign_eq_neg_one_of_le_neg_one (f x) hx).trans
        (sign_eq_neg_one_of_le_neg_one (f y) hy).symm

/-- Endpoint values of the probability polynomial. -/
theorem biasedMinusProbabilityPolynomial_endpoints
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    biasedMinusProbabilityPolynomial f 0 = 0 ∧
      biasedMinusProbabilityPolynomial f 1 = 1 := by
  have hextreme := monotone_nonconstant_extreme_values f hmono hnonconst
  have hplus : biasedExpectationPolynomial f.toReal 1 =
      signValue (f (fun _ ↦ (1 : Sign))) := by
    unfold biasedExpectationPolynomial
    calc
      (∑ S, (1 : ℝ) ^ S.card * fourierCoeff f.toReal S) =
          ∑ S, fourierCoeff f.toReal S * monomial S (fun _ ↦ (1 : Sign)) := by
        apply Finset.sum_congr rfl
        intro S _
        simp [monomial]
      _ = f.toReal (fun _ ↦ (1 : Sign)) :=
        (fourier_expansion f.toReal (fun _ ↦ (1 : Sign))).symm
      _ = signValue (f (fun _ ↦ (1 : Sign))) := rfl
  have hminus : biasedExpectationPolynomial f.toReal (-1) =
      signValue (f (fun _ ↦ (-1 : Sign))) := by
    unfold biasedExpectationPolynomial
    calc
      (∑ S, (-1 : ℝ) ^ S.card * fourierCoeff f.toReal S) =
          ∑ S, fourierCoeff f.toReal S * monomial S (fun _ ↦ (-1 : Sign)) := by
        apply Finset.sum_congr rfl
        intro S _
        simp [monomial, Finset.prod_const]
        ring
      _ = f.toReal (fun _ ↦ (-1 : Sign)) :=
        (fourier_expansion f.toReal (fun _ ↦ (-1 : Sign))).symm
      _ = signValue (f (fun _ ↦ (-1 : Sign))) := rfl
  constructor
  · unfold biasedMinusProbabilityPolynomial biasMean
    norm_num [hplus, hextreme.2]
  · unfold biasedMinusProbabilityPolynomial biasMean
    norm_num [hminus, hextreme.1]

/-- Existence and uniqueness of the critical probability from Definition 8.50. -/
theorem existsUnique_criticalProbability
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    ∃! p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧
      biasedMinusProbabilityPolynomial f p = 1 / 2 := by
  have hend := biasedMinusProbabilityPolynomial_endpoints f hmono hnonconst
  have hcontinuous := continuous_biasedMinusProbabilityPolynomial f
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc
      (biasedMinusProbabilityPolynomial f 0)
      (biasedMinusProbabilityPolynomial f 1) := by
    rw [hend.1, hend.2]
    norm_num
  obtain ⟨p, hpIcc, hpval⟩ :=
    (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hcontinuous.continuousOn hhalf)
  have hp0 : p ≠ 0 := by
    intro hp
    subst p
    rw [hend.1] at hpval
    norm_num at hpval
  have hp1 : p ≠ 1 := by
    intro hp
    subst p
    rw [hend.2] at hpval
    norm_num at hpval
  refine ⟨p, ⟨⟨lt_of_le_of_ne hpIcc.1 (Ne.symm hp0),
    lt_of_le_of_ne hpIcc.2 hp1⟩, hpval⟩, ?_⟩
  intro q hq
  apply (strictMonoOn_biasedMinusProbabilityPolynomial f hmono hnonconst).injOn
    ⟨hq.1.1.le, hq.1.2.le⟩ hpIcc
  rw [hq.2, hpval]

/-- Exercise 8.27: every probability level in `(0,1)` is attained at a unique bias. -/
theorem existsUnique_biasedMinusProbabilityPolynomial_eq
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧
      biasedMinusProbabilityPolynomial f p = α := by
  have hend := biasedMinusProbabilityPolynomial_endpoints f hmono hnonconst
  have hcontinuous := continuous_biasedMinusProbabilityPolynomial f
  have hmem : α ∈ Set.Icc
      (biasedMinusProbabilityPolynomial f 0)
      (biasedMinusProbabilityPolynomial f 1) := by
    rw [hend.1, hend.2]
    exact ⟨hα.1.le, hα.2.le⟩
  obtain ⟨p, hpIcc, hpval⟩ :=
    (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
      hcontinuous.continuousOn hmem)
  have hp0 : p ≠ 0 := by
    intro hp
    subst p
    rw [hend.1] at hpval
    linarith [hα.1]
  have hp1 : p ≠ 1 := by
    intro hp
    subst p
    rw [hend.2] at hpval
    linarith [hα.2]
  refine ⟨p, ⟨⟨lt_of_le_of_ne hpIcc.1 (Ne.symm hp0),
    lt_of_le_of_ne hpIcc.2 hp1⟩, hpval⟩, ?_⟩
  intro q hq
  apply (strictMonoOn_biasedMinusProbabilityPolynomial f hmono hnonconst).injOn
    ⟨hq.1.1.le, hq.1.2.le⟩ hpIcc
  rw [hq.2, hpval]

/-- Definition 8.50: the unique critical probability. -/
noncomputable def criticalProbability
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) : ℝ :=
  Classical.choose (existsUnique_criticalProbability f hmono hnonconst)

theorem criticalProbability_mem_Ioo
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    criticalProbability f hmono hnonconst ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (existsUnique_criticalProbability f hmono hnonconst)).1.1

theorem biasedMinusProbabilityPolynomial_criticalProbability
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    biasedMinusProbabilityPolynomial f (criticalProbability f hmono hnonconst) = 1 / 2 :=
  (Classical.choose_spec (existsUnique_criticalProbability f hmono hnonconst)).1.2

/-- Definition 8.50 in terms of the actual biased probability. -/
theorem biasedMinusProbability_criticalProbability
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) :
    biasedMinusProbability (criticalProbability f hmono hnonconst)
      ⟨(criticalProbability_mem_Ioo f hmono hnonconst).1.le,
        (criticalProbability_mem_Ioo f hmono hnonconst).2.le⟩ f = 1 / 2 := by
  rw [← biasedMinusProbabilityPolynomial_eq]
  exact biasedMinusProbabilityPolynomial_criticalProbability f hmono hnonconst

/-- Definition 8.50's associated `q_c`, `μ_c`, and `σ_c`. -/
noncomputable def criticalComplement
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) : ℝ :=
  1 - criticalProbability f hmono hnonconst

noncomputable def criticalMean
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) : ℝ :=
  biasMean (criticalProbability f hmono hnonconst)

noncomputable def criticalSigma
    (f : BooleanFunction n) (hmono : Monotone f)
    (hnonconst : IsNonconstantCubeFunction f) : ℝ :=
  biasSigma (criticalProbability f hmono hnonconst)

/-! ## The internally proved majority part of Example 8.49 -/

/-- Odd majority is balanced under the uniform sign law. -/
theorem productMean_uniform_majority_odd_eq_zero (m : ℕ) :
    productMean (uniformPMF Sign) (majority (2 * m + 1)).toReal = 0 := by
  rw [productMean_uniformSign]
  have hodd : Function.Odd (majority (2 * m + 1)).toReal := by
    intro x
    rw [BooleanFunction.toReal, BooleanFunction.toReal,
      majority_odd ⟨m, rfl⟩ x]
    rcases Int.units_eq_one_or (majority (2 * m + 1) x) with hx | hx <;>
      simp [hx]
  rw [mean, Fintype.expect_eq_sum_div_card, hodd.sum_eq_zero, zero_div]

/-- At `p=1/2`, the biased sign law is the uniform sign law. -/
theorem biasedSignPMF_one_half_eq_uniform :
    biasedSignPMF (1 / 2 : ℝ) (by constructor <;> norm_num) = uniformPMF Sign := by
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff'
    ((biasedSignPMF (1 / 2 : ℝ) (by constructor <;> norm_num)).apply_ne_top x)
    ((uniformPMF Sign).apply_ne_top x)]
  rw [biasedSignPMF_apply_toReal]
  rcases Int.units_eq_one_or x with hx | hx <;> subst x <;>
    norm_num [uniformPMF, PMF.uniformOfFintype_apply, Fintype.card_units_int]

/-- The odd-majority `-1` probability is exactly one half at unbiased input. -/
theorem biasedMinusProbabilityPolynomial_majority_one_half (m : ℕ) :
    biasedMinusProbabilityPolynomial (majority (2 * m + 1)) (1 / 2) = 1 / 2 := by
  rw [biasedMinusProbabilityPolynomial_eq (1 / 2)
    (by constructor <;> norm_num)]
  unfold biasedMinusProbability
  have hsign := productMean_toReal_eq_one_sub_two_mul_minusProbability
    (productProbabilityPMF
      (biasedSignPMF (1 / 2) (by constructor <;> norm_num)) (2 * m + 1))
    (majority (2 * m + 1))
  rw [biasedSignPMF_one_half_eq_uniform] at hsign
  have hmean : pmfExpectation
      (productProbabilityPMF (uniformPMF Sign) (2 * m + 1))
      (majority (2 * m + 1)).toReal = 0 := by
    exact productMean_uniform_majority_odd_eq_zero m
  change pmfExpectation
    (productProbabilityPMF (biasedSignPMF (1 / 2) (by constructor <;> norm_num))
      (2 * m + 1))
    (fun x ↦ if majority (2 * m + 1) x = -1 then 1 else 0) = 1 / 2
  rw [biasedSignPMF_one_half_eq_uniform]
  change pmfExpectation
      (productProbabilityPMF (uniformPMF Sign) (2 * m + 1))
      (fun x ↦ signValue (majority (2 * m + 1) x)) = _ at hsign
  change pmfExpectation
      (productProbabilityPMF (uniformPMF Sign) (2 * m + 1))
      (fun x ↦ signValue (majority (2 * m + 1) x)) = 0 at hmean
  rw [hmean] at hsign
  linarith

/-- Odd majority is nonconstant. -/
theorem majority_odd_isNonconstant (m : ℕ) :
    IsNonconstantCubeFunction (majority (2 * m + 1)) := by
  refine ⟨(fun _ ↦ -1), (fun _ ↦ 1), ?_⟩
  have hu := majority_unanimous (2 * m + 1) (by omega)
  rw [hu.1, hu.2]
  norm_num

/-- The critical probability of odd majority is `1/2`. -/
theorem criticalProbability_majority_odd (m : ℕ) :
    criticalProbability (majority (2 * m + 1))
      (majority_monotone (2 * m + 1))
      (majority_odd_isNonconstant m) = 1 / 2 := by
  let hmono := majority_monotone (2 * m + 1)
  let hnon := majority_odd_isNonconstant m
  have hunique := (Classical.choose_spec (existsUnique_criticalProbability
    (majority (2 * m + 1)) hmono hnon)).2
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      biasedMinusProbabilityPolynomial (majority (2 * m + 1)) (1 / 2) = 1 / 2 :=
    ⟨by constructor <;> norm_num,
      biasedMinusProbabilityPolynomial_majority_one_half m⟩
  have heq := hunique (1 / 2) hhalf
  change criticalProbability (majority (2 * m + 1)) hmono hnon = 1 / 2
  exact heq.symm

end FABL
