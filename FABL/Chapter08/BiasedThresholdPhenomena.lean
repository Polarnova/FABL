/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.BiasedAnalysis
public import FABL.Chapter04.DNFFormulas

/-!
# Biased threshold phenomena

Book items: Exercise 8.23; Exercises 8.24--8.25; the mathematically valid corrected forms and
counterexample for Exercise 8.26; Exercise 8.27 (reexported from
`FABL.Chapter08.BiasedAnalysis`); Exercise 8.28; Exercise 8.29(a)--(c); and Exercise 8.31(a)'s
uniform-layer and uniform-bias constructions, Exercise 8.29(e), 8.31(c), and the corrected form
of 8.31(d).

This module develops the nonhomogeneous biased cube, the higher discrete-derivative formulas,
the pivotal bounds for narrow DNF/CNF formulas, quantitative threshold lemmas, and the finite
Shapley distribution.  The externally sourced random-graph asymptotics mentioned near these
exercises remain statement-only Blueprint items and are not assumptions of the production library.

The displayed formula in Exercise 8.26(a) of the May 2021 edition is not valid with the book's
Definition 8.22 normalization (nor for arbitrary nonmonotone Boolean functions).  The declarations
below state and prove the exact fiber identity, its monotone specialization with the required
`sigma^2` denominator, and an explicit dictator counterexample to the printed formula.

Likewise, the printed factor `4` in Exercise 8.31(d) is incompatible with Definition 8.22:
the one-coordinate dictator has Shapley value `1` but `4 * integral_0^1 p(1-p) dp = 2/3`.
The correct integrand is influence divided by `p(1-p)`; the module proves the continuous
marginal-contribution form, its open-interval normalized-influence bridge, and the explicit
dictator counterexample.

Exercises 8.29(d) and 8.29(f), Exercise 8.30, and the uniform-maximal-path construction in
Exercise 8.31(a),
and the abstract-coordinate marginal theorem in 8.31(b) are not claimed by this module.
-/

open Finset Set Filter
open scoped Asymptotics BigOperators BooleanCube Topology

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Exercises 8.24--8.25: nonhomogeneous product biases -/

/-- Exercise 8.24: the independent sign law with a separate bias at every coordinate. -/
noncomputable def heterogeneousBiasedSignPMF
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) : PMF ({−1,1}^[n]) :=
  independentProductPMF fun i ↦
    biasedSignPMF (p i) ⟨(hp i).1.le, (hp i).2.le⟩

/-- The nonhomogeneous biased monomial `phi_S`. -/
noncomputable def heterogeneousBiasedMonomial
    (p : Fin n → ℝ) (S : Finset (Fin n)) (x : {−1,1}^[n]) : ℝ :=
  ∏ i ∈ S, biasedStandardizedSign (p i) (x i)

/-- The nonhomogeneous biased Fourier coefficient, as its defining weighted correlation. -/
noncomputable def heterogeneousBiasedFourierCoeff
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) : ℝ :=
  pmfExpectation (heterogeneousBiasedSignPMF p hp)
    (fun x ↦ f x * heterogeneousBiasedMonomial p S x)

/-- The multilinear `S`-partial derivative of a cube function, evaluated at a vector `mu`.
This is the coefficient formula obtained by differentiating the usual multilinear expansion. -/
noncomputable def cubePartialDerivativeAt
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) (mu : Fin n → ℝ) : ℝ :=
  ∑ T with S ⊆ T, fourierCoeff f T * ∏ i ∈ T \ S, mu i

/-- Exercise 8.25(a): the iterated standardized-basis derivative is the product of the
coordinate scales times the usual multilinear partial derivative. -/
noncomputable def heterogeneousBasisPartialDerivativeAt
    (p : Fin n → ℝ) (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (∏ i ∈ S, biasSigma (p i)) * cubePartialDerivativeAt f S x

theorem heterogeneousBasisPartialDerivativeAt_eq_prod_sigma_mul
    (p : Fin n → ℝ) (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    heterogeneousBasisPartialDerivativeAt p f S x =
      (∏ i ∈ S, biasSigma (p i)) * cubePartialDerivativeAt f S x := by
  rfl

/-- The one-site correlation between the sign and its standardized version is `sigma`. -/
theorem pmfExpectation_biasedSignPMF_sign_mul_standardized
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ signValue x * biasedStandardizedSign p x) = biasSigma p := by
  rw [show (fun x : Sign ↦ signValue x * biasedStandardizedSign p x) =
      fun x ↦ biasMean p * biasedStandardizedSign p x +
        biasSigma p * biasedStandardizedSign p x ^ 2 by
    funext x
    unfold biasedStandardizedSign
    have hs : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hp)
    field_simp [hs]
    ring]
  rw [pmfExpectation_add, pmfExpectation_const_mul, pmfExpectation_const_mul,
    pmfExpectation_biasedStandardizedSign p hp,
    pmfExpectation_biasedStandardizedSign_sq p hp]
  ring

/-- A monomial times a nonhomogeneous biased monomial factors coordinatewise. -/
private theorem monomial_mul_heterogeneousBiasedMonomial
    (p : Fin n → ℝ) (T S : Finset (Fin n)) (x : {−1,1}^[n]) :
    monomial T x * heterogeneousBiasedMonomial p S x =
      ∏ i, (if i ∈ T then signValue (x i) else 1) *
        (if i ∈ S then biasedStandardizedSign (p i) (x i) else 1) := by
  classical
  simp only [monomial, heterogeneousBiasedMonomial]
  calc
    (∏ i ∈ T, signValue (x i)) *
        ∏ i ∈ S, biasedStandardizedSign (p i) (x i) =
        (∏ i, if i ∈ T then signValue (x i) else 1) *
          ∏ i, if i ∈ S then biasedStandardizedSign (p i) (x i) else 1 := by
      simp
    _ = ∏ i, (if i ∈ T then signValue (x i) else 1) *
        (if i ∈ S then biasedStandardizedSign (p i) (x i) else 1) := by
      rw [Finset.prod_mul_distrib]

/-- The tensor-product moment used in Exercise 8.25. -/
theorem pmfExpectation_monomial_mul_heterogeneousBiasedMonomial
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (T S : Finset (Fin n)) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (fun x ↦ monomial T x * heterogeneousBiasedMonomial p S x) =
      if S ⊆ T then
        (∏ i ∈ S, biasSigma (p i)) * ∏ i ∈ T \ S, biasMean (p i)
      else 0 := by
  classical
  rw [show (fun x ↦ monomial T x * heterogeneousBiasedMonomial p S x) =
      fun x ↦ ∏ i, (if i ∈ T then signValue (x i) else 1) *
        (if i ∈ S then biasedStandardizedSign (p i) (x i) else 1) by
    funext x
    exact monomial_mul_heterogeneousBiasedMonomial p T S x]
  let law : Fin n → PMF Sign := fun i ↦
    biasedSignPMF (p i) ⟨(hp i).1.le, (hp i).2.le⟩
  change pmfExpectation (independentProductPMF law)
      (fun x ↦ ∏ i, (if i ∈ T then signValue (x i) else 1) *
        (if i ∈ S then biasedStandardizedSign (p i) (x i) else 1)) = _
  have hfactor := pmfExpectation_independentProductPMF_prod law
    (fun i x ↦ (if i ∈ T then signValue x else 1) *
      (if i ∈ S then biasedStandardizedSign (p i) x else 1))
  rw [hfactor]
  have hcoordinate (i : Fin n) :
      pmfExpectation (law i)
          (fun x ↦ (if i ∈ T then signValue x else 1) *
            (if i ∈ S then biasedStandardizedSign (p i) x else 1)) =
        if i ∈ S then
          if i ∈ T then biasSigma (p i) else 0
        else if i ∈ T then biasMean (p i) else 1 := by
    dsimp only [law]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
    · simp only [hiS, hiT, if_true]
      exact pmfExpectation_biasedSignPMF_sign_mul_standardized (p i) (hp i)
    · simp only [hiS, hiT, if_true, if_false, one_mul]
      exact pmfExpectation_biasedStandardizedSign (p i) (hp i)
    · simp only [hiS, hiT, if_false, mul_one]
      exact pmfExpectation_biasedSignPMF_signValue (p i)
        ⟨(hp i).1.le, (hp i).2.le⟩
    · simp [hiS, hiT, pmfExpectation_const_one]
  simp_rw [hcoordinate]
  by_cases hST : S ⊆ T
  · rw [if_pos hST]
    calc
      (∏ i, if i ∈ S then
          (if i ∈ T then biasSigma (p i) else 0)
        else if i ∈ T then biasMean (p i) else 1) =
          ∏ i, (if i ∈ S then biasSigma (p i) else 1) *
            (if i ∈ T \ S then biasMean (p i) else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hiS : i ∈ S
        · have hiT : i ∈ T := hST hiS
          simp [hiS, hiT]
        · by_cases hiT : i ∈ T <;> simp [hiS, hiT]
      _ = (∏ i ∈ S, biasSigma (p i)) * ∏ i ∈ T \ S, biasMean (p i) := by
        rw [Finset.prod_mul_distrib]
        rw [Finset.prod_ite_mem, Finset.prod_ite_mem]
        simp
  · rw [if_neg hST]
    obtain ⟨i, hiS, hiT⟩ := Set.not_subset.mp hST
    have hiS' : i ∈ S := by simpa using hiS
    have hiT' : i ∉ T := by simpa using hiT
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hiS', hiT']

/-- Exercise 8.25(b): the exact nonhomogeneous biased coefficient/partial-derivative formula. -/
theorem heterogeneousBiasedFourierCoeff_eq_prod_sigma_mul_partialDerivative
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    heterogeneousBiasedFourierCoeff p hp f S =
      (∏ i ∈ S, biasSigma (p i)) *
        cubePartialDerivativeAt f S (fun i ↦ biasMean (p i)) := by
  classical
  unfold heterogeneousBiasedFourierCoeff cubePartialDerivativeAt
  rw [show (fun x ↦ f x * heterogeneousBiasedMonomial p S x) =
      fun x ↦ ∑ T, fourierCoeff f T *
        (monomial T x * heterogeneousBiasedMonomial p S x) by
    funext x
    rw [fourier_expansion f x, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T _
    ring]
  rw [pmfExpectation_sum]
  simp_rw [pmfExpectation_const_mul,
    pmfExpectation_monomial_mul_heterogeneousBiasedMonomial p hp]
  rw [Finset.mul_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hST : S ⊆ T <;> simp [hST]
  ring

/-- The one-site first absolute moment of the standardized sign is `sigma`. -/
theorem pmfExpectation_abs_biasedStandardizedSign
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ |biasedStandardizedSign p x|) = biasSigma p := by
  rw [pmfExpectation_biasedSignPMF p hp,
    biasedStandardizedSign_one_eq, biasedStandardizedSign_neg_one_eq]
  have hs : 0 < biasSigma p := biasSigma_pos p hp
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hp.1.le) hs.le),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hp.2.le)) hs.le)]
  have hs0 : biasSigma p ≠ 0 := ne_of_gt hs
  have hs2 := biasSigma_sq p ⟨hp.1.le, hp.2.le⟩
  field_simp [hs0]
  unfold biasVarianceScale at hs2
  nlinarith

/-- The absolute first moment of a nonhomogeneous tensor monomial is the product of its
coordinate scales. -/
theorem pmfExpectation_abs_heterogeneousBiasedMonomial
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset (Fin n)) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (fun x ↦ |heterogeneousBiasedMonomial p S x|) =
      ∏ i ∈ S, biasSigma (p i) := by
  classical
  let law : Fin n → PMF Sign := fun i ↦
    biasedSignPMF (p i) ⟨(hp i).1.le, (hp i).2.le⟩
  change pmfExpectation (independentProductPMF law)
      (fun x ↦ |∏ i ∈ S, biasedStandardizedSign (p i) (x i)|) = _
  have hfun :
      (fun x : {−1,1}^[n] ↦ |∏ i ∈ S, biasedStandardizedSign (p i) (x i)|) =
        fun x ↦ ∏ i, if i ∈ S then |biasedStandardizedSign (p i) (x i)| else 1 := by
    funext x
    rw [abs_prod]
    simp
  rw [hfun]
  have hfactor := pmfExpectation_independentProductPMF_prod law
    (fun i x ↦ if i ∈ S then |biasedStandardizedSign (p i) x| else 1)
  rw [hfactor]
  have hcoordinate (i : Fin n) :
      pmfExpectation (law i)
          (fun x ↦ if i ∈ S then |biasedStandardizedSign (p i) x| else 1) =
        if i ∈ S then biasSigma (p i) else 1 := by
    dsimp only [law]
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      exact pmfExpectation_abs_biasedStandardizedSign (p i) (hp i)
    · simp [hi, pmfExpectation_const_one]
  simp_rw [hcoordinate]
  rw [Finset.prod_ite_mem]
  simp

/-- Exercise 8.25(c): every nonhomogeneous biased coefficient is bounded by the product of
the coordinate scales times the sup norm of the function. -/
theorem abs_heterogeneousBiasedFourierCoeff_le
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    |heterogeneousBiasedFourierCoeff p hp f S| ≤
      (∏ i ∈ S, biasSigma (p i)) * ‖f‖ := by
  classical
  let law := heterogeneousBiasedSignPMF p hp
  let phi := heterogeneousBiasedMonomial p S
  have htriangle :
      |pmfExpectation law (fun x ↦ f x * phi x)| ≤
        pmfExpectation law (fun x ↦ |f x * phi x|) := by
    unfold pmfExpectation
    calc
      |∑ x, (law x).toReal * (f x * phi x)| ≤
          ∑ x, |(law x).toReal * (f x * phi x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, (law x).toReal * |f x * phi x| := by
        apply Finset.sum_congr rfl
        intro x _
        simp [abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg)]
  have hpoint (x : {−1,1}^[n]) :
      |f x * phi x| ≤ ‖f‖ * |phi x| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa [Real.norm_eq_abs] using norm_le_pi_norm f x
  have hmean := pmfExpectation_mono law hpoint
  calc
    |heterogeneousBiasedFourierCoeff p hp f S| =
        |pmfExpectation law (fun x ↦ f x * phi x)| := rfl
    _ ≤ pmfExpectation law (fun x ↦ |f x * phi x|) := htriangle
    _ ≤ pmfExpectation law (fun x ↦ ‖f‖ * |phi x|) := hmean
    _ = ‖f‖ * pmfExpectation law (fun x ↦ |phi x|) :=
      pmfExpectation_const_mul law ‖f‖ _
    _ = ‖f‖ * (∏ i ∈ S, biasSigma (p i)) := by
      rw [pmfExpectation_abs_heterogeneousBiasedMonomial p hp S]
    _ = (∏ i ∈ S, biasSigma (p i)) * ‖f‖ := mul_comm _ _

/-- Expectation of an ordinary Walsh monomial under a nonhomogeneous biased law. -/
theorem pmfExpectation_heterogeneousBiasedSignPMF_monomial
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset (Fin n)) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp) (monomial S) =
      ∏ i ∈ S, biasMean (p i) := by
  have h := pmfExpectation_monomial_mul_heterogeneousBiasedMonomial p hp S ∅
  simpa [heterogeneousBiasedMonomial] using h

/-- The mean of a coordinate derivative under the nonhomogeneous law is the corresponding
multilinear partial derivative evaluated at the coordinate means. -/
theorem pmfExpectation_heterogeneousBiasedSignPMF_discreteDerivative
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp) (discreteDerivative i f) =
      cubePartialDerivativeAt f {i} (fun j ↦ biasMean (p j)) := by
  classical
  have hfun : discreteDerivative i f = fun x ↦
      ∑ S, if i ∈ S then fourierCoeff f S * monomial (S.erase i) x else 0 := by
    funext x
    rw [discreteDerivative_eq_fourier_sum, Finset.sum_filter]
  rw [hfun, pmfExpectation_sum]
  unfold cubePartialDerivativeAt
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    rw [pmfExpectation_const_mul,
      pmfExpectation_heterogeneousBiasedSignPMF_monomial p hp]
    rw [if_pos (by simpa using hi)]
    rw [Finset.erase_eq]
  · simp only [hi, if_false]
    rw [pmfExpectation_const]
    simp [hi]

/-- Exercise 8.24: nonhomogeneous coordinate influence is the mean conditional variance using
the `i`th marginal while all coordinates follow their prescribed independent laws. -/
noncomputable def heterogeneousBiasedInfluence
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) : ℝ :=
  pmfExpectation (heterogeneousBiasedSignPMF p hp)
    (coordinateConditionalVariance
      (biasedSignPMF (p i) ⟨(hp i).1.le, (hp i).2.le⟩) f i)

/-- Probability that deterministic flipping changes a Boolean function under the
nonhomogeneous product law. -/
noncomputable def heterogeneousBiasedFlipProbability
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) : ℝ :=
  pmfExpectation (heterogeneousBiasedSignPMF p hp) fun x ↦
    if f x ≠ f (flipCoordinate x i) then 1 else 0

/-- Exercise 8.24, nonhomogeneous Proposition 8.45: the `i`th influence is `sigma_i^2`
times deterministic-flip probability. -/
theorem heterogeneousBiasedInfluence_eq_sigma_sq_mul_flipProbability
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (i : Fin n) :
    heterogeneousBiasedInfluence p hp f.toReal i =
      biasSigma (p i) ^ 2 * heterogeneousBiasedFlipProbability p hp f i := by
  unfold heterogeneousBiasedInfluence heterogeneousBiasedFlipProbability
  rw [show coordinateConditionalVariance
      (biasedSignPMF (p i) ⟨(hp i).1.le, (hp i).2.le⟩) f.toReal i =
      fun x ↦ biasSigma (p i) ^ 2 *
        (if f x ≠ f (flipCoordinate x i) then (1 : ℝ) else 0) by
    funext x
    exact coordinateConditionalVariance_biasedSignPMF_toReal
      (p i) (hp i) f i x]
  exact pmfExpectation_const_mul _ _ _

/-- Under monotonicity, deterministic pivotality is exactly the canonical discrete derivative. -/
theorem pivotalIndicator_eq_discreteDerivative_of_monotone
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) (x : {−1,1}^[n]) :
    (if f x ≠ f (flipCoordinate x i) then (1 : ℝ) else 0) =
      discreteDerivative i f.toReal x := by
  rw [← sq_discreteDerivative_toReal_eq_self_of_monotone f hf i x,
    sq_discreteDerivative_toReal_eq_pivotalIndicator]
  simp [pivotalIndicator, IsPivotal]

/-- Exercise 8.24, monotone case: nonhomogeneous influence is `sigma_i` times the
nonhomogeneous singleton Fourier coefficient. -/
theorem heterogeneousBiasedInfluence_eq_sigma_mul_singletonCoeff_of_monotone
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) :
    heterogeneousBiasedInfluence p hp f.toReal i =
      biasSigma (p i) * heterogeneousBiasedFourierCoeff p hp f.toReal {i} := by
  rw [heterogeneousBiasedInfluence_eq_sigma_sq_mul_flipProbability p hp f i]
  have hflip : heterogeneousBiasedFlipProbability p hp f i =
      pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (discreteDerivative i f.toReal) := by
    unfold heterogeneousBiasedFlipProbability
    apply congrArg (pmfExpectation _)
    funext x
    exact pivotalIndicator_eq_discreteDerivative_of_monotone f hf i x
  rw [hflip,
    pmfExpectation_heterogeneousBiasedSignPMF_discreteDerivative p hp,
    heterogeneousBiasedFourierCoeff_eq_prod_sigma_mul_partialDerivative]
  simp
  ring

/-- Total nonhomogeneous biased influence. -/
noncomputable def heterogeneousBiasedTotalInfluence
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) : ℝ :=
  ∑ i, heterogeneousBiasedInfluence p hp f i

/-! ## Exercise 8.26: pivotal probabilities and narrow formulas -/

/-- The real mass of a sign under `pi_p`. -/
def biasedSignMass (p : ℝ) (b : Sign) : ℝ :=
  if b = 1 then 1 - p else p

theorem biasedSignMass_pos (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : Sign) :
    0 < biasedSignMass p b := by
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp [biasedSignMass, sub_pos.mpr hp.2]
  · simp [biasedSignMass, hp.1]

/-- Indicator of a prescribed sign, written as an affine sign polynomial. -/
theorem sign_eq_indicator_formula (b x : Sign) :
    (if x = b then (1 : ℝ) else 0) =
      (1 + signValue b * signValue x) / 2 := by
  rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or x with rfl | rfl <;> norm_num

/-- Multiplying a derivative monomial by its removed coordinate restores the original
monomial. -/
private theorem monomial_erase_mul_coordinate
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (x : {−1,1}^[n]) :
    monomial (S.erase i) x * signValue (x i) = monomial S x := by
  rw [monomial, monomial, ← Finset.mul_prod_erase _ _ hi]
  ring

/-- A derivative is independent of its differentiated coordinate, quantitatively: multiplying
by that coordinate only multiplies its nonhomogeneous mean by `mu_i`. -/
theorem pmfExpectation_heterogeneousBiasedSignPMF_discreteDerivative_mul_sign
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (fun x ↦ discreteDerivative i f x * signValue (x i)) =
      biasMean (p i) *
        pmfExpectation (heterogeneousBiasedSignPMF p hp) (discreteDerivative i f) := by
  classical
  have hfun : (fun x ↦ discreteDerivative i f x * signValue (x i)) = fun x ↦
      ∑ S, if i ∈ S then fourierCoeff f S * monomial S x else 0 := by
    funext x
    rw [discreteDerivative_eq_fourier_sum, Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hi : i ∈ S
    · simp only [hi, if_true]
      calc
        fourierCoeff f S * monomial (S.erase i) x * signValue (x i) =
            fourierCoeff f S *
              (monomial (S.erase i) x * signValue (x i)) := by ring
        _ = fourierCoeff f S * monomial S x := by
          rw [monomial_erase_mul_coordinate S i hi]
    · simp [hi]
  rw [hfun, pmfExpectation_sum]
  rw [pmfExpectation_heterogeneousBiasedSignPMF_discreteDerivative p hp]
  unfold cubePartialDerivativeAt
  rw [Finset.mul_sum]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hi : i ∈ S
  · simp only [hi, if_true]
    rw [pmfExpectation_const_mul,
      pmfExpectation_heterogeneousBiasedSignPMF_monomial p hp]
    rw [if_pos (by simpa using hi)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton i
      (fun j ↦ biasMean (p j)) (fun hnot ↦ (hnot hi).elim)]
    ring
  · simp [hi, pmfExpectation_const]

/-- Prescribing the differentiated coordinate is independent of the derivative under every
nonhomogeneous biased product law. -/
theorem pmfExpectation_discreteDerivative_mul_coordinateIndicator
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) (b : Sign) :
    pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (fun x ↦ discreteDerivative i f x *
          (if x i = b then (1 : ℝ) else 0)) =
      biasedSignMass (p i) b *
        pmfExpectation (heterogeneousBiasedSignPMF p hp) (discreteDerivative i f) := by
  rw [show (fun x ↦ discreteDerivative i f x *
        (if x i = b then (1 : ℝ) else 0)) =
      fun x ↦ (1 / 2 : ℝ) * discreteDerivative i f x +
        (signValue b / 2) * (discreteDerivative i f x * signValue (x i)) by
    funext x
    rw [sign_eq_indicator_formula]
    ring]
  rw [pmfExpectation_add, pmfExpectation_const_mul, pmfExpectation_const_mul,
    pmfExpectation_heterogeneousBiasedSignPMF_discreteDerivative_mul_sign p hp]
  rcases Int.units_eq_one_or b with rfl | rfl <;> simp [biasedSignMass, biasMean] <;> ring

/-- Coordinate `i` is output-`b`-pivotal when flipping it changes the value and the current
output is `b` (the convention of Exercise 2.10 and the printed Exercise 8.26). -/
def IsOutputPivotal (f : BooleanFunction n) (b : Sign)
    (i : Fin n) (x : {−1,1}^[n]) : Prop :=
  f x = b ∧ IsPivotal f i x

noncomputable instance decidableIsOutputPivotal
    (f : BooleanFunction n) (b : Sign) (i : Fin n) (x : {−1,1}^[n]) :
    Decidable (IsOutputPivotal f b i x) := by
  classical infer_instance

/-- For a monotone Boolean function, the output at a pivotal point equals the current
coordinate. -/
theorem monotone_output_eq_coordinate_of_isPivotal
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) (x : {−1,1}^[n])
    (hpiv : IsPivotal f i x) :
    f x = x i := by
  let xp := setCoordinate x i 1
  let xm := setCoordinate x i (-1)
  have hle : f xm ≤ f xp := by
    apply hf
    intro j
    by_cases hji : j = i
    · subst j
      simp only [xp, xm, setCoordinate_apply_self]
      exact neg_one_le_sign 1
    · simp [xp, xm, setCoordinate_apply_of_ne x hji]
  have hne : f xp ≠ f xm := by
    simpa [xp, xm, ne_comm] using
      (isPivotal_iff_setCoordinate_ne f i x).mp hpiv
  rcases Int.units_eq_one_or (x i) with hxi | hxi
  · have hxp : xp = x := by
      simpa [xp, hxi] using setCoordinate_eq_self x i
    rw [hxi]
    rw [← hxp]
    rcases Int.units_eq_one_or (f xp) with hgood | hbad
    · exact hgood
    · exfalso
      have hm : f xm = -1 := sign_eq_neg_one_of_le_neg_one (f xm) (by simpa [hbad] using hle)
      exact hne (hbad.trans hm.symm)
  · have hxm : xm = x := by
      simpa [xm, hxi] using setCoordinate_eq_self x i
    rw [hxi]
    rw [← hxm]
    rcases Int.units_eq_one_or (f xm) with hbad | hgood
    · exfalso
      have hp : f xp = 1 := sign_eq_one_of_one_le (f xp) (by simpa [hbad] using hle)
      exact hne (hp.trans hbad.symm)
    · exact hgood

/-- Under monotonicity, output-`b`-pivotality is coordinate-`b`-pivotality. -/
theorem isOutputPivotal_iff_coordinate_eq_of_monotone
    (f : BooleanFunction n) (hf : Monotone f) (b : Sign)
    (i : Fin n) (x : {−1,1}^[n]) :
    IsOutputPivotal f b i x ↔ x i = b ∧ IsPivotal f i x := by
  constructor
  · rintro ⟨hfb, hpiv⟩
    exact ⟨(monotone_output_eq_coordinate_of_isPivotal f hf i x hpiv).symm.trans hfb,
      hpiv⟩
  · rintro ⟨hxb, hpiv⟩
    exact ⟨(monotone_output_eq_coordinate_of_isPivotal f hf i x hpiv).trans hxb, hpiv⟩

/-- Output-`b`-pivotal probability under a nonhomogeneous biased product law. -/
noncomputable def heterogeneousOutputPivotalProbability
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (b : Sign) (i : Fin n) : ℝ :=
  pmfExpectation (heterogeneousBiasedSignPMF p hp) fun x ↦
    if IsOutputPivotal f b i x then 1 else 0

/-- The pivotal probability is a coordinate mass times the derivative mean for monotone
functions. -/
theorem heterogeneousOutputPivotalProbability_eq_mass_mul_derivativeMean_of_monotone
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (b : Sign) (i : Fin n) :
    heterogeneousOutputPivotalProbability p hp f b i =
      biasedSignMass (p i) b *
        pmfExpectation (heterogeneousBiasedSignPMF p hp)
          (discreteDerivative i f.toReal) := by
  unfold heterogeneousOutputPivotalProbability
  rw [show (fun x ↦ if IsOutputPivotal f b i x then (1 : ℝ) else 0) =
      fun x ↦ discreteDerivative i f.toReal x *
        (if x i = b then (1 : ℝ) else 0) by
    funext x
    by_cases hpiv : IsPivotal f i x
    · have houtput := monotone_output_eq_coordinate_of_isPivotal f hf i x hpiv
      have hpiv' : f x ≠ f (flipCoordinate x i) := hpiv
      have hderiv : discreteDerivative i f.toReal x = 1 := by
        rw [← pivotalIndicator_eq_discreteDerivative_of_monotone f hf i x]
        simp [hpiv']
      by_cases hxb : x i = b
      · have hfb : f x = b := houtput.trans hxb
        simp [IsOutputPivotal, hpiv, hxb, hfb, hderiv]
      · have hfb : f x ≠ b := by simpa [houtput] using hxb
        simp [IsOutputPivotal, hpiv, hxb, hfb, hderiv]
    · have hpiv' : f x = f (flipCoordinate x i) := not_ne_iff.mp hpiv
      have hderiv : discreteDerivative i f.toReal x = 0 := by
        rw [← pivotalIndicator_eq_discreteDerivative_of_monotone f hf i x]
        simp [hpiv']
      simp [IsOutputPivotal, hpiv, hderiv]]
  exact pmfExpectation_discreteDerivative_mul_coordinateIndicator p hp f.toReal i b

/-- Corrected Exercise 8.26(a), monotone case. With Definition 8.22's normalization the
printed equation requires a factor `sigma_i^2`: `sigma_i^2 Pr[b-pivotal] = pi_i(b) Inf_i`. -/
theorem sigma_sq_mul_heterogeneousOutputPivotalProbability_eq_mass_mul_influence_of_monotone
    (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (b : Sign) (i : Fin n) :
    biasSigma (p i) ^ 2 * heterogeneousOutputPivotalProbability p hp f b i =
      biasedSignMass (p i) b * heterogeneousBiasedInfluence p hp f.toReal i := by
  rw [heterogeneousOutputPivotalProbability_eq_mass_mul_derivativeMean_of_monotone
      p hp f hf b i,
    heterogeneousBiasedInfluence_eq_sigma_sq_mul_flipProbability p hp f i]
  have hflip : heterogeneousBiasedFlipProbability p hp f i =
      pmfExpectation (heterogeneousBiasedSignPMF p hp)
        (discreteDerivative i f.toReal) := by
    unfold heterogeneousBiasedFlipProbability
    apply congrArg (pmfExpectation _)
    funext x
    exact pivotalIndicator_eq_discreteDerivative_of_monotone f hf i x
  rw [hflip]
  ring

/-- Homogeneous output-pivotal probability, using the canonical product PMF. -/
noncomputable def biasedOutputPivotalProbability
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (b : Sign) (i : Fin n) : ℝ :=
  productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) fun x ↦
    if IsOutputPivotal f b i x then 1 else 0

/-- The nonhomogeneous pivotal probability specializes to the canonical homogeneous one. -/
theorem heterogeneousOutputPivotalProbability_const
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (b : Sign) (i : Fin n) :
    heterogeneousOutputPivotalProbability (fun _ ↦ p) (fun _ ↦ hp) f b i =
      biasedOutputPivotalProbability p hp f b i := by
  rfl

/-- The nonhomogeneous influence specializes to the canonical homogeneous product influence. -/
theorem heterogeneousBiasedInfluence_const
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    heterogeneousBiasedInfluence (fun _ ↦ p) (fun _ ↦ hp) f i =
      productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f i := by
  let B := biasedSiteFourierBasis p hp
  rw [B.productInfluence_eq_expect_coordinateConditionalVariance]
  rfl

/-- Corrected Exercise 8.26(a) for the homogeneous monotone cube. -/
theorem sigma_sq_mul_biasedOutputPivotalProbability_eq_mass_mul_influence_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (b : Sign) (i : Fin n) :
    biasSigma p ^ 2 * biasedOutputPivotalProbability p hp f b i =
      biasedSignMass p b *
        productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i := by
  simpa [heterogeneousOutputPivotalProbability_const,
    heterogeneousBiasedInfluence_const] using
    sigma_sq_mul_heterogeneousOutputPivotalProbability_eq_mass_mul_influence_of_monotone
      (fun _ : Fin n ↦ p) (fun _ ↦ hp) f hf b i

/-- For monotone functions, the `-1`-pivotal form of the corrected identity is
`Inf_i = 4(1-p) Pr[-1-pivotal]`. -/
theorem productInfluence_eq_four_mul_complement_mul_negOnePivotalProbability_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) :
    productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      4 * (1 - p) * biasedOutputPivotalProbability p hp f (-1) i := by
  have h := sigma_sq_mul_biasedOutputPivotalProbability_eq_mass_mul_influence_of_monotone
    p hp f hf (-1) i
  norm_num [biasedSignMass] at h
  have hp0 : p ≠ 0 := ne_of_gt hp.1
  rw [biasSigma_sq p ⟨hp.1.le, hp.2.le⟩] at h
  unfold biasVarianceScale at h
  apply (mul_left_cancel₀ hp0)
  calc
    p * productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
        4 * p * (1 - p) * biasedOutputPivotalProbability p hp f (-1) i := h.symm
    _ = p * (4 * (1 - p) * biasedOutputPivotalProbability p hp f (-1) i) := by ring

/-- For monotone functions, the `+1`-pivotal form is
`Inf_i = 4p Pr[+1-pivotal]`. -/
theorem productInfluence_eq_four_mul_bias_mul_onePivotalProbability_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (i : Fin n) :
    productInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
      4 * p * biasedOutputPivotalProbability p hp f 1 i := by
  have h := sigma_sq_mul_biasedOutputPivotalProbability_eq_mass_mul_influence_of_monotone
    p hp f hf 1 i
  norm_num [biasedSignMass] at h
  have hq0 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp.2)
  rw [biasSigma_sq p ⟨hp.1.le, hp.2.le⟩] at h
  unfold biasVarianceScale at h
  apply (mul_left_cancel₀ hq0)
  calc
    (1 - p) * productInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal i =
        4 * p * (1 - p) * biasedOutputPivotalProbability p hp f 1 i := h.symm
    _ = (1 - p) * (4 * p * biasedOutputPivotalProbability p hp f 1 i) := by ring

/-- Dictator counterexample: at bias `p=1/4`, output-`-1` pivotal probability is `1/4`. -/
theorem biasedOutputPivotalProbability_dictator_one_quarter :
    biasedOutputPivotalProbability (1 / 4)
      (by constructor <;> norm_num) (dictator (0 : Fin 1)) (-1) 0 = 1 / 4 := by
  rw [← heterogeneousOutputPivotalProbability_const]
  rw [heterogeneousOutputPivotalProbability_eq_mass_mul_derivativeMean_of_monotone
    (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) (fun _ ↦ by constructor <;> norm_num)
    (dictator 0) (dictator_monotone 0) (-1) 0]
  norm_num [biasedSignMass]
  rw [show discreteDerivative (0 : Fin 1) (dictator 0).toReal = fun _ ↦ (1 : ℝ) by
    funext x
    simp [discreteDerivative_apply, dictator, BooleanFunction.toReal]]
  rw [pmfExpectation_const]

/-- Dictator influence at bias `p=1/4` is `3/4`. -/
theorem productInfluence_dictator_one_quarter :
    productInfluence
      (biasedSignPMF (1 / 4) (by constructor <;> norm_num))
      (dictator (0 : Fin 1)).toReal 0 = 3 / 4 := by
  rw [productInfluence_biased_eq_sigma_sq_mul_flipProbability
    (1 / 4) (by constructor <;> norm_num) (dictator 0) 0]
  have hflip : biasedFlipProbability (1 / 4) (by constructor <;> norm_num)
      (dictator (0 : Fin 1)) 0 = 1 := by
    unfold biasedFlipProbability productMean
    rw [show (fun x : {−1,1}^[1] ↦
        if dictator 0 x ≠ dictator 0 (flipCoordinate x 0) then (1 : ℝ) else 0) =
      fun _ ↦ (1 : ℝ) by
      funext x
      simp [dictator, flipCoordinate, setCoordinate]]
    rw [pmfExpectation_const]
  rw [hflip, mul_one, biasSigma_sq (1 / 4) (by constructor <;> norm_num)]
  norm_num [biasVarianceScale]

/-- Explicit counterexample to the printed Exercise 8.26(a) equality. -/
theorem printed_outputPivotal_probability_formula_false :
    biasedOutputPivotalProbability (1 / 4)
        (by constructor <;> norm_num) (dictator (0 : Fin 1)) (-1) 0 ≠
      biasedSignMass (1 / 4) (-1) *
        productInfluence
          (biasedSignPMF (1 / 4) (by constructor <;> norm_num))
          (dictator (0 : Fin 1)).toReal 0 := by
  rw [biasedOutputPivotalProbability_dictator_one_quarter,
    productInfluence_dictator_one_quarter]
  norm_num [biasedSignMass]

/-- The number of output-`b`-pivotal coordinates at an input. -/
noncomputable def outputPivotalCount
    (f : BooleanFunction n) (b : Sign) (x : {−1,1}^[n]) : ℕ :=
  (Finset.univ.filter fun i ↦ IsOutputPivotal f b i x).card

theorem outputPivotalCount_cast
    (f : BooleanFunction n) (b : Sign) (x : {−1,1}^[n]) :
    (outputPivotalCount f b x : ℝ) =
      ∑ i, if IsOutputPivotal f b i x then 1 else 0 := by
  classical
  unfold outputPivotalCount
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Summing output-pivotal probabilities is the expected output-pivotal count. -/
theorem sum_biasedOutputPivotalProbability
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (b : Sign) :
    ∑ i, biasedOutputPivotalProbability p hp f b i =
      productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
        (fun x ↦ (outputPivotalCount f b x : ℝ)) := by
  unfold biasedOutputPivotalProbability productMean
  rw [← pmfExpectation_sum]
  apply congrArg (pmfExpectation _)
  funext x
  exact (outputPivotalCount_cast f b x).symm

/-- A uniform pointwise bound on output-`-1`-pivotal coordinates yields the biased DNF-side
influence bound. -/
theorem productTotalInfluence_le_four_mul_complement_mul_of_negOnePivotalCount_le
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hcount : ∀ x, outputPivotalCount f (-1) x ≤ w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤
      4 * (1 - p) * w := by
  unfold productTotalInfluence
  simp_rw [productInfluence_eq_four_mul_complement_mul_negOnePivotalProbability_of_monotone
    p hp f hf]
  rw [← Finset.mul_sum, sum_biasedOutputPivotalProbability]
  have hmean := pmfExpectation_mono
    (productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n)
    (fun x ↦ show (outputPivotalCount f (-1) x : ℝ) ≤ (w : ℝ) by
      exact_mod_cast hcount x)
  rw [pmfExpectation_const] at hmean
  exact mul_le_mul_of_nonneg_left hmean
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hp.2.le))

/-- Exercise 8.26(b), corrected monotone DNF form. The monotonicity hypothesis is necessary
for formulas allowing negated literals. -/
theorem productTotalInfluence_le_four_mul_complement_mul_of_hasDNFWidthLE_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hwidth : HasDNFWidthLE f w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤
      4 * (1 - p) * w := by
  obtain ⟨phi, hphiWidth, rfl⟩ := hwidth
  apply productTotalInfluence_le_four_mul_complement_mul_of_negOnePivotalCount_le
    p hp phi.toBooleanFunction hf w
  intro x
  change (Finset.univ.filter fun i ↦
      IsNegOnePivotal phi.toBooleanFunction i x).card ≤ w
  exact (card_negOnePivotal_le_width phi x).trans hphiWidth

/-- The DNF-side bound is in particular at most `4w`. -/
theorem productTotalInfluence_le_four_mul_of_hasDNFWidthLE_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hwidth : HasDNFWidthLE f w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤ 4 * w := by
  exact (productTotalInfluence_le_four_mul_complement_mul_of_hasDNFWidthLE_of_monotone
    p hp f hf w hwidth).trans (by
      have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      nlinarith [hp.1])

/-- Negating every sign commutes with deterministic coordinate flipping. -/
theorem flipCoordinate_negateSignCube
    (x : {−1,1}^[n]) (i : Fin n) :
    flipCoordinate (fun j ↦ -x j) i = fun j ↦ -(flipCoordinate x i j) := by
  funext j
  by_cases hji : j = i
  · subst j
    rcases Int.units_eq_one_or (x i) with hxi | hxi <;>
      simp [flipCoordinate, setCoordinate, hxi]
  · simp [flipCoordinate, setCoordinate, hji]

/-- Output-`+1` pivotality for a function is output-`-1` pivotality for its Boolean dual at
the sign-negated input. -/
theorem isNegOnePivotal_booleanDual_negate_iff
    (f : BooleanFunction n) (i : Fin n) (x : {−1,1}^[n]) :
    IsNegOnePivotal (CNFFormula.booleanDual f) i (fun j ↦ -x j) ↔
      IsOutputPivotal f 1 i x := by
  have hbase : CNFFormula.booleanDual f (fun j ↦ -x j) = -f x := by
    simp [CNFFormula.booleanDual]
  have hflip : CNFFormula.booleanDual f
      (flipCoordinate (fun j ↦ -x j) i) = -f (flipCoordinate x i) := by
    rw [flipCoordinate_negateSignCube]
    simp [CNFFormula.booleanDual]
  rw [IsNegOnePivotal, IsOutputPivotal, IsPivotal, IsPivotal, hbase, hflip]
  rcases Int.units_eq_one_or (f x) with hfx | hfx <;>
    rcases Int.units_eq_one_or (f (flipCoordinate x i)) with hff | hff <;>
      simp [hfx, hff]

/-- A width-`w` CNF has at most `w` output-`+1`-pivotal coordinates at every input. -/
theorem outputPivotalCount_one_le_of_hasCNFWidthLE
    (f : BooleanFunction n) (w : ℕ) (hwidth : HasCNFWidthLE f w) (x : {−1,1}^[n]) :
    outputPivotalCount f 1 x ≤ w := by
  classical
  obtain ⟨psi, hpsiWidth, rfl⟩ := hwidth
  let phi := CNFFormula.switchAndOr psi
  have hphiWidth : phi.width ≤ w := by
    simpa [phi, CNFFormula.switchAndOr, CNFFormula.width] using hpsiWidth
  have hcard := card_negOnePivotal_le_width phi (fun j ↦ -x j)
  have hsets :
      (Finset.univ.filter fun i ↦
          IsNegOnePivotal phi.toBooleanFunction i (fun j ↦ -x j)) =
        Finset.univ.filter fun i ↦ IsOutputPivotal psi.toBooleanFunction 1 i x := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show phi.toBooleanFunction =
        CNFFormula.booleanDual psi.toBooleanFunction by
      exact CNFFormula.switchAndOr_toBooleanFunction psi]
    exact isNegOnePivotal_booleanDual_negate_iff psi.toBooleanFunction i x
  unfold outputPivotalCount
  rw [← hsets]
  exact hcard.trans hphiWidth

/-- A uniform pointwise bound on output-`+1`-pivotal coordinates yields the biased CNF-side
influence bound. -/
theorem productTotalInfluence_le_four_mul_bias_mul_of_onePivotalCount_le
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hcount : ∀ x, outputPivotalCount f 1 x ≤ w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤
      4 * p * w := by
  unfold productTotalInfluence
  simp_rw [productInfluence_eq_four_mul_bias_mul_onePivotalProbability_of_monotone
    p hp f hf]
  rw [← Finset.mul_sum, sum_biasedOutputPivotalProbability]
  have hmean := pmfExpectation_mono
    (productProbabilityPMF (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) n)
    (fun x ↦ show (outputPivotalCount f 1 x : ℝ) ≤ (w : ℝ) by
      exact_mod_cast hcount x)
  rw [pmfExpectation_const] at hmean
  exact mul_le_mul_of_nonneg_left hmean (mul_nonneg (by norm_num) hp.1.le)

/-- Exercise 8.26(b), corrected monotone CNF form. -/
theorem productTotalInfluence_le_four_mul_bias_mul_of_hasCNFWidthLE_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hwidth : HasCNFWidthLE f w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤
      4 * p * w :=
  productTotalInfluence_le_four_mul_bias_mul_of_onePivotalCount_le p hp f hf w
    (outputPivotalCount_one_le_of_hasCNFWidthLE f w hwidth)

/-- The CNF-side bound is in particular at most `4w`. -/
theorem productTotalInfluence_le_four_mul_of_hasCNFWidthLE_of_monotone
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : BooleanFunction n) (hf : Monotone f) (w : ℕ)
    (hwidth : HasCNFWidthLE f w) :
    productTotalInfluence (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal ≤ 4 * w := by
  exact (productTotalInfluence_le_four_mul_bias_mul_of_hasCNFWidthLE_of_monotone
    p hp f hf w hwidth).trans (by
      have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
      nlinarith [hp.2])

/-! ## Exercise 8.29: universal weak-threshold inequalities -/

/-- The variance of a sign-valued random variable is `1 - mean^2`. -/
theorem productVariance_toReal_eq_one_sub_sq_mean
    {Omega : Type*} [Fintype Omega] (law : PMF Omega) (f : Omega → Sign) :
    pmfExpectation law
        (fun x ↦ (signValue (f x) - pmfExpectation law (fun y ↦ signValue (f y))) ^ 2) =
      1 - pmfExpectation law (fun y ↦ signValue (f y)) ^ 2 := by
  let m := pmfExpectation law (fun y ↦ signValue (f y))
  have hsquare : (fun x ↦ signValue (f x) ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext x
    rcases Int.units_eq_one_or (f x) with hx | hx <;> simp [hx]
  rw [show (fun x ↦ (signValue (f x) - m) ^ 2) =
      (fun x ↦ signValue (f x) ^ 2) +
        (-2 * m) • (fun x ↦ signValue (f x)) + fun _ ↦ m ^ 2 by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring]
  rw [pmfExpectation_add_fun, pmfExpectation_add_fun, hsquare,
    pmfExpectation_const, pmfExpectation_smul_fun, pmfExpectation_const]
  dsimp only [m]
  ring

/-- For a Boolean function, biased variance is four times `F(p)(1-F(p))`. -/
theorem productVariance_biased_toReal_eq_four_mul_probability_mul_complement
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (f : BooleanFunction n) :
    productVariance (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal =
      4 * biasedMinusProbabilityPolynomial f p *
        (1 - biasedMinusProbabilityPolynomial f p) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let fullLaw := productProbabilityPMF law n
  have hmean := productMean_toReal_eq_one_sub_two_mul_minusProbability fullLaw f
  rw [biasedMinusProbabilityPolynomial_eq p ⟨hp.1.le, hp.2.le⟩]
  unfold productVariance productMean biasedMinusProbability
  change pmfExpectation fullLaw
      (fun x ↦ (signValue (f x) - pmfExpectation fullLaw (fun y ↦ signValue (f y))) ^ 2) =
    4 * pmfExpectation fullLaw (fun x ↦ if f x = -1 then 1 else 0) *
      (1 - pmfExpectation fullLaw (fun x ↦ if f x = -1 then 1 else 0))
  rw [productVariance_toReal_eq_one_sub_sq_mean fullLaw f]
  change pmfExpectation fullLaw f.toReal =
      1 - 2 * pmfExpectation fullLaw (fun x ↦ if f x = -1 then 1 else 0) at hmean
  change pmfExpectation fullLaw (fun x ↦ signValue (f x)) =
      1 - 2 * pmfExpectation fullLaw (fun x ↦ if f x = -1 then 1 else 0) at hmean
  rw [hmean]
  ring

/-- Interior biased probabilities of a nonconstant monotone Boolean function lie strictly
between zero and one. -/
theorem biasedMinusProbabilityPolynomial_mem_Ioo
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    biasedMinusProbabilityPolynomial f p ∈ Set.Ioo (0 : ℝ) 1 := by
  have hend := biasedMinusProbabilityPolynomial_endpoints f hf hnonconstant
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
  constructor
  · rw [← hend.1]
    exact hstrict (by simp) ⟨hp.1.le, hp.2.le⟩ hp.1
  · rw [← hend.2]
    exact hstrict ⟨hp.1.le, hp.2.le⟩ (by simp) hp.2

/-- Exercise 8.29(a): Margulis--Russo plus Poincare gives the universal logistic
differential inequality. -/
theorem deriv_biasedMinusProbabilityPolynomial_ge_logistic
    (f : BooleanFunction n) (hf : Monotone f)
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (biasedMinusProbabilityPolynomial f) p ≥
      biasedMinusProbabilityPolynomial f p *
        (1 - biasedMinusProbabilityPolynomial f p) / (p * (1 - p)) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let total := productTotalInfluence law f.toReal
  let variance := productVariance law f.toReal
  have hderiv :=
    (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hp f hf).deriv
  have hpoincare : variance ≤ total :=
    productVariance_le_productTotalInfluence_biased p hp f.toReal
  have hvariance :=
    productVariance_biased_toReal_eq_four_mul_probability_mul_complement p hp f
  have hden : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hsigma : 0 < biasSigma p ^ 2 := sq_pos_of_pos (biasSigma_pos p hp)
  rw [hderiv]
  apply (div_le_div_iff₀ hden hsigma).2
  rw [biasSigma_sq p ⟨hp.1.le, hp.2.le⟩]
  change _ * biasVarianceScale p ≤ total * (p * (1 - p))
  unfold biasVarianceScale
  dsimp only [variance, law] at hpoincare
  rw [hvariance] at hpoincare
  nlinarith

/-- Exercise 8.29(b), first inequality: below the critical probability the derivative is at
least `F(p)/(2p)`. -/
theorem deriv_biasedMinusProbabilityPolynomial_ge_div_two_mul
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (p pc : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hpc : pc ∈ Set.Icc (0 : ℝ) 1) (hppc : p ≤ pc)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    deriv (biasedMinusProbabilityPolynomial f) p ≥
      biasedMinusProbabilityPolynomial f p / (2 * p) := by
  have hmono :=
    (strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant).monotoneOn
  have hFle : biasedMinusProbabilityPolynomial f p ≤ 1 / 2 := by
    rw [← hcritical]
    exact hmono ⟨hp.1.le, hp.2.le⟩ hpc hppc
  have hbase := deriv_biasedMinusProbabilityPolynomial_ge_logistic f hf p hp
  have hp0 : 0 < p := hp.1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hFnonneg : 0 ≤ biasedMinusProbabilityPolynomial f p :=
    (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hp).1.le
  apply le_trans ?_ hbase
  calc
    biasedMinusProbabilityPolynomial f p / (2 * p) =
        biasedMinusProbabilityPolynomial f p * (1 / (2 * p)) := by ring
    _ ≤ biasedMinusProbabilityPolynomial f p *
        ((1 - biasedMinusProbabilityPolynomial f p) / (p * (1 - p))) := by
      apply mul_le_mul_of_nonneg_left _ hFnonneg
      apply (div_le_div_iff₀ (mul_pos (by positivity) hp0) (mul_pos hp0 hq)).2
      nlinarith [hp.2.le]
    _ = biasedMinusProbabilityPolynomial f p *
        (1 - biasedMinusProbabilityPolynomial f p) / (p * (1 - p)) := by ring

/-- Exercise 8.29(b), logarithmic form. -/
theorem deriv_log_biasedMinusProbabilityPolynomial_ge
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (p pc : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hpc : pc ∈ Set.Icc (0 : ℝ) 1) (hppc : p ≤ pc)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    deriv (fun t ↦ Real.log (biasedMinusProbabilityPolynomial f t)) p ≥
      1 / (2 * p) := by
  have hFpos := (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hp).1
  have hFne : biasedMinusProbabilityPolynomial f p ≠ 0 := ne_of_gt hFpos
  have hdiff :=
    (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hp f hf)
  rw [(hdiff.log hFne).deriv]
  have hbase := deriv_biasedMinusProbabilityPolynomial_ge_div_two_mul
    f hf hnonconstant p pc hp hpc hppc hcritical
  rw [hdiff.deriv] at hbase
  apply (le_div_iff₀ hFpos).2
  calc
    1 / (2 * p) * biasedMinusProbabilityPolynomial f p =
        biasedMinusProbabilityPolynomial f p / (2 * p) := by ring
    _ ≤ productTotalInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2 := hbase

/-- The logarithmic quantity used to integrate Exercise 8.29(b). -/
noncomputable def weakThresholdLogRatio (f : BooleanFunction n) (p : ℝ) : ℝ :=
  Real.log (biasedMinusProbabilityPolynomial f p) - (1 / 2 : ℝ) * Real.log p

/-- Below the critical probability, `log F(p) - (1/2) log p` is monotone. -/
theorem weakThresholdLogRatio_monotoneOn
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    MonotoneOn (weakThresholdLogRatio f) (Set.Ioc (0 : ℝ) pc) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 pc)
  · apply ContinuousOn.sub
    · apply ContinuousOn.log
        (continuous_biasedMinusProbabilityPolynomial f).continuousOn
      intro p hp
      exact ne_of_gt (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p
        ⟨hp.1, hp.2.trans_lt hpc.2⟩).1
    · exact continuousOn_const.mul
        (Real.continuousOn_log.mono fun x hx ↦ (ne_of_gt hx.1))
  · intro p hp
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := by
      have hp' : p ∈ Set.Ioo (0 : ℝ) pc := by
        simpa [interior_Ioc] using hp
      exact ⟨hp'.1, hp'.2.trans hpc.2⟩
    have hFne : biasedMinusProbabilityPolynomial f p ≠ 0 :=
      ne_of_gt (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).1
    exact (((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
      p hpIoo f hf).log hFne).sub
        ((Real.hasDerivAt_log (ne_of_gt hpIoo.1)).const_mul (1 / 2))).differentiableAt
      |>.differentiableWithinAt
  · intro p hp
    have hp' : p ∈ Set.Ioo (0 : ℝ) pc := by
      simpa [interior_Ioc] using hp
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp'.1, hp'.2.trans hpc.2⟩
    have hFne : biasedMinusProbabilityPolynomial f p ≠ 0 :=
      ne_of_gt (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).1
    have hderiv : HasDerivAt (weakThresholdLogRatio f)
        ((productTotalInfluence
            (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal / biasSigma p ^ 2) /
            biasedMinusProbabilityPolynomial f p - (1 / 2) * p⁻¹) p := by
      exact (((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
        p hpIoo f hf).log hFne).sub
          ((Real.hasDerivAt_log (ne_of_gt hpIoo.1)).const_mul (1 / 2)))
    rw [hderiv.deriv]
    have hlog := deriv_log_biasedMinusProbabilityPolynomial_ge
      f hf hnonconstant p pc hpIoo ⟨hpc.1.le, hpc.2.le⟩ hp'.2.le hcritical
    rw [show deriv (fun t ↦ Real.log (biasedMinusProbabilityPolynomial f t)) p =
        (productTotalInfluence
          (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal / biasSigma p ^ 2) /
            biasedMinusProbabilityPolynomial f p by
      exact (((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
        p hpIoo f hf).log hFne).deriv)] at hlog
    have hp0 : p ≠ 0 := ne_of_gt hpIoo.1
    rw [show (1 / 2 : ℝ) * p⁻¹ = 1 / (2 * p) by field_simp [hp0]]
    linarith

/-- Exercise 8.29(c), logarithmic integrated inequality. -/
theorem log_biasedMinusProbabilityPolynomial_le_critical
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (p0 pc : ℝ) (hp0 : p0 ∈ Set.Ioc (0 : ℝ) pc)
    (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    Real.log (biasedMinusProbabilityPolynomial f p0) - (1 / 2 : ℝ) * Real.log p0 ≤
      Real.log (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log pc := by
  have hmono := weakThresholdLogRatio_monotoneOn f hf hnonconstant pc hpc hcritical
  have h := hmono hp0 (by exact ⟨hpc.1, le_rfl⟩) hp0.2
  simpa [weakThresholdLogRatio, hcritical] using h

/-- Exercise 8.29(c): for `0 ≤ p0 ≤ pc`, `F(p0) ≤ (1/2) sqrt(p0/pc)`. -/
theorem biasedMinusProbabilityPolynomial_le_half_mul_sqrt_div_critical
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (p0 pc : ℝ) (hp0 : p0 ∈ Set.Icc (0 : ℝ) pc)
    (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    biasedMinusProbabilityPolynomial f p0 ≤
      (1 / 2 : ℝ) * Real.sqrt (p0 / pc) := by
  by_cases hp0zero : p0 = 0
  · subst p0
    rw [(biasedMinusProbabilityPolynomial_endpoints f hf hnonconstant).1]
    norm_num
  · have hp0pos : 0 < p0 := lt_of_le_of_ne hp0.1 (Ne.symm hp0zero)
    have hlogRatio := log_biasedMinusProbabilityPolynomial_le_critical
      f hf hnonconstant p0 pc ⟨hp0pos, hp0.2⟩ hpc hcritical
    have hFpos := (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p0
      ⟨hp0pos, hp0.2.trans_lt hpc.2⟩).1
    have hlog : Real.log (biasedMinusProbabilityPolynomial f p0) ≤
        Real.log (1 / 2 : ℝ) +
          (Real.log p0 - Real.log pc) / 2 := by
      linarith
    calc
      biasedMinusProbabilityPolynomial f p0 =
          Real.exp (Real.log (biasedMinusProbabilityPolynomial f p0)) :=
        (Real.exp_log hFpos).symm
      _ ≤ Real.exp (Real.log (1 / 2 : ℝ) +
          (Real.log p0 - Real.log pc) / 2) := Real.exp_le_exp.mpr hlog
      _ = (1 / 2 : ℝ) * Real.sqrt (p0 / pc) := by
        have hratio : 0 < p0 / pc := div_pos hp0pos hpc.1
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
          ← Real.log_div hp0zero (ne_of_gt hpc.1),
          ← Real.log_sqrt hratio.le, Real.exp_log (Real.sqrt_pos.2 hratio)]

/-- Exercise 8.29(c), epsilon consequence. -/
theorem biasedMinusProbabilityPolynomial_le_epsilon_of_le_sq_mul_critical
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (epsilon p0 pc : ℝ) (hepsilon : 0 < epsilon)
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) pc)
    (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2)
    (hsmall : p0 ≤ (2 * epsilon) ^ 2 * pc) :
    biasedMinusProbabilityPolynomial f p0 ≤ epsilon := by
  have hbase := biasedMinusProbabilityPolynomial_le_half_mul_sqrt_div_critical
    f hf hnonconstant p0 pc hp0 hpc hcritical
  have hratio : p0 / pc ≤ (2 * epsilon) ^ 2 :=
    (div_le_iff₀ hpc.1).2 (by nlinarith)
  have hsqrt : Real.sqrt (p0 / pc) ≤ 2 * epsilon := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hratio⟩
  nlinarith

/-- Exercise 8.29(e): above the critical probability (and below `1/2`), the derivative of
`-log(1-F)` is at least `1/(2p)`. -/
theorem deriv_neg_log_one_sub_biasedMinusProbabilityPolynomial_ge
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc p : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hpcp : pc ≤ p)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    deriv (fun t ↦ -Real.log (1 - biasedMinusProbabilityPolynomial f t)) p ≥
      1 / (2 * p) := by
  let F := biasedMinusProbabilityPolynomial f
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
  have hFge : 1 / 2 ≤ F p := by
    rw [← hcritical]
    exact hstrict.monotoneOn ⟨hpc.1.le, hpc.2.le⟩
      ⟨hp.1.le, hp.2.le⟩ hpcp
  have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hp
  have hbase := deriv_biasedMinusProbabilityPolynomial_ge_logistic f hf p hp
  have hp0 : 0 < p := hp.1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have htailNonneg : 0 ≤ 1 - F p := sub_nonneg.mpr hFIoo.2.le
  have hderivLower : deriv F p ≥ (1 - F p) / (2 * p) := by
    apply le_trans ?_ hbase
    calc
      (1 - F p) / (2 * p) = (1 - F p) * (1 / (2 * p)) := by ring
      _ ≤ (1 - F p) * (F p / (p * (1 - p))) := by
        apply mul_le_mul_of_nonneg_left _ htailNonneg
        apply (div_le_div_iff₀ (mul_pos (by positivity) hp0) (mul_pos hp0 hq)).2
        nlinarith [hp.2.le]
      _ = F p * (1 - F p) / (p * (1 - p)) := by ring
  have hdiff := hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hp f hf
  have htailNe : 1 - F p ≠ 0 := ne_of_gt (sub_pos.mpr hFIoo.2)
  have hnegLog := (((hasDerivAt_const p 1).sub hdiff).log htailNe).neg
  change deriv (-fun t ↦ Real.log (1 - biasedMinusProbabilityPolynomial f t)) p ≥ _
  have hfun : (-fun t ↦ Real.log (1 - biasedMinusProbabilityPolynomial f t)) =
      (-fun t ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
        biasedMinusProbabilityPolynomial f) t)) := by rfl
  rw [hfun]
  rw [hnegLog.deriv]
  change -((0 - productTotalInfluence
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - F p)) ≥ 1 / (2 * p)
  rw [show -((0 - productTotalInfluence
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - F p)) =
      (productTotalInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
          (1 - F p) by ring]
  rw [hdiff.deriv] at hderivLower
  apply (le_div_iff₀ (sub_pos.mpr hFIoo.2)).2
  calc
    1 / (2 * p) * (1 - F p) = (1 - F p) / (2 * p) := by ring
    _ ≤ productTotalInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2 :=
      hderivLower

/-- Upper-side logarithmic ratio used in Exercise 8.29(e). -/
noncomputable def weakUpperThresholdLogRatio (f : BooleanFunction n) (p : ℝ) : ℝ :=
  -Real.log (1 - biasedMinusProbabilityPolynomial f p) - (1 / 2 : ℝ) * Real.log p

/-- The upper-side logarithmic ratio is monotone from `pc` to `1/2`. -/
theorem weakUpperThresholdLogRatio_monotoneOn
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    MonotoneOn (weakUpperThresholdLogRatio f) (Set.Icc pc (1 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc pc (1 / 2))
  · apply ContinuousOn.sub
    · apply ContinuousOn.neg
      apply ContinuousOn.log
        (continuous_const.sub
          (continuous_biasedMinusProbabilityPolynomial f)).continuousOn
      intro p hpSet
      have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := by
        exact ⟨hpc.1.trans_le hpSet.1, hpSet.2.trans_lt (by norm_num)⟩
      exact ne_of_gt (sub_pos.mpr
        (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).2)
    · exact continuousOn_const.mul
        (Real.continuousOn_log.mono fun p hpSet ↦
          ne_of_gt (hpc.1.trans_le hpSet.1))
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo pc (1 / 2) := by
      simpa [interior_Icc, hpc.2] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hpc.1.trans hpInterior.1, hpInterior.2.trans (by norm_num)⟩
    have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo
    unfold weakUpperThresholdLogRatio
    exact (((((hasDerivAt_const p 1).sub
      (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
        (ne_of_gt (sub_pos.mpr hFIoo.2))).neg).sub
          ((Real.hasDerivAt_log (ne_of_gt hpIoo.1)).const_mul (1 / 2))).differentiableAt
      |>.differentiableWithinAt
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo pc (1 / 2) := by
      simpa [interior_Icc, hpc.2] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hpc.1.trans hpInterior.1, hpInterior.2.trans (by norm_num)⟩
    have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo
    have hraw := (((((hasDerivAt_const p 1).sub
        (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
          (ne_of_gt (sub_pos.mpr hFIoo.2))).neg).sub
            ((Real.hasDerivAt_log (ne_of_gt hpIoo.1)).const_mul (1 / 2)))
    unfold weakUpperThresholdLogRatio
    have hfun : (fun q ↦ -Real.log (1 - biasedMinusProbabilityPolynomial f q) -
        (1 / 2 : ℝ) * Real.log q) =
      ((-fun q ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
          biasedMinusProbabilityPolynomial f) q)) -
        fun q ↦ (1 / 2 : ℝ) * Real.log q) := by rfl
    rw [hfun]
    rw [hraw.deriv]
    have hbase := deriv_neg_log_one_sub_biasedMinusProbabilityPolynomial_ge
      f hf hnonconstant pc p ⟨hpc.1, hpc.2.trans (by norm_num)⟩ hpIoo
      hpInterior.1.le hcritical
    have htailNe : 1 - biasedMinusProbabilityPolynomial f p ≠ 0 :=
      ne_of_gt (sub_pos.mpr hFIoo.2)
    have hnegLogBase := (((hasDerivAt_const p 1).sub
      (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
        htailNe).neg
    have hnegFun : (fun t ↦ -Real.log
        (1 - biasedMinusProbabilityPolynomial f t)) =
      (-fun t ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
        biasedMinusProbabilityPolynomial f) t)) := by rfl
    rw [hnegFun] at hbase
    rw [hnegLogBase.deriv] at hbase
    have hp0 : p ≠ 0 := ne_of_gt hpIoo.1
    rw [show (1 / 2 : ℝ) * p⁻¹ = 1 / (2 * p) by field_simp [hp0]]
    linarith

/-- Exercise 8.29(e): for `pc ≤ p ≤ 1/2`, the upper tail is bounded by
`(1/2) sqrt(pc/p)`. -/
theorem one_sub_biasedMinusProbabilityPolynomial_le_half_mul_sqrt_critical_div
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc p : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Icc pc (1 / 2))
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    1 - biasedMinusProbabilityPolynomial f p ≤
      (1 / 2 : ℝ) * Real.sqrt (pc / p) := by
  have hmono := weakUpperThresholdLogRatio_monotoneOn f hf hnonconstant pc hpc hcritical
  have hratio := hmono ⟨le_rfl, hpc.2.le⟩ hp hp.1
  have hpPos : 0 < p := hpc.1.trans_le hp.1
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hpPos, hp.2.trans_lt (by norm_num)⟩
  have htailPos := sub_pos.mpr
    (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).2
  have hlog : Real.log (1 - biasedMinusProbabilityPolynomial f p) ≤
      Real.log (1 / 2 : ℝ) + (Real.log pc - Real.log p) / 2 := by
    unfold weakUpperThresholdLogRatio at hratio
    rw [hcritical] at hratio
    linarith
  calc
    1 - biasedMinusProbabilityPolynomial f p =
        Real.exp (Real.log (1 - biasedMinusProbabilityPolynomial f p)) :=
      (Real.exp_log htailPos).symm
    _ ≤ Real.exp (Real.log (1 / 2 : ℝ) +
        (Real.log pc - Real.log p) / 2) := Real.exp_le_exp.mpr hlog
    _ = (1 / 2 : ℝ) * Real.sqrt (pc / p) := by
      have hdiv : 0 < pc / p := div_pos hpc.1 hpPos
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2),
        ← Real.log_div (ne_of_gt hpc.1) (ne_of_gt hpPos),
        ← Real.log_sqrt hdiv.le, Real.exp_log (Real.sqrt_pos.2 hdiv)]

/-- Exercise 8.29(e), explicit epsilon conclusion. -/
theorem one_sub_biasedMinusProbabilityPolynomial_le_epsilon
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (epsilon pc p : ℝ) (hepsilon : 0 < epsilon)
    (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : p ∈ Set.Icc pc (1 / 2))
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2)
    (hpLarge : (1 / (2 * epsilon)) ^ 2 * pc ≤ p) :
    1 - biasedMinusProbabilityPolynomial f p ≤ epsilon := by
  have hbase :=
    one_sub_biasedMinusProbabilityPolynomial_le_half_mul_sqrt_critical_div
      f hf hnonconstant pc p hpc hp hcritical
  have hpPos : 0 < p := hpc.1.trans_le hp.1
  have hratio : pc / p ≤ (2 * epsilon) ^ 2 := by
    apply (div_le_iff₀ hpPos).2
    have heps0 : epsilon ≠ 0 := ne_of_gt hepsilon
    have hscaled := hpLarge
    field_simp [heps0] at hscaled ⊢
    nlinarith
  have hsqrt : Real.sqrt (pc / p) ≤ 2 * epsilon := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hratio⟩
  nlinarith

/-- Exercise 8.29(e), remaining endpoint case `p=1/2`. -/
theorem one_sub_biasedMinusProbabilityPolynomial_one_half_le_sqrt_critical_div_two
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    1 - biasedMinusProbabilityPolynomial f (1 / 2) ≤ Real.sqrt (pc / 2) := by
  have h := one_sub_biasedMinusProbabilityPolynomial_le_half_mul_sqrt_critical_div
    f hf hnonconstant pc (1 / 2) hpc ⟨hpc.2.le, le_rfl⟩ hcritical
  calc
    1 - biasedMinusProbabilityPolynomial f (1 / 2) ≤
        (1 / 2 : ℝ) * Real.sqrt (pc / (1 / 2)) := h
    _ = Real.sqrt (pc / 2) := by
      have hpcNonneg : 0 ≤ pc := hpc.1.le
      rw [show pc / (1 / 2 : ℝ) = 4 * (pc / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
      ring

/-! ## Exercise 8.23: the Condorcet jury theorem -/

open MeasureTheory ProbabilityTheory

local instance thresholdSignMeasurableSpace : MeasurableSpace Sign := ⊤

local instance thresholdSignMeasurableSingletonClass :
    MeasurableSingletonClass Sign where
  measurableSet_singleton _ := by simp

/-- Average sign of a finite vote profile. -/
noncomputable def biasedSignAverage (n : ℕ) (x : {−1,1}^[n]) : ℝ :=
  (∑ i, signValue (x i)) / n

/-- The finite independent biased sign PMF has the corresponding product measure. -/
theorem productProbabilityPMF_biasedSign_toMeasure_eq_pi
    (n : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (productProbabilityPMF (biasedSignPMF p hp) n).toMeasure =
      Measure.pi fun _ : Fin n ↦ (biasedSignPMF p hp).toMeasure := by
  exact independentProductPMF_toMeasure _

/-- Hoeffding concentration for the empirical average of independent biased signs. -/
theorem measure_abs_biasedSignAverage_sub_mean_ge_le
    {n : ℕ} (hn : 0 < n)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (productProbabilityPMF (biasedSignPMF p hp) n).toMeasure.real
        {x | t ≤ |biasedSignAverage n x - biasMean p|} ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  rw [productProbabilityPMF_biasedSign_toMeasure_eq_pi]
  let coordinateLaw := biasedSignPMF p hp
  let productLaw : Measure ({−1,1}^[n]) :=
    Measure.pi fun _ : Fin n ↦ coordinateLaw.toMeasure
  let centeredSum : {−1,1}^[n] → ℝ := fun x ↦
    ∑ i, (signValue (x i) - biasMean p)
  let upper : Set ({−1,1}^[n]) :=
    {x | (n : ℝ) * t ≤ centeredSum x}
  let lower : Set ({−1,1}^[n]) :=
    {x | (n : ℝ) * t ≤ -centeredSum x}
  have hcoordinate (i : Fin n) :
      HasSubgaussianMGF
        (fun x : {−1,1}^[n] ↦ signValue (x i) - biasMean p) 1 productLaw := by
    have h := hasSubgaussianMGF_of_mem_Icc
      (μ := productLaw)
      (X := fun x : {−1,1}^[n] ↦ signValue (x i))
      (a := (-1 : ℝ)) (b := (1 : ℝ))
      (measurable_of_finite fun x : {−1,1}^[n] ↦ signValue (x i)).aemeasurable
      (ae_of_all _ fun x ↦ by
        rcases Int.units_eq_one_or (x i) with hxi | hxi <;> simp [hxi])
    have hmean :
        ∫ x : {−1,1}^[n], signValue (x i) ∂productLaw = biasMean p := by
      unfold productLaw coordinateLaw
      rw [integral_comp_eval
        (measurable_of_finite signValue).aestronglyMeasurable,
        ← pmfExpectation_eq_integral]
      exact pmfExpectation_biasedSignPMF_signValue p hp
    rw [hmean] at h
    norm_num at h ⊢
    exact h
  have hindep :
      iIndepFun
        (fun i (x : {−1,1}^[n]) ↦ signValue (x i) - biasMean p) productLaw := by
    unfold productLaw coordinateLaw
    exact iIndepFun_pi fun _ ↦
      (measurable_of_finite fun x : Sign ↦ signValue x - biasMean p).aemeasurable
  have hupper : productLaw.real upper ≤
      Real.exp (-((n : ℝ) * t) ^ 2 / (2 * (n : ℝ))) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (c := fun _ : Fin n ↦ (1 : NNReal)) (s := Finset.univ)
      (fun i _ ↦ hcoordinate i) (mul_nonneg (Nat.cast_nonneg n) ht)
    simpa [upper, centeredSum] using h
  have hlower : productLaw.real lower ≤
      Real.exp (-((n : ℝ) * t) ^ 2 / (2 * (n : ℝ))) := by
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep
      (c := fun _ : Fin n ↦ (1 : NNReal)) (s := Finset.univ)
      (fun i _ ↦ hcoordinate i)
    have h := hsum.neg.measure_ge_le (mul_nonneg (Nat.cast_nonneg n) ht)
    simpa [lower, centeredSum] using h
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum (x : {−1,1}^[n]) :
      centeredSum x = (n : ℝ) * (biasedSignAverage n x - biasMean p) := by
    unfold centeredSum biasedSignAverage
    rw [Finset.sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnReal]
  have hset : {x | t ≤ |biasedSignAverage n x - biasMean p|} = upper ∪ lower := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro habs
      by_cases hnonneg : 0 ≤ biasedSignAverage n x - biasMean p
      · left
        change (n : ℝ) * t ≤ centeredSum x
        rw [hsum]
        rw [abs_of_nonneg hnonneg] at habs
        exact mul_le_mul_of_nonneg_left habs hnReal.le
      · right
        change (n : ℝ) * t ≤ -centeredSum x
        rw [hsum]
        rw [abs_of_neg (lt_of_not_ge hnonneg)] at habs
        nlinarith [mul_le_mul_of_nonneg_left habs hnReal.le]
    · rintro (hu | hl)
      · change (n : ℝ) * t ≤ centeredSum x at hu
        rw [hsum] at hu
        have h : t ≤ biasedSignAverage n x - biasMean p := by nlinarith
        exact h.trans (le_abs_self _)
      · change (n : ℝ) * t ≤ -centeredSum x at hl
        rw [hsum] at hl
        have h : t ≤ -(biasedSignAverage n x - biasMean p) := by nlinarith
        exact h.trans (neg_le_abs _)
  change productLaw.real {x | t ≤ |biasedSignAverage n x - biasMean p|} ≤ _
  rw [hset]
  calc
    productLaw.real (upper ∪ lower) ≤ productLaw.real upper + productLaw.real lower :=
      measureReal_union_le upper lower
    _ ≤ Real.exp (-((n : ℝ) * t) ^ 2 / (2 * (n : ℝ))) +
        Real.exp (-((n : ℝ) * t) ^ 2 / (2 * (n : ℝ))) :=
      add_le_add hupper hlower
    _ = 2 * Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
      field_simp [ne_of_gt hnReal]
      ring

/-- Odd majority returning `-1` forces the empirical sign average to be negative. -/
theorem biasedSignAverage_neg_of_majority_odd_eq_neg_one
    (m : ℕ) (x : {−1,1}^[2 * m + 1])
    (hmajority : majority (2 * m + 1) x = -1) :
    biasedSignAverage (2 * m + 1) x < 0 := by
  have hsum : (∑ i, signValue (x i)) < 0 := by
    by_contra hnonneg
    have hmajOne : majority (2 * m + 1) x = 1 := by
      simp [majority, thresholdSign, not_lt.mp hnonneg]
    exact (by norm_num : (1 : Sign) ≠ -1) (hmajOne.symm.trans hmajority)
  unfold biasedSignAverage
  exact div_neg_of_neg_of_pos hsum (by positivity)

/-- Quantitative lower-side Condorcet bound. For every valid bias
`p = 1/2 - C/sqrt(n)`, odd majority's true (`-1`) probability is at most
`2 exp(-2 C^2)`. -/
theorem biasedMinusProbability_majority_lower_le_two_mul_exp
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hvalid : C / Real.sqrt (2 * m + 1 : ℝ) ≤ 1 / 2) :
    biasedMinusProbability
        (1 / 2 - C / Real.sqrt (2 * m + 1 : ℝ))
        (by
          constructor
          · linarith
          · have : 0 ≤ C / Real.sqrt (2 * m + 1 : ℝ) :=
              div_nonneg hC (Real.sqrt_nonneg _)
            linarith)
        (majority (2 * m + 1)) ≤ 2 * Real.exp (-(2 * C ^ 2)) := by
  let N := 2 * m + 1
  have hN : 0 < N := by omega
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
  let p := (1 / 2 : ℝ) - C / Real.sqrt (N : ℝ)
  have hvalidN : C / Real.sqrt (N : ℝ) ≤ 1 / 2 := by
    simpa [N] using hvalid
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [p]
    constructor
    · exact sub_nonneg.mpr hvalidN
    · have hquot : 0 ≤ C / Real.sqrt (N : ℝ) := div_nonneg hC hsqrt.le
      linarith
  have hmean : biasMean p = 2 * C / Real.sqrt (N : ℝ) := by
    simp [p, biasMean]
    ring
  have hmeanNonneg : 0 ≤ biasMean p := by rw [hmean]; positivity
  let event : Set ({−1,1}^[N]) := {x | majority N x = -1}
  let deviation : Set ({−1,1}^[N]) :=
    {x | biasMean p ≤ |biasedSignAverage N x - biasMean p|}
  have hsubset : event ⊆ deviation := by
    intro x hx
    change majority N x = -1 at hx
    have havg : biasedSignAverage N x < 0 := by
      simpa [N] using biasedSignAverage_neg_of_majority_odd_eq_neg_one m x hx
    change biasMean p ≤ |biasedSignAverage N x - biasMean p|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hhoeffding := measure_abs_biasedSignAverage_sub_mean_ge_le
    hN p hp (biasMean p) hmeanNonneg
  have hmeasure :
      (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real event ≤
        2 * Real.exp (-(N : ℝ) * biasMean p ^ 2 / 2) :=
    (measureReal_mono hsubset).trans hhoeffding
  have hprob : biasedMinusProbability p hp (majority N) =
      (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real event := by
    unfold biasedMinusProbability productMean
    rw [show (fun x ↦ if majority N x = -1 then (1 : ℝ) else 0) =
        event.indicator 1 by
      funext x
      by_cases hx : majority N x = -1 <;> simp [event, hx]]
    rw [pmfExpectation_eq_integral]
    rw [integral_indicator_one event.toFinite.measurableSet]
  have hbound : biasedMinusProbability p hp (majority N) ≤
      2 * Real.exp (-(N : ℝ) * biasMean p ^ 2 / 2) := by
    rw [hprob]
    exact hmeasure
  have hexponent : 2 * Real.exp (-(N : ℝ) * biasMean p ^ 2 / 2) =
      2 * Real.exp (-(2 * C ^ 2)) := by
    congr 2
    rw [hmean]
    have hsqrtSq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt hsqrt]
    nlinarith
  have hfinal := hbound.trans_eq hexponent
  simpa [p, N] using hfinal

/-- Odd majority returning `+1` forces the empirical sign average to be nonnegative. -/
theorem biasedSignAverage_nonneg_of_majority_odd_eq_one
    (m : ℕ) (x : {−1,1}^[2 * m + 1])
    (hmajority : majority (2 * m + 1) x = 1) :
    0 ≤ biasedSignAverage (2 * m + 1) x := by
  have hsum : 0 ≤ ∑ i, signValue (x i) := by
    by_contra hneg
    have hmajNeg : majority (2 * m + 1) x = -1 := by
      simp [majority, thresholdSign, lt_of_not_ge hneg]
    exact (by norm_num : (-1 : Sign) ≠ 1) (hmajNeg.symm.trans hmajority)
  unfold biasedSignAverage
  exact div_nonneg hsum (by positivity)

/-- The actual biased `-1` probability is the real measure of its finite event. -/
theorem biasedMinusProbability_eq_measureReal
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : BooleanFunction n) :
    biasedMinusProbability p hp f =
      (productProbabilityPMF (biasedSignPMF p hp) n).toMeasure.real {x | f x = -1} := by
  unfold biasedMinusProbability productMean
  rw [show (fun x ↦ if f x = -1 then (1 : ℝ) else 0) =
      ({x | f x = -1} : Set ({−1,1}^[n])).indicator 1 by
    funext x
    by_cases hx : f x = -1 <;> simp [hx]]
  rw [pmfExpectation_eq_integral,
    integral_indicator_one (Set.toFinite {x | f x = -1}).measurableSet]

/-- Quantitative upper-side Condorcet bound. -/
theorem one_sub_two_mul_exp_le_biasedMinusProbability_majority_upper
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hvalid : C / Real.sqrt (2 * m + 1 : ℝ) ≤ 1 / 2) :
    1 - 2 * Real.exp (-(2 * C ^ 2)) ≤
      biasedMinusProbability
        (1 / 2 + C / Real.sqrt (2 * m + 1 : ℝ))
        (by
          constructor
          · have : 0 ≤ C / Real.sqrt (2 * m + 1 : ℝ) :=
              div_nonneg hC (Real.sqrt_nonneg _)
            linarith
          · linarith)
        (majority (2 * m + 1)) := by
  let N := 2 * m + 1
  have hN : 0 < N := by omega
  have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by positivity)
  let p := (1 / 2 : ℝ) + C / Real.sqrt (N : ℝ)
  have hvalidN : C / Real.sqrt (N : ℝ) ≤ 1 / 2 := by simpa [N] using hvalid
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [p]
    constructor
    · have hquot : 0 ≤ C / Real.sqrt (N : ℝ) := div_nonneg hC hsqrt.le
      linarith
    · linarith
  have hmean : biasMean p = -(2 * C / Real.sqrt (N : ℝ)) := by
    simp [p, biasMean]
    ring
  have hnegMeanNonneg : 0 ≤ -biasMean p := by
    rw [hmean, neg_neg]
    exact div_nonneg (mul_nonneg (by norm_num) hC) hsqrt.le
  let plusEvent : Set ({−1,1}^[N]) := {x | majority N x = 1}
  let deviation : Set ({−1,1}^[N]) :=
    {x | -biasMean p ≤ |biasedSignAverage N x - biasMean p|}
  have hsubset : plusEvent ⊆ deviation := by
    intro x hx
    change majority N x = 1 at hx
    have havg : 0 ≤ biasedSignAverage N x := by
      simpa [N] using biasedSignAverage_nonneg_of_majority_odd_eq_one m x hx
    change -biasMean p ≤ |biasedSignAverage N x - biasMean p|
    exact (by linarith : -biasMean p ≤ biasedSignAverage N x - biasMean p).trans
      (le_abs_self _)
  have hhoeffding := measure_abs_biasedSignAverage_sub_mean_ge_le
    hN p hp (-biasMean p) hnegMeanNonneg
  have hplus :
      (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real plusEvent ≤
        2 * Real.exp (-(N : ℝ) * (-biasMean p) ^ 2 / 2) :=
    (measureReal_mono hsubset).trans hhoeffding
  let minusEvent : Set ({−1,1}^[N]) := {x | majority N x = -1}
  have hcompl : plusEvent = minusEventᶜ := by
    ext x
    rcases Int.units_eq_one_or (majority N x) with hx | hx <;>
      simp [plusEvent, minusEvent, hx]
  have hminusMeasure :
      (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real minusEvent =
        1 - (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real plusEvent := by
    have hc := measureReal_compl
      (μ := (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure)
      (Set.toFinite minusEvent).measurableSet
    rw [probReal_univ] at hc
    rw [hcompl]
    linarith
  have hprob : biasedMinusProbability p hp (majority N) =
      (productProbabilityPMF (biasedSignPMF p hp) N).toMeasure.real minusEvent := by
    simpa [minusEvent] using biasedMinusProbability_eq_measureReal p hp (majority N)
  have hbound : 1 - 2 * Real.exp (-(N : ℝ) * (-biasMean p) ^ 2 / 2) ≤
      biasedMinusProbability p hp (majority N) := by
    rw [hprob, hminusMeasure]
    linarith
  have hexponent : 2 * Real.exp (-(N : ℝ) * (-biasMean p) ^ 2 / 2) =
      2 * Real.exp (-(2 * C ^ 2)) := by
    congr 2
    rw [hmean]
    have hsqrtSq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) :=
      Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt hsqrt]
    nlinarith
  rw [← hexponent]
  have hfinal := hbound
  simpa [p, N] using hfinal

/-- An explicit Condorcet constant whose two-sided Hoeffding error is at most `epsilon`. -/
noncomputable def condorcetConstant (epsilon : ℝ) : ℝ :=
  Real.sqrt (max 0 (Real.log (2 / epsilon) / 2))

theorem condorcetConstant_nonneg (epsilon : ℝ) : 0 ≤ condorcetConstant epsilon :=
  Real.sqrt_nonneg _

theorem two_mul_exp_neg_two_mul_condorcetConstant_sq_le
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    2 * Real.exp (-(2 * condorcetConstant epsilon ^ 2)) ≤ epsilon := by
  by_cases heps : 2 ≤ epsilon
  · have hexp : Real.exp (-(2 * condorcetConstant epsilon ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        nlinarith [sq_nonneg (condorcetConstant epsilon)])
    nlinarith
  · have hratio : 1 < 2 / epsilon := by
      apply (lt_div_iff₀ hepsilon).2
      linarith
    have hlog : 0 < Real.log (2 / epsilon) := Real.log_pos hratio
    have hsq : condorcetConstant epsilon ^ 2 = Real.log (2 / epsilon) / 2 := by
      unfold condorcetConstant
      have hhalf : 0 ≤ Real.log (2 / epsilon) / 2 := div_nonneg hlog.le (by norm_num)
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right hhalf]
    rw [hsq]
    have hratioPos : 0 < 2 / epsilon := div_pos (by norm_num) hepsilon
    rw [show -(2 * (Real.log (2 / epsilon) / 2)) = -Real.log (2 / epsilon) by ring,
      Real.exp_neg, Real.exp_log hratioPos]
    field_simp [ne_of_gt hepsilon]
    norm_num

/-- Exercise 8.23, both majority threshold bounds with one explicit constant. -/
theorem exists_condorcetMajorityThresholdBounds
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ C ≥ 0, 2 * Real.exp (-(2 * C ^ 2)) ≤ epsilon ∧
      ∀ m : ℕ, C / Real.sqrt (2 * m + 1 : ℝ) ≤ 1 / 2 →
        biasedMinusProbabilityPolynomial (majority (2 * m + 1))
            (1 / 2 - C / Real.sqrt (2 * m + 1 : ℝ)) ≤ epsilon ∧
          1 - epsilon ≤
            biasedMinusProbabilityPolynomial (majority (2 * m + 1))
              (1 / 2 + C / Real.sqrt (2 * m + 1 : ℝ)) := by
  refine ⟨condorcetConstant epsilon, condorcetConstant_nonneg epsilon,
    two_mul_exp_neg_two_mul_condorcetConstant_sq_le epsilon hepsilon, ?_⟩
  intro m hvalid
  have hnonneg : 0 ≤ condorcetConstant epsilon / Real.sqrt (2 * m + 1 : ℝ) :=
    div_nonneg (condorcetConstant_nonneg epsilon) (Real.sqrt_nonneg _)
  have hlaw : (1 / 2 - condorcetConstant epsilon / Real.sqrt (2 * m + 1 : ℝ))
      ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hvalid, by linarith⟩
  have hulaw : (1 / 2 + condorcetConstant epsilon / Real.sqrt (2 * m + 1 : ℝ))
      ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  constructor
  · rw [biasedMinusProbabilityPolynomial_eq _ hlaw]
    exact (biasedMinusProbability_majority_lower_le_two_mul_exp
        m (condorcetConstant epsilon) (condorcetConstant_nonneg epsilon) hvalid).trans
        (two_mul_exp_neg_two_mul_condorcetConstant_sq_le epsilon hepsilon)
  · exact (by
      rw [biasedMinusProbabilityPolynomial_eq _ hulaw]
      have hupper := one_sub_two_mul_exp_le_biasedMinusProbability_majority_upper
        m (condorcetConstant epsilon) (condorcetConstant_nonneg epsilon) hvalid
      have herr := two_mul_exp_neg_two_mul_condorcetConstant_sq_le epsilon hepsilon
      linarith)

/-! ## Exercise 8.31: the Shapley distribution -/

/-- The layer of `k`-element subsets of `[n]` is nonempty for `k ≤ n`. -/
theorem powersetCard_univ_nonempty (k : Fin (n + 1)) :
    (Finset.univ : Finset (Fin n)).powersetCard k.val |>.Nonempty := by
  rw [Finset.powersetCard_nonempty]
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  simpa only [Finset.card_univ, Fintype.card_fin] using hk

/-- Exercise 8.31(a), first construction: choose a cardinality uniformly and then a subset
uniformly from that cardinality layer. -/
noncomputable def shapleySubsetPMF (n : ℕ) : PMF (Finset (Fin n)) :=
  (PMF.uniformOfFintype (Fin (n + 1))).bind fun k ↦
    PMF.uniformOfFinset
      ((Finset.univ : Finset (Fin n)).powersetCard k.val)
      (powersetCard_univ_nonempty k)

/-- Exercise 8.31's `nu_n` transported to the book's `F_2^n` representation. -/
noncomputable def shapleyF₂PMF (n : ℕ) : PMF (F₂Cube n) :=
  (shapleySubsetPMF n).map (f₂CubeEquivFinset n).symm

/-- The index in `Fin (n+1)` represented by a subset's cardinality. -/
def subsetCardIndex (S : Finset (Fin n)) : Fin (n + 1) :=
  ⟨S.card, Nat.lt_succ_of_le (by
    simpa [Fintype.card_fin] using S.card_le_univ)⟩

/-- Exact point mass of the Shapley distribution. -/
theorem shapleySubsetPMF_apply
    (S : Finset (Fin n)) :
    shapleySubsetPMF n S =
      ((n + 1 : ℕ) : ENNReal)⁻¹ * ((n.choose S.card : ℕ) : ENNReal)⁻¹ := by
  classical
  rw [shapleySubsetPMF, PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single (subsetCardIndex S)]
  · rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply]
    have hmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard S.card := by simp
    simp only [subsetCardIndex, hmem, if_true, Fintype.card_fin,
      Finset.card_powersetCard, Finset.card_univ]
  · intro k _ hk
    rw [PMF.uniformOfFinset_apply]
    have hcard : S.card ≠ k.val := by
      intro heq
      apply hk
      apply Fin.ext
      simpa [subsetCardIndex] using heq.symm
    simp [Finset.mem_powersetCard, hcard]
  · simp

/-- Real-valued point-mass formula. -/
theorem shapleySubsetPMF_apply_toReal
    (S : Finset (Fin n)) :
    (shapleySubsetPMF n S).toReal =
      1 / (((n + 1 : ℕ) : ℝ) * (n.choose S.card : ℝ)) := by
  rw [shapleySubsetPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv]
  rw [ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  simp only [Nat.cast_add, Nat.cast_one, one_div]
  rw [mul_inv]

/-- Expectation under `nu_n`. -/
noncomputable def shapleyExpectation
    (f : Finset (Fin n) → ℝ) : ℝ :=
  pmfExpectation (shapleySubsetPMF n) f

theorem pmfExpectation_shapleyF₂PMF
    (f : F₂Cube n → ℝ) :
    pmfExpectation (shapleyF₂PMF n) f =
      shapleyExpectation (fun S ↦ f ((f₂CubeEquivFinset n).symm S)) := by
  unfold shapleyF₂PMF shapleyExpectation
  rw [pmfExpectation_map]
  rfl

/-- The first construction in Exercise 8.31 is literally the uniform mixture of uniform
Hamming layers. -/
theorem shapleyExpectation_eq_uniform_cardinality_then_subset
    (f : Finset (Fin n) → ℝ) :
    shapleyExpectation f =
      pmfExpectation (PMF.uniformOfFintype (Fin (n + 1))) fun k ↦
        pmfExpectation
          (PMF.uniformOfFinset
            ((Finset.univ : Finset (Fin n)).powersetCard k.val)
            (powersetCard_univ_nonempty k)) f := by
  unfold shapleyExpectation shapleySubsetPMF
  rw [pmfExpectation_bind]

/-- Exercise 8.31(c): the Shapley value in the book's `nu_n` form. -/
noncomputable def shapleyValue
    (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  shapleyExpectation fun S ↦ f (insert i S) - f (S.erase i)

/-- Point indicator on the Boolean lattice. -/
def subsetPointIndicator (A S : Finset (Fin n)) : ℝ :=
  if S = A then 1 else 0

private theorem insert_eq_fixed_iff
    (i : Fin n) (S A : Finset (Fin n)) :
    insert i S = A ↔ i ∈ A ∧ (S = A ∨ S = A.erase i) := by
  constructor
  · intro h
    have hiA : i ∈ A := by rw [← h]; simp
    refine ⟨hiA, ?_⟩
    by_cases hiS : i ∈ S
    · left
      simpa [Finset.insert_eq_self.mpr hiS] using h
    · right
      rw [← h]
      simp [hiS]
  · rintro ⟨hiA, rfl | hS⟩
    · exact Finset.insert_eq_self.mpr hiA
    · rw [hS, Finset.insert_erase hiA]

private theorem erase_eq_fixed_iff
    (i : Fin n) (S A : Finset (Fin n)) :
    S.erase i = A ↔ i ∉ A ∧ (S = A ∨ S = insert i A) := by
  constructor
  · intro h
    have hiA : i ∉ A := by rw [← h]; simp
    refine ⟨hiA, ?_⟩
    by_cases hiS : i ∈ S
    · right
      rw [← h, Finset.insert_erase hiS]
    · left
      simpa [Finset.erase_eq_of_notMem hiS] using h
  · rintro ⟨hiA, rfl | hS⟩
    · exact Finset.erase_eq_of_notMem hiA
    · rw [hS]
      simp [hiA]

/-- Probability, under `nu_n`, that inserting `i` produces a fixed subset. -/
theorem shapleyExpectation_pointIndicator_insert
    (A : Finset (Fin n)) (i : Fin n) :
    shapleyExpectation (fun S ↦ subsetPointIndicator A (insert i S)) =
      if i ∈ A then
        (shapleySubsetPMF n A).toReal + (shapleySubsetPMF n (A.erase i)).toReal
      else 0 := by
  classical
  unfold shapleyExpectation pmfExpectation subsetPointIndicator
  by_cases hiA : i ∈ A
  · rw [if_pos hiA]
    have hsupport :
        ∑ S, (shapleySubsetPMF n S).toReal * (if insert i S = A then 1 else 0) =
          ∑ S ∈ ({A, A.erase i} : Finset (Finset (Fin n))),
            (shapleySubsetPMF n S).toReal * (if insert i S = A then 1 else 0) := by
      symm
      apply Finset.sum_subset (by simp)
      intro S _ hS
      rw [if_neg]
      · ring
      · intro hins
        have hcases := (insert_eq_fixed_iff i S A).1 hins
        exact hS (by simp [hcases.2])
    rw [hsupport, Finset.sum_pair (by
      intro hEq
      have := congrArg (fun T : Finset (Fin n) ↦ i ∈ T) hEq
      simp [hiA] at this)]
    simp [hiA]
  · rw [if_neg hiA]
    apply Finset.sum_eq_zero
    intro S _
    change (shapleySubsetPMF n S).toReal *
      (if insert i S = A then (1 : ℝ) else 0) = 0
    rw [if_neg]
    · ring
    · intro hins
      exact hiA ((insert_eq_fixed_iff i S A).1 hins).1

/-- Probability, under `nu_n`, that erasing `i` produces a fixed subset. -/
theorem shapleyExpectation_pointIndicator_erase
    (A : Finset (Fin n)) (i : Fin n) :
    shapleyExpectation (fun S ↦ subsetPointIndicator A (S.erase i)) =
      if i ∉ A then
        (shapleySubsetPMF n A).toReal + (shapleySubsetPMF n (insert i A)).toReal
      else 0 := by
  classical
  unfold shapleyExpectation pmfExpectation subsetPointIndicator
  by_cases hiA : i ∈ A
  · rw [if_neg (not_not.mpr hiA)]
    apply Finset.sum_eq_zero
    intro S _
    change (shapleySubsetPMF n S).toReal *
      (if S.erase i = A then (1 : ℝ) else 0) = 0
    rw [if_neg]
    · ring
    · intro herase
      exact (erase_eq_fixed_iff i S A).1 herase |>.1 hiA
  · rw [if_pos hiA]
    have hsupport :
        ∑ S, (shapleySubsetPMF n S).toReal * (if S.erase i = A then 1 else 0) =
          ∑ S ∈ ({A, insert i A} : Finset (Finset (Fin n))),
            (shapleySubsetPMF n S).toReal * (if S.erase i = A then 1 else 0) := by
      symm
      apply Finset.sum_subset (by simp)
      intro S _ hS
      rw [if_neg]
      · ring
      · intro herase
        have hcases := (erase_eq_fixed_iff i S A).1 herase
        exact hS (by simp [hcases.2])
    rw [hsupport, Finset.sum_pair
      ((Finset.insert_ne_self.mpr hiA).symm)]
    simp [hiA]

/-- Shapley value of a Boolean-lattice point indicator. -/
theorem shapleyValue_subsetPointIndicator
    (A : Finset (Fin n)) (i : Fin n) :
    shapleyValue (subsetPointIndicator A) i =
      if i ∈ A then
        (shapleySubsetPMF n A).toReal + (shapleySubsetPMF n (A.erase i)).toReal
      else -((shapleySubsetPMF n A).toReal +
        (shapleySubsetPMF n (insert i A)).toReal) := by
  unfold shapleyValue
  rw [show (fun S ↦ subsetPointIndicator A (insert i S) -
      subsetPointIndicator A (S.erase i)) =
      (fun S ↦ subsetPointIndicator A (insert i S)) -
        (fun S ↦ subsetPointIndicator A (S.erase i)) by rfl]
  unfold shapleyExpectation
  rw [pmfExpectation_sub_general]
  rw [← shapleyExpectation, ← shapleyExpectation,
    shapleyExpectation_pointIndicator_insert,
    shapleyExpectation_pointIndicator_erase]
  by_cases hiA : i ∈ A <;> simp [hiA]

/-- Common real mass of any subset in layer `k`. -/
noncomputable def shapleyLayerWeight (n k : ℕ) : ℝ :=
  1 / (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ))

theorem shapleySubsetPMF_apply_toReal_eq_layerWeight
    (S : Finset (Fin n)) :
    (shapleySubsetPMF n S).toReal = shapleyLayerWeight n S.card := by
  exact shapleySubsetPMF_apply_toReal S

/-- Sum of Shapley values for a point indicator, reduced to a three-layer binomial identity. -/
theorem sum_shapleyValue_subsetPointIndicator_eq_layerExpression
    (A : Finset (Fin n)) :
    ∑ i, shapleyValue (subsetPointIndicator A) i =
      (A.card : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card - 1)) -
        ((n - A.card : ℕ) : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card + 1)) := by
  classical
  simp_rw [shapleyValue_subsetPointIndicator]
  rw [Finset.sum_ite]
  have hmem :
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∈ A),
          ((shapleySubsetPMF n A).toReal +
            (shapleySubsetPMF n (A.erase i)).toReal) =
        (A.card : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card - 1)) := by
    calc
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∈ A),
          ((shapleySubsetPMF n A).toReal +
            (shapleySubsetPMF n (A.erase i)).toReal) =
          ∑ _i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∈ A),
            (shapleyLayerWeight n A.card +
              shapleyLayerWeight n (A.card - 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiA : i ∈ A := by simpa using (Finset.mem_filter.mp hi).2
        rw [shapleySubsetPMF_apply_toReal_eq_layerWeight,
          shapleySubsetPMF_apply_toReal_eq_layerWeight,
          Finset.card_erase_of_mem hiA]
      _ = (A.card : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card - 1)) := by
        simp
        ring
  have hnotmem :
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ ¬i ∈ A),
          -((shapleySubsetPMF n A).toReal +
            (shapleySubsetPMF n (insert i A)).toReal) =
        -(((n - A.card : ℕ) : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card + 1))) := by
    calc
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ ¬i ∈ A),
          -((shapleySubsetPMF n A).toReal +
            (shapleySubsetPMF n (insert i A)).toReal) =
          ∑ _i ∈ (Finset.univ.filter fun i : Fin n ↦ ¬i ∈ A),
            -(shapleyLayerWeight n A.card +
              shapleyLayerWeight n (A.card + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiA : i ∉ A := by simpa using (Finset.mem_filter.mp hi).2
        rw [shapleySubsetPMF_apply_toReal_eq_layerWeight,
          shapleySubsetPMF_apply_toReal_eq_layerWeight,
          Finset.card_insert_of_notMem hiA]
      _ = -(((n - A.card : ℕ) : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card + 1))) := by
        have hcard : (Finset.univ.filter fun i : Fin n ↦ ¬i ∈ A).card = n - A.card := by
          rw [show (Finset.univ.filter fun i : Fin n ↦ ¬i ∈ A) =
              Finset.univ \ A by ext i; simp]
          simp [Finset.card_sdiff, Fintype.card_fin]
        rw [Finset.sum_const, hcard]
        simp only [nsmul_eq_mul, Nat.cast_sub (by
          simpa [Fintype.card_fin] using A.card_le_univ)]
        ring
  rw [hmem, hnotmem]
  ring

/-- The three-layer binomial expression telescopes to the endpoint difference. -/
theorem shapleyLayerExpression_eq_endpointIndicators
    (A : Finset (Fin n)) :
    (A.card : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card - 1)) -
        ((n - A.card : ℕ) : ℝ) *
          (shapleyLayerWeight n A.card + shapleyLayerWeight n (A.card + 1)) =
      (if A = Finset.univ then 1 else 0) - (if A = ∅ then 1 else 0) := by
  classical
  have hk : A.card ≤ n := by
    simpa [Fintype.card_fin] using A.card_le_univ
  by_cases hn : n = 0
  · subst n
    have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun i _ ↦ Fin.elim0 i
    subst A
    simp
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hemptyNeUniv : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have hc := congrArg Finset.card h
    apply hn
    simpa [Fintype.card_fin] using hc.symm
  by_cases hk0 : A.card = 0
  · have hA : A = ∅ := Finset.card_eq_zero.mp hk0
    subst A
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [if_neg hemptyNeUniv, if_pos rfl, zero_sub]
    unfold shapleyLayerWeight
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, Nat.cast_add]
    rw [Nat.choose_one_right]
    field_simp [hnR]
    ring
  by_cases hkn : A.card = n
  · have hA : A = Finset.univ := by
      apply Finset.eq_univ_of_card
      simpa [Fintype.card_fin] using hkn
    have hchoosePred : n.choose (n - 1) = n := by
      have hsymm := Nat.choose_symm (n := n) (k := n - 1) (Nat.sub_le n 1)
      have hone : n - (n - 1) = 1 := by omega
      rw [hone, Nat.choose_one_right] at hsymm
      exact hsymm.symm
    subst A
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [if_pos rfl, if_neg (Ne.symm hemptyNeUniv), sub_zero]
    unfold shapleyLayerWeight
    simp only [Finset.card_univ, Fintype.card_fin, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, hchoosePred, Nat.cast_add]
    field_simp [hnR]
  · have hkpos : 0 < A.card := Nat.pos_of_ne_zero hk0
    have hklt : A.card < n := by omega
    have hnotEmpty : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_ne_zero.mp hk0)
    have hnotUniv : A ≠ Finset.univ := by
      intro h
      subst A
      simp [Fintype.card_fin] at hkn
    rw [if_neg hnotUniv, if_neg hnotEmpty, zero_sub]
    have hchoose : n.choose A.card ≠ 0 := (Nat.choose_pos hk).ne'
    have hchoosePrev : n.choose (A.card - 1) ≠ 0 :=
      (Nat.choose_pos ((Nat.sub_le A.card 1).trans hk)).ne'
    have hchooseNext : n.choose (A.card + 1) ≠ 0 :=
      (Nat.choose_pos (by omega)).ne'
    have hprevNat := Nat.choose_succ_right_eq n (A.card - 1)
    have hnextNat := Nat.choose_succ_right_eq n A.card
    have hprev :
        (n.choose A.card : ℝ) * A.card =
          (n.choose (A.card - 1) : ℝ) * (n - (A.card - 1)) := by
      have hprevNat' : n.choose A.card * A.card =
          n.choose (A.card - 1) * (n - (A.card - 1)) := by
        simpa [Nat.sub_add_cancel hkpos] using hprevNat
      have hcast := congrArg (fun z : ℕ ↦ (z : ℝ)) hprevNat'
      norm_num only [Nat.cast_mul] at hcast
      rw [Nat.cast_sub ((Nat.sub_le A.card 1).trans hk),
        Nat.cast_sub (by omega : 1 ≤ A.card)] at hcast
      norm_num at hcast ⊢
      exact hcast
    have hnext :
        (n.choose (A.card + 1) : ℝ) * (A.card + 1) =
          (n.choose A.card : ℝ) * (n - A.card) := by
      have hcast := congrArg (fun z : ℕ ↦ (z : ℝ)) hnextNat
      norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
      rw [Nat.cast_sub hk] at hcast
      exact hcast
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsubCast : (((n - A.card : ℕ) : ℝ)) = (n : ℝ) - A.card := by
      rw [Nat.cast_sub hk]
    have hsubSuccCast : (((n - A.card : ℕ) + 1 : ℕ) : ℝ) =
        (n : ℝ) - A.card + 1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk]
    have hprevWeight :
        (A.card : ℝ) * shapleyLayerWeight n (A.card - 1) =
          ((n - A.card : ℕ) + 1 : ℕ) * shapleyLayerWeight n A.card := by
      unfold shapleyLayerWeight
      rw [hsubSuccCast]
      field_simp [hn1, hchoose, hchoosePrev]
      nlinarith [hprev]
    have hnextWeight :
        ((n - A.card : ℕ) : ℝ) * shapleyLayerWeight n (A.card + 1) =
          ((A.card + 1 : ℕ) : ℝ) * shapleyLayerWeight n A.card := by
      unfold shapleyLayerWeight
      rw [hsubCast, Nat.cast_add, Nat.cast_one]
      field_simp [hn1, hchoose, hchooseNext]
      ring_nf at hnext ⊢
      norm_num only [Nat.cast_add, Nat.cast_one] at ⊢
      ring_nf at ⊢
      convert hnext.symm using 1
      all_goals ring
    rw [mul_add, mul_add, hprevWeight, hnextWeight]
    push_cast
    ring

/-- Every function on the Boolean lattice is the sum of its point-indicator components. -/
theorem subsetPointIndicator_decomposition
    (f : Finset (Fin n) → ℝ) :
    f = ∑ A, f A • subsetPointIndicator A := by
  classical
  funext S
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subsetPointIndicator]
  rw [Finset.sum_eq_single S]
  · simp
  · intro A _ hAS
    rw [if_neg (Ne.symm hAS), mul_zero]
  · simp

theorem shapleyValue_add
    (f g : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue (f + g) i = shapleyValue f i + shapleyValue g i := by
  unfold shapleyValue shapleyExpectation
  rw [show (fun S ↦ (f + g) (insert i S) - (f + g) (S.erase i)) =
      (fun S ↦ f (insert i S) - f (S.erase i)) +
        (fun S ↦ g (insert i S) - g (S.erase i)) by
    funext S
    simp only [Pi.add_apply]
    ring]
  rw [pmfExpectation_add_fun]

theorem shapleyValue_smul
    (c : ℝ) (f : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue (c • f) i = c * shapleyValue f i := by
  unfold shapleyValue shapleyExpectation
  rw [show (fun S ↦ (c • f) (insert i S) - (c • f) (S.erase i)) =
      c • (fun S ↦ f (insert i S) - f (S.erase i)) by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul]
    ring]
  rw [pmfExpectation_smul_fun]

theorem shapleyValue_sum
    {I : Type*} [Fintype I] (g : I → Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue (∑ j, g j) i = ∑ j, shapleyValue (g j) i := by
  classical
  unfold shapleyValue shapleyExpectation
  rw [show (fun S ↦ (∑ j, g j) (insert i S) - (∑ j, g j) (S.erase i)) =
      fun S ↦ ∑ j, (g j (insert i S) - g j (S.erase i)) by
    funext S
    simp only [Finset.sum_apply, Finset.sum_sub_distrib]]
  rw [pmfExpectation_sum]

/-- Shapley value expanded in the point-indicator basis. -/
theorem shapleyValue_eq_sum_pointIndicators
    (f : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue f i =
      ∑ A, f A * shapleyValue (subsetPointIndicator A) i := by
  conv_lhs => rw [subsetPointIndicator_decomposition f]
  rw [shapleyValue_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [shapleyValue_smul]

/-- Exercise 8.31(c): Shapley values telescope to the difference of endpoint values. -/
theorem sum_shapleyValue
    (f : Finset (Fin n) → ℝ) :
    ∑ i, shapleyValue f i = f Finset.univ - f ∅ := by
  classical
  calc
    ∑ i, shapleyValue f i =
        ∑ i, ∑ A, f A * shapleyValue (subsetPointIndicator A) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [shapleyValue_eq_sum_pointIndicators]
    _ = ∑ A, ∑ i, f A * shapleyValue (subsetPointIndicator A) i := by
      rw [Finset.sum_comm]
    _ =
        ∑ A, f A * ∑ i, shapleyValue (subsetPointIndicator A) i := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum]
    _ = ∑ A, f A *
        ((if A = Finset.univ then 1 else 0) - (if A = ∅ then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [sum_shapleyValue_subsetPointIndicator_eq_layerExpression,
        shapleyLayerExpression_eq_endpointIndicators]
    _ = f Finset.univ - f ∅ := by
      rw [show (fun A ↦ f A *
          ((if A = Finset.univ then 1 else 0) - (if A = ∅ then 1 else 0))) =
        fun A ↦ f A * (if A = Finset.univ then 1 else 0) -
          f A * (if A = ∅ then 1 else 0) by
        funext A
        ring]
      rw [Finset.sum_sub_distrib]
      simp

/-- The elementary beta integral at natural exponents. -/
theorem integral_pow_mul_one_sub_pow (k m : ℕ) :
    (∫ x : ℝ in 0..1, x ^ k * (1 - x) ^ m) =
      (k.factorial : ℝ) * m.factorial / (k + m + 1).factorial := by
  have h := Complex.betaIntegral_eval_nat_add_one_right
    (u := ((k + 1 : ℕ) : ℂ)) (by norm_num; positivity) m
  unfold Complex.betaIntegral at h
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    Complex.cpow_natCast] at h
  have hfun : (fun x : ℝ ↦ ((x : ℂ) ^ k * (1 - (x : ℂ)) ^ m)) =
      fun x ↦ ((x ^ k * (1 - x) ^ m : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hfun, intervalIntegral.integral_ofReal] at h
  have hden : (∏ j ∈ Finset.range (m + 1), (((k : ℂ) + 1 + j))) =
      ((∏ j ∈ Finset.range (m + 1), ((k + 1 + j : ℕ) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hden] at h
  have hraw : (∫ x : ℝ in 0..1, x ^ k * (1 - x) ^ m) =
      (m.factorial : ℝ) /
        ∏ j ∈ Finset.range (m + 1), ((k + 1 + j : ℕ) : ℝ) :=
    Complex.ofReal_inj.mp (by simpa using h)
  rw [hraw]
  have hprodNat : ∏ j ∈ Finset.range (m + 1), (k + 1 + j) =
      (k + 1).ascFactorial (m + 1) := by
    rw [Nat.ascFactorial_eq_prod_range]
  have hfactNat := Nat.factorial_mul_ascFactorial k (m + 1)
  have hfactNat' : k.factorial * (∏ j ∈ Finset.range (m + 1), (k + 1 + j)) =
      (k + m + 1).factorial := by
    rw [hprodNat]
    simpa [add_assoc] using hfactNat
  have hfact : (k.factorial : ℝ) *
      (∏ j ∈ Finset.range (m + 1), ((k + 1 + j : ℕ) : ℝ)) =
      ((k + m + 1).factorial : ℝ) := by
    norm_cast
  have hkfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hprod : (∏ j ∈ Finset.range (m + 1),
      ((k + 1 + j : ℕ) : ℝ)) ≠ 0 := by positivity
  have htotal : ((k + m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hkfac, hprod, htotal]
  nlinarith [hfact]

/-- Beta integral in the exact Shapley-layer normalization. -/
theorem integral_bernoulliSubsetMass_eq_shapleyLayerWeight
    (n k : ℕ) (hk : k ≤ n) :
    (∫ p : ℝ in 0..1, p ^ k * (1 - p) ^ (n - k)) =
      shapleyLayerWeight n k := by
  rw [integral_pow_mul_one_sub_pow]
  unfold shapleyLayerWeight
  have hchooseNat := Nat.choose_mul_factorial_mul_factorial hk
  have hchoose : (n.choose k : ℝ) * k.factorial * (n - k).factorial =
      n.factorial := by exact_mod_cast hchooseNat
  have hsuccNat := Nat.factorial_succ n
  have hsucc : ((n + 1).factorial : ℝ) = (n + 1 : ℝ) * n.factorial := by
    exact_mod_cast hsuccNat
  have hadd : k + (n - k) + 1 = n + 1 := by omega
  rw [hadd]
  have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hchoose0 : (n.choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hfac1, hchoose0, hn1]
  norm_num only [Nat.cast_add, Nat.cast_one] at ⊢
  calc
    (k.factorial : ℝ) * (n - k).factorial * (n + 1) * n.choose k =
        (n + 1) * ((n.choose k : ℝ) * k.factorial * (n - k).factorial) := by
      ring
    _ = (n + 1) * n.factorial := by rw [hchoose]
    _ = ((n + 1).factorial : ℝ) := hsucc.symm

/-- Product-Bernoulli expectation on the Boolean lattice. -/
noncomputable def bernoulliSubsetExpectation
    (p : ℝ) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S, p ^ S.card * (1 - p) ^ (n - S.card) * f S

/-- Exercise 8.31(a), third construction: uniformly mixing the product-Bernoulli laws over
`p ∈ [0,1]` gives exactly `nu_n`. -/
theorem integral_bernoulliSubsetExpectation_eq_shapleyExpectation
    (f : Finset (Fin n) → ℝ) :
    (∫ p : ℝ in 0..1, bernoulliSubsetExpectation p f) = shapleyExpectation f := by
  classical
  unfold bernoulliSubsetExpectation shapleyExpectation pmfExpectation
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S _
    rw [intervalIntegral.integral_mul_const,
      integral_bernoulliSubsetMass_eq_shapleyLayerWeight n S.card (by
        simpa [Fintype.card_fin] using S.card_le_univ),
      shapleySubsetPMF_apply_toReal_eq_layerWeight]
  · intro S _
    exact (by fun_prop : Continuous fun p : ℝ ↦
      p ^ S.card * (1 - p) ^ (n - S.card) * f S).intervalIntegrable 0 1

/-- Mean marginal contribution of coordinate `i` under the product-Bernoulli law. -/
noncomputable def bernoulliMarginalContribution
    (p : ℝ) (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  bernoulliSubsetExpectation p fun S ↦ f (insert i S) - f (S.erase i)

/-- Exercise 8.31, correct integral identity before influence normalization. -/
theorem shapleyValue_eq_integral_bernoulliMarginalContribution
    (f : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyValue f i =
      ∫ p : ℝ in 0..1, bernoulliMarginalContribution p f i := by
  unfold shapleyValue bernoulliMarginalContribution
  exact (integral_bernoulliSubsetExpectation_eq_shapleyExpectation
    (fun S ↦ f (insert i S) - f (S.erase i))).symm

/-- Monotonicity for a real function on the Boolean lattice. -/
def IsMonotoneSubsetFunction (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S T, S ⊆ T → f S ≤ f T

/-- A real set function is zero-one-valued. -/
def HasZeroOneRange (f : Finset (Fin n) → ℝ) : Prop :=
  ∀ S, f S = 0 ∨ f S = 1

/-- Biased coordinate influence for a real set function. -/
noncomputable def bernoulliSubsetInfluence
    (p : ℝ) (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  p * (1 - p) * bernoulliSubsetExpectation p
    (fun S ↦ (f (insert i S) - f (S.erase i)) ^ 2)

/-- A monotone zero-one marginal contribution is its own square. -/
theorem sq_subsetMarginal_eq_self
    (f : Finset (Fin n) → ℝ) (hf : IsMonotoneSubsetFunction f)
    (hrange : HasZeroOneRange f) (i : Fin n) (S : Finset (Fin n)) :
    (f (insert i S) - f (S.erase i)) ^ 2 =
      f (insert i S) - f (S.erase i) := by
  have hsub : S.erase i ⊆ insert i S := by
    intro j hj
    exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hj)
  have hle := hf (S.erase i) (insert i S) hsub
  rcases hrange (insert i S) with hp | hp <;>
    rcases hrange (S.erase i) with hm | hm
  all_goals rw [hp, hm] at hle ⊢
  all_goals norm_num at hle
  all_goals norm_num

/-- For monotone zero-one functions, influence is `p(1-p)` times mean marginal
contribution. -/
theorem bernoulliSubsetInfluence_eq_mul_marginalContribution
    (p : ℝ) (f : Finset (Fin n) → ℝ)
    (hf : IsMonotoneSubsetFunction f) (hrange : HasZeroOneRange f) (i : Fin n) :
    bernoulliSubsetInfluence p f i =
      p * (1 - p) * bernoulliMarginalContribution p f i := by
  unfold bernoulliSubsetInfluence bernoulliMarginalContribution
  apply congrArg (fun z : ℝ ↦ p * (1 - p) * z)
  unfold bernoulliSubsetExpectation
  apply Finset.sum_congr rfl
  intro S _
  change p ^ S.card * (1 - p) ^ (n - S.card) *
      (f (insert i S) - f (S.erase i)) ^ 2 =
    p ^ S.card * (1 - p) ^ (n - S.card) *
      (f (insert i S) - f (S.erase i))
  rw [sq_subsetMarginal_eq_self f hf hrange i S]

/-- Corrected Exercise 8.31(d), pointwise normalization on the open interval. -/
theorem bernoulliMarginalContribution_eq_influence_div
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (f : Finset (Fin n) → ℝ)
    (hf : IsMonotoneSubsetFunction f) (hrange : HasZeroOneRange f) (i : Fin n) :
    bernoulliMarginalContribution p f i =
      bernoulliSubsetInfluence p f i / (p * (1 - p)) := by
  rw [bernoulliSubsetInfluence_eq_mul_marginalContribution p f hf hrange i]
  field_simp [ne_of_gt hp.1, ne_of_gt (sub_pos.mpr hp.2)]

/-- Corrected integral form of Exercise 8.31(d): the integrand is influence divided by
`p(1-p)`, not four times influence. The endpoint values are supplied by the continuous
marginal-contribution polynomial. -/
theorem shapleyValue_eq_integral_normalizedInfluence
    (f : Finset (Fin n) → ℝ)
    (_hf : IsMonotoneSubsetFunction f) (_hrange : HasZeroOneRange f) (i : Fin n) :
    shapleyValue f i =
      ∫ p : ℝ in 0..1, bernoulliMarginalContribution p f i :=
  shapleyValue_eq_integral_bernoulliMarginalContribution f i

/-- The one-coordinate Boolean-lattice dictator. -/
def shapleyDictator : Finset (Fin 1) → ℝ :=
  fun S ↦ if 0 ∈ S then 1 else 0

theorem shapleyDictator_monotone : IsMonotoneSubsetFunction shapleyDictator := by
  intro S T hST
  by_cases hS : 0 ∈ S
  · have hT : 0 ∈ T := hST hS
    simp [shapleyDictator, hS, hT]
  · by_cases hT : 0 ∈ T <;> simp [shapleyDictator, hS, hT]

theorem shapleyDictator_zeroOne : HasZeroOneRange shapleyDictator := by
  intro S
  by_cases hS : 0 ∈ S <;> simp [shapleyDictator, hS]

theorem shapleyValue_shapleyDictator : shapleyValue shapleyDictator 0 = 1 := by
  have hsum := sum_shapleyValue shapleyDictator
  simpa [shapleyDictator, Fin.sum_univ_one] using hsum

theorem bernoulliMarginalContribution_shapleyDictator (p : ℝ) :
    bernoulliMarginalContribution p shapleyDictator 0 = 1 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : 0 ∈ S
    · right
      ext i
      fin_cases i
      simp [h0]
    · left
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ by fin_cases i; exact h0
  unfold bernoulliMarginalContribution bernoulliSubsetExpectation shapleyDictator
  rw [huniv]
  simp

theorem bernoulliSubsetInfluence_shapleyDictator (p : ℝ) :
    bernoulliSubsetInfluence p shapleyDictator 0 = p * (1 - p) := by
  rw [bernoulliSubsetInfluence_eq_mul_marginalContribution p shapleyDictator
    shapleyDictator_monotone shapleyDictator_zeroOne,
    bernoulliMarginalContribution_shapleyDictator, mul_one]

/-- Explicit counterexample to the printed `4 integral influence` formula in Exercise 8.31(d). -/
theorem four_mul_integral_influence_shapleyDictator :
    4 * (∫ p : ℝ in 0..1, bernoulliSubsetInfluence p shapleyDictator 0) = 2 / 3 := by
  simp_rw [bernoulliSubsetInfluence_shapleyDictator]
  have hbeta := integral_pow_mul_one_sub_pow 1 1
  norm_num at hbeta ⊢
  convert congrArg (fun z : ℝ ↦ 4 * z) hbeta using 1
  all_goals ring

theorem printed_shapley_four_integral_formula_false :
    shapleyValue shapleyDictator 0 ≠
      4 * (∫ p : ℝ in 0..1, bernoulliSubsetInfluence p shapleyDictator 0) := by
  rw [shapleyValue_shapleyDictator, four_mul_integral_influence_shapleyDictator]
  norm_num

/-! ## Exercise 8.28: exact threshold parameters and the mean-value witness -/

/-- The unique parameter at which a nonconstant monotone Boolean function has prescribed
`-1` probability `alpha`. -/
noncomputable def biasedProbabilityLevel
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (alpha : ℝ) (halpha : alpha ∈ Set.Ioo (0 : ℝ) 1) : ℝ :=
  Classical.choose
    (existsUnique_biasedMinusProbabilityPolynomial_eq f hf hnonconstant alpha halpha)

theorem biasedProbabilityLevel_mem_Ioo
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (alpha : ℝ) (halpha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    biasedProbabilityLevel f hf hnonconstant alpha halpha ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec
    (existsUnique_biasedMinusProbabilityPolynomial_eq f hf hnonconstant alpha halpha)).1.1

theorem biasedMinusProbabilityPolynomial_biasedProbabilityLevel
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (alpha : ℝ) (halpha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    biasedMinusProbabilityPolynomial f
      (biasedProbabilityLevel f hf hnonconstant alpha halpha) = alpha :=
  (Classical.choose_spec
    (existsUnique_biasedMinusProbabilityPolynomial_eq f hf hnonconstant alpha halpha)).1.2

/-- Exercise 8.28's lower threshold parameter `p_0`. -/
noncomputable def thresholdLowerParameter
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) : ℝ :=
  biasedProbabilityLevel f hf hnonconstant epsilon
    ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩

/-- Exercise 8.28's upper threshold parameter `p_1`. -/
noncomputable def thresholdUpperParameter
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) : ℝ :=
  biasedProbabilityLevel f hf hnonconstant (1 - epsilon)
    ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩

/-- Exercise 8.28's threshold width. -/
noncomputable def thresholdWidth
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) : ℝ :=
  thresholdUpperParameter epsilon hepsilon f hf hnonconstant -
    thresholdLowerParameter epsilon hepsilon f hf hnonconstant

theorem biasedMinusProbabilityPolynomial_thresholdLowerParameter
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) :
    biasedMinusProbabilityPolynomial f
      (thresholdLowerParameter epsilon hepsilon f hf hnonconstant) = epsilon :=
  biasedMinusProbabilityPolynomial_biasedProbabilityLevel _ _ _ _ _

theorem biasedMinusProbabilityPolynomial_thresholdUpperParameter
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) :
    biasedMinusProbabilityPolynomial f
      (thresholdUpperParameter epsilon hepsilon f hf hnonconstant) = 1 - epsilon :=
  biasedMinusProbabilityPolynomial_biasedProbabilityLevel _ _ _ _ _

theorem thresholdLower_lt_critical_lt_thresholdUpper
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) :
    thresholdLowerParameter epsilon hepsilon f hf hnonconstant <
        criticalProbability f hf hnonconstant ∧
      criticalProbability f hf hnonconstant <
        thresholdUpperParameter epsilon hepsilon f hf hnonconstant := by
  let p0 := thresholdLowerParameter epsilon hepsilon f hf hnonconstant
  let pc := criticalProbability f hf hnonconstant
  let p1 := thresholdUpperParameter epsilon hepsilon f hf hnonconstant
  have hp0 := biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
    ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
  have hpc := criticalProbability_mem_Ioo f hf hnonconstant
  have hp1 := biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
    ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
  have hF0 := biasedMinusProbabilityPolynomial_thresholdLowerParameter
    epsilon hepsilon f hf hnonconstant
  have hFc := biasedMinusProbabilityPolynomial_criticalProbability f hf hnonconstant
  have hF1 := biasedMinusProbabilityPolynomial_thresholdUpperParameter
    epsilon hepsilon f hf hnonconstant
  change p0 < pc ∧ pc < p1
  constructor
  · by_contra hnot
    have hle := hstrict.monotoneOn
      ⟨hpc.1.le, hpc.2.le⟩ ⟨hp0.1.le, hp0.2.le⟩ (not_lt.mp hnot)
    change biasedMinusProbabilityPolynomial f pc ≤
      biasedMinusProbabilityPolynomial f p0 at hle
    rw [hFc, hF0] at hle
    linarith [hepsilon.2]
  · by_contra hnot
    have hle := hstrict.monotoneOn
      ⟨hp1.1.le, hp1.2.le⟩ ⟨hpc.1.le, hpc.2.le⟩ (not_lt.mp hnot)
    change biasedMinusProbabilityPolynomial f p1 ≤
      biasedMinusProbabilityPolynomial f pc at hle
    rw [hF1, hFc] at hle
    linarith [hepsilon.2]

theorem thresholdWidth_pos
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) :
    0 < thresholdWidth epsilon hepsilon f hf hnonconstant := by
  unfold thresholdWidth
  linarith [
    (thresholdLower_lt_critical_lt_thresholdUpper epsilon hepsilon f hf hnonconstant).1,
    (thresholdLower_lt_critical_lt_thresholdUpper epsilon hepsilon f hf hnonconstant).2]

/-- The variance scale is `4`-Lipschitz on `[0,1]`. -/
theorem biasVarianceScale_le_add_four_mul_abs_sub
    (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    biasVarianceScale p ≤ biasVarianceScale q + 4 * |p - q| := by
  have hfactor : biasVarianceScale p - biasVarianceScale q =
      4 * (p - q) * (1 - p - q) := by
    unfold biasVarianceScale
    ring
  have habsFactor : |1 - p - q| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  have habsDiff : |biasVarianceScale p - biasVarianceScale q| ≤ 4 * |p - q| := by
    rw [hfactor, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    calc
      4 * |p - q| * |1 - p - q| ≤ 4 * |p - q| * 1 :=
        mul_le_mul_of_nonneg_left habsFactor
          (mul_nonneg (by norm_num) (abs_nonneg _))
      _ = 4 * |p - q| := by ring
  linarith [le_abs_self (biasVarianceScale p - biasVarianceScale q)]

/-- Exercise 8.28's Mean Value Theorem witness, with its exact biased influence value. -/
theorem exists_thresholdInterval_influence_eq
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f) :
    ∃ p : Set.Ioo
        (thresholdLowerParameter epsilon hepsilon f hf hnonconstant)
        (thresholdUpperParameter epsilon hepsilon f hf hnonconstant),
      productTotalInfluence
          (biasedSignPMF p.1
            ⟨(biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
                ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩).1.trans p.2.1 |>.le,
             p.2.2.trans
              (biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
                ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩).2 |>.le⟩)
          f.toReal =
        biasSigma p.1 ^ 2 * (1 - 2 * epsilon) /
          thresholdWidth epsilon hepsilon f hf hnonconstant := by
  let p0 := thresholdLowerParameter epsilon hepsilon f hf hnonconstant
  let p1 := thresholdUpperParameter epsilon hepsilon f hf hnonconstant
  have horder := thresholdLower_lt_critical_lt_thresholdUpper
    epsilon hepsilon f hf hnonconstant
  have hp01 : p0 < p1 := horder.1.trans horder.2
  have hcont : ContinuousOn (biasedMinusProbabilityPolynomial f) (Set.Icc p0 p1) :=
    (continuous_biasedMinusProbabilityPolynomial f).continuousOn
  have hdiff : DifferentiableOn ℝ (biasedMinusProbabilityPolynomial f) (Set.Ioo p0 p1) := by
    intro p hp
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := by
      have hp0Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
        ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
      have hp1Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
        ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
      exact ⟨hp0Ioo.1.trans hp.1, hp.2.trans hp1Ioo.2⟩
    exact (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
      p hpIoo f hf).differentiableAt.differentiableWithinAt
  obtain ⟨p, hp, hslope⟩ := exists_deriv_eq_slope
    (biasedMinusProbabilityPolynomial f) hp01 hcont hdiff
  refine ⟨⟨p, hp⟩, ?_⟩
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := by
    have hp0Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
      ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
    have hp1Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
      ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
    exact ⟨hp0Ioo.1.trans hp.1, hp.2.trans hp1Ioo.2⟩
  have hderiv :=
    (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf).deriv
  rw [hderiv] at hslope
  have hF0 := biasedMinusProbabilityPolynomial_thresholdLowerParameter
    epsilon hepsilon f hf hnonconstant
  have hF1 := biasedMinusProbabilityPolynomial_thresholdUpperParameter
    epsilon hepsilon f hf hnonconstant
  change productTotalInfluence
      (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal = _
  change productTotalInfluence
      (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal /
        biasSigma p ^ 2 =
      (biasedMinusProbabilityPolynomial f p1 -
        biasedMinusProbabilityPolynomial f p0) / (p1 - p0) at hslope
  rw [hF0, hF1] at hslope
  have hsigmaBase : biasSigma p ≠ 0 := ne_of_gt (biasSigma_pos p hpIoo)
  have hsigma : biasSigma p ^ 2 ≠ 0 := pow_ne_zero _ hsigmaBase
  unfold thresholdWidth
  change _ = biasSigma p ^ 2 * (1 - 2 * epsilon) / (p1 - p0)
  calc
    productTotalInfluence
        (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal =
        biasSigma p ^ 2 *
          (productTotalInfluence
            (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal /
              biasSigma p ^ 2) := by field_simp [hsigma, hsigmaBase]
    _ = biasSigma p ^ 2 * ((1 - epsilon - epsilon) / (p1 - p0)) := by rw [hslope]
    _ = biasSigma p ^ 2 * (1 - 2 * epsilon) / (p1 - p0) := by ring

/-- Exercise 8.28's quantitative one-function consequence: if the normalized threshold width
is bounded below by `eta`, some interior parameter has uniformly bounded total influence. -/
theorem exists_thresholdInterval_probability_and_influence_le
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (eta : ℝ) (heta : 0 < eta)
    (hwidth : eta * biasVarianceScale (criticalProbability f hf hnonconstant) ≤
      thresholdWidth epsilon hepsilon f hf hnonconstant) :
    ∃ p : Set.Ioo
        (thresholdLowerParameter epsilon hepsilon f hf hnonconstant)
        (thresholdUpperParameter epsilon hepsilon f hf hnonconstant),
      epsilon < biasedMinusProbabilityPolynomial f p.1 ∧
      biasedMinusProbabilityPolynomial f p.1 < 1 - epsilon ∧
      productTotalInfluence
          (biasedSignPMF p.1
            ⟨(biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
                ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩).1.trans p.2.1 |>.le,
             p.2.2.trans
              (biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
                ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩).2 |>.le⟩)
          f.toReal ≤
        (1 - 2 * epsilon) * (4 + 1 / eta) := by
  obtain ⟨p, hpInfluence⟩ :=
    exists_thresholdInterval_influence_eq epsilon hepsilon f hf hnonconstant
  refine ⟨p, ?_, ?_, ?_⟩
  · have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
    have hp0Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
      ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
    have hpIoo : p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hp0Ioo.1.trans p.2.1,
        p.2.2.trans (biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
          ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩).2⟩
    have h := hstrict ⟨hp0Ioo.1.le, hp0Ioo.2.le⟩
      ⟨hpIoo.1.le, hpIoo.2.le⟩ p.2.1
    rw [biasedMinusProbabilityPolynomial_biasedProbabilityLevel] at h
    exact h
  · have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
    have hp1Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
      ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
    have hpIoo : p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
          ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩).1.trans p.2.1,
        p.2.2.trans hp1Ioo.2⟩
    have h := hstrict ⟨hpIoo.1.le, hpIoo.2.le⟩
      ⟨hp1Ioo.1.le, hp1Ioo.2.le⟩ p.2.2
    rw [biasedMinusProbabilityPolynomial_biasedProbabilityLevel] at h
    exact h
  · let p0 := thresholdLowerParameter epsilon hepsilon f hf hnonconstant
    let pc := criticalProbability f hf hnonconstant
    let p1 := thresholdUpperParameter epsilon hepsilon f hf hnonconstant
    let delta := thresholdWidth epsilon hepsilon f hf hnonconstant
    have hp0Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant epsilon
      ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
    have hp1Ioo := biasedProbabilityLevel_mem_Ioo f hf hnonconstant (1 - epsilon)
      ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
    have hpcIoo := criticalProbability_mem_Ioo f hf hnonconstant
    have hpIoo : p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hp0Ioo.1.trans p.2.1, p.2.2.trans hp1Ioo.2⟩
    have horder := thresholdLower_lt_critical_lt_thresholdUpper
      epsilon hepsilon f hf hnonconstant
    have habs : |p.1 - pc| ≤ delta := by
      rw [abs_le]
      constructor
      · dsimp only [delta, pc, p1, p0]
        unfold thresholdWidth
        linarith [p.2.1, p.2.2, horder.1, horder.2]
      · dsimp only [delta, pc, p1, p0]
        unfold thresholdWidth
        linarith [p.2.1, p.2.2, horder.1, horder.2]
    have hscale := biasVarianceScale_le_add_four_mul_abs_sub p.1 pc
      ⟨hpIoo.1.le, hpIoo.2.le⟩ ⟨hpcIoo.1.le, hpcIoo.2.le⟩
    have habsScaled : 4 * |p.1 - pc| ≤ 4 * delta :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    have hscale' : biasVarianceScale p.1 ≤ biasVarianceScale pc + 4 * delta :=
      hscale.trans (add_le_add_right habsScaled (biasVarianceScale pc))
    have hcriticalScale : biasVarianceScale pc ≤ delta / eta := by
      apply (le_div_iff₀ heta).2
      change biasVarianceScale pc * eta ≤ delta
      simpa [mul_comm, pc, delta] using hwidth
    have hscaleFinal : biasVarianceScale p.1 ≤ delta / eta + 4 * delta :=
      hscale'.trans (add_le_add_left hcriticalScale _)
    have hdelta : 0 < delta := by
      exact thresholdWidth_pos epsilon hepsilon f hf hnonconstant
    have hfactor : 0 ≤ 1 - 2 * epsilon := by linarith [hepsilon.2]
    rw [hpInfluence]
    rw [biasSigma_sq p.1 ⟨hpIoo.1.le, hpIoo.2.le⟩]
    apply (div_le_iff₀ hdelta).2
    calc
      biasVarianceScale p.1 * (1 - 2 * epsilon) ≤
          (delta / eta + 4 * delta) * (1 - 2 * epsilon) :=
        mul_le_mul_of_nonneg_right hscaleFinal hfactor
      _ = (1 - 2 * epsilon) * (4 + 1 / eta) * delta := by ring

/-- Recursively select a subsequence, asking the next-choice function to start strictly after
the previously selected index. -/
noncomputable def strictSubsequenceOfNext (next : ℕ → ℕ) : ℕ → ℕ
  | 0 => next 0
  | k + 1 => next (strictSubsequenceOfNext next k + 1)

/-- A nonnegative real sequence that does not tend to zero has a positive lower bound along
a strictly increasing subsequence. -/
theorem exists_pos_le_along_strictMono_of_nonneg_of_not_tendsto_zero
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hnot : ¬Tendsto a atTop (nhds 0)) :
    ∃ eta > 0, ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ k, eta ≤ a (phi k) := by
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨eta, heta, hbad⟩ := hnot
  have hwitness : ∀ N : ℕ, ∃ k ≥ N, eta ≤ a k := by
    intro N
    obtain ⟨k, hkN, hk⟩ := hbad N
    refine ⟨k, hkN, ?_⟩
    have habs : |a k| = a k := abs_of_nonneg (ha k)
    simpa [Real.dist_eq, habs] using hk
  let next (N : ℕ) : ℕ := Classical.choose (hwitness N)
  have next_ge (N : ℕ) : N ≤ next N := (Classical.choose_spec (hwitness N)).1
  have next_good (N : ℕ) : eta ≤ a (next N) :=
    (Classical.choose_spec (hwitness N)).2
  let phi : ℕ → ℕ := strictSubsequenceOfNext next
  have hphiStep (k : ℕ) : phi k < phi (k + 1) := by
    change strictSubsequenceOfNext next k < strictSubsequenceOfNext next (k + 1)
    rw [strictSubsequenceOfNext]
    have hnext := next_ge (strictSubsequenceOfNext next k + 1)
    omega
  have hphi : StrictMono phi := strictMono_nat_of_lt_succ hphiStep
  refine ⟨eta, heta, phi, hphi, ?_⟩
  intro k
  cases k with
  | zero => simpa [phi, strictSubsequenceOfNext] using next_good 0
  | succ k =>
      change eta ≤ a (strictSubsequenceOfNext next (k + 1))
      rw [strictSubsequenceOfNext]
      exact next_good (strictSubsequenceOfNext next k + 1)

/-- Exercise 8.28's normalized threshold-width sequence. -/
noncomputable def normalizedThresholdWidth
    (dimension : ℕ → ℕ)
    (family : ∀ k, BooleanFunction (dimension k))
    (hmonotone : ∀ k, Monotone (family k))
    (hnonconstant : ∀ k, IsNonconstantCubeFunction (family k))
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (k : ℕ) : ℝ :=
  thresholdWidth epsilon hepsilon (family k) (hmonotone k) (hnonconstant k) /
    biasVarianceScale
      (criticalProbability (family k) (hmonotone k) (hnonconstant k))

/-- Exercise 8.28: a family has a sharp threshold when normalized threshold width tends to
zero. -/
def HasSharpThreshold
    (dimension : ℕ → ℕ)
    (family : ∀ k, BooleanFunction (dimension k))
    (hmonotone : ∀ k, Monotone (family k))
    (hnonconstant : ∀ k, IsNonconstantCubeFunction (family k))
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2)) : Prop :=
  Tendsto
    (normalizedThresholdWidth dimension family hmonotone hnonconstant epsilon hepsilon)
    atTop (nhds 0)

/-- Exercise 8.28: coarse threshold is the negation of sharp threshold. -/
def HasCoarseThreshold
    (dimension : ℕ → ℕ)
    (family : ∀ k, BooleanFunction (dimension k))
    (hmonotone : ∀ k, Monotone (family k))
    (hnonconstant : ∀ k, IsNonconstantCubeFunction (family k))
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2)) : Prop :=
  ¬HasSharpThreshold dimension family hmonotone hnonconstant epsilon hepsilon

/-- Exercise 8.28: every coarse-threshold family has an infinite subsequence of interior
parameters at which total influence is bounded by one finite constant. -/
theorem HasCoarseThreshold.exists_boundedInfluence_subsequence
    (dimension : ℕ → ℕ)
    (family : ∀ k, BooleanFunction (dimension k))
    (hmonotone : ∀ k, Monotone (family k))
    (hnonconstant : ∀ k, IsNonconstantCubeFunction (family k))
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hcoarse : HasCoarseThreshold dimension family hmonotone hnonconstant
      epsilon hepsilon) :
    ∃ C : ℝ, ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ parameter : ∀ k, Set.Ioo
          (thresholdLowerParameter epsilon hepsilon (family (phi k))
            (hmonotone (phi k)) (hnonconstant (phi k)))
          (thresholdUpperParameter epsilon hepsilon (family (phi k))
            (hmonotone (phi k)) (hnonconstant (phi k))),
        ∀ k,
          epsilon < biasedMinusProbabilityPolynomial (family (phi k)) (parameter k).1 ∧
          biasedMinusProbabilityPolynomial (family (phi k)) (parameter k).1 < 1 - epsilon ∧
          productTotalInfluence
              (biasedSignPMF (parameter k).1
                ⟨(biasedProbabilityLevel_mem_Ioo (family (phi k)) (hmonotone (phi k))
                    (hnonconstant (phi k)) epsilon
                    ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩).1.trans
                      (parameter k).2.1 |>.le,
                 (parameter k).2.2.trans
                    (biasedProbabilityLevel_mem_Ioo (family (phi k)) (hmonotone (phi k))
                      (hnonconstant (phi k)) (1 - epsilon)
                      ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩).2 |>.le⟩)
              (family (phi k)).toReal ≤ C := by
  let a := normalizedThresholdWidth dimension family hmonotone hnonconstant
    epsilon hepsilon
  have ha : ∀ k, 0 ≤ a k := by
    intro k
    unfold a normalizedThresholdWidth
    have hdelta := thresholdWidth_pos epsilon hepsilon (family k)
      (hmonotone k) (hnonconstant k)
    have hpc := criticalProbability_mem_Ioo (family k) (hmonotone k) (hnonconstant k)
    exact div_nonneg hdelta.le
      (biasVarianceScale_nonneg _ ⟨hpc.1.le, hpc.2.le⟩)
  have hnot : ¬Tendsto a atTop (nhds 0) := by
    exact hcoarse
  obtain ⟨eta, heta, phi, hphi, hetaLower⟩ :=
    exists_pos_le_along_strictMono_of_nonneg_of_not_tendsto_zero a ha hnot
  have hcoarseAt (k : ℕ) :
      eta * biasVarianceScale
          (criticalProbability (family (phi k)) (hmonotone (phi k))
            (hnonconstant (phi k))) ≤
        thresholdWidth epsilon hepsilon (family (phi k))
          (hmonotone (phi k)) (hnonconstant (phi k)) := by
    have hpc := criticalProbability_mem_Ioo (family (phi k))
      (hmonotone (phi k)) (hnonconstant (phi k))
    have hscale : 0 < biasVarianceScale
        (criticalProbability (family (phi k)) (hmonotone (phi k))
          (hnonconstant (phi k))) := by
      unfold biasVarianceScale
      exact mul_pos (mul_pos (by norm_num) hpc.1) (sub_pos.mpr hpc.2)
    have hk := hetaLower k
    unfold a normalizedThresholdWidth at hk
    exact (le_div_iff₀ hscale).1 hk
  let witness (k : ℕ) := Classical.choose
    (exists_thresholdInterval_probability_and_influence_le epsilon hepsilon
      (family (phi k)) (hmonotone (phi k)) (hnonconstant (phi k)) eta heta
      (hcoarseAt k))
  have hwitness (k : ℕ) :
      epsilon < biasedMinusProbabilityPolynomial (family (phi k)) (witness k).1 ∧
      biasedMinusProbabilityPolynomial (family (phi k)) (witness k).1 < 1 - epsilon ∧
      productTotalInfluence
          (biasedSignPMF (witness k).1
            ⟨(biasedProbabilityLevel_mem_Ioo (family (phi k)) (hmonotone (phi k))
                (hnonconstant (phi k)) epsilon
                ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩).1.trans
                  (witness k).2.1 |>.le,
             (witness k).2.2.trans
                (biasedProbabilityLevel_mem_Ioo (family (phi k)) (hmonotone (phi k))
                  (hnonconstant (phi k)) (1 - epsilon)
                  ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩).2 |>.le⟩)
          (family (phi k)).toReal ≤
        (1 - 2 * epsilon) * (4 + 1 / eta) :=
    Classical.choose_spec
      (exists_thresholdInterval_probability_and_influence_le epsilon hepsilon
        (family (phi k)) (hmonotone (phi k)) (hnonconstant (phi k)) eta heta
        (hcoarseAt k))
  exact ⟨(1 - 2 * epsilon) * (4 + 1 / eta), phi, hphi, witness, hwitness⟩

end FABL
