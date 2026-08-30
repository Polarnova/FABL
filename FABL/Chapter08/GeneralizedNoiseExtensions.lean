/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas

/-!
# Uniform product-noise extensions

Book item: Exercise 8.12.

For a uniform alphabet of size `m`, the retain-or-resample kernel extends
from nonnegative correlation to `ρ ≥ -1/(m-1)`.  At the lower endpoint it
resamples uniformly from all symbols different from the input.
-/

open Finset Set
open scoped BigOperators

@[expose] public section

namespace FABL

/-- Exercise 8.12's point mass for one coordinate of a uniform `m`-symbol alphabet. -/
noncomputable def uniformExtendedNoiseMass
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ρ : ℝ) (x y : Ω) : ℝ :=
  if y = x then
    (1 + ((Fintype.card Ω - 1 : ℕ) : ℝ) * ρ) / Fintype.card Ω
  else
    (1 - ρ) / Fintype.card Ω

private theorem card_sub_one_cast_pos
    {Ω : Type*} [Fintype Ω] (hm : 2 ≤ Fintype.card Ω) :
    0 < ((Fintype.card Ω - 1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hm))

private theorem card_cast_pos
    {Ω : Type*} [Fintype Ω] (hm : 2 ≤ Fintype.card Ω) :
    0 < (Fintype.card Ω : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by norm_num) hm)

private theorem card_cast_eq_sub_one_add_one
    {Ω : Type*} [Fintype Ω] (hm : 2 ≤ Fintype.card Ω) :
    (Fintype.card Ω : ℝ) = ((Fintype.card Ω - 1 : ℕ) : ℝ) + 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω)]
  norm_num

/-- Every extended one-coordinate mass is nonnegative on the sharp interval. -/
theorem uniformExtendedNoiseMass_nonneg
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hm : 2 ≤ Fintype.card Ω)
    (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) :
    0 ≤ uniformExtendedNoiseMass ρ x y := by
  classical
  unfold uniformExtendedNoiseMass
  split_ifs
  · apply div_nonneg
    · have hk := card_sub_one_cast_pos (Ω := Ω) hm
      have hmul := mul_le_mul_of_nonneg_left hlower hk.le
      have hcancel :
          ((Fintype.card Ω - 1 : ℕ) : ℝ) *
              -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ = -1 := by
        rw [mul_neg, mul_inv_cancel₀ (ne_of_gt hk)]
      rw [hcancel] at hmul
      linarith
    · exact (card_cast_pos (Ω := Ω) hm).le
  · exact div_nonneg (sub_nonneg.mpr hupper) (card_cast_pos (Ω := Ω) hm).le

/-- The real masses of the extended coordinate kernel sum to one. -/
theorem sum_uniformExtendedNoiseMass
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ) (x : Ω) :
    ∑ y, uniformExtendedNoiseMass ρ x y = 1 := by
  classical
  let self : ℝ :=
    (1 + ((Fintype.card Ω - 1 : ℕ) : ℝ) * ρ) / Fintype.card Ω
  let other : ℝ := (1 - ρ) / Fintype.card Ω
  have hfun : (fun y : Ω ↦ uniformExtendedNoiseMass ρ x y) =
      fun y ↦ other + if y = x then self - other else 0 := by
    funext y
    by_cases hy : y = x <;> simp [uniformExtendedNoiseMass, self, other, hy]
  rw [hfun, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.sum_ite_eq']
  dsimp [self, other]
  have hmpos := card_cast_pos (Ω := Ω) hm
  have hcard := card_cast_eq_sub_one_add_one (Ω := Ω) hm
  field_simp [ne_of_gt hmpos]
  rw [hcard]
  ring

/-- The nonnegative real masses as `NNReal`s. -/
noncomputable def uniformExtendedNoiseMassNNReal
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) : NNReal :=
  ⟨uniformExtendedNoiseMass ρ x y,
    uniformExtendedNoiseMass_nonneg hm ρ hlower hupper x y⟩

/-- Exercise 8.12: the extended one-coordinate probability kernel. -/
noncomputable def uniformExtendedCoordinateNoisePMF
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x : Ω) : PMF Ω := by
  classical
  refine PMF.ofFintype
    (fun y ↦ (uniformExtendedNoiseMassNNReal hm ρ hlower hupper x y : ENNReal)) ?_
  have hsumNN :
      ∑ y, uniformExtendedNoiseMassNNReal hm ρ hlower hupper x y = (1 : NNReal) := by
    apply NNReal.eq
    push_cast
    change (∑ y, uniformExtendedNoiseMass ρ x y) = 1
    exact sum_uniformExtendedNoiseMass hm ρ x
  exact_mod_cast hsumNN

@[simp] theorem uniformExtendedCoordinateNoisePMF_apply_toReal
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) :
    ((uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x y).toReal : ℝ) =
      uniformExtendedNoiseMass ρ x y := by
  change
    (((uniformExtendedNoiseMassNNReal hm ρ hlower hupper x y : NNReal) : ENNReal).toReal : ℝ) =
      _
  rfl

/-- The extended coordinate kernel is symmetric in its endpoints. -/
theorem uniformExtendedCoordinateNoisePMF_apply_comm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) :
    uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x y =
      uniformExtendedCoordinateNoisePMF hm ρ hlower hupper y x := by
  rw [← ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp [uniformExtendedNoiseMass, eq_comm]

/-- The self-transition mass is `ρ + (1-ρ)/m`. -/
theorem uniformExtendedNoiseMass_self
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hm : 2 ≤ Fintype.card Ω)
    (ρ : ℝ) (x : Ω) :
    uniformExtendedNoiseMass ρ x x =
      ρ + (1 - ρ) / Fintype.card Ω := by
  simp only [uniformExtendedNoiseMass, if_pos]
  have hmpos := card_cast_pos (Ω := Ω) hm
  have hcard := card_cast_eq_sub_one_add_one (Ω := Ω) hm
  field_simp [ne_of_gt hmpos]
  rw [hcard]
  ring

/-- Every off-diagonal transition has mass `(1-ρ)/m`. -/
theorem uniformExtendedNoiseMass_of_ne
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ρ : ℝ) {x y : Ω} (hxy : y ≠ x) :
    uniformExtendedNoiseMass ρ x y = (1 - ρ) / Fintype.card Ω := by
  simp [uniformExtendedNoiseMass, hxy]

/-- At the sharp negative endpoint, the input symbol has mass zero and every other symbol has
mass `1/(m-1)`. -/
theorem uniformExtendedNoiseMass_lowerEndpoint
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (x y : Ω) :
    uniformExtendedNoiseMass
        (-(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹) x y =
      if y = x then 0 else (((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ := by
  classical
  have hk := card_sub_one_cast_pos (Ω := Ω) hm
  have hmpos := card_cast_pos (Ω := Ω) hm
  have hcard := card_cast_eq_sub_one_add_one (Ω := Ω) hm
  by_cases hy : y = x
  · rw [uniformExtendedNoiseMass]
    simp only [if_pos hy]
    apply div_eq_zero_iff.mpr
    left
    rw [mul_neg, mul_inv_cancel₀ (ne_of_gt hk)]
    ring
  · rw [uniformExtendedNoiseMass]
    simp only [if_neg hy]
    field_simp [ne_of_gt hk, ne_of_gt hmpos]
    rw [hcard]
    ring

/-- The joint law obtained from a uniform first symbol and the extended coordinate kernel. -/
noncomputable def uniformExtendedCorrelatedPairPMF
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) : PMF (Ω × Ω) :=
  (uniformPMF Ω).bind fun x ↦
    (uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x).map fun y ↦ (x, y)

theorem uniformExtendedCorrelatedPairPMF_apply
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) :
    uniformExtendedCorrelatedPairPMF hm ρ hlower hupper (x, y) =
      uniformPMF Ω x * uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x y := by
  classical
  simp only [uniformExtendedCorrelatedPairPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy
      simp [Ne.symm hzy]
    · simp
  · intro z _ hzx
    simp [Ne.symm hzx]
  · simp

/-- Exercise 8.12: exchanging the endpoints preserves the joint law. -/
theorem uniformExtendedCorrelatedPairPMF_apply_swap
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x y : Ω) :
    uniformExtendedCorrelatedPairPMF hm ρ hlower hupper (x, y) =
      uniformExtendedCorrelatedPairPMF hm ρ hlower hupper (y, x) := by
  rw [uniformExtendedCorrelatedPairPMF_apply,
    uniformExtendedCorrelatedPairPMF_apply,
    uniformExtendedCoordinateNoisePMF_apply_comm]
  simp [uniformPMF, PMF.uniformOfFintype_apply]

/-- The extended mass is the usual `ρ` point mass plus uniform resampling. -/
theorem uniformExtendedNoiseMass_eq_affine
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ) (x y : Ω) :
    uniformExtendedNoiseMass ρ x y =
      ρ * (if y = x then 1 else 0) + (1 - ρ) / Fintype.card Ω := by
  by_cases hy : y = x
  · subst y
    rw [uniformExtendedNoiseMass_self hm]
    simp
  · rw [uniformExtendedNoiseMass_of_ne ρ hy]
    simp [hy]

/-- Expectation under the extended kernel is `ρ f(x) + (1-ρ) 𝔼[f]`. -/
theorem pmfExpectation_uniformExtendedCoordinateNoisePMF
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x : Ω) (f : Ω → ℝ) :
    pmfExpectation (uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x) f =
      ρ * f x + (1 - ρ) * (𝔼 y, f y) := by
  classical
  unfold pmfExpectation
  simp_rw [uniformExtendedCoordinateNoisePMF_apply_toReal,
    uniformExtendedNoiseMass_eq_affine hm]
  rw [show (fun y : Ω ↦
      (ρ * (if y = x then 1 else 0) + (1 - ρ) / Fintype.card Ω) * f y) =
      fun y ↦ ρ * (if y = x then f y else 0) +
        ((1 - ρ) / Fintype.card Ω) * f y by
    funext y
    split_ifs <;> ring]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_ite_eq',
    ← Finset.mul_sum]
  rw [Fintype.expect_eq_sum_div_card]
  ring

/-- A uniform single-site Fourier basis is an eigenbasis of the extended kernel. -/
theorem FiniteFourierBasis.pmfExpectation_uniformExtendedCoordinateNoisePMF_basis
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω (uniformPMF Ω) ι)
    (hm : 2 ≤ Fintype.card Ω) (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x : Ω) (a : ι) :
    pmfExpectation (uniformExtendedCoordinateNoisePMF hm ρ hlower hupper x) (B.basis a) =
      if a = B.zeroIndex then 1 else ρ * B.basis a x := by
  rw [pmfExpectation_uniformExtendedCoordinateNoisePMF,
    ← pmfExpectation_uniformPMF_eq_expect, B.expect_basis]
  by_cases ha : a = B.zeroIndex
  · subst a
    simp [B.basis_zero]
  · simp [ha]

/-- Independent coordinatewise extended noise on a uniform product space. -/
noncomputable def uniformExtendedProductNoiseKernel
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) {n : ℕ} (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x : Fin n → Ω) : PMF (Fin n → Ω) :=
  independentProductPMF fun i ↦
    uniformExtendedCoordinateNoisePMF hm ρ hlower hupper (x i)

/-- Exercise 8.12: product Fourier functions retain the eigenvalue `ρ ^ #α` throughout the
sharp negative-correlation interval. -/
theorem FiniteFourierBasis.pmfExpectation_uniformExtendedProductNoiseKernel_productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω (uniformPMF Ω) ι)
    (hm : 2 ≤ Fintype.card Ω) {n : ℕ} (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (x : Fin n → Ω) (a : MultiIndex n ι) :
    pmfExpectation (uniformExtendedProductNoiseKernel hm ρ hlower hupper x)
        (B.productFunction a) =
      ρ ^ multiIndexOrder B.zeroIndex a * B.productFunction a x := by
  classical
  rw [uniformExtendedProductNoiseKernel]
  change pmfExpectation
      (independentProductPMF fun i ↦
        uniformExtendedCoordinateNoisePMF hm ρ hlower hupper (x i))
      (fun y ↦ ∏ i, B.basis (a i) (y i)) = _
  rw [pmfExpectation_independentProductPMF_prod]
  simp_rw [B.pmfExpectation_uniformExtendedCoordinateNoisePMF_basis hm ρ hlower hupper]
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

/-- The product-space operator associated with the extended kernel. -/
noncomputable def uniformExtendedProductNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (hm : 2 ≤ Fintype.card Ω) {n : ℕ} (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (f : ProductL2 Ω n) : ProductL2 Ω n :=
  fun x ↦ pmfExpectation (uniformExtendedProductNoiseKernel hm ρ hlower hupper x) f

/-- Exercise 8.12: the full product operator has the same Fourier multiplier formula for
negative correlation. -/
theorem FiniteFourierBasis.uniformExtendedProductNoiseOperator_fourier_expansion
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω (uniformPMF Ω) ι)
    (hm : 2 ≤ Fintype.card Ω) {n : ℕ} (ρ : ℝ)
    (hlower : -(((Fintype.card Ω - 1 : ℕ) : ℝ))⁻¹ ≤ ρ)
    (hupper : ρ ≤ 1) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    uniformExtendedProductNoiseOperator hm ρ hlower hupper f x =
      ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
        B.fourierCoeff f a * B.productFunction a x := by
  classical
  unfold uniformExtendedProductNoiseOperator
  calc
    pmfExpectation (uniformExtendedProductNoiseKernel hm ρ hlower hupper x) f =
        pmfExpectation (uniformExtendedProductNoiseKernel hm ρ hlower hupper x)
          (fun y ↦ ∑ a, B.fourierCoeff f a * B.productFunction a y) := by
      apply congrArg (pmfExpectation
        (uniformExtendedProductNoiseKernel hm ρ hlower hupper x))
      funext y
      exact B.fourier_expansion f y
    _ = ∑ a, pmfExpectation (uniformExtendedProductNoiseKernel hm ρ hlower hupper x)
        (fun y ↦ B.fourierCoeff f a * B.productFunction a y) := by
      rw [pmfExpectation_sum]
    _ = ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
        B.fourierCoeff f a * B.productFunction a x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pmfExpectation_const_mul,
        B.pmfExpectation_uniformExtendedProductNoiseKernel_productFunction
          hm ρ hlower hupper]
      ring

end FABL
