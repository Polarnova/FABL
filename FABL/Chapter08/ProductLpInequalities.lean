/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Product-space Lp inequalities

Book items: Exercises 8.10 and 8.11(d).
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Probability mass on the value `1` of a sign-range real random variable. -/
noncomputable def pmfSignPlusMass
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) : ℝ :=
  pmfExpectation π fun x ↦ if f x = 1 then 1 else 0

/-- Probability mass on the value `-1` of a sign-range real random variable. -/
noncomputable def pmfSignMinusMass
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) : ℝ :=
  pmfExpectation π fun x ↦ if f x = -1 then 1 else 0

theorem pmfSignPlusMass_nonneg
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) :
    0 ≤ pmfSignPlusMass π f := by
  unfold pmfSignPlusMass
  exact pmfExpectation_nonneg π fun x ↦ by split <;> norm_num

theorem pmfSignMinusMass_nonneg
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) :
    0 ≤ pmfSignMinusMass π f := by
  unfold pmfSignMinusMass
  exact pmfExpectation_nonneg π fun x ↦ by split <;> norm_num

theorem pmfSignPlusMass_add_minus
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfSignPlusMass π f + pmfSignMinusMass π f = 1 := by
  unfold pmfSignPlusMass pmfSignMinusMass
  rw [← pmfExpectation_add]
  rw [show (fun x ↦ (if f x = 1 then (1 : ℝ) else 0) +
      (if f x = -1 then 1 else 0)) = fun _ ↦ (1 : ℝ) by
    funext x
    rcases hf x with hx | hx <;> simp [hx] <;> norm_num,
    pmfExpectation_const]

theorem pmfExpectation_eq_signPlusMass_sub_minus
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π f = pmfSignPlusMass π f - pmfSignMinusMass π f := by
  unfold pmfSignPlusMass pmfSignMinusMass
  rw [← pmfExpectation_sub_general]
  apply congrArg (pmfExpectation π)
  funext x
  rcases hf x with hx | hx <;> simp [hx] <;> norm_num

/-- Exact centered absolute moment of a sign-range random variable. -/
theorem pmfExpectation_abs_sub_mean_rpow
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) (p : ℝ) :
    pmfExpectation π (fun x ↦ |f x - pmfExpectation π f| ^ p) =
      pmfSignPlusMass π f * (2 * pmfSignMinusMass π f) ^ p +
        pmfSignMinusMass π f * (2 * pmfSignPlusMass π f) ^ p := by
  let a := pmfSignPlusMass π f
  let b := pmfSignMinusMass π f
  have ha : 0 ≤ a := pmfSignPlusMass_nonneg π f
  have hb : 0 ≤ b := pmfSignMinusMass_nonneg π f
  have hab : a + b = 1 := pmfSignPlusMass_add_minus π hf
  have hm : pmfExpectation π f = a - b :=
    pmfExpectation_eq_signPlusMass_sub_minus π hf
  have hone : 1 - (a - b) = 2 * b := by linarith
  have hneg : -1 - (a - b) = -(2 * a) := by linarith
  have hpoint :
      (fun x ↦ |f x - pmfExpectation π f| ^ p) =
        (fun x ↦
          (if f x = 1 then (1 : ℝ) else 0) * (2 * b) ^ p +
          (if f x = -1 then (1 : ℝ) else 0) * (2 * a) ^ p) := by
    funext x
    rcases hf x with hx | hx
    · rw [hx, hm, hneg]
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by norm_num) ha)]
      norm_num
    · rw [hx, hm, hone]
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hb)]
      norm_num
  rw [hpoint, pmfExpectation_add, pmfExpectation_mul_const,
    pmfExpectation_mul_const]
  rfl

/-- Conditional variance of a sign-range variable in terms of its two masses. -/
theorem pmfExpectation_sq_sub_mean
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) :
    pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) =
      4 * pmfSignPlusMass π f * pmfSignMinusMass π f := by
  have h := pmfExpectation_abs_sub_mean_rpow π hf 2
  simp only [Real.rpow_two, sq_abs] at h
  have hab := pmfSignPlusMass_add_minus π hf
  calc
    pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) =
        pmfSignPlusMass π f * (2 * pmfSignMinusMass π f) ^ 2 +
          pmfSignMinusMass π f * (2 * pmfSignPlusMass π f) ^ 2 := h
    _ = 4 * pmfSignPlusMass π f * pmfSignMinusMass π f *
        (pmfSignPlusMass π f + pmfSignMinusMass π f) := by ring
    _ = 4 * pmfSignPlusMass π f * pmfSignMinusMass π f := by rw [hab]; ring

/-- The midpoint-concavity estimate used for centered sign moments. -/
theorem two_rpow_sub_one_mul_add_rpow_le_one
    (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) ≤ 1 := by
  have hj := (Real.concaveOn_rpow hr0 hr1).2
    (show a ∈ Set.Ici (0 : ℝ) by exact ha)
    (show b ∈ Set.Ici (0 : ℝ) by exact hb)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 1 / 2 := by
    simp only [smul_eq_mul]
    linarith
  rw [hmid] at hj
  have hsum : a ^ r + b ^ r ≤ 2 * (1 / 2 : ℝ) ^ r := by
    norm_num only [smul_eq_mul] at hj
    linarith
  have hhalf : (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-r) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
  have hid :
      (2 : ℝ) ^ (r - 1) * (2 * (1 / 2 : ℝ) ^ r) = 1 := by
    rw [hhalf]
    calc
      (2 : ℝ) ^ (r - 1) * (2 * (2 : ℝ) ^ (-r)) =
          ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ (-r)) * 2 := by ring
      _ = (2 : ℝ) ^ ((r - 1) + (-r)) * 2 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = 1 := by
        rw [show (r - 1) + (-r) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        norm_num
  calc
    (2 : ℝ) ^ (r - 1) * (a ^ r + b ^ r) ≤
        (2 : ℝ) ^ (r - 1) * (2 * (1 / 2 : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ = 1 := hid

/-- For exponents between one and two, every centered sign-range absolute moment is bounded by
its variance. -/
theorem pmfExpectation_abs_sub_mean_rpow_le_sq
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    pmfExpectation π (fun x ↦ |f x - pmfExpectation π f| ^ p) ≤
      pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) := by
  let a := pmfSignPlusMass π f
  let b := pmfSignMinusMass π f
  have ha : 0 ≤ a := pmfSignPlusMass_nonneg π f
  have hb : 0 ≤ b := pmfSignMinusMass_nonneg π f
  have hab : a + b = 1 := pmfSignPlusMass_add_minus π hf
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  rw [pmfExpectation_abs_sub_mean_rpow π hf p,
    pmfExpectation_sq_sub_mean π hf]
  change a * (2 * b) ^ p + b * (2 * a) ^ p ≤ 4 * a * b
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]
    norm_num [Real.zero_rpow hp0.ne']
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    rw [hb0, ha1]
    norm_num [Real.zero_rpow hp0.ne']
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hfactor :
      (2 : ℝ) ^ (p - 2) * (a ^ (p - 1) + b ^ (p - 1)) ≤ 1 := by
    have h := two_rpow_sub_one_mul_add_rpow_le_one a b (p - 1)
      ha hb hab (by linarith) (by linarith)
    have hexp : p - 1 - 1 = p - 2 := by ring
    rw [hexp] at h
    exact h
  have hpowTwo : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ (p - 2) := by
    calc
      (2 : ℝ) ^ p = (2 : ℝ) ^ ((p - 2) + 2) := by congr 1; ring
      _ = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = 4 * (2 : ℝ) ^ (p - 2) := by norm_num; ring
  have hapow : a ^ p = a * a ^ (p - 1) := by
    calc
      a ^ p = a ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
      _ = a ^ (1 : ℝ) * a ^ (p - 1) := by rw [Real.rpow_add hapos]
      _ = a * a ^ (p - 1) := by rw [Real.rpow_one]
  have hbpow : b ^ p = b * b ^ (p - 1) := by
    calc
      b ^ p = b ^ ((1 : ℝ) + (p - 1)) := by congr 1; ring
      _ = b ^ (1 : ℝ) * b ^ (p - 1) := by rw [Real.rpow_add hbpos]
      _ = b * b ^ (p - 1) := by rw [Real.rpow_one]
  have hrewrite :
      a * (2 * b) ^ p + b * (2 * a) ^ p =
        (4 * a * b) *
          ((2 : ℝ) ^ (p - 2) * (a ^ (p - 1) + b ^ (p - 1))) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hb,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha,
      hpowTwo, hapow, hbpow]
    ring
  rw [hrewrite]
  exact (mul_le_mul_of_nonneg_left hfactor
    (mul_nonneg (mul_nonneg (by norm_num) ha) hb)).trans_eq (mul_one _)

/-- Above exponent two, a variable bounded in absolute value by two has its `p`th power
controlled by `2^p` times its square. -/
theorem abs_rpow_le_two_rpow_mul_sq
    (z p : ℝ) (hz : |z| ≤ 2) (hp : 2 ≤ p) :
    |z| ^ p ≤ (2 : ℝ) ^ p * z ^ 2 := by
  let a := |z|
  have ha : 0 ≤ a := abs_nonneg z
  by_cases ha0 : a = 0
  · have hz0 : z = 0 := abs_eq_zero.mp ha0
    rw [hz0, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    norm_num
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hexp : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hbase : a ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) :=
    Real.rpow_le_rpow ha hz hexp
  have htwo : (2 : ℝ) ^ (p - 2) ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow : a ^ p = (a ^ (2 : ℕ)) * a ^ (p - 2) := by
    calc
      a ^ p = a ^ ((2 : ℝ) + (p - 2)) :=
        congrArg (fun q : ℝ ↦ a ^ q) (by ring)
      _ = a ^ (2 : ℝ) * a ^ (p - 2) := Real.rpow_add hapos 2 (p - 2)
      _ = (a ^ (2 : ℕ)) * a ^ (p - 2) := by rw [Real.rpow_two]
  rw [hpow]
  have haSq : a ^ 2 = z ^ 2 := by
    dsimp [a]
    exact sq_abs z
  rw [haSq]
  exact (mul_le_mul_of_nonneg_left (hbase.trans htwo) (sq_nonneg z)).trans_eq
    (mul_comm _ _)

/-- Coarse all-`p` centered-moment estimate from Exercise 8.10. -/
theorem pmfExpectation_abs_sub_mean_rpow_le_two_rpow_mul_sq
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {f : Ω → ℝ}
    (hf : HasSignRange f) (p : ℝ) (hp : 1 ≤ p) :
    pmfExpectation π (fun x ↦ |f x - pmfExpectation π f| ^ p) ≤
      (2 : ℝ) ^ p *
        pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) := by
  by_cases hp2 : p ≤ 2
  · have hsharp := pmfExpectation_abs_sub_mean_rpow_le_sq π hf p hp hp2
    have hvariance :
        0 ≤ pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) :=
      pmfExpectation_nonneg π fun x ↦ sq_nonneg _
    exact hsharp.trans <| by
      nth_rewrite 1 [← one_mul
        (pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2))]
      exact mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (by norm_num) (zero_le_one.trans hp)) hvariance
  · have hp2' : 2 ≤ p := le_of_not_ge hp2
    have hm := pmfExpectation_mem_Icc_of_hasSignRange π hf
    calc
      pmfExpectation π (fun x ↦ |f x - pmfExpectation π f| ^ p) ≤
          pmfExpectation π
            (fun x ↦ (2 : ℝ) ^ p * (f x - pmfExpectation π f) ^ 2) := by
        apply pmfExpectation_mono
        intro x
        have hbound : |f x - pmfExpectation π f| ≤ 2 := by
          rcases hf x with hx | hx <;> rw [hx] <;>
            exact abs_le.mpr ⟨by linarith [hm.1, hm.2], by linarith [hm.1, hm.2]⟩
        exact abs_rpow_le_two_rpow_mul_sq _ p hbound hp2'
      _ = (2 : ℝ) ^ p *
          pmfExpectation π (fun x ↦ (f x - pmfExpectation π f) ^ 2) := by
        rw [pmfExpectation_const_mul]

/-- The conditional centered absolute `p`th moment in one coordinate. -/
noncomputable def coordinateConditionalAbsMoment
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (p : ℝ) (f : ProductL2 Ω n) (i : Fin n) (x : Fin n → Ω) : ℝ :=
  let m := pmfExpectation π (fun ω ↦ f (replaceCoordinate x i ω))
  pmfExpectation π fun ω ↦ |f (replaceCoordinate x i ω) - m| ^ p

/-- The conditional absolute moment is the coordinate projection of the absolute Laplacian
power. -/
theorem coordinateConditionalAbsMoment_eq_coordinateProjection
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (p : ℝ) (f : ProductL2 Ω n) (i : Fin n) (x : Fin n → Ω) :
    coordinateConditionalAbsMoment π p f i x =
      coordinateProjection π i
        (fun z ↦ |productCoordinateLaplacian π i f z| ^ p) x := by
  rw [coordinateConditionalAbsMoment, coordinateProjection_apply]
  simp only [productCoordinateLaplacian, Pi.sub_apply]
  have hm : pmfExpectation π (fun ω ↦ f (replaceCoordinate x i ω)) =
      coordinateProjection π i f x := by
    rw [← coordinateProjection_apply]
  rw [hm]
  apply congrArg (pmfExpectation π)
  funext ω
  rw [coordinateProjection_replaceCoordinate]

/-- Global absolute Laplacian moment is the mean conditional moment. -/
theorem FiniteFourierBasis.productMean_abs_laplacian_rpow_eq_conditional
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (p : ℝ) (f : ProductL2 Ω n) (i : Fin n) :
    productMean π (fun x ↦ |productCoordinateLaplacian π i f x| ^ p) =
      productMean π (coordinateConditionalAbsMoment π p f i) := by
  rw [show coordinateConditionalAbsMoment π p f i =
      coordinateProjection π i
        (fun x ↦ |productCoordinateLaplacian π i f x| ^ p) by
    funext x
    exact coordinateConditionalAbsMoment_eq_coordinateProjection π p f i x]
  exact (B.productMean_projectOnCoordinates (Finset.univ.erase i) _).symm

/-- Exercise 8.10's sharp conditional-moment estimate for `1 ≤ p ≤ 2`. -/
theorem FiniteFourierBasis.productMean_abs_laplacian_rpow_le_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (i : Fin n) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    productMean π (fun x ↦ |productCoordinateLaplacian π i f x| ^ p) ≤
      productInfluence π f i := by
  rw [B.productMean_abs_laplacian_rpow_eq_conditional]
  rw [B.productInfluence_eq_expect_coordinateConditionalVariance]
  unfold productMean
  apply pmfExpectation_mono
  intro x
  let g : Ω → ℝ := fun ω ↦ f (replaceCoordinate x i ω)
  have hg : HasSignRange g := fun ω ↦ hf _
  simpa [coordinateConditionalAbsMoment, coordinateConditionalVariance, g] using
    pmfExpectation_abs_sub_mean_rpow_le_sq π hg p hp1 hp2

/-- Exercise 8.10's coarse centered-moment estimate for every `p ≥ 1`. -/
theorem FiniteFourierBasis.productMean_abs_laplacian_rpow_le_two_rpow_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (i : Fin n) (p : ℝ) (hp : 1 ≤ p) :
    productMean π (fun x ↦ |productCoordinateLaplacian π i f x| ^ p) ≤
      (2 : ℝ) ^ p * productInfluence π f i := by
  rw [B.productMean_abs_laplacian_rpow_eq_conditional]
  rw [B.productInfluence_eq_expect_coordinateConditionalVariance]
  unfold productMean
  rw [← pmfExpectation_const_mul]
  apply pmfExpectation_mono
  intro x
  let g : Ω → ℝ := fun ω ↦ f (replaceCoordinate x i ω)
  have hg : HasSignRange g := fun ω ↦ hf _
  simpa [coordinateConditionalAbsMoment, coordinateConditionalVariance, g] using
    pmfExpectation_abs_sub_mean_rpow_le_two_rpow_mul_sq π hg p hp

/-- Product `L^p` quantities are nonnegative. -/
theorem productLpNorm_nonneg
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (p : ℝ) (f : ProductL2 Ω n) :
    0 ≤ productLpNorm π n p f := by
  unfold productLpNorm pmfLpNorm
  exact Real.rpow_nonneg
    (pmfExpectation_nonneg _ fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) _

/-- Raising a positive-exponent product `L^p` quantity back to `p` recovers its moment. -/
theorem productLpNorm_rpow_eq_productMean_abs_rpow
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (p : ℝ) (hp : 0 < p) (f : ProductL2 Ω n) :
    (productLpNorm π n p f) ^ p = productMean π (fun x ↦ |f x| ^ p) := by
  have hmoment : 0 ≤ productMean π (fun x ↦ |f x| ^ p) := by
    unfold productMean
    exact pmfExpectation_nonneg _ fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p
  unfold productLpNorm pmfLpNorm productMean
  change Real.rpow
      (Real.rpow (pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ Real.rpow |f x| p)) p⁻¹) p =
    pmfExpectation (productProbabilityPMF π n) (fun x ↦ Real.rpow |f x| p)
  calc
    Real.rpow
        (Real.rpow (pmfExpectation (productProbabilityPMF π n)
          (fun x ↦ Real.rpow |f x| p)) p⁻¹) p =
        Real.rpow (pmfExpectation (productProbabilityPMF π n)
          (fun x ↦ Real.rpow |f x| p)) (p⁻¹ * p) :=
      (Real.rpow_mul hmoment p⁻¹ p).symm
    _ = pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ Real.rpow |f x| p) := by
      rw [inv_mul_cancel₀ hp.ne']
      exact Real.rpow_one _

/-- Exercise 8.10 in the book's norm-power notation, for every `p ≥ 1`. -/
theorem FiniteFourierBasis.productLpNorm_laplacian_rpow_le_two_rpow_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (i : Fin n) (p : ℝ) (hp : 1 ≤ p) :
    (productLpNorm π n p (productCoordinateLaplacian π i f)) ^ p ≤
      (2 : ℝ) ^ p * productInfluence π f i := by
  rw [productLpNorm_rpow_eq_productMean_abs_rpow π n p
    (zero_lt_one.trans_le hp)]
  exact B.productMean_abs_laplacian_rpow_le_two_rpow_influence hf i p hp

/-- Exercise 8.10's sharper norm-power estimate for `1 ≤ p ≤ 2`. -/
theorem FiniteFourierBasis.productLpNorm_laplacian_rpow_le_influence
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : HasSignRange f)
    (i : Fin n) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (productLpNorm π n p (productCoordinateLaplacian π i f)) ^ p ≤
      productInfluence π f i := by
  rw [productLpNorm_rpow_eq_productMean_abs_rpow π n p
    (zero_lt_one.trans_le hp1)]
  exact B.productMean_abs_laplacian_rpow_le_influence hf i p hp1 hp2

/-! ## Exercise 8.11(d): anisotropic noise is an Lp contraction -/

/-- Finite Jensen inequality for the convex function `t ↦ t^p`, combined with the triangle
inequality for a PMF expectation. -/
theorem abs_pmfExpectation_rpow_le
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (p : ℝ) (hp : 1 ≤ p)
    (f : Ω → ℝ) :
    |pmfExpectation π f| ^ p ≤ pmfExpectation π (fun x ↦ |f x| ^ p) := by
  have habs : |pmfExpectation π f| ≤ pmfExpectation π (fun x ↦ |f x|) := by
    unfold pmfExpectation
    calc
      |∑ x, (π x).toReal * f x| ≤ ∑ x, |(π x).toReal * f x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, (π x).toReal * |f x| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hmono : |pmfExpectation π f| ^ p ≤
      (pmfExpectation π (fun x ↦ |f x|)) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hp)
  have hjensen := (convexOn_rpow hp).map_sum_le
    (t := (Finset.univ : Finset Ω))
    (w := fun x ↦ (π x).toReal)
    (p := fun x ↦ |f x|)
    (fun x _ ↦ ENNReal.toReal_nonneg)
    (by
      simpa [pmfExpectation] using pmfExpectation_const_one π)
    (fun x _ ↦ abs_nonneg (f x))
  have hjensen' :
      (pmfExpectation π (fun x ↦ |f x|)) ^ p ≤
        pmfExpectation π (fun x ↦ |f x| ^ p) := by
    simpa [pmfExpectation, smul_eq_mul] using hjensen
  exact hmono.trans hjensen'

/-- Independent coordinatewise noise with a separate parameter in every coordinate. -/
noncomputable def anisotropicProductNoiseKernel
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Ω) : PMF (Fin n → Ω) :=
  independentProductPMF fun i ↦ productCoordinateNoisePMF π (rho i) (hrho i) (x i)

/-- A product Fourier basis vector is an eigenfunction of anisotropic noise. -/
theorem FiniteFourierBasis.pmfExpectation_anisotropicProductNoiseKernel_productFunction
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Ω) (a : MultiIndex n ι) :
    pmfExpectation (anisotropicProductNoiseKernel π rho hrho x)
        (B.productFunction a) =
      (∏ i, if a i = B.zeroIndex then 1 else rho i) * B.productFunction a x := by
  classical
  rw [anisotropicProductNoiseKernel]
  change pmfExpectation
      (independentProductPMF fun i ↦ productCoordinateNoisePMF π (rho i) (hrho i) (x i))
      (fun y ↦ ∏ i, B.basis (a i) (y i)) = _
  rw [pmfExpectation_independentProductPMF_prod
    (fun i : Fin n ↦ productCoordinateNoisePMF π (rho i) (hrho i) (x i))
    (fun i y ↦ B.basis (a i) y)]
  simp_rw [B.pmfExpectation_productCoordinateNoisePMF_basis]
  calc
    (∏ i, if a i = B.zeroIndex then 1 else rho i * B.basis (a i) (x i)) =
        ∏ i, (if a i = B.zeroIndex then 1 else rho i) * B.basis (a i) (x i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hai : a i = B.zeroIndex
      · simp [hai, B.basis_zero]
      · simp [hai]
    _ = (∏ i, if a i = B.zeroIndex then 1 else rho i) *
        ∏ i, B.basis (a i) (x i) := Finset.prod_mul_distrib

/-- The spectral anisotropic operator is exactly expectation against its product kernel. -/
theorem FiniteFourierBasis.anisotropicProductNoiseOperator_apply_eq_pmfExpectation
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (x : Fin n → Ω) :
    anisotropicProductNoiseOperator B rho f x =
      pmfExpectation (anisotropicProductNoiseKernel π rho hrho x) f := by
  classical
  symm
  calc
    pmfExpectation (anisotropicProductNoiseKernel π rho hrho x) f =
        pmfExpectation (anisotropicProductNoiseKernel π rho hrho x)
          (fun y ↦ ∑ a, B.fourierCoeff f a * B.productFunction a y) := by
      apply congrArg (pmfExpectation (anisotropicProductNoiseKernel π rho hrho x))
      funext y
      exact B.fourier_expansion f y
    _ = ∑ a, pmfExpectation (anisotropicProductNoiseKernel π rho hrho x)
        (fun y ↦ B.fourierCoeff f a * B.productFunction a y) := by
      rw [pmfExpectation_sum]
    _ = ∑ a, (∏ i, if a i = B.zeroIndex then 1 else rho i) *
        B.fourierCoeff f a * B.productFunction a x := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pmfExpectation_const_mul,
        B.pmfExpectation_anisotropicProductNoiseKernel_productFunction]
      ring
    _ = anisotropicProductNoiseOperator B rho f x := rfl

/-- Anisotropic noise preserves the product mean. -/
theorem FiniteFourierBasis.productMean_anisotropicProductNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (f : ProductL2 Ω n) :
    productMean π (anisotropicProductNoiseOperator B rho f) = productMean π f := by
  calc
    productMean π (anisotropicProductNoiseOperator B rho f) =
        B.fourierCoeff (anisotropicProductNoiseOperator B rho f)
          (B.zeroMultiIndex n) :=
      (B.fourierCoeff_zeroMultiIndex _).symm
    _ = B.fourierCoeff f (B.zeroMultiIndex n) := by
      rw [B.fourierCoeff_anisotropicProductNoiseOperator]
      simp [FiniteFourierBasis.zeroMultiIndex]
    _ = productMean π f := B.fourierCoeff_zeroMultiIndex f

/-- Pointwise Jensen bound for anisotropic noise. -/
theorem FiniteFourierBasis.abs_anisotropicProductNoiseOperator_rpow_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (p : ℝ) (hp : 1 ≤ p) (x : Fin n → Ω) :
    |anisotropicProductNoiseOperator B rho f x| ^ p ≤
      anisotropicProductNoiseOperator B rho (fun y ↦ |f y| ^ p) x := by
  rw [B.anisotropicProductNoiseOperator_apply_eq_pmfExpectation rho hrho,
    B.anisotropicProductNoiseOperator_apply_eq_pmfExpectation rho hrho]
  exact abs_pmfExpectation_rpow_le _ p hp f

/-- Exercise 8.11(d), moment form. -/
theorem FiniteFourierBasis.productMean_abs_anisotropicNoise_rpow_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (p : ℝ) (hp : 1 ≤ p) :
    productMean π (fun x ↦ |anisotropicProductNoiseOperator B rho f x| ^ p) ≤
      productMean π (fun x ↦ |f x| ^ p) := by
  calc
    productMean π (fun x ↦ |anisotropicProductNoiseOperator B rho f x| ^ p) ≤
        productMean π
          (anisotropicProductNoiseOperator B rho (fun x ↦ |f x| ^ p)) := by
      unfold productMean
      apply pmfExpectation_mono
      intro x
      exact B.abs_anisotropicProductNoiseOperator_rpow_le rho hrho f p hp x
    _ = productMean π (fun x ↦ |f x| ^ p) :=
      B.productMean_anisotropicProductNoiseOperator rho _

/-- Exercise 8.11(d): anisotropic product noise contracts every `L^p`, `p ≥ 1`. -/
theorem FiniteFourierBasis.productLpNorm_anisotropicProductNoiseOperator_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (rho : Fin n → ℝ) (hrho : ∀ i, rho i ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (p : ℝ) (hp : 1 ≤ p) :
    productLpNorm π n p (anisotropicProductNoiseOperator B rho f) ≤
      productLpNorm π n p f := by
  apply (Real.rpow_le_rpow_iff
    (productLpNorm_nonneg π n p _)
    (productLpNorm_nonneg π n p f)
    (zero_lt_one.trans_le hp)).mp
  rw [productLpNorm_rpow_eq_productMean_abs_rpow π n p
      (zero_lt_one.trans_le hp),
    productLpNorm_rpow_eq_productMean_abs_rpow π n p
      (zero_lt_one.trans_le hp)]
  exact B.productMean_abs_anisotropicNoise_rpow_le rho hrho f p hp

end FABL
