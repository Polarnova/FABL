/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.Reasonableness
public import FABL.Chapter09.SmallSetExpansion
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# One-bit hypercontractivity and duality

Book items: Definition 9.13, Remark 9.14, Proposition 9.16, Theorems 9.17--9.18,
Proposition 9.19, and the single-bit and duality portions of Exercises 9.7--9.17 and 9.36.

The finite exponent interface below extends FABL's existing real-exponent `uniformLpNorm`
without changing it.  A finite `ENNReal` exponent delegates to `uniformLpNorm q.toReal`; the
top exponent is the actual maximum on the finite domain.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Finite uniform norms including `L∞` -/

/-- The actual uniform `L∞` norm on a nonempty finite domain. -/
noncomputable def uniformLInfinityNorm {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦ |f x|

/-- A finite uniform exponent norm which agrees with the established real-exponent API at every
finite exponent and uses the maximum at `∞`. -/
noncomputable def uniformLpNormENNReal
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ≥0∞) (f : Ω → ℝ) : ℝ :=
  if q = ∞ then uniformLInfinityNorm f else uniformLpNorm q.toReal f

/-- Compatibility with FABL's existing `uniformLpNorm` at a finite `NNReal` exponent. -/
theorem uniformLpNormENNReal_coe
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : NNReal) (f : Ω → ℝ) :
    uniformLpNormENNReal (q : ℝ≥0∞) f = uniformLpNorm (q : ℝ) f := by
  simp [uniformLpNormENNReal]

/-- Compatibility at the top exponent. -/
@[simp] theorem uniformLpNormENNReal_top
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    uniformLpNormENNReal ∞ f = uniformLInfinityNorm f := by
  simp [uniformLpNormENNReal]

/-- The finite uniform `L∞` norm is nonnegative. -/
theorem uniformLInfinityNorm_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    0 ≤ uniformLInfinityNorm f := by
  unfold uniformLInfinityNorm
  exact (abs_nonneg (f (Classical.choice inferInstance))).trans
    (Finset.le_sup' (f := fun x ↦ |f x|) (Finset.mem_univ _))

/-- Every point is bounded by the finite uniform `L∞` norm. -/
theorem abs_le_uniformLInfinityNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (x : Ω) :
    |f x| ≤ uniformLInfinityNorm f := by
  unfold uniformLInfinityNorm
  exact Finset.le_sup' (f := fun y ↦ |f y|) (Finset.mem_univ x)

/-- On a two-point Boolean domain, `L∞` is the maximum of the two values. -/
theorem uniformLInfinityNorm_bool (f : Bool → ℝ) :
    uniformLInfinityNorm f = max |f false| |f true| := by
  simp [uniformLInfinityNorm,
    show (Finset.univ : Finset Bool) = {false, true} by decide]

/-- Uniform exponent norms are nonnegative. -/
theorem uniformLpNormENNReal_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ≥0∞) (f : Ω → ℝ) :
    0 ≤ uniformLpNormENNReal q f := by
  unfold uniformLpNormENNReal
  split_ifs
  · exact uniformLInfinityNorm_nonneg f
  · exact uniformLpNorm_nonneg q.toReal f

/-- Positive finite-exponent uniform norms are absolutely homogeneous. -/
theorem uniformLpNorm_const_mul
    {Ω : Type*} [Fintype Ω]
    (p c : ℝ) (f : Ω → ℝ) (hp : 0 < p) :
    uniformLpNorm p (fun x ↦ c * f x) = |c| * uniformLpNorm p f := by
  unfold uniformLpNorm
  have hmoment :
      (𝔼 x, |c * f x| ^ p) = |c| ^ p * (𝔼 x, |f x| ^ p) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    calc
      (∑ x, |c * f x| ^ p) / Fintype.card Ω =
          (|c| ^ p * ∑ x, |f x| ^ p) / Fintype.card Ω := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f x))]
      _ = |c| ^ p * ((∑ x, |f x| ^ p) / Fintype.card Ω) := by ring
  change (𝔼 x, |c * f x| ^ p) ^ p⁻¹ =
    |c| * (𝔼 x, |f x| ^ p) ^ p⁻¹
  rw [hmoment, Real.mul_rpow
    (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)]
  rw [← Real.rpow_mul (abs_nonneg c), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- The actual finite-uniform `L∞` norm is absolutely homogeneous. -/
theorem uniformLInfinityNorm_const_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (c : ℝ) (f : Ω → ℝ) :
    uniformLInfinityNorm (fun x ↦ c * f x) = |c| * uniformLInfinityNorm f := by
  unfold uniformLInfinityNorm
  rw [Finset.mul₀_sup' (abs_nonneg c)
    (fun x : Ω ↦ |f x|) Finset.univ Finset.univ_nonempty]
  apply Finset.sup'_congr Finset.univ_nonempty rfl
  intro x _
  rw [abs_mul]

/-- The `ENNReal` finite-uniform interface is absolutely homogeneous at every nonzero exponent,
including `∞`. -/
theorem uniformLpNormENNReal_const_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ≥0∞) (c : ℝ) (f : Ω → ℝ) (hq : q ≠ 0) :
    uniformLpNormENNReal q (fun x ↦ c * f x) =
      |c| * uniformLpNormENNReal q f := by
  unfold uniformLpNormENNReal
  by_cases htop : q = ∞
  · simp only [htop, if_pos, uniformLInfinityNorm_const_mul]
  · simp only [htop, if_false]
    exact uniformLpNorm_const_mul q.toReal c f (ENNReal.toReal_pos hq htop)

/-! ## Definition 9.13 and elementary consequences -/

/-- O'Donnell, Definition 9.13, on a finite probability space. -/
def IsHypercontractiveRandomVariable
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : ℝ≥0∞) (ρ : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a b : ℝ,
    uniformLpNormENNReal q (fun x ↦ a + ρ * b * X x) ≤
      uniformLpNormENNReal p (fun x ↦ a + b * X x)

/-- Exercise 9.9(a): multiplying a hypercontractive random variable by a scalar preserves the
property. -/
theorem IsHypercontractiveRandomVariable.const_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : ℝ≥0∞} {ρ c : ℝ} {X : Ω → ℝ}
    (hX : IsHypercontractiveRandomVariable p q ρ X) :
    IsHypercontractiveRandomVariable p q ρ (fun x ↦ c * X x) := by
  intro a b
  simpa [mul_assoc] using hX a (b * c)

/-- Remark 9.14, homogeneity reduction: it is enough to check affine pairs for which one
coefficient is one. -/
theorem IsHypercontractiveRandomVariable.of_normalized
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {ρ : ℝ} {X : Ω → ℝ}
    (h : ∀ a b : ℝ, a = 1 ∨ b = 1 →
      uniformLpNormENNReal q (fun x ↦ a + ρ * b * X x) ≤
        uniformLpNormENNReal p (fun x ↦ a + b * X x)) :
    IsHypercontractiveRandomVariable p q ρ X := by
  intro a b
  by_cases ha : a = 0
  · have hbase := h 0 1 (Or.inr rfl)
    simp only [zero_add, one_mul, mul_one] at hbase
    calc
      uniformLpNormENNReal q (fun x ↦ a + ρ * b * X x) =
          uniformLpNormENNReal q (fun x ↦ b * (ρ * X x)) := by
        congr 1
        funext x
        rw [ha, zero_add]
        ring
      _ = |b| * uniformLpNormENNReal q (fun x ↦ ρ * X x) :=
        uniformLpNormENNReal_const_mul q b _ hq
      _ ≤ |b| * uniformLpNormENNReal p X :=
        mul_le_mul_of_nonneg_left hbase (abs_nonneg b)
      _ = uniformLpNormENNReal p (fun x ↦ b * X x) :=
        (uniformLpNormENNReal_const_mul p b X hp).symm
      _ = uniformLpNormENNReal p (fun x ↦ a + b * X x) := by
        congr 1
        funext x
        simp [ha]
  · let t : ℝ := b / a
    have hbase := h 1 t (Or.inl rfl)
    calc
      uniformLpNormENNReal q (fun x ↦ a + ρ * b * X x) =
          uniformLpNormENNReal q (fun x ↦ a * (1 + ρ * t * X x)) := by
        congr 1
        funext x
        dsimp [t]
        field_simp
      _ = |a| * uniformLpNormENNReal q (fun x ↦ 1 + ρ * t * X x) :=
        uniformLpNormENNReal_const_mul q a _ hq
      _ ≤ |a| * uniformLpNormENNReal p (fun x ↦ 1 + t * X x) :=
        mul_le_mul_of_nonneg_left hbase (abs_nonneg a)
      _ = uniformLpNormENNReal p (fun x ↦ a + b * X x) := by
        rw [← uniformLpNormENNReal_const_mul p a _ hp]
        congr 1
        funext x
        dsimp [t]
        field_simp

/-- Exercise 9.9(b), before division: hypercontractivity forces
`ρ ‖X‖_q ≤ ‖X‖_p`. -/
theorem IsHypercontractiveRandomVariable.rho_mul_norm_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : ℝ≥0∞} (hq : q ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {X : Ω → ℝ} (hX : IsHypercontractiveRandomVariable p q ρ X) :
    ρ * uniformLpNormENNReal q X ≤ uniformLpNormENNReal p X := by
  have h := hX 0 1
  simp only [zero_add, one_mul, mul_one] at h
  rw [uniformLpNormENNReal_const_mul q ρ X hq, abs_of_nonneg hρ] at h
  exact h

/-- Exercise 9.9(b), ratio form for a nonzero `L^q` norm. -/
theorem IsHypercontractiveRandomVariable.rho_le_norm_ratio
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : ℝ≥0∞} (hq : q ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {X : Ω → ℝ} (hX : IsHypercontractiveRandomVariable p q ρ X)
    (hXq : 0 < uniformLpNormENNReal q X) :
    ρ ≤ uniformLpNormENNReal p X / uniformLpNormENNReal q X := by
  exact (le_div_iff₀ hXq).2 (hX.rho_mul_norm_le hq hρ)

/-- The normalized `L²` quantity of an affine function of a uniform sign. -/
theorem uniformLpNorm_two_affineSign (a b : ℝ) :
    uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [uniformLpNorm_two_eq_sqrt_expect_sq]
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [signValue]
  ring

/-- The `L∞` quantity of an affine function of a uniform sign. -/
theorem uniformLInfinityNorm_affineSign (a b : ℝ) :
    uniformLInfinityNorm (fun x : Sign ↦ a + b * signValue x) =
      max |a + b| |a - b| := by
  simp [uniformLInfinityNorm, signValue, sub_eq_add_neg,
    show (Finset.univ : Finset Sign) = {1, -1} by
      ext x
      rcases Int.units_eq_one_or x with rfl | rfl <;> simp]

/-- The established real-exponent uniform norm of an affine sign variable. -/
theorem uniformLpNorm_affineSign (p a b : ℝ) :
    uniformLpNorm p (fun x : Sign ↦ a + b * signValue x) =
      (((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹) := by
  unfold uniformLpNorm
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [signValue, sub_eq_add_neg]

/-- The sixth power of the uniform `L⁶` quantity is the sixth moment. -/
theorem uniformLpNorm_six_pow_eq_expect_six
    {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    uniformLpNorm 6 f ^ 6 = 𝔼 x, f x ^ 6 := by
  rw [uniformLpNorm]
  have hmoment : (𝔼 x, |f x|.rpow 6) = 𝔼 x, f x ^ 6 := by
    apply Finset.expect_congr rfl
    intro x _
    by_cases hfx : f x = 0
    · simp [hfx]
    change |f x| ^ (6 : ℝ) = f x ^ 6
    calc
      |f x| ^ (6 : ℝ) =
          |f x| ^ (2 : ℝ) * |f x| ^ (2 : ℝ) * |f x| ^ (2 : ℝ) := by
        rw [show (6 : ℝ) = (2 + 2) + 2 by norm_num,
          Real.rpow_add (abs_pos.mpr hfx), Real.rpow_add (abs_pos.mpr hfx)]
      _ = f x ^ 6 := by rw [Real.rpow_two, sq_abs]; ring
  rw [hmoment]
  have hnonneg : 0 ≤ (𝔼 x, f x ^ 6) :=
    Finset.expect_nonneg fun x _ ↦ by positivity
  simpa using Real.rpow_inv_natCast_pow hnonneg (by norm_num : (6 : ℕ) ≠ 0)

private theorem expect_affineSign_fourth (a b : ℝ) :
    (𝔼 x : Sign, (a + b * signValue x) ^ 4) =
      a ^ 4 + 6 * a ^ 2 * b ^ 2 + b ^ 4 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [signValue]
  ring

private theorem expect_affineSign_sixth (a b : ℝ) :
    (𝔼 x : Sign, (a + b * signValue x) ^ 6) =
      a ^ 6 + 15 * a ^ 4 * b ^ 2 + 15 * a ^ 2 * b ^ 4 + b ^ 6 := by
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [signValue]
  ring

/-! ## The real-exponent two-point inequality -/

/-- The even part of the generalized-binomial estimate used in Theorem 9.18.  The proof avoids
an infinite-series API: after subtracting the quadratic term, the resulting even function is
convex on `[-1,1]`. -/
theorem average_rpow_lower_quadratic
    (p e : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (he : |e| ≤ 1) :
    1 + p * (p - 1) / 2 * e ^ 2 ≤
      ((1 + e) ^ p + (1 - e) ^ p) / 2 := by
  let F : ℝ → ℝ := fun z ↦
    ((1 + z) ^ p + (1 - z) ^ p) / 2 - 1 - p * (p - 1) / 2 * z ^ 2
  let F' : ℝ → ℝ := fun z ↦
    p / 2 * ((1 + z) ^ (p - 1) - (1 - z) ^ (p - 1)) - p * (p - 1) * z
  let F'' : ℝ → ℝ := fun z ↦
    p * (p - 1) / 2 *
      ((1 + z) ^ (p - 2) + (1 - z) ^ (p - 2) - 2)
  have hp0 : 0 ≤ p := by linarith
  have hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 1) := by
    apply Continuous.continuousOn
    dsimp [F]
    fun_prop
  have hderiv (z : ℝ) (hz : z ∈ interior (Set.Icc (-1 : ℝ) 1)) :
      HasDerivWithinAt F (F' z) (interior (Set.Icc (-1 : ℝ) 1)) z := by
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    have hplus : 1 + z ≠ 0 := by linarith [hz'.1]
    have hminus : 1 - z ≠ 0 := by linarith [hz'.2]
    have hplusDeriv : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ p)
        (p * (1 + z) ^ (p - 1)) z := by
      simpa only [Pi.add_apply, id_eq, zero_add, one_mul] using
        (((hasDerivAt_const z 1).add (hasDerivAt_id z)).rpow_const (p := p)
          (Or.inl hplus))
    have hminusDeriv : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p)
        (-p * (1 - z) ^ (p - 1)) z := by
      simpa only [Pi.sub_apply, id_eq, zero_sub, neg_mul, one_mul] using
        (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).rpow_const (p := p)
          (Or.inl hminus))
    have hquad : HasDerivAt (fun y : ℝ ↦ p * (p - 1) / 2 * y ^ 2)
        (p * (p - 1) * z) z := by
      have hraw := ((hasDerivAt_id z).pow 2).const_mul (p * (p - 1) / 2)
      have hraw' : HasDerivAt (fun y : ℝ ↦ p * (p - 1) / 2 * y ^ 2)
          (p * (p - 1) / 2 * (2 * z ^ (2 - 1))) z := by
        simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one] using hraw
      exact hraw'.congr_deriv (by norm_num; ring)
    have hraw := (((hplusDeriv.add hminusDeriv).div_const 2).sub_const 1).sub hquad
    have hfun :
        (fun y : ℝ ↦ ((1 + y) ^ p + (1 - y) ^ p) / 2 - 1 -
          p * (p - 1) / 2 * y ^ 2) =ᶠ[nhds z]
        (((fun y : ℝ ↦ (1 + y) ^ p) + (fun y : ℝ ↦ (1 - y) ^ p)) / 2 - 1 -
          (fun y : ℝ ↦ p * (p - 1) / 2 * y ^ 2)) := by
      filter_upwards with y
      rfl
    apply HasDerivAt.hasDerivWithinAt
    exact (hraw.congr_of_eventuallyEq hfun).congr_deriv (by dsimp only [F']; ring)
  have hderiv' (z : ℝ) (hz : z ∈ interior (Set.Icc (-1 : ℝ) 1)) :
      HasDerivWithinAt F' (F'' z) (interior (Set.Icc (-1 : ℝ) 1)) z := by
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    have hplus : 1 + z ≠ 0 := by linarith [hz'.1]
    have hminus : 1 - z ≠ 0 := by linarith [hz'.2]
    have hplusDeriv : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (p - 1))
        ((p - 1) * (1 + z) ^ (p - 2)) z := by
      simpa only [Pi.add_apply, id_eq, sub_sub, one_add_one_eq_two, zero_add, one_mul] using
        (((hasDerivAt_const z 1).add (hasDerivAt_id z)).rpow_const (p := p - 1)
          (Or.inl hplus))
    have hminusDeriv : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ (p - 1))
        (-(p - 1) * (1 - z) ^ (p - 2)) z := by
      simpa only [Pi.sub_apply, id_eq, sub_sub, one_add_one_eq_two, zero_sub,
        neg_mul, one_mul] using
        (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).rpow_const (p := p - 1)
          (Or.inl hminus))
    have hfirstRaw := (hasDerivAt_const z (p / 2)).mul (hplusDeriv.sub hminusDeriv)
    have hfirst : HasDerivAt
        (fun y : ℝ ↦ p / 2 * ((1 + y) ^ (p - 1) - (1 - y) ^ (p - 1)))
        (p * (p - 1) / 2 *
          ((1 + z) ^ (p - 2) + (1 - z) ^ (p - 2))) z := by
      have hfun :
          (fun y : ℝ ↦ p / 2 * ((1 + y) ^ (p - 1) - (1 - y) ^ (p - 1))) =ᶠ[nhds z]
          (fun _ : ℝ ↦ p / 2) *
            ((fun y : ℝ ↦ (1 + y) ^ (p - 1)) - (fun y : ℝ ↦ (1 - y) ^ (p - 1))) := by
        filter_upwards with y
        rfl
      exact (hfirstRaw.congr_of_eventuallyEq hfun).congr_deriv (by ring)
    have hlinear : HasDerivAt (fun y : ℝ ↦ p * (p - 1) * y)
        (p * (p - 1)) z := by
      have hraw := (hasDerivAt_id z).const_mul (p * (p - 1))
      exact hraw.congr_deriv (by ring)
    have hraw := hfirst.sub hlinear
    have hfun :
        (fun y : ℝ ↦ p / 2 * ((1 + y) ^ (p - 1) - (1 - y) ^ (p - 1)) -
          p * (p - 1) * y) =ᶠ[nhds z]
        ((fun y : ℝ ↦ p / 2 * ((1 + y) ^ (p - 1) - (1 - y) ^ (p - 1))) -
          (fun y : ℝ ↦ p * (p - 1) * y)) := by
      filter_upwards with y
      rfl
    apply HasDerivAt.hasDerivWithinAt
    exact (hraw.congr_of_eventuallyEq hfun).congr_deriv (by dsimp only [F'']; ring)
  have hFnonneg (z : ℝ) (hz : z ∈ interior (Set.Icc (-1 : ℝ) 1)) : 0 ≤ F'' z := by
    have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := by simpa using hz
    have hu : 0 < 1 + z := by linarith [hz'.1]
    have hv : 0 < 1 - z := by linarith [hz'.2]
    have huvpos : 0 < (1 + z) * (1 - z) := mul_pos hu hv
    have huvle : (1 + z) * (1 - z) ≤ 1 := by nlinarith [sq_nonneg z]
    have hr : p - 2 ≤ 0 := sub_nonpos.mpr hp2
    let U := (1 + z) ^ (p - 2)
    let V := (1 - z) ^ (p - 2)
    have hU : 0 < U := Real.rpow_pos_of_pos hu _
    have hV : 0 < V := Real.rpow_pos_of_pos hv _
    have hUV : 1 ≤ U * V := by
      rw [← Real.mul_rpow hu.le hv.le]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos huvpos huvle hr
    have hsum : 2 ≤ U + V := by
      nlinarith [sq_nonneg (U - V)]
    dsimp [F'', U, V]
    have hcoef : 0 ≤ p * (p - 1) / 2 := by positivity
    exact mul_nonneg hcoef (sub_nonneg.mpr hsum)
  have hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (-1 : ℝ) 1)
      hcont hderiv hderiv' hFnonneg
  have he' : e ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp he
  have hne' : -e ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [he'.1, he'.2]
  have hj := hconv.2 he' hne'
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hzero : F 0 = 0 := by simp [F]
  have heven : F (-e) = F e := by
    dsimp [F]
    ring_nf
  have hmid : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • -e = 0 := by norm_num
  rw [hmid, hzero, heven] at hj
  change 1 + p * (p - 1) / 2 * e ^ 2 ≤
      ((1 + e) ^ p + (1 - e) ^ p) / 2
  dsimp [F] at hj
  linarith

/-- Normalized two-point form of the `(p,2)` inequality. -/
theorem normalized_pTwo_affine
    (p e : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (he : |e| ≤ 1) :
    Real.sqrt (1 + (p - 1) * e ^ 2) ≤
      (((1 + e) ^ p + (1 - e) ^ p) / 2) ^ p⁻¹ := by
  have hp0 : 0 ≤ p := by linarith
  have hpne : p ≠ 0 := by linarith
  have hs : 0 ≤ (p - 1) * e ^ 2 :=
    mul_nonneg (sub_nonneg.mpr hp1) (sq_nonneg e)
  have htheta0 : 0 ≤ p / 2 := by positivity
  have htheta1 : p / 2 ≤ 1 := by linarith
  have hbern := rpow_one_add_le_one_add_mul_self
    (s := (p - 1) * e ^ 2) (by linarith) htheta0 htheta1
  have havg := average_rpow_lower_quadratic p e hp1 hp2 he
  have hpow :
      (1 + (p - 1) * e ^ 2) ^ (p / 2) ≤
        ((1 + e) ^ p + (1 - e) ^ p) / 2 := by
    calc
      _ ≤ 1 + (p / 2) * ((p - 1) * e ^ 2) := hbern
      _ = 1 + p * (p - 1) / 2 * e ^ 2 := by ring
      _ ≤ _ := havg
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow
    (inv_nonneg.mpr hp0)
  rw [← Real.rpow_mul (by positivity)] at hr
  have hexp : p / 2 * p⁻¹ = (1 / 2 : ℝ) := by field_simp
  rw [hexp, ← Real.sqrt_eq_rpow] at hr
  exact hr

private theorem affine_pTwo_of_abs_le
    (p a b : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hba : |b| ≤ |a|) :
    Real.sqrt (a ^ 2 + (p - 1) * b ^ 2) ≤
      (((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹) := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have : |b| = 0 := le_antisymm (by simpa [ha] using hba) (abs_nonneg b)
      exact abs_eq_zero.mp this
    have hp : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    simp [ha, hb, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]
  let e : ℝ := b / a
  have haabs : 0 < |a| := abs_pos.mpr ha
  have he : |e| ≤ 1 := by
    dsimp [e]
    rw [abs_div]
    exact (div_le_one haabs).2 hba
  have heBounds := abs_le.mp he
  have hplus : 0 ≤ 1 + e := by linarith [heBounds.1]
  have hminus : 0 ≤ 1 - e := by linarith [heBounds.2]
  have hnorm := normalized_pTwo_affine p e hp1 hp2 he
  have habPlus : |a + b| = |a| * (1 + e) := by
    have heq : a + b = a * (1 + e) := by
      dsimp [e]
      field_simp
    rw [heq, abs_mul, abs_of_nonneg hplus]
  have habMinus : |a - b| = |a| * (1 - e) := by
    have heq : a - b = a * (1 - e) := by
      dsimp [e]
      field_simp
    rw [heq, abs_mul, abs_of_nonneg hminus]
  have hbase : a ^ 2 + (p - 1) * b ^ 2 =
      a ^ 2 * (1 + (p - 1) * e ^ 2) := by
    dsimp [e]
    field_simp
  have hleft : Real.sqrt (a ^ 2 + (p - 1) * b ^ 2) =
      |a| * Real.sqrt (1 + (p - 1) * e ^ 2) := by
    rw [hbase, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
  let M : ℝ := ((1 + e) ^ p + (1 - e) ^ p) / 2
  have hM : 0 ≤ M := by
    dsimp [M]
    positivity
  have hmoment : (|a + b| ^ p + |a - b| ^ p) / 2 = |a| ^ p * M := by
    rw [habPlus, habMinus, Real.mul_rpow (abs_nonneg a) hplus,
      Real.mul_rpow (abs_nonneg a) hminus]
    dsimp [M]
    ring
  have hpne : p ≠ 0 := by linarith
  have hright : (((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹) =
      |a| * M ^ p⁻¹ := by
    rw [hmoment, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) p) hM]
    rw [← Real.rpow_mul (abs_nonneg a)]
    have hexp : p * p⁻¹ = 1 := mul_inv_cancel₀ hpne
    rw [hexp, Real.rpow_one]
  rw [hleft, hright]
  exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg a)

/-- The sharp scalar two-point Hanner inequality underlying Theorem 9.18. -/
theorem affine_pTwo_hanner
    (p a b : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Real.sqrt (a ^ 2 + (p - 1) * b ^ 2) ≤
      (((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹) := by
  by_cases hba : |b| ≤ |a|
  · exact affine_pTwo_of_abs_le p a b hp1 hp2 hba
  · have hab : |a| ≤ |b| := (not_le.mp hba).le
    have hsquares : a ^ 2 ≤ b ^ 2 := (sq_le_sq).2 hab
    have hbase : a ^ 2 + (p - 1) * b ^ 2 ≤
        b ^ 2 + (p - 1) * a ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hsquares)]
    calc
      Real.sqrt (a ^ 2 + (p - 1) * b ^ 2) ≤
          Real.sqrt (b ^ 2 + (p - 1) * a ^ 2) := Real.sqrt_le_sqrt hbase
      _ ≤ (((|b + a| ^ p + |b - a| ^ p) / 2) ^ p⁻¹) :=
        affine_pTwo_of_abs_le p b a hp1 hp2 hab
      _ = (((|a + b| ^ p + |a - b| ^ p) / 2) ^ p⁻¹) := by
        rw [add_comm b a, abs_sub_comm b a]

/-- O'Donnell, Theorem 9.18, including every smaller admissible correlation. -/
theorem oneBit_pTwo
    (p a b ρ : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (p - 1)) :
    uniformLpNorm 2 (fun x : Sign ↦ a + ρ * b * signValue x) ≤
      uniformLpNorm p (fun x : Sign ↦ a + b * signValue x) := by
  rw [uniformLpNorm_two_affineSign, uniformLpNorm_affineSign]
  have hsqrt : Real.sqrt (p - 1) ^ 2 = p - 1 :=
    Real.sq_sqrt (sub_nonneg.mpr hp1)
  have hρsq : ρ ^ 2 ≤ p - 1 := by
    nlinarith [Real.sqrt_nonneg (p - 1)]
  calc
    Real.sqrt (a ^ 2 + (ρ * b) ^ 2) ≤
        Real.sqrt (a ^ 2 + (p - 1) * b ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [mul_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hρsq) (sq_nonneg b)]
    _ ≤ _ := affine_pTwo_hanner p a b hp1 hp2

/-- Endpoint form of Theorem 9.18. -/
theorem oneBit_pTwo_sharp
    (p a b : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    uniformLpNorm 2
        (fun x : Sign ↦ a + Real.sqrt (p - 1) * b * signValue x) ≤
      uniformLpNorm p (fun x : Sign ↦ a + b * signValue x) :=
  oneBit_pTwo p a b (Real.sqrt (p - 1)) hp1 hp2 (Real.sqrt_nonneg _) le_rfl

/-- Theorem 9.18 in the hypercontractive-random-variable interface. -/
theorem uniformSign_pTwoHypercontractive
    (p : NNReal) (hp1 : (1 : ℝ) ≤ p) (hp2 : (p : ℝ) ≤ 2) :
    IsHypercontractiveRandomVariable (p : ℝ≥0∞) (2 : ℝ≥0∞)
      (Real.sqrt ((p : ℝ) - 1)) signValue := by
  intro a b
  rw [uniformLpNormENNReal_coe]
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_pTwo_sharp (p : ℝ) a b hp1 hp2

/-! ## Sharp even-exponent one-bit theorems -/

/-- The sharp `(2,4)` one-bit estimate, for every `ρ ≤ 1/√3`. -/
theorem oneBit_twoFour
    (a b ρ : ℝ) (hρ : ρ ^ 2 ≤ (1 / 3 : ℝ)) :
    uniformLpNorm 4 (fun x : Sign ↦ a + ρ * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 2 _)
  rw [uniformLpNorm_four_pow_eq_expect_fourth,
    expect_affineSign_fourth, uniformLpNorm_two_affineSign]
  have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Real.sq_sqrt]
    positivity
  have hρ4 : ρ ^ 4 ≤ (1 / 3 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg ρ) hρ 2
    simpa only [← pow_mul, Nat.reduceMul] using this
  have hcross : 6 * a ^ 2 * (ρ * b) ^ 2 ≤ 2 * a ^ 2 * b ^ 2 := by
    have hcoef : 6 * ρ ^ 2 ≤ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
  have htop : (ρ * b) ^ 4 ≤ b ^ 4 := by
    have hcoef : ρ ^ 4 ≤ 1 := hρ4.trans (by norm_num)
    rw [mul_pow]
    exact mul_le_of_le_one_left (by positivity) hcoef
  rw [show Real.sqrt (a ^ 2 + b ^ 2) ^ 4 = (a ^ 2 + b ^ 2) ^ 2 by
    rw [show Real.sqrt (a ^ 2 + b ^ 2) ^ 4 =
      (Real.sqrt (a ^ 2 + b ^ 2) ^ 2) ^ 2 by ring, hsqrt]]
  nlinarith

/-- The sharp correlation for the `(2,6)` one-bit theorem. -/
noncomputable def twoSixNoiseRoot : ℝ := Real.sqrt (1 / 5 : ℝ)

theorem twoSixNoiseRoot_nonneg : 0 ≤ twoSixNoiseRoot := Real.sqrt_nonneg _

theorem twoSixNoiseRoot_sq : twoSixNoiseRoot ^ 2 = (1 / 5 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

/-- O'Donnell, Proposition 9.16, sufficient direction with the full sharp interval
`0 ≤ ρ ≤ 1/√5`. -/
theorem oneBit_twoSix
    (a b ρ : ℝ) (hρ : ρ ^ 2 ≤ (1 / 5 : ℝ)) :
    uniformLpNorm 6 (fun x : Sign ↦ a + ρ * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (6 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 2 _)
  rw [uniformLpNorm_six_pow_eq_expect_six,
    expect_affineSign_sixth, uniformLpNorm_two_affineSign]
  have hsqrt : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := by
    rw [Real.sq_sqrt]
    positivity
  have hρ4 : ρ ^ 4 ≤ (1 / 5 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (sq_nonneg ρ) hρ 2
    simpa only [← pow_mul, Nat.reduceMul] using this
  have hρ6 : ρ ^ 6 ≤ (1 / 5 : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (sq_nonneg ρ) hρ 3
    simpa only [← pow_mul, Nat.reduceMul] using this
  have hcrossTwo : 15 * a ^ 4 * (ρ * b) ^ 2 ≤ 3 * a ^ 4 * b ^ 2 := by
    have hcoef : 15 * ρ ^ 2 ≤ 3 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (a ^ 2)) (sq_nonneg b)]
  have hcrossFour : 15 * a ^ 2 * (ρ * b) ^ 4 ≤ 3 * a ^ 2 * b ^ 4 := by
    have hcoef : 15 * ρ ^ 4 ≤ 3 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (b ^ 2))]
  have htop : (ρ * b) ^ 6 ≤ b ^ 6 := by
    have hcoef : ρ ^ 6 ≤ 1 := hρ6.trans (by norm_num)
    rw [mul_pow]
    exact mul_le_of_le_one_left (by positivity) hcoef
  rw [show Real.sqrt (a ^ 2 + b ^ 2) ^ 6 = (a ^ 2 + b ^ 2) ^ 3 by
    rw [show Real.sqrt (a ^ 2 + b ^ 2) ^ 6 =
      (Real.sqrt (a ^ 2 + b ^ 2) ^ 2) ^ 3 by ring, hsqrt]]
  nlinarith

/-- Proposition 9.16 at the sharp endpoint. -/
theorem oneBit_twoSix_sharp (a b : ℝ) :
    uniformLpNorm 6
        (fun x : Sign ↦ a + twoSixNoiseRoot * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) :=
  oneBit_twoSix a b twoSixNoiseRoot (by rw [twoSixNoiseRoot_sq])

/-- The quadratic term in Proposition 9.16 is necessary.  This is the small-`b`
argument from the book, expressed as a limit along `b = 1/(m+1)`. -/
theorem oneBit_twoSix_necessary_sq
    (ρ : ℝ)
    (h : ∀ a b : ℝ,
      uniformLpNorm 6 (fun x : Sign ↦ a + ρ * b * signValue x) ≤
        uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x)) :
    ρ ^ 2 ≤ (1 / 5 : ℝ) := by
  let t : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have htpos (m : ℕ) : 0 < t m := by
    dsimp [t]
    positivity
  have hpoly (m : ℕ) :
      15 * ρ ^ 2 + 15 * ρ ^ 4 * (t m) ^ 2 + ρ ^ 6 * (t m) ^ 4 ≤
        3 + 3 * (t m) ^ 2 + (t m) ^ 4 := by
    have hnorm := h 1 (t m)
    have hp :
        uniformLpNorm 6 (fun x : Sign ↦ 1 + ρ * (t m) * signValue x) ^ 6 ≤
          uniformLpNorm 2 (fun x : Sign ↦ 1 + (t m) * signValue x) ^ 6 :=
      pow_le_pow_left₀ (uniformLpNorm_nonneg 6 _) hnorm 6
    rw [uniformLpNorm_six_pow_eq_expect_six, expect_affineSign_sixth,
      uniformLpNorm_two_affineSign] at hp
    norm_num only [one_pow] at hp
    have hsqrt : Real.sqrt (1 + (t m) ^ 2) ^ 2 = 1 + (t m) ^ 2 := by
      rw [Real.sq_sqrt]
      positivity
    rw [show Real.sqrt (1 + (t m) ^ 2) ^ 6 = (1 + (t m) ^ 2) ^ 3 by
      rw [show Real.sqrt (1 + (t m) ^ 2) ^ 6 =
        (Real.sqrt (1 + (t m) ^ 2) ^ 2) ^ 3 by ring, hsqrt]] at hp
    have hfactor :
        (t m) ^ 2 *
            (15 * ρ ^ 2 + 15 * ρ ^ 4 * (t m) ^ 2 + ρ ^ 6 * (t m) ^ 4) ≤
          (t m) ^ 2 * (3 + 3 * (t m) ^ 2 + (t m) ^ 4) := by
      nlinarith
    exact le_of_mul_le_mul_left hfactor (sq_pos_of_pos (htpos m))
  have ht : Filter.Tendsto t Filter.atTop (nhds 0) := by
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlimit :
      Filter.Tendsto
        (fun m : ℕ ↦
          15 * ρ ^ 2 + 15 * ρ ^ 4 * (t m) ^ 2 + ρ ^ 6 * (t m) ^ 4 -
            (3 + 3 * (t m) ^ 2 + (t m) ^ 4))
        Filter.atTop (nhds (15 * ρ ^ 2 - 3)) := by
    have hA : Filter.Tendsto (fun _ : ℕ ↦ 15 * ρ ^ 2)
        Filter.atTop (nhds (15 * ρ ^ 2)) := tendsto_const_nhds
    have hB : Filter.Tendsto (fun m : ℕ ↦ 15 * ρ ^ 4 * (t m) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (ht.pow 2).const_mul (15 * ρ ^ 4)
    have hC : Filter.Tendsto (fun m : ℕ ↦ ρ ^ 6 * (t m) ^ 4)
        Filter.atTop (nhds 0) := by
      simpa using (ht.pow 4).const_mul (ρ ^ 6)
    have hD : Filter.Tendsto (fun m : ℕ ↦ 3 * (t m) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (ht.pow 2).const_mul 3
    simpa using ((hA.add hB).add hC).sub
      (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (3 : ℝ))
        Filter.atTop (nhds 3)).add hD).add (ht.pow 4))
  have hnonpos : 15 * ρ ^ 2 - 3 ≤ 0 :=
    le_of_tendsto' hlimit fun m ↦ by
      linarith [hpoly m]
  nlinarith

/-- O'Donnell, Proposition 9.16, with its ambient convention `0 ≤ ρ` made explicit. -/
theorem oneBit_twoSix_iff
    (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ a b : ℝ,
      uniformLpNorm 6 (fun x : Sign ↦ a + ρ * b * signValue x) ≤
        uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x)) ↔
      ρ ≤ twoSixNoiseRoot := by
  constructor
  · intro h
    have hsquare := oneBit_twoSix_necessary_sq ρ h
    nlinarith [twoSixNoiseRoot_nonneg, twoSixNoiseRoot_sq]
  · intro h a b
    apply oneBit_twoSix a b ρ
    nlinarith [twoSixNoiseRoot_nonneg, twoSixNoiseRoot_sq]

/-- A uniform sign is `(2,4,1/√3)`-hypercontractive. -/
theorem uniformSign_twoFourHypercontractive :
    IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞)
      twoFourNoiseRoot signValue := by
  intro a b
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_twoFour a b twoFourNoiseRoot (by rw [twoFourNoiseRoot_sq])

/-- O'Donnell, Proposition 9.16, hypercontractive-random-variable form. -/
theorem uniformSign_twoSixHypercontractive :
    IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (6 : ℝ≥0∞)
      twoSixNoiseRoot signValue := by
  intro a b
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_twoSix_sharp a b

/-- The one-bit `(4/3,2)` theorem obtained by flipping the `(2,4)` theorem across `2`. -/
theorem oneBit_fourThirdTwo (a b : ℝ) :
    uniformLpNorm 2
        (fun x : Sign ↦ a + twoFourNoiseRoot * b * signValue x) ≤
      uniformLpNorm (4 / 3 : ℝ) (fun x : Sign ↦ a + b * signValue x) := by
  let f : Sign → ℝ := fun x ↦ a + b * signValue x
  let u : Sign → ℝ := fun x ↦ a + twoFourNoiseRoot * b * signValue x
  let v : Sign → ℝ :=
    fun x ↦ a + twoFourNoiseRoot * (twoFourNoiseRoot * b) * signValue x
  let A := uniformLpNorm 2 u
  let B := uniformLpNorm (4 / 3 : ℝ) f
  have hA : 0 ≤ A := uniformLpNorm_nonneg 2 u
  have hB : 0 ≤ B := uniformLpNorm_nonneg (4 / 3 : ℝ) f
  have hinner : A ^ 2 = uniformInner f v := by
    rw [uniformLpNorm_two_sq_eq_expect_sq]
    unfold uniformInner
    rw [RCLike.wInner_cWeight_eq_expect]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    norm_num [f, u, v, signValue]
    ring
  have hmain : A ^ 2 ≤ B * A := by
    calc
      A ^ 2 = uniformInner f v := hinner
      _ ≤ uniformLpNorm (4 / 3 : ℝ) f * uniformLpNorm 4 v :=
        uniformInner_le_uniformLpNorm_fourThird_mul_four f v
      _ ≤ B * A := by
        apply mul_le_mul_of_nonneg_left _ hB
        exact oneBit_twoFour a (twoFourNoiseRoot * b) twoFourNoiseRoot
          (by rw [twoFourNoiseRoot_sq])
  change A ≤ B
  by_cases hzero : A = 0
  · simpa [hzero] using hB
  · nlinarith [lt_of_le_of_ne hA (Ne.symm hzero)]

/-- A uniform sign is `(4/3,2,1/√3)`-hypercontractive. -/
theorem uniformSign_fourThirdTwoHypercontractive :
    IsHypercontractiveRandomVariable
      ((4 / 3 : NNReal) : ℝ≥0∞) (2 : ℝ≥0∞) twoFourNoiseRoot signValue := by
  intro a b
  rw [uniformLpNormENNReal_coe]
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_fourThirdTwo a b

/-- The `q = ∞` endpoint of Theorem 9.17.  The sharp correlation is zero. -/
theorem oneBit_twoTop (a b : ℝ) :
    uniformLInfinityNorm (fun x : Sign ↦ a + 0 * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
  rw [uniformLInfinityNorm_affineSign, uniformLpNorm_two_affineSign]
  simp only [zero_mul, add_zero, sub_zero, max_self]
  have hsq : |a| ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg b)
  exact (Real.le_sqrt (abs_nonneg a) (by positivity)).2 hsq

/-- The top-exponent endpoint in Definition 9.13. -/
theorem uniformSign_twoTopHypercontractive :
    IsHypercontractiveRandomVariable (2 : ℝ≥0∞) ∞ 0 signValue := by
  intro a b
  rw [uniformLpNormENNReal_top]
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_twoTop a b

/-! ## Finite uniform duality and the real `(2,q)` theorem -/

/-- Hölder's inequality for normalized finite-uniform norms at arbitrary finite conjugate
exponents. -/
theorem uniformInner_le_uniformLpNorm_mul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : ℝ} (hpq : p.HolderConjugate q) (f g : Ω → ℝ) :
    uniformInner f g ≤ uniformLpNorm p f * uniformLpNorm q g := by
  classical
  let N : ℝ := Fintype.card Ω
  let A : ℝ := ∑ x, |f x| ^ p
  let B : ℝ := ∑ x, |g x| ^ q
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ B :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset Ω) f g hpq
  have hsum' :
      (∑ x, f x * g x) ≤ A ^ p⁻¹ * B ^ q⁻¹ := by
    simpa only [A, B, one_div] using hsum
  have hinner : uniformInner f g = (∑ x, f x * g x) / N := by
    rw [uniformInner, RCLike.wInner_cWeight_eq_expect,
      Fintype.expect_eq_sum_div_card]
    apply congrArg (fun z : ℝ ↦ z / N)
    apply Finset.sum_congr rfl
    intro x _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  have hnormF : uniformLpNorm p f = (A / N) ^ p⁻¹ := by
    unfold uniformLpNorm
    rw [Fintype.expect_eq_sum_div_card]
    rfl
  have hnormG : uniformLpNorm q g = (B / N) ^ q⁻¹ := by
    unfold uniformLpNorm
    rw [Fintype.expect_eq_sum_div_card]
    rfl
  have hscale :
      (A / N) ^ p⁻¹ * (B / N) ^ q⁻¹ =
        (A ^ p⁻¹ * B ^ q⁻¹) / N := by
    rw [Real.div_rpow hA hN.le, Real.div_rpow hB hN.le]
    rw [div_mul_div_comm]
    rw [← Real.rpow_add hN, hpq.inv_add_inv_eq_one, Real.rpow_one]
  rw [hinner, hnormF, hnormG, hscale]
  exact div_le_div_of_nonneg_right hsum' hN.le

/-- The absolute uniform expectation is bounded by every `L^q` norm with `q ≥ 1`. -/
theorem abs_expect_le_uniformLpNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ) (hq : 1 ≤ q) (f : Ω → ℝ) :
    |(𝔼 x, f x)| ≤ uniformLpNorm q f := by
  calc
    |(𝔼 x, f x)| ≤ 𝔼 x, |f x| := Finset.abs_expect_le _ _
    _ ≤ uniformLpNorm q f := by
      have h := Real.compact_inner_le_weight_mul_Lp_of_nonneg
        (Finset.univ : Finset Ω) hq
        (w := fun _ : Ω ↦ (1 : ℝ)) (f := fun x ↦ |f x|)
        (fun _ ↦ by norm_num) (fun x ↦ abs_nonneg (f x))
      rw [show (𝔼 _ : Ω, (1 : ℝ)) = 1 by simp, Real.one_rpow, one_mul] at h
      simp only [one_mul] at h
      unfold uniformLpNorm
      change (𝔼 x, |f x|) ≤
        Real.rpow (𝔼 x, Real.rpow |f x| q) q⁻¹ at h
      exact h

/-- Minkowski's inequality for normalized finite-uniform `L^q` norms. -/
theorem uniformLpNorm_add_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ) (hq : 1 ≤ q) (f g : Ω → ℝ) :
    uniformLpNorm q (fun x ↦ f x + g x) ≤
      uniformLpNorm q f + uniformLpNorm q g := by
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos
  have hsumFG : 0 ≤ ∑ x : Ω, |f x + g x| ^ q :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsumF : 0 ≤ ∑ x : Ω, |f x| ^ q :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsumG : 0 ≤ ∑ x : Ω, |g x| ^ q :=
    Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h := Real.Lp_add_le (Finset.univ : Finset Ω) f g hq
  unfold uniformLpNorm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  change ((∑ x : Ω, |f x + g x| ^ q) / N) ^ q⁻¹ ≤
    ((∑ x : Ω, |f x| ^ q) / N) ^ q⁻¹ +
      ((∑ x : Ω, |g x| ^ q) / N) ^ q⁻¹
  rw [Real.div_rpow hsumFG hN.le, Real.div_rpow hsumF hN.le,
    Real.div_rpow hsumG hN.le]
  have hden : 0 ≤ N ^ q⁻¹ := Real.rpow_nonneg hN.le _
  calc
    (∑ x : Ω, |f x + g x| ^ q) ^ q⁻¹ / N ^ q⁻¹ ≤
        ((∑ x : Ω, |f x| ^ q) ^ q⁻¹ +
          (∑ x : Ω, |g x| ^ q) ^ q⁻¹) / N ^ q⁻¹ :=
      div_le_div_of_nonneg_right (by simpa only [one_div] using h) hden
    _ = (∑ x : Ω, |f x| ^ q) ^ q⁻¹ / N ^ q⁻¹ +
        (∑ x : Ω, |g x| ^ q) ^ q⁻¹ / N ^ q⁻¹ := by ring

/-- Exercise 9.11(a,b), finite-uniform form: a mean-zero variable is
`(q,q,ρ)`-hypercontractive for every `q ≥ 1` and `0 ≤ ρ ≤ 1`. -/
theorem meanZero_qq_hypercontractive_real
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (q : ℝ) (hq : 1 ≤ q) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (a b : ℝ) :
    uniformLpNorm q (fun x ↦ a + ρ * b * X x) ≤
      uniformLpNorm q (fun x ↦ a + b * X x) := by
  let F : Ω → ℝ := fun x ↦ a + b * X x
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hone : uniformLpNorm q (fun _ : Ω ↦ (1 : ℝ)) = 1 := by
    unfold uniformLpNorm
    simp
  have hconst (c : ℝ) : uniformLpNorm q (fun _ : Ω ↦ c) = |c| := by
    calc
      uniformLpNorm q (fun _ : Ω ↦ c) =
          uniformLpNorm q (fun x : Ω ↦ c * (1 : ℝ)) := by
        congr 1
        funext x
        rw [mul_one]
      _ = |c| * uniformLpNorm q (fun _ : Ω ↦ (1 : ℝ)) :=
        uniformLpNorm_const_mul q c _ hqpos
      _ = |c| := by rw [hone, mul_one]
  have hFmean : (𝔼 x, F x) = a := by
    dsimp [F]
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    rw [← Finset.mul_expect, hmean, mul_zero, add_zero]
  have habs : |a| ≤ uniformLpNorm q F := by
    rw [← hFmean]
    exact abs_expect_le_uniformLpNorm q hq F
  calc
    uniformLpNorm q (fun x ↦ a + ρ * b * X x) =
        uniformLpNorm q
          (fun x ↦ (1 - ρ) * a + ρ * F x) := by
      congr 1
      funext x
      dsimp [F]
      ring
    _ ≤ uniformLpNorm q (fun _ : Ω ↦ (1 - ρ) * a) +
          uniformLpNorm q (fun x ↦ ρ * F x) :=
      uniformLpNorm_add_le q hq _ _
    _ = (1 - ρ) * |a| + ρ * uniformLpNorm q F := by
      rw [hconst, uniformLpNorm_const_mul q ρ F hqpos,
        abs_mul, abs_of_nonneg hρ0, abs_of_nonneg (sub_nonneg.mpr hρ1)]
    _ ≤ (1 - ρ) * uniformLpNorm q F + ρ * uniformLpNorm q F := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left habs (sub_nonneg.mpr hρ1)) le_rfl
    _ = uniformLpNorm q (fun x ↦ a + b * X x) := by
      dsimp [F]
      ring

/-- Exercise 9.11(a,b) in Definition 9.13's finite-exponent interface. -/
theorem meanZero_qq_hypercontractive
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (q : NNReal) (hq : (1 : ℝ) ≤ q) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsHypercontractiveRandomVariable (q : ℝ≥0∞) (q : ℝ≥0∞) ρ X := by
  intro a b
  rw [uniformLpNormENNReal_coe, uniformLpNormENNReal_coe]
  exact meanZero_qq_hypercontractive_real X hmean (q : ℝ) hq ρ hρ0 hρ1 a b

/-- The affine one-bit form of the noise-semigroup composition used in Exercise 9.17. -/
theorem IsHypercontractiveRandomVariable.comp
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p r q : ℝ≥0∞} {σ ρ : ℝ} {X : Ω → ℝ}
    (hpr : IsHypercontractiveRandomVariable p r σ X)
    (hrq : IsHypercontractiveRandomVariable r q ρ X) :
    IsHypercontractiveRandomVariable p q (ρ * σ) X := by
  intro a b
  calc
    uniformLpNormENNReal q (fun x ↦ a + (ρ * σ) * b * X x) =
        uniformLpNormENNReal q (fun x ↦ a + ρ * (σ * b) * X x) := by
      congr 1
      funext x
      ring
    _ ≤ uniformLpNormENNReal r (fun x ↦ a + (σ * b) * X x) :=
      hrq a (σ * b)
    _ ≤ uniformLpNormENNReal p (fun x ↦ a + b * X x) := hpr a b

/-- Exercise 9.11(c): for a mean-zero finite variable, hypercontractivity is monotone when the
correlation is decreased. -/
theorem IsHypercontractiveRandomVariable.mono_rho_of_meanZero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p q : NNReal} {X : Ω → ℝ} {rho rho' : ℝ}
    (hX : IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho X)
    (hmean : (𝔼 x, X x) = 0) (hp : (1 : ℝ) ≤ p)
    (hrho : 0 < rho) (hrho'0 : 0 ≤ rho') (hrho' : rho' ≤ rho) :
    IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho' X := by
  let σ : ℝ := rho' / rho
  have hσ0 : 0 ≤ σ := div_nonneg hrho'0 hrho.le
  have hσ1 : σ ≤ 1 := (div_le_one hrho).2 hrho'
  have hpp := meanZero_qq_hypercontractive X hmean p hp σ hσ0 hσ1
  have hcomp := hpp.comp hX
  have heq : rho * σ = rho' := by
    dsimp [σ]
    field_simp
  rwa [heq] at hcomp

/-- Sharpness of normalized Hölder on a nonempty finite uniform space: the `L^q` norm has a
dual witness of `L^p` norm at most one. -/
theorem exists_uniformLpNorm_dual
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q p : ℝ) (hpq : q.HolderConjugate p) (f : Ω → ℝ) :
    ∃ g : Ω → ℝ,
      uniformLpNorm p g ≤ 1 ∧ uniformInner f g = uniformLpNorm q f := by
  classical
  let N : ℝ := Fintype.card Ω
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos
  let F : Ω → NNReal := fun x ↦ ⟨|f x|, abs_nonneg _⟩
  rcases (NNReal.isGreatest_Lp (Finset.univ : Finset Ω) F hpq).1 with
    ⟨G, hG, hFG⟩
  let c : ℝ := N ^ p⁻¹
  let g : Ω → ℝ := fun x ↦
    c * ((SignType.sign (f x) : SignType) : ℝ) * (G x : ℝ)
  refine ⟨g, ?_, ?_⟩
  · have hp0 : 0 ≤ p := hpq.symm.nonneg
    have hpne : p ≠ 0 := hpq.symm.ne_zero
    have hc : 0 ≤ c := Real.rpow_nonneg hN.le _
    have hcPow : c ^ p = N := by
      dsimp [c]
      rw [← Real.rpow_mul hN.le]
      have hexp : p⁻¹ * p = 1 := inv_mul_cancel₀ hpne
      rw [hexp, Real.rpow_one]
    have hGreal : (∑ x : Ω, (G x : ℝ) ^ p) ≤ 1 := by
      exact_mod_cast hG
    have hterm (x : Ω) : |g x| ^ p ≤ (c * (G x : ℝ)) ^ p := by
      have hs : |((SignType.sign (f x) : SignType) : ℝ)| ≤ 1 := by
        rw [sign_apply]
        split_ifs <;> norm_num
      have hGx : 0 ≤ (G x : ℝ) := NNReal.coe_nonneg (G x)
      have habs : |g x| ≤ c * (G x : ℝ) := by
        dsimp [g]
        rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hGx]
        nlinarith [mul_nonneg hc hGx]
      exact Real.rpow_le_rpow (abs_nonneg _) habs hp0
    have hmoment : (𝔼 x : Ω, |g x| ^ p) ≤ 1 := by
      rw [Fintype.expect_eq_sum_div_card]
      change (∑ x : Ω, |g x| ^ p) / N ≤ 1
      calc
        (∑ x : Ω, |g x| ^ p) / N ≤
            (∑ x : Ω, (c * (G x : ℝ)) ^ p) / N :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun x _ ↦ hterm x) hN.le
        _ = c ^ p * (∑ x : Ω, (G x : ℝ) ^ p) / N := by
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [Real.mul_rpow hc (NNReal.coe_nonneg (G x))]
        _ = ∑ x : Ω, (G x : ℝ) ^ p := by
          rw [hcPow]
          exact mul_div_cancel_left₀ _ hN.ne'
        _ ≤ 1 := hGreal
    unfold uniformLpNorm
    calc
      (𝔼 x : Ω, |g x| ^ p) ^ p⁻¹ ≤ (1 : ℝ) ^ p⁻¹ :=
        Real.rpow_le_rpow
          (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hmoment hpq.symm.inv_nonneg
      _ = 1 := Real.one_rpow _
  · have hsumNonneg : 0 ≤ ∑ x : Ω, |f x| ^ q :=
      Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hFGreal :
        (∑ x : Ω, |f x| * (G x : ℝ)) =
          (∑ x : Ω, |f x| ^ q) ^ q⁻¹ := by
      have hcast := congrArg (fun z : NNReal ↦ (z : ℝ)) hFG
      push_cast at hcast
      have hFcoe (x : Ω) : (F x : ℝ) = |f x| := rfl
      simp_rw [hFcoe] at hcast
      simpa only [one_div] using hcast
    have hinner : uniformInner f g =
        c / N * (∑ x : Ω, |f x| * (G x : ℝ)) := by
      rw [uniformInner, RCLike.wInner_cWeight_eq_expect,
        Fintype.expect_eq_sum_div_card]
      change (∑ x : Ω, g x * f x) / N =
        c / N * (∑ x : Ω, |f x| * (G x : ℝ))
      rw [show (∑ x : Ω, g x * f x) =
          c * ∑ x : Ω, |f x| * (G x : ℝ) by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        calc
          c * ((SignType.sign (f x) : SignType) : ℝ) * (G x : ℝ) * f x =
              c * (f x * ((SignType.sign (f x) : SignType) : ℝ)) * (G x : ℝ) := by
                ring
          _ = c * (|f x| * (G x : ℝ)) := by rw [self_mul_sign]; ring]
      ring
    have hscale : N ^ p⁻¹ * N ^ q⁻¹ = N := by
      rw [← Real.rpow_add hN, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
    have hfactor : c / N = 1 / N ^ q⁻¹ := by
      dsimp [c]
      field_simp [hN.ne', ne_of_gt (Real.rpow_pos_of_pos hN q⁻¹)]
      simpa only [one_div] using hscale
    rw [hinner, hFGreal, hfactor]
    unfold uniformLpNorm
    rw [Fintype.expect_eq_sum_div_card]
    change 1 / N ^ q⁻¹ * (∑ x : Ω, |f x| ^ q) ^ q⁻¹ =
      ((∑ x : Ω, |f x| ^ q) / N) ^ q⁻¹
    rw [Real.div_rpow hsumNonneg hN.le]
    rw [one_div, inv_mul_eq_div]

/-- O'Donnell, Proposition 9.19, for a nonempty finite uniform probability space. -/
theorem selfAdjoint_dual_bound
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q p' q' C : ℝ)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (T : (Ω → ℝ) → (Ω → ℝ))
    (hself : ∀ f g : Ω → ℝ,
      uniformInner (T f) g = uniformInner f (T g))
    (hbound : ∀ f : Ω → ℝ,
      uniformLpNorm q (T f) ≤ C * uniformLpNorm p f)
    (g : Ω → ℝ) :
    uniformLpNorm p' (T g) ≤ C * uniformLpNorm q' g := by
  have hone : uniformLpNorm p (fun _ : Ω ↦ (1 : ℝ)) = 1 := by
    unfold uniformLpNorm
    simp
  have hC : 0 ≤ C := by
    have htest := hbound (fun _ : Ω ↦ (1 : ℝ))
    rw [hone, mul_one] at htest
    exact (uniformLpNorm_nonneg q (T (fun _ : Ω ↦ (1 : ℝ)))).trans htest
  rcases exists_uniformLpNorm_dual p' p hp.symm (T g) with
    ⟨f, hf, hdual⟩
  rw [← hdual, hself g f]
  calc
    uniformInner g (T f) ≤ uniformLpNorm q' g * uniformLpNorm q (T f) :=
      uniformInner_le_uniformLpNorm_mul hq.symm g (T f)
    _ ≤ uniformLpNorm q' g * (C * uniformLpNorm p f) := by
      exact mul_le_mul_of_nonneg_left (hbound f) (uniformLpNorm_nonneg q' g)
    _ = (C * uniformLpNorm q' g) * uniformLpNorm p f := by ring
    _ ≤ (C * uniformLpNorm q' g) * 1 := by
      exact mul_le_mul_of_nonneg_left hf
        (mul_nonneg hC (uniformLpNorm_nonneg q' g))
    _ = C * uniformLpNorm q' g := mul_one _

/-- Even and odd affine coefficients of an arbitrary function on one sign. -/
noncomputable def signEvenCoeff (f : Sign → ℝ) : ℝ := (f 1 + f (-1)) / 2

noncomputable def signOddCoeff (f : Sign → ℝ) : ℝ := (f 1 - f (-1)) / 2

theorem sign_affine_reconstruct (f : Sign → ℝ) (x : Sign) :
    f x = signEvenCoeff f + signOddCoeff f * signValue x := by
  rcases Int.units_eq_one_or x with rfl | rfl <;>
    simp [signEvenCoeff, signOddCoeff, signValue] <;> ring

/-- The one-bit affine noise map is self-adjoint. -/
theorem signAffine_selfAdjoint (ρ : ℝ) (f g : Sign → ℝ) :
    uniformInner
        (fun x : Sign ↦ signEvenCoeff f + ρ * signOddCoeff f * signValue x) g =
      uniformInner f
        (fun x : Sign ↦ signEvenCoeff g + ρ * signOddCoeff g * signValue x) := by
  rw [uniformInner, uniformInner, RCLike.wInner_cWeight_eq_expect,
    RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  norm_num [signEvenCoeff, signOddCoeff, signValue]
  ring

/-- O'Donnell, Theorem 9.17, for every finite real exponent `q > 2`. -/
theorem oneBit_twoQ
    (q a b ρ : ℝ) (hq : 2 < q) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / Real.sqrt (q - 1)) :
    uniformLpNorm q (fun x : Sign ↦ a + ρ * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
  let p : ℝ := q / (q - 1)
  have hq1 : 1 < q := lt_trans one_lt_two hq
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
  have hp1 : 1 ≤ p := hpq.symm.lt.le
  have hp2 : p ≤ 2 := by
    dsimp [p]
    rw [div_le_iff₀ (by linarith : 0 < q - 1)]
    linarith
  have hpSub : p - 1 = (q - 1)⁻¹ := by
    dsimp [p]
    field_simp [ne_of_gt (by linarith : 0 < q - 1)]
    ring
  have hroot : Real.sqrt (p - 1) = 1 / Real.sqrt (q - 1) := by
    rw [hpSub, Real.sqrt_inv, one_div]
  rcases exists_uniformLpNorm_dual q p hpq
      (fun x : Sign ↦ a + ρ * b * signValue x) with ⟨φ, hφ, hdual⟩
  let c := signEvenCoeff φ
  let d := signOddCoeff φ
  let Tφ : Sign → ℝ := fun x ↦ c + ρ * d * signValue x
  have hφaffine : φ = fun x ↦ c + d * signValue x := by
    funext x
    exact sign_affine_reconstruct φ x
  have hTφ : uniformLpNorm 2 Tφ ≤ uniformLpNorm p φ := by
    rw [hφaffine]
    exact oneBit_pTwo p c d ρ hp1 hp2 hρ0 (by rwa [hroot])
  have hself :
      uniformInner (fun x : Sign ↦ a + ρ * b * signValue x) φ =
        uniformInner (fun x : Sign ↦ a + b * signValue x) Tφ := by
    have hEven : signEvenCoeff (fun x : Sign ↦ a + b * signValue x) = a := by
      norm_num [signEvenCoeff, signValue]
      ring
    have hOdd : signOddCoeff (fun x : Sign ↦ a + b * signValue x) = b := by
      norm_num [signOddCoeff, signValue]
    have h := signAffine_selfAdjoint ρ
      (fun x : Sign ↦ a + b * signValue x) φ
    simpa only [hEven, hOdd, c, d, Tφ] using h
  rw [← hdual, hself]
  calc
    uniformInner (fun x : Sign ↦ a + b * signValue x) Tφ ≤
        uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) *
          uniformLpNorm 2 Tφ :=
      uniformInner_le_uniformLpNorm_mul Real.HolderConjugate.two_two _ _
    _ ≤ uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) *
          uniformLpNorm p φ := by
      exact mul_le_mul_of_nonneg_left hTφ (uniformLpNorm_nonneg 2 _)
    _ ≤ uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
      nlinarith [uniformLpNorm_nonneg 2 (fun x : Sign ↦ a + b * signValue x)]

/-- The sharp finite-`q` endpoint of Theorem 9.17. -/
theorem oneBit_twoQ_sharp
    (q a b : ℝ) (hq : 2 < q) :
    uniformLpNorm q
        (fun x : Sign ↦ a + (1 / Real.sqrt (q - 1)) * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) :=
  oneBit_twoQ q a b (1 / Real.sqrt (q - 1)) hq
    (by positivity) le_rfl

/-- The finite-exponent part of Theorem 9.17 in the hypercontractive-random-variable interface. -/
theorem uniformSign_twoQHypercontractive
    (q : NNReal) (hq : (2 : ℝ) < q) :
    IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (q : ℝ≥0∞)
      (1 / Real.sqrt ((q : ℝ) - 1)) signValue := by
  intro a b
  rw [uniformLpNormENNReal_coe]
  simp only [uniformLpNormENNReal, ENNReal.ofNat_ne_top, if_false,
    ENNReal.toReal_ofNat]
  exact oneBit_twoQ_sharp (q : ℝ) a b hq

/-! ## The dual-operator specialization -/

/-- Proposition 9.19 specialized to the `(2,4)` / `(4/3,2)` pair on a finite uniform space. -/
theorem selfAdjoint_fourThirdTwo_of_twoFour
    (T : ({−1,1}^[n] → ℝ) → ({−1,1}^[n] → ℝ))
    (hself : ∀ f g : {−1,1}^[n] → ℝ,
      uniformInner (T f) g = uniformInner f (T g))
    (hTwoFour : ∀ f : {−1,1}^[n] → ℝ,
      uniformLpNorm 4 (T f) ≤ uniformLpNorm 2 f)
    (g : {−1,1}^[n] → ℝ) :
    uniformLpNorm 2 (T g) ≤ uniformLpNorm (4 / 3 : ℝ) g := by
  have hFour : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  simpa using selfAdjoint_dual_bound
    (2 : ℝ) 4 2 (4 / 3 : ℝ) 1
    Real.HolderConjugate.two_two hFour T hself
    (fun f ↦ by simpa using hTwoFour f) g

end FABL
