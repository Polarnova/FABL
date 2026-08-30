/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.Reasonableness
public import FABL.Chapter04.KKL
public import Mathlib.Topology.UnitInterval

/-!
# The real-valued counterexample to Boolean KKL

Book item: Exercise 9.20.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- The normalized sum of `n` independent uniform signs. -/
noncomputable def kklNormalizedRademacherSum (n : ℕ) : {−1,1}^[n] → ℝ :=
  linearForm fun _ ↦ (Real.sqrt (n : ℝ))⁻¹

/-- Projection to the interval `[-1,1]`. -/
noncomputable def truncateUnit (z : ℝ) : ℝ :=
  (Set.projIcc (-1 : ℝ) 1 (by norm_num) z : ℝ)

/-- Exercise 9.20's real-valued function. -/
noncomputable def truncatedNormalizedRademacherSum (n : ℕ) : {−1,1}^[n] → ℝ :=
  fun x ↦ truncateUnit (kklNormalizedRademacherSum n x)

theorem normalizedRademacherSum_secondMoment (n : ℕ) (hn : 0 < n) :
    (𝔼 x : {−1,1}^[n], kklNormalizedRademacherSum n x ^ 2) = 1 := by
  rw [kklNormalizedRademacherSum, expect_linearForm_sq]
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnReal.le
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_univ, Fintype.card_fin]
  field_simp [Real.sqrt_ne_zero'.mpr hnReal]
  nlinarith

theorem normalizedRademacherSum_fourthMoment_le_three (n : ℕ) (hn : 0 < n) :
    (𝔼 x : {−1,1}^[n], kklNormalizedRademacherSum n x ^ 4) ≤ 3 := by
  rw [kklNormalizedRademacherSum, expect_linearForm_fourth]
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnReal.le
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_univ, Fintype.card_fin]
  change 3 * ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 2) ^ 2 -
      2 * ((n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ ^ 4) ≤ 3
  have hsqrtNe : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnReal
  have hsq : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, hsqrt]
  have hfour : (Real.sqrt (n : ℝ))⁻¹ ^ 4 = (n : ℝ)⁻¹ ^ 2 := by
    calc
      (Real.sqrt (n : ℝ))⁻¹ ^ 4 =
          ((Real.sqrt (n : ℝ))⁻¹ ^ 2) ^ 2 := by ring
      _ = (n : ℝ)⁻¹ ^ 2 := by rw [hsq]
  rw [hsq, hfour]
  have hnInv : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnReal
  field_simp
  nlinarith

/-- Sign-cube negation as an involutive equivalence. -/
def negateSignCubeEquiv (n : ℕ) : {−1,1}^[n] ≃ {−1,1}^[n] where
  toFun x i := -x i
  invFun x i := -x i
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem normalizedRademacherSum_neg (n : ℕ) (x : {−1,1}^[n]) :
    kklNormalizedRademacherSum n (negateSignCubeEquiv n x) =
      -kklNormalizedRademacherSum n x := by
  unfold kklNormalizedRademacherSum linearForm negateSignCubeEquiv
  simp only [Equiv.coe_fn_mk, signValue]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  norm_num

theorem truncateUnit_neg (z : ℝ) : truncateUnit (-z) = -truncateUnit z := by
  unfold truncateUnit
  by_cases hzlow : z ≤ -1
  · rw [Set.projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1)
        (by linarith : (1 : ℝ) ≤ -z),
      Set.projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) hzlow]
    norm_num
  by_cases hzhigh : 1 ≤ z
  · rw [Set.projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1)
        (by linarith : -z ≤ (-1 : ℝ)),
      Set.projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1) hzhigh]
  have hzmem : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hzlow, le_of_not_ge hzhigh⟩
  have hnzmem : -z ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> linarith [hzmem.1, hzmem.2]
  rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hnzmem,
    Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hzmem]

theorem truncatedNormalizedRademacherSum_neg (n : ℕ) (x : {−1,1}^[n]) :
    truncatedNormalizedRademacherSum n (negateSignCubeEquiv n x) =
      -truncatedNormalizedRademacherSum n x := by
  unfold truncatedNormalizedRademacherSum
  rw [normalizedRademacherSum_neg, truncateUnit_neg]

theorem mean_truncatedNormalizedRademacherSum (n : ℕ) :
    mean (truncatedNormalizedRademacherSum n) = 0 := by
  have hneg :
      (𝔼 x : {−1,1}^[n], truncatedNormalizedRademacherSum n x) =
        𝔼 x : {−1,1}^[n],
          truncatedNormalizedRademacherSum n (negateSignCubeEquiv n x) := by
    symm
    apply Fintype.expect_equiv (negateSignCubeEquiv n)
    intro x
    rfl
  simp_rw [truncatedNormalizedRademacherSum_neg] at hneg
  rw [Finset.expect_neg_distrib] at hneg
  unfold mean
  linarith

theorem truncateUnit_sq_ge_half_of_sq_gt_half {z : ℝ}
    (hz : (1 / 2 : ℝ) < z ^ 2) :
    (1 / 2 : ℝ) ≤ truncateUnit z ^ 2 := by
  unfold truncateUnit
  by_cases hzlow : z ≤ -1
  · rw [Set.projIcc_of_le_left (by norm_num : (-1 : ℝ) ≤ 1) hzlow]
    norm_num
  by_cases hzhigh : 1 ≤ z
  · rw [Set.projIcc_of_right_le (by norm_num : (-1 : ℝ) ≤ 1) hzhigh]
    norm_num
  have hzmem : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_not_ge hzlow, le_of_not_ge hzhigh⟩
  rw [Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) hzmem]
  exact hz.le

theorem pmfEventProbability_mono
    {Ω : Type*} [Fintype Ω] (p : PMF Ω) {P Q : Ω → Prop}
    (hPQ : ∀ x, P x → Q x) :
    pmfEventProbability p P ≤ pmfEventProbability p Q := by
  classical
  unfold pmfEventProbability
  apply pmfExpectation_mono
  intro x
  by_cases hP : P x
  · simp [hP, hPQ x hP]
  · by_cases hQ : Q x <;> simp [hP, hQ]

/-- Exercise 9.20's dimension-free variance lower bound. -/
theorem variance_truncatedNormalizedRademacherSum_ge
    (n : ℕ) (hn : 0 < n) :
    (1 / 24 : ℝ) ≤ variance (truncatedNormalizedRademacherSum n) := by
  let Z := kklNormalizedRademacherSum n
  let T := truncatedNormalizedRademacherSum n
  let law := uniformPMF ({−1,1}^[n])
  have hsecond : pmfExpectation law (fun x ↦ Z x ^ 2) = 1 := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    exact normalizedRademacherSum_secondMoment n hn
  have hfourth : pmfExpectation law (fun x ↦ Z x ^ 4) ≤ 3 := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    exact normalizedRademacherSum_fourthMoment_le_three n hn
  have hpaley := pmfPaleyZygmund law (fun x ↦ Z x ^ 2)
    (fun x ↦ sq_nonneg (Z x)) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  rw [hsecond] at hpaley
  norm_num at hpaley
  have hYsq : pmfExpectation law (fun x ↦ (Z x ^ 2) ^ 2) ≤ 3 := by
    have heq : (fun x ↦ (Z x ^ 2) ^ 2) = (fun x ↦ Z x ^ 4) := by
      funext x
      ring
    rw [heq]
    exact hfourth
  have hprobNonneg := pmfEventProbability_nonneg law
    (fun x ↦ (1 / 2 : ℝ) < Z x ^ 2)
  have hprob : (1 / 12 : ℝ) ≤
      pmfEventProbability law (fun x ↦ (1 / 2 : ℝ) < Z x ^ 2) := by
    have hpaley' : (1 / 4 : ℝ) ≤
        pmfEventProbability law (fun x ↦ (1 / 2 : ℝ) < Z x ^ 2) *
          pmfExpectation law (fun x ↦ (Z x ^ 2) ^ 2) := by
      exact hpaley
    nlinarith
  have hsubset :
      pmfEventProbability law (fun x ↦ (1 / 2 : ℝ) < Z x ^ 2) ≤
        pmfEventProbability law (fun x ↦ (1 / 2 : ℝ) ≤ T x ^ 2) := by
    apply pmfEventProbability_mono
    intro x hx
    exact truncateUnit_sq_ge_half_of_sq_gt_half hx
  have hlower := mul_pmfEventProbability_le_expectation law
    (fun x ↦ T x ^ 2) (fun x ↦ sq_nonneg (T x)) (1 / 2 : ℝ)
  have hmoment : (1 / 24 : ℝ) ≤ pmfExpectation law (fun x ↦ T x ^ 2) := by
    nlinarith
  have hmean : mean T = 0 := mean_truncatedNormalizedRademacherSum n
  rw [variance, hmean]
  simp only [sub_zero]
  rw [pmfExpectation_uniformPMF_eq_expect] at hmoment
  exact hmoment

theorem abs_truncateUnit_le_one (z : ℝ) : |truncateUnit z| ≤ 1 := by
  unfold truncateUnit
  have hz := (Set.projIcc (-1 : ℝ) 1 (by norm_num) z).property
  exact abs_le.mpr hz

theorem normalizedRademacherSum_setCoordinate_sub
    (n : ℕ) (i : Fin n) (x : {−1,1}^[n]) :
    kklNormalizedRademacherSum n (setCoordinate x i 1) -
        kklNormalizedRademacherSum n (setCoordinate x i (-1)) =
      2 * (Real.sqrt (n : ℝ))⁻¹ := by
  unfold kklNormalizedRademacherSum linearForm
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [setCoordinate, signValue]
    ring
  · intro j _ hji
    simp [setCoordinate, hji]
  · simp

theorem abs_discreteDerivative_truncatedNormalizedRademacherSum_le
    (n : ℕ) (hn : 0 < n) (i : Fin n) (x : {−1,1}^[n]) :
    |discreteDerivative i (truncatedNormalizedRademacherSum n) x| ≤
      (Real.sqrt (n : ℝ))⁻¹ := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
  have hlip := Set.abs_projIcc_sub_projIcc
    (a := (-1 : ℝ)) (b := 1)
    (c := kklNormalizedRademacherSum n (setCoordinate x i 1))
    (d := kklNormalizedRademacherSum n (setCoordinate x i (-1))) (by norm_num)
  change |truncateUnit (kklNormalizedRademacherSum n (setCoordinate x i 1)) -
      truncateUnit (kklNormalizedRademacherSum n (setCoordinate x i (-1)))| ≤
    |kklNormalizedRademacherSum n (setCoordinate x i 1) -
      kklNormalizedRademacherSum n (setCoordinate x i (-1))| at hlip
  rw [normalizedRademacherSum_setCoordinate_sub,
    abs_of_nonneg (mul_nonneg (by norm_num) hc)] at hlip
  rw [discreteDerivative_apply]
  change |(truncateUnit (kklNormalizedRademacherSum n (setCoordinate x i 1)) -
      truncateUnit (kklNormalizedRademacherSum n (setCoordinate x i (-1)))) / 2| ≤ _
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- Every coordinate influence in the real-valued KKL counterexample is at most `1/n`. -/
theorem influence_truncatedNormalizedRademacherSum_le
    (n : ℕ) (hn : 0 < n) (i : Fin n) :
    influence (truncatedNormalizedRademacherSum n) i ≤ 1 / (n : ℝ) := by
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnReal.le
  have hInvSq : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = 1 / (n : ℝ) := by
    rw [inv_pow, hsqrt, one_div]
  unfold influence
  calc
    (𝔼 x, discreteDerivative i (truncatedNormalizedRademacherSum n) x ^ 2) ≤
        𝔼 _x : {−1,1}^[n], (Real.sqrt (n : ℝ))⁻¹ ^ 2 := by
      apply Finset.expect_le_expect
      intro x _
      have habs := abs_discreteDerivative_truncatedNormalizedRademacherSum_le n hn i x
      have hpow := pow_le_pow_left₀ (abs_nonneg _ ) habs 2
      simpa [sq_abs] using hpow
    _ = 1 / (n : ℝ) := by rw [Fintype.expect_const, hInvSq]

/-- For sufficiently large dimension, the Boolean KKL lower bound would exceed every coordinate
influence of this bounded real-valued function. -/
theorem truncatedNormalizedRademacherSum_violates_boolean_kkl_scale
    (n : ℕ) (hn : 0 < n) (hlog : 2400 < Real.log (n : ℝ)) :
    ∀ i : Fin n,
      influence (truncatedNormalizedRademacherSum n) i <
        variance (truncatedNormalizedRademacherSum n) * Real.log (n : ℝ) /
          (100 * (n : ℝ)) := by
  intro i
  have hInf := influence_truncatedNormalizedRademacherSum_le n hn i
  have hvar := variance_truncatedNormalizedRademacherSum_ge n hn
  have hnReal : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < 100 * (n : ℝ) := by positivity
  calc
    influence (truncatedNormalizedRademacherSum n) i ≤ 1 / (n : ℝ) := hInf
    _ < (1 / 24 : ℝ) * Real.log (n : ℝ) / (100 * (n : ℝ)) := by
      rw [div_lt_iff₀ hnReal]
      field_simp [hnReal.ne']
      nlinarith
    _ ≤ variance (truncatedNormalizedRademacherSum n) * Real.log (n : ℝ) /
        (100 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact mul_le_mul_of_nonneg_right hvar (le_of_lt (lt_trans (by norm_num) hlog))

end FABL
