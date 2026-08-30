/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.BiasedThresholdComplements

/-!
# Influence and coarse threshold for composed majority

Book item: Exercise 8.30(c)--(d).

This module completes the analysis of the odd-dimensional family
`composedMajority m : BooleanFunction (2 * m + 3)`.  It proves an exact total-influence
identity, explicit constant bounds of order `sqrt (2 * m + 3)`, and the coarse-threshold
conclusion for every fixed `epsilon < 1 / 4`.
-/

open Finset Set Filter
open scoped Asymptotics BigOperators BooleanCube Topology Real

@[expose] public section

namespace FABL

/-! ## Exercise 8.30(c): total influence -/

/-- The exact total influence of the composed-majority family.  The two distinguished
coordinates together contribute `1`, while every tail influence is halved. -/
theorem totalInfluence_composedMajority (m : ℕ) :
    totalInfluence (composedMajority m).toReal =
      1 + (1 / 2 : ℝ) * totalInfluence (majority (2 * m + 1)).toReal := by
  let q : ℝ := 1 / 2
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [q]
    constructor <;> norm_num
  have hsigma : biasSigma q ^ 2 = 1 := by
    rw [biasSigma_sq q ⟨hq.1.le, hq.2.le⟩]
    dsimp only [q]
    unfold biasVarianceScale
    norm_num
  have hlaw : biasedSignPMF q ⟨hq.1.le, hq.2.le⟩ = uniformPMF Sign := by
    dsimp only [q]
    exact biasedSignPMF_one_half_eq_uniform
  have htailRaw := hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
    q hq (majority (2 * m + 1)) (majority_monotone _)
  have htail : HasDerivAt
      (biasedMinusProbabilityPolynomial (majority (2 * m + 1)))
      (totalInfluence (majority (2 * m + 1)).toReal) q := by
    convert htailRaw using 1
    rw [hlaw, productTotalInfluence_uniformSign_eq_totalInfluence, hsigma, div_one]
  have hsq : HasDerivAt (fun p : ℝ ↦ p ^ 2) 1 q := by
    simpa [q] using (hasDerivAt_pow 2 q)
  have hcoefficient : HasDerivAt (fun p : ℝ ↦ 2 * p * (1 - p)) 0 q := by
    convert (((hasDerivAt_const q 2).mul (hasDerivAt_id q)).mul
      ((hasDerivAt_const q 1).sub (hasDerivAt_id q))) using 1
    all_goals first | rfl | norm_num [q]
  have hrhs : HasDerivAt
      (fun p : ℝ ↦ p ^ 2 + 2 * p * (1 - p) *
        biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p)
      (1 + (1 / 2 : ℝ) * totalInfluence (majority (2 * m + 1)).toReal) q := by
    convert hsq.add (hcoefficient.mul htail) using 1
    all_goals first | rfl | norm_num [q]
  have hformula :
      biasedMinusProbabilityPolynomial (composedMajority m) =ᶠ[𝓝 q]
        fun p : ℝ ↦ p ^ 2 + 2 * p * (1 - p) *
          biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with p hp
    exact composedMajority_probability_formula m p hp
  have hcomposed : HasDerivAt
      (biasedMinusProbabilityPolynomial (composedMajority m))
      (1 + (1 / 2 : ℝ) * totalInfluence (majority (2 * m + 1)).toReal) q :=
    hrhs.congr_of_eventuallyEq hformula
  have hraw := hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
    q hq (composedMajority m) (composedMajority_monotone m)
  have hcanonical : HasDerivAt
      (biasedMinusProbabilityPolynomial (composedMajority m))
      (totalInfluence (composedMajority m).toReal) q := by
    convert hraw using 1
    rw [hlaw, productTotalInfluence_uniformSign_eq_totalInfluence, hsigma, div_one]
  exact hcanonical.unique hcomposed

/-- The nonnegative remainder after the explicit square-root main term. -/
noncomputable def composedMajorityInfluenceError (m : ℕ) : ℝ :=
  totalInfluence (composedMajority m).toReal -
    (1 + Real.sqrt (2 / Real.pi) / 2 *
      Real.sqrt ((2 * m + 1 : ℕ) : ℝ))

/-- The composed-majority error is exactly half the odd-majority error from Chapter 2. -/
theorem composedMajorityInfluenceError_eq (m : ℕ) :
    composedMajorityInfluenceError m =
      (1 / 2 : ℝ) * oddMajorityTotalInfluenceError m := by
  rw [composedMajorityInfluenceError, totalInfluence_composedMajority,
    totalInfluence_majority_odd_eq_main_add_error]
  ring

/-- The exact nonnegative error interval for composed majority. -/
theorem composedMajorityInfluenceError_mem_Icc (m : ℕ) :
    composedMajorityInfluenceError m ∈ Set.Icc 0
      (1 / (2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ))) := by
  rw [composedMajorityInfluenceError_eq]
  have h := oddMajorityTotalInfluenceError_mem_Icc m
  constructor
  · exact mul_nonneg (by norm_num) h.1
  · calc
      (1 / 2 : ℝ) * oddMajorityTotalInfluenceError m ≤
          (1 / 2 : ℝ) * (1 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h.2 (by norm_num)
      _ = 1 / (2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by ring

/-- Exact main-term-plus-error expansion for the actual dimension `2m+3`. -/
theorem totalInfluence_composedMajority_eq_main_add_error (m : ℕ) :
    totalInfluence (composedMajority m).toReal =
      1 + Real.sqrt (2 / Real.pi) / 2 *
          Real.sqrt ((2 * m + 1 : ℕ) : ℝ) +
        composedMajorityInfluenceError m := by
  simp [composedMajorityInfluenceError]

/-- A simple explicit lower bound for the Gaussian majority constant. -/
theorem one_half_le_sqrt_two_div_pi :
    (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfrac : (1 / 2 : ℝ) ^ 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ hpi).2
    nlinarith [Real.pi_lt_four]
  exact (Real.le_sqrt (by norm_num) (div_nonneg (by norm_num) hpi.le)).2 hfrac

/-- A simple explicit upper bound for the Gaussian majority constant. -/
theorem sqrt_two_div_pi_le_one :
    Real.sqrt (2 / Real.pi) ≤ 1 := by
  rw [Real.sqrt_le_one]
  exact (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])

/-- The square root of the actual dimension `2m+3` is at most twice the square root of
the majority-tail dimension `2m+1`. -/
theorem sqrt_composedMajority_dimension_le (m : ℕ) :
    Real.sqrt ((2 * m + 3 : ℕ) : ℝ) ≤
      2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
  have htail : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hdim : 0 ≤ ((2 * m + 3 : ℕ) : ℝ) := by positivity
  apply (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt hdim, mul_pow, Real.sq_sqrt htail]
  norm_num
  exact_mod_cast (by omega : 2 * m + 3 ≤ 4 * (2 * m + 1))

/-- The tail dimension is no larger than the actual composed-majority dimension. -/
theorem sqrt_majorityTail_le_composedMajority_dimension (m : ℕ) :
    Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤
      Real.sqrt ((2 * m + 3 : ℕ) : ℝ) := by
  apply Real.sqrt_le_sqrt
  exact_mod_cast (by omega : 2 * m + 1 ≤ 2 * m + 3)

/-- Exercise 8.30(c), explicit lower constant in the actual dimension `2m+3`. -/
theorem totalInfluence_composedMajority_lower (m : ℕ) :
    (1 / 8 : ℝ) * Real.sqrt ((2 * m + 3 : ℕ) : ℝ) ≤
      totalInfluence (composedMajority m).toReal := by
  have herror := (composedMajorityInfluenceError_mem_Icc m).1
  rw [totalInfluence_composedMajority_eq_main_add_error]
  have hdim := sqrt_composedMajority_dimension_le m
  have hconstant := one_half_le_sqrt_two_div_pi
  have hsqrt : 0 ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  calc
    (1 / 8 : ℝ) * Real.sqrt ((2 * m + 3 : ℕ) : ℝ) ≤
        (1 / 4 : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by nlinarith
    _ ≤ Real.sqrt (2 / Real.pi) / 2 *
        Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by nlinarith
    _ ≤ 1 + Real.sqrt (2 / Real.pi) / 2 *
          Real.sqrt ((2 * m + 1 : ℕ) : ℝ) +
        composedMajorityInfluenceError m := by linarith

/-- Exercise 8.30(c), explicit upper constant in the actual dimension `2m+3`. -/
theorem totalInfluence_composedMajority_upper (m : ℕ) :
    totalInfluence (composedMajority m).toReal ≤
      2 * Real.sqrt ((2 * m + 3 : ℕ) : ℝ) := by
  let tail : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  let dim : ℝ := ((2 * m + 3 : ℕ) : ℝ)
  have htail : 0 < tail := by dsimp only [tail]; positivity
  have hdim : 0 < dim := by dsimp only [dim]; positivity
  have hsqrtTail : 1 ≤ Real.sqrt tail := by
    rw [Real.le_sqrt (by norm_num) htail.le]
    dsimp only [tail]
    norm_num
  have hsqrtDim : 1 ≤ Real.sqrt dim := by
    rw [Real.le_sqrt (by norm_num) hdim.le]
    dsimp only [dim]
    norm_num
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have htailDim : Real.sqrt tail ≤ Real.sqrt dim := by
    dsimp only [tail, dim]
    exact sqrt_majorityTail_le_composedMajority_dimension m
  have hrecip : 1 / Real.sqrt tail ≤ 1 := by
    exact (div_le_one (Real.sqrt_pos.2 htail)).2 hsqrtTail
  have herror := (composedMajorityInfluenceError_mem_Icc m).2
  have hconstant := sqrt_two_div_pi_le_one
  rw [totalInfluence_composedMajority_eq_main_add_error]
  change 1 + Real.sqrt (2 / Real.pi) / 2 * Real.sqrt tail +
      composedMajorityInfluenceError m ≤ 2 * Real.sqrt dim
  have herror' : composedMajorityInfluenceError m ≤ 1 / 2 := by
    calc
      composedMajorityInfluenceError m ≤ 1 / (2 * Real.sqrt tail) := by
        simpa only [tail] using herror
      _ = (1 / 2 : ℝ) * (1 / Real.sqrt tail) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ = 1 / 2 := by ring
  nlinarith [Real.sqrt_nonneg tail]

/-- Exercise 8.30(c) in literal asymptotic notation, with respect to the actual dimension. -/
theorem totalInfluence_composedMajority_isTheta_sqrt_dimension :
    (fun m ↦ totalInfluence (composedMajority m).toReal) =Θ[Filter.atTop]
      (fun m ↦ Real.sqrt ((2 * m + 3 : ℕ) : ℝ)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [] with m
    rw [Real.norm_eq_abs, abs_of_nonneg (totalInfluence_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact totalInfluence_composedMajority_upper m
  · apply Asymptotics.IsBigO.of_bound 8
    filter_upwards [] with m
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (totalInfluence_nonneg _)]
    nlinarith [totalInfluence_composedMajority_lower m]

/-! ## Exercise 8.30(d): coarse threshold -/

/-- The natural arity parameter for the composed-majority sequence. -/
def composedMajorityArity (m : ℕ) : ℕ := 2 + (2 * m + 1)

/-- The composed-majority sequence as a dependent family. -/
noncomputable def composedMajorityFamily (m : ℕ) : BooleanFunction (composedMajorityArity m) :=
  composedMajority m

theorem composedMajorityFamily_monotone (m : ℕ) :
    Monotone (composedMajorityFamily m) :=
  composedMajority_monotone m

theorem composedMajorityFamily_isNonconstant (m : ℕ) :
    IsNonconstantCubeFunction (composedMajorityFamily m) :=
  composedMajority_isNonconstant m

/-- At the critical probability `1/2`, the normalizing variance scale is exactly one, so
normalized and unnormalized threshold widths coincide for this family. -/
theorem normalizedThresholdWidth_composedMajority_eq_thresholdWidth
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2)) (m : ℕ) :
    normalizedThresholdWidth composedMajorityArity composedMajorityFamily
        composedMajorityFamily_monotone composedMajorityFamily_isNonconstant
        epsilon hepsilon m =
      thresholdWidth epsilon hepsilon (composedMajority m)
        (composedMajority_monotone m) (composedMajority_isNonconstant m) := by
  unfold normalizedThresholdWidth composedMajorityFamily composedMajorityArity
  rw [criticalProbability_composedMajority]
  norm_num [biasVarianceScale]

/-- A fixed point strictly between `sqrt epsilon` and `1/2`. -/
noncomputable def composedMajorityThresholdProbe (epsilon : ℝ) : ℝ :=
  (Real.sqrt epsilon + 1 / 2) / 2

theorem composedMajorityThresholdProbe_mem_Ioo
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    composedMajorityThresholdProbe epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hsqrtPos : 0 < Real.sqrt epsilon := Real.sqrt_pos.2 hepsilon.1
  have hsqrtLt : Real.sqrt epsilon < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hepsilon.2
  unfold composedMajorityThresholdProbe
  constructor <;> linarith

theorem one_sub_composedMajorityThresholdProbe_mem_Ioo
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    1 - composedMajorityThresholdProbe epsilon ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hprobe := composedMajorityThresholdProbe_mem_Ioo epsilon hepsilon
  constructor <;> linarith [hprobe.1, hprobe.2]

/-- The lower limiting branch is strictly above `epsilon` at the probe point. -/
theorem epsilon_lt_composedMajorityThresholdProbe_sq
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    epsilon < composedMajorityThresholdProbe epsilon ^ 2 := by
  have hsqrtSq := Real.sq_sqrt hepsilon.1.le
  have hsqrtPos : 0 < Real.sqrt epsilon := Real.sqrt_pos.2 hepsilon.1
  have hsqrtLt : Real.sqrt epsilon < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hepsilon.2
  unfold composedMajorityThresholdProbe
  nlinarith

/-- The two fixed probes leave the positive normalized-width margin
`1/2 - sqrt epsilon`. -/
theorem one_sub_two_mul_composedMajorityThresholdProbe
    (epsilon : ℝ) :
    1 - 2 * composedMajorityThresholdProbe epsilon =
      1 / 2 - Real.sqrt epsilon := by
  unfold composedMajorityThresholdProbe
  ring

/-- The Exercise 8.30 assumption `epsilon < 1/4` supplies the general threshold-width
hypothesis `epsilon < 1/2`. -/
theorem epsilon_mem_Ioo_half_of_mem_Ioo_quarter
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩

/-- Quantitative core of Exercise 8.30(d): eventually the normalized threshold width is
bounded below by the fixed positive margin `1/2 - sqrt epsilon`. -/
theorem eventually_composedMajority_normalizedThresholdWidth_gt
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      1 / 2 - Real.sqrt epsilon <
        normalizedThresholdWidth composedMajorityArity composedMajorityFamily
          composedMajorityFamily_monotone composedMajorityFamily_isNonconstant
          epsilon (epsilon_mem_Ioo_half_of_mem_Ioo_quarter epsilon hepsilon) m := by
  let a := composedMajorityThresholdProbe epsilon
  let b := 1 - a
  have ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    exact composedMajorityThresholdProbe_mem_Ioo epsilon hepsilon
  have hb : b ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    exact one_sub_composedMajorityThresholdProbe_mem_Ioo epsilon hepsilon
  have haSq : epsilon < a ^ 2 := by
    exact epsilon_lt_composedMajorityThresholdProbe_sq epsilon hepsilon
  have hlowerLimit := tendsto_composedMajority_probability_of_lt_half a ha
  have hupperLimit := tendsto_composedMajority_probability_of_half_lt b hb
  have hlower : ∀ᶠ m : ℕ in Filter.atTop,
      epsilon < biasedMinusProbabilityPolynomial (composedMajority m) a :=
    (tendsto_order.mp hlowerLimit).1 epsilon haSq
  have hupperLimitLt : 1 - (1 - b) ^ 2 < 1 - epsilon := by
    dsimp only [b]
    have hab : 1 - (1 - a) = a := by ring
    rw [hab]
    linarith
  have hupper : ∀ᶠ m : ℕ in Filter.atTop,
      biasedMinusProbabilityPolynomial (composedMajority m) b < 1 - epsilon :=
    (tendsto_order.mp hupperLimit).2 (1 - epsilon) hupperLimitLt
  filter_upwards [hlower, hupper] with m hmLower hmUpper
  let hepsilonHalf := epsilon_mem_Ioo_half_of_mem_Ioo_quarter epsilon hepsilon
  let p0 := thresholdLowerParameter epsilon hepsilonHalf (composedMajority m)
    (composedMajority_monotone m) (composedMajority_isNonconstant m)
  let p1 := thresholdUpperParameter epsilon hepsilonHalf (composedMajority m)
    (composedMajority_monotone m) (composedMajority_isNonconstant m)
  have hp0Ioo : p0 ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [p0, thresholdLowerParameter]
    exact biasedProbabilityLevel_mem_Ioo (composedMajority m)
      (composedMajority_monotone m) (composedMajority_isNonconstant m) epsilon
      ⟨hepsilon.1, hepsilon.2.trans (by norm_num)⟩
  have hp1Ioo : p1 ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [p1, thresholdUpperParameter]
    exact biasedProbabilityLevel_mem_Ioo (composedMajority m)
      (composedMajority_monotone m) (composedMajority_isNonconstant m) (1 - epsilon)
      ⟨by linarith [hepsilon.2], by linarith [hepsilon.1]⟩
  have hF0 : biasedMinusProbabilityPolynomial (composedMajority m) p0 = epsilon := by
    exact biasedMinusProbabilityPolynomial_thresholdLowerParameter epsilon hepsilonHalf
      (composedMajority m) (composedMajority_monotone m)
        (composedMajority_isNonconstant m)
  have hF1 : biasedMinusProbabilityPolynomial (composedMajority m) p1 = 1 - epsilon := by
    exact biasedMinusProbabilityPolynomial_thresholdUpperParameter epsilon hepsilonHalf
      (composedMajority m) (composedMajority_monotone m)
        (composedMajority_isNonconstant m)
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial
    (composedMajority m) (composedMajority_monotone m)
      (composedMajority_isNonconstant m)
  have hp0Lt : p0 < a := by
    by_contra hnot
    have hmono := hstrict.monotoneOn
      ⟨ha.1.le, ha.2.trans (by norm_num) |>.le⟩
      ⟨hp0Ioo.1.le, hp0Ioo.2.le⟩ (not_lt.mp hnot)
    change biasedMinusProbabilityPolynomial (composedMajority m) a ≤
      biasedMinusProbabilityPolynomial (composedMajority m) p0 at hmono
    rw [hF0] at hmono
    linarith
  have hbLt : b < p1 := by
    by_contra hnot
    have hmono := hstrict.monotoneOn
      ⟨hp1Ioo.1.le, hp1Ioo.2.le⟩
      ⟨(by linarith [hb.1] : (0 : ℝ) ≤ b), hb.2.le⟩ (not_lt.mp hnot)
    change biasedMinusProbabilityPolynomial (composedMajority m) p1 ≤
      biasedMinusProbabilityPolynomial (composedMajority m) b at hmono
    rw [hF1] at hmono
    linarith
  rw [normalizedThresholdWidth_composedMajority_eq_thresholdWidth]
  change 1 / 2 - Real.sqrt epsilon < p1 - p0
  rw [← one_sub_two_mul_composedMajorityThresholdProbe]
  dsimp only [a] at hp0Lt
  dsimp only [a, b] at hbLt
  linarith

/-- The normalized threshold widths do not converge to zero for any fixed
`epsilon ∈ (0, 1/4)`. -/
theorem composedMajority_normalizedThresholdWidth_not_tendsto_zero
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ¬Tendsto
      (normalizedThresholdWidth composedMajorityArity composedMajorityFamily
        composedMajorityFamily_monotone composedMajorityFamily_isNonconstant
        epsilon (epsilon_mem_Ioo_half_of_mem_Ioo_quarter epsilon hepsilon))
      Filter.atTop (nhds 0) := by
  let margin := 1 / 2 - Real.sqrt epsilon
  have hsqrtLt : Real.sqrt epsilon < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    exact hepsilon.2
  have hmargin : 0 < margin := by
    dsimp only [margin]
    linarith
  intro hzero
  have hlarge := eventually_composedMajority_normalizedThresholdWidth_gt
    epsilon hepsilon
  have hsmall : ∀ᶠ m : ℕ in Filter.atTop,
      normalizedThresholdWidth composedMajorityArity composedMajorityFamily
          composedMajorityFamily_monotone composedMajorityFamily_isNonconstant
          epsilon (epsilon_mem_Ioo_half_of_mem_Ioo_quarter epsilon hepsilon) m <
        margin / 2 :=
    (tendsto_order.mp hzero).2 (margin / 2) (by linarith)
  obtain ⟨m, hmLarge, hmSmall⟩ := (hlarge.and hsmall).exists
  dsimp only [margin] at hmSmall
  linarith

/-- Exercise 8.30(d): despite total influence of order `sqrt n`, the composed-majority
sequence has a coarse threshold for every fixed `epsilon < 1/4`. -/
theorem composedMajority_hasCoarseThreshold
    (epsilon : ℝ) (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasCoarseThreshold composedMajorityArity composedMajorityFamily
      composedMajorityFamily_monotone composedMajorityFamily_isNonconstant
      epsilon (epsilon_mem_Ioo_half_of_mem_Ioo_quarter epsilon hepsilon) := by
  exact composedMajority_normalizedThresholdWidth_not_tendsto_zero epsilon hepsilon

end FABL
