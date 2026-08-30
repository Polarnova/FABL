/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter03.KushilevitzMansour
public import FABL.Chapter09.LargeFourierCoefficient
public import FABL.Chapter08.RecursiveNANDComposition
public import Mathlib.Data.Nat.Sqrt

/-!
# Learning consequences of small total influence

Book item: Exercise 9.21(a--c).

This module gives target-independent finite oracle programs.  Part (a) uses membership queries;
part (b) estimates singleton coefficients before selecting a data-dependent low-degree family and
uses random examples only; part (c) derives the required influence bound from the OS inequality
and the leaf-count entropy bound.  Every learner comes with pathwise oracle and charged-work
bounds; `LearningConsequencesResources` supplies the separate fixed-accuracy polynomial
certificates for those public budgets.
-/

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BooleanCube ENNReal Topology

@[expose] public section

namespace FABL

variable {n : ℕ}

local instance learningConsequencesSignMeasurableSpace : MeasurableSpace Sign := ⊤

local instance learningConsequencesSignMeasurableSingletonClass :
    MeasurableSingletonClass Sign where
  measurableSet_singleton _ := by simp

/-! ## A target-independent Friedgut--KM schedule -/

/-- A positive rational upper bound for total influence.  Rational input makes the scheduler
finitely representable; its coercion to `ℝ` is the mathematical influence bound. -/
abbrev PositiveInfluenceBound := {q : ℚ // 0 < q}

/-- The internal Fourier-tail error is one eighth of the requested classification error. -/
def learningConsequencesInternalError (ε : PositiveLearningParameter) : ℚ :=
  ε.1 / 8

theorem learningConsequencesInternalError_pos
    (ε : PositiveLearningParameter) :
    0 < learningConsequencesInternalError ε := by
  exact div_pos ε.2.1 (by norm_num)

/-- The target-independent integral cutoff `ceil(8t/ε)`. -/
def learningConsequencesDegree
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℕ :=
  Nat.ceil (t.1 / learningConsequencesInternalError ε)

/-- The target-independent influential-coordinate threshold
`(ε/8)^2 t^(-2) 9^(-k)`. -/
def learningConsequencesThreshold
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℚ :=
  learningConsequencesInternalError ε ^ 2 / t.1 ^ 2 *
    (1 / 9 : ℚ) ^ learningConsequencesDegree t ε

theorem learningConsequencesThreshold_pos
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    0 < learningConsequencesThreshold t ε := by
  unfold learningConsequencesThreshold
  exact mul_pos
    (div_pos (sq_pos_of_pos (learningConsequencesInternalError_pos ε))
      (sq_pos_of_pos t.2))
    (pow_pos (by norm_num) _)

/-- A uniform cardinal cap for every coordinate set used by either learner.  The factor two
also accommodates the possible false positives in the sample-only monotone learner. -/
def learningConsequencesCoordinateCap
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℕ :=
  Nat.ceil (2 * t.1 / learningConsequencesThreshold t ε)

/-- Uniform size bound for all degree-at-most-`k` families supported on a capped coordinate set. -/
def learningConsequencesFamilyBound
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℕ :=
  (learningConsequencesDegree t ε + 1) *
    (learningConsequencesCoordinateCap t ε + 1) ^
      learningConsequencesDegree t ε

theorem learningConsequencesFamilyBound_pos
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    0 < learningConsequencesFamilyBound t ε := by
  unfold learningConsequencesFamilyBound
  exact Nat.mul_pos (Nat.succ_pos _)
    (pow_pos (Nat.succ_pos _) _)

/-- The finite family appearing in the proof for a particular target.  It is a proof witness;
the KM program below sees only the public numerical bound, not this target-dependent family. -/
noncomputable def learningConsequencesTargetFamily
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter) : Finset (Finset (Fin n)) :=
  lowDegreeSubsets
    (influentialCoordinates target
      (learningConsequencesThreshold t ε : ℝ))
    (learningConsequencesDegree t ε)

/-- Fourier mass outside low-degree subsets of the threshold-influential coordinates is bounded
by the low-degree noninfluential mass plus the high-degree tail. -/
theorem fourierWeightOutside_lowDegreeSubsets_influential_le_add
    (target : BooleanFunction n) (τ : ℝ) (k : ℕ) :
    fourierWeightOutside target.toReal
        (↑(lowDegreeSubsets (influentialCoordinates target τ) k) :
          Set (Finset (Fin n))) ≤
      lowDegreeOutsideInfluentialMass target τ k +
        fourierWeightAbove k target.toReal := by
  classical
  unfold fourierWeightOutside lowDegreeOutsideInfluentialMass fourierWeightAbove fourierWeight
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hJ : S ⊆ influentialCoordinates target τ
  · by_cases hk : S.card ≤ k
    · have hngt : ¬k < S.card := Nat.not_lt_of_ge hk
      simp [hJ, hk, hngt]
    · have hgt : k < S.card := Nat.lt_of_not_ge hk
      simp [hJ, hk, hgt]
  · by_cases hk : S.card ≤ k
    · have hngt : ¬k < S.card := Nat.not_lt_of_ge hk
      simp [hJ, hk, hngt]
    · have hgt : k < S.card := Nat.lt_of_not_ge hk
      simp [hJ, hk, hgt]

/-- The square root of the public threshold has the cancellation form used by Theorem 9.28. -/
theorem sqrt_learningConsequencesThreshold
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    Real.sqrt (learningConsequencesThreshold t ε : ℝ) =
      (learningConsequencesInternalError ε : ℝ) / (t.1 : ℝ) *
        (1 / 3 : ℝ) ^ learningConsequencesDegree t ε := by
  let r : ℝ :=
    (learningConsequencesInternalError ε : ℝ) / (t.1 : ℝ) *
      (1 / 3 : ℝ) ^ learningConsequencesDegree t ε
  have hr : 0 ≤ r := by
    dsimp [r]
    have hη : 0 ≤ (learningConsequencesInternalError ε : ℝ) := by
      exact_mod_cast (learningConsequencesInternalError_pos ε).le
    have ht : 0 ≤ (t.1 : ℝ) := by exact_mod_cast t.2.le
    exact mul_nonneg (div_nonneg hη ht) (pow_nonneg (by norm_num) _)
  have hthreshold : (learningConsequencesThreshold t ε : ℝ) = r ^ 2 := by
    dsimp [learningConsequencesThreshold, r]
    norm_num only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_one]
    have hnine : ((1 / 9 : ℝ) ^ learningConsequencesDegree t ε) =
        ((1 / 3 : ℝ) ^ learningConsequencesDegree t ε) ^ 2 := by
      rw [sq, ← mul_pow]
      norm_num
    rw [hnine, mul_pow, div_pow]
    ring
  rw [hthreshold, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

/-- The public degree cutoff leaves at most `ε/8` Fourier mass above it whenever `I[f] ≤ t`. -/
theorem spectrum_concentrated_up_to_learningConsequencesDegree
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    IsFourierSpectrumConcentratedUpTo target.toReal
      (learningConsequencesInternalError ε : ℝ)
      (learningConsequencesDegree t ε) := by
  have hη : 0 < (learningConsequencesInternalError ε : ℝ) := by
    exact_mod_cast learningConsequencesInternalError_pos ε
  apply (isFourierSpectrumConcentratedUpTo_totalInfluence_div
    target.toReal hη).mono_cutoff
  calc
    totalInfluence target.toReal /
        (learningConsequencesInternalError ε : ℝ) ≤
        (t.1 : ℝ) / (learningConsequencesInternalError ε : ℝ) :=
      div_le_div_of_nonneg_right hI hη.le
    _ ≤ learningConsequencesDegree t ε := by
      exact_mod_cast (Nat.le_ceil
        (t.1 / learningConsequencesInternalError ε))

/-- The target-dependent proof family carries all but `ε/4` of the Fourier mass. -/
theorem learningConsequencesTargetFamily_spectrum_concentrated
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    IsFourierSpectrumConcentratedOn target.toReal ((ε.1 : ℝ) / 4)
      (↑(learningConsequencesTargetFamily target t ε) :
        Set (Finset (Fin n))) := by
  let η : ℝ := (learningConsequencesInternalError ε : ℝ)
  let τ : ℝ := (learningConsequencesThreshold t ε : ℝ)
  let k := learningConsequencesDegree t ε
  have hη : 0 < η := by
    dsimp [η]
    exact_mod_cast learningConsequencesInternalError_pos ε
  have hτ : 0 < τ := by
    dsimp [τ]
    exact_mod_cast learningConsequencesThreshold_pos t ε
  have hlow : lowDegreeOutsideInfluentialMass target τ k ≤ η := by
    calc
      lowDegreeOutsideInfluentialMass target τ k ≤
          (3 : ℝ) ^ k * Real.sqrt τ * totalInfluence target.toReal :=
        lowDegreeOutsideInfluentialMass_le target τ k
      _ = η / (t.1 : ℝ) * totalInfluence target.toReal := by
        dsimp [τ, k]
        rw [sqrt_learningConsequencesThreshold]
        rw [show (3 : ℝ) ^ learningConsequencesDegree t ε *
            ((learningConsequencesInternalError ε : ℝ) / (t.1 : ℝ) *
              (1 / 3 : ℝ) ^ learningConsequencesDegree t ε) =
            (learningConsequencesInternalError ε : ℝ) / (t.1 : ℝ) by
          have ht : (t.1 : ℝ) ≠ 0 := by exact_mod_cast t.2.ne'
          field_simp [ht]
          ring_nf
          rw [mul_assoc, ← mul_pow]
          norm_num]
      _ ≤ η := by
        have ht : 0 < (t.1 : ℝ) := by exact_mod_cast t.2
        rw [div_mul_eq_mul_div, div_le_iff₀ ht]
        nlinarith
  have htail : fourierWeightAbove k target.toReal ≤ η := by
    have hdegree := spectrum_concentrated_up_to_learningConsequencesDegree
      target t ε hI
    simpa [k, η, IsFourierSpectrumConcentratedUpTo,
      fourierWeightAboveReal_natCast] using hdegree
  unfold IsFourierSpectrumConcentratedOn
  change fourierWeightOutside target.toReal
      (↑(lowDegreeSubsets (influentialCoordinates target τ) k) :
        Set (Finset (Fin n))) ≤ _
  calc
    fourierWeightOutside target.toReal
        (↑(lowDegreeSubsets (influentialCoordinates target τ) k) :
          Set (Finset (Fin n))) ≤
        lowDegreeOutsideInfluentialMass target τ k +
          fourierWeightAbove k target.toReal :=
      fourierWeightOutside_lowDegreeSubsets_influential_le_add target τ k
    _ ≤ 2 * η := by simpa [two_mul] using add_le_add hlow htail
    _ = (ε.1 : ℝ) / 4 := by
      dsimp [η, learningConsequencesInternalError]
      norm_num
      ring

/-- The threshold-influential coordinate set is bounded by the public coordinate cap. -/
theorem card_influentialCoordinates_learningConsequencesThreshold_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    (influentialCoordinates target
      (learningConsequencesThreshold t ε : ℝ)).card ≤
        learningConsequencesCoordinateCap t ε := by
  have hτ : 0 < (learningConsequencesThreshold t ε : ℝ) := by
    exact_mod_cast learningConsequencesThreshold_pos t ε
  have hcard := card_influentialCoordinates_le_div target hτ
  have hreal :
      ((influentialCoordinates target
        (learningConsequencesThreshold t ε : ℝ)).card : ℝ) ≤
        (2 * t.1 / learningConsequencesThreshold t ε : ℚ) := by
    calc
      ((influentialCoordinates target
        (learningConsequencesThreshold t ε : ℝ)).card : ℝ) ≤
          totalInfluence target.toReal /
            (learningConsequencesThreshold t ε : ℝ) := hcard
      _ ≤ (t.1 : ℝ) /
          (learningConsequencesThreshold t ε : ℝ) :=
        div_le_div_of_nonneg_right hI hτ.le
      _ ≤ (2 * t.1 : ℝ) /
          (learningConsequencesThreshold t ε : ℝ) := by
        gcongr
        nlinarith [show (0 : ℝ) < (t.1 : ℝ) by exact_mod_cast t.2]
      _ = (2 * t.1 / learningConsequencesThreshold t ε : ℚ) := by
        norm_num
  have hceil :
      ((2 * t.1 / learningConsequencesThreshold t ε : ℚ) : ℝ) ≤
        (learningConsequencesCoordinateCap t ε : ℝ) := by
    exact_mod_cast (Nat.le_ceil
      (2 * t.1 / learningConsequencesThreshold t ε))
  exact_mod_cast hreal.trans hceil

/-- The target-dependent witness family satisfies the target-independent KM family bound. -/
theorem card_learningConsequencesTargetFamily_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    (learningConsequencesTargetFamily target t ε).card ≤
      learningConsequencesFamilyBound t ε := by
  let J := influentialCoordinates target
    (learningConsequencesThreshold t ε : ℝ)
  let k := learningConsequencesDegree t ε
  calc
    (learningConsequencesTargetFamily target t ε).card ≤
        (k + 1) * (J.card + 1) ^ k := by
      simpa [learningConsequencesTargetFamily, J, k] using
        card_lowDegreeSubsets_le J k
    _ ≤ (k + 1) * (learningConsequencesCoordinateCap t ε + 1) ^ k := by
      gcongr
      exact card_influentialCoordinates_learningConsequencesThreshold_le
        target t ε hI
    _ = learningConsequencesFamilyBound t ε := by
      rfl

/-- Exercise 9.21(a)'s target-independent membership-query program. -/
noncomputable def boundedInfluenceQueryLearningProgram
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    LearningProgram n .queries (SparseFourierHypothesis n) :=
  kushilevitzMansourProgramForBound ε
    (learningConsequencesFamilyBound t ε)

/-- Exercise 9.21(a): the membership-query learner fails with probability at most `1/10`. -/
theorem boundedInfluenceQueryLearningProgram_failureProbability_le_one_tenth
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    LearningProgram.eventProbability
        (boundedInfluenceQueryLearningProgram n t ε) target
        (fun outcome ↦
          (ε.1 : ℝ) < relativeHammingDist target outcome.1.evaluate) ≤
      (1 / 10 : ℝ) := by
  unfold boundedInfluenceQueryLearningProgram
  exact kushilevitzMansourProgramForBound_failureProbability_le_one_tenth
    target ε (learningConsequencesFamilyBound t ε)
    (learningConsequencesTargetFamily target t ε)
    (card_learningConsequencesTargetFamily_le target t ε hI)
    (learningConsequencesTargetFamily_spectrum_concentrated target t ε hI)

/-- Every execution path of the query learner satisfies the explicit KM query bound. -/
theorem boundedInfluenceQueryLearningProgram_queries_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (boundedInfluenceQueryLearningProgram n t ε)).support) :
    (outcome.2.queries : ℚ) ≤
      2 ^ 40 * (n + 1) ^ 2 *
        (learningConsequencesFamilyBound t ε + 1) ^ 8 / ε.1 ^ 10 := by
  exact kushilevitzMansourProgramForBound_queries_polynomial_cast_le
    target ε (learningConsequencesFamilyBound t ε) outcome
      (by simpa [boundedInfluenceQueryLearningProgram] using houtcome)

/-- Every execution path of the query learner satisfies the explicit KM charged-work bound. -/
theorem boundedInfluenceQueryLearningProgram_work_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (boundedInfluenceQueryLearningProgram n t ε)).support) :
    (outcome.2.work : ℚ) ≤
      2 ^ 42 * (n + 1) ^ 3 *
        (learningConsequencesFamilyBound t ε + 1) ^ 8 / ε.1 ^ 10 := by
  exact kushilevitzMansourProgramForBound_work_polynomial_cast_le
    target ε (learningConsequencesFamilyBound t ε) outcome
      (by simpa [boundedInfluenceQueryLearningProgram] using houtcome)

/-! ## A target-independent random-example learner for monotone functions -/

/-- The singleton Fourier family used by the first sampling stage. -/
def singletonFourierFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image fun i ↦ {i}

@[simp] theorem singleton_mem_singletonFourierFamily (i : Fin n) :
    {i} ∈ singletonFourierFamily n := by
  simp [singletonFourierFamily]

theorem card_singletonFourierFamily (n : ℕ) :
    (singletonFourierFamily n).card = n := by
  rw [singletonFourierFamily,
    Finset.card_image_of_injective _ Finset.singleton_injective]
  simp

/-- Accuracy used to discover influential singleton coefficients.  Capping by `1/2` makes this
a legal finite scheduler parameter even when the public influence threshold exceeds two. -/
def singletonInfluenceAccuracy
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    PositiveLearningParameter := by
  let a : ℚ := min (learningConsequencesThreshold t ε / 4) (1 / 2)
  have hleft : 0 < learningConsequencesThreshold t ε / 4 :=
    div_pos (learningConsequencesThreshold_pos t ε) (by norm_num)
  have ha : 0 < a := lt_min hleft (by norm_num)
  exact ⟨a, ha, min_le_right _ _⟩

theorem singletonInfluenceAccuracy_value
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    (singletonInfluenceAccuracy t ε).1 =
      min (learningConsequencesThreshold t ε / 4) (1 / 2) := rfl

theorem singletonInfluenceAccuracy_le_quarter_threshold
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    (singletonInfluenceAccuracy t ε).1 ≤
      learningConsequencesThreshold t ε / 4 := by
  exact min_le_left _ _

/-- Per-singleton confidence `1/(20(n+1))`; the extra one totalizes dimension zero. -/
def singletonInfluenceConfidence (n : ℕ) : PositiveLearningParameter := by
  have hden : (0 : ℚ) < 20 * (n + 1) := by positivity
  refine ⟨(1 : ℚ) / (20 * (n + 1)), div_pos zero_lt_one hden, ?_⟩
  rw [div_le_iff₀ hden]
  have hn : (0 : ℚ) ≤ n := by positivity
  nlinarith

def singletonInfluenceSampleCount
    (n : ℕ) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter) : ℕ :=
  fourierEstimatorSampleCount (singletonInfluenceAccuracy t ε)
    (singletonInfluenceConfidence n)

/-- Coordinates selected from the empirical singleton Fourier coefficients before enforcing the
public cardinal cap. -/
def empiricalInfluentialCoordinatesUncapped
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (samples : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → ({−1,1}^[n] × Sign)) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦
    learningConsequencesThreshold t ε - (singletonInfluenceAccuracy t ε).1 ≤
      empiricalFourierCoeff ({i} : Finset (Fin n))
        (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩)

/-- Hard capping keeps every execution path polynomial.  On the simultaneous-accuracy event the
cap is proved inactive, so it does not remove any genuinely influential coordinate. -/
def empiricalInfluentialCoordinates
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (samples : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → ({−1,1}^[n] × Sign)) :
    Finset (Fin n) :=
  let raw := empiricalInfluentialCoordinatesUncapped t ε samples
  if raw.card ≤ learningConsequencesCoordinateCap t ε then raw else ∅

theorem card_empiricalInfluentialCoordinates_le
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (samples : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → ({−1,1}^[n] × Sign)) :
    (empiricalInfluentialCoordinates t ε samples).card ≤
      learningConsequencesCoordinateCap t ε := by
  let raw := empiricalInfluentialCoordinatesUncapped t ε samples
  by_cases h : raw.card ≤ learningConsequencesCoordinateCap t ε
  · simp [empiricalInfluentialCoordinates, raw, h]
  · simp [empiricalInfluentialCoordinates, raw, h]

/-- Pure first-stage output after inserting the target labels into a uniform input matrix. -/
def empiricalInfluentialCoordinatesFromInputs
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (sampleInputs : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → {−1,1}^[n]) :
    Finset (Fin n) :=
  empiricalInfluentialCoordinates t ε fun S j ↦
    (sampleInputs S j, target (sampleInputs S j))

/-- The actual first-stage random-example program.  Its work charge covers every empirical
coefficient and the final scan of the `n` coordinates. -/
def monotoneInfluenceSelectionProgram
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    LearningProgram n .randomExamples (Finset (Fin n)) :=
  let family := singletonFourierFamily n
  let m := singletonInfluenceSampleCount n t ε
  .randomExampleMatrixOutput family m (family.card * m * (n + 1) + n)
    (empiricalInfluentialCoordinates t ε)

/-- Exact pathwise first-stage cost. -/
theorem monotoneInfluenceSelectionProgram_cost_eq
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (outcome : Finset (Fin n) × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (monotoneInfluenceSelectionProgram n t ε)).support) :
    outcome.2 =
      ⟨n * singletonInfluenceSampleCount n t ε, 0,
        n * singletonInfluenceSampleCount n t ε +
          n * singletonInfluenceSampleCount n t ε * (n + 1) + n⟩ := by
  simp only [monotoneInfluenceSelectionProgram,
    LearningProgram.runWithCost] at houtcome
  unfold LearningProgram.randomExampleMatrixOutputLaw at houtcome
  rw [PMF.mem_support_map_iff] at houtcome
  rcases houtcome with ⟨sampleInputs, _, rfl⟩
  simp only [LearningProgram.randomExampleMatrixOutcome,
    card_singletonFourierFamily]
  congr 1
  omega

/-- Every selected coordinate set, including those produced on statistically bad matrices, gives
a low-degree family below the target-independent family bound. -/
theorem card_lowDegreeSubsets_empiricalInfluentialCoordinates_le
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (samples : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → ({−1,1}^[n] × Sign)) :
    (lowDegreeSubsets (empiricalInfluentialCoordinates t ε samples)
      (learningConsequencesDegree t ε)).card ≤
        learningConsequencesFamilyBound t ε := by
  calc
    (lowDegreeSubsets (empiricalInfluentialCoordinates t ε samples)
      (learningConsequencesDegree t ε)).card ≤
        (learningConsequencesDegree t ε + 1) *
          ((empiricalInfluentialCoordinates t ε samples).card + 1) ^
            learningConsequencesDegree t ε :=
      card_lowDegreeSubsets_le _ _
    _ ≤ (learningConsequencesDegree t ε + 1) *
        (learningConsequencesCoordinateCap t ε + 1) ^
          learningConsequencesDegree t ε := by
      gcongr
      exact card_empiricalInfluentialCoordinates_le t ε samples
    _ = learningConsequencesFamilyBound t ε := rfl

/-- Coordinates with influence at least half the public threshold satisfy the same public cap. -/
theorem card_halfThresholdInfluentialCoordinates_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    (influentialCoordinates target
      ((learningConsequencesThreshold t ε : ℝ) / 2)).card ≤
        learningConsequencesCoordinateCap t ε := by
  have hτ : 0 < (learningConsequencesThreshold t ε : ℝ) := by
    exact_mod_cast learningConsequencesThreshold_pos t ε
  have hcard := card_influentialCoordinates_le_div target (half_pos hτ)
  have hreal :
      ((influentialCoordinates target
        ((learningConsequencesThreshold t ε : ℝ) / 2)).card : ℝ) ≤
        ((2 * t.1 / learningConsequencesThreshold t ε : ℚ) : ℝ) := by
    calc
      ((influentialCoordinates target
        ((learningConsequencesThreshold t ε : ℝ) / 2)).card : ℝ) ≤
          totalInfluence target.toReal /
            ((learningConsequencesThreshold t ε : ℝ) / 2) := hcard
      _ = 2 * totalInfluence target.toReal /
          (learningConsequencesThreshold t ε : ℝ) := by ring
      _ ≤ 2 * (t.1 : ℝ) /
          (learningConsequencesThreshold t ε : ℝ) := by gcongr
      _ = ((2 * t.1 / learningConsequencesThreshold t ε : ℚ) : ℝ) := by
        norm_num
  have hceil :
      ((2 * t.1 / learningConsequencesThreshold t ε : ℚ) : ℝ) ≤
        (learningConsequencesCoordinateCap t ε : ℝ) := by
    exact_mod_cast (Nat.le_ceil
      (2 * t.1 / learningConsequencesThreshold t ε))
  exact_mod_cast hreal.trans hceil

/-- For monotone Boolean targets the singleton Fourier coefficient is the Boolean influence. -/
theorem fourierCoeff_singleton_eq_booleanInfluence_of_monotone
    (target : BooleanFunction n) (htarget : Monotone target) (i : Fin n) :
    fourierCoeff target.toReal {i} = booleanInfluence target i := by
  rw [booleanInfluence_eq_influence_toReal,
    influence_eq_fourierCoeff_singleton_of_monotone target htarget i]

/-- Simultaneous singleton accuracy implies both required properties of the data-dependent set:
all threshold-influential coordinates are retained, and the public cap is inactive. -/
theorem influentialCoordinates_subset_empiricalInfluentialCoordinates_of_no_bad
    (target : BooleanFunction n) (htarget : Monotone target)
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ))
    (sampleInputs : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → {−1,1}^[n])
    (hgood : ∀ S : singletonFourierFamily n,
      sampleInputs ∉ finiteFamilyCoefficientBadSetWithParameters target
        (singletonFourierFamily n) (singletonInfluenceAccuracy t ε)
          (singletonInfluenceConfidence n) S) :
    influentialCoordinates target (learningConsequencesThreshold t ε : ℝ) ⊆
      empiricalInfluentialCoordinatesFromInputs target t ε sampleInputs := by
  let samples : singletonFourierFamily n →
      Fin (singletonInfluenceSampleCount n t ε) → ({−1,1}^[n] × Sign) :=
    fun S j ↦ (sampleInputs S j, target (sampleInputs S j))
  let raw := empiricalInfluentialCoordinatesUncapped t ε samples
  have hestimate (i : Fin n) :
      |(empiricalFourierCoeff ({i} : Finset (Fin n))
          (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩) : ℝ) -
        fourierCoeff target.toReal {i}| <
          ((singletonInfluenceAccuracy t ε).1 : ℝ) := by
    have h := hgood ⟨{i}, singleton_mem_singletonFourierFamily i⟩
    change ¬((singletonInfluenceAccuracy t ε).1 : ℝ) ≤
      |realEmpiricalFourierCoeff target {i}
        (sampleInputs ⟨{i}, singleton_mem_singletonFourierFamily i⟩) -
          fourierCoeff target.toReal {i}| at h
    rw [← empiricalFourierCoeff_cast] at h
    exact lt_of_not_ge h
  have htrueSubset :
      influentialCoordinates target
          (learningConsequencesThreshold t ε : ℝ) ⊆ raw := by
    intro i hi
    have hinfluence := (mem_influentialCoordinates target
      (learningConsequencesThreshold t ε : ℝ) i).mp hi
    have hcoeff := fourierCoeff_singleton_eq_booleanInfluence_of_monotone
      target htarget i
    have hselectedReal :
        ((learningConsequencesThreshold t ε -
          (singletonInfluenceAccuracy t ε).1 : ℚ) : ℝ) ≤
          (empiricalFourierCoeff ({i} : Finset (Fin n))
            (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩) : ℝ) := by
      rw [Rat.cast_sub]
      have hest := hestimate i
      rw [hcoeff] at hest
      rcases (abs_lt.mp hest) with ⟨hlower, _⟩
      linarith
    have hselected :
        learningConsequencesThreshold t ε -
            (singletonInfluenceAccuracy t ε).1 ≤
          empiricalFourierCoeff ({i} : Finset (Fin n))
            (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩) := by
      exact_mod_cast hselectedReal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hselected⟩
  have hrawSubset : raw ⊆ influentialCoordinates target
      ((learningConsequencesThreshold t ε : ℝ) / 2) := by
    intro i hi
    have hselected :
        learningConsequencesThreshold t ε -
            (singletonInfluenceAccuracy t ε).1 ≤
          empiricalFourierCoeff ({i} : Finset (Fin n))
            (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩) :=
      (Finset.mem_filter.mp hi).2
    have hselectedReal :
        ((learningConsequencesThreshold t ε : ℚ) : ℝ) -
            ((singletonInfluenceAccuracy t ε).1 : ℝ) ≤
          (empiricalFourierCoeff ({i} : Finset (Fin n))
            (samples ⟨{i}, singleton_mem_singletonFourierFamily i⟩) : ℝ) := by
      exact_mod_cast hselected
    have ha : ((singletonInfluenceAccuracy t ε).1 : ℝ) ≤
        (learningConsequencesThreshold t ε : ℝ) / 4 := by
      exact_mod_cast singletonInfluenceAccuracy_le_quarter_threshold t ε
    have hcoeff := fourierCoeff_singleton_eq_booleanInfluence_of_monotone
      target htarget i
    have hinfluence : (learningConsequencesThreshold t ε : ℝ) / 2 ≤
        booleanInfluence target i := by
      rw [← hcoeff]
      have hest := hestimate i
      rcases (abs_lt.mp hest) with ⟨_, hupper⟩
      linarith
    exact (mem_influentialCoordinates target
      ((learningConsequencesThreshold t ε : ℝ) / 2) i).2 hinfluence
  have hrawCard : raw.card ≤ learningConsequencesCoordinateCap t ε :=
    (Finset.card_le_card hrawSubset).trans
      (card_halfThresholdInfluentialCoordinates_le target t ε hI)
  simpa [empiricalInfluentialCoordinatesFromInputs,
    empiricalInfluentialCoordinates, samples, raw, hrawCard] using htrueSubset

/-- A selected set is bad if it misses a genuinely influential coordinate or exceeds the public
cap.  The latter disjunct is impossible for the actual first-stage output but makes the generic
bind continuation theorem uniformly resource-bounded. -/
def monotoneSelectionBad
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter) (J : Finset (Fin n)) : Prop :=
  ¬influentialCoordinates target (learningConsequencesThreshold t ε : ℝ) ⊆ J ∨
    learningConsequencesCoordinateCap t ε < J.card

/-- The first-stage discovery failure probability is at most `1/20`. -/
theorem monotoneInfluenceSelectionProgram_failureProbability_le_one_twentieth
    (target : BooleanFunction n) (htarget : Monotone target)
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    LearningProgram.eventProbability
        (monotoneInfluenceSelectionProgram n t ε) target
        (fun outcome ↦ monotoneSelectionBad target t ε outcome.1) ≤
      (1 / 20 : ℝ) := by
  let family := singletonFourierFamily n
  let accuracy := singletonInfluenceAccuracy t ε
  let confidence := singletonInfluenceConfidence n
  let m := singletonInfluenceSampleCount n t ε
  let failure : Set (family → Fin m → {−1,1}^[n]) :=
    {sampleInputs | monotoneSelectionBad target t ε
      (empiricalInfluentialCoordinatesFromInputs target t ε sampleInputs)}
  have hsubset : failure ⊆
      ⋃ S : family,
        finiteFamilyCoefficientBadSetWithParameters target family
          accuracy confidence S := by
    intro sampleInputs hfailure
    by_contra hnotBad
    have hgood : ∀ S : family,
        sampleInputs ∉ finiteFamilyCoefficientBadSetWithParameters target family
          accuracy confidence S := by
      intro S hbad
      exact hnotBad (Set.mem_iUnion.mpr ⟨S, hbad⟩)
    have hinclusion :=
      influentialCoordinates_subset_empiricalInfluentialCoordinates_of_no_bad
        target htarget t ε hI sampleInputs
          (by simpa [family, accuracy, confidence] using hgood)
    have hcard :
        (empiricalInfluentialCoordinatesFromInputs target t ε sampleInputs).card ≤
          learningConsequencesCoordinateCap t ε := by
      exact card_empiricalInfluentialCoordinates_le t ε _
    have hnotFailure : ¬monotoneSelectionBad target t ε
        (empiricalInfluentialCoordinatesFromInputs target t ε sampleInputs) := by
      rw [monotoneSelectionBad, not_or]
      exact ⟨not_not.mpr hinclusion, Nat.not_lt_of_ge hcard⟩
    exact hnotFailure hfailure
  unfold LearningProgram.eventProbability
  change ((LearningProgram.runWithCost target
    (monotoneInfluenceSelectionProgram n t ε)).toOuterMeasure
      {outcome | monotoneSelectionBad target t ε outcome.1}).toReal ≤ _
  rw [show LearningProgram.runWithCost target
      (monotoneInfluenceSelectionProgram n t ε) =
        LearningProgram.randomExampleMatrixOutputLaw target family m
          (family.card * m * (n + 1) + n)
          (empiricalInfluentialCoordinates t ε) by
        rfl]
  rw [LearningProgram.randomExampleMatrixOutputLaw_toOuterMeasure_apply]
  have hpreimage :
      LearningProgram.randomExampleMatrixOutcome target family m
          (family.card * m * (n + 1) + n)
          (empiricalInfluentialCoordinates t ε) ⁻¹'
        {outcome | monotoneSelectionBad target t ε outcome.1} = failure := by
    rfl
  rw [hpreimage]
  have hmeasure :
      ((LearningProgram.randomExampleMatrixInputLaw family m).toOuterMeasure
        failure).toReal =
        (LearningProgram.randomExampleMatrixInputLaw family m).toMeasure.real
          failure := by
    exact congrArg ENNReal.toReal
      ((LearningProgram.randomExampleMatrixInputLaw family m).toMeasure_apply_eq_toOuterMeasure
        failure).symm
  rw [hmeasure]
  calc
    (LearningProgram.randomExampleMatrixInputLaw family m).toMeasure.real failure ≤
        (LearningProgram.randomExampleMatrixInputLaw family m).toMeasure.real
          (⋃ S : family,
            finiteFamilyCoefficientBadSetWithParameters target family
              accuracy confidence S) := MeasureTheory.measureReal_mono hsubset
    _ ≤ (family.card : ℝ) * (confidence.1 : ℝ) := by
      dsimp [m, singletonInfluenceSampleCount]
      exact measure_finiteFamily_someCoefficientBadSetWithParameters_le
        target family accuracy confidence
    _ ≤ (1 / 20 : ℝ) := by
      rw [show family.card = n by simpa [family] using card_singletonFourierFamily n]
      rw [show ((confidence.1 : ℚ) : ℝ) =
          1 / (20 * (n + 1) : ℝ) by
        norm_num [confidence, singletonInfluenceConfidence]]
      have hn : (0 : ℝ) ≤ n := by positivity
      have hden : (0 : ℝ) < 20 * (n + 1) := by positivity
      rw [div_eq_mul_inv, mul_inv_rev]
      field_simp
      nlinarith

/-! ### The bounded dynamic-family second stage -/

/-- A family-size-independent coefficient accuracy, valid for every nonempty family of size at
most `M`. -/
def boundedFamilyCoefficientAccuracy
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M) :
    PositiveLearningParameter := by
  have hden : (0 : ℚ) < 2 * M := by positivity
  refine ⟨ε.1 / (2 * M), div_pos ε.2.1 hden, ?_⟩
  rw [div_le_iff₀ hden]
  have hMone : (1 : ℚ) ≤ M := by exact_mod_cast hM
  nlinarith [ε.2.2]

/-- A family-size-independent confidence allocation with total budget `1/20`. -/
def boundedFamilyCoefficientConfidence (M : ℕ) (hM : 0 < M) :
    PositiveLearningParameter := by
  have hden : (0 : ℚ) < 20 * M := by positivity
  refine ⟨(1 : ℚ) / (20 * M), div_pos zero_lt_one hden, ?_⟩
  rw [div_le_iff₀ hden]
  have hMone : (1 : ℚ) ≤ M := by exact_mod_cast hM
  nlinarith

def boundedFamilySampleCount
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M) : ℕ :=
  fourierEstimatorSampleCount (boundedFamilyCoefficientAccuracy ε M hM)
    (boundedFamilyCoefficientConfidence M hM)

/-- The random-example estimator for an arbitrary dynamically selected family, scheduled only
from its public cardinal bound. -/
def boundedFiniteFamilyFourierEstimatorProgram
    (𝓕 : Finset (Finset (Fin n))) (ε : PositiveLearningParameter)
    (M : ℕ) (hM : 0 < M) :
    LearningProgram n .randomExamples (SparseFourierHypothesis n) :=
  finiteFamilyFourierEstimatorProgramWithSamples 𝓕
    (boundedFamilySampleCount ε M hM)

theorem boundedFamilyCoefficientAccuracy_le_finiteFamilyCoefficientAccuracy
    (𝓕 : Finset (Finset (Fin n))) (h𝓕 : 𝓕.Nonempty)
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M)
    (hcard : 𝓕.card ≤ M) :
    (boundedFamilyCoefficientAccuracy ε M hM).1 ≤
      (finiteFamilyCoefficientAccuracy 𝓕 h𝓕 ε).1 := by
  have hF : (0 : ℚ) < 𝓕.card := by
    exact_mod_cast Finset.card_pos.mpr h𝓕
  have hMrat : (0 : ℚ) < M := by exact_mod_cast hM
  change ε.1 / (2 * M) ≤ ε.1 / (2 * 𝓕.card)
  apply div_le_div_of_nonneg_left ε.2.1.le
  · positivity
  · exact_mod_cast (Nat.mul_le_mul_left 2 hcard)

/-- Outside all parameterized coefficient-bad events, the bounded-family output is
`ε`-accurate whenever its family carries all but `ε/2` Fourier mass. -/
theorem relativeHammingDist_boundedFiniteFamilyOutput_le_of_no_bad
    (target : BooleanFunction n) (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕.Nonempty) (ε : PositiveLearningParameter)
    (M : ℕ) (hM : 0 < M) (hcard : 𝓕.card ≤ M)
    (sampleInputs : 𝓕 → Fin (boundedFamilySampleCount ε M hM) → {−1,1}^[n])
    (hconcentration : IsFourierSpectrumConcentratedOn target.toReal
      ((ε.1 : ℝ) / 2) (↑𝓕 : Set (Finset (Fin n))))
    (hgood : ∀ S : 𝓕,
      sampleInputs ∉ finiteFamilyCoefficientBadSetWithParameters target 𝓕
        (boundedFamilyCoefficientAccuracy ε M hM)
          (boundedFamilyCoefficientConfidence M hM) S) :
    relativeHammingDist target
      (finiteFamilyFourierEstimatorOutput target 𝓕
        (boundedFamilySampleCount ε M hM) sampleInputs).evaluate ≤
      (ε.1 : ℝ) := by
  change relativeHammingDist target
    (SparseFourierHypothesis.ofCoefficients 𝓕 fun S ↦
      empiricalFourierCoeff S.1 fun i ↦
        (sampleInputs S i, target (sampleInputs S i))).evaluate ≤ (ε.1 : ℝ)
  apply relativeHammingDist_sparseFourierHypothesis_of_coefficients_le
    target 𝓕 h𝓕 ε _ hconcentration
  intro S
  have h := hgood S
  change ¬((boundedFamilyCoefficientAccuracy ε M hM).1 : ℝ) ≤
    |realEmpiricalFourierCoeff target S.1 (sampleInputs S) -
      fourierCoeff target.toReal S.1| at h
  rw [empiricalFourierCoeff_cast]
  exact (lt_of_not_ge h).le.trans
    (by exact_mod_cast
      (boundedFamilyCoefficientAccuracy_le_finiteFamilyCoefficientAccuracy
        𝓕 h𝓕 ε M hM hcard))

/-- The bounded-family second stage has failure probability at most `1/20`. -/
theorem boundedFiniteFamilyFourierEstimatorProgram_failureProbability_le_one_twentieth
    (target : BooleanFunction n) (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕.Nonempty) (ε : PositiveLearningParameter)
    (M : ℕ) (hM : 0 < M) (hcard : 𝓕.card ≤ M)
    (hconcentration : IsFourierSpectrumConcentratedOn target.toReal
      ((ε.1 : ℝ) / 2) (↑𝓕 : Set (Finset (Fin n)))) :
    LearningProgram.eventProbability
        (boundedFiniteFamilyFourierEstimatorProgram 𝓕 ε M hM) target
        (fun outcome ↦
          (ε.1 : ℝ) < relativeHammingDist target outcome.1.evaluate) ≤
      (1 / 20 : ℝ) := by
  let accuracy := boundedFamilyCoefficientAccuracy ε M hM
  let confidence := boundedFamilyCoefficientConfidence M hM
  let m := boundedFamilySampleCount ε M hM
  let failure : Set (𝓕 → Fin m → {−1,1}^[n]) :=
    {sampleInputs | (ε.1 : ℝ) < relativeHammingDist target
      (finiteFamilyFourierEstimatorOutput target 𝓕 m sampleInputs).evaluate}
  have hsubset : failure ⊆
      ⋃ S : 𝓕,
        finiteFamilyCoefficientBadSetWithParameters target 𝓕
          accuracy confidence S := by
    intro sampleInputs hfailure
    by_contra hnotBad
    have hgood : ∀ S : 𝓕,
        sampleInputs ∉ finiteFamilyCoefficientBadSetWithParameters target 𝓕
          accuracy confidence S := by
      intro S hbad
      exact hnotBad (Set.mem_iUnion.mpr ⟨S, hbad⟩)
    exact (not_le_of_gt hfailure)
      (relativeHammingDist_boundedFiniteFamilyOutput_le_of_no_bad
        target 𝓕 h𝓕 ε M hM hcard sampleInputs hconcentration
          (by simpa [accuracy, confidence] using hgood))
  unfold LearningProgram.eventProbability
  change ((LearningProgram.runWithCost target
    (boundedFiniteFamilyFourierEstimatorProgram 𝓕 ε M hM)).toOuterMeasure
      {outcome | (ε.1 : ℝ) <
        relativeHammingDist target outcome.1.evaluate}).toReal ≤ _
  rw [show LearningProgram.runWithCost target
      (boundedFiniteFamilyFourierEstimatorProgram 𝓕 ε M hM) =
        LearningProgram.randomExampleMatrixOutputLaw target 𝓕 m
          (𝓕.card * m * (n + 1))
          (finiteFamilyFourierEstimatorLabeledOutput 𝓕 m) by rfl]
  rw [LearningProgram.randomExampleMatrixOutputLaw_toOuterMeasure_apply]
  have hpreimage :
      LearningProgram.randomExampleMatrixOutcome target 𝓕 m
          (𝓕.card * m * (n + 1))
          (finiteFamilyFourierEstimatorLabeledOutput 𝓕 m) ⁻¹'
        {outcome | (ε.1 : ℝ) <
          relativeHammingDist target outcome.1.evaluate} = failure := by
    rfl
  rw [hpreimage]
  have hmeasure :
      ((LearningProgram.randomExampleMatrixInputLaw 𝓕 m).toOuterMeasure
        failure).toReal =
        (LearningProgram.randomExampleMatrixInputLaw 𝓕 m).toMeasure.real
          failure := by
    exact congrArg ENNReal.toReal
      ((LearningProgram.randomExampleMatrixInputLaw 𝓕 m).toMeasure_apply_eq_toOuterMeasure
        failure).symm
  rw [hmeasure]
  calc
    (LearningProgram.randomExampleMatrixInputLaw 𝓕 m).toMeasure.real failure ≤
        (LearningProgram.randomExampleMatrixInputLaw 𝓕 m).toMeasure.real
          (⋃ S : 𝓕,
            finiteFamilyCoefficientBadSetWithParameters target 𝓕
              accuracy confidence S) := MeasureTheory.measureReal_mono hsubset
    _ ≤ (𝓕.card : ℝ) * (confidence.1 : ℝ) := by
      dsimp [m, boundedFamilySampleCount]
      exact measure_finiteFamily_someCoefficientBadSetWithParameters_le
        target 𝓕 accuracy confidence
    _ ≤ (1 / 20 : ℝ) := by
      rw [show ((confidence.1 : ℚ) : ℝ) = 1 / (20 * M : ℝ) by
        norm_num [confidence, boundedFamilyCoefficientConfidence]]
      have hMreal : (0 : ℝ) < M := by exact_mod_cast hM
      have hcardReal : (𝓕.card : ℝ) ≤ M := by exact_mod_cast hcard
      calc
        (𝓕.card : ℝ) * (1 / (20 * M : ℝ)) =
            (𝓕.card : ℝ) / (20 * M) := by ring
        _ ≤ (M : ℝ) / (20 * M) := by
          exact div_le_div_of_nonneg_right hcardReal (by positivity)
        _ = (1 / 20 : ℝ) := by field_simp

/-- Exact cost of the bounded-family estimator. -/
theorem boundedFiniteFamilyFourierEstimatorProgram_cost_eq
    (target : BooleanFunction n) (𝓕 : Finset (Finset (Fin n)))
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (boundedFiniteFamilyFourierEstimatorProgram 𝓕 ε M hM)).support) :
    outcome.2 =
      ⟨𝓕.card * boundedFamilySampleCount ε M hM, 0,
        𝓕.card * boundedFamilySampleCount ε M hM +
          𝓕.card * boundedFamilySampleCount ε M hM * (n + 1)⟩ := by
  simp only [boundedFiniteFamilyFourierEstimatorProgram,
    finiteFamilyFourierEstimatorProgramWithSamples,
    LearningProgram.runWithCost] at houtcome
  unfold LearningProgram.randomExampleMatrixOutputLaw at houtcome
  rw [PMF.mem_support_map_iff] at houtcome
  rcases houtcome with ⟨sampleInputs, _, rfl⟩
  rfl

/-- Componentwise path bounds for every bounded-family execution. -/
theorem boundedFiniteFamilyFourierEstimatorProgram_cost_le
    (target : BooleanFunction n) (𝓕 : Finset (Finset (Fin n)))
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M)
    (hcard : 𝓕.card ≤ M)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (boundedFiniteFamilyFourierEstimatorProgram 𝓕 ε M hM)).support) :
    outcome.2.randomExamples ≤ M * boundedFamilySampleCount ε M hM ∧
      outcome.2.queries = 0 ∧
      outcome.2.work ≤ M * boundedFamilySampleCount ε M hM * (n + 2) := by
  rw [boundedFiniteFamilyFourierEstimatorProgram_cost_eq
    target 𝓕 ε M hM outcome houtcome]
  constructor
  · exact Nat.mul_le_mul_right _ hcard
  · constructor
    · rfl
    · have hm := Nat.mul_le_mul_right (boundedFamilySampleCount ε M hM) hcard
      nlinarith

/-! ### The full two-stage learner -/

/-- The second-stage family selected from a first-stage coordinate set. -/
noncomputable def monotoneSelectedFourierFamily
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (J : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  lowDegreeSubsets J (learningConsequencesDegree t ε)

theorem monotoneSelectedFourierFamily_nonempty
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (J : Finset (Fin n)) : (monotoneSelectedFourierFamily t ε J).Nonempty := by
  refine ⟨∅, ?_⟩
  simp [monotoneSelectedFourierFamily]

theorem card_monotoneSelectedFourierFamily_le
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (J : Finset (Fin n)) (hJ : J.card ≤ learningConsequencesCoordinateCap t ε) :
    (monotoneSelectedFourierFamily t ε J).card ≤
      learningConsequencesFamilyBound t ε := by
  calc
    (monotoneSelectedFourierFamily t ε J).card ≤
        (learningConsequencesDegree t ε + 1) *
          (J.card + 1) ^ learningConsequencesDegree t ε := by
      simpa [monotoneSelectedFourierFamily] using
        card_lowDegreeSubsets_le J (learningConsequencesDegree t ε)
    _ ≤ (learningConsequencesDegree t ε + 1) *
        (learningConsequencesCoordinateCap t ε + 1) ^
          learningConsequencesDegree t ε := by gcongr
    _ = learningConsequencesFamilyBound t ε := rfl

/-- The target-independent continuation selected by the empirical coordinate set. -/
noncomputable def monotoneBoundedInfluenceSecondStage
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (J : Finset (Fin n)) :
    LearningProgram n .randomExamples (SparseFourierHypothesis n) :=
  boundedFiniteFamilyFourierEstimatorProgram
    (monotoneSelectedFourierFamily t ε J) ε
    (learningConsequencesFamilyBound t ε)
    (learningConsequencesFamilyBound_pos t ε)

/-- Exercise 9.21(b)'s actual target-independent random-example learner. -/
noncomputable def monotoneBoundedInfluenceRandomExampleProgram
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) :
    LearningProgram n .randomExamples (SparseFourierHypothesis n) :=
  LearningProgram.bind (monotoneBoundedInfluenceSecondStage t ε)
    (monotoneInfluenceSelectionProgram n t ε)

/-- A successful first-stage set gives a concentrating second-stage family. -/
theorem monotoneSelectedFourierFamily_spectrum_concentrated
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ))
    (J : Finset (Fin n))
    (hJ : influentialCoordinates target
      (learningConsequencesThreshold t ε : ℝ) ⊆ J) :
    IsFourierSpectrumConcentratedOn target.toReal ((ε.1 : ℝ) / 2)
      (↑(monotoneSelectedFourierFamily t ε J) :
        Set (Finset (Fin n))) := by
  have hbase := learningConsequencesTargetFamily_spectrum_concentrated
    target t ε hI
  have hfamilies :
      (↑(learningConsequencesTargetFamily target t ε) :
        Set (Finset (Fin n))) ⊆
      (↑(monotoneSelectedFourierFamily t ε J) :
        Set (Finset (Fin n))) := by
    intro S hS
    change S ∈ lowDegreeSubsets
      (influentialCoordinates target
        (learningConsequencesThreshold t ε : ℝ))
      (learningConsequencesDegree t ε) at hS
    change S ∈ lowDegreeSubsets J (learningConsequencesDegree t ε)
    rw [mem_lowDegreeSubsets] at hS ⊢
    exact ⟨hS.1.trans hJ, hS.2⟩
  unfold IsFourierSpectrumConcentratedOn at hbase ⊢
  exact (fourierWeightOutside_antitone target.toReal hfamilies).trans
    (hbase.trans (by
      have hε : (0 : ℝ) ≤ (ε.1 : ℝ) := by
        exact_mod_cast ε.2.1.le
      linarith))

/-- The complete monotone random-example learner fails with probability at most `1/10`. -/
theorem monotoneBoundedInfluenceRandomExampleProgram_failureProbability_le_one_tenth
    (target : BooleanFunction n) (htarget : Monotone target)
    (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (hI : totalInfluence target.toReal ≤ (t.1 : ℝ)) :
    LearningProgram.eventProbability
        (monotoneBoundedInfluenceRandomExampleProgram n t ε) target
        (fun outcome ↦
          (ε.1 : ℝ) < relativeHammingDist target outcome.1.evaluate) ≤
      (1 / 10 : ℝ) := by
  have hfirst : LearningProgram.eventProbability
      (monotoneInfluenceSelectionProgram n t ε) target
      (fun outcome ↦ monotoneSelectionBad target t ε outcome.1) ≤
        (1 / 20 : ℝ) := by
    exact monotoneInfluenceSelectionProgram_failureProbability_le_one_twentieth
      target htarget t ε hI
  have hcombined := LearningProgram.eventProbability_bind_le_add
    target (monotoneInfluenceSelectionProgram n t ε)
    (monotoneBoundedInfluenceSecondStage t ε)
    (monotoneSelectionBad target t ε)
    (fun hypothesis ↦
      (ε.1 : ℝ) < relativeHammingDist target hypothesis.evaluate)
    (1 / 20) (1 / 20) (by norm_num) (by norm_num) hfirst (by
      intro J hgood
      have hsubset : influentialCoordinates target
          (learningConsequencesThreshold t ε : ℝ) ⊆ J := by
        exact not_not.mp (not_or.mp hgood).1
      have hcard : J.card ≤ learningConsequencesCoordinateCap t ε := by
        exact Nat.le_of_not_gt (not_or.mp hgood).2
      exact boundedFiniteFamilyFourierEstimatorProgram_failureProbability_le_one_twentieth
        target (monotoneSelectedFourierFamily t ε J)
        (monotoneSelectedFourierFamily_nonempty t ε J) ε
        (learningConsequencesFamilyBound t ε)
        (learningConsequencesFamilyBound_pos t ε)
        (card_monotoneSelectedFourierFamily_le t ε J hcard)
        (monotoneSelectedFourierFamily_spectrum_concentrated
          target t ε hI J hsubset))
  norm_num at hcombined ⊢
  simpa [monotoneBoundedInfluenceRandomExampleProgram] using hcombined

/-- Public pathwise random-example budget for the full two-stage learner. -/
def monotoneBoundedInfluenceRandomExampleBudget
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℕ :=
  n * singletonInfluenceSampleCount n t ε +
    learningConsequencesFamilyBound t ε *
      boundedFamilySampleCount ε (learningConsequencesFamilyBound t ε)
        (learningConsequencesFamilyBound_pos t ε)

/-- Public pathwise charged-work budget for the full two-stage learner. -/
def monotoneBoundedInfluenceWorkBudget
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter) : ℕ :=
  n * singletonInfluenceSampleCount n t ε * (n + 2) + n +
    learningConsequencesFamilyBound t ε *
      boundedFamilySampleCount ε (learningConsequencesFamilyBound t ε)
        (learningConsequencesFamilyBound_pos t ε) * (n + 2)

/-- Every path of the two-stage learner obeys its advertised random-example and work budgets and
uses no membership queries. -/
theorem monotoneBoundedInfluenceRandomExampleProgram_cost_le
    (target : BooleanFunction n) (t : PositiveInfluenceBound)
    (ε : PositiveLearningParameter)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (monotoneBoundedInfluenceRandomExampleProgram n t ε)).support) :
    outcome.2.randomExamples ≤
        monotoneBoundedInfluenceRandomExampleBudget n t ε ∧
      outcome.2.queries = 0 ∧
      outcome.2.work ≤ monotoneBoundedInfluenceWorkBudget n t ε := by
  rw [monotoneBoundedInfluenceRandomExampleProgram,
    LearningProgram.runWithCost_bind] at houtcome
  rw [PMF.mem_support_bind_iff] at houtcome
  obtain ⟨first, hfirst, houtcome⟩ := houtcome
  rw [PMF.mem_support_map_iff] at houtcome
  obtain ⟨second, hsecond, rfl⟩ := houtcome
  have hfirstCost := monotoneInfluenceSelectionProgram_cost_eq
    target t ε first hfirst
  have hfirstCard : first.1.card ≤ learningConsequencesCoordinateCap t ε := by
    unfold monotoneInfluenceSelectionProgram at hfirst
    unfold LearningProgram.runWithCost LearningProgram.randomExampleMatrixOutputLaw at hfirst
    rw [PMF.mem_support_map_iff] at hfirst
    rcases hfirst with ⟨sampleInputs, _, rfl⟩
    exact card_empiricalInfluentialCoordinates_le t ε _
  have hfamilyCard := card_monotoneSelectedFourierFamily_le
    t ε first.1 hfirstCard
  have hsecondCost := boundedFiniteFamilyFourierEstimatorProgram_cost_le
    target (monotoneSelectedFourierFamily t ε first.1) ε
    (learningConsequencesFamilyBound t ε)
    (learningConsequencesFamilyBound_pos t ε) hfamilyCard second hsecond
  rw [hfirstCost]
  rcases hsecondCost with ⟨hsecondExamples, hsecondQueries, hsecondWork⟩
  constructor
  · change n * singletonInfluenceSampleCount n t ε +
        second.2.randomExamples ≤
      monotoneBoundedInfluenceRandomExampleBudget n t ε
    unfold monotoneBoundedInfluenceRandomExampleBudget
    omega
  · constructor
    · change 0 + second.2.queries = 0
      omega
    · change (n * singletonInfluenceSampleCount n t ε +
          n * singletonInfluenceSampleCount n t ε * (n + 1) + n) +
          second.2.work ≤ monotoneBoundedInfluenceWorkBudget n t ε
      unfold monotoneBoundedInfluenceWorkBudget
      calc
        (n * singletonInfluenceSampleCount n t ε +
            n * singletonInfluenceSampleCount n t ε * (n + 1) + n) +
            second.2.work ≤
          (n * singletonInfluenceSampleCount n t ε +
            n * singletonInfluenceSampleCount n t ε * (n + 1) + n) +
            learningConsequencesFamilyBound t ε *
              boundedFamilySampleCount ε (learningConsequencesFamilyBound t ε)
                (learningConsequencesFamilyBound_pos t ε) * (n + 2) :=
          Nat.add_le_add_left hsecondWork _
        _ = n * singletonInfluenceSampleCount n t ε * (n + 2) + n +
            learningConsequencesFamilyBound t ε *
              boundedFamilySampleCount ε (learningConsequencesFamilyBound t ε)
                (learningConsequencesFamilyBound_pos t ε) * (n + 2) := by ring

/-! ## Monotone decision-tree-size classes -/

/-- Mapping deterministic-tree leaf labels does not alter its number of leaves. -/
@[simp] theorem FiniteDecisionTree.leafCount_mapOutput
    {Ω α β : Type*} [Fintype Ω] {n : ℕ} {A : Finset (Fin n)}
    (g : α → β) (T : FiniteDecisionTree Ω α n A) :
    (T.mapOutput g).leafCount = T.leafCount := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.mapOutput, FiniteDecisionTree.leafCount]
      apply Finset.sum_congr rfl
      intro value _
      exact ih value

/-- A sign-output computing tree becomes a real-output computing tree without changing its query
process. -/
theorem FiniteDecisionTree.mapOutput_signValue_computes
    (target : BooleanFunction n)
    (T : FiniteAlphabetDecisionTree Sign Sign n) (hT : T.Computes target) :
    (T.mapOutput signValue).Computes target.toReal := by
  funext x
  rw [FiniteDecisionTree.eval_mapOutput, congrFun hT x]
  rfl

/-- OS at `p=1/2`, followed by Exercise 8.43, gives the exact leaf-count influence bridge
requested in Exercise 9.21(c). -/
theorem totalInfluence_le_sqrt_logb_leafCount_of_monotone
    (target : BooleanFunction n) (htarget : Monotone target)
    (T : FiniteAlphabetDecisionTree Sign Sign n) (hT : T.Computes target) :
    totalInfluence target.toReal ≤ Real.sqrt (Real.logb 2 T.leafCount) := by
  let realTree := T.mapOutput signValue
  have hrealTree : realTree.Computes target.toReal :=
    T.mapOutput_signValue_computes target hT
  let R := RandomizedDecisionTree.ofDeterministic realTree hrealTree
  let p : ℝ := 1 / 2
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [p]
    constructor <;> norm_num
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  have hos := R.totalInfluence_le_sigma_mul_sqrt_averageCost p hp target htarget
  have hlaw : law = uniformPMF Sign := by
    simpa [law, p] using biasedSignPMF_one_half_eq_uniform
  have hsigma : biasSigma p = 1 := by
    norm_num [p, biasSigma, biasVarianceScale]
  change productTotalInfluence law target.toReal ≤
    biasSigma p * Real.sqrt (R.averageCost law) at hos
  rw [hlaw, productTotalInfluence_uniformSign_eq_totalInfluence,
    hsigma, one_mul] at hos
  have haverage : R.averageCost (uniformPMF Sign) =
      RandomizedDecisionTree.deterministicAverageCost (uniformPMF Sign) realTree := by
    exact RandomizedDecisionTree.averageCost_ofDeterministic
      (uniformPMF Sign) realTree hrealTree
  rw [haverage] at hos
  have hentropy := realTree.deterministicAverageCost_le_log_leafCount
  rw [FiniteDecisionTree.leafCount_mapOutput] at hentropy
  exact hos.trans (Real.sqrt_le_sqrt hentropy)

/-- A minimum-leaf computing tree exists for Chapter 8's sign-cube size definition. -/
theorem FiniteDecisionTree.exists_computingTree_leafCount_eq_deterministicSize
    (target : BooleanFunction n) :
    ∃ T : FiniteAlphabetDecisionTree Sign Sign n,
      T.Computes target ∧ T.leafCount = deterministicSize target := by
  classical
  exact Nat.find_spec (exists_computingTree_with_leafCount target)

/-- Function-level leaf-count form of the OS/entropy bridge. -/
theorem totalInfluence_le_sqrt_logb_deterministicSize_of_monotone
    (target : BooleanFunction n) (htarget : Monotone target) :
    totalInfluence target.toReal ≤
      Real.sqrt (Real.logb 2 (FiniteDecisionTree.deterministicSize target)) := by
  obtain ⟨T, hT, hsize⟩ :=
    FiniteDecisionTree.exists_computingTree_leafCount_eq_deterministicSize target
  simpa [hsize] using
    totalInfluence_le_sqrt_logb_leafCount_of_monotone target htarget T hT

/-- Integer-valued `O(sqrt(log n))` influence envelope for a class with at most `n^d` leaves. -/
def decisionTreeSizeInfluenceBound (n d : ℕ) : PositiveInfluenceBound := by
  refine ⟨(Nat.sqrt (d * Nat.clog 2 (n + 1)) + 1 : ℕ), ?_⟩
  exact_mod_cast Nat.succ_pos (Nat.sqrt (d * Nat.clog 2 (n + 1)))

/-- A monotone function of decision-tree size at most `n^d` lies below the public subsquare-root
influence envelope. -/
theorem totalInfluence_le_decisionTreeSizeInfluenceBound
    (target : BooleanFunction n) (htarget : Monotone target) (d : ℕ)
    (hsize : FiniteDecisionTree.deterministicSize target ≤ n ^ d) :
    totalInfluence target.toReal ≤ (decisionTreeSizeInfluenceBound n d).1 := by
  let L := Nat.clog 2 (n + 1)
  let s := FiniteDecisionTree.deterministicSize target
  have hspos : 0 < s := by
    obtain ⟨T, _hT, hTsize⟩ :=
      FiniteDecisionTree.exists_computingTree_leafCount_eq_deterministicSize target
    dsimp [s]
    rw [← hTsize]
    exact T.leafCount_pos'
  have hnPow : n ^ d ≤ (n + 1) ^ d :=
    Nat.pow_le_pow_left (Nat.le_succ n) d
  have hclogBase : n + 1 ≤ 2 ^ L := by
    exact Nat.le_pow_clog (by norm_num) (n + 1)
  have hpow : s ≤ 2 ^ (d * L) := by
    calc
      s ≤ n ^ d := hsize
      _ ≤ (n + 1) ^ d := hnPow
      _ ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left hclogBase d
      _ = 2 ^ (L * d) := (pow_mul 2 L d).symm
      _ = 2 ^ (d * L) := by rw [Nat.mul_comm]
  have hclog : Nat.clog 2 s ≤ d * L :=
    Nat.clog_le_of_le_pow hpow
  have hlog : Real.logb 2 s ≤ (d * L : ℕ) := by
    calc
      Real.logb 2 s ≤ ⌈Real.logb 2 s⌉₊ := Nat.le_ceil _
      _ = ((Nat.clog 2 s : ℕ) : ℝ) := by
        exact_mod_cast Real.natCeil_logb_natCast 2 s
      _ ≤ ((d * L : ℕ) : ℝ) := by exact_mod_cast hclog
  have hsqrt : Real.sqrt (d * L : ℕ) ≤
      (Nat.sqrt (d * L) + 1 : ℕ) := by
    have hltNat : d * L < (Nat.sqrt (d * L) + 1) ^ 2 :=
      Nat.lt_succ_sqrt' (d * L)
    have hltReal : (d * L : ℕ) <
        ((Nat.sqrt (d * L) + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hltNat
    exact (Real.sqrt_lt' (by positivity :
      (0 : ℝ) < (Nat.sqrt (d * L) + 1 : ℕ))).2 hltReal |>.le
  calc
    totalInfluence target.toReal ≤
        Real.sqrt (Real.logb 2 s) := by
      simpa [s] using
        totalInfluence_le_sqrt_logb_deterministicSize_of_monotone target htarget
    _ ≤ Real.sqrt (d * L : ℕ) := Real.sqrt_le_sqrt hlog
    _ ≤ (Nat.sqrt (d * L) + 1 : ℕ) := hsqrt
    _ = (decisionTreeSizeInfluenceBound n d).1 := by
      norm_num [decisionTreeSizeInfluenceBound, L]

/-- Exercise 9.21(c)'s target-independent random-example learner for the class
`DTsize(f) ≤ n^d`. -/
noncomputable def monotoneDecisionTreeSizeRandomExampleProgram
    (n d : ℕ) (ε : PositiveLearningParameter) :
    LearningProgram n .randomExamples (SparseFourierHypothesis n) :=
  monotoneBoundedInfluenceRandomExampleProgram n
    (decisionTreeSizeInfluenceBound n d) ε

/-- Exercise 9.21(c): every monotone target of leaf complexity at most `n^d` is learned from
random examples with failure probability at most `1/10`. -/
theorem monotoneDecisionTreeSizeRandomExampleProgram_failureProbability_le_one_tenth
    (target : BooleanFunction n) (htarget : Monotone target) (d : ℕ)
    (hsize : FiniteDecisionTree.deterministicSize target ≤ n ^ d)
    (ε : PositiveLearningParameter) :
    LearningProgram.eventProbability
        (monotoneDecisionTreeSizeRandomExampleProgram n d ε) target
        (fun outcome ↦
          (ε.1 : ℝ) < relativeHammingDist target outcome.1.evaluate) ≤
      (1 / 10 : ℝ) := by
  exact monotoneBoundedInfluenceRandomExampleProgram_failureProbability_le_one_tenth
    target htarget (decisionTreeSizeInfluenceBound n d) ε
      (totalInfluence_le_decisionTreeSizeInfluenceBound target htarget d hsize)

/-- Exercise 9.21(c) inherits the same pathwise random-example/work resource certificate. -/
theorem monotoneDecisionTreeSizeRandomExampleProgram_cost_le
    (target : BooleanFunction n) (d : ℕ) (ε : PositiveLearningParameter)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (monotoneDecisionTreeSizeRandomExampleProgram n d ε)).support) :
    outcome.2.randomExamples ≤
        monotoneBoundedInfluenceRandomExampleBudget n
          (decisionTreeSizeInfluenceBound n d) ε ∧
      outcome.2.queries = 0 ∧
      outcome.2.work ≤ monotoneBoundedInfluenceWorkBudget n
        (decisionTreeSizeInfluenceBound n d) ε := by
  exact monotoneBoundedInfluenceRandomExampleProgram_cost_le
    target (decisionTreeSizeInfluenceBound n d) ε outcome
      (by simpa [monotoneDecisionTreeSizeRandomExampleProgram] using houtcome)

end FABL
