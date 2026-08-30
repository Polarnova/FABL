/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.LearningConsequences

/-!
# Fixed-power resources for the learning consequences

Book item: Exercise 9.21(a--c), explicit fixed-accuracy polynomial resource certificates.

This module proves that the target-independent budgets from `LearningConsequences` are bounded
by fixed powers of the ambient dimension whenever total influence is at most a fixed multiple of
`sqrt(log n)`.  It also specializes the certificate to monotone classes with
`DTsize(f) <= n^d`.
-/

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators BooleanCube ENNReal Topology

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Explicit fixed-power resource certificates -/

section

/-- A finite, exact version of the regime `ε` fixed and `t ≤ C sqrt(log n)`.  The harmless
`+1`s totalize small dimensions; `C` and `Q` are fixed across a concept class. -/
structure LearningConsequencesSubsqrtRegime
    (n : ℕ) (t : PositiveInfluenceBound) (ε : PositiveLearningParameter)
    (C Q : ℕ) : Prop where
  /-- The nontrivial dimension range. -/
  dimension_pos : 1 ≤ n
  /-- Fixed accuracy: `ε ≥ 1/(Q+1)`. -/
  precision_lower : (1 : ℚ) / (Q + 1) ≤ ε.1
  /-- Subsquare-root influence envelope in binary logarithmic scale. -/
  influence_le : t.1 ≤
    (C + 1 : ℕ) * (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)

/-- Coefficient controlling the public degree cutoff in the subsquare-root regime. -/
def learningConsequencesDegreeCoefficient (C Q : ℕ) : ℕ :=
  8 * (C + 1) * (Q + 1) + 1

/-- Elementary coefficient controlling the influential-coordinate cap. -/
def learningConsequencesCoordinateCoefficient (C Q : ℕ) : ℕ :=
  128 * (Q + 1) ^ 2 * (C + 1) ^ 3 +
    4 * learningConsequencesDegreeCoefficient C Q + 5

/-- Fixed exponent controlling the complete low-degree family. -/
def learningConsequencesFamilyExponent (C Q : ℕ) : ℕ :=
  2 * learningConsequencesDegreeCoefficient C Q *
    (learningConsequencesCoordinateCoefficient C Q + 1)

/-- Every natural number plus one is at most the corresponding power of two. -/
theorem nat_succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ]
      omega

theorem nat_self_le_two_pow (m : ℕ) : m ≤ 2 ^ m :=
  (Nat.le_succ m).trans (nat_succ_le_two_pow m)

/-- A binary ceiling power is at most twice its argument. -/
theorem two_pow_clog_le_two_mul (x : ℕ) (hx : 1 ≤ x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases hxeq : x = 1
  · subst x
    norm_num
  · have hxgt : 1 < x := lt_of_le_of_ne hx (Ne.symm hxeq)
    have hpred := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hxgt
    have hclogPos : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) hxgt
    calc
      2 ^ Nat.clog 2 x = 2 ^ ((Nat.clog 2 x).pred + 1) := by
        congr 1
        exact (Nat.succ_pred_eq_of_pos hclogPos).symm
      _ = 2 ^ (Nat.clog 2 x).pred * 2 := by rw [pow_succ]
      _ ≤ x * 2 := Nat.mul_le_mul_right 2 hpred.le
      _ = 2 * x := by ring

/-- The public degree cutoff is at most a fixed multiple of `sqrt(clog₂(n+1))+1`. -/
theorem learningConsequencesDegree_le_subsqrt
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    learningConsequencesDegree t ε ≤
      learningConsequencesDegreeCoefficient C Q *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1) := by
  let s : ℕ := Nat.sqrt (Nat.clog 2 (n + 1)) + 1
  let A : ℕ := learningConsequencesDegreeCoefficient C Q
  have hs : 1 ≤ s := by simp [s]
  have hεpos : (0 : ℚ) < ε.1 := ε.2.1
  have hQ : (0 : ℚ) < Q + 1 := by positivity
  have hreciprocal : (1 : ℚ) ≤ (Q + 1) * ε.1 := by
    have := mul_le_mul_of_nonneg_left hregime.precision_lower
      (show (0 : ℚ) ≤ Q + 1 by positivity)
    field_simp at this
    simpa [mul_comm] using this
  have ht : t.1 ≤ ((C + 1) * s : ℕ) := by
    simpa [s] using hregime.influence_le
  apply Nat.ceil_le.mpr
  change t.1 / (ε.1 / 8) ≤ (A * s : ℕ)
  rw [div_le_iff₀ (div_pos hεpos (by norm_num : (0 : ℚ) < 8))]
  have ht' : (8 : ℚ) * t.1 ≤ 8 * ((C + 1) * s : ℕ) := by
    gcongr
  have hscale : (8 * ((C + 1) * s : ℕ) : ℚ) ≤
      (A * s : ℕ) * ε.1 := by
    have hA : 8 * (C + 1) * (Q + 1) ≤ A := by
      simp [A, learningConsequencesDegreeCoefficient]
    have hbase : (8 * (C + 1) * (Q + 1) * s : ℕ) ≤ A * s := by
      nlinarith
    have hmul : (8 * ((C + 1) * s : ℕ) : ℚ) ≤
        (8 * (C + 1) * (Q + 1) * s : ℕ) * ε.1 := by
      have hnonneg : (0 : ℚ) ≤ 8 * ((C + 1) * s : ℕ) := by positivity
      calc
        (8 * ((C + 1) * s : ℕ) : ℚ) =
            (8 * ((C + 1) * s : ℕ) : ℚ) * 1 := by ring
        _ ≤ (8 * ((C + 1) * s : ℕ) : ℚ) *
            ((Q + 1) * ε.1) :=
          mul_le_mul_of_nonneg_left hreciprocal hnonneg
        _ = (8 * (C + 1) * (Q + 1) * s : ℕ) * ε.1 := by
          push_cast
          ring
    exact hmul.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hbase) hεpos.le)
  nlinarith [ht'.trans hscale]

/-- The square of `sqrt L + 1` is at most `2(L+1)`. -/
theorem sqrt_add_one_sq_le_two_mul_add_one (L : ℕ) :
    (Nat.sqrt L + 1) ^ 2 ≤ 2 * (L + 1) := by
  have hsquare := Nat.sqrt_le' L
  have hcross : 2 * Nat.sqrt L ≤ Nat.sqrt L ^ 2 + 1 := by
    simpa [pow_two] using
      (two_mul_le_add_sq (Nat.sqrt L) (1 : ℕ))
  nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- The rational threshold normalization expands several nested powers and ceilings.
/-- Analytic ratio underlying the coordinate cap, bounded by a fixed binary exponential. -/
theorem learningConsequencesCoordinateRatio_le_two_pow
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    2 * t.1 / learningConsequencesThreshold t ε ≤
      (2 ^ ((128 * (Q + 1) ^ 2 * (C + 1) ^ 3 +
        4 * learningConsequencesDegreeCoefficient C Q + 3) *
          (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ) := by
  let s : ℕ := Nat.sqrt (Nat.clog 2 (n + 1)) + 1
  let A : ℕ := learningConsequencesDegreeCoefficient C Q
  let K₀ : ℕ := 128 * (Q + 1) ^ 2 * (C + 1) ^ 3
  let k := learningConsequencesDegree t ε
  have hs : 1 ≤ s := by simp [s]
  have hk : k ≤ A * s := by
    simpa [k, A, s] using learningConsequencesDegree_le_subsqrt hregime
  have ht : t.1 ≤ ((C + 1) * s : ℕ) := by
    simpa [s] using hregime.influence_le
  have hη : (1 : ℚ) / (8 * (Q + 1)) ≤
      learningConsequencesInternalError ε := by
    unfold learningConsequencesInternalError
    have hQ : (0 : ℚ) < Q + 1 := by positivity
    calc
      (1 : ℚ) / (8 * (Q + 1)) = ((1 : ℚ) / (Q + 1)) / 8 := by
        field_simp
      _ ≤ ε.1 / 8 := div_le_div_of_nonneg_right
        hregime.precision_lower (by norm_num)
  have hratio : 2 * t.1 / learningConsequencesThreshold t ε ≤
      (K₀ * s ^ 3 * 9 ^ (A * s) : ℕ) := by
    have htpos : (0 : ℚ) < t.1 := t.2
    have hηpos : (0 : ℚ) < learningConsequencesInternalError ε :=
      learningConsequencesInternalError_pos ε
    have hηlowerPos : (0 : ℚ) < (1 : ℚ) / (8 * (Q + 1)) := by positivity
    calc
      2 * t.1 / learningConsequencesThreshold t ε =
          2 * t.1 ^ 3 / learningConsequencesInternalError ε ^ 2 * 9 ^ k := by
        unfold learningConsequencesThreshold
        dsimp [k]
        field_simp [htpos.ne', hηpos.ne']
        rw [← mul_pow]
        norm_num
      _ ≤ 2 * (((C + 1) * s : ℕ) : ℚ) ^ 3 /
          ((1 : ℚ) / (8 * (Q + 1))) ^ 2 * 9 ^ (A * s) := by
        have htPow : t.1 ^ 3 ≤ (((C + 1) * s : ℕ) : ℚ) ^ 3 := by
          exact pow_le_pow_left₀ (by positivity) ht 3
        have hden : ((1 : ℚ) / (8 * (Q + 1))) ^ 2 ≤
            learningConsequencesInternalError ε ^ 2 := by
          exact pow_le_pow_left₀ hηlowerPos.le hη 2
        have hpow : (9 : ℚ) ^ k ≤ 9 ^ (A * s) := by
          exact pow_le_pow_right₀ (by norm_num) hk
        calc
          2 * t.1 ^ 3 / learningConsequencesInternalError ε ^ 2 * 9 ^ k ≤
              2 * (((C + 1) * s : ℕ) : ℚ) ^ 3 /
                learningConsequencesInternalError ε ^ 2 * 9 ^ k := by gcongr
          _ ≤ 2 * (((C + 1) * s : ℕ) : ℚ) ^ 3 /
                ((1 : ℚ) / (8 * (Q + 1))) ^ 2 * 9 ^ k := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ ≤ 2 * (((C + 1) * s : ℕ) : ℚ) ^ 3 /
                ((1 : ℚ) / (8 * (Q + 1))) ^ 2 * 9 ^ (A * s) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (K₀ * s ^ 3 * 9 ^ (A * s) : ℕ) := by
        dsimp [K₀]
        push_cast
        field_simp
        ring
  have hK₀ : K₀ ≤ 2 ^ (K₀ * s) := by
    calc
      K₀ ≤ 2 ^ K₀ := nat_self_le_two_pow K₀
      _ ≤ 2 ^ (K₀ * s) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hsPow : s ^ 3 ≤ 2 ^ (3 * s) := by
    calc
      s ^ 3 ≤ (2 ^ s) ^ 3 := Nat.pow_le_pow_left
        (nat_self_le_two_pow s) 3
      _ = 2 ^ (3 * s) := by rw [← pow_mul, Nat.mul_comm]
  have h9 : 9 ^ (A * s) ≤ 2 ^ (4 * A * s) := by
    calc
      9 ^ (A * s) ≤ 16 ^ (A * s) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * A * s) := by
        rw [show 16 = 2 ^ 4 by norm_num]
        calc
          (2 ^ 4) ^ (A * s) = 2 ^ (4 * (A * s)) :=
            (pow_mul 2 4 (A * s)).symm
          _ = 2 ^ (4 * A * s) := by
            congr 1
            ring
  have hNat : K₀ * s ^ 3 * 9 ^ (A * s) ≤
      2 ^ ((K₀ + 4 * A + 3) * s) := by
    calc
      K₀ * s ^ 3 * 9 ^ (A * s) ≤
          2 ^ (K₀ * s) * 2 ^ (3 * s) * 2 ^ (4 * A * s) := by
        gcongr
      _ = 2 ^ ((K₀ + 4 * A + 3) * s) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
  exact hratio.trans (by exact_mod_cast hNat)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- This combines the preceding exponential estimate with a large finite ceiling expression.
/-- The coordinate cap plus one is bounded by a fixed exponential in the square-root log scale. -/
theorem learningConsequencesCoordinateCap_add_one_le_two_pow
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    learningConsequencesCoordinateCap t ε + 1 ≤
      2 ^ (learningConsequencesCoordinateCoefficient C Q *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) := by
  let s : ℕ := Nat.sqrt (Nat.clog 2 (n + 1)) + 1
  let A : ℕ := learningConsequencesDegreeCoefficient C Q
  let K₀ : ℕ := 128 * (Q + 1) ^ 2 * (C + 1) ^ 3
  let e : ℕ := (K₀ + 4 * A + 3) * s
  let B : ℕ := learningConsequencesCoordinateCoefficient C Q
  have hs : 1 ≤ s := by simp [s]
  have hratio : 2 * t.1 / learningConsequencesThreshold t ε ≤
      (2 ^ e : ℕ) := by
    change 2 * t.1 / learningConsequencesThreshold t ε ≤
      (2 ^ ((128 * (Q + 1) ^ 2 * (C + 1) ^ 3 +
        4 * learningConsequencesDegreeCoefficient C Q + 3) *
          (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ)
    exact learningConsequencesCoordinateRatio_le_two_pow hregime
  have hcap : learningConsequencesCoordinateCap t ε ≤ 2 ^ e := by
    exact Nat.ceil_le.mpr hratio
  have hexponent : e + 1 ≤ B * s := by
    calc
      e + 1 ≤ e + 2 * s := by omega
      _ = B * s := by
        dsimp [e, B, K₀, A, learningConsequencesCoordinateCoefficient]
        ring
  calc
    learningConsequencesCoordinateCap t ε + 1 ≤ 2 ^ e + 1 :=
      Nat.add_le_add_right hcap 1
    _ ≤ 2 ^ e + 2 ^ e := Nat.add_le_add_left Nat.one_le_two_pow _
    _ = 2 ^ (e + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (B * s) := Nat.pow_le_pow_right (by norm_num) hexponent

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
-- Expanding the complete low-degree family bound requires deep power normalization.
/-- Exercise 9.21(a)'s small Fourier family is genuinely polynomial in `n` throughout the
fixed-accuracy subsquare-root-influence regime. -/
theorem learningConsequencesFamilyBound_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    learningConsequencesFamilyBound t ε ≤
      2 ^ (2 * learningConsequencesFamilyExponent C Q) *
        (n + 1) ^ learningConsequencesFamilyExponent C Q := by
  let L := Nat.clog 2 (n + 1)
  let s := Nat.sqrt L + 1
  let A := learningConsequencesDegreeCoefficient C Q
  let B := learningConsequencesCoordinateCoefficient C Q
  let E := learningConsequencesFamilyExponent C Q
  let k := learningConsequencesDegree t ε
  have hs : 1 ≤ s := by simp [s]
  have hk : k ≤ A * s := by
    simpa [k, A, s, L] using learningConsequencesDegree_le_subsqrt hregime
  have hcap : learningConsequencesCoordinateCap t ε + 1 ≤ 2 ^ (B * s) := by
    simpa [B, s, L] using
      learningConsequencesCoordinateCap_add_one_le_two_pow hregime
  have hkOne : k + 1 ≤ 2 ^ (A * s) := by
    exact (Nat.add_le_add_right hk 1).trans (nat_succ_le_two_pow (A * s))
  have hfamilyExp : A * s + B * s * (A * s) ≤ E * (L + 1) := by
    have hsquare := sqrt_add_one_sq_le_two_mul_add_one L
    have hsle : s ≤ s ^ 2 := by
      simpa only [Nat.mul_one, pow_two] using Nat.mul_le_mul_left s hs
    calc
      A * s + B * s * (A * s) = A * s + A * B * s ^ 2 := by ring
      _ ≤ A * s ^ 2 + A * B * s ^ 2 := by gcongr
      _ = A * (B + 1) * s ^ 2 := by ring
      _ ≤ A * (B + 1) * (2 * (L + 1)) := by gcongr
      _ = E * (L + 1) := by
        dsimp [E, learningConsequencesFamilyExponent]
        ring
  have hfamily : learningConsequencesFamilyBound t ε ≤
      2 ^ (E * (L + 1)) := by
    unfold learningConsequencesFamilyBound
    have hcapPow : (learningConsequencesCoordinateCap t ε + 1) ^ k ≤
        (2 ^ (B * s)) ^ (A * s) := by
      calc
        (learningConsequencesCoordinateCap t ε + 1) ^ k ≤
            (2 ^ (B * s)) ^ k := Nat.pow_le_pow_left hcap k
        _ ≤ (2 ^ (B * s)) ^ (A * s) :=
          Nat.pow_le_pow_right (by positivity) hk
    calc
      (k + 1) * (learningConsequencesCoordinateCap t ε + 1) ^ k ≤
          2 ^ (A * s) * (2 ^ (B * s)) ^ (A * s) := by
        exact Nat.mul_le_mul hkOne hcapPow
      _ = 2 ^ (A * s + B * s * (A * s)) := by
        rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (E * (L + 1)) := Nat.pow_le_pow_right (by norm_num) hfamilyExp
  have hclog : 2 ^ L ≤ 2 * (n + 1) :=
    two_pow_clog_le_two_mul (n + 1) (by omega)
  calc
    learningConsequencesFamilyBound t ε ≤ 2 ^ (E * (L + 1)) := hfamily
    _ = 2 ^ E * (2 ^ L) ^ E := by
      rw [show E * (L + 1) = E + L * E by ring, pow_add, pow_mul]
    _ ≤ 2 ^ E * (2 * (n + 1)) ^ E := by gcongr
    _ = 2 ^ (2 * E) * (n + 1) ^ E := by
      rw [mul_pow]
      calc
        2 ^ E * (2 ^ E * (n + 1) ^ E) =
            (2 ^ E * 2 ^ E) * (n + 1) ^ E := by ring
        _ = 2 ^ (E + E) * (n + 1) ^ E := by rw [pow_add]
        _ = 2 ^ (2 * E) * (n + 1) ^ E := by
          rw [show E + E = 2 * E by omega]
    _ = 2 ^ (2 * learningConsequencesFamilyExponent C Q) *
        (n + 1) ^ learningConsequencesFamilyExponent C Q := rfl

end

section

/-- Multiplicative constant in the fixed-power family bound. -/
def learningConsequencesFamilyConstant (C Q : ℕ) : ℕ :=
  2 ^ (2 * learningConsequencesFamilyExponent C Q)

def learningConsequencesQueryExponent (C Q : ℕ) : ℕ :=
  8 * learningConsequencesFamilyExponent C Q + 2

def learningConsequencesWorkExponent (C Q : ℕ) : ℕ :=
  8 * learningConsequencesFamilyExponent C Q + 3

def learningConsequencesQueryConstant (C Q : ℕ) : ℕ :=
  2 ^ 40 * (learningConsequencesFamilyConstant C Q + 1) ^ 8 * (Q + 1) ^ 10

def learningConsequencesWorkConstant (C Q : ℕ) : ℕ :=
  2 ^ 42 * (learningConsequencesFamilyConstant C Q + 1) ^ 8 * (Q + 1) ^ 10

theorem learningConsequencesFamilyBound_add_one_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    learningConsequencesFamilyBound t ε + 1 ≤
      (learningConsequencesFamilyConstant C Q + 1) *
        (n + 1) ^ learningConsequencesFamilyExponent C Q := by
  have hfamily := learningConsequencesFamilyBound_le_fixed_power hregime
  have hpow : 1 ≤ (n + 1) ^ learningConsequencesFamilyExponent C Q :=
    one_le_pow₀ (by omega)
  calc
    learningConsequencesFamilyBound t ε + 1 ≤
        learningConsequencesFamilyConstant C Q *
          (n + 1) ^ learningConsequencesFamilyExponent C Q + 1 := by
      simpa [learningConsequencesFamilyConstant] using Nat.add_le_add_right hfamily 1
    _ ≤ learningConsequencesFamilyConstant C Q *
          (n + 1) ^ learningConsequencesFamilyExponent C Q +
        (n + 1) ^ learningConsequencesFamilyExponent C Q :=
      Nat.add_le_add_left hpow _
    _ = (learningConsequencesFamilyConstant C Q + 1) *
        (n + 1) ^ learningConsequencesFamilyExponent C Q := by ring

/-- Fixed accuracy gives the reciprocal-power bound used by every scheduler. -/
theorem one_div_accuracy_pow_le
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q)
    (r : ℕ) :
    (1 / ε.1 : ℚ) ^ r ≤ ((Q + 1 : ℕ) : ℚ) ^ r := by
  have hεpos : (0 : ℚ) < ε.1 := ε.2.1
  have hinv : (1 / ε.1 : ℚ) ≤ Q + 1 := by
    rw [div_le_iff₀ hεpos]
    have hQ : (0 : ℚ) ≤ Q + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hregime.precision_lower hQ
    field_simp at this
    simpa [mul_comm] using this
  norm_num only [Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hinv r

/-- Generic arithmetic compression used by the two KM fixed-power bounds. -/
theorem kmResourceExpression_le_fixed_power
    (leading dimensionPower M F E Q : ℕ) (ε : ℚ) (hε : 0 < ε)
    (hM : M + 1 ≤ (F + 1) * (n + 1) ^ E)
    (hinv : (1 / ε) ^ 10 ≤ ((Q : ℕ) : ℚ) ^ 10) :
    (leading : ℚ) * (n + 1) ^ dimensionPower * (M + 1) ^ 8 / ε ^ 10 ≤
      ((leading * (F + 1) ^ 8 * Q ^ 10 : ℕ) : ℚ) *
        (n + 1) ^ (8 * E + dimensionPower) := by
  have hMpowNat : (M + 1) ^ 8 ≤
      ((F + 1) * (n + 1) ^ E) ^ 8 := Nat.pow_le_pow_left hM 8
  have hMpow : ((M + 1 : ℕ) : ℚ) ^ 8 ≤
      ((((F + 1) * (n + 1) ^ E : ℕ) : ℚ) ^ 8) := by
    exact_mod_cast hMpowNat
  norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow] at hMpow
  calc
    (leading : ℚ) * (n + 1) ^ dimensionPower * (M + 1) ^ 8 / ε ^ 10 =
        (leading : ℚ) * (n + 1) ^ dimensionPower * (M + 1) ^ 8 *
          (1 / ε) ^ 10 := by field_simp
    _ ≤ (leading : ℚ) * (n + 1) ^ dimensionPower *
        (((F : ℚ) + 1) * (n + 1) ^ E) ^ 8 *
          (1 / ε) ^ 10 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMpow (by positivity)) (by positivity)
    _ ≤ (leading : ℚ) * (n + 1) ^ dimensionPower *
        (((F : ℚ) + 1) * (n + 1) ^ E) ^ 8 *
          ((Q : ℕ) : ℚ) ^ 10 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = ((leading * (F + 1) ^ 8 * Q ^ 10 : ℕ) : ℚ) *
        (n + 1) ^ (8 * E + dimensionPower) := by
      push_cast
      rw [mul_pow, ← pow_mul]
      rw [show 8 * E + dimensionPower = dimensionPower + E * 8 by ring, pow_add]
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- Specializing the generic KM resource polynomial produces a large cast-normalization term.
/-- Exercise 9.21(a): the public KM query expression is bounded by a fixed power.  Together with
`boundedInfluenceQueryLearningProgram_queries_le`, this is a pathwise polynomial certificate. -/
theorem boundedInfluenceQueryBudget_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    2 ^ 40 * (n + 1) ^ 2 *
        (learningConsequencesFamilyBound t ε + 1) ^ 8 / ε.1 ^ 10 ≤
      ((learningConsequencesQueryConstant C Q *
        (n + 1) ^ learningConsequencesQueryExponent C Q : ℕ) : ℚ) := by
  have hM := learningConsequencesFamilyBound_add_one_le_fixed_power hregime
  have hinv := one_div_accuracy_pow_le hregime 10
  have hbound := kmResourceExpression_le_fixed_power (2 ^ 40) 2
    (learningConsequencesFamilyBound t ε)
    (learningConsequencesFamilyConstant C Q)
    (learningConsequencesFamilyExponent C Q) (Q + 1) ε.1 ε.2.1 hM hinv
  simpa only [learningConsequencesQueryConstant,
    learningConsequencesQueryExponent, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hbound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- As above, this specialization needs a finite local budget for elaborating the power identity.
/-- Exercise 9.21(a): the public KM charged-work expression is bounded by a fixed power. -/
theorem boundedInfluenceWorkBudget_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    2 ^ 42 * (n + 1) ^ 3 *
        (learningConsequencesFamilyBound t ε + 1) ^ 8 / ε.1 ^ 10 ≤
      ((learningConsequencesWorkConstant C Q *
        (n + 1) ^ learningConsequencesWorkExponent C Q : ℕ) : ℚ) := by
  have hM := learningConsequencesFamilyBound_add_one_le_fixed_power hregime
  have hinv := one_div_accuracy_pow_le hregime 10
  have hbound := kmResourceExpression_le_fixed_power (2 ^ 42) 3
    (learningConsequencesFamilyBound t ε)
    (learningConsequencesFamilyConstant C Q)
    (learningConsequencesFamilyExponent C Q) (Q + 1) ε.1 ε.2.1 hM hinv
  simpa only [learningConsequencesWorkConstant,
    learningConsequencesWorkExponent, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hbound

end

section

/-! ### Fixed-power sample bounds -/

theorem boundedFamilyCoefficientFailureBits_eq
    (M : ℕ) (hM : 0 < M) :
    fourierEstimatorFailureBits (boundedFamilyCoefficientConfidence M hM) =
      Nat.clog 2 (40 * M) := by
  unfold fourierEstimatorFailureBits
  rw [show (boundedFamilyCoefficientConfidence M hM).1 =
    1 / (20 * M) by norm_num [boundedFamilyCoefficientConfidence]]
  have hMrat : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [show (2 : ℚ) / (1 / (20 * M)) = ((40 * M : ℕ) : ℚ) by
    push_cast
    field_simp
    ring]
  rw [Nat.ceil_natCast]

/-- The global second-stage scheduler is cubic in its public family bound. -/
theorem boundedFamilySampleCount_cast_le
    (ε : PositiveLearningParameter) (M : ℕ) (hM : 0 < M) :
    (boundedFamilySampleCount ε M hM : ℚ) ≤
      640 * (M : ℚ) ^ 3 / ε.1 ^ 2 := by
  have hscheduler := fourierEstimatorSampleCount_cast_le
    (boundedFamilyCoefficientAccuracy ε M hM)
    (boundedFamilyCoefficientConfidence M hM)
  have hclog : Nat.clog 2 (40 * M) ≤ 40 * M := by
    apply Nat.clog_le_of_le_pow
    exact nat_self_le_two_pow (40 * M)
  calc
    (boundedFamilySampleCount ε M hM : ℚ) ≤
        4 * fourierEstimatorFailureBits
          (boundedFamilyCoefficientConfidence M hM) /
            (boundedFamilyCoefficientAccuracy ε M hM).1 ^ 2 := by
      simpa [boundedFamilySampleCount] using hscheduler
    _ = 16 * (M : ℚ) ^ 2 * Nat.clog 2 (40 * M) / ε.1 ^ 2 := by
      rw [boundedFamilyCoefficientFailureBits_eq]
      change 4 * Nat.clog 2 (40 * M) / (ε.1 / (2 * M)) ^ 2 = _
      field_simp
      ring
    _ ≤ 16 * (M : ℚ) ^ 2 * (40 * M) / ε.1 ^ 2 := by
      gcongr
      exact_mod_cast hclog
    _ = 640 * (M : ℚ) ^ 3 / ε.1 ^ 2 := by ring

def learningConsequencesSecondStageSampleConstant (C Q : ℕ) : ℕ :=
  640 * learningConsequencesFamilyConstant C Q ^ 3 * (Q + 1) ^ 2

def learningConsequencesSecondStageSampleExponent (C Q : ℕ) : ℕ :=
  3 * learningConsequencesFamilyExponent C Q

theorem cubicSampleExpression_le_fixed_power
    (n M A E Q : ℕ) (ε : ℚ) (hε : 0 < ε)
    (hM : M ≤ A * (n + 1) ^ E)
    (hinv : (1 / ε) ^ 2 ≤ ((Q : ℕ) : ℚ) ^ 2) :
    640 * (M : ℚ) ^ 3 / ε ^ 2 ≤
      ((640 * A ^ 3 * Q ^ 2 : ℕ) : ℚ) * (n + 1) ^ (3 * E) := by
  have hMpowNat : M ^ 3 ≤ (A * (n + 1) ^ E) ^ 3 :=
    Nat.pow_le_pow_left hM 3
  have hMpow : (M : ℚ) ^ 3 ≤
      (((A * (n + 1) ^ E : ℕ) : ℚ) ^ 3) := by exact_mod_cast hMpowNat
  calc
    640 * (M : ℚ) ^ 3 / ε ^ 2 =
        640 * (M : ℚ) ^ 3 * (1 / ε) ^ 2 := by field_simp
    _ ≤ 640 * (((A * (n + 1) ^ E : ℕ) : ℚ) ^ 3) *
        ((Q : ℕ) : ℚ) ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMpow (by norm_num)) hinv
        (by positivity) (by positivity)
    _ = ((640 * A ^ 3 * Q ^ 2 : ℕ) : ℚ) * (n + 1) ^ (3 * E) := by
      push_cast
      rw [mul_pow, ← pow_mul]
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
-- The scheduler cast bound and cubic fixed-power compression normalize a large rational term.
/-- In the subsquare-root regime the dynamically scheduled second-stage row count is bounded by
a fixed power of `n+1`. -/
theorem boundedFamilySampleCount_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    boundedFamilySampleCount ε (learningConsequencesFamilyBound t ε)
        (learningConsequencesFamilyBound_pos t ε) ≤
      learningConsequencesSecondStageSampleConstant C Q *
        (n + 1) ^ learningConsequencesSecondStageSampleExponent C Q := by
  let M := learningConsequencesFamilyBound t ε
  have hscheduler := boundedFamilySampleCount_cast_le ε M
    (learningConsequencesFamilyBound_pos t ε)
  have hM := learningConsequencesFamilyBound_le_fixed_power hregime
  change M ≤ learningConsequencesFamilyConstant C Q *
    (n + 1) ^ learningConsequencesFamilyExponent C Q at hM
  have hinv := one_div_accuracy_pow_le hregime 2
  have hexpression := cubicSampleExpression_le_fixed_power n M
    (learningConsequencesFamilyConstant C Q)
    (learningConsequencesFamilyExponent C Q) (Q + 1) ε.1 ε.2.1
    hM hinv
  have hbound := hscheduler.trans hexpression
  have hbound' :
      (boundedFamilySampleCount ε M
        (learningConsequencesFamilyBound_pos t ε) : ℚ) ≤
      ((learningConsequencesSecondStageSampleConstant C Q *
        (n + 1) ^ learningConsequencesSecondStageSampleExponent C Q : ℕ) : ℚ) := by
    simpa only [learningConsequencesSecondStageSampleConstant,
      learningConsequencesSecondStageSampleExponent, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hbound
  exact_mod_cast hbound'

end

section

/-- Exponent coefficient controlling the singleton-discovery scheduler. -/
def learningConsequencesSingletonExponentCoefficient (C Q : ℕ) : ℕ :=
  (8 * (C + 1) * (Q + 1)) ^ 4 +
    8 * learningConsequencesDegreeCoefficient C Q + 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- This is the main rational threshold expansion for the singleton scheduler.
/-- First half of the singleton-threshold estimate, retaining an elementary finite expression. -/
theorem one_div_learningConsequencesThreshold_sq_le_expression
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    (1 / learningConsequencesThreshold t ε : ℚ) ^ 2 ≤
      (((8 * (C + 1) * (Q + 1)) ^ 4 *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1) ^ 4 *
        9 ^ (2 * learningConsequencesDegreeCoefficient C Q *
          (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ) : ℚ) := by
  let s : ℕ := Nat.sqrt (Nat.clog 2 (n + 1)) + 1
  let A : ℕ := learningConsequencesDegreeCoefficient C Q
  let R₀ : ℕ := (8 * (C + 1) * (Q + 1)) ^ 4
  let k := learningConsequencesDegree t ε
  have hs : 1 ≤ s := by simp [s]
  have hk : k ≤ A * s := by
    simpa [k, A, s] using learningConsequencesDegree_le_subsqrt hregime
  have ht : t.1 ≤ ((C + 1) * s : ℕ) := by
    simpa [s] using hregime.influence_le
  have hη : (1 : ℚ) / (8 * (Q + 1)) ≤
      learningConsequencesInternalError ε := by
    unfold learningConsequencesInternalError
    calc
      (1 : ℚ) / (8 * (Q + 1)) = ((1 : ℚ) / (Q + 1)) / 8 := by
        field_simp
      _ ≤ ε.1 / 8 := div_le_div_of_nonneg_right
        hregime.precision_lower (by norm_num)
  have hηpos := learningConsequencesInternalError_pos ε
  have hηlowerPos : (0 : ℚ) < (1 : ℚ) / (8 * (Q + 1)) := by positivity
  have hratio : (1 / learningConsequencesThreshold t ε : ℚ) ^ 2 ≤
      (R₀ * s ^ 4 * 9 ^ (2 * A * s) : ℕ) := by
    have htpos : (0 : ℚ) < t.1 := t.2
    calc
      (1 / learningConsequencesThreshold t ε : ℚ) ^ 2 =
          t.1 ^ 4 / learningConsequencesInternalError ε ^ 4 * 9 ^ (2 * k) := by
        unfold learningConsequencesThreshold
        dsimp [k]
        field_simp [htpos.ne', hηpos.ne']
        rw [← pow_mul]
        rw [show learningConsequencesDegree t ε * 2 =
          2 * learningConsequencesDegree t ε by ring]
        rw [← mul_pow]
        norm_num
      _ ≤ (((C + 1) * s : ℕ) : ℚ) ^ 4 /
          ((1 : ℚ) / (8 * (Q + 1))) ^ 4 * 9 ^ (2 * A * s) := by
        have htPow : t.1 ^ 4 ≤ (((C + 1) * s : ℕ) : ℚ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) ht 4
        have hden : ((1 : ℚ) / (8 * (Q + 1))) ^ 4 ≤
            learningConsequencesInternalError ε ^ 4 :=
          pow_le_pow_left₀ hηlowerPos.le hη 4
        have hpow : (9 : ℚ) ^ (2 * k) ≤ 9 ^ (2 * A * s) := by
          apply pow_le_pow_right₀ (by norm_num)
          calc
            2 * k ≤ 2 * (A * s) := Nat.mul_le_mul_left 2 hk
            _ = 2 * A * s := by ring
        calc
          t.1 ^ 4 / learningConsequencesInternalError ε ^ 4 * 9 ^ (2 * k) ≤
              (((C + 1) * s : ℕ) : ℚ) ^ 4 /
                learningConsequencesInternalError ε ^ 4 * 9 ^ (2 * k) := by
            gcongr
          _ ≤ (((C + 1) * s : ℕ) : ℚ) ^ 4 /
                ((1 : ℚ) / (8 * (Q + 1))) ^ 4 * 9 ^ (2 * k) := by
            let X : ℚ := (((C + 1) * s : ℕ) : ℚ) ^ 4
            have hX : 0 ≤ X := by dsimp [X]; positivity
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hX (by positivity) hden) (by positivity)
          _ ≤ (((C + 1) * s : ℕ) : ℚ) ^ 4 /
                ((1 : ℚ) / (8 * (Q + 1))) ^ 4 * 9 ^ (2 * A * s) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (R₀ * s ^ 4 * 9 ^ (2 * A * s) : ℕ) := by
        dsimp [R₀]
        push_cast
        field_simp
  exact hratio

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- The finite exponential compression contains several nested square and power bounds.
/-- The elementary singleton expression is bounded by the advertised binary exponential. -/
theorem learningConsequencesSingletonExpression_le_two_pow
    (n C Q : ℕ) :
    (8 * (C + 1) * (Q + 1)) ^ 4 *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1) ^ 4 *
        9 ^ (2 * learningConsequencesDegreeCoefficient C Q *
          (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) ≤
      2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) := by
  let s : ℕ := Nat.sqrt (Nat.clog 2 (n + 1)) + 1
  let A : ℕ := learningConsequencesDegreeCoefficient C Q
  let R₀ : ℕ := (8 * (C + 1) * (Q + 1)) ^ 4
  let H : ℕ := learningConsequencesSingletonExponentCoefficient C Q
  have hs : 1 ≤ s := by simp [s]
  have hR₀ : R₀ ≤ 2 ^ (R₀ * s) := by
    exact (nat_self_le_two_pow R₀).trans
      (Nat.pow_le_pow_right (by norm_num) (by
        simpa using Nat.mul_le_mul_left R₀ hs))
  have hsPow : s ^ 4 ≤ 2 ^ (4 * s) := by
    calc
      s ^ 4 ≤ (2 ^ s) ^ 4 := Nat.pow_le_pow_left (nat_self_le_two_pow s) 4
      _ = 2 ^ (4 * s) := (pow_mul 2 s 4).symm.trans (by
        congr 1
        ring)
  have h9 : 9 ^ (2 * A * s) ≤ 2 ^ (8 * A * s) := by
    calc
      9 ^ (2 * A * s) ≤ 16 ^ (2 * A * s) :=
        Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (8 * A * s) := by
        rw [show 16 = 2 ^ 4 by norm_num]
        exact (pow_mul 2 4 (2 * A * s)).symm.trans (by
          congr 1
          ring)
  have hNat : R₀ * s ^ 4 * 9 ^ (2 * A * s) ≤ 2 ^ (H * s) := by
    calc
      R₀ * s ^ 4 * 9 ^ (2 * A * s) ≤
          2 ^ (R₀ * s) * 2 ^ (4 * s) * 2 ^ (8 * A * s) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hR₀ hsPow) h9
      _ = 2 ^ ((R₀ + 8 * A + 4) * s) := by
        rw [← pow_add, ← pow_add]
        congr 1
        ring
      _ = 2 ^ (H * s) := by
        rw [show H = R₀ + 8 * A + 4 by
          dsimp [H, R₀, A, learningConsequencesSingletonExponentCoefficient]]
  change R₀ * s ^ 4 * 9 ^ (2 * A * s) ≤ 2 ^ (H * s)
  exact hNat

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Combining the two preceding large expressions requires the same declaration-local budget.
/-- The reciprocal square of the influential-coordinate threshold is exponentially bounded in
`sqrt(clog₂(n+1))+1`, hence polynomially bounded in `n`. -/
theorem one_div_learningConsequencesThreshold_sq_le_two_pow
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    (1 / learningConsequencesThreshold t ε : ℚ) ^ 2 ≤
      (2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ) := by
  exact (one_div_learningConsequencesThreshold_sq_le_expression hregime).trans
    (by exact_mod_cast learningConsequencesSingletonExpression_le_two_pow n C Q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Normalizing the `min` split and reciprocal squares is deterministic but elaboration-heavy.
/-- The capped singleton accuracy has polynomially bounded reciprocal square. -/
theorem one_div_singletonInfluenceAccuracy_sq_le
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    (1 / (singletonInfluenceAccuracy t ε).1 : ℚ) ^ 2 ≤
      ((16 * 2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
        (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ) : ℚ) := by
  let τ := learningConsequencesThreshold t ε
  let P : ℕ := 2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
    (Nat.sqrt (Nat.clog 2 (n + 1)) + 1))
  change (1 / (singletonInfluenceAccuracy t ε).1 : ℚ) ^ 2 ≤
    ((16 * P : ℕ) : ℚ)
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have hP : (1 / τ : ℚ) ^ 2 ≤ P := by
    have hbase := one_div_learningConsequencesThreshold_sq_le_two_pow hregime
    change (1 / τ : ℚ) ^ 2 ≤ (P : ℚ) at hbase
    exact hbase
  by_cases h : τ / 4 ≤ (1 / 2 : ℚ)
  · rw [show (singletonInfluenceAccuracy t ε).1 = τ / 4 by
      rw [singletonInfluenceAccuracy_value, min_eq_left]
      exact h]
    calc
      (1 / (τ / 4) : ℚ) ^ 2 = (16 : ℚ) * (1 / τ : ℚ) ^ 2 := by
        simp only [div_eq_mul_inv]
        norm_num
        ring
      _ ≤ (16 : ℚ) * (P : ℚ) :=
        mul_le_mul_of_nonneg_left hP (by norm_num)
  · rw [show (singletonInfluenceAccuracy t ε).1 = (1 / 2 : ℚ) by
      rw [singletonInfluenceAccuracy_value, min_eq_right]
      exact le_of_not_ge h]
    have hPone : (1 : ℚ) ≤ P := by exact_mod_cast Nat.one_le_two_pow
    calc
      (1 / (1 / 2 : ℚ)) ^ 2 = 4 := by norm_num
      _ ≤ 16 * 1 := by norm_num
      _ ≤ 16 * (P : ℚ) :=
        mul_le_mul_of_nonneg_left hPone (by norm_num)

theorem singletonInfluenceFailureBits_eq
    (n : ℕ) :
    fourierEstimatorFailureBits (singletonInfluenceConfidence n) =
      Nat.clog 2 (40 * (n + 1)) := by
  unfold fourierEstimatorFailureBits
  rw [show (singletonInfluenceConfidence n).1 =
    1 / (20 * (n + 1)) by norm_num [singletonInfluenceConfidence]]
  rw [show (2 : ℚ) / (1 / (20 * (n + 1))) =
      ((40 * (n + 1) : ℕ) : ℚ) by
    push_cast
    field_simp
    ring]
  rw [Nat.ceil_natCast]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- The scheduler estimate combines failure-bit and reciprocal-square expansions.
/-- Explicit polynomial row bound for the first-stage singleton estimates. -/
theorem singletonInfluenceSampleCount_cast_le_subsqrt
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    (singletonInfluenceSampleCount n t ε : ℚ) ≤
      (2560 : ℚ) * (n + 1) *
        ((2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
          (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) : ℕ) : ℚ) := by
  let P : ℕ := 2 ^ (learningConsequencesSingletonExponentCoefficient C Q *
    (Nat.sqrt (Nat.clog 2 (n + 1)) + 1))
  change (singletonInfluenceSampleCount n t ε : ℚ) ≤
    (2560 : ℚ) * (n + 1) * (P : ℚ)
  have hscheduler := fourierEstimatorSampleCount_cast_le
    (singletonInfluenceAccuracy t ε) (singletonInfluenceConfidence n)
  have hbits : Nat.clog 2 (40 * (n + 1)) ≤ 40 * (n + 1) := by
    apply Nat.clog_le_of_le_pow
    exact nat_self_le_two_pow (40 * (n + 1))
  have hinvBase := one_div_singletonInfluenceAccuracy_sq_le hregime
  have hinv : (1 / (singletonInfluenceAccuracy t ε).1 : ℚ) ^ 2 ≤
      (16 : ℚ) * (P : ℚ) := by
    simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using hinvBase
  calc
    (singletonInfluenceSampleCount n t ε : ℚ) ≤
        4 * fourierEstimatorFailureBits (singletonInfluenceConfidence n) /
          (singletonInfluenceAccuracy t ε).1 ^ 2 := by
      simpa [singletonInfluenceSampleCount] using hscheduler
    _ = 4 * fourierEstimatorFailureBits (singletonInfluenceConfidence n) *
        (1 / (singletonInfluenceAccuracy t ε).1) ^ 2 := by
      simp only [div_eq_mul_inv]
      norm_num
    _ ≤ (4 : ℚ) * (40 * (n + 1) : ℚ) *
        ((16 : ℚ) * (P : ℚ)) := by
      have hbitsRat : (fourierEstimatorFailureBits
          (singletonInfluenceConfidence n) : ℚ) ≤ 40 * (n + 1) := by
        rw [singletonInfluenceFailureBits_eq]
        exact_mod_cast hbits
      calc
        (4 : ℚ) * fourierEstimatorFailureBits (singletonInfluenceConfidence n) *
            (1 / (singletonInfluenceAccuracy t ε).1) ^ 2 ≤
          4 * (40 * (n + 1) : ℚ) *
            (1 / (singletonInfluenceAccuracy t ε).1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hbitsRat (by norm_num)) (sq_nonneg _)
        _ ≤ 4 * (40 * (n + 1) : ℚ) * ((16 : ℚ) * (P : ℚ)) :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (by norm_num)
              (mul_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le (n + 1))))
    _ = (2560 : ℚ) * (n + 1) *
        (P : ℚ) := by ring

def learningConsequencesSingletonSampleConstant (C Q : ℕ) : ℕ :=
  2560 * 2 ^ (2 * learningConsequencesSingletonExponentCoefficient C Q)

def learningConsequencesSingletonSampleExponent (C Q : ℕ) : ℕ :=
  learningConsequencesSingletonExponentCoefficient C Q + 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- This finite power rearrangement can require deep normalization on large symbolic exponents.
theorem two_pow_mul_sqrt_clog_add_one_le_fixed_power (n H : ℕ) :
    2 ^ (H * (Nat.sqrt (Nat.clog 2 (n + 1)) + 1)) ≤
      2 ^ (2 * H) * (n + 1) ^ H := by
  let L := Nat.clog 2 (n + 1)
  let s := Nat.sqrt L + 1
  have hsL : s ≤ L + 1 := by
    dsimp [s]
    exact Nat.add_le_add_right (Nat.sqrt_le_self L) 1
  have hclog := two_pow_clog_le_two_mul (n + 1) (by omega)
  change 2 ^ (H * s) ≤ 2 ^ (2 * H) * (n + 1) ^ H
  calc
    2 ^ (H * s) ≤ 2 ^ (H * (L + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left H hsL)
    _ = 2 ^ H * (2 ^ L) ^ H := by
      rw [show H * (L + 1) = H + L * H by ring, pow_add, pow_mul]
    _ ≤ 2 ^ H * (2 * (n + 1)) ^ H := by gcongr
    _ = 2 ^ (2 * H) * (n + 1) ^ H := by
      rw [mul_pow]
      calc
        2 ^ H * (2 ^ H * (n + 1) ^ H) =
            (2 ^ H * 2 ^ H) * (n + 1) ^ H := by ring
        _ = 2 ^ (H + H) * (n + 1) ^ H := by rw [pow_add]
        _ = 2 ^ (2 * H) * (n + 1) ^ H := by rw [show H + H = 2 * H by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
-- Final singleton sample compression reuses both heavy scheduler bounds above.
theorem singletonInfluenceSampleCount_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    singletonInfluenceSampleCount n t ε ≤
      learningConsequencesSingletonSampleConstant C Q *
        (n + 1) ^ learningConsequencesSingletonSampleExponent C Q := by
  let L := Nat.clog 2 (n + 1)
  let s := Nat.sqrt L + 1
  let H := learningConsequencesSingletonExponentCoefficient C Q
  have hpow : 2 ^ (H * s) ≤
      2 ^ (2 * H) * (n + 1) ^ H := by
    have hbase := two_pow_mul_sqrt_clog_add_one_le_fixed_power n
      (learningConsequencesSingletonExponentCoefficient C Q)
    change 2 ^ (H * s) ≤ 2 ^ (2 * H) * (n + 1) ^ H at hbase
    exact hbase
  have hscheduler := singletonInfluenceSampleCount_cast_le_subsqrt hregime
  have hscheduler' : (singletonInfluenceSampleCount n t ε : ℚ) ≤
      (2560 : ℚ) * (n + 1) * ((2 ^ (H * s) : ℕ) : ℚ) := by
    simpa only [L, s, H] using hscheduler
  have hpowRat : ((2 ^ (H * s) : ℕ) : ℚ) ≤
      ((2 ^ (2 * H) * (n + 1) ^ H : ℕ) : ℚ) := by
    exact_mod_cast hpow
  have htargetNat :
      2560 * (n + 1) * (2 ^ (2 * H) * (n + 1) ^ H) =
        learningConsequencesSingletonSampleConstant C Q *
          (n + 1) ^ learningConsequencesSingletonSampleExponent C Q := by
    unfold learningConsequencesSingletonSampleConstant
      learningConsequencesSingletonSampleExponent
    rw [pow_succ]
    ring
  have hbound : (singletonInfluenceSampleCount n t ε : ℚ) ≤
      ((learningConsequencesSingletonSampleConstant C Q *
        (n + 1) ^ learningConsequencesSingletonSampleExponent C Q : ℕ) : ℚ) := by
    calc
      (singletonInfluenceSampleCount n t ε : ℚ) ≤
          (2560 : ℚ) * (n + 1) * ((2 ^ (H * s) : ℕ) : ℚ) := hscheduler'
      _ ≤ (2560 : ℚ) * (n + 1) *
          ((2 ^ (2 * H) * (n + 1) ^ H : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left hpowRat
          (mul_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le (n + 1)))
      _ = ((learningConsequencesSingletonSampleConstant C Q *
          (n + 1) ^ learningConsequencesSingletonSampleExponent C Q : ℕ) : ℚ) := by
        have hcast := congrArg (fun value : ℕ => (value : ℚ)) htargetNat
        norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat] at hcast
        norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat]
        exact hcast
  exact_mod_cast hbound

end

section

/-- Fixed exponent for the complete two-stage random-example budget. -/
def learningConsequencesRandomExampleExponent (C Q : ℕ) : ℕ :=
  max (learningConsequencesSingletonSampleExponent C Q + 1)
    (learningConsequencesFamilyExponent C Q +
      learningConsequencesSecondStageSampleExponent C Q)

def learningConsequencesRandomExampleConstant (C Q : ℕ) : ℕ :=
  learningConsequencesSingletonSampleConstant C Q +
    learningConsequencesFamilyConstant C Q *
      learningConsequencesSecondStageSampleConstant C Q

def learningConsequencesRandomExampleWorkExponent (C Q : ℕ) : ℕ :=
  max (learningConsequencesSingletonSampleExponent C Q + 2)
    (learningConsequencesFamilyExponent C Q +
      learningConsequencesSecondStageSampleExponent C Q + 1)

def learningConsequencesRandomExampleWorkConstant (C Q : ℕ) : ℕ :=
  2 * learningConsequencesSingletonSampleConstant C Q + 1 +
    2 * learningConsequencesFamilyConstant C Q *
      learningConsequencesSecondStageSampleConstant C Q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
-- Combining both scheduler stages expands the largest finite resource polynomial in the module.
/-- Exercise 9.21(b): the public two-stage random-example budget is bounded by one fixed power
of the ambient dimension. -/
theorem monotoneBoundedInfluenceRandomExampleBudget_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    monotoneBoundedInfluenceRandomExampleBudget n t ε ≤
      learningConsequencesRandomExampleConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleExponent C Q := by
  let N := n + 1
  let M := learningConsequencesFamilyBound t ε
  let m₁ := singletonInfluenceSampleCount n t ε
  let m₂ := boundedFamilySampleCount ε M
    (learningConsequencesFamilyBound_pos t ε)
  let A := learningConsequencesFamilyConstant C Q
  let A₁ := learningConsequencesSingletonSampleConstant C Q
  let A₂ := learningConsequencesSecondStageSampleConstant C Q
  let E := learningConsequencesFamilyExponent C Q
  let E₁ := learningConsequencesSingletonSampleExponent C Q
  let E₂ := learningConsequencesSecondStageSampleExponent C Q
  let D := learningConsequencesRandomExampleExponent C Q
  have hn : n ≤ N := by simp [N]
  have hN : 1 ≤ N := by simp [N]
  have hM : M ≤ A * N ^ E := by
    simpa [M, A, N, E, learningConsequencesFamilyConstant] using
      learningConsequencesFamilyBound_le_fixed_power hregime
  have hm₁ : m₁ ≤ A₁ * N ^ E₁ := by
    simpa [m₁, A₁, N, E₁] using
      singletonInfluenceSampleCount_le_fixed_power hregime
  have hm₂ : m₂ ≤ A₂ * N ^ E₂ := by
    simpa [m₂, M, A₂, N, E₂] using
      boundedFamilySampleCount_le_fixed_power hregime
  have hfirst : n * m₁ ≤ A₁ * N ^ (E₁ + 1) := by
    calc
      n * m₁ ≤ N * (A₁ * N ^ E₁) := Nat.mul_le_mul hn hm₁
      _ = A₁ * N ^ (E₁ + 1) := by rw [pow_succ]; ring
  have hsecond : M * m₂ ≤ A * A₂ * N ^ (E + E₂) := by
    calc
      M * m₂ ≤ (A * N ^ E) * (A₂ * N ^ E₂) := Nat.mul_le_mul hM hm₂
      _ = A * A₂ * N ^ (E + E₂) := by rw [pow_add]; ring
  have hE₁ : E₁ + 1 ≤ D := by
    exact Nat.le_max_left _ _
  have hE₂ : E + E₂ ≤ D := by
    exact Nat.le_max_right _ _
  unfold monotoneBoundedInfluenceRandomExampleBudget
  change n * m₁ + M * m₂ ≤ _
  calc
    n * m₁ + M * m₂ ≤
        A₁ * N ^ (E₁ + 1) + A * A₂ * N ^ (E + E₂) :=
      Nat.add_le_add hfirst hsecond
    _ ≤ A₁ * N ^ D + A * A₂ * N ^ D := by
      exact Nat.add_le_add
        (Nat.mul_le_mul_left A₁ (Nat.pow_le_pow_right hN hE₁))
        (Nat.mul_le_mul_left (A * A₂) (Nat.pow_le_pow_right hN hE₂))
    _ = learningConsequencesRandomExampleConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleExponent C Q := by
      dsimp [A, A₁, A₂, D, N, learningConsequencesRandomExampleConstant]
      ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 14000000 in
-- The charged-work variant adds one more symbolic dimension factor to the same expansion.
/-- Exercise 9.21(b): the charged local-work budget is likewise bounded by a fixed power. -/
theorem monotoneBoundedInfluenceWorkBudget_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q) :
    monotoneBoundedInfluenceWorkBudget n t ε ≤
      learningConsequencesRandomExampleWorkConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleWorkExponent C Q := by
  let N := n + 1
  let M := learningConsequencesFamilyBound t ε
  let m₁ := singletonInfluenceSampleCount n t ε
  let m₂ := boundedFamilySampleCount ε M
    (learningConsequencesFamilyBound_pos t ε)
  let A := learningConsequencesFamilyConstant C Q
  let A₁ := learningConsequencesSingletonSampleConstant C Q
  let A₂ := learningConsequencesSecondStageSampleConstant C Q
  let E := learningConsequencesFamilyExponent C Q
  let E₁ := learningConsequencesSingletonSampleExponent C Q
  let E₂ := learningConsequencesSecondStageSampleExponent C Q
  let D := learningConsequencesRandomExampleWorkExponent C Q
  have hN : 1 ≤ N := by simp [N]
  have hn : n ≤ N := by simp [N]
  have hnTwo : n + 2 ≤ 2 * N := by simp [N]; omega
  have hM : M ≤ A * N ^ E := by
    simpa [M, A, N, E, learningConsequencesFamilyConstant] using
      learningConsequencesFamilyBound_le_fixed_power hregime
  have hm₁ : m₁ ≤ A₁ * N ^ E₁ := by
    simpa [m₁, A₁, N, E₁] using
      singletonInfluenceSampleCount_le_fixed_power hregime
  have hm₂ : m₂ ≤ A₂ * N ^ E₂ := by
    simpa [m₂, M, A₂, N, E₂] using
      boundedFamilySampleCount_le_fixed_power hregime
  have hfirst : n * m₁ * (n + 2) ≤
      2 * A₁ * N ^ (E₁ + 2) := by
    calc
      n * m₁ * (n + 2) ≤ N * (A₁ * N ^ E₁) * (2 * N) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hn hm₁) hnTwo
      _ = 2 * A₁ * N ^ (E₁ + 2) := by
        rw [show E₁ + 2 = E₁ + 1 + 1 by omega, pow_succ, pow_succ]
        ring
  have hsecond : M * m₂ * (n + 2) ≤
      2 * A * A₂ * N ^ (E + E₂ + 1) := by
    calc
      M * m₂ * (n + 2) ≤
          (A * N ^ E) * (A₂ * N ^ E₂) * (2 * N) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul hM hm₂) hnTwo
      _ = 2 * A * A₂ * N ^ (E + E₂ + 1) := by
        rw [pow_add, pow_succ]
        ring
  have hE₁ : E₁ + 2 ≤ D := Nat.le_max_left _ _
  have hE₂ : E + E₂ + 1 ≤ D := Nat.le_max_right _ _
  have hD : D ≠ 0 := by
    unfold D learningConsequencesRandomExampleWorkExponent
    omega
  have hnD : n ≤ N ^ D := hn.trans (le_self_pow₀ hN hD)
  unfold monotoneBoundedInfluenceWorkBudget
  change n * m₁ * (n + 2) + n + M * m₂ * (n + 2) ≤ _
  calc
    n * m₁ * (n + 2) + n + M * m₂ * (n + 2) ≤
        2 * A₁ * N ^ (E₁ + 2) + N ^ D +
          2 * A * A₂ * N ^ (E + E₂ + 1) := by
      exact Nat.add_le_add (Nat.add_le_add hfirst hnD) hsecond
    _ ≤ 2 * A₁ * N ^ D + 1 * N ^ D +
          2 * A * A₂ * N ^ D := by
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.mul_le_mul_left (2 * A₁) (Nat.pow_le_pow_right hN hE₁)) (by simp))
        (Nat.mul_le_mul_left (2 * A * A₂) (Nat.pow_le_pow_right hN hE₂))
    _ = learningConsequencesRandomExampleWorkConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleWorkExponent C Q := by
      dsimp [A, A₁, A₂, D, N,
        learningConsequencesRandomExampleWorkConstant]
      ring

/-- Exercise 9.21(b)'s complete pathwise fixed-power certificate. -/
theorem monotoneBoundedInfluenceRandomExampleProgram_cost_le_fixed_power
    {C Q : ℕ} {t : PositiveInfluenceBound}
    {ε : PositiveLearningParameter}
    (hregime : LearningConsequencesSubsqrtRegime n t ε C Q)
    (target : BooleanFunction n)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (monotoneBoundedInfluenceRandomExampleProgram n t ε)).support) :
    outcome.2.randomExamples ≤ learningConsequencesRandomExampleConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleExponent C Q ∧
      outcome.2.queries = 0 ∧
      outcome.2.work ≤ learningConsequencesRandomExampleWorkConstant C Q *
        (n + 1) ^ learningConsequencesRandomExampleWorkExponent C Q := by
  rcases monotoneBoundedInfluenceRandomExampleProgram_cost_le
    target t ε outcome houtcome with ⟨hrandom, hquery, hwork⟩
  exact ⟨hrandom.trans
      (monotoneBoundedInfluenceRandomExampleBudget_le_fixed_power hregime),
    hquery,
    hwork.trans (monotoneBoundedInfluenceWorkBudget_le_fixed_power hregime)⟩

/-- The decision-tree-size influence envelope belongs to the subsquare-root regime with the
fixed class exponent `C=d+1`. -/
theorem decisionTreeSizeInfluenceBound_subsqrtRegime
    (n d Q : ℕ) (ε : PositiveLearningParameter) (hn : 1 ≤ n)
    (hprecision : (1 : ℚ) / (Q + 1) ≤ ε.1) :
    LearningConsequencesSubsqrtRegime n
      (decisionTreeSizeInfluenceBound n d) ε (d + 1) Q := by
  refine ⟨hn, hprecision, ?_⟩
  let L := Nat.clog 2 (n + 1)
  let r := Nat.sqrt L
  let K := (d + 1) * (r + 1)
  have hL : L ≤ (r + 1) ^ 2 := by
    exact (Nat.lt_succ_sqrt' L).le
  have hd : d ≤ (d + 1) ^ 2 := by nlinarith
  have hproduct : d * L ≤ K ^ 2 := by
    calc
      d * L ≤ (d + 1) ^ 2 * (r + 1) ^ 2 := Nat.mul_le_mul hd hL
      _ = K ^ 2 := by dsimp [K]; ring
  have hsqrt : Nat.sqrt (d * L) ≤ K := by
    calc
      Nat.sqrt (d * L) ≤ Nat.sqrt (K ^ 2) := Nat.sqrt_le_sqrt hproduct
      _ = K := Nat.sqrt_eq' K
  have hrpos : 1 ≤ r + 1 := by omega
  have hnat : Nat.sqrt (d * Nat.clog 2 (n + 1)) + 1 ≤
      (d + 2) * (Nat.sqrt (Nat.clog 2 (n + 1)) + 1) := by
    change Nat.sqrt (d * L) + 1 ≤ (d + 2) * (r + 1)
    calc
      Nat.sqrt (d * L) + 1 ≤ K + 1 := Nat.add_le_add_right hsqrt 1
      _ ≤ K + (r + 1) := Nat.add_le_add_left hrpos K
      _ = (d + 2) * (r + 1) := by dsimp [K]; ring
  dsimp [decisionTreeSizeInfluenceBound]
  exact_mod_cast hnat

/-- Exercise 9.21(c): for fixed leaf exponent `d` and fixed accuracy, the public family bound is
an explicit fixed power of the dimension. -/
theorem decisionTreeSizeFamilyBound_le_fixed_power
    (n d Q : ℕ) (ε : PositiveLearningParameter) (hn : 1 ≤ n)
    (hprecision : (1 : ℚ) / (Q + 1) ≤ ε.1) :
    learningConsequencesFamilyBound (decisionTreeSizeInfluenceBound n d) ε ≤
      learningConsequencesFamilyConstant (d + 1) Q *
        (n + 1) ^ learningConsequencesFamilyExponent (d + 1) Q := by
  exact learningConsequencesFamilyBound_le_fixed_power
    (decisionTreeSizeInfluenceBound_subsqrtRegime n d Q ε hn hprecision)

/-- Exercise 9.21(c)'s final pathwise fixed-power random-example/work certificate. -/
theorem monotoneDecisionTreeSizeRandomExampleProgram_cost_le_fixed_power
    (target : BooleanFunction n) (d Q : ℕ) (ε : PositiveLearningParameter)
    (hn : 1 ≤ n) (hprecision : (1 : ℚ) / (Q + 1) ≤ ε.1)
    (outcome : SparseFourierHypothesis n × LearningCost)
    (houtcome : outcome ∈ (LearningProgram.runWithCost target
      (monotoneDecisionTreeSizeRandomExampleProgram n d ε)).support) :
    outcome.2.randomExamples ≤
        learningConsequencesRandomExampleConstant (d + 1) Q *
          (n + 1) ^ learningConsequencesRandomExampleExponent (d + 1) Q ∧
      outcome.2.queries = 0 ∧
      outcome.2.work ≤
        learningConsequencesRandomExampleWorkConstant (d + 1) Q *
          (n + 1) ^ learningConsequencesRandomExampleWorkExponent (d + 1) Q := by
  exact monotoneBoundedInfluenceRandomExampleProgram_cost_le_fixed_power
    (decisionTreeSizeInfluenceBound_subsqrtRegime n d Q ε hn hprecision)
    target outcome
    (by simpa [monotoneDecisionTreeSizeRandomExampleProgram] using houtcome)

end

end FABL
