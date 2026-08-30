/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter02.FKN
public import FABL.Chapter03.LowDegreeSpectralConcentration
public import FABL.Chapter06.Pseudorandomness.RandomFunctions

/-!
# Reasonable random variables and low-degree anticoncentration

Book items: Definition 9.1, Example 9.2 (finite instances), the Bonami Lemma,
Propositions 9.3--9.5, Theorem 9.7, and the reasonableness parts of Exercises 9.1--9.2.

The probability statements in this file use a finite `PMF` explicitly.  In particular,
Proposition 9.5 takes its minimum only over the positive support of the law; zero-mass values
of the ambient finite type do not change the random variable.
-/

open Finset
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Equation (9.2), delegated to the canonical odd/even slicing identity from the FKN
development. -/
theorem equation9_2_expect_sq
    (d e : {−1,1}^[n] → ℝ)
    (f : {−1,1}^[n + 1] → ℝ)
    (hf : ∀ b x, f (Fin.cons b x) = signValue b * d x + e x) :
    (𝔼 x, f x ^ 2) = (𝔼 x, d x ^ 2) + 𝔼 x, e x ^ 2 :=
  expect_sq_eq_expect_odd_even d e f hf

/-- Equation (9.1), delegated to the canonical odd/even fourth-moment identity from the FKN
development. -/
theorem equation9_1_expect_fourth
    (d e : {−1,1}^[n] → ℝ)
    (f : {−1,1}^[n + 1] → ℝ)
    (hf : ∀ b x, f (Fin.cons b x) = signValue b * d x + e x) :
    (𝔼 x, f x ^ 4) =
      (𝔼 x, d x ^ 4) + 6 * (𝔼 x, d x ^ 2 * e x ^ 2) + 𝔼 x, e x ^ 4 :=
  expect_fourth_eq_expect_odd_even d e f hf

/-! ## Finite-PMF probability inequalities -/

/-- The probability of an event under a finite probability mass function. -/
noncomputable def pmfEventProbability {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact pmfExpectation p fun x ↦ if event x then 1 else 0

/-- Extensionality for finite-PMF event probabilities. -/
theorem pmfEventProbability_congr {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) :
    pmfEventProbability p P = pmfEventProbability p Q := by
  classical
  unfold pmfEventProbability
  apply congrArg (pmfExpectation p)
  funext x
  simp only [h x]

/-- Event probability is nonnegative. -/
theorem pmfEventProbability_nonneg {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (P : Ω → Prop) :
    0 ≤ pmfEventProbability p P := by
  classical
  unfold pmfEventProbability
  exact pmfExpectation_nonneg p fun x ↦ by split_ifs <;> norm_num

/-- Event probability is at most one. -/
theorem pmfEventProbability_le_one {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (P : Ω → Prop) :
    pmfEventProbability p P ≤ 1 := by
  classical
  rw [← pmfExpectation_const_one p]
  unfold pmfEventProbability
  apply pmfExpectation_mono
  intro x
  split_ifs <;> norm_num

/-- Under the uniform finite PMF, event probability is normalized counting probability. -/
theorem pmfEventProbability_uniformPMF_eq_uniformProbability
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) [DecidablePred P] :
    pmfEventProbability (uniformPMF Ω) P = uniformProbability P := by
  classical
  unfold pmfEventProbability uniformProbability
  rw [pmfExpectation_uniformPMF_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx]

/-- Weighted Cauchy--Schwarz for expectation under a finite PMF. -/
theorem pmfExpectation_mul_sq_le_sq_mul_sq {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (f g : Ω → ℝ) :
    pmfExpectation p (fun x ↦ f x * g x) ^ 2 ≤
      pmfExpectation p (fun x ↦ f x ^ 2) *
        pmfExpectation p (fun x ↦ g x ^ 2) := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun x ↦ Real.sqrt (p x).toReal * f x)
    (fun x ↦ Real.sqrt (p x).toReal * g x)
  have hleft :
      (∑ x, (Real.sqrt (p x).toReal * f x) *
          (Real.sqrt (p x).toReal * g x)) =
        pmfExpectation p (fun x ↦ f x * g x) := by
    unfold pmfExpectation
    apply Finset.sum_congr rfl
    intro x _
    calc
      Real.sqrt (p x).toReal * f x *
          (Real.sqrt (p x).toReal * g x) =
          (Real.sqrt (p x).toReal * Real.sqrt (p x).toReal) *
            (f x * g x) := by ring
      _ = (p x).toReal * (f x * g x) := by
        rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hfirst :
      (∑ x, (Real.sqrt (p x).toReal * f x) ^ 2) =
        pmfExpectation p (fun x ↦ f x ^ 2) := by
    unfold pmfExpectation
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hsecond :
      (∑ x, (Real.sqrt (p x).toReal * g x) ^ 2) =
        pmfExpectation p (fun x ↦ g x ^ 2) := by
    unfold pmfExpectation
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hleft, hfirst, hsecond] at hcs
  exact hcs

/-- Finite PMF expectation preserves subtraction. -/
theorem pmfExpectation_sub {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (f g : Ω → ℝ) :
    pmfExpectation p (fun x ↦ f x - g x) =
      pmfExpectation p f - pmfExpectation p g := by
  unfold pmfExpectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A pointwise nonnegative finite-PMF random variable has positive expectation as soon as it is
positive at one positive-mass atom. -/
theorem pmfExpectation_pos_of_exists {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hexists : ∃ x, p x ≠ 0 ∧ 0 < f x) :
    0 < pmfExpectation p f := by
  classical
  rcases hexists with ⟨x, hxmass, hx⟩
  unfold pmfExpectation
  apply Finset.sum_pos'
  · intro y _
    exact mul_nonneg ENNReal.toReal_nonneg (hf y)
  · refine ⟨x, Finset.mem_univ x, ?_⟩
    exact mul_pos (ENNReal.toReal_pos hxmass (p.apply_ne_top x)) hx

/-- The scaled finite-PMF form of Markov's inequality. -/
theorem mul_pmfEventProbability_le_expectation {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (Y : Ω → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (a : ℝ) :
    a * pmfEventProbability p (fun x ↦ a ≤ Y x) ≤ pmfExpectation p Y := by
  classical
  rw [show a * pmfEventProbability p (fun x ↦ a ≤ Y x) =
      pmfExpectation p (fun x ↦ a * if a ≤ Y x then 1 else 0) by
    unfold pmfEventProbability
    rw [pmfExpectation_const_mul]]
  apply pmfExpectation_mono
  intro x
  by_cases hx : a ≤ Y x
  · simp [hx]
  · simp [hx, hY x]

/-- Markov's inequality in quotient form for a positive threshold. -/
theorem pmfEventProbability_le_expectation_div {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (Y : Ω → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (a : ℝ) (ha : 0 < a) :
    pmfEventProbability p (fun x ↦ a ≤ Y x) ≤ pmfExpectation p Y / a := by
  exact (le_div_iff₀ ha).2 (by
    simpa [mul_comm] using
      mul_pmfEventProbability_le_expectation p Y hY a)

/-- Finite-PMF Paley--Zygmund inequality, with the strict event used in Proposition 9.4. -/
theorem pmfPaleyZygmund {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (Y : Ω → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    (1 - θ) ^ 2 * pmfExpectation p Y ^ 2 ≤
      pmfEventProbability p (fun x ↦ θ * pmfExpectation p Y < Y x) *
        pmfExpectation p (fun x ↦ Y x ^ 2) := by
  classical
  let m := pmfExpectation p Y
  let indicator : Ω → ℝ := fun x ↦
    if θ * m < Y x then 1 else 0
  let r := pmfExpectation p fun x ↦ Y x * indicator x
  have hm : 0 ≤ m := pmfExpectation_nonneg p hY
  have hpoint (x : Ω) : Y x ≤ θ * m + Y x * indicator x := by
    by_cases hx : θ * m < Y x
    · simp only [indicator, hx, if_true, mul_one]
      exact le_add_of_nonneg_left (mul_nonneg hθ₀ hm)
    · simp only [indicator, hx, if_false, mul_zero, add_zero]
      exact le_of_not_gt hx
  have havg : m ≤ θ * m + r := by
    change pmfExpectation p Y ≤ θ * m +
      pmfExpectation p (fun x ↦ Y x * indicator x)
    calc
      pmfExpectation p Y ≤
          pmfExpectation p (fun x ↦ θ * m + Y x * indicator x) :=
        pmfExpectation_mono p hpoint
      _ = θ * m + pmfExpectation p (fun x ↦ Y x * indicator x) := by
        rw [pmfExpectation_add, pmfExpectation_const]
  have hlower : (1 - θ) * m ≤ r := by
    dsimp only [r]
    linarith
  have hlowerNonneg : 0 ≤ (1 - θ) * m :=
    mul_nonneg (sub_nonneg.mpr hθ₁.le) hm
  have hrNonneg : 0 ≤ r := by
    dsimp only [r, indicator]
    apply pmfExpectation_nonneg
    intro x
    split_ifs <;> simp [hY x]
  have hsqLower : ((1 - θ) * m) ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ hlowerNonneg hrNonneg).2 hlower
  have hcs := pmfExpectation_mul_sq_le_sq_mul_sq p Y indicator
  have hindicator :
      pmfExpectation p (fun x ↦ indicator x ^ 2) =
        pmfEventProbability p (fun x ↦ θ * m < Y x) := by
    unfold pmfEventProbability indicator
    apply congrArg (pmfExpectation p)
    funext x
    split_ifs <;> norm_num
  change r ^ 2 ≤ _ at hcs
  rw [hindicator] at hcs
  change (1 - θ) ^ 2 * m ^ 2 ≤ _
  calc
    (1 - θ) ^ 2 * m ^ 2 = ((1 - θ) * m) ^ 2 := by ring
    _ ≤ r ^ 2 := hsqLower
    _ ≤ pmfExpectation p (fun x ↦ Y x ^ 2) *
        pmfEventProbability p (fun x ↦ θ * m < Y x) := hcs
    _ = pmfEventProbability p (fun x ↦ θ * m < Y x) *
        pmfExpectation p (fun x ↦ Y x ^ 2) := by ring

/-! ## Reasonable random variables -/

/-- O'Donnell, Definition 9.1: a finite real random variable is `B`-reasonable when
`B ≥ 1` and its fourth moment is at most `B` times the square of its second moment. -/
def IsReasonable {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (B : ℝ) (X : Ω → ℝ) : Prop :=
  1 ≤ B ∧
    pmfExpectation p (fun x ↦ X x ^ 4) ≤
      B * pmfExpectation p (fun x ↦ X x ^ 2) ^ 2

/-- Scaling by a nonzero constant preserves reasonableness. -/
theorem isReasonable_const_mul_iff {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (B c : ℝ) (hc : c ≠ 0) (X : Ω → ℝ) :
    IsReasonable p B (fun x ↦ c * X x) ↔ IsReasonable p B X := by
  constructor
  · rintro ⟨hB, hmoment⟩
    refine ⟨hB, ?_⟩
    simp_rw [mul_pow] at hmoment
    rw [pmfExpectation_const_mul, pmfExpectation_const_mul] at hmoment
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hc4 : 0 < c ^ 4 := by nlinarith [sq_nonneg (c ^ 2)]
    nlinarith [hmoment]
  · rintro ⟨hB, hmoment⟩
    refine ⟨hB, ?_⟩
    simp_rw [mul_pow]
    rw [pmfExpectation_const_mul, pmfExpectation_const_mul]
    have hc4 : 0 ≤ c ^ 4 := by positivity
    nlinarith

/-- O'Donnell, Example 9.2: a uniformly random sign is `1`-reasonable. -/
theorem uniformSign_isReasonable :
    IsReasonable (uniformPMF Sign) 1 signValue := by
  constructor
  · norm_num
  · rw [pmfExpectation_uniformPMF_eq_expect,
      pmfExpectation_uniformPMF_eq_expect]
    simp only [Fintype.expect_eq_sum_div_card]
    norm_num [signValue]

/-- The negative-one-or-zero realization used to witness failure of translation invariance. -/
def bernoulliNegOneOrZero (b : Bool) : ℝ := if b then 0 else -1

private theorem pmfExpectation_finiteBernoulli_zeroOne_pow
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) (hm : 0 < m) :
    pmfExpectation (pBiasedBitPMF q hq)
      (fun b ↦ zeroOneValue b ^ m) = q := by
  have hpoint : (fun b ↦ zeroOneValue b ^ m) = zeroOneValue := by
    funext b
    cases b <;> simp [zeroOneValue, hm.ne']
  rw [hpoint, pmfExpectation_pBiasedBitPMF_zeroOneValue]

private theorem pmfExpectation_finiteBernoulli_negOneOrZero_even
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    pmfExpectation (pBiasedBitPMF q hq)
      (fun b ↦ bernoulliNegOneOrZero b ^ (2 * m + 2)) = 1 - q := by
  have hpoint : (fun b ↦ bernoulliNegOneOrZero b ^ (2 * m + 2)) =
      fun b ↦ 1 - zeroOneValue b := by
    funext b
    cases b
    · simp only [bernoulliNegOneOrZero, zeroOneValue, Bool.false_eq_true,
        if_false, sub_zero]
      rw [show (-1 : ℝ) ^ (2 * m + 2) = 1 by
        rw [pow_add, pow_mul]
        norm_num]
    · simp [bernoulliNegOneOrZero, zeroOneValue]
  rw [hpoint, pmfExpectation_sub, pmfExpectation_const_one]
  have hone := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 1 (by omega)
  simpa using hone

/-- O'Donnell, Example 9.2: the Bernoulli variable of success probability `2⁻ⁿ` is
`2ⁿ`-reasonable. -/
theorem sparseBernoulli_isReasonable (n : ℕ) :
    let q := 1 / (2 : ℝ) ^ n
    let hq : q ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
          (one_le_pow₀ (by norm_num))
    IsReasonable (pBiasedBitPMF q hq) ((2 : ℝ) ^ n) zeroOneValue := by
  dsimp
  let q := 1 / (2 : ℝ) ^ n
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
        (one_le_pow₀ (by norm_num))
  have hsecond := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 2 (by omega)
  have hfourth := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 4 (by omega)
  constructor
  · exact one_le_pow₀ (by norm_num)
  · rw [hsecond, hfourth]
    have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    dsimp only [q]
    field_simp
    norm_num

/-- The same sparse Bernoulli example cannot be `B`-reasonable with `B < 2ⁿ`. -/
theorem sparseBernoulli_not_reasonable_of_lt (n : ℕ) {B : ℝ}
    (hB : B < (2 : ℝ) ^ n) :
    let q := 1 / (2 : ℝ) ^ n
    let hq : q ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
          (one_le_pow₀ (by norm_num))
    ¬ IsReasonable (pBiasedBitPMF q hq) B zeroOneValue := by
  dsimp
  let q := 1 / (2 : ℝ) ^ n
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
        (one_le_pow₀ (by norm_num))
  intro hreasonable
  have hsecond := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 2 (by omega)
  have hfourth := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 4 (by omega)
  have hmoment := hreasonable.2
  rw [hsecond, hfourth, pow_two] at hmoment
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hone : 1 ≤ B * q := by
    have hmul : 1 * q ≤ (B * q) * q := by simpa [mul_assoc] using hmoment
    exact le_of_mul_le_mul_right hmul hqpos
  have hpowpos : 0 < (2 : ℝ) ^ n := by positivity
  have hlt : B * q < 1 := by
    dsimp only [q]
    simpa [div_eq_mul_inv] using (div_lt_one hpowpos).2 hB
  exact (not_lt_of_ge hone) hlt

/-- O'Donnell, Exercise 9.1: reasonableness is not translation invariant, already on a
two-point finite probability space. -/
theorem exercise9_1 {b B : ℝ} (hb : 1 < b) (hbB : b < B) :
    ∃ (p : PMF Bool) (X : Bool → ℝ),
      IsReasonable p b X ∧
        ¬ IsReasonable p B (fun x ↦ 1 + X x) := by
  let q := (b - 1) / (2 * b * B)
  have hbpos : 0 < b := zero_lt_one.trans hb
  have hBpos : 0 < B := hbpos.trans hbB
  have hden : 0 < 2 * b * B := mul_pos (mul_pos (by norm_num) hbpos) hBpos
  have hqpos : 0 < q := div_pos (sub_pos.mpr hb) hden
  have hqLtInvB : q < 1 / B := by
    have hrewrite : (1 : ℝ) / B = (2 * b) / (2 * b * B) := by
      field_simp
    rw [hrewrite]
    exact div_lt_div_of_pos_right (by nlinarith) hden
  have hqLtTranslate : q < 1 - 1 / b := by
    have hrewrite : (1 : ℝ) - 1 / b =
        (2 * B * (b - 1)) / (2 * b * B) := by
      field_simp
    rw [hrewrite]
    exact div_lt_div_of_pos_right (by
      calc
        b - 1 = 1 * (b - 1) := by ring
        _ < (2 * B) * (b - 1) :=
          mul_lt_mul_of_pos_right (by nlinarith) (sub_pos.mpr hb)
        _ = 2 * B * (b - 1) := by ring) hden
  have hinvBLtOne : (1 : ℝ) / B < 1 := (div_lt_one hBpos).2 (hb.trans hbB)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hqpos.le, (hqLtInvB.trans hinvBLtOne).le⟩
  let p := pBiasedBitPMF q hq
  let X := bernoulliNegOneOrZero
  refine ⟨p, X, ?_, ?_⟩
  · constructor
    · exact hb.le
    · have hsecond := pmfExpectation_finiteBernoulli_negOneOrZero_even q hq 0
      have hfourth := pmfExpectation_finiteBernoulli_negOneOrZero_even q hq 1
      change pmfExpectation p (fun x ↦ X x ^ 4) ≤
        b * pmfExpectation p (fun x ↦ X x ^ 2) ^ 2
      rw [show pmfExpectation p (fun x ↦ X x ^ 2) = 1 - q by
          simpa [p, X] using hsecond,
        show pmfExpectation p (fun x ↦ X x ^ 4) = 1 - q by
          simpa [p, X] using hfourth]
      have hInv : 1 / b ≤ 1 - q := by linarith
      have hone : 1 ≤ b * (1 - q) := by
        have := (div_le_iff₀ hbpos).1 hInv
        simpa [mul_comm] using this
      calc
        1 - q = 1 * (1 - q) := by ring
        _ ≤ (b * (1 - q)) * (1 - q) :=
          mul_le_mul_of_nonneg_right hone (sub_nonneg.mpr hq.2)
        _ = b * (1 - q) ^ 2 := by ring
  · intro htranslated
    have htranslate : (fun x ↦ 1 + X x) = zeroOneValue := by
      funext x
      cases x <;> norm_num [X, bernoulliNegOneOrZero, zeroOneValue]
    have hsecond := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 2 (by omega)
    have hfourth := pmfExpectation_finiteBernoulli_zeroOne_pow q hq 4 (by omega)
    have hmoment := htranslated.2
    rw [htranslate] at hmoment
    change pmfExpectation p (fun x ↦ zeroOneValue x ^ 4) ≤
      B * pmfExpectation p (fun x ↦ zeroOneValue x ^ 2) ^ 2 at hmoment
    rw [show pmfExpectation p (fun x ↦ zeroOneValue x ^ 2) = q by
        simpa [p] using hsecond,
      show pmfExpectation p (fun x ↦ zeroOneValue x ^ 4) = q by
        simpa [p] using hfourth] at hmoment
    have hone : 1 ≤ B * q := by
      rw [pow_two] at hmoment
      have hmul : 1 * q ≤ (B * q) * q := by
        simpa [mul_assoc] using hmoment
      exact le_of_mul_le_mul_right hmul hqpos
    have hlt : B * q < 1 := by
      have := (lt_div_iff₀ hBpos).1 hqLtInvB
      simpa [mul_comm] using this
    exact (not_lt_of_ge hone) hlt

/-- Adding a constant preserves the sharp constant `3` for a centered, zero-third-moment,
`3`-reasonable finite random variable.  This is the affine step in Exercise 9.2. -/
theorem reasonable_three_add_const {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → ℝ) (c : ℝ)
    (hmean : pmfExpectation p X = 0)
    (hthird : pmfExpectation p (fun x ↦ X x ^ 3) = 0)
    (hX : IsReasonable p 3 X) :
    IsReasonable p 3 (fun x ↦ c + X x) := by
  let m₂ := pmfExpectation p fun x ↦ X x ^ 2
  let m₄ := pmfExpectation p fun x ↦ X x ^ 4
  have hm₂ : 0 ≤ m₂ := pmfExpectation_nonneg p fun x ↦ sq_nonneg (X x)
  have hsecond :
      pmfExpectation p (fun x ↦ (c + X x) ^ 2) = c ^ 2 + m₂ := by
    rw [show (fun x ↦ (c + X x) ^ 2) =
        fun x ↦ c ^ 2 + 2 * c * X x + X x ^ 2 by
      funext x
      ring]
    rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_const,
      pmfExpectation_const_mul, hmean]
    dsimp only [m₂]
    ring
  have hfourth :
      pmfExpectation p (fun x ↦ (c + X x) ^ 4) =
        c ^ 4 + 6 * c ^ 2 * m₂ + m₄ := by
    rw [show (fun x ↦ (c + X x) ^ 4) =
        fun x ↦ c ^ 4 + 4 * c ^ 3 * X x + 6 * c ^ 2 * X x ^ 2 +
          4 * c * X x ^ 3 + X x ^ 4 by
      funext x
      ring]
    rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_add,
      pmfExpectation_add, pmfExpectation_const,
      pmfExpectation_const_mul, pmfExpectation_const_mul,
      pmfExpectation_const_mul, hmean, hthird]
    dsimp only [m₂, m₄]
    ring
  refine ⟨by norm_num, ?_⟩
  rw [hsecond, hfourth]
  have hm₄ : m₄ ≤ 3 * m₂ ^ 2 := hX.2
  nlinarith [sq_nonneg (c ^ 2)]

private theorem expect_linearForm_mean_and_third_zero (n : ℕ) :
    (∀ a : Fin n → ℝ, (𝔼 x : {−1,1}^[n], linearForm a x) = 0) ∧
      ∀ a : Fin n → ℝ, (𝔼 x : {−1,1}^[n], linearForm a x ^ 3) = 0 := by
  induction n with
  | zero =>
      constructor <;> intro a <;> simp [linearForm]
  | succ n ih =>
      rcases ih with ⟨ihMean, ihThird⟩
      constructor
      · intro a
        let e : {−1,1}^[n] → ℝ := linearForm fun i ↦ a i.succ
        rw [expect_fin_cons]
        have hp (x : {−1,1}^[n]) : linearForm a (Fin.cons 1 x) = a 0 + e x := by
          rw [linearForm_fin_cons]
          simp [e]
        have hm (x : {−1,1}^[n]) : linearForm a (Fin.cons (-1) x) = -a 0 + e x := by
          rw [linearForm_fin_cons]
          simp [e]
        simp_rw [hp, hm]
        calc
          ((𝔼 x, (a 0 + e x)) + (𝔼 x, (-a 0 + e x))) / 2 =
              𝔼 x, e x := by
            rw [← Finset.expect_add_distrib, Finset.expect_div]
            apply Finset.expect_congr rfl
            intro x _
            ring
          _ = 0 := ihMean _
      · intro a
        let e : {−1,1}^[n] → ℝ := linearForm fun i ↦ a i.succ
        rw [expect_fin_cons]
        have hp (x : {−1,1}^[n]) : linearForm a (Fin.cons 1 x) = a 0 + e x := by
          rw [linearForm_fin_cons]
          simp [e]
        have hm (x : {−1,1}^[n]) : linearForm a (Fin.cons (-1) x) = -a 0 + e x := by
          rw [linearForm_fin_cons]
          simp [e]
        simp_rw [hp, hm]
        calc
          ((𝔼 x, (a 0 + e x) ^ 3) + 𝔼 x, (-a 0 + e x) ^ 3) / 2 =
              𝔼 x, (e x ^ 3 + 3 * a 0 ^ 2 * e x) := by
            rw [← Finset.expect_add_distrib, Finset.expect_div]
            apply Finset.expect_congr rfl
            intro x _
            ring
          _ = (𝔼 x, e x ^ 3) + 3 * a 0 ^ 2 * (𝔼 x, e x) := by
            rw [Finset.expect_add_distrib, ← Finset.mul_expect]
          _ = 0 := by
            rw [ihThird, ihMean]
            ring

/-- The sharp degree-one Bonami estimate for a Rademacher linear form. -/
theorem linearForm_threeReasonable (a : Fin n → ℝ) :
    IsReasonable (uniformPMF ({−1,1}^[n])) 3 (linearForm a) := by
  constructor
  · norm_num
  · rw [pmfExpectation_uniformPMF_eq_expect,
      pmfExpectation_uniformPMF_eq_expect,
      expect_linearForm_fourth, expect_linearForm_sq]
    have hsum : 0 ≤ ∑ i, a i ^ 4 := Finset.sum_nonneg fun i _ ↦ by positivity
    nlinarith

/-- O'Donnell, Exercise 9.2 for the displayed finite uniform-bit instance: every affine
degree-one polynomial of independent uniform signs is `3`-reasonable. -/
theorem exercise9_2_uniformBits (c : ℝ) (a : Fin n → ℝ) :
    IsReasonable (uniformPMF ({−1,1}^[n])) 3
      (fun x ↦ c + linearForm a x) := by
  apply reasonable_three_add_const
  · rw [pmfExpectation_uniformPMF_eq_expect]
    exact (expect_linearForm_mean_and_third_zero n).1 a
  · rw [pmfExpectation_uniformPMF_eq_expect]
    exact (expect_linearForm_mean_and_third_zero n).2 a
  · exact linearForm_threeReasonable a

/-- A finite random variable is nonzero under its law when it is nonzero at a positive-mass
atom.  This is the finite-PMF form of the book's `X \not\equiv 0`. -/
def NonzeroUnder {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : Prop :=
  ∃ x, p x ≠ 0 ∧ X x ≠ 0

/-- A nonzero-under-the-law random variable has positive second moment. -/
theorem secondMoment_pos_of_nonzeroUnder {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → ℝ) (hX : NonzeroUnder p X) :
    0 < pmfExpectation p (fun x ↦ X x ^ 2) := by
  apply pmfExpectation_pos_of_exists p (fun x ↦ X x ^ 2)
  · intro x
    exact sq_nonneg (X x)
  · rcases hX with ⟨x, hxmass, hx⟩
    exact ⟨x, hxmass, sq_pos_of_ne_zero hx⟩

/-- O'Donnell, Proposition 9.3: a reasonable random variable has a fourth-moment tail bound. -/
theorem reasonable_tail_le {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (B : ℝ) (X : Ω → ℝ)
    (hX : IsReasonable p B X) (hne : NonzeroUnder p X)
    (t : ℝ) (ht : 0 < t) :
    pmfEventProbability p
        (fun x ↦ t * Real.sqrt (pmfExpectation p (fun y ↦ X y ^ 2)) ≤ |X x|) ≤
      B / t ^ 4 := by
  let m₂ := pmfExpectation p fun x ↦ X x ^ 2
  have hm₂ : 0 < m₂ := secondMoment_pos_of_nonzeroUnder p X hne
  have hsqrt : Real.sqrt m₂ ^ 2 = m₂ := Real.sq_sqrt hm₂.le
  have hevent (x : Ω) :
      t * Real.sqrt m₂ ≤ |X x| ↔ t ^ 4 * m₂ ^ 2 ≤ X x ^ 4 := by
    constructor <;> intro h
    · have hsq := sq_le_sq₀ (mul_nonneg ht.le (Real.sqrt_nonneg _)) (abs_nonneg _) |>.2 h
      rw [mul_pow, hsqrt, sq_abs] at hsq
      have hsq2 := (sq_le_sq₀
        (mul_nonneg (sq_nonneg t) hm₂.le) (sq_nonneg (X x))).2 hsq
      rw [mul_pow] at hsq2
      simpa only [← pow_mul, Nat.reduceMul] using hsq2
    · have hnonneg : 0 ≤ X x ^ 2 := sq_nonneg _
      have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
      have hm2sq : 0 < m₂ ^ 2 := sq_pos_of_pos hm₂
      have hsq : t ^ 2 * m₂ ≤ X x ^ 2 := by
        by_contra hnot
        have hlt : X x ^ 2 < t ^ 2 * m₂ := lt_of_not_ge hnot
        have hsq4 := (sq_lt_sq₀ hnonneg
          (mul_nonneg (sq_nonneg t) hm₂.le)).2 hlt
        rw [mul_pow] at hsq4
        have : X x ^ 4 < t ^ 4 * m₂ ^ 2 := by
          simpa only [← pow_mul, Nat.reduceMul] using hsq4
        exact (not_lt_of_ge h) this
      apply (sq_le_sq₀ (mul_nonneg ht.le (Real.sqrt_nonneg _)) (abs_nonneg _)).1
      rw [mul_pow, hsqrt, sq_abs]
      exact hsq
  have hmarkov := mul_pmfEventProbability_le_expectation p
    (fun x ↦ X x ^ 4) (fun x ↦ by positivity)
    (t ^ 4 * m₂ ^ 2)
  rw [← pmfEventProbability_congr p hevent] at hmarkov
  have hmoment := hX.2
  change pmfExpectation p (fun x ↦ X x ^ 4) ≤ B * m₂ ^ 2 at hmoment
  have hm₂sq : 0 < m₂ ^ 2 := sq_pos_of_pos hm₂
  apply (le_div_iff₀ (pow_pos ht 4)).2
  have hscaled :
      t ^ 4 * pmfEventProbability p
          (fun x ↦ t * Real.sqrt m₂ ≤ |X x|) * m₂ ^ 2 ≤
        B * m₂ ^ 2 := by
    calc
      t ^ 4 * pmfEventProbability p
            (fun x ↦ t * Real.sqrt m₂ ≤ |X x|) * m₂ ^ 2 =
          (t ^ 4 * m₂ ^ 2) * pmfEventProbability p
            (fun x ↦ t * Real.sqrt m₂ ≤ |X x|) := by ring
      _ ≤ pmfExpectation p (fun x ↦ X x ^ 4) := hmarkov
      _ ≤ B * m₂ ^ 2 := hmoment
  have hcancel :
      pmfEventProbability p (fun x ↦ t * Real.sqrt m₂ ≤ |X x|) * t ^ 4 ≤ B :=
    le_of_mul_le_mul_right
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled) hm₂sq
  exact hcancel

/-- O'Donnell, Proposition 9.4: a reasonable random variable has strict-event
anticoncentration. -/
theorem reasonable_anticoncentration {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (B : ℝ) (X : Ω → ℝ)
    (hX : IsReasonable p B X) (hne : NonzeroUnder p X)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t ^ 2) ^ 2 / B ≤
      pmfEventProbability p
        (fun x ↦ t * Real.sqrt (pmfExpectation p (fun y ↦ X y ^ 2)) < |X x|) := by
  by_cases htone : t = 1
  · subst t
    simp only [one_pow, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div]
    exact pmfEventProbability_nonneg p _
  let m₂ := pmfExpectation p fun x ↦ X x ^ 2
  let probability := pmfEventProbability p fun x ↦ t * Real.sqrt m₂ < |X x|
  have hm₂ : 0 < m₂ := secondMoment_pos_of_nonzeroUnder p X hne
  have hsqrt : Real.sqrt m₂ ^ 2 = m₂ := Real.sq_sqrt hm₂.le
  have hevent (x : Ω) :
      t ^ 2 * m₂ < X x ^ 2 ↔ t * Real.sqrt m₂ < |X x| := by
    constructor <;> intro h
    · by_contra hnot
      have hle : |X x| ≤ t * Real.sqrt m₂ := le_of_not_gt hnot
      have hsq := sq_le_sq₀ (abs_nonneg _) (mul_nonneg ht.1 (Real.sqrt_nonneg _)) |>.2 hle
      rw [sq_abs, mul_pow, hsqrt] at hsq
      exact (not_le_of_gt h) hsq
    · have hsq := (sq_lt_sq₀ (mul_nonneg ht.1 (Real.sqrt_nonneg _)) (abs_nonneg _)).2 h
      rw [mul_pow, hsqrt, sq_abs] at hsq
      exact hsq
  have hpaley := pmfPaleyZygmund p (fun x ↦ X x ^ 2)
    (fun x ↦ sq_nonneg (X x)) (t ^ 2) (sq_nonneg t)
    (by
      have htlt : t < 1 := lt_of_le_of_ne ht.2 htone
      simpa using (sq_lt_sq₀ ht.1 zero_le_one).2 htlt)
  change (1 - t ^ 2) ^ 2 * m₂ ^ 2 ≤ _ at hpaley
  rw [pmfEventProbability_congr p hevent] at hpaley
  change (1 - t ^ 2) ^ 2 * m₂ ^ 2 ≤
    probability * pmfExpectation p (fun x ↦ (X x ^ 2) ^ 2) at hpaley
  have hmoment := hX.2
  change pmfExpectation p (fun x ↦ X x ^ 4) ≤ B * m₂ ^ 2 at hmoment
  have hfourth : pmfExpectation p (fun x ↦ (X x ^ 2) ^ 2) ≤ B * m₂ ^ 2 := by
    simpa only [← pow_mul, Nat.reduceMul] using hmoment
  have hprob : 0 ≤ probability := pmfEventProbability_nonneg p _
  have hcombined :
      (1 - t ^ 2) ^ 2 * m₂ ^ 2 ≤ probability * B * m₂ ^ 2 :=
    hpaley.trans (by
      calc
        probability * pmfExpectation p (fun x ↦ (X x ^ 2) ^ 2) ≤
            probability * (B * m₂ ^ 2) :=
          mul_le_mul_of_nonneg_left hfourth hprob
        _ = probability * B * m₂ ^ 2 := by ring)
  have hm₂sq : 0 < m₂ ^ 2 := sq_pos_of_pos hm₂
  have hmul :
      (1 - t ^ 2) ^ 2 * m₂ ^ 2 ≤ (probability * B) * m₂ ^ 2 := by
    simpa [mul_assoc] using hcombined
  have hcancel : (1 - t ^ 2) ^ 2 ≤ probability * B :=
    le_of_mul_le_mul_right hmul hm₂sq
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hX.1)).2 (by simpa [mul_comm] using hcancel)

/-! ## The minimum positive atom -/

/-- The finite support of a PMF, excluding ambient values of mass zero. -/
noncomputable def pmfPositiveSupport {Ω : Type*} [Fintype Ω] (p : PMF Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter fun x ↦ p x ≠ 0

/-- A probability mass function has a positive-mass atom. -/
theorem pmfPositiveSupport_nonempty {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    (pmfPositiveSupport p).Nonempty := by
  classical
  rcases p.support_nonempty with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  simp only [pmfPositiveSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx

/-- The smallest positive atom of a PMF on a finite ambient type. -/
noncomputable def minimumPositiveAtom {Ω : Type*} [Fintype Ω] (p : PMF Ω) : ℝ :=
  (pmfPositiveSupport p).inf' (pmfPositiveSupport_nonempty p)
    fun x ↦ (p x).toReal

/-- The minimum positive atom is bounded by every mass in the support. -/
theorem minimumPositiveAtom_le {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) {x : Ω} (hx : p x ≠ 0) :
    minimumPositiveAtom p ≤ (p x).toReal := by
  classical
  unfold minimumPositiveAtom
  apply Finset.inf'_le
  simp [pmfPositiveSupport, hx]

/-- On a finite space, the minimum positive atom is strictly positive. -/
theorem minimumPositiveAtom_pos {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    0 < minimumPositiveAtom p := by
  classical
  unfold minimumPositiveAtom
  apply (Finset.lt_inf'_iff _).2
  intro x hx
  have hmass : p x ≠ 0 := by
    simpa [pmfPositiveSupport] using hx
  exact ENNReal.toReal_pos hmass (p.apply_ne_top x)

/-- Every positive PMF atom has real mass at most one. -/
theorem pmf_apply_toReal_le_one {Ω : Type*}
    (p : PMF Ω) (x : Ω) :
    (p x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

/-- The minimum positive atom of a finite PMF is at most one. -/
theorem minimumPositiveAtom_le_one {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    minimumPositiveAtom p ≤ 1 := by
  classical
  rcases pmfPositiveSupport_nonempty p with ⟨x, hx⟩
  have hmass : p x ≠ 0 := by simpa [pmfPositiveSupport] using hx
  exact (minimumPositiveAtom_le p hmass).trans (pmf_apply_toReal_le_one p x)

/-- O'Donnell, Proposition 9.5: a finite discrete random variable is
`1 / minimumPositiveAtom`-reasonable. -/
theorem reasonable_of_minimumPositiveAtom {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (X : Ω → ℝ) :
    IsReasonable p (1 / minimumPositiveAtom p) X := by
  classical
  let minAtom := minimumPositiveAtom p
  let m₂ := pmfExpectation p fun x ↦ X x ^ 2
  have hminAtom : 0 < minAtom := minimumPositiveAtom_pos p
  have hminAtomOne : minAtom ≤ 1 := minimumPositiveAtom_le_one p
  refine ⟨(le_div_iff₀ hminAtom).2 (by simpa using hminAtomOne), ?_⟩
  have hm₂ : 0 ≤ m₂ := pmfExpectation_nonneg p fun x ↦ sq_nonneg (X x)
  have hterm (x : Ω) : (p x).toReal * X x ^ 2 ≤ m₂ := by
    dsimp only [m₂]
    unfold pmfExpectation
    exact Finset.single_le_sum
      (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg (X y)))
      (Finset.mem_univ x)
  have hpoint (x : Ω) (hx : p x ≠ 0) :
      X x ^ 2 ≤ m₂ / minAtom := by
    apply (le_div_iff₀ hminAtom).2
    calc
      X x ^ 2 * minAtom ≤ X x ^ 2 * (p x).toReal :=
        mul_le_mul_of_nonneg_left (minimumPositiveAtom_le p hx) (sq_nonneg (X x))
      _ = (p x).toReal * X x ^ 2 := by ring
      _ ≤ m₂ := hterm x
  change pmfExpectation p (fun x ↦ X x ^ 4) ≤
    (1 / minAtom) * m₂ ^ 2
  unfold pmfExpectation
  calc
    (∑ x, (p x).toReal * X x ^ 4) ≤
        ∑ x, (p x).toReal * ((m₂ / minAtom) * X x ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : p x = 0
      · simp [hx]
      · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        calc
          X x ^ 4 = X x ^ 2 * X x ^ 2 := by ring
          _ ≤ (m₂ / minAtom) * X x ^ 2 :=
            mul_le_mul_of_nonneg_right (hpoint x hx) (sq_nonneg (X x))
    _ = (1 / minAtom) * m₂ ^ 2 := by
      rw [show (∑ x, (p x).toReal * ((m₂ / minAtom) * X x ^ 2)) =
          (m₂ / minAtom) * ∑ x, (p x).toReal * X x ^ 2 by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring]
      change (m₂ / minAtom) * m₂ = (1 / minAtom) * m₂ ^ 2
      ring

/-! ## The Bonami fourth-moment estimate -/

private noncomputable def bonamiOddPart
    (f : {−1,1}^[n + 1] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ (firstCoordinateSlice f 1 x - firstCoordinateSlice f (-1) x) / 2

private noncomputable def bonamiEvenPart
    (f : {−1,1}^[n + 1] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ (firstCoordinateSlice f 1 x + firstCoordinateSlice f (-1) x) / 2

private theorem fourierCoeff_bonamiOddPart
    (f : {−1,1}^[n + 1] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (bonamiOddPart f) S =
      fourierCoeff f (insert 0 (tailFrequency S)) := by
  rw [fourierCoeff_insert_zero_tailFrequency]
  unfold bonamiOddPart fourierCoeff
  rw [show (fun x ↦
      ((firstCoordinateSlice f 1 x - firstCoordinateSlice f (-1) x) / 2) *
        monomial S x) =
      fun x ↦
        (firstCoordinateSlice f 1 x * monomial S x -
          firstCoordinateSlice f (-1) x * monomial S x) / 2 by
    funext x
    ring]
  rw [← Finset.expect_div, Finset.expect_sub_distrib]

private theorem fourierCoeff_bonamiEvenPart
    (f : {−1,1}^[n + 1] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (bonamiEvenPart f) S =
      fourierCoeff f (tailFrequency S) := by
  rw [fourierCoeff_tailFrequency]
  unfold bonamiEvenPart fourierCoeff
  rw [show (fun x ↦
      ((firstCoordinateSlice f 1 x + firstCoordinateSlice f (-1) x) / 2) *
        monomial S x) =
      fun x ↦
        (firstCoordinateSlice f 1 x * monomial S x +
          firstCoordinateSlice f (-1) x * monomial S x) / 2 by
    funext x
    ring]
  rw [← Finset.expect_div, Finset.expect_add_distrib]

private theorem bonami_slice_decomposition
    (f : {−1,1}^[n + 1] → ℝ) (b : Sign) (x : {−1,1}^[n]) :
    f (Fin.cons b x) =
      signValue b * bonamiOddPart f x + bonamiEvenPart f x := by
  rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [bonamiOddPart, bonamiEvenPart, firstCoordinateSlice] <;> ring

private theorem fourierDegree_bonamiEvenPart_le
    (f : {−1,1}^[n + 1] → ℝ) (k : ℕ)
    (hdegree : fourierDegree f ≤ k) :
    fourierDegree (bonamiEvenPart f) ≤ k := by
  rw [fourierDegree_le_iff]
  intro S hcard
  rw [fourierCoeff_bonamiEvenPart]
  apply (fourierDegree_le_iff f k).1 hdegree
  simpa [card_tailFrequency] using hcard

private theorem fourierDegree_bonamiOddPart_le
    (f : {−1,1}^[n + 1] → ℝ) (k : ℕ)
    (hdegree : fourierDegree f ≤ k + 1) :
    fourierDegree (bonamiOddPart f) ≤ k := by
  rw [fourierDegree_le_iff]
  intro S hcard
  rw [fourierCoeff_bonamiOddPart]
  apply (fourierDegree_le_iff f (k + 1)).1 hdegree
  rw [Finset.card_insert_of_notMem (zero_notMem_tailFrequency S), card_tailFrequency]
  omega

private theorem eq_const_of_fourierDegree_le_zero
    (f : {−1,1}^[n] → ℝ) (hdegree : fourierDegree f ≤ 0) :
    f = fun _ ↦ fourierCoeff f ∅ := by
  classical
  funext x
  rw [fourier_expansion f x]
  calc
    (∑ S, fourierCoeff f S * monomial S x) =
        fourierCoeff f ∅ * monomial ∅ x := by
      apply Finset.sum_eq_single ∅
      · intro S _ hS
        have hcard : 0 < S.card := Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hS)
        rw [(fourierDegree_le_iff f 0).1 hdegree S hcard]
        simp
      · simp
    _ = fourierCoeff f ∅ := by simp [monomial]

private theorem bonami_expect_sq_nonneg (f : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, f x ^ 2 :=
  Finset.expect_nonneg fun x _ ↦ sq_nonneg (f x)

private theorem bonami_expect_fourth_nonneg (f : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, f x ^ 4 :=
  Finset.expect_nonneg fun x _ ↦ by positivity

private theorem bonami_expect_sq_mul_sq_nonneg
    (d e : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, d x ^ 2 * e x ^ 2 :=
  Finset.expect_nonneg fun x _ ↦
    mul_nonneg (sq_nonneg (d x)) (sq_nonneg (e x))

private theorem bonamiFourthMoment (n : ℕ) :
    ∀ (k : ℕ) (f : {−1,1}^[n] → ℝ),
      fourierDegree f ≤ k →
      (𝔼 x, f x ^ 4) ≤ (9 : ℝ) ^ k * (𝔼 x, f x ^ 2) ^ 2 := by
  induction n with
  | zero =>
      intro k f _hdegree
      have hf : f = fun _ ↦ f default := by
        funext x
        exact congrArg f (Subsingleton.elim x default)
      rw [hf]
      simp only [Fintype.expect_const]
      have hpow : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg ((f default) ^ 2)]
  | succ n ih =>
      intro k f hdegree
      cases k with
      | zero =>
          have hf := eq_const_of_fourierDegree_le_zero f hdegree
          rw [hf]
          simp only [Fintype.expect_const, pow_zero, one_mul]
          rw [show (fourierCoeff f ∅ ^ 2) ^ 2 = fourierCoeff f ∅ ^ 4 by ring]
      | succ k =>
          let d := bonamiOddPart f
          let e := bonamiEvenPart f
          let D₂ := 𝔼 x, d x ^ 2
          let E₂ := 𝔼 x, e x ^ 2
          let D₄ := 𝔼 x, d x ^ 4
          let E₄ := 𝔼 x, e x ^ 4
          let C := 𝔼 x, d x ^ 2 * e x ^ 2
          have hdDegree : fourierDegree d ≤ k := by
            exact fourierDegree_bonamiOddPart_le f k hdegree
          have heDegree : fourierDegree e ≤ k + 1 := by
            exact fourierDegree_bonamiEvenPart_le f (k + 1) hdegree
          have hd : D₄ ≤ (9 : ℝ) ^ k * D₂ ^ 2 := ih k d hdDegree
          have he : E₄ ≤ (9 : ℝ) ^ (k + 1) * E₂ ^ 2 := ih (k + 1) e heDegree
          have hD₂ : 0 ≤ D₂ := bonami_expect_sq_nonneg d
          have hE₂ : 0 ≤ E₂ := bonami_expect_sq_nonneg e
          have hD₄ : 0 ≤ D₄ := bonami_expect_fourth_nonneg d
          have hE₄ : 0 ≤ E₄ := bonami_expect_fourth_nonneg e
          have hC : 0 ≤ C := bonami_expect_sq_mul_sq_nonneg d e
          have hCSq : C ^ 2 ≤ D₄ * E₄ := expect_sq_mul_sq_sq_le d e
          have hProduct :
              D₄ * E₄ ≤ (3 * (9 : ℝ) ^ k * D₂ * E₂) ^ 2 := by
            calc
              D₄ * E₄ ≤
                  ((9 : ℝ) ^ k * D₂ ^ 2) *
                    ((9 : ℝ) ^ (k + 1) * E₂ ^ 2) :=
                mul_le_mul hd he hE₄
                  (mul_nonneg (by positivity) (sq_nonneg D₂))
              _ = (3 * (9 : ℝ) ^ k * D₂ * E₂) ^ 2 := by
                rw [pow_succ]
                ring
          have hCross : C ≤ 3 * (9 : ℝ) ^ k * D₂ * E₂ :=
            (sq_le_sq₀ hC
              (mul_nonneg
                (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hD₂) hE₂)).1
              (hCSq.trans hProduct)
          have hdecomp : ∀ b x,
              f (Fin.cons b x) = signValue b * d x + e x := by
            intro b x
            simpa [d, e] using bonami_slice_decomposition f b x
          rw [expect_fourth_eq_expect_odd_even d e f hdecomp,
            expect_sq_eq_expect_odd_even d e f hdecomp]
          change D₄ + 6 * C + E₄ ≤ (9 : ℝ) ^ (k + 1) * (D₂ + E₂) ^ 2
          rw [pow_succ] at he ⊢
          nlinarith [sq_nonneg D₂, sq_nonneg E₂]

/-- The Bonami Lemma in fourth-moment form. -/
theorem bonamiLemma_fourthMoment {n k : ℕ} (f : {−1,1}^[n] → ℝ)
    (hdegree : fourierDegree f ≤ k) :
    (𝔼 x, f x ^ 4) ≤ (9 : ℝ) ^ k * (𝔼 x, f x ^ 2) ^ 2 :=
  bonamiFourthMoment n k f hdegree

/-! ## Low-degree anticoncentration -/

private theorem fourierDegree_sub_mean_le
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k) :
    fourierDegree (fun x ↦ f x - mean f) ≤ k := by
  rw [fourierDegree_le_iff]
  intro S hcard
  have hS : S ≠ ∅ := by
    exact Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le k) hcard))
  unfold fourierCoeff
  rw [show (fun x ↦ (f x - mean f) * monomial S x) =
      fun x ↦ f x * monomial S x - mean f * monomial S x by
    funext x
    ring]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, expect_monomial]
  simp only [hS, if_false, mul_zero, sub_zero]
  exact (fourierDegree_le_iff f k).1 hdegree S hcard

private theorem variance_pos_of_not_constant
    (f : {−1,1}^[n] → ℝ) (hf : ¬ ∃ c : ℝ, ∀ x, f x = c) :
    0 < variance f := by
  have hnonneg : 0 ≤ variance f := by
    unfold variance
    exact Finset.expect_nonneg fun x _ ↦ sq_nonneg (f x - mean f)
  apply lt_of_le_of_ne hnonneg
  intro hzero
  apply hf
  have hcentered : (fun x ↦ (f x - mean f) ^ 2) = 0 := by
    apply (Fintype.expect_eq_zero_iff_of_nonneg
      (fun x ↦ sq_nonneg (f x - mean f))).mp
    simpa [variance] using hzero.symm
  refine ⟨mean f, ?_⟩
  intro x
  have hx := congrFun hcentered x
  simpa only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] using hx

/-- O'Donnell, Theorem 9.7: a nonconstant degree-`k` function differs from its mean by more
than half a standard deviation with probability at least `(9/16) / 9^k`.  This is the book's
`(1/16) * 9^(1-k)` constant, written without a negative natural exponent. -/
theorem lowDegree_anticoncentration
    (f : {−1,1}^[n] → ℝ) (k : ℕ)
    (hdegree : fourierDegree f ≤ k)
    (hf : ¬ ∃ c : ℝ, ∀ x, f x = c) :
    (9 / 16 : ℝ) / (9 : ℝ) ^ k ≤
      uniformProbability
        (fun x ↦ (1 / 2 : ℝ) * Real.sqrt (variance f) < |f x - mean f|) := by
  classical
  let g : {−1,1}^[n] → ℝ := fun x ↦ f x - mean f
  have hvar : 0 < variance f := variance_pos_of_not_constant f hf
  have hgDegree : fourierDegree g ≤ k := by
    exact fourierDegree_sub_mean_le f k hdegree
  have hbonami := bonamiLemma_fourthMoment g hgDegree
  have hreasonable : IsReasonable (uniformPMF ({−1,1}^[n])) ((9 : ℝ) ^ k) g := by
    constructor
    · exact one_le_pow₀ (by norm_num)
    · rw [pmfExpectation_uniformPMF_eq_expect,
        pmfExpectation_uniformPMF_eq_expect]
      exact hbonami
  have hgNonzero : ∃ x, g x ≠ 0 := by
    by_contra h
    push Not at h
    have hzero : g = 0 := by
      funext x
      exact h x
    have : variance f = 0 := by
      change (𝔼 x, g x ^ 2) = 0
      rw [hzero]
      simp
    exact (ne_of_gt hvar) this
  have hnonzero : NonzeroUnder (uniformPMF ({−1,1}^[n])) g := by
    rcases hgNonzero with ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    simp [uniformPMF, PMF.uniformOfFintype_apply]
  have hanti := reasonable_anticoncentration
    (uniformPMF ({−1,1}^[n])) ((9 : ℝ) ^ k) g
    hreasonable hnonzero (1 / 2 : ℝ) (by norm_num)
  rw [pmfEventProbability_uniformPMF_eq_uniformProbability] at hanti
  have hm₂ :
      pmfExpectation (uniformPMF ({−1,1}^[n])) (fun y ↦ g y ^ 2) = variance f := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    rfl
  rw [hm₂] at hanti
  norm_num at hanti
  simpa [g] using hanti

end FABL
