/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.MatchingMomentCombinatorics

/-!
# Sharpness of the even-moment hypotheses

Book item: Exercise 9.36(c).

The sharpness statement is coefficientwise and hierarchical: after the preceding even moments
attain their sharp coefficients, hypercontractivity forces the next even-moment bound.  Thus any
strict relaxation of that next bound produces an explicit affine test `(a,b)=(1,t)` that violates
the sharp inequality for all sufficiently small positive `t`.  The `j=1` condition is exactly the
separately imposed variance normalization and is therefore redundant rather than relaxable.
-/

open Filter Finset
open scoped Asymptotics BigOperators Topology

namespace FABL

/-- The sharp noise parameter in Exercise 9.36. -/
noncomputable def sharpEvenMomentNoise (r : ℕ) : ℝ :=
  1 / Real.sqrt ((2 * r : ℝ) - 1)

/-- The `j`th sharp even-moment coefficient from Exercise 9.36(b). -/
noncomputable def sharpEvenMomentBound (r j : ℕ) : ℝ :=
  (2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ) /
    ((2 * r).choose (2 * j) : ℝ)

theorem sharpEvenMomentNoise_nonneg (r : ℕ) :
    0 ≤ sharpEvenMomentNoise r := by
  unfold sharpEvenMomentNoise
  positivity

theorem sharpEvenMomentNoise_sq
    (r : ℕ) (hr : 0 < r) :
    sharpEvenMomentNoise r ^ 2 = 1 / (2 * r - 1 : ℝ) := by
  have hD : 0 < (2 * r : ℝ) - 1 := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  unfold sharpEvenMomentNoise
  rw [div_pow, one_pow, Real.sq_sqrt hD.le]

theorem sharpEvenMomentBound_one
    (r : ℕ) (hr : 0 < r) :
    sharpEvenMomentBound r 1 = 1 := by
  unfold sharpEvenMomentBound
  have hchoose : ((2 * r).choose 2 : ℝ) =
      (r : ℝ) * (2 * r - 1 : ℝ) := by
    have hNat : (2 * r).choose 2 = r * (2 * r - 1) := by
      rw [Nat.choose_two_right]
      rw [show (2 * r) * (2 * r - 1) =
          2 * (r * (2 * r - 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    calc
      ((2 * r).choose 2 : ℝ) = ((r * (2 * r - 1) : ℕ) : ℝ) := by
        exact_mod_cast hNat
      _ = (r : ℝ) * (2 * r - 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * r)]
        norm_num
  rw [hchoose]
  norm_num
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hD : (0 : ℝ) < 2 * r - 1 := by linarith
  field_simp [hrR.ne', hD.ne']

/-- The first even-moment condition is exactly the variance normalization. -/
theorem first_evenMoment_condition_redundant
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1) :
    pmfExpectation law (fun x ↦ X x ^ (2 * 1)) =
      sharpEvenMomentBound r 1 := by
  simpa [sharpEvenMomentBound_one r hr] using hsecond

/-- Consequently the `j=1` bound cannot be strictly relaxed while the variance
normalization from Exercise 9.36 is retained.  The independently sharp conditions
start at `j=2`. -/
theorem not_first_evenMoment_gt_sharp
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1) :
    ¬sharpEvenMomentBound r 1 <
      pmfExpectation law (fun x ↦ X x ^ (2 * 1)) := by
  rw [first_evenMoment_condition_redundant law X r hr hsecond]
  exact lt_irrefl _

theorem sharp_even_coefficient_mul_bound
    (r l : ℕ) (hr : 0 < r) (hl : l ≤ r) :
    ((2 * r).choose (2 * l) : ℝ) * sharpEvenMomentNoise r ^ (2 * l) *
        sharpEvenMomentBound r l =
      (r.choose l : ℝ) := by
  have hchoose : 0 < (2 * r).choose (2 * l) := Nat.choose_pos (by omega)
  have hD : (0 : ℝ) < 2 * r - 1 := by
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  rw [show sharpEvenMomentNoise r ^ (2 * l) =
      (sharpEvenMomentNoise r ^ 2) ^ l by rw [pow_mul],
    sharpEvenMomentNoise_sq r hr]
  unfold sharpEvenMomentBound
  rw [div_pow]
  field_simp [show ((2 * r).choose (2 * l) : ℝ) ≠ 0 by positivity,
    hD.ne']
  ring

/-- The coefficient gap between the affine `2r`-moment and the sharp comparison polynomial. -/
noncomputable def evenMomentCoefficientGap
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r l : ℕ) : ℝ :=
  ((2 * r).choose (2 * l) : ℝ) * sharpEvenMomentNoise r ^ (2 * l) *
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) -
    (r.choose l : ℝ)

theorem evenMomentCoefficientGap_eq_zero_of_sharp
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r l : ℕ) (hr : 0 < r) (hl : l ≤ r)
    (hmoment : pmfExpectation law (fun x ↦ X x ^ (2 * l)) =
      sharpEvenMomentBound r l) :
    evenMomentCoefficientGap law X r l = 0 := by
  unfold evenMomentCoefficientGap
  rw [hmoment, sharp_even_coefficient_mul_bound r l hr hl]
  ring

theorem evenMomentCoefficientGap_le_zero_iff
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r l : ℕ) (hr : 0 < r) (hl : l ≤ r) :
    evenMomentCoefficientGap law X r l ≤ 0 ↔
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) ≤
        sharpEvenMomentBound r l := by
  have hcoef : 0 < ((2 * r).choose (2 * l) : ℝ) *
      sharpEvenMomentNoise r ^ (2 * l) := by
    apply mul_pos (by exact_mod_cast Nat.choose_pos (by omega : 2 * l ≤ 2 * r))
    exact pow_pos (by
      unfold sharpEvenMomentNoise
      have hD : 0 < (2 * r : ℝ) - 1 := by
        have hrOne : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      exact div_pos (by norm_num) (Real.sqrt_pos.2 hD)) _
  have hsharp := sharp_even_coefficient_mul_bound r l hr hl
  unfold evenMomentCoefficientGap
  rw [← hsharp]
  constructor <;> intro h
  · nlinarith
  · nlinarith

theorem affine_evenMoment_le_of_hypercontractive
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hhyper : IsPmfTwoEvenHypercontractive law r ρ X)
    (t : ℝ) :
    pmfExpectation law (fun x ↦ (1 + ρ * t * X x) ^ (2 * r)) ≤
      (1 + t ^ 2) ^ r := by
  have hmean : pmfExpectation law X = 0 := by
    simpa using hodd 1 (by norm_num) hr
  have hnorm := hhyper 1 t
  have hpow := pow_le_pow_left₀
    (pmfLpNorm_nonneg law (2 * r : ℝ) _) hnorm (2 * r)
  rw [pmfLpNorm_even_pow_eq_pmfExpectation_even law r hr,
    pmfLpNorm_two_affine_centered law X hmean hsecond] at hpow
  have hbase : 0 ≤ 1 + t ^ 2 := by positivity
  norm_num only [one_pow] at hpow
  rw [show Real.sqrt (1 + t ^ 2) ^ (2 * r) =
      (1 + t ^ 2) ^ r by rw [pow_mul, Real.sq_sqrt hbase]] at hpow
  simpa [mul_assoc] using hpow

theorem sum_evenMomentCoefficientGap_mul_pow_le_zero
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hhyper : IsPmfTwoEvenHypercontractive law r ρ X)
    (t : ℝ) :
    (∑ l ∈ Finset.range (r + 1),
      (((2 * r).choose (2 * l) : ℝ) * ρ ^ (2 * l) *
          pmfExpectation law (fun x ↦ X x ^ (2 * l)) -
        (r.choose l : ℝ)) * t ^ (2 * l)) ≤ 0 := by
  have hmain := affine_evenMoment_le_of_hypercontractive
    law X r hr ρ hsecond hodd hhyper t
  rw [pmfExpectation_affine_evenMoment_of_oddMoments law X r hodd] at hmain
  have hrhs : (1 + t ^ 2) ^ r =
      ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * t ^ (2 * l) := by
    rw [show 1 + t ^ 2 = t ^ 2 + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro l _
    simp only [one_pow, mul_one]
    rw [← pow_mul]
    ring
  rw [hrhs] at hmain
  calc
    (∑ l ∈ Finset.range (r + 1),
      (((2 * r).choose (2 * l) : ℝ) * ρ ^ (2 * l) *
          pmfExpectation law (fun x ↦ X x ^ (2 * l)) -
        (r.choose l : ℝ)) * t ^ (2 * l)) =
        (∑ l ∈ Finset.range (r + 1),
          ((2 * r).choose (2 * l) : ℝ) * (ρ * t) ^ (2 * l) *
            pmfExpectation law (fun x ↦ X x ^ (2 * l))) -
        (∑ l ∈ Finset.range (r + 1),
          (r.choose l : ℝ) * t ^ (2 * l)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_pow]
      ring
    _ ≤ 0 := sub_nonpos.mpr hmain

theorem affine_evenMoment_sub_eq_coefficientGap_sum
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (t : ℝ) :
    pmfExpectation law
          (fun x ↦ (1 + sharpEvenMomentNoise r * t * X x) ^ (2 * r)) -
        (1 + t ^ 2) ^ r =
      ∑ l ∈ Finset.range (r + 1),
        evenMomentCoefficientGap law X r l * t ^ (2 * l) := by
  rw [pmfExpectation_affine_evenMoment_of_oddMoments law X r hodd]
  have hrhs : (1 + t ^ 2) ^ r =
      ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * t ^ (2 * l) := by
    rw [show 1 + t ^ 2 = t ^ 2 + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro l _
    simp only [one_pow, mul_one]
    rw [← pow_mul]
    ring
  rw [hrhs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_pow]
  unfold evenMomentCoefficientGap
  ring

/-- The higher-order remainder after the `j`th coefficient is divided by `t ^ (2 * j)`.
It is written over the whole finite range so its convergence is a direct finite sum. -/
noncomputable def higherEvenMomentCoefficientTail
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (t : ℝ) : ℝ :=
  ∑ l ∈ Finset.range (r + 1), if j < l then
    -evenMomentCoefficientGap law X r l * t ^ (2 * l - 2 * j) else 0

theorem higherEvenMomentCoefficientTail_tendsto_zero
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) :
    Tendsto (fun n : ℕ ↦ higherEvenMomentCoefficientTail law X r j
      (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
  unfold higherEvenMomentCoefficientTail
  have hsum := tendsto_finsetSum (Finset.range (r + 1))
    (f := fun l (n : ℕ) ↦ if j < l then
      -evenMomentCoefficientGap law X r l *
        (1 / ((n : ℝ) + 1)) ^ (2 * l - 2 * j) else 0)
    (a := fun _ ↦ 0) (by
      intro l hl
      split_ifs with hjl
      · have hexp : 0 < 2 * l - 2 * j := by omega
        have hpow := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow
          (2 * l - 2 * j)
        have hmul := (tendsto_const_nhds.mul hpow :
          Tendsto (fun n : ℕ ↦
            -evenMomentCoefficientGap law X r l *
              (1 / ((n : ℝ) + 1)) ^ (2 * l - 2 * j)) atTop
            (nhds (-evenMomentCoefficientGap law X r l * 0 ^ (2 * l - 2 * j))))
        simpa [zero_pow hexp.ne'] using hmul
      · exact tendsto_const_nhds)
  simpa using hsum

theorem coefficientGap_mul_pow_add_higher
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (hj : j ≤ r)
    (hzero : ∀ l : ℕ, l < j → evenMomentCoefficientGap law X r l = 0)
    (t : ℝ) :
    (∑ l ∈ Finset.range (r + 1),
        evenMomentCoefficientGap law X r l * t ^ (2 * l)) =
      evenMomentCoefficientGap law X r j * t ^ (2 * j) +
        ∑ l ∈ (Finset.range (r + 1)).filter (j < ·),
          evenMomentCoefficientGap law X r l * t ^ (2 * l) := by
  let s := Finset.range (r + 1)
  let f := fun l : ℕ ↦ evenMomentCoefficientGap law X r l * t ^ (2 * l)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun l ↦ j < l) f
  have hlow : ∑ l ∈ s.filter (fun l ↦ ¬j < l), f l = f j := by
    apply Finset.sum_eq_single j
    · intro l hl hne
      have hle : l ≤ j := Nat.le_of_not_gt (Finset.mem_filter.mp hl).2
      have hlt : l < j := lt_of_le_of_ne hle hne
      simp [f, hzero l hlt]
    · intro hjnot
      exact False.elim (hjnot (by simp [s, hj]))
  calc
    (∑ l ∈ Finset.range (r + 1),
        evenMomentCoefficientGap law X r l * t ^ (2 * l)) =
        (∑ l ∈ s.filter (fun l ↦ j < l), f l) +
          ∑ l ∈ s.filter (fun l ↦ ¬j < l), f l := hsplit.symm
    _ = (∑ l ∈ s.filter (fun l ↦ j < l), f l) + f j := by rw [hlow]
    _ = f j + ∑ l ∈ s.filter (fun l ↦ j < l), f l := add_comm _ _
    _ = evenMomentCoefficientGap law X r j * t ^ (2 * j) +
        ∑ l ∈ (Finset.range (r + 1)).filter (j < ·),
          evenMomentCoefficientGap law X r l * t ^ (2 * l) := rfl

theorem higher_sum_eq_neg_pow_mul_tail
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (t : ℝ) :
    (∑ l ∈ (Finset.range (r + 1)).filter (j < ·),
        evenMomentCoefficientGap law X r l * t ^ (2 * l)) =
      -(t ^ (2 * j) * higherEvenMomentCoefficientTail law X r j t) := by
  unfold higherEvenMomentCoefficientTail
  rw [Finset.mul_sum]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs with hjl
  · have hexp : 2 * j + (2 * l - 2 * j) = 2 * l := by omega
    rw [show -(t ^ (2 * j) *
        (-evenMomentCoefficientGap law X r l * t ^ (2 * l - 2 * j))) =
        evenMomentCoefficientGap law X r l *
          (t ^ (2 * j) * t ^ (2 * l - 2 * j)) by ring,
      ← pow_add, hexp]
  · simp

/-- Exercise 9.36(c), coefficientwise necessity.  Once the preceding even coefficients
are sharp, the sharp `(2,2r)` inequality forces the `j`th moment condition.  This is the
finite-PMF form of taking the affine parameter to zero and reading the first coefficient
that has not already vanished. -/
theorem evenMoment_le_sharp_of_hypercontractive
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (hr : 0 < r) (_hjone : 1 ≤ j) (hjr : j ≤ r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hpreceding : ∀ l : ℕ, 1 ≤ l → l < j →
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) =
        sharpEvenMomentBound r l)
    (hhyper : IsPmfTwoEvenHypercontractive law r
      (sharpEvenMomentNoise r) X) :
    pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
      sharpEvenMomentBound r j := by
  have hzero : ∀ l : ℕ, l < j → evenMomentCoefficientGap law X r l = 0 := by
    intro l hlj
    by_cases hlzero : l = 0
    · subst l
      simp [evenMomentCoefficientGap, pmfExpectation_const]
    · exact evenMomentCoefficientGap_eq_zero_of_sharp law X r l hr
        (by omega) (hpreceding l (Nat.one_le_iff_ne_zero.mpr hlzero) hlj)
  have hgapSequence : ∀ n : ℕ, evenMomentCoefficientGap law X r j ≤
      higherEvenMomentCoefficientTail law X r j (1 / ((n : ℝ) + 1)) := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht : 0 < t := by
      dsimp [t]
      positivity
    have hpoly : (∑ l ∈ Finset.range (r + 1),
        evenMomentCoefficientGap law X r l * t ^ (2 * l)) ≤ 0 := by
      simpa [evenMomentCoefficientGap] using
        sum_evenMomentCoefficientGap_mul_pow_le_zero law X r hr
          (sharpEvenMomentNoise r) hsecond hodd hhyper t
    rw [coefficientGap_mul_pow_add_higher law X r j hjr hzero t,
      higher_sum_eq_neg_pow_mul_tail law X r j t] at hpoly
    have htpow : 0 < t ^ (2 * j) := pow_pos ht _
    apply le_of_mul_le_mul_left (a := t ^ (2 * j)) _ htpow
    rw [mul_comm (t ^ (2 * j))]
    linarith
  have hgap : evenMomentCoefficientGap law X r j ≤ 0 :=
    ge_of_tendsto'
      (higherEvenMomentCoefficientTail_tendsto_zero law X r j) hgapSequence
  exact (evenMomentCoefficientGap_le_zero_iff law X r j hr hjr).mp hgap

/-- Exercise 9.36(c), strict form: a strict increase of the first not-yet-fixed even
moment destroys hypercontractivity at the sharp noise parameter. -/
theorem not_isPmfTwoEvenHypercontractive_of_evenMoment_gt_sharp
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (hr : 0 < r) (hjone : 1 ≤ j) (hjr : j ≤ r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hpreceding : ∀ l : ℕ, 1 ≤ l → l < j →
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) =
        sharpEvenMomentBound r l)
    (hstrict : sharpEvenMomentBound r j <
      pmfExpectation law (fun x ↦ X x ^ (2 * j))) :
    ¬IsPmfTwoEvenHypercontractive law r (sharpEvenMomentNoise r) X := by
  intro hhyper
  exact (not_le_of_gt hstrict)
    (evenMoment_le_sharp_of_hypercontractive law X r j hr hjone hjr
      hsecond hodd hpreceding hhyper)

/-- The coefficient proof supplies the promised explicit kind of affine witness: `(a,b)=(1,t)`
for some positive `t`. -/
theorem exists_positive_affine_test_of_evenMoment_gt_sharp
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (hr : 0 < r) (_hjone : 1 ≤ j) (hjr : j ≤ r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hpreceding : ∀ l : ℕ, 1 ≤ l → l < j →
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) =
        sharpEvenMomentBound r l)
    (hstrict : sharpEvenMomentBound r j <
      pmfExpectation law (fun x ↦ X x ^ (2 * j))) :
    ∃ t : ℝ, 0 < t ∧
      pmfLpNorm law (2 * r : ℝ)
          (fun x ↦ 1 + sharpEvenMomentNoise r * t * X x) >
        pmfLpNorm law 2 (fun x ↦ 1 + t * X x) := by
  have hzero : ∀ l : ℕ, l < j → evenMomentCoefficientGap law X r l = 0 := by
    intro l hlj
    by_cases hlzero : l = 0
    · subst l
      simp [evenMomentCoefficientGap, pmfExpectation_const]
    · exact evenMomentCoefficientGap_eq_zero_of_sharp law X r l hr
        (by omega) (hpreceding l (Nat.one_le_iff_ne_zero.mpr hlzero) hlj)
  have hgapPos : 0 < evenMomentCoefficientGap law X r j := by
    rw [lt_iff_not_ge]
    intro hgap
    exact (not_le_of_gt hstrict)
      ((evenMomentCoefficientGap_le_zero_iff law X r j hr hjr).mp hgap)
  obtain ⟨n, hn⟩ :=
    (higherEvenMomentCoefficientTail_tendsto_zero law X r j).eventually_lt_const
      hgapPos |>.exists
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hsumPos : 0 < ∑ l ∈ Finset.range (r + 1),
      evenMomentCoefficientGap law X r l * t ^ (2 * l) := by
    rw [coefficientGap_mul_pow_add_higher law X r j hjr hzero t,
      higher_sum_eq_neg_pow_mul_tail law X r j t]
    have htpow : 0 < t ^ (2 * j) := pow_pos ht _
    have htail : higherEvenMomentCoefficientTail law X r j t <
        evenMomentCoefficientGap law X r j := by
      simpa [t] using hn
    nlinarith
  have hmoment : (1 + t ^ 2) ^ r <
      pmfExpectation law
        (fun x ↦ (1 + sharpEvenMomentNoise r * t * X x) ^ (2 * r)) := by
    have hexpand := affine_evenMoment_sub_eq_coefficientGap_sum law X r hodd t
    linarith
  refine ⟨t, ht, ?_⟩
  have hmean : pmfExpectation law X = 0 := by
    simpa using hodd 1 (by norm_num) hr
  by_contra hnot
  have hnorm := le_of_not_gt hnot
  have hpow := pow_le_pow_left₀
    (pmfLpNorm_nonneg law (2 * r : ℝ) _) hnorm (2 * r)
  rw [pmfLpNorm_even_pow_eq_pmfExpectation_even law r hr,
    pmfLpNorm_two_affine_centered law X hmean hsecond] at hpow
  have hbase : 0 ≤ 1 + t ^ 2 := by positivity
  norm_num only [one_pow] at hpow
  rw [show Real.sqrt (1 + t ^ 2) ^ (2 * r) =
      (1 + t ^ 2) ^ r by rw [pow_mul, Real.sq_sqrt hbase]] at hpow
  exact (not_le_of_gt hmoment) hpow

/-- The failed hypercontractive inequality has concrete affine test parameters. -/
theorem exists_affine_test_of_evenMoment_gt_sharp
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r j : ℕ) (hr : 0 < r) (hjone : 1 ≤ j) (hjr : j ≤ r)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ l : ℕ, 1 ≤ l → l ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * l - 1)) = 0)
    (hpreceding : ∀ l : ℕ, 1 ≤ l → l < j →
      pmfExpectation law (fun x ↦ X x ^ (2 * l)) =
        sharpEvenMomentBound r l)
    (hstrict : sharpEvenMomentBound r j <
      pmfExpectation law (fun x ↦ X x ^ (2 * j))) :
    ∃ a b : ℝ,
      pmfLpNorm law (2 * r : ℝ)
          (fun x ↦ a + sharpEvenMomentNoise r * b * X x) >
        pmfLpNorm law 2 (fun x ↦ a + b * X x) := by
  obtain ⟨t, ht, htest⟩ := exists_positive_affine_test_of_evenMoment_gt_sharp
    law X r j hr hjone hjr hsecond hodd hpreceding hstrict
  exact ⟨1, t, by simpa⟩

end FABL
