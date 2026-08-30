/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.MatchingMomentCombinatorics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Matching and level-polynomial asymptotics

Book items: Exercises 9.3(b) and 9.38(e).

The `k = 3d` and `q = 2r` parameter bridges are exposed explicitly.  All asymptotic
statements are over natural indices at `Filter.atTop`; zero indices remain covered by
the underlying total definitions, while positivity is used only eventually.
-/

open Filter Finset
open scoped Asymptotics BigOperators Topology

namespace FABL

/-- The finite shift quotient left after cancelling the two multinomial coefficients
in Exercise 9.3(b). -/
noncomputable def fixedShiftFactorialRatio (m d : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (3 * d),
    ((m : ℝ) + i + 1) / ((m : ℝ) + 3 * d + i + 1)

theorem tendsto_fixedShiftFactorialRatio (d : ℕ) :
    Tendsto (fun m ↦ fixedShiftFactorialRatio m d) atTop (nhds 1) := by
  unfold fixedShiftFactorialRatio
  have hprod := tendsto_finsetProd (Finset.range (3 * d) : Finset ℕ)
    (f := fun (i : ℕ) (m : ℕ) ↦
      ((m : ℝ) + i + 1) / ((m : ℝ) + 3 * d + i + 1))
    (a := fun _ ↦ (1 : ℝ)) (by
      intro i hi
      let denominator : ℕ → ℝ :=
        fun m ↦ (m : ℝ) + 3 * d + i + 1
      have hden : Tendsto denominator atTop atTop := by
        simpa [denominator, add_assoc] using
          (tendsto_atTop_add_const_right atTop
            ((3 * d : ℕ) + i + 1 : ℝ) tendsto_natCast_atTop_atTop)
      have hzero : Tendsto (fun m ↦ (3 * d : ℝ) / denominator m)
          atTop (nhds 0) := tendsto_const_nhds.div_atTop hden
      have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) :=
        tendsto_const_nhds
      have hlim := hone.sub hzero
      have heq : Filter.EventuallyEq atTop
          (fun m : ℕ ↦ 1 - (3 * d : ℝ) / denominator m)
          (fun m ↦ ((m : ℝ) + i + 1) / ((m : ℝ) + 3 * d + i + 1)) := by
        filter_upwards [] with m
        dsimp only [denominator]
        have hpos : 0 < (m : ℝ) + 3 * d + i + 1 := by positivity
        field_simp [hpos.ne']
        ring
      simpa using hlim.congr' heq)
  simpa using hprod

theorem fixedShiftFactorialRatio_eq_factorial_ratio (m d : ℕ) :
    fixedShiftFactorialRatio m d =
      ((Nat.factorial (m + 3 * d) : ℝ) ^ 2) /
        ((Nat.factorial (m + 6 * d) : ℝ) * (Nat.factorial m : ℝ)) := by
  unfold fixedShiftFactorialRatio
  rw [Finset.prod_div_distrib]
  have hnum : (∏ i ∈ Finset.range (3 * d), ((m : ℝ) + i + 1)) =
      (Nat.ascFactorial (m + 1) (3 * d) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    ring
  have hden : (∏ i ∈ Finset.range (3 * d),
      ((m : ℝ) + 3 * d + i + 1)) =
      (Nat.ascFactorial (m + 3 * d + 1) (3 * d) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    ring
  rw [hnum, hden]
  have hfirstNat := Nat.factorial_mul_ascFactorial m (3 * d)
  have hsecondNat := Nat.factorial_mul_ascFactorial (m + 3 * d) (3 * d)
  have hfirst : (Nat.factorial m : ℝ) *
      (Nat.ascFactorial (m + 1) (3 * d) : ℝ) =
      (Nat.factorial (m + 3 * d) : ℝ) := by
    exact_mod_cast hfirstNat
  have hsecond : (Nat.factorial (m + 3 * d) : ℝ) *
      (Nat.ascFactorial (m + 3 * d + 1) (3 * d) : ℝ) =
      (Nat.factorial (m + 6 * d) : ℝ) := by
    have harg : m + 3 * d + 3 * d = m + 6 * d := by omega
    rw [harg] at hsecondNat
    exact_mod_cast hsecondNat
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hmid : (Nat.factorial (m + 3 * d) : ℝ) ≠ 0 := by positivity
  have hlast : (Nat.factorial (m + 6 * d) : ℝ) ≠ 0 := by positivity
  have hasc : (Nat.ascFactorial (m + 3 * d + 1) (3 * d) : ℝ) ≠ 0 := by
    positivity
  field_simp [hm, hmid, hlast, hasc]
  nlinarith

theorem sixBlockMultinomial_shift_mul_factorials (m d : ℕ) :
    sixBlockMultinomial (m + 6 * d) d * Nat.factorial d ^ 6 *
        Nat.factorial m =
      Nat.factorial (m + 6 * d) := by
  let counts : Fin 7 → ℕ :=
    fun i ↦ if (i : ℕ) < 6 then d else m
  have hsum : (∑ i : Fin 7, counts i) = m + 6 * d := by
    norm_num [counts, Fin.sum_univ_succ]
    omega
  have hprod : (∏ i : Fin 7, Nat.factorial (counts i)) =
      Nat.factorial d ^ 6 * Nat.factorial m := by
    norm_num [counts, Fin.prod_univ_succ, pow_succ]
    ring
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 7)) counts
  rw [hprod, hsum] at hspec
  have hres : m + 6 * d - 6 * d = m := by omega
  have hcounts : (∀ i : Fin 7,
      (if (i : ℕ) < 6 then d else m + 6 * d - 6 * d) = counts i) := by
    intro i
    simp [counts, hres]
  unfold sixBlockMultinomial
  rw [show (fun i : Fin 7 ↦
      if (i : ℕ) < 6 then d else m + 6 * d - 6 * d) = counts by
        funext i
        exact hcounts i]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hspec

theorem choose_three_mul_shift_mul_factorials (m d : ℕ) :
    (m + 6 * d).choose (3 * d) * Nat.factorial (3 * d) *
        Nat.factorial (m + 3 * d) =
      Nat.factorial (m + 6 * d) := by
  have h := Nat.choose_mul_factorial_mul_factorial
    (show 3 * d ≤ m + 6 * d by omega)
  have hsub : m + 6 * d - 3 * d = m + 3 * d := by omega
  simpa [hsub] using h

/-- Exercise 9.3(b), exact finite bridge along `n=m+6d`.  This is precisely the
book's `k=3d`, `n≥2k` regime. -/
theorem exercise9_3_ratio_shift_eq (m d : ℕ) :
    (sixBlockMultinomial (m + 6 * d) d : ℝ) /
        ((m + 6 * d).choose (3 * d) : ℝ) ^ 2 =
      ((Nat.factorial (3 * d) : ℝ) ^ 2 /
          (Nat.factorial d : ℝ) ^ 6) *
        fixedShiftFactorialRatio m d := by
  rw [fixedShiftFactorialRatio_eq_factorial_ratio]
  have hmulti : (sixBlockMultinomial (m + 6 * d) d : ℝ) *
      (Nat.factorial d : ℝ) ^ 6 * (Nat.factorial m : ℝ) =
      (Nat.factorial (m + 6 * d) : ℝ) := by
    exact_mod_cast sixBlockMultinomial_shift_mul_factorials m d
  have hchoose : ((m + 6 * d).choose (3 * d) : ℝ) *
      (Nat.factorial (3 * d) : ℝ) *
        (Nat.factorial (m + 3 * d) : ℝ) =
      (Nat.factorial (m + 6 * d) : ℝ) := by
    exact_mod_cast choose_three_mul_shift_mul_factorials m d
  have hfacD : (Nat.factorial d : ℝ) ≠ 0 := by positivity
  have hfacM : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  have hfacThree : (Nat.factorial (3 * d) : ℝ) ≠ 0 := by positivity
  have hfacMid : (Nat.factorial (m + 3 * d) : ℝ) ≠ 0 := by positivity
  have hfacLast : (Nat.factorial (m + 6 * d) : ℝ) ≠ 0 := by positivity
  have hchooseNe : ((m + 6 * d).choose (3 * d) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 3 * d ≤ m + 6 * d by omega)).ne'
  field_simp [hfacD, hfacM, hfacThree, hfacMid, hfacLast, hchooseNe]
  nlinarith

/-- Exercise 9.3(b): for fixed `d`, the multinomial ratio converges to the
factorial constant claimed in the book. -/
theorem tendsto_exercise9_3_multinomial_ratio (d : ℕ) :
    Tendsto
      (fun m ↦ (sixBlockMultinomial (m + 6 * d) d : ℝ) /
        ((m + 6 * d).choose (3 * d) : ℝ) ^ 2)
      atTop
      (nhds ((Nat.factorial (3 * d) : ℝ) ^ 2 /
        (Nat.factorial d : ℝ) ^ 6)) := by
  let c : ℝ := (Nat.factorial (3 * d) : ℝ) ^ 2 /
    (Nat.factorial d : ℝ) ^ 6
  have hc : Tendsto (fun _ : ℕ ↦ c) atTop (nhds c) := tendsto_const_nhds
  have h := hc.mul (tendsto_fixedShiftFactorialRatio d)
  simpa only [mul_one] using h.congr'
    (Filter.Eventually.of_forall fun m ↦ (exercise9_3_ratio_shift_eq m d).symm)

/-- The exact comparison function in Mathlib's Stirling equivalence. -/
noncomputable def factorialStirlingApprox (n : ℕ) : ℝ :=
  Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n

theorem factorial_isEquivalent_factorialStirlingApprox :
    (fun n ↦ (Nat.factorial n : ℝ)) ~[atTop] factorialStirlingApprox := by
  change (fun n ↦ (Nat.factorial n : ℝ)) ~[atTop]
    (fun n ↦ Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n)
  exact Stirling.factorial_isEquivalent_stirling

/-- The exact cancellation of the Stirling comparison functions for `3d` and `d`.
The restriction `d>0` is harmless for the ensuing `atTop` statement. -/
theorem factorialStirlingApprox_three_ratio_eq
    (d : ℕ) (hd : 0 < d) :
    factorialStirlingApprox (3 * d) ^ 2 /
        factorialStirlingApprox d ^ 6 =
      (3 / (4 * Real.pi ^ 2)) *
        (1 / (d : ℝ) ^ 2 * (3 : ℝ) ^ (6 * d)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hthree : (0 : ℝ) < 3 * d := by positivity
  have hsqrtThree : Real.sqrt (2 * (3 * d : ℝ) * Real.pi) ^ 2 =
      2 * (3 * d : ℝ) * Real.pi := by
    rw [Real.sq_sqrt]
    positivity
  have hsqrtOne : Real.sqrt (2 * (d : ℝ) * Real.pi) ^ 6 =
      (2 * (d : ℝ) * Real.pi) ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt]
    positivity
  unfold factorialStirlingApprox
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  have hbase' : 3 * (d : ℝ) / Real.exp 1 =
      3 * ((d : ℝ) / Real.exp 1) := by ring
  have hpnum : ((3 * (d : ℝ) / Real.exp 1) ^ (3 * d)) ^ 2 =
      (3 : ℝ) ^ (6 * d) * ((d : ℝ) / Real.exp 1) ^ (6 * d) := by
    rw [hbase', mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    congr 2 <;> omega
  have hpden : (((d : ℝ) / Real.exp 1) ^ d) ^ 6 =
      ((d : ℝ) / Real.exp 1) ^ (6 * d) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [mul_pow, mul_pow, hsqrtThree, hsqrtOne, hpnum, hpden]
  have hq : ((d : ℝ) / Real.exp 1) ^ (6 * d) ≠ 0 := by
    positivity
  field_simp [hdR.ne', Real.pi_ne_zero, hq]
  ring

/-- The limiting factorial constant from Exercise 9.3(b). -/
noncomputable def levelThreeFactorialConstant (d : ℕ) : ℝ :=
  (Nat.factorial (3 * d) : ℝ) ^ 2 / (Nat.factorial d : ℝ) ^ 6

/-- The `d`-parameter growth scale in Exercise 9.3(b). -/
noncomputable def levelThreeGrowth (d : ℕ) : ℝ :=
  1 / (d : ℝ) ^ 2 * (3 : ℝ) ^ (6 * d)

/-- The stronger Stirling equivalence underlying Exercise 9.3(b), including its
nonzero leading constant `3/(4π²)`. -/
theorem levelThreeFactorialConstant_isEquivalent :
    levelThreeFactorialConstant ~[atTop]
      fun d ↦ (3 / (4 * Real.pi ^ 2)) * levelThreeGrowth d := by
  have hthreeMap : Tendsto (fun d : ℕ ↦ 3 * d) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hthree :=
    factorial_isEquivalent_factorialStirlingApprox.comp_tendsto hthreeMap
  change (fun d ↦ (Nat.factorial (3 * d) : ℝ)) ~[atTop]
    (fun d ↦ factorialStirlingApprox (3 * d)) at hthree
  have hratio := (hthree.pow 2).div
    (factorial_isEquivalent_factorialStirlingApprox.pow 6)
  apply hratio.congr_left (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_right
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact factorialStirlingApprox_three_ratio_eq d hd

/-- Exercise 9.3(b): the limiting multinomial constant is genuinely
`Θ(d⁻² 3^(6d))`. -/
theorem levelThreeFactorialConstant_isTheta :
    levelThreeFactorialConstant =Θ[atTop] levelThreeGrowth := by
  have hc : (3 / (4 * Real.pi ^ 2) : ℝ) ≠ 0 := by positivity
  exact levelThreeFactorialConstant_isEquivalent.isTheta.trans
    (Asymptotics.IsTheta.const_mul_left hc
      (Asymptotics.isTheta_refl levelThreeGrowth atTop))

/-- The same growth scale in the book's original `k=3d` notation. -/
noncomputable def levelThreeBookGrowth (d : ℕ) : ℝ :=
  1 / ((3 * d : ℕ) : ℝ) ^ 2 * (9 : ℝ) ^ (3 * d)

theorem levelThreeGrowth_eq_nine_mul_bookGrowth (d : ℕ) :
    levelThreeGrowth d = 9 * levelThreeBookGrowth d := by
  unfold levelThreeGrowth levelThreeBookGrowth
  norm_num only [Nat.cast_mul, Nat.cast_ofNat]
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
  by_cases hd : d = 0
  · simp [hd]
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    field_simp [hdR]
    ring

/-- Exercise 9.3(b), exactly in the book's `Θ(k⁻² 9^k)` parameterization
along the divisible subsequence `k=3d`. -/
theorem levelThreeFactorialConstant_isTheta_bookGrowth :
    levelThreeFactorialConstant =Θ[atTop] levelThreeBookGrowth := by
  have heq : Filter.EventuallyEq atTop levelThreeGrowth
      (fun d ↦ 9 * levelThreeBookGrowth d) :=
    Filter.Eventually.of_forall levelThreeGrowth_eq_nine_mul_bookGrowth
  have hscale : (fun d ↦ 9 * levelThreeBookGrowth d) =Θ[atTop]
      levelThreeBookGrowth :=
    Asymptotics.IsTheta.const_mul_left (by norm_num)
      (Asymptotics.isTheta_refl levelThreeBookGrowth atTop)
  exact levelThreeFactorialConstant_isTheta.trans
    (heq.isEquivalent.isTheta.trans hscale)

/-- Exercise 9.3(b), finite norm consequence before taking either asymptotic limit. -/
theorem exercise9_3_uniformLpNorm_lower_bound
    (n d : ℕ) (hnd : 6 * d ≤ n) :
    Real.rpow
          ((sixBlockMultinomial n d : ℝ) / (n.choose (3 * d) : ℝ) ^ 2)
          (1 / 4 : ℝ) *
        uniformLpNorm 2 (levelKPolynomial (n := n) (3 * d)) ≤
      uniformLpNorm 4 (levelKPolynomial (n := n) (3 * d)) := by
  let ratio : ℝ :=
    (sixBlockMultinomial n d : ℝ) / (n.choose (3 * d) : ℝ) ^ 2
  have hratio : 0 ≤ ratio := by
    dsimp [ratio]
    positivity
  have hmoment := exercise9_3_fourthMoment_lower_bound n d hnd
  have hmoment' : ratio *
        uniformLpNorm 2 (levelKPolynomial (n := n) (3 * d)) ^ 4 ≤
      uniformLpNorm 4 (levelKPolynomial (n := n) (3 * d)) ^ 4 := by
    rw [← uniformLpNorm_two_sq_eq_expect_sq,
      ← uniformLpNorm_even_pow_eq_expect_even 2 (by norm_num)] at hmoment
    change ratio * (uniformLpNorm 2
      (levelKPolynomial (n := n) (3 * d)) ^ 2) ^ 2 ≤
        uniformLpNorm (2 * (2 : ℝ))
          (levelKPolynomial (n := n) (3 * d)) ^ (2 * 2) at hmoment
    norm_num at hmoment
    rw [← pow_mul] at hmoment
    norm_num at hmoment
    exact hmoment
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
    (uniformLpNorm_nonneg 4 _)
  rw [mul_pow]
  have hroot : (Real.rpow ratio (1 / 4 : ℝ)) ^ 4 = ratio := by
    calc
      (Real.rpow ratio (1 / 4 : ℝ)) ^ 4 =
          Real.rpow (Real.rpow ratio (1 / 4 : ℝ)) (4 : ℝ) := by
            exact (Real.rpow_natCast _ 4).symm
      _ = Real.rpow ratio ((1 / 4 : ℝ) * 4) :=
        (Real.rpow_mul hratio (1 / 4 : ℝ) 4).symm
      _ = ratio := by norm_num
  rw [hroot]
  exact hmoment'

/-- The fourth-root scale in the original `k=3d` notation. -/
noncomputable def levelThreeBookNormGrowth (d : ℕ) : ℝ :=
  Real.rpow (((3 * d : ℕ) : ℝ)) (-1 / 2 : ℝ) *
    Real.sqrt 3 ^ (3 * d)

theorem levelThreeBookGrowth_fourthRoot_eq_normGrowth
    (d : ℕ) (hd : 0 < d) :
    Real.rpow (levelThreeBookGrowth d) (1 / 4 : ℝ) =
      levelThreeBookNormGrowth d := by
  let k : ℝ := ((3 * d : ℕ) : ℝ)
  have hk : 0 < k := by
    dsimp [k]
    positivity
  have hfirst : Real.rpow (1 / k ^ 2) (1 / 4 : ℝ) =
      Real.rpow k (-1 / 2 : ℝ) := by
    calc
      Real.rpow (1 / k ^ 2) (1 / 4 : ℝ) =
          Real.rpow 1 (1 / 4 : ℝ) /
            Real.rpow (k ^ 2) (1 / 4 : ℝ) :=
        Real.div_rpow zero_le_one (sq_nonneg k) _
      _ = 1 / Real.rpow (Real.rpow k 2) (1 / 4 : ℝ) := by
        have hkTwo : k ^ 2 = Real.rpow k 2 := (Real.rpow_two k).symm
        rw [show Real.rpow 1 (1 / 4 : ℝ) = 1 by norm_num, hkTwo]
      _ = 1 / Real.rpow k ((2 : ℝ) * (1 / 4 : ℝ)) := by
        exact congrArg (fun x : ℝ ↦ 1 / x)
          (Real.rpow_mul hk.le 2 (1 / 4 : ℝ)).symm
      _ = (Real.rpow k (1 / 2 : ℝ))⁻¹ := by norm_num
      _ = Real.rpow k (-(1 / 2 : ℝ)) :=
        (Real.rpow_neg hk.le (1 / 2 : ℝ)).symm
      _ = Real.rpow k (-1 / 2 : ℝ) := by
        congr 1
        ring
  have hsecond : Real.rpow ((9 : ℝ) ^ (3 * d)) (1 / 4 : ℝ) =
      Real.sqrt 3 ^ (3 * d) := by
    calc
      Real.rpow ((9 : ℝ) ^ (3 * d)) (1 / 4 : ℝ) =
          Real.rpow (Real.rpow 9 ((3 * d : ℕ) : ℝ)) (1 / 4 : ℝ) := by
            exact congrArg (fun x : ℝ ↦ Real.rpow x (1 / 4 : ℝ))
              (Real.rpow_natCast 9 (3 * d)).symm
      _ = Real.rpow 9 (((3 * d : ℕ) : ℝ) * (1 / 4 : ℝ)) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9) _ _).symm
      _ = Real.rpow (Real.rpow 3 2)
          (((3 * d : ℕ) : ℝ) * (1 / 4 : ℝ)) := by
            have h9 : (9 : ℝ) = Real.rpow 3 2 := by
              calc
                (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
                _ = Real.rpow 3 (2 : ℝ) := (Real.rpow_natCast 3 2).symm
            exact congrArg
              (fun x : ℝ ↦ Real.rpow x
                (((3 * d : ℕ) : ℝ) * (1 / 4 : ℝ))) h9
      _ = Real.rpow 3 ((2 : ℝ) *
          (((3 * d : ℕ) : ℝ) * (1 / 4 : ℝ))) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) _ _).symm
      _ = Real.rpow 3 ((1 / 2 : ℝ) * ((3 * d : ℕ) : ℝ)) := by
        congr 1
        ring
      _ = Real.rpow (Real.rpow 3 (1 / 2 : ℝ)) ((3 * d : ℕ) : ℝ) :=
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) _ _
      _ = Real.rpow (Real.sqrt 3) ((3 * d : ℕ) : ℝ) := by
        exact congrArg (fun x : ℝ ↦ Real.rpow x ((3 * d : ℕ) : ℝ))
          (Real.sqrt_eq_rpow 3).symm
      _ = Real.sqrt 3 ^ (3 * d) := Real.rpow_natCast _ _
  unfold levelThreeBookGrowth levelThreeBookNormGrowth
  change Real.rpow (1 / k ^ 2 * (9 : ℝ) ^ (3 * d)) (1 / 4 : ℝ) = _
  calc
    Real.rpow (1 / k ^ 2 * (9 : ℝ) ^ (3 * d)) (1 / 4 : ℝ) =
        Real.rpow (1 / k ^ 2) (1 / 4 : ℝ) *
          Real.rpow ((9 : ℝ) ^ (3 * d)) (1 / 4 : ℝ) :=
      Real.mul_rpow (by positivity) (by positivity)
    _ = Real.rpow k (-1 / 2 : ℝ) * Real.sqrt 3 ^ (3 * d) := by
      rw [hfirst, hsecond]
    _ = Real.rpow (((3 * d : ℕ) : ℝ)) (-1 / 2 : ℝ) *
        Real.sqrt 3 ^ (3 * d) := by rfl

/-- Exercise 9.3(b), formal fourth-root asymptotic.  Combined with
`exercise9_3_uniformLpNorm_lower_bound`, this is the book's
`‖f‖₄ ≥ Ω(k⁻¹/²(√3)^k)‖f‖₂` family along `k=3d`. -/
theorem levelThreeFactorialConstant_fourthRoot_isTheta_normGrowth :
    (fun d ↦ Real.rpow (levelThreeFactorialConstant d) (1 / 4 : ℝ))
      =Θ[atTop] levelThreeBookNormGrowth := by
  have hleft : Filter.Eventually (fun d ↦ 0 ≤ levelThreeFactorialConstant d) atTop := by
    filter_upwards [] with d
    unfold levelThreeFactorialConstant
    positivity
  have hright : Filter.Eventually (fun d ↦ 0 ≤ levelThreeBookGrowth d) atTop := by
    filter_upwards [] with d
    unfold levelThreeBookGrowth
    positivity
  have hroot := Asymptotics.IsTheta.rpow (r := (1 / 4 : ℝ))
    hleft hright levelThreeFactorialConstant_isTheta_bookGrowth
  have heq : Filter.EventuallyEq atTop
      (fun d ↦ Real.rpow (levelThreeBookGrowth d) (1 / 4 : ℝ))
      levelThreeBookNormGrowth := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact levelThreeBookGrowth_fourthRoot_eq_normGrowth d hd
  exact hroot.trans heq.isEquivalent.isTheta

/-! ## Exercise 9.38(e) -/

/-- The factorial quotient before taking the `1/(2r)` power in
`matchingImprovementConstant`. -/
noncomputable def matchingFactorialRatio (r k : ℕ) : ℝ :=
  (Nat.factorial (r * k) : ℝ) /
    ((Nat.factorial k : ℝ) ^ r * (r : ℝ) ^ (r * k))

theorem matchingImprovementConstant_eq_rpow_factorialRatio (r k : ℕ) :
    matchingImprovementConstant r k =
      Real.rpow (matchingFactorialRatio r k) (1 / (2 * r : ℝ)) := rfl

/-- The polynomial part left after the exponential factors in Stirling's formula cancel. -/
noncomputable def matchingStirlingCore (r k : ℕ) : ℝ :=
  Real.sqrt (2 * r * k * Real.pi) /
    Real.sqrt (2 * k * Real.pi) ^ r

theorem factorialStirlingApprox_matching_ratio_eq_core
    (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    factorialStirlingApprox (r * k) /
        (factorialStirlingApprox k ^ r * (r : ℝ) ^ (r * k)) =
      matchingStirlingCore r k := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hbase : ((r * k : ℕ) : ℝ) / Real.exp 1 =
      (r : ℝ) * ((k : ℝ) / Real.exp 1) := by
    push_cast
    ring
  have hpnum :
      (((r * k : ℕ) : ℝ) / Real.exp 1) ^ (r * k) =
        (r : ℝ) ^ (r * k) *
          ((k : ℝ) / Real.exp 1) ^ (r * k) := by
    rw [hbase, mul_pow]
  have hpden : (((k : ℝ) / Real.exp 1) ^ k) ^ r =
      ((k : ℝ) / Real.exp 1) ^ (r * k) := by
    rw [← pow_mul, Nat.mul_comm k r]
  unfold factorialStirlingApprox matchingStirlingCore
  rw [mul_pow, hpnum, hpden]
  have hq : ((k : ℝ) / Real.exp 1) ^ (r * k) ≠ 0 := by positivity
  have hrpow : (r : ℝ) ^ (r * k) ≠ 0 := by positivity
  field_simp [hq, hrpow]
  congr 1
  push_cast
  ring

/-- Stirling equivalence for the factorial quotient in Exercise 9.38(e). -/
theorem matchingFactorialRatio_isEquivalent_core (r : ℕ) (hr : 0 < r) :
    matchingFactorialRatio r ~[atTop] matchingStirlingCore r := by
  have hrMap : Tendsto (fun k : ℕ ↦ r * k) atTop atTop :=
    tendsto_id.const_mul_atTop' hr
  have hnum := factorial_isEquivalent_factorialStirlingApprox.comp_tendsto hrMap
  change (fun k ↦ (Nat.factorial (r * k) : ℝ)) ~[atTop]
    (fun k ↦ factorialStirlingApprox (r * k)) at hnum
  have hscale :
      (fun k ↦ ((Nat.factorial k : ℝ) ^ r * (r : ℝ) ^ (r * k)))
        ~[atTop]
      (fun k ↦ factorialStirlingApprox k ^ r * (r : ℝ) ^ (r * k)) :=
    (factorial_isEquivalent_factorialStirlingApprox.pow r).mul
      Asymptotics.IsEquivalent.refl
  have hratio := hnum.div hscale
  apply hratio.congr_left (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_right
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact factorialStirlingApprox_matching_ratio_eq_core r k hr hk

/-- The polynomial scale before taking the `1/(2r)` root. -/
noncomputable def matchingCoreGrowth (r k : ℕ) : ℝ :=
  Real.rpow (k : ℝ) ((1 - (r : ℝ)) / 2)

theorem matchingStirlingCore_eq_constant_mul_growth
    (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    matchingStirlingCore r k =
      (Real.sqrt r * Real.rpow (2 * Real.pi) ((1 - (r : ℝ)) / 2)) *
        matchingCoreGrowth r k := by
  let B : ℝ := 2 * (k : ℝ) * Real.pi
  let β : ℝ := (1 - (r : ℝ)) / 2
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hnumArg : (2 * (r : ℝ) * k * Real.pi) = (r : ℝ) * B := by
    dsimp [B]
    ring
  have hexponent : (1 / 2 : ℝ) - (r : ℝ) / 2 = β := by
    dsimp [β]
    ring
  have hden : Real.sqrt B ^ r = Real.rpow B ((r : ℝ) / 2) := by
    calc
      Real.sqrt B ^ r = Real.rpow (Real.sqrt B) (r : ℝ) :=
        (Real.rpow_natCast _ r).symm
      _ = Real.rpow B ((r : ℝ) / 2) :=
        (Real.rpow_div_two_eq_sqrt (r : ℝ) hB.le).symm
  have hsqrtB : Real.sqrt B = Real.rpow B (1 / 2 : ℝ) :=
    Real.sqrt_eq_rpow B
  unfold matchingStirlingCore matchingCoreGrowth
  change Real.sqrt (2 * (r : ℝ) * k * Real.pi) /
      Real.sqrt B ^ r =
    (Real.sqrt r * Real.rpow (2 * Real.pi) β) * Real.rpow k β
  rw [hnumArg, Real.sqrt_mul hrR.le, hden, hsqrtB]
  have hquot : Real.rpow B (1 / 2 : ℝ) /
      Real.rpow B ((r : ℝ) / 2) = Real.rpow B β := by
    calc
      Real.rpow B (1 / 2 : ℝ) / Real.rpow B ((r : ℝ) / 2) =
          Real.rpow B ((1 / 2 : ℝ) - (r : ℝ) / 2) :=
        (Real.rpow_sub hB (1 / 2 : ℝ) ((r : ℝ) / 2)).symm
      _ = Real.rpow B β := congrArg (Real.rpow B) hexponent
  rw [show Real.sqrt (r : ℝ) * Real.rpow B (1 / 2 : ℝ) /
      Real.rpow B ((r : ℝ) / 2) =
      Real.sqrt r * (Real.rpow B (1 / 2 : ℝ) /
        Real.rpow B ((r : ℝ) / 2)) by ring,
    hquot]
  have hBfactor : B = (2 * Real.pi) * (k : ℝ) := by
    dsimp [B]
    ring
  rw [hBfactor]
  have hmul : Real.rpow ((2 * Real.pi) * (k : ℝ)) β =
      Real.rpow (2 * Real.pi) β * Real.rpow (k : ℝ) β :=
    Real.mul_rpow (by positivity) hkR.le
  calc
    Real.sqrt (r : ℝ) * Real.rpow ((2 * Real.pi) * k) β =
        Real.sqrt r *
          (Real.rpow (2 * Real.pi) β * Real.rpow (k : ℝ) β) :=
      congrArg (fun x : ℝ ↦ Real.sqrt r * x) hmul
    _ = (Real.sqrt r * Real.rpow (2 * Real.pi) β) *
        Real.rpow (k : ℝ) β := by ring

theorem matchingStirlingCore_isTheta_growth (r : ℕ) (hr : 0 < r) :
    matchingStirlingCore r =Θ[atTop] matchingCoreGrowth r := by
  let c : ℝ :=
    Real.sqrt r * Real.rpow (2 * Real.pi) ((1 - (r : ℝ)) / 2)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  have heq : Filter.EventuallyEq atTop (matchingStirlingCore r)
      (fun k ↦ c * matchingCoreGrowth r k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact matchingStirlingCore_eq_constant_mul_growth r k hr hk
  exact heq.isEquivalent.isTheta.trans
    (Asymptotics.IsTheta.const_mul_left hc
      (Asymptotics.isTheta_refl (matchingCoreGrowth r) atTop))

theorem matchingFactorialRatio_isTheta_growth (r : ℕ) (hr : 0 < r) :
    matchingFactorialRatio r =Θ[atTop] matchingCoreGrowth r :=
  (matchingFactorialRatio_isEquivalent_core r hr).isTheta.trans
    (matchingStirlingCore_isTheta_growth r hr)

/-- Exercise 9.38(e)'s final scale.  Since `q=2r`, its exponent is also
`-1/4 + 1/(2q)`. -/
noncomputable def matchingImprovementGrowth (r k : ℕ) : ℝ :=
  Real.rpow (k : ℝ) (-1 / 4 + 1 / (4 * r : ℝ))

theorem matchingCoreGrowth_rpow_eq_improvementGrowth
    (r k : ℕ) (hr : 0 < r) :
    Real.rpow (matchingCoreGrowth r k) (1 / (2 * r : ℝ)) =
      matchingImprovementGrowth r k := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold matchingCoreGrowth matchingImprovementGrowth
  calc
    Real.rpow (Real.rpow (k : ℝ) ((1 - (r : ℝ)) / 2))
        (1 / (2 * r : ℝ)) =
      Real.rpow (k : ℝ)
        (((1 - (r : ℝ)) / 2) * (1 / (2 * r : ℝ))) :=
      (Real.rpow_mul (by positivity : (0 : ℝ) ≤ k)
        ((1 - (r : ℝ)) / 2) (1 / (2 * r : ℝ))).symm
    _ = Real.rpow (k : ℝ) (-1 / 4 + 1 / (4 * r : ℝ)) := by
      congr 1
      field_simp [hrR]
      ring

/-- Exercise 9.38(e): for each fixed `r>0`, the matching improvement constant is
`Θ(k^(-1/4+1/(4r)))`, equivalently `Θ(k^(-1/4+1/(2q)))` for `q=2r`. -/
theorem matchingImprovementConstant_isTheta
    (r : ℕ) (hr : 0 < r) :
    matchingImprovementConstant r =Θ[atTop] matchingImprovementGrowth r := by
  have hratioNonneg : Filter.Eventually
      (fun k ↦ 0 ≤ matchingFactorialRatio r k) atTop := by
    filter_upwards [] with k
    unfold matchingFactorialRatio
    positivity
  have hgrowthNonneg : Filter.Eventually
      (fun k ↦ 0 ≤ matchingCoreGrowth r k) atTop := by
    filter_upwards [] with k
    unfold matchingCoreGrowth
    exact Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hroot := Asymptotics.IsTheta.rpow (r := (1 / (2 * r : ℝ)))
    hratioNonneg hgrowthNonneg (matchingFactorialRatio_isTheta_growth r hr)
  have hleft : Filter.EventuallyEq atTop
      (fun k ↦ Real.rpow (matchingFactorialRatio r k) (1 / (2 * r : ℝ)))
      (matchingImprovementConstant r) :=
    Filter.Eventually.of_forall fun k ↦
      (matchingImprovementConstant_eq_rpow_factorialRatio r k).symm
  have hright : Filter.EventuallyEq atTop
      (fun k ↦ Real.rpow (matchingCoreGrowth r k) (1 / (2 * r : ℝ)))
      (matchingImprovementGrowth r) :=
    Filter.Eventually.of_forall fun k ↦
      matchingCoreGrowth_rpow_eq_improvementGrowth r k hr
  exact hleft.isEquivalent.isTheta.symm.trans
    (hroot.trans hright.isEquivalent.isTheta)

end FABL
