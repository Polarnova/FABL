/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.HypercontractiveApplications

/-!
# Translation anticoncentration from hypercontractivity

Book item: Exercise 9.12, on a nonempty finite uniform probability space.
-/

open Finset Set
open scoped BigOperators BooleanCube ENNReal

@[expose] public section

namespace FABL

/-- Exact second moment after translating a mean-zero finite-uniform random variable. -/
theorem uniformLpNorm_two_sub_const_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0) (theta : ℝ) :
    uniformLpNorm 2 (fun x ↦ X x - theta) ^ 2 =
      uniformLpNorm 2 X ^ 2 + theta ^ 2 := by
  rw [uniformLpNorm_two_sq_eq_expect_sq, uniformLpNorm_two_sq_eq_expect_sq]
  rw [show (fun x ↦ (X x - theta) ^ 2) =
      (fun x ↦ X x ^ 2 - 2 * theta * X x + theta ^ 2) by
    funext x
    ring]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, hmean, Fintype.expect_const]
  ring

/-- A normalized `(2,4,rho)`-hypercontractive variable has the translated fourth-moment bound
used in Exercise 9.12. -/
theorem translated_fourthMoment_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (hnorm : uniformLpNorm 2 X = 1)
    (rho : ℝ) (hrho : 0 < rho)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta : ℝ) :
    (𝔼 x, (X x - theta) ^ 4) ≤ ((rho ^ 2)⁻¹ + theta ^ 2) ^ 2 := by
  have hraw := hX (-rho * theta) 1
  change uniformLpNorm 4 (fun x ↦ -rho * theta + rho * 1 * X x) ≤
    uniformLpNorm 2 (fun x ↦ -rho * theta + 1 * X x) at hraw
  have hleft : (fun x ↦ -rho * theta + rho * 1 * X x) =
      (fun x ↦ rho * (X x - theta)) := by
    funext x
    ring
  have hright : (fun x ↦ -rho * theta + 1 * X x) =
      (fun x ↦ X x - rho * theta) := by
    funext x
    ring
  rw [hleft, hright, uniformLpNorm_const_mul 4 rho _ (by norm_num),
    abs_of_pos hrho] at hraw
  have hpow := pow_le_pow_left₀
    (mul_nonneg hrho.le (uniformLpNorm_nonneg 4 _)) hraw 4
  rw [mul_pow, uniformLpNorm_four_pow_eq_expect_fourth] at hpow
  have hshift := uniformLpNorm_two_sub_const_sq X hmean (rho * theta)
  rw [hnorm] at hshift
  norm_num at hshift
  have hrightPow :
      uniformLpNorm 2 (fun x ↦ X x - rho * theta) ^ 4 =
        (1 + (rho * theta) ^ 2) ^ 2 := by
    calc
      uniformLpNorm 2 (fun x ↦ X x - rho * theta) ^ 4 =
          (uniformLpNorm 2 (fun x ↦ X x - rho * theta) ^ 2) ^ 2 := by ring
      _ = (1 + (rho * theta) ^ 2) ^ 2 := by rw [hshift]
  rw [hrightPow] at hpow
  have hrhoNe : rho ≠ 0 := hrho.ne'
  have hidentity :
      (1 + (rho * theta) ^ 2) ^ 2 / rho ^ 4 =
        ((rho ^ 2)⁻¹ + theta ^ 2) ^ 2 := by
    field_simp [hrhoNe]
  rw [← hidentity]
  exact (le_div_iff₀ (by positivity : 0 < rho ^ 4)).2 <| by
    simpa [mul_comm] using hpow

/-- The exact Paley--Zygmund lower bound before the final simplification in Exercise 9.12. -/
theorem translated_anticoncentration_normalized
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (hnorm : uniformLpNorm 2 X = 1)
    (rho : ℝ) (hrho : 0 < rho)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ((rho ^ 2 * (1 - t ^ 2) + rho ^ 2 * theta ^ 2) /
        (1 + rho ^ 2 * theta ^ 2)) ^ 2 ≤
      uniformProbability (fun x ↦ t < |X x - theta|) := by
  let Y : Ω → ℝ := fun x ↦ (X x - theta) ^ 2
  let m : ℝ := 1 + theta ^ 2
  let s : ℝ := t ^ 2 / m
  let B : ℝ := ((rho ^ 2)⁻¹ + theta ^ 2) ^ 2
  have hmpos : 0 < m := by dsimp [m]; positivity
  have htsq : t ^ 2 < 1 := by nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs1 : s < 1 := by
    dsimp [s, m]
    rw [div_lt_one (by positivity : 0 < 1 + theta ^ 2)]
    nlinarith [sq_nonneg theta]
  have hYmean : (𝔼 x, Y x) = m := by
    have hshift := uniformLpNorm_two_sub_const_sq X hmean theta
    rw [hnorm] at hshift
    norm_num at hshift
    rw [uniformLpNorm_two_sq_eq_expect_sq] at hshift
    simpa [Y, m] using hshift
  have hYsecond : (𝔼 x, Y x ^ 2) ≤ B := by
    have hfourth := translated_fourthMoment_le X hmean hnorm rho hrho hX theta
    have heq : (fun x ↦ Y x ^ 2) = (fun x ↦ (X x - theta) ^ 4) := by
      funext x
      dsimp [Y]
      ring
    rw [heq]
    simpa [B] using hfourth
  have hpaley := pmfPaleyZygmund (uniformPMF Ω) Y
    (fun x ↦ sq_nonneg _) s hs0 hs1
  rw [pmfExpectation_uniformPMF_eq_expect,
    pmfExpectation_uniformPMF_eq_expect, hYmean] at hpaley
  have hthreshold : s * m = t ^ 2 := by
    dsimp [s]
    field_simp [hmpos.ne']
  rw [hthreshold] at hpaley
  have hevent :
      (fun x : Ω ↦ t ^ 2 < Y x) = (fun x ↦ t < |X x - theta|) := by
    funext x
    apply propext
    dsimp [Y]
    constructor
    · intro hsq
      apply (sq_lt_sq₀ ht0.le (abs_nonneg _)).mp
      simpa only [sq_abs] using hsq
    · intro habs
      have hsq := (sq_lt_sq₀ ht0.le (abs_nonneg _)).mpr habs
      simpa only [sq_abs] using hsq
  rw [hevent, pmfEventProbability_uniformPMF_eq_uniformProbability] at hpaley
  have hprobNonneg : 0 ≤ uniformProbability (fun x ↦ t < |X x - theta|) :=
    Finset.expect_nonneg fun x _ ↦ by split <;> norm_num
  have hcombined :
      (1 - s) ^ 2 * m ^ 2 ≤
        uniformProbability (fun x ↦ t < |X x - theta|) * B := by
    exact hpaley.trans <| mul_le_mul_of_nonneg_left hYsecond hprobNonneg
  have hleft : (1 - s) ^ 2 * m ^ 2 = (1 + theta ^ 2 - t ^ 2) ^ 2 := by
    dsimp [s, m]
    field_simp [hmpos.ne']
  rw [hleft] at hcombined
  have hBpos : 0 < B := by
    dsimp [B]
    have hrhoSq : 0 < rho ^ 2 := sq_pos_of_pos hrho
    positivity
  apply le_of_mul_le_mul_right ?_ hBpos
  have htarget :
      ((rho ^ 2 * (1 - t ^ 2) + rho ^ 2 * theta ^ 2) /
          (1 + rho ^ 2 * theta ^ 2)) ^ 2 * B =
        (1 + theta ^ 2 - t ^ 2) ^ 2 := by
    dsimp [B]
    have hrhoNe : rho ≠ 0 := hrho.ne'
    have hden : 1 + rho ^ 2 * theta ^ 2 ≠ 0 := by positivity
    field_simp [hrhoNe, hden]
    ring
  rw [htarget]
  exact hcombined

/-- Exercise 9.12 before its final simplification, without the normalization `‖X‖₂ = 1`. -/
theorem translated_anticoncentration_exact
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (hL : 0 < uniformLpNorm 2 X)
    (rho : ℝ) (hrho : 0 < rho)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ((rho ^ 2 * (1 - t ^ 2) +
          rho ^ 2 * (theta / uniformLpNorm 2 X) ^ 2) /
        (1 + rho ^ 2 * (theta / uniformLpNorm 2 X) ^ 2)) ^ 2 ≤
      uniformProbability
        (fun x ↦ t * uniformLpNorm 2 X < |X x - theta|) := by
  let L := uniformLpNorm 2 X
  let Xn : Ω → ℝ := fun x ↦ L⁻¹ * X x
  have hmeanN : (𝔼 x, Xn x) = 0 := by
    dsimp [Xn]
    rw [← Finset.mul_expect, hmean, mul_zero]
  have hnormN : uniformLpNorm 2 Xn = 1 := by
    dsimp [Xn]
    rw [uniformLpNorm_const_mul 2 L⁻¹ X (by norm_num),
      abs_of_pos (inv_pos.mpr hL)]
    exact inv_mul_cancel₀ hL.ne'
  have hXN : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho Xn :=
    hX.const_mul
  have hbase := translated_anticoncentration_normalized Xn hmeanN hnormN
    rho hrho hXN (theta / L) t ht0 ht1
  have hevent :
      (fun x : Ω ↦ t < |Xn x - theta / L|) =
        (fun x ↦ t * L < |X x - theta|) := by
    funext x
    apply propext
    dsimp [Xn]
    have hpoint : L⁻¹ * X x - theta / L = (X x - theta) / L := by
      field_simp [hL.ne']
    rw [hpoint, abs_div, abs_of_pos hL]
    exact lt_div_iff₀ hL
  have hprobEq :
      uniformProbability (fun x : Ω ↦ t < |Xn x - theta / L|) =
        uniformProbability (fun x ↦ t * L < |X x - theta|) := by
    unfold uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    have hx := congrFun hevent x
    change (if t < |Xn x - theta / L| then (1 : ℝ) else 0) =
      if t * L < |X x - theta| then 1 else 0
    have hiff : (t < |Xn x - theta / L|) ↔
        (t * L < |X x - theta|) := iff_of_eq hx
    exact if_congr hiff rfl rfl
  rw [hprobEq] at hbase
  simpa [L] using hbase

/-- Exercise 9.12's displayed translation anticoncentration bound. -/
theorem translated_anticoncentration
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0)
    (hL : 0 < uniformLpNorm 2 X)
    (rho : ℝ) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t ^ 2) ^ 2 * rho ^ 4 ≤
      uniformProbability
        (fun x ↦ t * uniformLpNorm 2 X < |X x - theta|) := by
  have hexact := translated_anticoncentration_exact X hmean hL rho hrho hX theta t ht0 ht1
  let u := (theta / uniformLpNorm 2 X) ^ 2
  let A := 1 - t ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  have hu : 0 ≤ u := sq_nonneg _
  have hrho0 : 0 ≤ rho := hrho.le
  have hrhoSq : rho ^ 2 ≤ 1 := by nlinarith [sq_nonneg rho, sq_nonneg (1 - rho)]
  have hden : 0 < 1 + rho ^ 2 * u := by positivity
  have hratio : rho ^ 2 * A ≤
      (rho ^ 2 * A + rho ^ 2 * u) / (1 + rho ^ 2 * u) := by
    rw [le_div_iff₀ hden]
    have : rho ^ 4 * A * u ≤ rho ^ 2 * u := by
      calc
        rho ^ 4 * A * u = (rho ^ 2 * A) * (rho ^ 2 * u) := by ring
        _ ≤ 1 * (rho ^ 2 * u) := by
          gcongr
          exact mul_le_one₀ hrhoSq hA (by
            dsimp [A]
            nlinarith [sq_nonneg t])
        _ = rho ^ 2 * u := one_mul _
    nlinarith
  have hratioNonneg : 0 ≤ rho ^ 2 * A := mul_nonneg (sq_nonneg rho) hA
  have hsquare := pow_le_pow_left₀ hratioNonneg hratio 2
  have hsimple : (1 - t ^ 2) ^ 2 * rho ^ 4 = (rho ^ 2 * A) ^ 2 := by
    dsimp [A]
    ring
  rw [hsimple]
  apply hsquare.trans
  simpa [A, u, mul_add] using hexact

end FABL
