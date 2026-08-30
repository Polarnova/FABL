/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.ProductHypercontractivity
import FABL.Chapter09.SmallSetExpansion
import FABL.Chapter05.SharpLevelOneInequality

/-!
# Applications of hypercontractivity

Book items: Theorems 9.22--9.24, Khintchine's Inequality, the Small-Set Expansion Theorem,
Corollary 9.25, the Level-`k` Inequalities including the sharp level-one form, and the direct
supporting content of Exercises 9.13, 9.15, and 9.18.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Raising a positive-exponent uniform norm back to its exponent gives the corresponding
moment. -/
theorem uniformLpNorm_rpow
    {Ω : Type*} [Fintype Ω] (q : ℝ) (hq : 0 < q) (f : Ω → ℝ) :
    uniformLpNorm q f ^ q = 𝔼 x, |f x| ^ q := by
  have hmoment : 0 ≤ (𝔼 x, |f x| ^ q) :=
    Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) q
  unfold uniformLpNorm
  change Real.rpow (Real.rpow (𝔼 x, Real.rpow |f x| q) q⁻¹) q =
    𝔼 x, Real.rpow |f x| q
  calc
    Real.rpow (Real.rpow (𝔼 x, Real.rpow |f x| q) q⁻¹) q =
        Real.rpow (𝔼 x, Real.rpow |f x| q) (q⁻¹ * q) :=
      (Real.rpow_mul hmoment q⁻¹ q).symm
    _ = 𝔼 x, Real.rpow |f x| q := by
      rw [inv_mul_cancel₀ hq.ne']
      exact Real.rpow_one _

/-- Scaling the power inside an absolute-value function rescales its norm exponent. -/
theorem uniformLpNorm_abs_rpow
    {Ω : Type*} [Fintype Ω]
    (p c : ℝ) (hp : 0 < p) (hc : 0 < c) (f : Ω → ℝ) :
    uniformLpNorm (p / c) (fun x ↦ |f x| ^ c) = uniformLpNorm p f ^ c := by
  have hpc : 0 < p / c := div_pos hp hc
  have hmoment :
      (𝔼 x, |(|f x| ^ c)| ^ (p / c)) = 𝔼 x, |f x| ^ p := by
    apply Finset.expect_congr rfl
    intro x _
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) c)]
    calc
      (|f x| ^ c) ^ (p / c) = |f x| ^ (c * (p / c)) :=
        (Real.rpow_mul (abs_nonneg (f x)) c (p / c)).symm
      _ = |f x| ^ p := by
        congr 1
        field_simp
  unfold uniformLpNorm
  change Real.rpow
      (𝔼 x, Real.rpow |Real.rpow |f x| c| (p / c)) (p / c)⁻¹ =
    Real.rpow (Real.rpow (𝔼 x, Real.rpow |f x| p) p⁻¹) c
  rw [show (𝔼 x, Real.rpow |Real.rpow |f x| c| (p / c)) =
    𝔼 x, Real.rpow |f x| p by exact hmoment]
  have hM : 0 ≤ (𝔼 x, |f x| ^ p) :=
    Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p
  calc
    (𝔼 x, |f x| ^ p) ^ (p / c)⁻¹ =
        (𝔼 x, |f x| ^ p) ^ (p⁻¹ * c) := by
      congr 1
      field_simp
    _ = ((𝔼 x, |f x| ^ p) ^ p⁻¹) ^ c :=
      Real.rpow_mul hM p⁻¹ c

/-- Log-convexity of finite uniform norms, specialized to interpolation through `L²`. -/
theorem uniformLpNorm_two_interpolation_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q θ : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrelation : (1 / 2 : ℝ) = θ / p + (1 - θ) / q)
    (f : Ω → ℝ) :
    uniformLpNorm 2 f ^ 2 ≤
      uniformLpNorm p f ^ (2 * θ) *
        uniformLpNorm q f ^ (2 * (1 - θ)) := by
  let a : ℝ := p / (2 * θ)
  let b : ℝ := q / (2 * (1 - θ))
  have ha : 1 < a := by
    have hsecond : 0 < (1 - θ) / q := div_pos (sub_pos.mpr hθ1) hq
    have htheta : 2 * θ < p := by
      have : θ / p < 1 / 2 := by linarith
      have hscaled := (div_lt_iff₀ hp).1 this
      nlinarith
    dsimp [a]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * θ)]
    nlinarith
  have hab : a.HolderConjugate b := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact ha
    · dsimp [a, b]
      field_simp [hp.ne', hq.ne', hθ0.ne', (sub_pos.mpr hθ1).ne'] at hrelation ⊢
      linarith
  let u : Ω → ℝ := fun x ↦ |f x| ^ (2 * θ)
  let v : Ω → ℝ := fun x ↦ |f x| ^ (2 * (1 - θ))
  have hinner : uniformInner u v = uniformLpNorm 2 f ^ 2 := by
    rw [uniformLpNorm_two_sq_eq_expect_sq]
    unfold uniformInner
    rw [RCLike.wInner_cWeight_eq_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    dsimp [u, v]
    by_cases hzero : f x = 0
    · simp [hzero, hθ0.ne', (sub_pos.mpr hθ1).ne']
    · rw [← Real.rpow_add (abs_pos.mpr hzero)]
      have hexp : 2 * (1 - θ) + 2 * θ = (2 : ℝ) := by ring
      rw [hexp, Real.rpow_two, sq_abs]
  calc
    uniformLpNorm 2 f ^ 2 = uniformInner u v := hinner.symm
    _ ≤ uniformLpNorm a u * uniformLpNorm b v :=
      uniformInner_le_uniformLpNorm_mul hab u v
    _ = uniformLpNorm p f ^ (2 * θ) *
        uniformLpNorm q f ^ (2 * (1 - θ)) := by
      dsimp [a, b, u, v]
      rw [uniformLpNorm_abs_rpow p (2 * θ) hp (by positivity) f,
        uniformLpNorm_abs_rpow q (2 * (1 - θ)) hq (by positivity) f]

/-- The interpolation estimate in the proof of Theorem 9.22, before sending `ε` to zero. -/
theorem lowDegree_two_le_interpolation_constant
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k)
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2)
    (ε : ℝ) (hε : 0 < ε) :
    uniformLpNorm 2 f ≤
      (1 + ε) ^ ((2 / p - 1) * (k : ℝ) * (1 / ε + 1 / 2)) *
        uniformLpNorm p f := by
  let q : ℝ := 2 + ε
  let θ : ℝ := p * ε / (2 * (2 + ε - p))
  let A := uniformLpNorm 2 f
  let B := uniformLpNorm p f
  let D := Real.sqrt (1 + ε) ^ k
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hgap : 0 < 2 + ε - p := by linarith
  have hden : 0 < 2 * (2 + ε - p) := mul_pos (by norm_num) hgap
  have hθ0 : 0 < θ := by
    dsimp [θ]
    positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one hden]
    nlinarith
  have hrelation : (1 / 2 : ℝ) = θ / p + (1 - θ) / q := by
    dsimp [θ, q]
    field_simp [hp.ne', hε.ne', (ne_of_gt (by linarith : 0 < 2 + ε - p))]
    ring
  have hinterp := uniformLpNorm_two_interpolation_sq
    p q θ hp (by dsimp [q]; linarith) hθ0 hθ1 hrelation f
  have hqnorm : uniformLpNorm q f ≤ D * A := by
    dsimp [q, D, A]
    have h := lowDegree_uniformLpNorm_le (2 + ε) (by linarith) f k hdegree
    have harg : 2 + ε - 1 = 1 + ε := by ring
    rw [harg] at h
    exact h
  have hA : 0 ≤ A := uniformLpNorm_nonneg 2 f
  have hB : 0 ≤ B := uniformLpNorm_nonneg p f
  have hD : 0 ≤ D := by
    dsimp [D]
    exact pow_nonneg (Real.sqrt_nonneg _) _
  have hc : 0 < 2 * θ := mul_pos (by norm_num) hθ0
  have hd : 0 < 2 * (1 - θ) := mul_pos (by norm_num) (sub_pos.mpr hθ1)
  by_cases hAzero : A = 0
  · change A ≤ _
    rw [hAzero]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (uniformLpNorm_nonneg p f)
  have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hAzero)
  have hqpow : uniformLpNorm q f ^ (2 * (1 - θ)) ≤
      (D * A) ^ (2 * (1 - θ)) :=
    Real.rpow_le_rpow (uniformLpNorm_nonneg q f) hqnorm hd.le
  have hmain : A ^ 2 ≤ B ^ (2 * θ) * (D * A) ^ (2 * (1 - θ)) :=
    hinterp.trans (mul_le_mul_of_nonneg_left hqpow (Real.rpow_nonneg hB _))
  have hcancel : A ^ (2 * θ) ≤ B ^ (2 * θ) * D ^ (2 * (1 - θ)) := by
    have hAfactor : 0 < A ^ (2 * (1 - θ)) := Real.rpow_pos_of_pos hApos _
    apply le_of_mul_le_mul_right _ hAfactor
    calc
      A ^ (2 * θ) * A ^ (2 * (1 - θ)) = A ^ 2 := by
        rw [← Real.rpow_add hApos]
        have hexp : 2 * θ + 2 * (1 - θ) = (2 : ℝ) := by ring
        rw [hexp, Real.rpow_two]
      _ ≤ B ^ (2 * θ) * (D * A) ^ (2 * (1 - θ)) := hmain
      _ = (B ^ (2 * θ) * D ^ (2 * (1 - θ))) *
          A ^ (2 * (1 - θ)) := by
        rw [Real.mul_rpow hD hA]
        ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hcancel
    (inv_nonneg.mpr hc.le)
  have hroot' : A ≤ B * D ^ ((1 - θ) / θ) := by
    calc
      A = (A ^ (2 * θ)) ^ (2 * θ)⁻¹ := by
        rw [← Real.rpow_mul hA]
        have : (2 * θ) * (2 * θ)⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
        rw [this, Real.rpow_one]
      _ ≤ (B ^ (2 * θ) * D ^ (2 * (1 - θ))) ^ (2 * θ)⁻¹ := hroot
      _ = B * D ^ ((1 - θ) / θ) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hB _) (Real.rpow_nonneg hD _)]
        rw [← Real.rpow_mul hB, ← Real.rpow_mul hD]
        have hone : (2 * θ) * (2 * θ)⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
        rw [hone, Real.rpow_one]
        congr 2
        field_simp
  have hDclosed : D ^ ((1 - θ) / θ) =
      (1 + ε) ^ ((2 / p - 1) * (k : ℝ) * (1 / ε + 1 / 2)) := by
    have hbase : 0 ≤ 1 + ε := by linarith
    have hsqrt : Real.sqrt (1 + ε) = (1 + ε) ^ (1 / 2 : ℝ) :=
      Real.sqrt_eq_rpow _
    dsimp [D]
    rw [hsqrt, ← Real.rpow_natCast]
    rw [← Real.rpow_mul hbase, ← Real.rpow_mul hbase]
    congr 1
    dsimp [θ]
    field_simp [hp.ne', hε.ne', hgap.ne']
    ring
  rw [← hDclosed]
  simpa [A, B, mul_comm] using hroot'

/-- The pre-limit interpolation constant is bounded by an elementary exponential expression. -/
theorem interpolation_constant_le_exp
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε) :
    (1 + ε) ^ (c * (1 / ε + 1 / 2)) ≤
      Real.exp (c * (1 + ε / 2)) := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + ε)]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 + ε) ≤ ε := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)
  calc
    Real.log (1 + ε) * (c * (1 / ε + 1 / 2)) ≤
        ε * (c * (1 / ε + 1 / 2)) :=
      mul_le_mul_of_nonneg_right hlog
        (mul_nonneg hc (by positivity))
    _ = c * (1 + ε / 2) := by
      field_simp [hε.ne']

/-- O'Donnell, Theorem 9.22, with the complete sharp-in-this-proof factor for every
`1 ≤ p ≤ 2`, including the `p = 1` endpoint. -/
theorem lowDegree_two_le_expFactor_mul
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k)
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    uniformLpNorm 2 f ≤
      (Real.exp 1 ^ (2 / p - 1)) ^ k * uniformLpNorm p f := by
  rcases eq_or_lt_of_le hp2 with rfl | hp2
  · norm_num
  · let c : ℝ := (2 / p - 1) * (k : ℝ)
    let ε : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hp : 0 < p := zero_lt_one.trans_le hp1
    have hc : 0 ≤ c := by
      dsimp [c]
      have : 0 ≤ 2 / p - 1 := by
        rw [sub_nonneg, le_div_iff₀ hp]
        linarith
      positivity
    have hεpos (m : ℕ) : 0 < ε m := by
      dsimp [ε]
      positivity
    have hbound (m : ℕ) :
        uniformLpNorm 2 f ≤
          Real.exp (c * (1 + ε m / 2)) * uniformLpNorm p f := by
      have hraw := lowDegree_two_le_interpolation_constant
        f k hdegree p hp1 hp2 (ε m) (hεpos m)
      have hconst := interpolation_constant_le_exp c (ε m) hc (hεpos m)
      have hexp :
          (2 / p - 1) * (k : ℝ) * (1 / ε m + 1 / 2) =
            c * (1 / ε m + 1 / 2) := by rfl
      rw [hexp] at hraw
      exact hraw.trans
        (mul_le_mul_of_nonneg_right hconst (uniformLpNorm_nonneg p f))
    have hεlim : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      simpa [ε] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have harg : Filter.Tendsto (fun m ↦ c * (1 + ε m / 2))
        Filter.atTop (nhds c) := by
      have hcLim : Filter.Tendsto (fun _ : ℕ ↦ c) Filter.atTop (nhds c) :=
        tendsto_const_nhds
      have hOne : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1) :=
        tendsto_const_nhds
      simpa using hcLim.mul (hOne.add (hεlim.div_const 2))
    have hexplim : Filter.Tendsto (fun m ↦ Real.exp (c * (1 + ε m / 2)))
        Filter.atTop (nhds (Real.exp c)) :=
      (Real.continuous_exp.tendsto c).comp harg
    have hlimit : Filter.Tendsto
        (fun m ↦ Real.exp (c * (1 + ε m / 2)) * uniformLpNorm p f)
        Filter.atTop (nhds (Real.exp c * uniformLpNorm p f)) :=
      hexplim.mul_const _
    have hmain : uniformLpNorm 2 f ≤ Real.exp c * uniformLpNorm p f :=
      ge_of_tendsto' hlimit hbound
    have hfactor : Real.exp c = (Real.exp 1 ^ (2 / p - 1)) ^ k := by
      dsimp [c]
      rw [Real.exp_one_rpow]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [hfactor] at hmain

/-- The `p = 1` endpoint of Theorem 9.22. -/
theorem lowDegree_two_le_exp_pow_mul_one
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k) :
    uniformLpNorm 2 f ≤ (Real.exp 1) ^ k * uniformLpNorm 1 f := by
  have h := lowDegree_two_le_expFactor_mul f k hdegree 1 (by norm_num) (by norm_num)
  have hfactor : Real.exp 1 ^ (2 / (1 : ℝ) - 1) = Real.exp 1 := by norm_num
  simpa only [hfactor] using h

/-- Monotonicity of uniform finite `L^p` norms. -/
theorem uniformLpNorm_mono
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (f : Ω → ℝ) :
    uniformLpNorm p f ≤ uniformLpNorm q f := by
  have hq : 0 < q := hp.trans_le hpq
  let r : ℝ := q / p
  let g : Ω → ℝ := fun x ↦ |f x| ^ p
  have hr : 1 ≤ r := (le_div_iff₀ hp).2 (by simpa using hpq)
  have hgmean : 0 ≤ (𝔼 x, g x) :=
    Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p
  have hmean := abs_expect_le_uniformLpNorm r hr g
  rw [abs_of_nonneg hgmean] at hmean
  have hgr : uniformLpNorm r g = uniformLpNorm q f ^ p := by
    dsimp [r, g]
    exact uniformLpNorm_abs_rpow q p hq hp f
  rw [hgr] at hmean
  have hpow : uniformLpNorm p f ^ p ≤ uniformLpNorm q f ^ p := by
    rw [uniformLpNorm_rpow p hp f]
    exact hmean
  exact (Real.rpow_le_rpow_iff
    (uniformLpNorm_nonneg p f) (uniformLpNorm_nonneg q f) hp).1 hpow

/-- A Rademacher linear form has Fourier degree at most one. -/
theorem fourierDegree_linearForm_le_one (a : Fin n → ℝ) :
    fourierDegree (linearForm a) ≤ 1 := by
  apply (fourierDegree_le_iff (linearForm a) 1).2
  intro S hS
  unfold fourierCoeff linearForm
  rw [show (fun x : {−1,1}^[n] ↦
      (∑ i, a i * signValue (x i)) * monomial S x) =
      fun x ↦ ∑ i, a i * (monomial {i} x * monomial S x) by
    funext x
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [monomial]
    ring]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.mul_expect, expect_monomial_mul]
  have hne : ({i} : Finset (Fin n)) ≠ S := by
    intro heq
    have : S.card = 1 := by rw [← heq]; simp
    omega
  simp [hne]

/-- Khintchine's inequality for `1 ≤ p ≤ 2`, with explicit constants. -/
theorem khintchine_of_le_two
    (a : Fin n → ℝ) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    Real.exp (-(2 / p - 1)) * uniformLpNorm 2 (linearForm a) ≤
        uniformLpNorm p (linearForm a) ∧
      uniformLpNorm p (linearForm a) ≤ uniformLpNorm 2 (linearForm a) := by
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have h22 := lowDegree_two_le_expFactor_mul
    (linearForm a) 1 (fourierDegree_linearForm_le_one a) p hp1 hp2
  have hfactor : (Real.exp 1 ^ (2 / p - 1)) ^ (1 : ℕ) =
      Real.exp (2 / p - 1) := by
    rw [pow_one, Real.exp_one_rpow]
  rw [hfactor] at h22
  constructor
  · have hpos : 0 < Real.exp (2 / p - 1) := Real.exp_pos _
    calc
      Real.exp (-(2 / p - 1)) * uniformLpNorm 2 (linearForm a) =
          uniformLpNorm 2 (linearForm a) / Real.exp (2 / p - 1) := by
        rw [Real.exp_neg]
        ring
      _ ≤ uniformLpNorm p (linearForm a) :=
        (div_le_iff₀ hpos).2 (by simpa [mul_comm] using h22)
  · exact uniformLpNorm_mono p 2 hp hp2 (linearForm a)

/-- Khintchine's inequality for `p ≥ 2`, with explicit constants. -/
theorem khintchine_of_two_le
    (a : Fin n → ℝ) (p : ℝ) (hp : 2 ≤ p) :
    uniformLpNorm 2 (linearForm a) ≤ uniformLpNorm p (linearForm a) ∧
      uniformLpNorm p (linearForm a) ≤
        Real.sqrt (p - 1) * uniformLpNorm 2 (linearForm a) := by
  constructor
  · exact uniformLpNorm_mono 2 p (by norm_num) hp (linearForm a)
  · simpa using lowDegree_uniformLpNorm_le p hp
      (linearForm a) 1 (fourierDegree_linearForm_le_one a)

/-- O'Donnell's existential formulation of Khintchine's Inequality. -/
theorem khintchineInequality
    (a : Fin n → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧
      c * uniformLpNorm 2 (linearForm a) ≤ uniformLpNorm p (linearForm a) ∧
      uniformLpNorm p (linearForm a) ≤ C * uniformLpNorm 2 (linearForm a) := by
  by_cases hp2 : p ≤ 2
  · refine ⟨Real.exp (-(2 / p - 1)) / 2, 2, ?_, ?_, ?_, ?_⟩
    · positivity
    · have : Real.exp (-(2 / p - 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hp0 : 0 < p := zero_lt_one.trans_le hp
        rw [neg_nonpos, sub_nonneg, le_div_iff₀ hp0]
        linarith
      nlinarith [Real.exp_pos (-(2 / p - 1))]
    · have h := (khintchine_of_le_two a p hp hp2).1
      have hhalf : Real.exp (-(2 / p - 1)) / 2 ≤
          Real.exp (-(2 / p - 1)) := by
        nlinarith [Real.exp_pos (-(2 / p - 1))]
      exact (mul_le_mul_of_nonneg_right hhalf (uniformLpNorm_nonneg 2 _)).trans h
    · exact (khintchine_of_le_two a p hp hp2).2.trans
        (by nlinarith [uniformLpNorm_nonneg 2 (linearForm a)])
  · have hp2' : 2 ≤ p := (not_le.mp hp2).le
    refine ⟨1 / 2, 2 * Real.sqrt (p - 1), by norm_num, ?_, ?_, ?_⟩
    · have hsqrt : 1 ≤ Real.sqrt (p - 1) :=
        (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
      nlinarith
    · have h := (khintchine_of_two_le a p hp2').1
      nlinarith [uniformLpNorm_nonneg 2 (linearForm a)]
    · exact (khintchine_of_two_le a p hp2').2.trans
        (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Real.sqrt (p - 1) := Real.sqrt_nonneg _
          nlinarith) (uniformLpNorm_nonneg 2 _))

/-! ## One-sided anticoncentration -/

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

/-- O'Donnell, Theorem 9.24: a nonconstant low-degree function exceeds its mean with
one-sided probability at least `(1/4) exp(-2k)`. -/
theorem lowDegree_aboveMean_probability
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k)
    (hnonconstant : ¬ ∃ c : ℝ, ∀ x, f x = c) :
    (1 / 4 : ℝ) * Real.exp (-2 * (k : ℝ)) ≤
      uniformProbability (fun x ↦ mean f < f x) := by
  classical
  let g : {−1,1}^[n] → ℝ := fun x ↦ f x - mean f
  let indicator : {−1,1}^[n] → ℝ := fun x ↦ if 0 < g x then 1 else 0
  let probability := uniformProbability fun x ↦ 0 < g x
  have hgmean : (𝔼 x, g x) = 0 := by
    simp [g, mean, Finset.expect_sub_distrib]
  have hgexists : ∃ x, g x ≠ 0 := by
    by_contra h
    push Not at h
    apply hnonconstant
    exact ⟨mean f, fun x ↦ sub_eq_zero.mp (h x)⟩
  have hnormOne : uniformLpNorm 1 g = 𝔼 x, |g x| := by
    simp [uniformLpNorm]
  have hnormOnePos : 0 < uniformLpNorm 1 g := by
    rw [hnormOne]
    apply Finset.expect_pos'
    · intro x _
      exact abs_nonneg (g x)
    · rcases hgexists with ⟨x, hx⟩
      exact ⟨x, Finset.mem_univ x, abs_pos.mpr hx⟩
  have hdecomp (x : {−1,1}^[n]) : |g x| = 2 * (g x * indicator x) - g x := by
    by_cases hx : 0 < g x
    · simp [indicator, hx, abs_of_pos hx]
      ring
    · have hx' : g x ≤ 0 := le_of_not_gt hx
      simp [indicator, hx, abs_of_nonpos hx']
  have hpositive : (𝔼 x, g x * indicator x) = uniformLpNorm 1 g / 2 := by
    rw [hnormOne]
    have havg := congrArg (fun h : {−1,1}^[n] → ℝ ↦ 𝔼 x, h x)
      (funext hdecomp)
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, hgmean, sub_zero] at havg
    linarith
  have hindicatorSq : (𝔼 x, indicator x ^ 2) = probability := by
    unfold probability uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    by_cases hx : 0 < g x <;> simp [indicator, hx]
  have hgSq : (𝔼 x, g x ^ 2) = uniformLpNorm 2 g ^ 2 := by
    exact (uniformLpNorm_two_sq_eq_expect_sq g).symm
  have hcs := pmfExpectation_mul_sq_le_sq_mul_sq
    (uniformPMF ({−1,1}^[n])) g indicator
  rw [pmfExpectation_uniformPMF_eq_expect,
    pmfExpectation_uniformPMF_eq_expect,
    pmfExpectation_uniformPMF_eq_expect,
    hpositive, hgSq, hindicatorSq] at hcs
  have hgdegree : fourierDegree g ≤ k :=
    fourierDegree_sub_mean_le f k hdegree
  have h22 := lowDegree_two_le_exp_pow_mul_one g k hgdegree
  have h22sq : uniformLpNorm 2 g ^ 2 ≤
      ((Real.exp 1) ^ k * uniformLpNorm 1 g) ^ 2 :=
    pow_le_pow_left₀ (uniformLpNorm_nonneg 2 g) h22 2
  have hcombined : (uniformLpNorm 1 g / 2) ^ 2 ≤
      ((Real.exp 1) ^ k * uniformLpNorm 1 g) ^ 2 * probability :=
    hcs.trans (mul_le_mul_of_nonneg_right h22sq (by
      unfold probability uniformProbability
      exact Finset.expect_nonneg fun x _ ↦ by
        by_cases hx : 0 < g x <;> simp [hx]))
  have hnormSq : 0 < uniformLpNorm 1 g ^ 2 := sq_pos_of_pos hnormOnePos
  have hcancel : (1 / 4 : ℝ) ≤ (Real.exp 1) ^ (2 * k) * probability := by
    apply le_of_mul_le_mul_right _ hnormSq
    calc
      (1 / 4 : ℝ) * uniformLpNorm 1 g ^ 2 =
          (uniformLpNorm 1 g / 2) ^ 2 := by ring
      _ ≤ ((Real.exp 1) ^ k * uniformLpNorm 1 g) ^ 2 * probability := hcombined
      _ = ((Real.exp 1) ^ (2 * k) * probability) * uniformLpNorm 1 g ^ 2 := by
        rw [mul_pow, ← pow_mul]
        ring
  have hexpPos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
  have hprob : (1 / 4 : ℝ) / Real.exp (2 * (k : ℝ)) ≤ probability := by
    apply (div_le_iff₀ hexpPos).2
    have hexpNat : Real.exp (2 * (k : ℝ)) = (Real.exp 1) ^ (2 * k) := by
      rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by norm_num]
      simpa only [mul_one] using Real.exp_nat_mul 1 (2 * k)
    rw [hexpNat]
    simpa [mul_comm] using hcancel
  have hconstant : (1 / 4 : ℝ) / Real.exp (2 * (k : ℝ)) =
      (1 / 4 : ℝ) * Real.exp (-2 * (k : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [← hconstant]
  simpa [g, probability] using hprob

/-! ## Small-set expansion for every nonnegative correlation -/

/-- Exact `L^p` norm of a zero-one function. -/
theorem uniformLpNorm_zeroOne
    (f : {−1,1}^[n] → ℝ) (α p : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hp : 0 < p) :
    uniformLpNorm p f = α ^ p⁻¹ := by
  have hmoment : (𝔼 x, |f x| ^ p) = α := by
    rw [← hmean]
    unfold mean
    apply Finset.expect_congr rfl
    intro x _
    rcases hvalues x with hx | hx <;> simp [hx, hp.ne']
  unfold uniformLpNorm
  change Real.rpow (𝔼 x, Real.rpow |f x| p) p⁻¹ = Real.rpow α p⁻¹
  rw [show (𝔼 x, Real.rpow |f x| p) = α by exact hmoment]

/-- General `(p,2)` stability form on the Boolean cube. -/
theorem noiseStability_le_uniformLpNorm_oneAdd_sq
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f ≤
      uniformLpNorm (1 + ρ) f ^ 2 := by
  let root := Real.sqrt ρ
  have hrootSq : root * root = ρ := by
    dsimp [root]
    exact Real.mul_self_sqrt hρ.1
  have hnorm := pTwoHypercontractivity (n := n) (1 + ρ)
    (by linarith [hρ.1]) (by linarith [hρ.2]) f
  have harg : 1 + ρ - 1 = ρ := by ring
  rw [harg] at hnorm
  change uniformLpNorm 2 (noiseOperator root f) ≤ uniformLpNorm (1 + ρ) f at hnorm
  have hsq := pow_le_pow_left₀
    (uniformLpNorm_nonneg 2 (noiseOperator root f)) hnorm 2
  rw [uniformLpNorm_two_sq_eq_uniformInner] at hsq
  have hinner :
      uniformInner (noiseOperator root f) (noiseOperator root f) =
        noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f := by
    rw [noiseStability_eq_uniformInner_noiseOperator]
    calc
      uniformInner (noiseOperator root f) (noiseOperator root f) =
          uniformInner f (noiseOperator root (noiseOperator root f)) :=
        uniformInner_noiseOperator_left root f (noiseOperator root f)
      _ = uniformInner f (noiseOperator (root * root) f) := by
        rw [noiseOperator_comp]
      _ = uniformInner f (noiseOperator ρ f) := by rw [hrootSq]
  rw [hinner] at hsq
  exact hsq

/-- O'Donnell's Small-Set Expansion Theorem, in noise-stability form. -/
theorem smallSetExpansion
    (f : {−1,1}^[n] → ℝ) (α ρ : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f ≤
      α ^ (2 / (1 + ρ) : ℝ) := by
  have hα : 0 ≤ α := by
    rw [← hmean]
    unfold mean
    exact Finset.expect_nonneg fun x _ ↦ by
      rcases hvalues x with hx | hx <;> simp [hx]
  calc
    noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f ≤
        uniformLpNorm (1 + ρ) f ^ 2 :=
      noiseStability_le_uniformLpNorm_oneAdd_sq ρ hρ f
    _ = (α ^ (1 + ρ)⁻¹) ^ 2 := by
      rw [uniformLpNorm_zeroOne f α (1 + ρ) hvalues hmean (by linarith [hρ.1])]
    _ = α ^ (2 / (1 + ρ) : ℝ) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul hα]
      congr 1
      norm_num
      rw [div_eq_mul_inv, mul_comm]

/-- Small-Set Expansion in joint-event form. -/
theorem smallSetExpansion_event
    (f : {−1,1}^[n] → ℝ) (α ρ : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    pmfEventProbability
        (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
        (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) ≤
      α ^ (2 / (1 + ρ) : ℝ) := by
  have heq :
      pmfEventProbability
          (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
          (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) =
        noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f := by
    unfold pmfEventProbability noiseStability
    apply congrArg (pmfExpectation
      (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩))
    funext xy
    rcases hvalues xy.1 with hx | hx <;>
      rcases hvalues xy.2 with hy | hy <;> simp [hx, hy]
  rw [heq]
  exact smallSetExpansion f α ρ hvalues hmean hρ

/-- Equivalent conditional-probability form of the Small-Set Expansion Theorem. -/
theorem smallSetExpansion_conditional
    (f : {−1,1}^[n] → ℝ) (α ρ : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hα : 0 < α) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    pmfEventProbability
        (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
        (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) / α ≤
      α ^ ((1 - ρ) / (1 + ρ) : ℝ) := by
  apply (div_le_iff₀ hα).2
  have hexp : ((1 - ρ) / (1 + ρ) : ℝ) + 1 = 2 / (1 + ρ) := by
    field_simp [ne_of_gt (by linarith [hρ.1] : 0 < 1 + ρ)]
    ring
  calc
    pmfEventProbability
        (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
        (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) ≤
        α ^ (2 / (1 + ρ) : ℝ) :=
      smallSetExpansion_event f α ρ hvalues hmean hρ
    _ = α ^ ((1 - ρ) / (1 + ρ) : ℝ) * α := by
      rw [← hexp, Real.rpow_add hα, Real.rpow_one]

/-- Exercise 9.13: collision probability of an unbiased finite-valued function. -/
theorem unbiasedLabel_collisionProbability
    (m : ℕ) [NeZero m] (label : {−1,1}^[n] → Fin m)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hunbiased : ∀ j : Fin m,
      uniformProbability (fun x ↦ label x = j) = 1 / (m : ℝ)) :
    pmfEventProbability
        (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
        (fun xy ↦ label xy.1 = label xy.2) ≤
      (1 / (m : ℝ)) ^ ((1 - ρ) / (1 + ρ) : ℝ) := by
  classical
  let α : ℝ := 1 / (m : ℝ)
  let indicator : Fin m → {−1,1}^[n] → ℝ :=
    fun j x ↦ if label x = j then 1 else 0
  have hmpos : (0 : ℝ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hvalues (j : Fin m) (x : {−1,1}^[n]) :
      indicator j x = 0 ∨ indicator j x = 1 := by
    dsimp [indicator]
    split_ifs <;> simp
  have hmean (j : Fin m) : mean (indicator j) = α := by
    change mean (indicator j) = 1 / (m : ℝ)
    rw [← hunbiased j]
    unfold mean uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    rfl
  have hsum :
      pmfEventProbability
          (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
          (fun xy ↦ label xy.1 = label xy.2) =
        ∑ j : Fin m,
          pmfEventProbability
            (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
            (fun xy ↦ label xy.1 = j ∧ label xy.2 = j) := by
    unfold pmfEventProbability
    rw [← pmfExpectation_sum]
    apply congrArg (pmfExpectation
      (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩))
    funext xy
    by_cases heq : label xy.1 = label xy.2
    · rw [if_pos heq]
      rw [Finset.sum_eq_single (label xy.1)]
      · simp [heq]
      · intro j _ hj
        have hnot : ¬ (label xy.1 = j ∧ label xy.2 = j) := by
          rintro ⟨h₁, _⟩
          exact hj h₁.symm
        simp [hnot]
      · simp
    · rw [if_neg heq]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hnot : ¬ (label xy.1 = j ∧ label xy.2 = j) := by
        rintro ⟨h₁, h₂⟩
        exact heq (h₁.trans h₂.symm)
      simp [hnot]
  rw [hsum]
  calc
    (∑ j : Fin m,
        pmfEventProbability
          (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩)
          (fun xy ↦ label xy.1 = j ∧ label xy.2 = j)) ≤
        ∑ _j : Fin m, α ^ (2 / (1 + ρ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hevent (xy : {−1,1}^[n] × {−1,1}^[n]) :
          (indicator j xy.1 = 1 ∧ indicator j xy.2 = 1) ↔
            (label xy.1 = j ∧ label xy.2 = j) := by
        simp [indicator]
      rw [← pmfEventProbability_congr
        (correlatedPairPMF (n := n) ρ ⟨by linarith [hρ.1], hρ.2⟩) hevent]
      exact smallSetExpansion_event (indicator j) α ρ (hvalues j) (hmean j) hρ
    _ = (m : ℝ) * α ^ (2 / (1 + ρ) : ℝ) := by simp
    _ = α ^ ((1 - ρ) / (1 + ρ) : ℝ) := by
      have hm : (m : ℝ) = α⁻¹ := by
        dsimp [α]
        field_simp
      rw [hm, ← Real.rpow_neg_one]
      rw [← Real.rpow_add hαpos]
      congr 1
      field_simp [ne_of_gt (by linarith [hρ.1] : 0 < 1 + ρ)]
      ring
    _ = (1 / (m : ℝ)) ^ ((1 - ρ) / (1 + ρ) : ℝ) := rfl

private theorem abs_discreteDerivative_toReal_eq_pivotalIndicator
    (f : BooleanFunction n) (i : Fin n) (x : {−1,1}^[n]) :
    |discreteDerivative i f.toReal x| = pivotalIndicator f i x := by
  by_cases hpiv : IsPivotal f i x
  · have hsq : discreteDerivative i f.toReal x ^ 2 = 1 := by
      simpa [pivotalIndicator, hpiv] using
        sq_discreteDerivative_toReal_eq_pivotalIndicator f i x
    have habsSq : |discreteDerivative i f.toReal x| ^ 2 = 1 := by
      rw [sq_abs, hsq]
    rw [pivotalIndicator, if_pos hpiv]
    nlinarith [abs_nonneg (discreteDerivative i f.toReal x)]
  · have hsq : discreteDerivative i f.toReal x ^ 2 = 0 := by
      simpa [pivotalIndicator, hpiv] using
        sq_discreteDerivative_toReal_eq_pivotalIndicator f i x
    have hzero : discreteDerivative i f.toReal x = 0 := sq_eq_zero_iff.mp hsq
    simp [pivotalIndicator, hpiv, hzero]

/-- O'Donnell, Corollary 9.25: general stable-influence bound. -/
theorem stableInfluence_le_booleanInfluence_rpow
    (f : BooleanFunction n) (i : Fin n)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    stableInfluence ρ f.toReal i ≤
      (booleanInfluence f i) ^ (2 / (1 + ρ) : ℝ) := by
  let D : {−1,1}^[n] → ℝ := discreteDerivative i f.toReal
  let h : {−1,1}^[n] → ℝ := pivotalIndicator f i
  have hvalues (x : {−1,1}^[n]) : h x = 0 ∨ h x = 1 := by
    dsimp [h, pivotalIndicator]
    split_ifs <;> simp
  have hmean : mean h = booleanInfluence f i := by
    rw [booleanInfluence_eq_influence_toReal]
    unfold mean influence
    apply Finset.expect_congr rfl
    intro x _
    exact (sq_discreteDerivative_toReal_eq_pivotalIndicator f i x).symm
  have habs (x : {−1,1}^[n]) : |D x| = h x := by
    exact abs_discreteDerivative_toReal_eq_pivotalIndicator f i x
  have hdom :
      noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ D ≤
        noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ h := by
    unfold noiseStability
    apply pmfExpectation_mono
    intro xy
    calc
      D xy.1 * D xy.2 ≤ |D xy.1 * D xy.2| := le_abs_self _
      _ = h xy.1 * h xy.2 := by rw [abs_mul, habs, habs]
  rw [stableInfluence_eq_noiseStability_discreteDerivative ρ hρ f.toReal i]
  exact hdom.trans
    (smallSetExpansion h (booleanInfluence f i) ρ hvalues hmean hρ)

/-! ## Sharp level one -/

private theorem fourierWeightAtLevel_one_le_variance
    (f : {−1,1}^[n] → ℝ) :
    fourierWeightAtLevel 1 f ≤ variance f := by
  rw [fourierWeightAtLevel, (variance_eq_sum_sq_fourierCoeff f).2]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro hzero
    subst S
    norm_num at hS
  · intro S _ _
    exact sq_nonneg (fourierCoeff f S)

/-- The sharp level-one inequality in the book, for every zero-one density. -/
theorem levelOneInequality_sharp
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α) :
    fourierWeightAtLevel 1 f ≤ 2 * α ^ 2 * Real.log (1 / α) := by
  have hαnonneg : 0 ≤ α := by
    rw [← hmean]
    unfold mean
    exact Finset.expect_nonneg fun x _ ↦ by
      rcases hvalues x with hx | hx <;> simp [hx]
  have hαle : α ≤ 1 := by
    rw [← hmean]
    unfold mean
    rw [← (show (𝔼 _ : {−1,1}^[n], (1 : ℝ)) = 1 by simp)]
    apply Finset.expect_le_expect
    intro x _
    rcases hvalues x with hx | hx <;> simp [hx]
  by_cases hαzero : α = 0
  · rw [sharpLevelOneInequality_eq_zero f
      (fun x ↦ by
        rcases hvalues x with hx | hx <;> simp [hx])
      (by simpa [hαzero] using hmean), hαzero]
    norm_num
  have hαpos : 0 < α := lt_of_le_of_ne hαnonneg (Ne.symm hαzero)
  by_cases hhalf : α ≤ 1 / 2
  · exact sharpLevelOneInequality f
      (fun x ↦ by
        rcases hvalues x with hx | hx <;> simp [hx])
      hmean hαpos hhalf
  · have hhalf' : 1 / 2 ≤ α := (not_le.mp hhalf).le
    have hsecond : (𝔼 x, f x ^ 2) = α := by
      rw [← hmean]
      unfold mean
      apply Finset.expect_congr rfl
      intro x _
      rcases hvalues x with hx | hx <;> simp [hx]
    have hvar : variance f = α - α ^ 2 := by
      rw [(variance_eq_sum_sq_fourierCoeff f).1, hsecond, hmean]
    have hlog : 1 - α ≤ Real.log (1 / α) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos hαpos]
    calc
      fourierWeightAtLevel 1 f ≤ variance f :=
        fourierWeightAtLevel_one_le_variance f
      _ = α * (1 - α) := by rw [hvar]; ring
      _ ≤ 2 * α ^ 2 * (1 - α) := by
        have hnonneg : 0 ≤ 1 - α := sub_nonneg.mpr hαle
        nlinarith [mul_nonneg hαpos.le hnonneg]
      _ ≤ 2 * α ^ 2 * Real.log (1 / α) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

/-! ## Level-`k` inequalities -/

/-- Low-degree Fourier mass is controlled by noise stability at every positive correlation. -/
theorem rho_pow_mul_fourierWeightAtMost_le_noiseStability
    (k : ℕ) (f : {−1,1}^[n] → ℝ)
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    ρ ^ k * fourierWeightAtMost k f ≤
      noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f := by
  rw [noiseStability_eq_sum_rho_pow_mul_sq_fourierCoeff]
  unfold fourierWeightAtMost fourierWeight
  rw [Finset.mul_sum]
  calc
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k),
        ρ ^ k * fourierCoeff f S ^ 2) ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k),
          ρ ^ S.card * fourierCoeff f S ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_of_le_one hρ.1.le hρ.2 (Finset.mem_filter.mp hS).2
    _ ≤ ∑ S, ρ ^ S.card * fourierCoeff f S ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro S _ _
      exact mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _)

/-- Direct small-set bound on low-degree mass at an arbitrary positive correlation. -/
theorem fourierWeightAtMost_le_invPow_mul_rpow
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (α ρ : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    fourierWeightAtMost k f ≤
      (ρ⁻¹) ^ k * α ^ (2 / (1 + ρ) : ℝ) := by
  have hlow := rho_pow_mul_fourierWeightAtMost_le_noiseStability k f ρ hρ
  have hstab := smallSetExpansion f α ρ hvalues hmean ⟨hρ.1.le, hρ.2⟩
  have hmain : ρ ^ k * fourierWeightAtMost k f ≤
      α ^ (2 / (1 + ρ) : ℝ) := hlow.trans hstab
  calc
    fourierWeightAtMost k f = (ρ⁻¹) ^ k *
        (ρ ^ k * fourierWeightAtMost k f) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.1.ne', one_pow, one_mul]
    _ ≤ (ρ⁻¹) ^ k * α ^ (2 / (1 + ρ) : ℝ) :=
      mul_le_mul_of_nonneg_left hmain (pow_nonneg (inv_nonneg.mpr hρ.1.le) _)

/-- O'Donnell's Level-`k` Inequalities with the explicit book constant. -/
theorem levelKInequality
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (k : ℕ) (hkpos : 0 < k)
    (hk : (k : ℝ) ≤ 2 * Real.log (1 / α)) :
    fourierWeightAtMost k f ≤
      ((2 * Real.exp 1 / (k : ℝ)) * Real.log (1 / α)) ^ k * α ^ 2 := by
  let K : ℝ := k
  let L : ℝ := Real.log (1 / α)
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hkpos
  have hL : 0 < L := by
    dsimp [K, L] at hk ⊢
    nlinarith
  have hαnonneg : 0 ≤ α := by
    rw [← hmean]
    unfold mean
    exact Finset.expect_nonneg fun x _ ↦ by
      rcases hvalues x with hx | hx <;> simp [hx]
  have hαle : α ≤ 1 := by
    rw [← hmean]
    unfold mean
    rw [← (show (𝔼 _ : {−1,1}^[n], (1 : ℝ)) = 1 by simp)]
    apply Finset.expect_le_expect
    intro x _
    rcases hvalues x with hx | hx <;> simp [hx]
  have hαpos : 0 < α := by
    apply lt_of_le_of_ne hαnonneg
    intro hzero
    have hzero' : α = 0 := hzero.symm
    have : L = 0 := by simp [L, hzero']
    linarith
  let ρ : ℝ := K / (2 * L)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρle : ρ ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * L)).2
    simpa [K, L] using hk
  have hraw := fourierWeightAtMost_le_invPow_mul_rpow
    k f α ρ hvalues hmean ⟨hρpos, hρle⟩
  have hexponents : 2 * (1 - ρ) ≤ 2 / (1 + ρ) := by
    have hden : 0 < 1 + ρ := by linarith
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg ρ]
  have hsmall : α ^ (2 / (1 + ρ) : ℝ) ≤ α ^ (2 * (1 - ρ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hαpos hαle hexponents
  have hbound : fourierWeightAtMost k f ≤
      (ρ⁻¹) ^ k * α ^ (2 * (1 - ρ) : ℝ) :=
    hraw.trans (mul_le_mul_of_nonneg_left hsmall
      (pow_nonneg (inv_nonneg.mpr hρpos.le) _))
  have hρinv : ρ⁻¹ = 2 * L / K := by
    dsimp [ρ]
    field_simp [hK.ne', hL.ne']
  have hlog : Real.log α = -L := by
    dsimp [L]
    rw [one_div, Real.log_inv]
    ring
  have hexpK : Real.log α * (-2 * ρ) = K := by
    rw [hlog]
    dsimp [ρ]
    field_simp [hL.ne']
  have halpha : α ^ (2 * (1 - ρ) : ℝ) = α ^ 2 * Real.exp K := by
    have hdecomp : (2 * (1 - ρ) : ℝ) = 2 + (-2 * ρ) := by ring
    rw [hdecomp, Real.rpow_add hαpos, Real.rpow_two]
    rw [Real.rpow_def_of_pos hαpos, hexpK]
  have hexpNat : Real.exp K = Real.exp 1 ^ k := by
    dsimp [K]
    simpa only [mul_one] using Real.exp_nat_mul 1 k
  calc
    fourierWeightAtMost k f ≤
        (ρ⁻¹) ^ k * α ^ (2 * (1 - ρ) : ℝ) := hbound
    _ = (2 * L / K) ^ k * (α ^ 2 * Real.exp K) := by rw [hρinv, halpha]
    _ = ((2 * Real.exp 1 / K) * L) ^ k * α ^ 2 := by
      rw [hexpNat]
      rw [show (2 * L / K) ^ k * (α ^ 2 * Real.exp 1 ^ k) =
        ((2 * L / K) ^ k * Real.exp 1 ^ k) * α ^ 2 by ring]
      rw [← mul_pow]
      congr 1
      field_simp [hK.ne']
    _ = ((2 * Real.exp 1 / (k : ℝ)) * Real.log (1 / α)) ^ k * α ^ 2 := rfl

/-- Exercise 9.18's spectral first step. -/
theorem rho_mul_fourierWeightAtLevel_one_le_stability_sub_mean_sq
    (f : {−1,1}^[n] → ℝ) (ρ : ℝ) (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    ρ * fourierWeightAtLevel 1 f ≤
      noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f - mean f ^ 2 := by
  let term : Finset (Fin n) → ℝ := fun S ↦
    ρ ^ S.card * fourierCoeff f S ^ 2
  have hsum :
      noiseStability ρ ⟨by linarith [hρ.1], hρ.2⟩ f =
        term ∅ + ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))), term S := by
    rw [noiseStability_eq_sum_rho_pow_mul_sq_fourierCoeff]
    change (∑ S, term S) = _
    calc
      (∑ S, term S) =
          (∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))), term S) + term ∅ :=
        (Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin n))) term
          (Finset.mem_univ ∅)).symm
      _ = term ∅ + ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))), term S :=
        add_comm _ _
  have hempty : term ∅ = mean f ^ 2 := by
    simp [term, mean_eq_fourierCoeff_empty]
  rw [hsum, hempty, add_sub_cancel_left]
  unfold fourierWeightAtLevel fourierWeight
  rw [Finset.mul_sum]
  calc
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 1),
        ρ * fourierCoeff f S ^ 2) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = 1),
          term S := by
      apply Finset.sum_congr rfl
      intro S hS
      have hcard := (Finset.mem_filter.mp hS).2
      simp [term, hcard]
    _ ≤ ∑ S ∈ (Finset.univ.erase (∅ : Finset (Fin n))), term S := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hzero
        subst S
        norm_num at hS
      · intro S _ _
        exact mul_nonneg (pow_nonneg hρ.1.le _) (sq_nonneg _)

/-- Exercise 9.18's parameterized level-one bound. -/
theorem levelOneInequality_parameterized
    (f : {−1,1}^[n] → ℝ) (α ρ : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hρ : ρ ∈ Set.Ioc (0 : ℝ) 1) :
    fourierWeightAtLevel 1 f ≤
      ρ⁻¹ * (α ^ (2 / (1 + ρ) : ℝ) - α ^ 2) := by
  have hspectral := rho_mul_fourierWeightAtLevel_one_le_stability_sub_mean_sq f ρ hρ
  have hsmall := smallSetExpansion f α ρ hvalues hmean ⟨hρ.1.le, hρ.2⟩
  have hmain : ρ * fourierWeightAtLevel 1 f ≤
      α ^ (2 / (1 + ρ) : ℝ) - α ^ 2 := by
    rw [hmean] at hspectral
    exact hspectral.trans (sub_le_sub_right hsmall _)
  calc
    fourierWeightAtLevel 1 f = ρ⁻¹ * (ρ * fourierWeightAtLevel 1 f) := by
      field_simp [hρ.1.ne']
    _ ≤ ρ⁻¹ * (α ^ (2 / (1 + ρ) : ℝ) - α ^ 2) :=
      mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hρ.1.le)

/-! ## Low-degree tails -/

/-- Markov plus Theorem 9.21, with a free moment parameter. -/
theorem lowDegree_tail_bound_parameter
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hdegree : fourierDegree f ≤ k)
    (q t : ℝ) (hq : 2 ≤ q) (ht : 0 < t)
    (hnorm : 0 < uniformLpNorm 2 f) :
    uniformProbability (fun x ↦ t * uniformLpNorm 2 f ≤ |f x|) ≤
      (q ^ ((k : ℝ) / 2) / t) ^ q := by
  classical
  let N := uniformLpNorm 2 f
  let C := q ^ ((k : ℝ) / 2)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_two hq
  have hC : 0 ≤ C := Real.rpow_nonneg hqpos.le _
  have hcoef : Real.sqrt (q - 1) ^ k ≤ C := by
    calc
      Real.sqrt (q - 1) ^ k ≤ Real.sqrt q ^ k := by
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) k
      _ = q ^ ((k : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
        rw [← Real.rpow_mul hqpos.le]
        congr 1
        ring
  have hqnorm : uniformLpNorm q f ≤ C * N := by
    exact (lowDegree_uniformLpNorm_le q hq f k hdegree).trans
      (mul_le_mul_of_nonneg_right hcoef (uniformLpNorm_nonneg 2 f))
  let Y : {−1,1}^[n] → ℝ := fun x ↦ |f x| ^ q
  let a : ℝ := (t * N) ^ q
  have ha : 0 < a := Real.rpow_pos_of_pos (mul_pos ht hnorm) q
  have hevent (x : {−1,1}^[n]) : a ≤ Y x ↔ t * N ≤ |f x| := by
    exact Real.rpow_le_rpow_iff (mul_nonneg ht.le hnorm.le) (abs_nonneg _) hqpos
  have hmarkov := pmfEventProbability_le_expectation_div
    (uniformPMF ({−1,1}^[n])) Y
    (fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) q) a ha
  rw [pmfEventProbability_congr (uniformPMF ({−1,1}^[n])) hevent,
    pmfEventProbability_uniformPMF_eq_uniformProbability] at hmarkov
  have hmoment : pmfExpectation (uniformPMF ({−1,1}^[n])) Y =
      uniformLpNorm q f ^ q := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    exact (uniformLpNorm_rpow q hqpos f).symm
  rw [hmoment] at hmarkov
  have hpow : uniformLpNorm q f ^ q ≤ (C * N) ^ q :=
    Real.rpow_le_rpow (uniformLpNorm_nonneg q f) hqnorm hqpos.le
  calc
    uniformProbability (fun x ↦ t * uniformLpNorm 2 f ≤ |f x|) =
        uniformProbability (fun x ↦ t * N ≤ |f x|) := rfl
    _ ≤ uniformLpNorm q f ^ q / a := hmarkov
    _ ≤ (C * N) ^ q / a :=
      div_le_div_of_nonneg_right hpow ha.le
    _ = (C / t) ^ q := by
      dsimp [a]
      rw [Real.mul_rpow hC hnorm.le, Real.mul_rpow ht.le hnorm.le]
      rw [Real.div_rpow hC ht.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hnorm q)]
    _ = (q ^ ((k : ℝ) / 2) / t) ^ q := rfl

/-- O'Donnell, Theorem 9.23, with the necessary nonzero-function condition made explicit for
the book's non-strict tail event. -/
theorem lowDegree_tail_bound
    (f : {−1,1}^[n] → ℝ) (k : ℕ) (hk : 0 < k)
    (hdegree : fourierDegree f ≤ k)
    (t : ℝ)
    (ht : (2 * Real.exp 1) ^ ((k : ℝ) / 2) ≤ t)
    (hnorm : 0 < uniformLpNorm 2 f) :
    uniformProbability (fun x ↦ t * uniformLpNorm 2 f ≤ |f x|) ≤
      Real.exp (-(k : ℝ) / (2 * Real.exp 1) * t ^ (2 / (k : ℝ))) := by
  let K : ℝ := k
  let E : ℝ := Real.exp 1
  let u : ℝ := t ^ (2 / K)
  let q : ℝ := u / E
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast hk
  have hE : 0 < E := Real.exp_pos 1
  have hthresholdPos : 0 < (2 * E) ^ (K / 2) :=
    Real.rpow_pos_of_pos (mul_pos (by norm_num) hE) _
  have htpos : 0 < t := hthresholdPos.trans_le (by simpa [K, E] using ht)
  have huPos : 0 < u := Real.rpow_pos_of_pos htpos _
  have hcancel : (K / 2) * (2 / K) = 1 := by field_simp
  have huLower : 2 * E ≤ u := by
    calc
      2 * E = (2 * E) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (2 * E) ^ ((K / 2) * (2 / K)) := by rw [hcancel]
      _ = ((2 * E) ^ (K / 2)) ^ (2 / K) :=
        Real.rpow_mul (mul_pos (by norm_num) hE).le (K / 2) (2 / K)
      _ ≤ t ^ (2 / K) :=
        Real.rpow_le_rpow hthresholdPos.le (by simpa [K, E] using ht)
          (by positivity)
      _ = u := rfl
  have hq : 2 ≤ q := by
    dsimp [q]
    exact (le_div_iff₀ hE).2 (by simpa [mul_comm] using huLower)
  have hparam := lowDegree_tail_bound_parameter f k hdegree q t hq htpos hnorm
  have huPow : u ^ (K / 2) = t := by
    dsimp [u]
    calc
      (t ^ (2 / K)) ^ (K / 2) = t ^ ((2 / K) * (K / 2)) :=
        (Real.rpow_mul htpos.le (2 / K) (K / 2)).symm
      _ = t ^ (1 : ℝ) := by
        congr 1
        field_simp
      _ = t := Real.rpow_one t
  have hqPow : q ^ (K / 2) = t / Real.exp (K / 2) := by
    dsimp [q, E]
    rw [Real.div_rpow huPos.le (Real.exp_pos 1).le, huPow,
      Real.exp_one_rpow]
  have hratio : q ^ (K / 2) / t = Real.exp (-K / 2) := by
    rw [hqPow]
    calc
      t / Real.exp (K / 2) / t = (Real.exp (K / 2))⁻¹ := by
        field_simp [htpos.ne', (Real.exp_pos (K / 2)).ne']
      _ = Real.exp (-(K / 2)) := (Real.exp_neg (K / 2)).symm
      _ = Real.exp (-K / 2) := by
        congr 1
        ring
  calc
    uniformProbability (fun x ↦ t * uniformLpNorm 2 f ≤ |f x|) ≤
        (q ^ (K / 2) / t) ^ q := by simpa [K] using hparam
    _ = (Real.exp (-K / 2)) ^ q := by rw [hratio]
    _ = Real.exp ((-K / 2) * q) := by rw [← Real.exp_mul]
    _ = Real.exp (-K / (2 * E) * u) := by
      congr 1
      dsimp [q]
      field_simp [hE.ne']
    _ = Real.exp (-(k : ℝ) / (2 * Real.exp 1) * t ^ (2 / (k : ℝ))) := rfl

end FABL
