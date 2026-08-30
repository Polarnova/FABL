/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.HypercontractivityExercises
import FABL.Chapter08.ProductLpInequalities

/-!
# Noise-operator hypercontractivity exercises

Book items: Exercises 9.16, 9.17, 9.22, 9.23, and 9.35, together with the
last-coordinate, semigroup, interpolation, and finite-norm support lemmas used in their proofs.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real

namespace FABL

variable {n : ℕ}

/-! ## Last-coordinate decomposition: Exercise 9.16 -/

/-- Uniform expectation splits into the first `n` signs and the last sign. -/
theorem expect_snoc
    (f : {−1,1}^[n + 1] → ℝ) :
    (𝔼 z, f z) = 𝔼 x : {−1,1}^[n], 𝔼 a : Sign, f (Fin.snoc x a) := by
  rw [← Fintype.expect_equiv (finSnocEquiv n Sign)
    (fun z : ({−1,1}^[n] × Sign) ↦ f (finSnocEquiv n Sign z)) f (fun _ ↦ rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

/-- A finite independent-product expectation splits off its last coordinate. -/
theorem pmfExpectation_independentProductPMF_succ
    {Ω : Type*} [Fintype Ω] (n : ℕ)
    (p : Fin (n + 1) → PMF Ω) (f : (Fin (n + 1) → Ω) → ℝ) :
    pmfExpectation (independentProductPMF p) f =
      pmfExpectation (p (Fin.last n)) (fun a ↦
        pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.castSucc))
          (fun x ↦ f (Fin.snoc x a))) := by
  classical
  unfold pmfExpectation
  rw [show (∑ v : Fin (n + 1) → Ω,
      (independentProductPMF p v).toReal * f v) =
      ∑ z : (Fin n → Ω) × Ω,
        (independentProductPMF p (finSnocEquiv n Ω z)).toReal *
          f (finSnocEquiv n Ω z) by
    exact ((finSnocEquiv n Ω).sum_comp
      (fun v ↦ (independentProductPMF p v).toReal * f v)).symm]
  rw [Fintype.sum_prod_type]
  simp only [finSnocEquiv_apply, independentProductPMF_apply,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    ENNReal.toReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ x, (∏ i, p i.castSucc (x i)).toReal *
        (p (Fin.last n) a).toReal * f (Fin.snoc x a)) =
        ∑ x, (p (Fin.last n) a).toReal *
          ((∏ i, p i.castSucc (x i)).toReal * f (Fin.snoc x a)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (p (Fin.last n) a).toReal *
        ∑ x, (∏ i, p i.castSucc (x i)).toReal * f (Fin.snoc x a) :=
      (Finset.mul_sum _ _ _).symm

/-- The part of a function even in its last coordinate. -/
noncomputable def lastEvenPart (f : {−1,1}^[n + 1] → ℝ) :
    {−1,1}^[n] → ℝ :=
  fun x ↦ (f (Fin.snoc x 1) + f (Fin.snoc x (-1))) / 2

/-- The derivative of a function in its last coordinate. -/
noncomputable def lastOddPart (f : {−1,1}^[n + 1] → ℝ) :
    {−1,1}^[n] → ℝ :=
  fun x ↦ (f (Fin.snoc x 1) - f (Fin.snoc x (-1))) / 2

/-- Reconstruction from the last-coordinate even part and derivative. -/
theorem lastCoordinate_reconstruct
    (f : {−1,1}^[n + 1] → ℝ) (x : {−1,1}^[n]) (a : Sign) :
    f (Fin.snoc x a) = lastEvenPart f x + lastOddPart f x * signValue a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    simp [lastEvenPart, lastOddPart, signValue] <;> ring

/-- Product noise respects the last-coordinate even/derivative decomposition. -/
theorem noiseOperator_snoc
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : {−1,1}^[n + 1] → ℝ) (x : {−1,1}^[n]) (a : Sign) :
    noiseOperator ρ f (Fin.snoc x a) =
      noiseOperator ρ (lastEvenPart f) x +
        ρ * signValue a * noiseOperator ρ (lastOddPart f) x := by
  rw [noiseOperator_apply_eq_pmfExpectation ρ hρ, noiseKernel]
  rw [pmfExpectation_independentProductPMF_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp_rw [lastCoordinate_reconstruct]
  simp_rw [pmfExpectation_add, pmfExpectation_mul_const]
  rw [pmfExpectation_const, pmfExpectation_const_mul,
    pmfExpectation_coordinateNoisePMF_signValue]
  change pmfExpectation (noiseKernel ρ hρ x) (lastEvenPart f) +
      pmfExpectation (noiseKernel ρ hρ x) (lastOddPart f) *
        (ρ * signValue a) = _
  rw [← noiseOperator_apply_eq_pmfExpectation ρ hρ,
    ← noiseOperator_apply_eq_pmfExpectation ρ hρ]
  ring

/-- The `L^q` norm of the fiber obtained by fixing the first `n` signs. -/
noncomputable def lastFiberLpNorm
    (q : ℝ) (f : {−1,1}^[n + 1] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ uniformLpNorm q fun a : Sign ↦ f (Fin.snoc x a)

/-- Fubini for equal exponents: the cube `L^q` norm is the `L^q` norm of its
last-coordinate fiber norms. -/
theorem uniformLpNorm_eq_lastFiberLpNorm
    (q : ℝ) (hq : 0 < q) (f : {−1,1}^[n + 1] → ℝ) :
    uniformLpNorm q f = uniformLpNorm q (lastFiberLpNorm q f) := by
  unfold uniformLpNorm
  apply congrArg (fun z : ℝ ↦ z ^ q⁻¹)
  rw [expect_snoc]
  apply Finset.expect_congr rfl
  intro x _
  rw [show |lastFiberLpNorm q f x| = lastFiberLpNorm q f x by
    exact abs_of_nonneg (uniformLpNorm_nonneg q _)]
  exact (uniformLpNorm_rpow q hq (fun a : Sign ↦ f (Fin.snoc x a))).symm

/-- Pointwise domination of absolute values implies domination of every positive finite
uniform `L^q` norm. -/
theorem uniformLpNorm_le_of_abs_le
    {Ω : Type*} [Fintype Ω]
    (q : ℝ) (hq : 0 < q) (f g : Ω → ℝ)
    (hfg : ∀ x, |f x| ≤ |g x|) :
    uniformLpNorm q f ≤ uniformLpNorm q g := by
  unfold uniformLpNorm
  apply Real.rpow_le_rpow
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) q)
  · apply Finset.expect_le_expect
    intro x _
    exact Real.rpow_le_rpow (abs_nonneg (f x)) (hfg x) hq.le
  · exact inv_nonneg.mpr hq.le

/-- Parseval in the last-coordinate even/derivative decomposition. -/
theorem uniformLpNorm_two_lastParts_sq
    (f : {−1,1}^[n + 1] → ℝ) :
    uniformLpNorm 2 f ^ 2 =
      uniformLpNorm 2 (lastEvenPart f) ^ 2 +
        uniformLpNorm 2 (lastOddPart f) ^ 2 := by
  rw [uniformLpNorm_two_sq_eq_expect_sq,
    uniformLpNorm_two_sq_eq_expect_sq,
    uniformLpNorm_two_sq_eq_expect_sq, expect_snoc]
  calc
    (𝔼 x : {−1,1}^[n], 𝔼 a : Sign, f (Fin.snoc x a) ^ 2) =
        𝔼 x : {−1,1}^[n],
          ((lastEvenPart f x) ^ 2 + (lastOddPart f x) ^ 2) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Fintype.expect_eq_sum_div_card]
      norm_num [lastCoordinate_reconstruct, signValue]
      ring
    _ = (𝔼 x : {−1,1}^[n], (lastEvenPart f x) ^ 2) +
        𝔼 x : {−1,1}^[n], (lastOddPart f x) ^ 2 := by
      rw [Finset.expect_add_distrib]

/-- The square of the `L^q` norm of a pointwise square root is the `L^(q/2)` norm
of the underlying nonnegative function. -/
theorem uniformLpNorm_sqrt_sq
    {Ω : Type*} [Fintype Ω]
    (q : ℝ) (hq : 0 < q) (H : Ω → ℝ) (hH : ∀ x, 0 ≤ H x) :
    uniformLpNorm q (fun x ↦ Real.sqrt (H x)) ^ 2 =
      uniformLpNorm (q / 2) H := by
  have hpower := uniformLpNorm_abs_rpow q 2 hq (by norm_num) (fun x ↦ Real.sqrt (H x))
  calc
    uniformLpNorm q (fun x ↦ Real.sqrt (H x)) ^ 2 =
        uniformLpNorm (q / 2)
          (fun x ↦ |Real.sqrt (H x)| ^ (2 : ℝ)) := by
      simpa [Real.rpow_two] using hpower.symm
    _ = uniformLpNorm (q / 2) H := by
      congr 1
      funext x
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
        Real.sq_sqrt (hH x)]

/-- The one-bit `(2,q)` endpoint, including `q = 2`. -/
theorem oneBit_twoQ_sharp_of_two_le
    (q : ℝ) (hq : 2 ≤ q) (a b : ℝ) :
    uniformLpNorm q
        (fun x : Sign ↦ a + (1 / Real.sqrt (q - 1)) * b * signValue x) ≤
      Real.sqrt (a ^ 2 + b ^ 2) := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · norm_num [uniformLpNorm_two_affineSign]
  · simpa [uniformLpNorm_two_affineSign] using oneBit_twoQ_sharp q a b hq

/-- Squaring a function changes its norm exponent from `q` to `q/2`. -/
theorem uniformLpNorm_sq
    {Ω : Type*} [Fintype Ω]
    (q : ℝ) (hq : 0 < q) (f : Ω → ℝ) :
    uniformLpNorm (q / 2) (fun x ↦ f x ^ 2) = uniformLpNorm q f ^ 2 := by
  have hpower := uniformLpNorm_abs_rpow q 2 hq (by norm_num) f
  simpa [Real.rpow_two, sq_abs] using hpower

/-- The positive finite-exponent norm of a constant on a nonempty finite space. -/
theorem uniformLpNorm_const
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (q : ℝ) (hq : 0 < q) (c : ℝ) :
    uniformLpNorm q (fun _ : Ω ↦ c) = |c| := by
  calc
    uniformLpNorm q (fun _ : Ω ↦ c) =
        uniformLpNorm q (fun x : Ω ↦ c * (1 : ℝ)) := by simp
    _ = |c| * uniformLpNorm q (fun _ : Ω ↦ (1 : ℝ)) :=
      uniformLpNorm_const_mul q c _ hq
    _ = |c| := by
      unfold uniformLpNorm
      simp

/-- The complete last-coordinate norm chain in Exercise 9.16.  The two hypotheses are
exactly the induction hypotheses for the even part and the last derivative. -/
theorem twoQHypercontractivity_lastCoordinate_step
    (q : ℝ) (hq : 2 ≤ q) (f : {−1,1}^[n + 1] → ℝ)
    (hEven : uniformLpNorm q
        (noiseOperator (1 / Real.sqrt (q - 1)) (lastEvenPart f)) ≤
      uniformLpNorm 2 (lastEvenPart f))
    (hOdd : uniformLpNorm q
        (noiseOperator (1 / Real.sqrt (q - 1)) (lastOddPart f)) ≤
      uniformLpNorm 2 (lastOddPart f)) :
    uniformLpNorm q
        (noiseOperator (1 / Real.sqrt (q - 1)) f) ≤
      uniformLpNorm 2 f := by
  let ρ : ℝ := 1 / Real.sqrt (q - 1)
  let A : {−1,1}^[n] → ℝ := noiseOperator ρ (lastEvenPart f)
  let B : {−1,1}^[n] → ℝ := noiseOperator ρ (lastOddPart f)
  let H : {−1,1}^[n] → ℝ := fun x ↦ A x ^ 2 + B x ^ 2
  have hqpos : 0 < q := by linarith
  have hrootPos : 0 < Real.sqrt (q - 1) := Real.sqrt_pos.2 (by linarith)
  have hrootOne : 1 ≤ Real.sqrt (q - 1) := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    exact (div_le_one hrootPos).2 hrootOne
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
  have hH (x : {−1,1}^[n]) : 0 ≤ H x := by
    dsimp [H]
    positivity
  have hfiber (x : {−1,1}^[n]) :
      lastFiberLpNorm q (noiseOperator ρ f) x ≤ Real.sqrt (H x) := by
    unfold lastFiberLpNorm
    have hfun :
        (fun a : Sign ↦ noiseOperator ρ f (Fin.snoc x a)) =
          fun a : Sign ↦ A x + ρ * B x * signValue a := by
      funext a
      rw [noiseOperator_snoc ρ hρ f x a]
      dsimp [A, B]
      ring
    rw [hfun]
    exact oneBit_twoQ_sharp_of_two_le q hq (A x) (B x)
  have hfirst : uniformLpNorm q (noiseOperator ρ f) ≤
      uniformLpNorm q (fun x ↦ Real.sqrt (H x)) := by
    rw [uniformLpNorm_eq_lastFiberLpNorm q hqpos]
    apply uniformLpNorm_le_of_abs_le q hqpos
    intro x
    have hfiberNonneg : 0 ≤ lastFiberLpNorm q (noiseOperator ρ f) x := by
      unfold lastFiberLpNorm
      exact uniformLpNorm_nonneg q _
    rw [abs_of_nonneg hfiberNonneg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hfiber x
  have hfirstSq : uniformLpNorm q (noiseOperator ρ f) ^ 2 ≤
      uniformLpNorm q (fun x ↦ Real.sqrt (H x)) ^ 2 :=
    pow_le_pow_left₀ (uniformLpNorm_nonneg q _) hfirst 2
  have hMinkowski : uniformLpNorm (q / 2) H ≤
      uniformLpNorm (q / 2) (fun x ↦ A x ^ 2) +
        uniformLpNorm (q / 2) (fun x ↦ B x ^ 2) := by
    dsimp [H]
    exact uniformLpNorm_add_le (q / 2) (by linarith) _ _
  have hEvenSq : uniformLpNorm q A ^ 2 ≤
      uniformLpNorm 2 (lastEvenPart f) ^ 2 := by
    apply pow_le_pow_left₀ (uniformLpNorm_nonneg q A)
    simpa [A, ρ] using hEven
  have hOddSq : uniformLpNorm q B ^ 2 ≤
      uniformLpNorm 2 (lastOddPart f) ^ 2 := by
    apply pow_le_pow_left₀ (uniformLpNorm_nonneg q B)
    simpa [B, ρ] using hOdd
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 2 f)
  calc
    uniformLpNorm q (noiseOperator ρ f) ^ 2 ≤
        uniformLpNorm q (fun x ↦ Real.sqrt (H x)) ^ 2 := hfirstSq
    _ = uniformLpNorm (q / 2) H :=
      uniformLpNorm_sqrt_sq q hqpos H hH
    _ ≤ uniformLpNorm (q / 2) (fun x ↦ A x ^ 2) +
        uniformLpNorm (q / 2) (fun x ↦ B x ^ 2) := hMinkowski
    _ = uniformLpNorm q A ^ 2 + uniformLpNorm q B ^ 2 := by
      rw [uniformLpNorm_sq q hqpos A, uniformLpNorm_sq q hqpos B]
    _ ≤ uniformLpNorm 2 (lastEvenPart f) ^ 2 +
        uniformLpNorm 2 (lastOddPart f) ^ 2 := add_le_add hEvenSq hOddSq
    _ = uniformLpNorm 2 f ^ 2 := (uniformLpNorm_two_lastParts_sq f).symm

/-- Exercise 9.16: the `n`-bit `(2,q)` theorem proved directly by induction on the
last-coordinate derivative decomposition. -/
theorem twoQHypercontractivity_by_lastCoordinate
    (q : ℝ) (hq : 2 ≤ q) :
    ∀ (m : ℕ) (f : {−1,1}^[m] → ℝ),
      uniformLpNorm q
          (noiseOperator (1 / Real.sqrt (q - 1)) f) ≤
        uniformLpNorm 2 f := by
  intro m
  induction m with
  | zero =>
      intro f
      let ρ : ℝ := 1 / Real.sqrt (q - 1)
      have hrootPos : 0 < Real.sqrt (q - 1) := Real.sqrt_pos.2 (by linarith)
      have hrootOne : 1 ≤ Real.sqrt (q - 1) := by
        exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
      have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
      have hρ1 : ρ ≤ 1 := by
        dsimp [ρ]
        exact (div_le_one hrootPos).2 hrootOne
      have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hρ1⟩
      have hnoise : noiseOperator ρ f = f := by
        funext x
        rw [noiseOperator_apply_eq_pmfExpectation ρ hρ]
        have hfconst : f = fun _ ↦ f x := by
          funext y
          exact congrArg f (Subsingleton.elim y x)
        rw [hfconst, pmfExpectation_const]
      change uniformLpNorm q (noiseOperator ρ f) ≤ uniformLpNorm 2 f
      rw [hnoise]
      have hfconst : f = fun _ ↦ f Matrix.vecEmpty := by
        funext y
        exact congrArg f (Subsingleton.elim y Matrix.vecEmpty)
      rw [hfconst, uniformLpNorm_const q (by linarith),
        uniformLpNorm_const 2 (by norm_num)]
  | succ m ih =>
      intro f
      exact twoQHypercontractivity_lastCoordinate_step q hq f
        (ih (lastEvenPart f)) (ih (lastOddPart f))

/-! ## Noise contraction and semigroup composition -/

/-- The canonical Boolean-cube noise operator contracts every finite `L^p` norm for `p ≥ 1`. -/
theorem uniformLpNorm_noiseOperator_le
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (p : ℝ) (hp : 1 ≤ p) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm p (noiseOperator ρ f) ≤ uniformLpNorm p f := by
  have h := signSiteFourierBasis.productLpNorm_anisotropicProductNoiseOperator_le
    (fun _ : Fin n ↦ ρ) (fun _ ↦ hρ) f p hp
  rw [anisotropicProductNoiseOperator_const,
    spectralProductNoiseOperator_eq_productNoiseOperator
      signSiteFourierBasis ρ hρ,
    productNoiseOperator_uniformSign_eq_noiseOperator,
    productLpNorm_uniformSign_eq_uniformLpNorm,
    productLpNorm_uniformSign_eq_uniformLpNorm] at h
  exact h

/-- Increasing a nonnegative noise parameter can only increase a finite `L^p` norm. -/
theorem uniformLpNorm_noiseOperator_mono
    (ρ σ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hρσ : ρ ≤ σ)
    (p : ℝ) (hp : 1 ≤ p) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm p (noiseOperator ρ f) ≤
      uniformLpNorm p (noiseOperator σ f) := by
  by_cases hσzero : σ = 0
  · have hρzero : ρ = 0 := le_antisymm (hρσ.trans_eq hσzero) hρ.1
    rw [hρzero, hσzero]
  · have hσpos : 0 < σ := lt_of_le_of_ne hσ.1 (Ne.symm hσzero)
    let τ := ρ / σ
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hρ.1 hσ.1, (div_le_one hσpos).2 hρσ⟩
    have hcontract := uniformLpNorm_noiseOperator_le τ hτ p hp
      (noiseOperator σ f)
    have hprod : τ * σ = ρ := by
      dsimp [τ]
      field_simp [hσzero]
    rwa [noiseOperator_comp, hprod] at hcontract

/-- Exercise 9.17 at the sharp correlation, obtained by composing the two special cases. -/
theorem hypercontractivity_sharp_across_two
    (p q : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q
        (noiseOperator (Real.sqrt ((p - 1) / (q - 1))) f) ≤
      uniformLpNorm p f := by
  let a := Real.sqrt (p - 1)
  let b := 1 / Real.sqrt (q - 1)
  have hroot : Real.sqrt ((p - 1) / (q - 1)) = a * b := by
    dsimp [a, b]
    rw [Real.sqrt_div (sub_nonneg.mpr hp1)]
    simp only [div_eq_mul_inv, one_mul]
  calc
    uniformLpNorm q (noiseOperator (Real.sqrt ((p - 1) / (q - 1))) f) =
        uniformLpNorm q (noiseOperator b (noiseOperator a f)) := by
      rw [noiseOperator_comp, mul_comm b a, ← hroot]
    _ ≤ uniformLpNorm 2 (noiseOperator a f) := by
      dsimp [b]
      exact twoQHypercontractivity q hq (noiseOperator a f)
    _ ≤ uniformLpNorm p f := by
      dsimp [a]
      exact pTwoHypercontractivity p hp1 hp2 f

/-- Exercise 9.17 in its full `p ≤ 2 ≤ q` range, including every smaller nonnegative
correlation. -/
theorem hypercontractivity_across_two
    (p q ρ : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt ((p - 1) / (q - 1)))
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q (noiseOperator ρ f) ≤ uniformLpNorm p f := by
  let sharp := Real.sqrt ((p - 1) / (q - 1))
  by_cases hpone : p = 1
  · have hρzero : ρ = 0 := by
      have : ρ ≤ 0 := by simpa [sharp, hpone] using hρ
      exact le_antisymm this hρ0
    subst p
    rw [hρzero]
    simpa using hypercontractivity_sharp_across_two
      (n := n) 1 q (by norm_num) (by norm_num) hq f
  · have hppos : 0 < p - 1 := sub_pos.mpr (lt_of_le_of_ne hp1 (Ne.symm hpone))
    have hqpos : 0 < q - 1 := by linarith
    have hsharp : 0 < sharp := Real.sqrt_pos.2 (div_pos hppos hqpos)
    let τ := ρ / sharp
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hρ0 hsharp.le, (div_le_one hsharp).2 hρ⟩
    have hsharpBound := hypercontractivity_sharp_across_two
      (n := n) p q hp1 hp2 hq (noiseOperator τ f)
    have hcontract := uniformLpNorm_noiseOperator_le τ hτ p hp1 f
    have hprod : sharp * τ = ρ := by
      dsimp [τ]
      field_simp [hsharp.ne']
    calc
      uniformLpNorm q (noiseOperator ρ f) =
          uniformLpNorm q (noiseOperator sharp (noiseOperator τ f)) := by
        rw [noiseOperator_comp, hprod]
      _ ≤ uniformLpNorm p (noiseOperator τ f) := hsharpBound
      _ ≤ uniformLpNorm p f := hcontract

/-! ## Fourier interpolation: Exercise 9.22 -/

/-- A nonnegative real power commutes with squaring. -/
theorem rpow_sq_eq_sq_rpow (x t : ℝ) (hx : 0 ≤ x) :
    (Real.rpow x t) ^ 2 = Real.rpow (x ^ 2) t := by
  calc
    (Real.rpow x t) ^ 2 = Real.rpow x (t * (2 : ℝ)) :=
      (Real.rpow_mul_natCast hx t 2).symm
    _ = Real.rpow x ((2 : ℝ) * t) := by congr 1; ring
    _ = Real.rpow (x ^ 2) t := Real.rpow_natCast_mul hx 2 t

/-- The coefficient identity used when interpolating the `L²` noise multiplier. -/
theorem noiseRpow_pow_sq
    (ρ lam : ℝ) (hρ : 0 ≤ ρ) (k : ℕ) :
    (Real.rpow ρ (1 - lam) ^ k) ^ 2 =
      Real.rpow ((ρ ^ k) ^ 2) (1 - lam) := by
  have hinner : Real.rpow ρ (1 - lam) ^ k =
      Real.rpow (ρ ^ k) (1 - lam) := by
    calc
      Real.rpow ρ (1 - lam) ^ k =
          Real.rpow ρ ((1 - lam) * (k : ℝ)) :=
        (Real.rpow_mul_natCast hρ (1 - lam) k).symm
      _ = Real.rpow ρ ((k : ℝ) * (1 - lam)) := by
        congr 1
        ring
      _ = Real.rpow (ρ ^ k) (1 - lam) :=
        Real.rpow_natCast_mul hρ k (1 - lam)
  rw [hinner]
  exact rpow_sq_eq_sq_rpow (ρ ^ k) (1 - lam) (pow_nonneg hρ k)

/-- Finite weighted Hölder in the geometric-interpolation form used in Exercise 9.22. -/
theorem weighted_geometric_sum_le
    {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∑ i ∈ s, w i * Real.rpow (a i) (1 - lam) ≤
      Real.rpow (∑ i ∈ s, w i) lam *
        Real.rpow (∑ i ∈ s, w i * a i) (1 - lam) := by
  let p : ℝ := 1 / (1 - lam)
  have hgap : 0 < 1 - lam := sub_pos.mpr hlam1
  have hp : 1 ≤ p := by
    dsimp [p]
    rw [le_div_iff₀ hgap]
    linarith
  have hpinv : p⁻¹ = 1 - lam := by
    dsimp [p]
    field_simp [hgap.ne']
  have hpow (i : ι) :
      Real.rpow (Real.rpow (a i) (1 - lam)) p = a i := by
    calc
      Real.rpow (Real.rpow (a i) (1 - lam)) p =
          Real.rpow (a i) ((1 - lam) * p) :=
        (Real.rpow_mul (ha i) (1 - lam) p).symm
      _ = a i := by
        rw [show (1 - lam) * p = 1 by
          dsimp [p]
          field_simp]
        exact Real.rpow_one _
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s hp w
    (fun i ↦ Real.rpow (a i) (1 - lam)) hw
    (fun i ↦ Real.rpow_nonneg (ha i) _)
  have hsum :
      (∑ i ∈ s, w i * (Real.rpow (a i) (1 - lam)) ^ p) =
        ∑ i ∈ s, w i * a i := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact hpow i
  rw [hsum, hpinv] at h
  have hexp : 1 - (1 - lam) = lam := by ring
  rwa [hexp] at h

/-- Fourier log-convexity of the `L²` norm along the noise semigroup. -/
theorem noiseOperator_two_interpolation
    (ρ lam : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 2 (noiseOperator (Real.rpow ρ (1 - lam)) f) ≤
      Real.rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam) *
        Real.rpow (uniformLpNorm 2 f) lam := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlampos
  · simp
  rcases eq_or_lt_of_le hlam.2 with hlamone | hlamlt
  · subst lam
    simp [noiseOperator_one]
  · let w : Finset (Fin n) → ℝ := fun S ↦ fourierCoeff f S ^ 2
    let a : Finset (Fin n) → ℝ := fun S ↦ (ρ ^ S.card) ^ 2
    have hw (S : Finset (Fin n)) : 0 ≤ w S := by dsimp [w]; positivity
    have ha (S : Finset (Fin n)) : 0 ≤ a S := by dsimp [a]; positivity
    have hholder := weighted_geometric_sum_le
      (Finset.univ : Finset (Finset (Fin n))) w a
      hw ha lam hlampos hlamlt
    have hlhs : uniformLpNorm 2
        (noiseOperator (Real.rpow ρ (1 - lam)) f) ^ 2 =
        ∑ S, w S * Real.rpow (a S) (1 - lam) := by
      rw [uniformLpNorm_two_sq_eq_uniformInner, parseval]
      apply Finset.sum_congr rfl
      intro S _
      rw [fourierCoeff_noiseOperator]
      dsimp [w, a]
      rw [mul_pow]
      change (Real.rpow ρ (1 - lam) ^ S.card) ^ 2 *
          fourierCoeff f S ^ 2 = fourierCoeff f S ^ 2 *
            Real.rpow ((ρ ^ S.card) ^ 2) (1 - lam)
      rw [noiseRpow_pow_sq ρ lam hρ.1 S.card]
      ring
    have hsumW : (∑ S, w S) = uniformLpNorm 2 f ^ 2 := by
      rw [uniformLpNorm_two_sq_eq_uniformInner, parseval]
    have hsumWA : (∑ S, w S * a S) =
        uniformLpNorm 2 (noiseOperator ρ f) ^ 2 := by
      rw [uniformLpNorm_two_sq_eq_uniformInner, parseval]
      apply Finset.sum_congr rfl
      intro S _
      rw [fourierCoeff_noiseOperator]
      dsimp [w, a]
      ring
    rw [← hlhs, hsumW, hsumWA] at hholder
    have hrightSq :
        (Real.rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam) *
          Real.rpow (uniformLpNorm 2 f) lam) ^ 2 =
        Real.rpow (uniformLpNorm 2 f ^ 2) lam *
          Real.rpow (uniformLpNorm 2 (noiseOperator ρ f) ^ 2) (1 - lam) := by
      rw [mul_pow,
        rpow_sq_eq_sq_rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam)
          (uniformLpNorm_nonneg 2 _),
        rpow_sq_eq_sq_rpow (uniformLpNorm 2 f) lam
          (uniformLpNorm_nonneg 2 _)]
      ring
    apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
      (mul_nonneg (Real.rpow_nonneg (uniformLpNorm_nonneg 2 _) _)
        (Real.rpow_nonneg (uniformLpNorm_nonneg 2 _) _))
    change uniformLpNorm 2
        (noiseOperator (Real.rpow ρ (1 - lam)) f) ^ 2 ≤
      (Real.rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam) *
        Real.rpow (uniformLpNorm 2 f) lam) ^ 2
    rw [hrightSq]
    exact hholder

/-- Exercise 9.22: interpolation between `T_ρ f` and `f`, followed by the sharp
`(2,q)` theorem. -/
theorem noiseOperator_q_interpolation
    (q ρ lam : ℝ) (hq : 2 ≤ q)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hparameter : Real.rpow ρ lam ≤ 1 / Real.sqrt (q - 1))
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q (noiseOperator ρ f) ≤
      Real.rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam) *
        Real.rpow (uniformLpNorm 2 f) lam := by
  let root : ℝ := Real.sqrt (q - 1)
  let sharp : ℝ := 1 / root
  let σ : ℝ := Real.rpow ρ (1 - lam)
  let γ : ℝ := ρ * root
  have hrootPos : 0 < root := by dsimp [root]; exact Real.sqrt_pos.2 (by linarith)
  have hrootOne : 1 ≤ root := by
    dsimp [root]
    exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by nlinarith)
  have hsharp : sharp ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [sharp]
    exact ⟨by positivity, (div_le_one hrootPos).2 hrootOne⟩
  have hσ : σ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [σ]
    exact ⟨Real.rpow_nonneg hρ.1 _,
      Real.rpow_le_one hρ.1 hρ.2 (sub_nonneg.mpr hlam.2)⟩
  have hγσ : γ ≤ σ := by
    by_cases hρzero : ρ = 0
    · subst ρ
      dsimp [γ]
      simpa only [zero_mul] using hσ.1
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρzero)
      have hfactor : Real.rpow ρ lam * σ = ρ := by
        dsimp [σ]
        rw [← Real.rpow_add hρpos]
        rw [show lam + (1 - lam) = 1 by ring, Real.rpow_one]
      calc
        γ = (Real.rpow ρ lam * σ) * root := by rw [hfactor]
        _ = Real.rpow ρ lam * (root * σ) := by ring
        _ ≤ sharp * (root * σ) :=
          mul_le_mul_of_nonneg_right hparameter
            (mul_nonneg hrootPos.le hσ.1)
        _ = σ := by
          dsimp [sharp]
          field_simp [hrootPos.ne']
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [γ]; exact mul_nonneg hρ.1 hrootPos.le, hγσ.trans hσ.2⟩
  have hprod : sharp * γ = ρ := by
    dsimp [sharp, γ]
    field_simp [hrootPos.ne']
  calc
    uniformLpNorm q (noiseOperator ρ f) =
        uniformLpNorm q (noiseOperator sharp (noiseOperator γ f)) := by
      rw [noiseOperator_comp, hprod]
    _ ≤ uniformLpNorm 2 (noiseOperator γ f) := by
      dsimp [sharp, root]
      exact twoQHypercontractivity q hq (noiseOperator γ f)
    _ ≤ uniformLpNorm 2 (noiseOperator σ f) :=
      uniformLpNorm_noiseOperator_mono γ σ hγ hσ hγσ 2 (by norm_num) f
    _ ≤ Real.rpow (uniformLpNorm 2 (noiseOperator ρ f)) (1 - lam) *
        Real.rpow (uniformLpNorm 2 f) lam := by
      dsimp [σ]
      exact noiseOperator_two_interpolation ρ lam hρ hlam f

/-! ## The bounded-function moment estimate: Exercise 9.23 -/

/-- Numerical comparison used in Exercise 9.23. -/
theorem one_sub_le_inv_sqrt_one_add_two_mul
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    1 - ε ≤ 1 / Real.sqrt (1 + 2 * ε) := by
  have hsqrtPos : 0 < Real.sqrt (1 + 2 * ε) :=
    Real.sqrt_pos.2 (by linarith [hε.1])
  apply (le_div_iff₀ hsqrtPos).2
  have hleft : 0 ≤ (1 - ε) * Real.sqrt (1 + 2 * ε) :=
    mul_nonneg (sub_nonneg.mpr hε.2) hsqrtPos.le
  apply (sq_le_sq₀ hleft zero_le_one).1
  rw [mul_pow, Real.sq_sqrt (by linarith [hε.1])]
  have haux : 0 ≤ ε ^ 2 * (3 - 2 * ε) :=
    mul_nonneg (sq_nonneg ε) (by linarith [hε.2])
  nlinarith

/-- Noise preserves a pointwise `[-1,1]` bound. -/
theorem abs_noiseOperator_le_one
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (hf : ∀ x, |f x| ≤ 1) (x : {−1,1}^[n]) :
    |noiseOperator ρ f x| ≤ 1 := by
  have habs := abs_noiseOperator_le_noiseOperator_abs ρ
    ⟨by linarith [hρ.1], hρ.2⟩ f x
  calc
    |noiseOperator ρ f x| ≤ noiseOperator ρ (fun y ↦ |f y|) x := habs
    _ = pmfExpectation
        (noiseKernel ρ ⟨by linarith [hρ.1], hρ.2⟩ x) (fun y ↦ |f y|) := by
      rw [noiseOperator_apply_eq_pmfExpectation]
    _ ≤ pmfExpectation
        (noiseKernel ρ ⟨by linarith [hρ.1], hρ.2⟩ x) (fun _ ↦ 1) :=
      pmfExpectation_mono _ hf
    _ = 1 := pmfExpectation_const _ _

/-- Exercise 9.23: the two-step `q`th-moment estimate for bounded functions. -/
theorem bounded_noise_qMoment_le
    (f : {−1,1}^[n] → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (ε q : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hq : 2 + 2 * ε ≤ q) :
    uniformLpNorm q (noiseOperator (1 - ε) f) ^ q ≤
        uniformLpNorm q (noiseOperator (1 / Real.sqrt (1 + 2 * ε)) f) ^ q ∧
      uniformLpNorm q (noiseOperator (1 / Real.sqrt (1 + 2 * ε)) f) ^ q ≤
        (uniformLpNorm 2 f ^ 2) ^ (1 + ε) := by
  let r₁ : ℝ := 1 - ε
  let r₂ : ℝ := 1 / Real.sqrt (1 + 2 * ε)
  let q₀ : ℝ := 2 + 2 * ε
  have hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [r₁]
    constructor <;> linarith [hε.1, hε.2]
  have hr₂pos : 0 < r₂ := by
    dsimp [r₂]
    exact one_div_pos.mpr (Real.sqrt_pos.2 (by linarith [hε.1]))
  have hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact hr₂pos.le
    · dsimp [r₂]
      apply (div_le_one (Real.sqrt_pos.2 (by linarith [hε.1]))).2
      exact (Real.le_sqrt (by norm_num) (by linarith [hε.1])).2 (by linarith [hε.1])
  have hrcomp : r₁ / r₂ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hr₁.1 hr₂pos.le
    · exact (div_le_one hr₂pos).2
        (by simpa [r₁, r₂] using one_sub_le_inv_sqrt_one_add_two_mul ε hε)
  have hqpos : 0 < q := by linarith [hε.1]
  have hfirstNorm : uniformLpNorm q (noiseOperator r₁ f) ≤
      uniformLpNorm q (noiseOperator r₂ f) := by
    have hcontract := uniformLpNorm_noiseOperator_le (r₁ / r₂) hrcomp q
      (by linarith [hε.1]) (noiseOperator r₂ f)
    have hprod : (r₁ / r₂) * r₂ = r₁ := by field_simp [hr₂pos.ne']
    rw [noiseOperator_comp, hprod] at hcontract
    exact hcontract
  have hfirst : uniformLpNorm q (noiseOperator r₁ f) ^ q ≤
      uniformLpNorm q (noiseOperator r₂ f) ^ q :=
    Real.rpow_le_rpow (uniformLpNorm_nonneg q _) hfirstNorm hqpos.le
  have hbound (x : {−1,1}^[n]) : |noiseOperator r₂ f x| ≤ 1 :=
    abs_noiseOperator_le_one r₂ hr₂ f hf x
  have hmomentMono :
      (𝔼 x, |noiseOperator r₂ f x| ^ q) ≤
        𝔼 x, |noiseOperator r₂ f x| ^ q₀ := by
    apply Finset.expect_le_expect
    intro x _
    by_cases hzero : noiseOperator r₂ f x = 0
    · simp [hzero, hqpos.ne', (by linarith [hε.1] : 0 < q₀).ne']
    · exact Real.rpow_le_rpow_of_exponent_ge
        (abs_pos.mpr hzero) (hbound x) hq
  have hq₀ : 2 ≤ q₀ := by dsimp [q₀]; linarith [hε.1]
  have hhyper : uniformLpNorm q₀ (noiseOperator r₂ f) ≤ uniformLpNorm 2 f := by
    dsimp [q₀, r₂]
    have harg : 2 + 2 * ε - 1 = 1 + 2 * ε := by ring
    rw [← harg]
    exact twoQHypercontractivity (n := n) (2 + 2 * ε) hq₀ f
  have hhyperPow : uniformLpNorm q₀ (noiseOperator r₂ f) ^ q₀ ≤
      uniformLpNorm 2 f ^ q₀ :=
    Real.rpow_le_rpow (uniformLpNorm_nonneg q₀ _) hhyper (by positivity)
  have hsecond : uniformLpNorm q (noiseOperator r₂ f) ^ q ≤
      (uniformLpNorm 2 f ^ 2) ^ (1 + ε) := by
    rw [uniformLpNorm_rpow q hqpos]
    calc
      (𝔼 x, |noiseOperator r₂ f x| ^ q) ≤
          𝔼 x, |noiseOperator r₂ f x| ^ q₀ := hmomentMono
      _ = uniformLpNorm q₀ (noiseOperator r₂ f) ^ q₀ :=
        (uniformLpNorm_rpow q₀ (by positivity) _).symm
      _ ≤ uniformLpNorm 2 f ^ q₀ := hhyperPow
      _ = (uniformLpNorm 2 f ^ 2) ^ (1 + ε) := by
        let A := uniformLpNorm 2 f
        have hA : 0 ≤ A := uniformLpNorm_nonneg 2 f
        change Real.rpow A q₀ = Real.rpow (A ^ 2) (1 + ε)
        calc
          Real.rpow A q₀ = Real.rpow A (2 * (1 + ε)) := by
            dsimp [q₀]
            congr 1
            ring
          _ = Real.rpow (Real.rpow A (2 : ℝ)) (1 + ε) :=
            Real.rpow_mul hA 2 (1 + ε)
          _ = Real.rpow (A ^ 2) (1 + ε) := by
            apply congrArg (fun z ↦ Real.rpow z (1 + ε))
            exact Real.rpow_two A
  exact ⟨hfirst, hsecond⟩

/-! ## Mixed even moments: Exercise 9.35 -/

/-- Generalized Hölder for a family of `r` nonnegative functions, all with exponent `r`,
under normalized finite-uniform expectation. -/
theorem uniform_expect_prod_le_prod_uniformLpNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (r : ℕ) (hr : 0 < r) (g : Fin r → Ω → ℝ)
    (hg : ∀ i x, 0 ≤ g i x) :
    (𝔼 x, ∏ i, g i x) ≤
      ∏ i, uniformLpNorm (r : ℝ) (g i) := by
  let N : Fin r → ℝ := fun i ↦ uniformLpNorm (r : ℝ) (g i)
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hN (i : Fin r) : 0 ≤ N i := uniformLpNorm_nonneg _ _
  by_cases hzero : ∃ i : Fin r, N i = 0
  · rcases hzero with ⟨i, hi⟩
    have hmoment : (𝔼 x, |g i x| ^ (r : ℝ)) = 0 := by
      rw [← uniformLpNorm_rpow (r : ℝ) hrR (g i)]
      change Real.rpow (N i) (r : ℝ) = 0
      rw [hi]
      exact Real.zero_rpow hrR.ne'
    have hpoint (x : Ω) : g i x = 0 := by
      have hpowFun : (fun x ↦ |g i x| ^ (r : ℝ)) = 0 :=
        (Fintype.expect_eq_zero_iff_of_nonneg
          (fun x ↦ Real.rpow_nonneg (abs_nonneg (g i x)) _)).1 hmoment
      have hpow : |g i x| ^ (r : ℝ) = 0 := congrFun hpowFun x
      have habs : |g i x| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos
          (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hpow
      exact abs_eq_zero.mp habs
    have hleft : (𝔼 x, ∏ j, g j x) = 0 := by
      apply Finset.expect_eq_zero
      intro x _
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hpoint x)
    rw [hleft]
    exact Finset.prod_nonneg fun j _ ↦ hN j
  · have hNpos (i : Fin r) : 0 < N i :=
      lt_of_le_of_ne (hN i) (fun h ↦ hzero ⟨i, h.symm⟩)
    let h : Fin r → Ω → ℝ := fun i x ↦ g i x / N i
    have hh (i : Fin r) (x : Ω) : 0 ≤ h i x :=
      div_nonneg (hg i x) (hN i)
    have hmoment (i : Fin r) :
        (𝔼 x, Real.rpow (h i x) (r : ℝ)) = 1 := by
      dsimp [h]
      have hnormMoment := uniformLpNorm_rpow (r : ℝ) hrR (g i)
      have hmomentEq : (𝔼 x, Real.rpow (g i x / N i) (r : ℝ)) =
          (𝔼 x, Real.rpow |g i x| (r : ℝ)) /
            Real.rpow (N i) (r : ℝ) := by
        calc
          (𝔼 x, Real.rpow (g i x / N i) (r : ℝ)) =
              𝔼 x, Real.rpow |g i x| (r : ℝ) /
                Real.rpow (N i) (r : ℝ) := by
            apply Finset.expect_congr rfl
            intro x _
            have hdiv : Real.rpow (g i x / N i) (r : ℝ) =
                Real.rpow (g i x) (r : ℝ) / Real.rpow (N i) (r : ℝ) :=
              Real.div_rpow (hg i x) (hN i) (r : ℝ)
            rw [hdiv, abs_of_nonneg (hg i x)]
          _ = (𝔼 x, Real.rpow |g i x| (r : ℝ)) /
              Real.rpow (N i) (r : ℝ) :=
            (Finset.expect_div _ _ _).symm
      change (𝔼 x, Real.rpow (g i x / N i) (r : ℝ)) = 1
      rw [hmomentEq]
      change Real.rpow (N i) (r : ℝ) =
        (𝔼 x, Real.rpow |g i x| (r : ℝ)) at hnormMoment
      rw [← hnormMoment]
      exact div_self (ne_of_gt (Real.rpow_pos_of_pos (hNpos i) _))
    have hpointwise (x : Ω) :
        (∏ i, h i x) ≤
          ∑ i, (1 / (r : ℝ)) * Real.rpow (h i x) (r : ℝ) := by
      have hweights : (∑ _i : Fin r, (1 / (r : ℝ))) = 1 := by
        simp [hr.ne']
      have hamgm := Real.geom_mean_le_arith_mean_weighted
        (Finset.univ : Finset (Fin r))
        (fun _ ↦ 1 / (r : ℝ))
        (fun i ↦ Real.rpow (h i x) (r : ℝ))
        (fun _ _ ↦ by positivity) hweights
        (fun i _ ↦ Real.rpow_nonneg (hh i x) _)
      have hleft :
          (∏ i : Fin r,
            Real.rpow (Real.rpow (h i x) (r : ℝ)) (1 / (r : ℝ))) =
            ∏ i, h i x := by
        apply Finset.prod_congr rfl
        intro i _
        calc
          Real.rpow (Real.rpow (h i x) (r : ℝ)) (1 / (r : ℝ)) =
              Real.rpow (h i x) ((r : ℝ) * (1 / (r : ℝ))) :=
            (Real.rpow_mul (hh i x) (r : ℝ) (1 / (r : ℝ))).symm
          _ = h i x := by
            rw [show (r : ℝ) * (1 / (r : ℝ)) = 1 by field_simp]
            exact Real.rpow_one _
      calc
        (∏ i, h i x) =
            ∏ i : Fin r,
              Real.rpow (Real.rpow (h i x) (r : ℝ)) (1 / (r : ℝ)) :=
          hleft.symm
        _ ≤ ∑ i, (1 / (r : ℝ)) * Real.rpow (h i x) (r : ℝ) := by
          change (∏ i : Fin r,
              Real.rpow (Real.rpow (h i x) (r : ℝ)) (1 / (r : ℝ))) ≤ _ at hamgm
          exact hamgm
    have hnormalized : (𝔼 x, ∏ i, h i x) ≤ 1 := by
      calc
        (𝔼 x, ∏ i, h i x) ≤
            𝔼 x, ∑ i, (1 / (r : ℝ)) * Real.rpow (h i x) (r : ℝ) := by
          apply Finset.expect_le_expect
          intro x _
          exact hpointwise x
        _ = ∑ i, 𝔼 x, (1 / (r : ℝ)) * Real.rpow (h i x) (r : ℝ) := by
          rw [Finset.expect_sum_comm]
        _ = ∑ _i : Fin r, (1 / (r : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_expect, hmoment i, mul_one]
        _ = 1 := by simp [hr.ne']
    have hfactor (x : Ω) :
        (∏ i, g i x) = (∏ i, N i) * ∏ i, h i x := by
      dsimp [h]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      field_simp [ne_of_gt (hNpos i)]
    calc
      (𝔼 x, ∏ i, g i x) = (∏ i, N i) * (𝔼 x, ∏ i, h i x) := by
        simp_rw [hfactor]
        exact (Finset.mul_expect _ _ _).symm
      _ ≤ (∏ i, N i) * 1 :=
        mul_le_mul_of_nonneg_left hnormalized
          (Finset.prod_nonneg fun i _ ↦ hN i)
      _ = ∏ i, uniformLpNorm (r : ℝ) (g i) := by simp [N]

/-- Exercise 9.35: mixed even moments at the sharp `(2,2r)` noise parameter. -/
theorem mixed_even_noise_moment_le
    (r : ℕ) (hr : 0 < r) (f : Fin r → {−1,1}^[n] → ℝ) :
    let q : ℝ := 2 * r
    let ρ : ℝ := 1 / Real.sqrt (q - 1)
    (𝔼 x, ∏ i, (noiseOperator ρ (f i) x) ^ 2) ≤
      ∏ i, 𝔼 x, (f i x) ^ 2 := by
  dsimp only
  let q : ℝ := 2 * r
  let ρ : ℝ := 1 / Real.sqrt (q - 1)
  have hq : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.mul_le_mul_left 2 hr)
  have hqpos : 0 < q := by linarith
  have hholder := uniform_expect_prod_le_prod_uniformLpNorm r hr
    (fun i x ↦ (noiseOperator ρ (f i) x) ^ 2)
    (fun _ _ ↦ sq_nonneg _)
  have hfactor (i : Fin r) :
      uniformLpNorm (r : ℝ) (fun x ↦ (noiseOperator ρ (f i) x) ^ 2) ≤
        𝔼 x, (f i x) ^ 2 := by
    have hexp : q / 2 = (r : ℝ) := by dsimp [q]; ring
    have hhyper : uniformLpNorm q (noiseOperator ρ (f i)) ≤
        uniformLpNorm 2 (f i) := by
      dsimp [ρ]
      exact twoQHypercontractivity q hq (f i)
    calc
      uniformLpNorm (r : ℝ) (fun x ↦ (noiseOperator ρ (f i) x) ^ 2) =
          uniformLpNorm q (noiseOperator ρ (f i)) ^ 2 := by
        rw [← hexp]
        exact uniformLpNorm_sq q hqpos _
      _ ≤ uniformLpNorm 2 (f i) ^ 2 :=
        pow_le_pow_left₀ (uniformLpNorm_nonneg q _) hhyper 2
      _ = 𝔼 x, (f i x) ^ 2 := uniformLpNorm_two_sq_eq_expect_sq _
  calc
    (𝔼 x, ∏ i, (noiseOperator ρ (f i) x) ^ 2) ≤
        ∏ i, uniformLpNorm (r : ℝ)
          (fun x ↦ (noiseOperator ρ (f i) x) ^ 2) := hholder
    _ ≤ ∏ i, 𝔼 x, (f i x) ^ 2 := by
      apply Finset.prod_le_prod
      · intro i _
        exact uniformLpNorm_nonneg _ _
      · intro i _
        exact hfactor i

end FABL
