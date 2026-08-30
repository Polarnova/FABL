/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.Reasonableness
public import FABL.Chapter04.KKL
public import FABL.Chapter05.DegreeOneWeight
import Mathlib.Analysis.MeanInequalities

/-!
# Hypercontractivity and small subsets of the cube

Book items: equation (9.4), the `(2,4)`- and `(4/3,2)`-Hypercontractivity Theorems,
Corollaries 9.8 and 9.12, Example 9.9, Definition 9.10, Remark 9.11, equation (9.7),
and Exercises 9.6--9.7.
-/

open Finset
open scoped BigOperators BooleanCube Real

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## The `(2,4)` theorem -/

/-- The correlation parameter `1 / √3`, represented so its square is definitionally tied to
the fourth-moment induction. -/
noncomputable def twoFourNoiseRoot : ℝ := Real.sqrt (1 / 3 : ℝ)

theorem twoFourNoiseRoot_nonneg : 0 ≤ twoFourNoiseRoot := Real.sqrt_nonneg _

theorem twoFourNoiseRoot_sq : twoFourNoiseRoot ^ 2 = (1 / 3 : ℝ) := by
  exact Real.sq_sqrt (by norm_num)

theorem twoFourNoiseRoot_mem_Icc :
    twoFourNoiseRoot ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · nlinarith [twoFourNoiseRoot_nonneg]
  · rw [twoFourNoiseRoot, Real.sqrt_le_one]
    norm_num

private theorem smallSet_fourier_ext {f g : {−1,1}^[n] → ℝ}
    (h : ∀ S, fourierCoeff f S = fourierCoeff g S) : f = g := by
  funext x
  rw [fourier_expansion f x, fourier_expansion g x]
  apply Finset.sum_congr rfl
  intro S _
  rw [h S]

private noncomputable def hypercontractiveOddPart
    (f : {−1,1}^[n + 1] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ (firstCoordinateSlice f 1 x - firstCoordinateSlice f (-1) x) / 2

private noncomputable def hypercontractiveEvenPart
    (f : {−1,1}^[n + 1] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ (firstCoordinateSlice f 1 x + firstCoordinateSlice f (-1) x) / 2

private theorem fourierCoeff_hypercontractiveOddPart
    (f : {−1,1}^[n + 1] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (hypercontractiveOddPart f) S =
      fourierCoeff f (insert 0 (tailFrequency S)) := by
  rw [fourierCoeff_insert_zero_tailFrequency]
  unfold hypercontractiveOddPart fourierCoeff
  rw [show (fun x ↦
      ((firstCoordinateSlice f 1 x - firstCoordinateSlice f (-1) x) / 2) * monomial S x) =
      fun x ↦
        (firstCoordinateSlice f 1 x * monomial S x -
          firstCoordinateSlice f (-1) x * monomial S x) / 2 by
    funext x
    ring]
  rw [← Finset.expect_div, Finset.expect_sub_distrib]

private theorem fourierCoeff_hypercontractiveEvenPart
    (f : {−1,1}^[n + 1] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (hypercontractiveEvenPart f) S =
      fourierCoeff f (tailFrequency S) := by
  rw [fourierCoeff_tailFrequency]
  unfold hypercontractiveEvenPart fourierCoeff
  rw [show (fun x ↦
      ((firstCoordinateSlice f 1 x + firstCoordinateSlice f (-1) x) / 2) * monomial S x) =
      fun x ↦
        (firstCoordinateSlice f 1 x * monomial S x +
          firstCoordinateSlice f (-1) x * monomial S x) / 2 by
    funext x
    ring]
  rw [← Finset.expect_div, Finset.expect_add_distrib]

private theorem fourierCoeff_slice_tail_add_insert
    (f : {−1,1}^[n + 1] → ℝ) (b : Sign) (S : Finset (Fin n)) :
    fourierCoeff (firstCoordinateSlice f b) S =
      fourierCoeff f (tailFrequency S) +
        signValue b * fourierCoeff f (insert 0 (tailFrequency S)) := by
  have hmean := fourierCoeff_tailFrequency f S
  have hdiff := fourierCoeff_insert_zero_tailFrequency f S
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp only [signValue_one, one_mul]
    linarith
  · simp only [signValue_neg_one, neg_one_mul]
    linarith

private theorem firstCoordinateSlice_noiseOperator
    (rho : ℝ) (f : {−1,1}^[n + 1] → ℝ) (b : Sign) :
    firstCoordinateSlice (noiseOperator rho f) b =
      fun x ↦
        signValue b * rho * noiseOperator rho (hypercontractiveOddPart f) x +
          noiseOperator rho (hypercontractiveEvenPart f) x := by
  apply smallSet_fourier_ext
  intro S
  rw [fourierCoeff_slice_tail_add_insert,
    fourierCoeff_noiseOperator, fourierCoeff_noiseOperator,
    card_tailFrequency, Finset.card_insert_of_notMem (zero_notMem_tailFrequency S),
    card_tailFrequency]
  unfold fourierCoeff
  rw [show (fun x ↦
      (signValue b * rho * noiseOperator rho (hypercontractiveOddPart f) x +
        noiseOperator rho (hypercontractiveEvenPart f) x) * monomial S x) =
      fun x ↦
        signValue b * rho *
            (noiseOperator rho (hypercontractiveOddPart f) x * monomial S x) +
          noiseOperator rho (hypercontractiveEvenPart f) x * monomial S x by
    funext x
    ring]
  rw [Finset.expect_add_distrib, ← Finset.mul_expect]
  change rho ^ S.card * fourierCoeff f (tailFrequency S) +
      signValue b * (rho ^ (S.card + 1) *
        fourierCoeff f (insert 0 (tailFrequency S))) =
    signValue b * rho *
        fourierCoeff (noiseOperator rho (hypercontractiveOddPart f)) S +
      fourierCoeff (noiseOperator rho (hypercontractiveEvenPart f)) S
  rw [fourierCoeff_noiseOperator, fourierCoeff_noiseOperator,
    fourierCoeff_hypercontractiveOddPart, fourierCoeff_hypercontractiveEvenPart,
    pow_succ]
  ring

private theorem smallSet_expect_sq_nonneg (f : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, f x ^ 2 :=
  Finset.expect_nonneg fun x _ ↦ sq_nonneg (f x)

private theorem smallSet_expect_fourth_nonneg (f : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, f x ^ 4 :=
  Finset.expect_nonneg fun x _ ↦ by positivity

private theorem smallSet_expect_sq_mul_sq_nonneg
    (d e : {−1,1}^[n] → ℝ) :
    0 ≤ 𝔼 x, d x ^ 2 * e x ^ 2 :=
  Finset.expect_nonneg fun x _ ↦
    mul_nonneg (sq_nonneg (d x)) (sq_nonneg (e x))

private theorem fourthMoment_le_sq_of_hypercontractiveSlice
    (d e : {−1,1}^[n] → ℝ) (f : {−1,1}^[n + 1] → ℝ)
    (hf : ∀ b x, f (Fin.cons b x) = signValue b * d x + e x)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : (𝔼 x, d x ^ 4) ≤ A ^ 2 / 9)
    (he : (𝔼 x, e x ^ 4) ≤ B ^ 2) :
    (𝔼 x, f x ^ 4) ≤ (A + B) ^ 2 := by
  let D₄ := 𝔼 x, d x ^ 4
  let E₄ := 𝔼 x, e x ^ 4
  let C := 𝔼 x, d x ^ 2 * e x ^ 2
  have hD₄ : 0 ≤ D₄ := smallSet_expect_fourth_nonneg d
  have hE₄ : 0 ≤ E₄ := smallSet_expect_fourth_nonneg e
  have hC : 0 ≤ C := smallSet_expect_sq_mul_sq_nonneg d e
  have hCSq : C ^ 2 ≤ D₄ * E₄ := expect_sq_mul_sq_sq_le d e
  have hProduct : D₄ * E₄ ≤ (A * B / 3) ^ 2 := by
    calc
      D₄ * E₄ ≤ (A ^ 2 / 9) * B ^ 2 :=
        mul_le_mul hd he hE₄ (div_nonneg (sq_nonneg A) (by norm_num))
      _ = (A * B / 3) ^ 2 := by ring
  have hCross : C ≤ A * B / 3 :=
    (sq_le_sq₀ hC (div_nonneg (mul_nonneg hA hB) (by norm_num))).1
      (hCSq.trans hProduct)
  rw [expect_fourth_eq_expect_odd_even d e f hf]
  change D₄ + 6 * C + E₄ ≤ (A + B) ^ 2
  change D₄ ≤ A ^ 2 / 9 at hd
  change E₄ ≤ B ^ 2 at he
  nlinarith [sq_nonneg A]

/-- The `(2,4)` theorem in fourth-moment form. -/
theorem twoFourHypercontractive_fourthMoment (f : {−1,1}^[n] → ℝ) :
    (𝔼 x, noiseOperator twoFourNoiseRoot f x ^ 4) ≤
      (𝔼 x, f x ^ 2) ^ 2 := by
  induction n with
  | zero =>
      have hnoise : noiseOperator twoFourNoiseRoot f = f := by
        apply smallSet_fourier_ext
        intro S
        rw [fourierCoeff_noiseOperator]
        have hS : S = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i
          exact Fin.elim0 i
        subst S
        simp
      rw [hnoise]
      let x₀ : {−1,1}^[0] := fun i ↦ Fin.elim0 i
      have hf : f = fun _ ↦ f x₀ := by
        funext x
        rw [Subsingleton.elim x x₀]
      rw [hf]
      simp only [Fintype.expect_const]
      rw [show (f x₀ ^ 2) ^ 2 = f x₀ ^ 4 by ring]
  | succ n ih =>
      let d := hypercontractiveOddPart f
      let e := hypercontractiveEvenPart f
      let Td := noiseOperator twoFourNoiseRoot d
      let Te := noiseOperator twoFourNoiseRoot e
      have hslice (b : Sign) (x : {−1,1}^[n]) :
          noiseOperator twoFourNoiseRoot f (Fin.cons b x) =
            signValue b * (twoFourNoiseRoot * Td x) + Te x := by
        have h := congrFun (firstCoordinateSlice_noiseOperator twoFourNoiseRoot f b) x
        simpa [firstCoordinateSlice, d, e, Td, Te, mul_assoc] using h
      have hA : 0 ≤ 𝔼 x, d x ^ 2 := smallSet_expect_sq_nonneg d
      have hB : 0 ≤ 𝔼 x, e x ^ 2 := smallSet_expect_sq_nonneg e
      have hd : (𝔼 x, (twoFourNoiseRoot * Td x) ^ 4) ≤
          (𝔼 x, d x ^ 2) ^ 2 / 9 := by
        calc
          (𝔼 x, (twoFourNoiseRoot * Td x) ^ 4) =
              𝔼 x, twoFourNoiseRoot ^ 4 * Td x ^ 4 := by
            apply Finset.expect_congr rfl
            intro x _
            ring
          _ = twoFourNoiseRoot ^ 4 * (𝔼 x, Td x ^ 4) :=
            (Finset.mul_expect Finset.univ (fun x ↦ Td x ^ 4)
              (twoFourNoiseRoot ^ 4)).symm
          _ ≤ twoFourNoiseRoot ^ 4 * (𝔼 x, d x ^ 2) ^ 2 := by
            gcongr
            exact ih d
          _ = (𝔼 x, d x ^ 2) ^ 2 / 9 := by
            rw [show twoFourNoiseRoot ^ 4 = (twoFourNoiseRoot ^ 2) ^ 2 by ring,
              twoFourNoiseRoot_sq]
            ring
      have he : (𝔼 x, Te x ^ 4) ≤ (𝔼 x, e x ^ 2) ^ 2 := ih e
      apply (fourthMoment_le_sq_of_hypercontractiveSlice
        (fun x ↦ twoFourNoiseRoot * Td x) Te (noiseOperator twoFourNoiseRoot f)
        hslice (𝔼 x, d x ^ 2) (𝔼 x, e x ^ 2) hA hB hd he).trans_eq
      rw [expect_sq_eq_expect_odd_even d e f]
      intro b x
      dsimp [d, e, hypercontractiveOddPart, hypercontractiveEvenPart]
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp <;> ring

/-- The fourth power of the normalized uniform `L⁴` quantity is the fourth moment. -/
theorem uniformLpNorm_four_pow_eq_expect_fourth {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) :
    uniformLpNorm 4 f ^ 4 = 𝔼 x, f x ^ 4 := by
  rw [uniformLpNorm]
  have hmoment : (𝔼 x, |f x|.rpow 4) = 𝔼 x, f x ^ 4 := by
    apply Finset.expect_congr rfl
    intro x _
    by_cases hfx : f x = 0
    · simp [hfx]
    change |f x| ^ (4 : ℝ) = f x ^ 4
    calc
      |f x| ^ (4 : ℝ) = |f x| ^ (2 : ℝ) * |f x| ^ (2 : ℝ) := by
        rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.rpow_add (abs_pos.mpr hfx)]
      _ = f x ^ 4 := by rw [Real.rpow_two, sq_abs]; ring
  rw [hmoment]
  have hnonneg : 0 ≤ (𝔼 x, f x ^ 4) :=
    Finset.expect_nonneg fun x _ ↦ by positivity
  simpa using Real.rpow_inv_natCast_pow hnonneg (by norm_num : (4 : ℕ) ≠ 0)

/-- The normalized uniform `Lᵖ` quantity is nonnegative. -/
theorem uniformLpNorm_nonneg {Ω : Type*} [Fintype Ω]
    (p : ℝ) (f : Ω → ℝ) :
    0 ≤ uniformLpNorm p f := by
  unfold uniformLpNorm
  exact Real.rpow_nonneg
    (Finset.expect_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) _

/-- O'Donnell's `(2,4)`-Hypercontractivity Theorem. -/
theorem twoFourHypercontractivity (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator twoFourNoiseRoot f) ≤ uniformLpNorm 2 f := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 2 f)
  rw [uniformLpNorm_four_pow_eq_expect_fourth]
  calc
    (𝔼 x, noiseOperator twoFourNoiseRoot f x ^ 4) ≤
        (𝔼 x, f x ^ 2) ^ 2 := twoFourHypercontractive_fourthMoment f
    _ = uniformLpNorm 2 f ^ 4 := by
      rw [← uniformLpNorm_two_sq_eq_expect_sq]
      ring

/-! ## Duality across `2` -/

/-- Hölder's inequality for normalized uniform `L^{4/3}` and `L⁴` quantities. -/
theorem uniformInner_le_uniformLpNorm_fourThird_mul_four
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    uniformInner f g ≤ uniformLpNorm (4 / 3 : ℝ) f * uniformLpNorm 4 g := by
  classical
  let N : ℝ := Fintype.card Ω
  let A : ℝ := ∑ x, |f x| ^ (4 / 3 : ℝ)
  let B : ℝ := ∑ x, |g x| ^ (4 : ℝ)
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ A := Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hB : 0 ≤ B := Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpq : Real.HolderConjugate (4 / 3 : ℝ) 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hsum := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset Ω) f g hpq
  norm_num at hsum
  have hsum' :
      (∑ x, f x * g x) ≤ A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
    simpa [A, B] using hsum
  have hinner : uniformInner f g = (∑ x, f x * g x) / N := by
    rw [uniformInner, RCLike.wInner_cWeight_eq_expect,
      Fintype.expect_eq_sum_div_card]
    apply congrArg (fun z : ℝ ↦ z / N)
    apply Finset.sum_congr rfl
    intro x _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  have hnormF :
      uniformLpNorm (4 / 3 : ℝ) f = (A / N) ^ (3 / 4 : ℝ) := by
    unfold uniformLpNorm
    rw [Fintype.expect_eq_sum_div_card]
    change (A / N) ^ ((4 / 3 : ℝ)⁻¹) = _
    norm_num
  have hnormG : uniformLpNorm 4 g = (B / N) ^ (1 / 4 : ℝ) := by
    unfold uniformLpNorm
    rw [Fintype.expect_eq_sum_div_card]
    change (B / N) ^ ((4 : ℝ)⁻¹) = _
    norm_num
  have hscale :
      (A / N) ^ (3 / 4 : ℝ) * (B / N) ^ (1 / 4 : ℝ) =
        (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) / N := by
    rw [Real.div_rpow hA hN.le, Real.div_rpow hB hN.le]
    rw [div_mul_div_comm]
    rw [← Real.rpow_add hN]
    norm_num
  rw [hinner, hnormF, hnormG, hscale]
  exact div_le_div_of_nonneg_right hsum' hN.le

/-- O'Donnell's `(4/3,2)`-Hypercontractivity Theorem. -/
theorem fourThirdTwoHypercontractivity (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 2 (noiseOperator twoFourNoiseRoot f) ≤
      uniformLpNorm (4 / 3 : ℝ) f := by
  let T : ({−1,1}^[n] → ℝ) → ({−1,1}^[n] → ℝ) :=
    noiseOperator twoFourNoiseRoot
  let a := uniformLpNorm 2 (T f)
  let b := uniformLpNorm (4 / 3 : ℝ) f
  have ha : 0 ≤ a := uniformLpNorm_nonneg 2 (T f)
  have hb : 0 ≤ b := uniformLpNorm_nonneg (4 / 3 : ℝ) f
  have hmain : a ^ 2 ≤ b * a := by
    calc
      a ^ 2 = ⟪T f, T f⟫ᵤ := by
        exact uniformLpNorm_two_sq_eq_uniformInner (T f)
      _ = ⟪f, T (T f)⟫ᵤ := uniformInner_noiseOperator_left twoFourNoiseRoot f (T f)
      _ ≤ uniformLpNorm (4 / 3 : ℝ) f * uniformLpNorm 4 (T (T f)) :=
        uniformInner_le_uniformLpNorm_fourThird_mul_four f (T (T f))
      _ ≤ b * a := by
        apply mul_le_mul_of_nonneg_left _ hb
        exact twoFourHypercontractivity (T f)
  change a ≤ b
  by_cases hazero : a = 0
  · simpa [hazero] using hb
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hazero)
    nlinarith

/-- The stability form of `(4/3,2)` hypercontractivity. -/
theorem noiseStability_oneThird_le_uniformLpNorm_fourThird_sq
    (f : {−1,1}^[n] → ℝ) :
    noiseStability (1 / 3 : ℝ) (by norm_num) f ≤
      uniformLpNorm (4 / 3 : ℝ) f ^ 2 := by
  have hroot : twoFourNoiseRoot * twoFourNoiseRoot = (1 / 3 : ℝ) := by
    nlinarith [twoFourNoiseRoot_sq]
  have hidentity :
      noiseStability (1 / 3 : ℝ) (by norm_num) f =
        uniformLpNorm 2 (noiseOperator twoFourNoiseRoot f) ^ 2 := by
    rw [noiseStability_eq_uniformInner_noiseOperator]
    rw [← hroot, ← noiseOperator_comp]
    rw [← uniformInner_noiseOperator_left]
    exact (uniformLpNorm_two_sq_eq_uniformInner
      (noiseOperator twoFourNoiseRoot f)).symm
  rw [hidentity]
  exact pow_le_pow_left₀
    (uniformLpNorm_nonneg 2 (noiseOperator twoFourNoiseRoot f))
    (fourThirdTwoHypercontractivity f) 2

/-! ## Homogeneous functions -/

private theorem fourierCoeff_const_mul
    (c : ℝ) (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ c * f x) S = c * fourierCoeff f S := by
  unfold fourierCoeff
  rw [show (fun x ↦ c * f x * monomial S x) =
      fun x ↦ c * (f x * monomial S x) by
    funext x
    ring]
  rw [← Finset.mul_expect]

/-- Noise acts on the homogeneous degree-`k` part by scalar multiplication by `ρᵏ`. -/
theorem noiseOperator_degreePart
    (rho : ℝ) (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    noiseOperator rho (degreePart k f) =
      fun x ↦ rho ^ k * degreePart k f x := by
  apply smallSet_fourier_ext
  intro S
  rw [fourierCoeff_noiseOperator, fourierCoeff_const_mul,
    fourierCoeff_degreePart]
  by_cases hcard : S.card = k
  · rw [if_pos hcard, hcard]
  · rw [if_neg hcard, mul_zero, mul_zero]

/-- The normalized `L⁴` quantity scales by a nonnegative constant. -/
theorem uniformLpNorm_four_const_mul
    {Ω : Type*} [Fintype Ω] (c : ℝ) (hc : 0 ≤ c) (f : Ω → ℝ) :
    uniformLpNorm 4 (fun x ↦ c * f x) = c * uniformLpNorm 4 f := by
  have hleft : 0 ≤ uniformLpNorm 4 (fun x ↦ c * f x) :=
    uniformLpNorm_nonneg 4 _
  have hright : 0 ≤ c * uniformLpNorm 4 f :=
    mul_nonneg hc (uniformLpNorm_nonneg 4 f)
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hright
    rw [uniformLpNorm_four_pow_eq_expect_fourth, mul_pow,
      uniformLpNorm_four_pow_eq_expect_fourth]
    rw [show (𝔼 x, (c * f x) ^ 4) = c ^ 4 * (𝔼 x, f x ^ 4) by
      simp_rw [mul_pow]
      exact (Finset.mul_expect Finset.univ (fun x ↦ f x ^ 4) (c ^ 4)).symm]
  · apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hleft
    rw [uniformLpNorm_four_pow_eq_expect_fourth, mul_pow,
      uniformLpNorm_four_pow_eq_expect_fourth]
    rw [show (𝔼 x, (c * f x) ^ 4) = c ^ 4 * (𝔼 x, f x ^ 4) by
      simp_rw [mul_pow]
      exact (Finset.mul_expect Finset.univ (fun x ↦ f x ^ 4) (c ^ 4)).symm]

private theorem uniformLpNorm_four_eq_sum_rpow_div_cardRoot
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    uniformLpNorm 4 f =
      (∑ x, |f x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) /
        (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) := by
  have hsum : 0 ≤ ∑ x, |f x| ^ (4 : ℕ) :=
    Finset.sum_nonneg fun x _ ↦ by positivity
  have hcard : 0 ≤ (Fintype.card Ω : ℝ) := by positivity
  unfold uniformLpNorm
  rw [Fintype.expect_eq_sum_div_card]
  norm_num
  exact Real.div_rpow hsum hcard (1 / 4 : ℝ)

/-- Minkowski's inequality for the normalized uniform `L⁴` quantity. -/
theorem uniformLpNorm_four_add_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    uniformLpNorm 4 (fun x ↦ f x + g x) ≤
      uniformLpNorm 4 f + uniformLpNorm 4 g := by
  have hcard : 0 ≤ (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  have h := Real.Lp_add_le (Finset.univ : Finset Ω) f g
    (by norm_num : (1 : ℝ) ≤ 4)
  norm_num at h
  rw [uniformLpNorm_four_eq_sum_rpow_div_cardRoot,
    uniformLpNorm_four_eq_sum_rpow_div_cardRoot,
    uniformLpNorm_four_eq_sum_rpow_div_cardRoot]
  calc
    (∑ x, |f x + g x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) /
          (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) ≤
        ((∑ x, |f x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) +
          (∑ x, |g x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ)) /
            (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) :=
      div_le_div_of_nonneg_right h hcard
    _ = (∑ x, |f x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) /
          (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) +
        (∑ x, |g x| ^ (4 : ℕ)) ^ (1 / 4 : ℝ) /
          (Fintype.card Ω : ℝ) ^ (1 / 4 : ℝ) := by ring

/-- Finite Minkowski inequality for a sum of real functions. -/
theorem uniformLpNorm_four_sum_le
    {Ω ι : Type*} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) :
    uniformLpNorm 4 (fun x ↦ ∑ i ∈ s, f i x) ≤
      ∑ i ∈ s, uniformLpNorm 4 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [uniformLpNorm]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (uniformLpNorm_four_add_le (f a) (fun x ↦ ∑ i ∈ s, f i x)).trans
        (add_le_add (le_refl _) ih)

/-- O'Donnell, equation (9.4): the homogeneous Bonami estimate at correlation `1 / √3`. -/
theorem homogeneous_twoFour_estimate
    (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator twoFourNoiseRoot (degreePart k f)) =
        twoFourNoiseRoot ^ k * uniformLpNorm 4 (degreePart k f) ∧
      twoFourNoiseRoot ^ k * uniformLpNorm 4 (degreePart k f) ≤
        uniformLpNorm 2 (degreePart k f) := by
  have hscale := uniformLpNorm_four_const_mul
    (twoFourNoiseRoot ^ k) (pow_nonneg twoFourNoiseRoot_nonneg k) (degreePart k f)
  rw [noiseOperator_degreePart]
  constructor
  · exact hscale
  · rw [← hscale]
    rw [← noiseOperator_degreePart]
    exact twoFourHypercontractivity (degreePart k f)

/-! ## Small sets and stable influences -/

/-- For a zero-one-valued function of mean `α`, the square of its uniform `L^{4/3}` quantity
is `α^{3/2}`. -/
theorem uniformLpNorm_fourThird_sq_of_zeroOne
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α) :
    uniformLpNorm (4 / 3 : ℝ) f ^ 2 = α ^ (3 / 2 : ℝ) := by
  have hα : 0 ≤ α := by
    rw [← hmean]
    unfold mean
    apply Finset.expect_nonneg
    intro x _
    rcases hvalues x with hx | hx <;> simp [hx]
  have hmoment : (𝔼 x, Real.rpow |f x| (4 / 3 : ℝ)) = α := by
    rw [← hmean]
    unfold mean
    apply Finset.expect_congr rfl
    intro x _
    rcases hvalues x with hx | hx <;> simp [hx]
  unfold uniformLpNorm
  rw [hmoment]
  norm_num
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hα]
  norm_num

/-- O'Donnell, Corollary 9.8 in noise-stability form. -/
theorem smallSetExpansion_oneThird
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α) :
    noiseStability (1 / 3 : ℝ) (by norm_num) f ≤ α ^ (3 / 2 : ℝ) := by
  calc
    noiseStability (1 / 3 : ℝ) (by norm_num) f ≤
        uniformLpNorm (4 / 3 : ℝ) f ^ 2 :=
      noiseStability_oneThird_le_uniformLpNorm_fourThird_sq f
    _ = α ^ (3 / 2 : ℝ) :=
      uniformLpNorm_fourThird_sq_of_zeroOne f α hvalues hmean

/-- O'Donnell, Corollary 9.8 in joint-event form. -/
theorem smallSetExpansion_oneThird_event
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α) :
    pmfEventProbability (correlatedPairPMF (n := n) (1 / 3 : ℝ) (by norm_num))
        (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) ≤
      α ^ (3 / 2 : ℝ) := by
  have heq :
      pmfEventProbability (correlatedPairPMF (n := n) (1 / 3 : ℝ) (by norm_num))
          (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) =
        noiseStability (1 / 3 : ℝ) (by norm_num) f := by
    unfold pmfEventProbability noiseStability
    apply congrArg (pmfExpectation
      (correlatedPairPMF (n := n) (1 / 3 : ℝ) (by norm_num)))
    funext xy
    rcases hvalues xy.1 with hx | hx <;>
      rcases hvalues xy.2 with hy | hy <;> simp [hx, hy]
  rw [heq]
  exact smallSetExpansion_oneThird f α hvalues hmean

private theorem rpow_three_halves_eq_mul_sqrt {a : ℝ} (ha : 0 < a) :
    a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [Real.sqrt_eq_rpow]
  calc
    a ^ (3 / 2 : ℝ) = a ^ ((1 : ℝ) + 1 / 2) := by norm_num
    _ = a ^ (1 : ℝ) * a ^ (1 / 2 : ℝ) := Real.rpow_add ha 1 (1 / 2)
    _ = a * a ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]

/-- Corollary 9.8's equivalent conditional-probability form, represented as joint mass divided
by the positive volume `α`. -/
theorem smallSetExpansion_oneThird_conditional
    (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α)
    (hα : 0 < α) :
    pmfEventProbability (correlatedPairPMF (n := n) (1 / 3 : ℝ) (by norm_num))
          (fun xy ↦ f xy.1 = 1 ∧ f xy.2 = 1) / α ≤
      Real.sqrt α := by
  apply (div_le_iff₀ hα).2
  rw [mul_comm, ← rpow_three_halves_eq_mul_sqrt hα]
  exact smallSetExpansion_oneThird_event f α hvalues hmean

/-- O'Donnell, Corollary 9.12, written as `a * √a = a^{3/2}` to avoid introducing a
separate real-exponent convention for influence. -/
theorem stableInfluence_oneThird_le_booleanInfluence_mul_sqrt
    (f : BooleanFunction n) (i : Fin n) :
    stableInfluence (1 / 3 : ℝ) f.toReal i ≤
      booleanInfluence f i * Real.sqrt (booleanInfluence f i) := by
  let A := stableInfluence (1 / 3 : ℝ) f.toReal i
  let a := booleanInfluence f i
  have hA : 0 ≤ A := stableInfluence_nonneg (1 / 3 : ℝ) (by norm_num) f.toReal i
  have ha : 0 ≤ a := by
    dsimp only [a]
    rw [booleanInfluence_eq_influence_toReal]
    exact influence_nonneg f.toReal i
  have hsquare := stableInfluence_one_third_sq_le_booleanInfluence_cube f i
  have hrhs : 0 ≤ a * Real.sqrt a := mul_nonneg ha (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ hA hrhs).1
  calc
    A ^ 2 ≤ a ^ 3 := hsquare
    _ = (a * Real.sqrt a) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha]
      ring

/-- Corollary 9.12 in the book's literal exponent notation. -/
theorem stableInfluence_oneThird_le_booleanInfluence_rpow
    (f : BooleanFunction n) (i : Fin n) :
    stableInfluence (1 / 3 : ℝ) f.toReal i ≤
      (booleanInfluence f i) ^ (3 / 2 : ℝ) := by
  have hbase := stableInfluence_oneThird_le_booleanInfluence_mul_sqrt f i
  by_cases hzero : booleanInfluence f i = 0
  · rw [hzero] at hbase ⊢
    norm_num at hbase ⊢
    exact hbase
  · have hpos : 0 < booleanInfluence f i := by
      have hnonneg : 0 ≤ booleanInfluence f i := by
        rw [booleanInfluence_eq_influence_toReal]
        exact influence_nonneg f.toReal i
      exact lt_of_le_of_ne hnonneg (Ne.symm hzero)
    rw [rpow_three_halves_eq_mul_sqrt hpos]
    exact hbase

/-- The low-degree Fourier mass of a zero-one function is controlled by its one-third
noise stability. -/
theorem oneThird_pow_mul_fourierWeightAtMost_le_noiseStability
    (k : ℕ) (f : {−1,1}^[n] → ℝ) :
    (1 / 3 : ℝ) ^ k * fourierWeightAtMost k f ≤
      noiseStability (1 / 3 : ℝ) (by norm_num) f := by
  rw [noiseStability_eq_sum_rho_pow_mul_sq_fourierCoeff]
  unfold fourierWeightAtMost fourierWeight
  rw [Finset.mul_sum]
  calc
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k),
        (1 / 3 : ℝ) ^ k * fourierCoeff f S ^ 2) ≤
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ k),
          (1 / 3 : ℝ) ^ S.card * fourierCoeff f S ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hcard := (Finset.mem_filter.mp hS).2
      by_cases heq : S.card = k
      · rw [heq]
      · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
          (lt_of_le_of_ne hcard heq)).le
    _ ≤ ∑ S, (1 / 3 : ℝ) ^ S.card * fourierCoeff f S ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro S _ _
      exact mul_nonneg (by positivity) (sq_nonneg _)

/-- O'Donnell, equation (9.7): `W^{≤k}[f] ≤ 3^k α^{3/2}`. -/
theorem fourierWeightAtMost_le_three_pow_mul_rpow
    (k : ℕ) (f : {−1,1}^[n] → ℝ) (α : ℝ)
    (hvalues : ∀ x, f x = 0 ∨ f x = 1) (hmean : mean f = α) :
    fourierWeightAtMost k f ≤
      (3 : ℝ) ^ k * α ^ (3 / 2 : ℝ) := by
  have hlow := oneThird_pow_mul_fourierWeightAtMost_le_noiseStability k f
  have hstab := smallSetExpansion_oneThird f α hvalues hmean
  have hmain :
      (1 / 3 : ℝ) ^ k * fourierWeightAtMost k f ≤ α ^ (3 / 2 : ℝ) :=
    hlow.trans hstab
  calc
    fourierWeightAtMost k f =
        (3 : ℝ) ^ k * ((1 / 3 : ℝ) ^ k * fourierWeightAtMost k f) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ (3 : ℝ) ^ k * α ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)

/-! ## The stable hypercube graph -/

/-- O'Donnell, Definition 9.10: the directed edge weight of the `ρ`-stable hypercube graph. -/
noncomputable def stableHypercubeEdgeWeight
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) : ℝ :=
  (correlatedPairPMF (n := n) ρ hρ (x, y)).toReal

/-- O'Donnell, Definition 9.10: the `δ`-noisy graph is the stable graph at `ρ = 1 - 2δ`. -/
noncomputable def noisyHypercubeEdgeWeight
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (x y : {−1,1}^[n]) : ℝ :=
  stableHypercubeEdgeWeight (1 - 2 * δ) (one_sub_two_mul_mem_Icc δ hδ) x y

/-- Stable-hypercube edge weights are nonnegative. -/
theorem stableHypercubeEdgeWeight_nonneg
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    0 ≤ stableHypercubeEdgeWeight ρ hρ x y :=
  ENNReal.toReal_nonneg

/-- The stable graph is the uniform stationary mass times its noise-kernel transition mass. -/
theorem stableHypercubeEdgeWeight_eq_uniform_mul_transition
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    stableHypercubeEdgeWeight ρ hρ x y =
      (uniformPMF {−1,1}^[n] x).toReal * (noiseKernel ρ hρ x y).toReal := by
  unfold stableHypercubeEdgeWeight
  rw [correlatedPairPMF_apply, ENNReal.toReal_mul]

/-- O'Donnell, Remark 9.11: all directed edge weights sum to one. -/
theorem sum_stableHypercubeEdgeWeight
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ xy : {−1,1}^[n] × {−1,1}^[n],
      stableHypercubeEdgeWeight ρ hρ xy.1 xy.2) = 1 := by
  simpa [stableHypercubeEdgeWeight, pmfExpectation] using
    pmfExpectation_const_one (correlatedPairPMF (n := n) ρ hρ)

/-- O'Donnell, Remark 9.11: the graph is reversible; exchanging an edge's endpoints preserves
its weight. -/
theorem stableHypercubeEdgeWeight_comm
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    stableHypercubeEdgeWeight ρ hρ x y =
      stableHypercubeEdgeWeight ρ hρ y x := by
  unfold stableHypercubeEdgeWeight
  exact congrArg ENNReal.toReal (correlatedPairPMF_apply_swap ρ hρ x y)

/-- The undirected edge weight is the sum of the two directed orientations. -/
noncomputable def stableHypercubeUndirectedEdgeWeight
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) : ℝ :=
  stableHypercubeEdgeWeight ρ hρ x y + stableHypercubeEdgeWeight ρ hρ y x

/-- By reversibility, an undirected edge has twice either directed weight. -/
theorem stableHypercubeUndirectedEdgeWeight_eq_two_mul
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x y : {−1,1}^[n]) :
    stableHypercubeUndirectedEdgeWeight ρ hρ x y =
      2 * stableHypercubeEdgeWeight ρ hρ x y := by
  rw [stableHypercubeUndirectedEdgeWeight,
    stableHypercubeEdgeWeight_comm ρ hρ y x]
  ring

/-- O'Donnell, Remark 9.11: the total outgoing weight at every vertex is `2⁻ⁿ`. -/
theorem sum_stableHypercubeEdgeWeight_outgoing
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (x : {−1,1}^[n]) :
    (∑ y, stableHypercubeEdgeWeight ρ hρ x y) = ((2 : ℝ) ^ n)⁻¹ := by
  classical
  simp_rw [stableHypercubeEdgeWeight, correlatedPairPMF_apply,
    ENNReal.toReal_mul]
  rw [← Finset.mul_sum]
  have hkernel : (∑ y, (noiseKernel ρ hρ x y).toReal) = 1 := by
    simpa [pmfExpectation] using pmfExpectation_const_one (noiseKernel ρ hρ x)
  rw [hkernel, mul_one]
  simp [uniformPMF, PMF.uniformOfFintype_apply, Fintype.card_pi, Sign]

/-- O'Donnell, Remark 9.11: the total incoming weight at every vertex is also `2⁻ⁿ`. -/
theorem sum_stableHypercubeEdgeWeight_incoming
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (y : {−1,1}^[n]) :
    (∑ x, stableHypercubeEdgeWeight ρ hρ x y) = ((2 : ℝ) ^ n)⁻¹ := by
  calc
    (∑ x, stableHypercubeEdgeWeight ρ hρ x y) =
        ∑ x, stableHypercubeEdgeWeight ρ hρ y x := by
      apply Finset.sum_congr rfl
      intro x _
      exact stableHypercubeEdgeWeight_comm ρ hρ x y
    _ = ((2 : ℝ) ^ n)⁻¹ := sum_stableHypercubeEdgeWeight_outgoing ρ hρ y

/-! ## The codimension-`k` subcube example -/

/-- The indicator of the one-point coordinate subcube in dimension `k`; this is a
codimension-`k` subcube, and adding free coordinates gives the book's general example. -/
noncomputable def pointSubcubeIndicator (k : ℕ) : {−1,1}^[k] → ℝ :=
  fun x ↦ if x = (fun _ ↦ (1 : Sign)) then 1 else 0

/-- O'Donnell, Example 9.9: the point subcube has volume `2⁻ᵏ`. -/
theorem mean_pointSubcubeIndicator (k : ℕ) :
    mean (pointSubcubeIndicator k) = ((2 : ℝ) ^ k)⁻¹ := by
  classical
  unfold mean pointSubcubeIndicator
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_ite_eq']
  have hcard : (Fintype.card ({−1,1}^[k]) : ℝ) = (2 : ℝ) ^ k := by
    norm_num [Fintype.card_pi, Sign]
  rw [hcard]
  simp [div_eq_mul_inv]

/-- O'Donnell, Example 9.9: from a point in the codimension-`k` subcube, one step of
one-third noise stays in the subcube with probability `(2/3)ᵏ`. -/
theorem pointSubcube_oneThird_stayProbability (k : ℕ) :
    let x₀ : {−1,1}^[k] := fun _ ↦ 1
    pmfExpectation (noiseKernel (1 / 3 : ℝ) (by norm_num) x₀)
      (pointSubcubeIndicator k) = (2 / 3 : ℝ) ^ k := by
  classical
  dsimp
  let x₀ : {−1,1}^[k] := fun _ ↦ 1
  unfold pointSubcubeIndicator pmfExpectation
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq']
  change (noiseKernel (1 / 3 : ℝ) (by norm_num) x₀ x₀).toReal = _
  unfold noiseKernel
  rw [independentProductPMF_apply, ENNReal.toReal_prod]
  have hcoordinate (i : Fin k) :
      (coordinateNoisePMF (1 / 3 : ℝ) (by norm_num) (x₀ i) (x₀ i)).toReal =
        (2 / 3 : ℝ) := by
    simp only [one_div]
    change (coordinateNoisePMF (3⁻¹ : ℝ) (by norm_num) (1 : Sign) 1).toReal = _
    unfold coordinateNoisePMF
    rw [PMF.map_apply]
    simp only [PMF.ofFintype_apply, tsum_fintype]
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, if_true]
    norm_num [correlationKeepProbability]
    change ((⟨(2 / 3 : ℝ), by norm_num⟩ : NNReal) : ℝ) = 2 / 3
    rfl
  simp_rw [hcoordinate]
  rw [Finset.prod_const]
  simp

/-! ## Exercises 9.6--9.7 -/

/-- The tensor power used in Exercise 9.6(b), represented on its canonical product domain. -/
def pmfTensorPower {Ω : Type*} (d : ℕ) (g : Ω → ℝ) (x : Fin d → Ω) : ℝ :=
  ∏ i, g (x i)

/-- Exercise 9.6(b), moment form: moments of a tensor power factor exactly under an independent
product law.  Taking the relevant roots gives the book's `Lᵖ` multiplicativity; `m = 2,4`
are the two cases used by the power trick. -/
theorem exercise9_6_tensorPower_moment
    {Ω : Type*} [Fintype Ω] (p : PMF Ω)
    (d m : ℕ) (g : Ω → ℝ) :
    pmfExpectation (independentProductPMF fun _ : Fin d ↦ p)
        (fun x ↦ pmfTensorPower d g x ^ m) =
      pmfExpectation p (fun x ↦ g x ^ m) ^ d := by
  rw [show (fun x : Fin d → Ω ↦ pmfTensorPower d g x ^ m) =
      fun x ↦ ∏ i, g (x i) ^ m by
    funext x
    exact (Finset.prod_pow Finset.univ m (fun i ↦ g (x i))).symm]
  let q : (i : Fin d) → Ω → ℝ := fun _ x ↦ g x ^ m
  change pmfExpectation (independentProductPMF fun _ : Fin d ↦ p)
      (fun x ↦ ∏ i, q i (x i)) = _
  rw [pmfExpectation_independentProductPMF_prod]
  simp [q]

/-- Exercise 9.6(a), algebraic decomposition: scaling the one-third noise parameter inserts
the geometric factor `(1-δ)ᵏ` on the `k`-th homogeneous component. -/
theorem exercise9_6_scaledNoise_decomposition
    (δ : ℝ) (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    noiseOperator ((1 - δ) * twoFourNoiseRoot) f x =
      ∑ k ∈ Finset.range (n + 1),
        (1 - δ) ^ k * noiseOperator twoFourNoiseRoot (degreePart k f) x := by
  rw [noiseOperator_eq_sum_degreePart]
  apply Finset.sum_congr rfl
  intro k _
  have hhomogeneous := congrFun (noiseOperator_degreePart twoFourNoiseRoot k f) x
  rw [hhomogeneous, mul_pow]
  ring

/-- Exercise 9.6(a), first inequality: Bonami on each homogeneous component followed by
Minkowski's inequality. -/
theorem exercise9_6_scaledNoise_norm_le_sum
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator ((1 - δ) * twoFourNoiseRoot) f) ≤
      ∑ k ∈ Finset.range (n + 1),
        (1 - δ) ^ k * uniformLpNorm 2 (degreePart k f) := by
  have hcoef (k : ℕ) : 0 ≤ (1 - δ) ^ k :=
    pow_nonneg (sub_nonneg.mpr hδ.2) k
  have hdecomp :
      noiseOperator ((1 - δ) * twoFourNoiseRoot) f =
        fun x ↦ ∑ k ∈ Finset.range (n + 1),
          (1 - δ) ^ k * noiseOperator twoFourNoiseRoot (degreePart k f) x := by
    funext x
    exact exercise9_6_scaledNoise_decomposition δ f x
  rw [hdecomp]
  calc
    uniformLpNorm 4
        (fun x ↦ ∑ k ∈ Finset.range (n + 1),
          (1 - δ) ^ k * noiseOperator twoFourNoiseRoot (degreePart k f) x) ≤
        ∑ k ∈ Finset.range (n + 1),
          uniformLpNorm 4 (fun x ↦
            (1 - δ) ^ k * noiseOperator twoFourNoiseRoot (degreePart k f) x) :=
      uniformLpNorm_four_sum_le (Finset.range (n + 1)) _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
        (1 - δ) ^ k * uniformLpNorm 2 (degreePart k f) := by
      apply Finset.sum_le_sum
      intro k _
      rw [uniformLpNorm_four_const_mul ((1 - δ) ^ k) (hcoef k)]
      exact mul_le_mul_of_nonneg_left
        (twoFourHypercontractivity (degreePart k f)) (hcoef k)

private theorem exercise9_6_geometric_square_sum_le
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((1 - δ) ^ k) ^ 2) ≤ 1 / δ ^ 2 := by
  let r := (1 - δ) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hsub : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hr1 : r ≤ 1 := by
    dsimp only [r]
    have hsuble : 1 - δ ≤ 1 := by linarith [hδ.1]
    simpa using (sq_le_sq₀ hsub zero_le_one).2 hsuble
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range N, r ^ k :=
    Finset.sum_nonneg fun k _ ↦ pow_nonneg hr0 k
  have hden : δ ^ 2 ≤ 1 - r := by
    dsimp only [r]
    nlinarith [mul_nonneg hδ.1.le hsub]
  have hgeom :
      (∑ k ∈ Finset.range N, r ^ k) * (1 - r) = 1 - r ^ N :=
    geom_sum_mul_of_le_one hr1 N
  have hmul : δ ^ 2 * (∑ k ∈ Finset.range N, r ^ k) ≤ 1 := by
    calc
      δ ^ 2 * (∑ k ∈ Finset.range N, r ^ k) ≤
          (1 - r) * (∑ k ∈ Finset.range N, r ^ k) :=
        mul_le_mul_of_nonneg_right hden hsum0
      _ = 1 - r ^ N := by rw [mul_comm, hgeom]
      _ ≤ 1 := by nlinarith [pow_nonneg hr0 N]
  have hsum : (∑ k ∈ Finset.range N, r ^ k) ≤ 1 / δ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hδ.1)).2 (by simpa [mul_comm] using hmul)
  calc
    (∑ k ∈ Finset.range N, ((1 - δ) ^ k) ^ 2) =
        ∑ k ∈ Finset.range N, r ^ k := by
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [r]
      calc
        ((1 - δ) ^ k) ^ 2 = (1 - δ) ^ (k * 2) :=
          (pow_mul (1 - δ) k 2).symm
        _ = (1 - δ) ^ (2 * k) := by rw [Nat.mul_comm k 2]
        _ = ((1 - δ) ^ 2) ^ k := pow_mul (1 - δ) 2 k
    _ ≤ 1 / δ ^ 2 := hsum

/-- Exercise 9.6(a), second inequality. -/
theorem exercise9_6_sum_le_inv_mul_norm
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    (∑ k ∈ Finset.range (n + 1),
        (1 - δ) ^ k * uniformLpNorm 2 (degreePart k f)) ≤
      δ⁻¹ * uniformLpNorm 2 f := by
  let s := Finset.range (n + 1)
  let a : ℕ → ℝ := fun k ↦ (1 - δ) ^ k
  let b : ℕ → ℝ := fun k ↦ uniformLpNorm 2 (degreePart k f)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  have hsumA : (∑ k ∈ s, a k ^ 2) ≤ 1 / δ ^ 2 := by
    simpa [s, a] using exercise9_6_geometric_square_sum_le δ hδ (n + 1)
  have hsqrtA : Real.sqrt (∑ k ∈ s, a k ^ 2) ≤ 1 / δ := by
    apply (Real.sqrt_le_iff).2
    constructor
    · exact div_nonneg (by norm_num) hδ.1.le
    · simpa [div_pow] using hsumA
  have hsumB : (∑ k ∈ s, b k ^ 2) = uniformLpNorm 2 f ^ 2 := by
    dsimp only [s, b]
    simp_rw [← fourierWeightAtLevel_eq_uniformLpNorm_degreePart_sq]
    rw [sum_fourierWeightAtLevel_range,
      uniformLpNorm_two_sq_eq_uniformInner, plancherel]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hsqrtB : Real.sqrt (∑ k ∈ s, b k ^ 2) = uniformLpNorm 2 f := by
    rw [hsumB, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (uniformLpNorm_nonneg 2 f)]
  change (∑ k ∈ s, a k * b k) ≤ _
  calc
    (∑ k ∈ s, a k * b k) ≤
        Real.sqrt (∑ k ∈ s, a k ^ 2) *
          Real.sqrt (∑ k ∈ s, b k ^ 2) := hcs
    _ ≤ (1 / δ) * uniformLpNorm 2 f := by
      rw [hsqrtB]
      exact mul_le_mul_of_nonneg_right hsqrtA (uniformLpNorm_nonneg 2 f)
    _ = δ⁻¹ * uniformLpNorm 2 f := by rw [one_div]

/-- Exercise 9.6(a), combined sharp geometric-sum form. -/
theorem exercise9_6_scaledNoise_norm_le_inv
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator ((1 - δ) * twoFourNoiseRoot) f) ≤
      δ⁻¹ * uniformLpNorm 2 f :=
  (exercise9_6_scaledNoise_norm_le_sum δ hδ f).trans
    (exercise9_6_sum_le_inv_mul_norm δ hδ f)

/-- Exercise 9.7's pointwise input: a noise operator applied to a nonnegative function remains
nonnegative. -/
theorem noiseOperator_nonneg
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (hf : ∀ x, 0 ≤ f x) (x : {−1,1}^[n]) :
    0 ≤ noiseOperator ρ f x := by
  rw [noiseOperator_apply_eq_pmfExpectation ρ hρ]
  exact pmfExpectation_nonneg (noiseKernel ρ hρ x) hf

/-- Exercise 2.34, used in Exercise 9.7: taking absolute values before applying noise can only
increase the result. -/
theorem abs_noiseOperator_le_noiseOperator_abs
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (x : {−1,1}^[n]) :
    |noiseOperator ρ f x| ≤ noiseOperator ρ (fun y ↦ |f y|) x := by
  rw [noiseOperator_apply_eq_pmfExpectation ρ hρ,
    noiseOperator_apply_eq_pmfExpectation ρ hρ]
  unfold pmfExpectation
  calc
    |∑ y, (noiseKernel ρ hρ x y).toReal * f y| ≤
        ∑ y, |(noiseKernel ρ hρ x y).toReal * f y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, (noiseKernel ρ hρ x y).toReal * |f y| := by
      apply Finset.sum_congr rfl
      intro y _
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Monotonicity of the normalized `L⁴` quantity under pointwise absolute-value domination. -/
theorem uniformLpNorm_four_mono_abs
    {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (hfg : ∀ x, |f x| ≤ g x) :
    uniformLpNorm 4 f ≤ uniformLpNorm 4 g := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg 4 g)
  rw [uniformLpNorm_four_pow_eq_expect_fourth,
    uniformLpNorm_four_pow_eq_expect_fourth]
  apply Finset.expect_le_expect
  intro x _
  have hpow := pow_le_pow_left₀ (abs_nonneg (f x)) (hfg x) 4
  have hf4 : f x ^ 4 = |f x| ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ f x ^ 4)]
  rw [hf4]
  exact hpow

/-- Exercise 9.7 for the `(2,4)` special case: proving the theorem for nonnegative functions
suffices for all real-valued functions. -/
theorem exercise9_7_twoFour_nonnegative_reduction
    (h_nonnegative : ∀ f : {−1,1}^[n] → ℝ,
      (∀ x, 0 ≤ f x) →
      uniformLpNorm 4 (noiseOperator twoFourNoiseRoot f) ≤ uniformLpNorm 2 f)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator twoFourNoiseRoot f) ≤ uniformLpNorm 2 f := by
  let absF : {−1,1}^[n] → ℝ := fun x ↦ |f x|
  have habsNonneg : ∀ x, 0 ≤ absF x := fun x ↦ abs_nonneg (f x)
  calc
    uniformLpNorm 4 (noiseOperator twoFourNoiseRoot f) ≤
        uniformLpNorm 4 (noiseOperator twoFourNoiseRoot absF) := by
      apply uniformLpNorm_four_mono_abs
      · intro x
        exact abs_noiseOperator_le_noiseOperator_abs twoFourNoiseRoot
          twoFourNoiseRoot_mem_Icc f x
    _ ≤ uniformLpNorm 2 absF := h_nonnegative absF habsNonneg
    _ = uniformLpNorm 2 f := by
      apply (sq_eq_sq₀ (uniformLpNorm_nonneg 2 absF)
        (uniformLpNorm_nonneg 2 f)).1
      rw [uniformLpNorm_two_sq_eq_expect_sq,
        uniformLpNorm_two_sq_eq_expect_sq]
      apply Finset.expect_congr rfl
      intro x _
      rw [sq_abs]

/-- Exercise 9.6(d): the Bonami route and the direct induction close at the same sharp
`(2,4)` statement.  The production theorem is `twoFourHypercontractivity`; this alias is the
book-facing exercise conclusion. -/
theorem exercise9_6_twoFour_conclusion (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 4 (noiseOperator twoFourNoiseRoot f) ≤ uniformLpNorm 2 f :=
  twoFourHypercontractivity f

end FABL
