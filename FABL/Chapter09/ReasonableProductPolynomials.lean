/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.Reasonableness

/-!
# Reasonableness of multilinear polynomials on finite product spaces

Book items: Corollary 9.6 and Exercises 9.2 and 9.4.

Independent variables are represented without an identical-distribution or common-sample-space
assumption: coordinate `i` has its own finite type `Omega i`, law `p i : PMF (Omega i)`, and
realization `X i : Omega i -> Real`.  Their joint law is `independentProductPMF p`.

A multilinear polynomial is represented by its coefficient function on square-free monomials.
The evaluator below recursively separates monomials containing the first variable from those that
do not.  Thus the representation covers every multilinear polynomial and exposes exactly the
decomposition used in Bonami's induction.
-/

open Finset Set Filter
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Multilinear coefficient representation -/

/-- Coefficients of terms not containing the first variable. -/
def multilinearEvenCoefficients
    (a : Finset (Fin (n + 1)) → ℝ) : Finset (Fin n) → ℝ :=
  fun S ↦ a (tailFrequency S)

/-- Coefficients of terms containing the first variable, after removing that variable. -/
def multilinearOddCoefficients
    (a : Finset (Fin (n + 1)) → ℝ) : Finset (Fin n) → ℝ :=
  fun S ↦ a (insert 0 (tailFrequency S))

/-- Evaluation of a multilinear polynomial from its square-free monomial coefficients.

At arity `n + 1`, the definition is the canonical decomposition `x₀ * D + E`. -/
def productMultilinearPolynomial :
    {n : ℕ} → (Finset (Fin n) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, a, _ => a ∅
  | _n + 1, a, x =>
      x 0 * productMultilinearPolynomial (multilinearOddCoefficients a) (Fin.tail x) +
        productMultilinearPolynomial (multilinearEvenCoefficients a) (Fin.tail x)

@[simp] theorem productMultilinearPolynomial_zero
    (x : Fin n → ℝ) :
    productMultilinearPolynomial (fun _ ↦ 0) x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [productMultilinearPolynomial]
      change x 0 * productMultilinearPolynomial (fun _ ↦ 0) (Fin.tail x) +
        productMultilinearPolynomial (fun _ ↦ 0) (Fin.tail x) = 0
      simp only [ih, mul_zero, zero_add]

/-- The coefficient-support formulation of degree at most `k`. -/
def MultilinearDegreeAtMost
    (a : Finset (Fin n) → ℝ) (k : ℕ) : Prop :=
  ∀ S, k < S.card → a S = 0

theorem multilinearEvenCoefficients_degreeAtMost
    {a : Finset (Fin (n + 1)) → ℝ} {k : ℕ}
    (ha : MultilinearDegreeAtMost a k) :
    MultilinearDegreeAtMost (multilinearEvenCoefficients a) k := by
  intro S hS
  apply ha (tailFrequency S)
  simpa only [card_tailFrequency] using hS

theorem multilinearOddCoefficients_degreeAtMost
    {a : Finset (Fin (n + 1)) → ℝ} {k : ℕ}
    (ha : MultilinearDegreeAtMost a (k + 1)) :
    MultilinearDegreeAtMost (multilinearOddCoefficients a) k := by
  intro S hS
  apply ha (insert 0 (tailFrequency S))
  rw [Finset.card_insert_of_notMem (zero_notMem_tailFrequency S), card_tailFrequency]
  omega

/-- A degree-zero coefficient family evaluates to its constant coefficient. -/
theorem productMultilinearPolynomial_eq_const_of_degree_zero
    (a : Finset (Fin n) → ℝ) (ha : MultilinearDegreeAtMost a 0)
    (x : Fin n → ℝ) :
    productMultilinearPolynomial a x = a ∅ := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hodd : multilinearOddCoefficients a = fun _ ↦ 0 := by
        funext S
        apply ha
        rw [Finset.card_insert_of_notMem (zero_notMem_tailFrequency S), card_tailFrequency]
        omega
      have heven := multilinearEvenCoefficients_degreeAtMost ha
      rw [productMultilinearPolynomial, hodd, productMultilinearPolynomial_zero,
        mul_zero, zero_add, ih (multilinearEvenCoefficients a) heven]
      simp [multilinearEvenCoefficients, tailFrequency]

/-! ## A dependent finite-product expectation bridge -/

/-- Fubini for an independent finite product, with the first coordinate integrated inside.
The coordinate sample types may differ. -/
theorem pmfExpectation_independentProductPMF_cons
    {Ω : Fin (n + 1) → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    pmfExpectation (independentProductPMF p) f =
      pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
        (fun x ↦ pmfExpectation (p 0) (fun z ↦ f (Fin.cons z x))) := by
  classical
  unfold pmfExpectation
  rw [show (∑ v : ∀ i, Ω i, (independentProductPMF p v).toReal * f v) =
      ∑ z : Ω 0 × (∀ i : Fin n, Ω i.succ),
        (independentProductPMF p (Fin.cons z.1 z.2)).toReal *
          f (Fin.cons z.1 z.2) by
    exact ((Fin.consEquiv Ω).sum_comp
      (fun v ↦ (independentProductPMF p v).toReal * f v)).symm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [independentProductPMF_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, ENNReal.toReal_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-! ## Moment identities for the induction step -/

/-- Evaluate a coefficient-form multilinear polynomial on coordinate random variables. -/
def productMultilinearRandomVariable
    {Ω : Fin n → Type*}
    (a : Finset (Fin n) → ℝ) (X : ∀ i, Ω i → ℝ)
    (ω : ∀ i, Ω i) : ℝ :=
  productMultilinearPolynomial a fun i ↦ X i (ω i)

@[simp] theorem productMultilinearRandomVariable_cons
    {Ω : Fin (n + 1) → Type*}
    (a : Finset (Fin (n + 1)) → ℝ) (X : ∀ i, Ω i → ℝ)
    (z : Ω 0) (ω : ∀ i : Fin n, Ω i.succ) :
    productMultilinearRandomVariable a X (Fin.cons z ω) =
      X 0 z * productMultilinearRandomVariable
          (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω +
        productMultilinearRandomVariable
          (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω := by
  rw [productMultilinearRandomVariable, productMultilinearPolynomial]
  rfl

/-- The second moment of an affine function of a centered finite random variable. -/
theorem pmfExpectation_centered_affine_sq
    {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    (d e : ℝ) (hmean : pmfExpectation p X = 0) :
    pmfExpectation p (fun z ↦ (X z * d + e) ^ 2) =
      pmfExpectation p (fun z ↦ X z ^ 2) * d ^ 2 + e ^ 2 := by
  rw [show (fun z ↦ (X z * d + e) ^ 2) =
      fun z ↦ X z ^ 2 * d ^ 2 + X z * (2 * d * e) + e ^ 2 by
    funext z
    ring]
  rw [pmfExpectation_add, pmfExpectation_add,
    pmfExpectation_mul_const, pmfExpectation_mul_const,
    pmfExpectation_const, hmean]
  ring

/-- The fourth moment of an affine function when the first and third moments vanish. -/
theorem pmfExpectation_centered_affine_fourth
    {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    (d e : ℝ) (hmean : pmfExpectation p X = 0)
    (hthird : pmfExpectation p (fun z ↦ X z ^ 3) = 0) :
    pmfExpectation p (fun z ↦ (X z * d + e) ^ 4) =
      pmfExpectation p (fun z ↦ X z ^ 4) * d ^ 4 +
        6 * pmfExpectation p (fun z ↦ X z ^ 2) * d ^ 2 * e ^ 2 + e ^ 4 := by
  rw [show (fun z ↦ (X z * d + e) ^ 4) =
      fun z ↦ X z ^ 4 * d ^ 4 + X z ^ 3 * (4 * d ^ 3 * e) +
        X z ^ 2 * (6 * d ^ 2 * e ^ 2) + X z * (4 * d * e ^ 3) + e ^ 4 by
    funext z
    ring]
  rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_add,
    pmfExpectation_add, pmfExpectation_mul_const, pmfExpectation_mul_const,
    pmfExpectation_mul_const, pmfExpectation_mul_const,
    pmfExpectation_const, hmean, hthird]
  ring

/-- Equation (9.2) for a general centered first coordinate and arbitrary independent finite
tail. -/
theorem productMultilinearRandomVariable_secondMoment_cons
    {Ω : Fin (n + 1) → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ)
    (a : Finset (Fin (n + 1)) → ℝ)
    (hmean : pmfExpectation (p 0) (X 0) = 0) :
    pmfExpectation (independentProductPMF p)
        (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) =
      pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2) *
          pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
            (fun ω ↦ productMultilinearRandomVariable
              (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω ^ 2) +
        pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
          (fun ω ↦ productMultilinearRandomVariable
            (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω ^ 2) := by
  rw [pmfExpectation_independentProductPMF_cons]
  simp_rw [productMultilinearRandomVariable_cons,
    pmfExpectation_centered_affine_sq (p 0) (X 0) _ _ hmean]
  rw [pmfExpectation_add, pmfExpectation_const_mul]

/-- Equation (9.1) for a general first coordinate whose first and third moments vanish. -/
theorem productMultilinearRandomVariable_fourthMoment_cons
    {Ω : Fin (n + 1) → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ)
    (a : Finset (Fin (n + 1)) → ℝ)
    (hmean : pmfExpectation (p 0) (X 0) = 0)
    (hthird : pmfExpectation (p 0) (fun z ↦ X 0 z ^ 3) = 0) :
    pmfExpectation (independentProductPMF p)
        (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) =
      pmfExpectation (p 0) (fun z ↦ X 0 z ^ 4) *
          pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
            (fun ω ↦ productMultilinearRandomVariable
              (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω ^ 4) +
        6 * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2) *
          pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
            (fun ω ↦
              productMultilinearRandomVariable
                  (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω ^ 2 *
                productMultilinearRandomVariable
                  (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω ^ 2) +
        pmfExpectation (independentProductPMF (fun i : Fin n ↦ p i.succ))
          (fun ω ↦ productMultilinearRandomVariable
            (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω ^ 4) := by
  rw [pmfExpectation_independentProductPMF_cons]
  simp_rw [productMultilinearRandomVariable_cons,
    pmfExpectation_centered_affine_fourth (p 0) (X 0) _ _ hmean hthird]
  rw [pmfExpectation_add, pmfExpectation_add]
  rw [show (fun ω : ∀ i : Fin n, Ω i.succ ↦
      (6 * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2)) *
          productMultilinearRandomVariable
              (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω ^ 2 *
        productMultilinearRandomVariable
            (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω ^ 2) =
      fun ω ↦ (6 * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2)) *
        (productMultilinearRandomVariable
              (multilinearOddCoefficients a) (fun i ↦ X i.succ) ω ^ 2 *
          productMultilinearRandomVariable
              (multilinearEvenCoefficients a) (fun i ↦ X i.succ) ω ^ 2) by
    funext ω
    ring]
  rw [pmfExpectation_const_mul, pmfExpectation_const_mul]

/-- Cauchy--Schwarz in the exact fourth-moment form needed by Bonami's induction. -/
theorem pmfExpectation_sq_mul_sq_sq_le
    {Ω : Type*} [Fintype Ω] (p : PMF Ω) (d e : Ω → ℝ) :
    pmfExpectation p (fun x ↦ d x ^ 2 * e x ^ 2) ^ 2 ≤
      pmfExpectation p (fun x ↦ d x ^ 4) *
        pmfExpectation p (fun x ↦ e x ^ 4) := by
  have h := pmfExpectation_mul_sq_le_sq_mul_sq p
    (fun x ↦ d x ^ 2) (fun x ↦ e x ^ 2)
  simpa only [show ∀ x, (d x ^ 2) ^ 2 = d x ^ 4 by intro x; ring,
    show ∀ x, (e x ^ 2) ^ 2 = e x ^ 4 by intro x; ring] using h

/-! ## Exercise 9.4 and Corollary 9.6 -/

/-- The general Bonami fourth-moment induction on a finite heterogeneous product space. -/
private theorem reasonableProductPolynomialFourthMoment (n : ℕ) :
    ∀ (k : ℕ) {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
      (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ) (B : ℝ)
      (a : Finset (Fin n) → ℝ),
      (∀ i, pmfExpectation (p i) (X i) = 0) →
      (∀ i, pmfExpectation (p i) (fun z ↦ X i z ^ 3) = 0) →
      (∀ i, IsReasonable (p i) B (X i)) →
      MultilinearDegreeAtMost a k →
      pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) ≤
        max B 9 ^ k *
          pmfExpectation (independentProductPMF p)
            (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) ^ 2 := by
  induction n with
  | zero =>
      intro k Ω _ p X B a _hmean _hthird _hreasonable _hdegree
      change pmfExpectation (independentProductPMF p) (fun _ ↦ a ∅ ^ 4) ≤
        max B 9 ^ k *
          pmfExpectation (independentProductPMF p) (fun _ ↦ a ∅ ^ 2) ^ 2
      rw [pmfExpectation_const, pmfExpectation_const]
      have hM : (1 : ℝ) ≤ max B 9 := le_trans (by norm_num) (le_max_right _ _)
      have hpow : (1 : ℝ) ≤ max B 9 ^ k := one_le_pow₀ hM
      nlinarith [sq_nonneg (a ∅ ^ 2)]
  | succ n ih =>
      intro k Ω _ p X B a hmean hthird hreasonable hdegree
      cases k with
      | zero =>
          have hconstant : productMultilinearRandomVariable a X = fun _ ↦ a ∅ := by
            funext ω
            exact productMultilinearPolynomial_eq_const_of_degree_zero a hdegree _
          rw [hconstant, pmfExpectation_const, pmfExpectation_const]
          norm_num
          rw [show (a ∅ ^ 2) ^ 2 = a ∅ ^ 4 by ring]
      | succ k =>
          let M : ℝ := max B 9
          let tailLaw : PMF (∀ i : Fin n, Ω i.succ) :=
            independentProductPMF fun i : Fin n ↦ p i.succ
          let d : (∀ i : Fin n, Ω i.succ) → ℝ :=
            productMultilinearRandomVariable
              (multilinearOddCoefficients a) (fun i ↦ X i.succ)
          let e : (∀ i : Fin n, Ω i.succ) → ℝ :=
            productMultilinearRandomVariable
              (multilinearEvenCoefficients a) (fun i ↦ X i.succ)
          let m₂ := pmfExpectation (p 0) fun z ↦ X 0 z ^ 2
          let m₄ := pmfExpectation (p 0) fun z ↦ X 0 z ^ 4
          let D₂ := pmfExpectation tailLaw fun ω ↦ d ω ^ 2
          let D₄ := pmfExpectation tailLaw fun ω ↦ d ω ^ 4
          let E₂ := pmfExpectation tailLaw fun ω ↦ e ω ^ 2
          let E₄ := pmfExpectation tailLaw fun ω ↦ e ω ^ 4
          let C := pmfExpectation tailLaw fun ω ↦ d ω ^ 2 * e ω ^ 2
          have hM9 : (9 : ℝ) ≤ M := by
            exact le_max_right B 9
          have hM0 : 0 ≤ M := by linarith
          have hm₂ : 0 ≤ m₂ := pmfExpectation_nonneg _ fun z ↦ sq_nonneg _
          have hm₄ : 0 ≤ m₄ := pmfExpectation_nonneg _ fun z ↦ by positivity
          have hD₂ : 0 ≤ D₂ := pmfExpectation_nonneg _ fun z ↦ sq_nonneg _
          have hD₄ : 0 ≤ D₄ := pmfExpectation_nonneg _ fun z ↦ by positivity
          have hE₂ : 0 ≤ E₂ := pmfExpectation_nonneg _ fun z ↦ sq_nonneg _
          have hE₄ : 0 ≤ E₄ := pmfExpectation_nonneg _ fun z ↦ by positivity
          have hC : 0 ≤ C := pmfExpectation_nonneg _ fun z ↦
            mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have hd : D₄ ≤ M ^ k * D₂ ^ 2 := by
            dsimp only [D₄, D₂, d, tailLaw, M]
            exact ih k (fun i : Fin n ↦ p i.succ) (fun i ↦ X i.succ) B
              (multilinearOddCoefficients a) (fun i ↦ hmean i.succ)
              (fun i ↦ hthird i.succ) (fun i ↦ hreasonable i.succ)
              (multilinearOddCoefficients_degreeAtMost hdegree)
          have he : E₄ ≤ M ^ (k + 1) * E₂ ^ 2 := by
            dsimp only [E₄, E₂, e, tailLaw, M]
            exact ih (k + 1) (fun i : Fin n ↦ p i.succ) (fun i ↦ X i.succ) B
              (multilinearEvenCoefficients a) (fun i ↦ hmean i.succ)
              (fun i ↦ hthird i.succ) (fun i ↦ hreasonable i.succ)
              (multilinearEvenCoefficients_degreeAtMost hdegree)
          have hm₄Bound : m₄ ≤ M * m₂ ^ 2 := by
            have hbase := (hreasonable 0).2
            change m₄ ≤ M * m₂ ^ 2
            change pmfExpectation (p 0) (fun z ↦ X 0 z ^ 4) ≤
              M * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2) ^ 2
            calc
              pmfExpectation (p 0) (fun z ↦ X 0 z ^ 4) ≤
                  B * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2) ^ 2 := hbase
              _ ≤ M * pmfExpectation (p 0) (fun z ↦ X 0 z ^ 2) ^ 2 :=
                mul_le_mul_of_nonneg_right (le_max_left B 9) (sq_nonneg _)
          have hfirst : m₄ * D₄ ≤ M ^ (k + 1) * (m₂ * D₂) ^ 2 := by
            calc
              m₄ * D₄ ≤ (M * m₂ ^ 2) * (M ^ k * D₂ ^ 2) :=
                mul_le_mul hm₄Bound hd hD₄
                  (mul_nonneg hM0 (sq_nonneg m₂))
              _ = M ^ (k + 1) * (m₂ * D₂) ^ 2 := by
                rw [pow_succ]
                ring
          have hCSq : C ^ 2 ≤ D₄ * E₄ := by
            dsimp only [C, D₄, E₄, d, e]
            exact pmfExpectation_sq_mul_sq_sq_le tailLaw d e
          have hProduct : D₄ * E₄ ≤
              ((M ^ (k + 1) / 3) * D₂ * E₂) ^ 2 := by
            have hcoefficient : M ^ k * M ^ (k + 1) ≤
                (M ^ (k + 1) / 3) ^ 2 := by
              rw [pow_succ]
              calc
                M ^ k * (M ^ k * M) = (M ^ k) ^ 2 * M := by ring
                _ ≤ (M ^ k) ^ 2 * (M ^ 2 / 9) := by
                  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
                  nlinarith
                _ = (M ^ k * M / 3) ^ 2 := by ring
            calc
              D₄ * E₄ ≤ (M ^ k * D₂ ^ 2) * (M ^ (k + 1) * E₂ ^ 2) :=
                mul_le_mul hd he hE₄
                  (mul_nonneg (pow_nonneg hM0 _) (sq_nonneg D₂))
              _ = (M ^ k * M ^ (k + 1)) * (D₂ ^ 2 * E₂ ^ 2) := by ring
              _ ≤ (M ^ (k + 1) / 3) ^ 2 * (D₂ ^ 2 * E₂ ^ 2) :=
                mul_le_mul_of_nonneg_right hcoefficient
                  (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              _ = ((M ^ (k + 1) / 3) * D₂ * E₂) ^ 2 := by ring
          have hCross : C ≤ (M ^ (k + 1) / 3) * D₂ * E₂ := by
            have htarget : 0 ≤ (M ^ (k + 1) / 3) * D₂ * E₂ :=
              mul_nonneg
                (mul_nonneg (div_nonneg (pow_nonneg hM0 _) (by norm_num)) hD₂) hE₂
            exact (sq_le_sq₀ hC htarget).1 (hCSq.trans hProduct)
          have hCrossTerm : 6 * m₂ * C ≤
              2 * M ^ (k + 1) * (m₂ * D₂) * E₂ := by
            calc
              6 * m₂ * C ≤ 6 * m₂ * ((M ^ (k + 1) / 3) * D₂ * E₂) :=
                mul_le_mul_of_nonneg_left hCross
                  (mul_nonneg (by norm_num) hm₂)
              _ = 2 * M ^ (k + 1) * (m₂ * D₂) * E₂ := by ring
          have hsecond := productMultilinearRandomVariable_secondMoment_cons
            p X a (hmean 0)
          have hfourth := productMultilinearRandomVariable_fourthMoment_cons
            p X a (hmean 0) (hthird 0)
          change pmfExpectation (independentProductPMF p)
              (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) ≤
            M ^ (k + 1) *
              pmfExpectation (independentProductPMF p)
                (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) ^ 2
          change _ = m₂ * D₂ + E₂ at hsecond
          change _ = m₄ * D₄ + 6 * m₂ * C + E₄ at hfourth
          rw [hfourth, hsecond]
          nlinarith [sq_nonneg (m₂ * D₂), sq_nonneg E₂,
            pow_nonneg hM0 (k + 1)]

/-- Exercise 9.4 / Corollary 9.6 in fourth-moment form for independent finite random
variables with possibly different sample types and laws. -/
theorem reasonableProductPolynomial_fourthMoment
    {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ) (B : ℝ)
    (a : Finset (Fin n) → ℝ) (k : ℕ)
    (hmean : ∀ i, pmfExpectation (p i) (X i) = 0)
    (hthird : ∀ i, pmfExpectation (p i) (fun z ↦ X i z ^ 3) = 0)
    (hreasonable : ∀ i, IsReasonable (p i) B (X i))
    (hdegree : MultilinearDegreeAtMost a k) :
    pmfExpectation (independentProductPMF p)
        (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) ≤
      max B 9 ^ k *
        pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) ^ 2 :=
  reasonableProductPolynomialFourthMoment n k p X B a
    hmean hthird hreasonable hdegree

/-- Corollary 9.6: a degree-at-most-`k` multilinear polynomial in independent centered,
zero-third-moment, `B`-reasonable finite random variables is `max(B,9)^k`-reasonable. -/
theorem reasonableProductPolynomial_isReasonable
    {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ) (B : ℝ)
    (a : Finset (Fin n) → ℝ) (k : ℕ)
    (hmean : ∀ i, pmfExpectation (p i) (X i) = 0)
    (hthird : ∀ i, pmfExpectation (p i) (fun z ↦ X i z ^ 3) = 0)
    (hreasonable : ∀ i, IsReasonable (p i) B (X i))
    (hdegree : MultilinearDegreeAtMost a k) :
    IsReasonable (independentProductPMF p) (max B 9 ^ k)
      (productMultilinearRandomVariable a X) := by
  constructor
  · exact one_le_pow₀ (le_trans (by norm_num) (le_max_right B 9))
  · exact reasonableProductPolynomial_fourthMoment p X B a k
      hmean hthird hreasonable hdegree

/-! ## Exercise 9.2: the sharp degree-one constant -/

/-- The sharp `3` fourth-moment induction for degree-one multilinear polynomials. -/
private theorem degreeOneReasonableProductPolynomialFourthMoment (n : ℕ) :
    ∀ {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
      (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ)
      (a : Finset (Fin n) → ℝ),
      (∀ i, pmfExpectation (p i) (X i) = 0) →
      (∀ i, pmfExpectation (p i) (fun z ↦ X i z ^ 3) = 0) →
      (∀ i, IsReasonable (p i) 3 (X i)) →
      MultilinearDegreeAtMost a 1 →
      pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) ≤
        3 * pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) ^ 2 := by
  induction n with
  | zero =>
      intro Ω _ p X a _hmean _hthird _hreasonable _hdegree
      change pmfExpectation (independentProductPMF p) (fun _ ↦ a ∅ ^ 4) ≤
        3 * pmfExpectation (independentProductPMF p) (fun _ ↦ a ∅ ^ 2) ^ 2
      rw [pmfExpectation_const, pmfExpectation_const]
      nlinarith [sq_nonneg (a ∅ ^ 2)]
  | succ n ih =>
      intro Ω _ p X a hmean hthird hreasonable hdegree
      let tailLaw : PMF (∀ i : Fin n, Ω i.succ) :=
        independentProductPMF fun i : Fin n ↦ p i.succ
      let d : (∀ i : Fin n, Ω i.succ) → ℝ :=
        productMultilinearRandomVariable
          (multilinearOddCoefficients a) (fun i ↦ X i.succ)
      let e : (∀ i : Fin n, Ω i.succ) → ℝ :=
        productMultilinearRandomVariable
          (multilinearEvenCoefficients a) (fun i ↦ X i.succ)
      let d₀ := multilinearOddCoefficients a ∅
      let m₂ := pmfExpectation (p 0) fun z ↦ X 0 z ^ 2
      let m₄ := pmfExpectation (p 0) fun z ↦ X 0 z ^ 4
      let E₂ := pmfExpectation tailLaw fun ω ↦ e ω ^ 2
      let E₄ := pmfExpectation tailLaw fun ω ↦ e ω ^ 4
      have hm₂ : 0 ≤ m₂ := pmfExpectation_nonneg _ fun z ↦ sq_nonneg _
      have hE₂ : 0 ≤ E₂ := pmfExpectation_nonneg _ fun z ↦ sq_nonneg _
      have hoddDegree :
          MultilinearDegreeAtMost (multilinearOddCoefficients a) 0 := by
        simpa using (multilinearOddCoefficients_degreeAtMost (k := 0) hdegree)
      have hdConst : d = fun _ ↦ d₀ := by
        funext ω
        dsimp only [d, d₀, productMultilinearRandomVariable]
        exact productMultilinearPolynomial_eq_const_of_degree_zero
          (multilinearOddCoefficients a) hoddDegree _
      have heBound : E₄ ≤ 3 * E₂ ^ 2 := by
        dsimp only [E₄, E₂, e, tailLaw]
        exact ih (fun i : Fin n ↦ p i.succ) (fun i ↦ X i.succ)
          (multilinearEvenCoefficients a) (fun i ↦ hmean i.succ)
          (fun i ↦ hthird i.succ) (fun i ↦ hreasonable i.succ)
          (multilinearEvenCoefficients_degreeAtMost hdegree)
      have hm₄Bound : m₄ ≤ 3 * m₂ ^ 2 := by
        exact (hreasonable 0).2
      have hfirst : m₄ * d₀ ^ 4 ≤ 3 * (m₂ * d₀ ^ 2) ^ 2 := by
        calc
          m₄ * d₀ ^ 4 ≤ (3 * m₂ ^ 2) * d₀ ^ 4 :=
            mul_le_mul_of_nonneg_right hm₄Bound (by positivity)
          _ = 3 * (m₂ * d₀ ^ 2) ^ 2 := by ring
      have hsecond := productMultilinearRandomVariable_secondMoment_cons
        p X a (hmean 0)
      have hfourth := productMultilinearRandomVariable_fourthMoment_cons
        p X a (hmean 0) (hthird 0)
      have hD₂ : pmfExpectation tailLaw (fun ω ↦ d ω ^ 2) = d₀ ^ 2 := by
        rw [hdConst, pmfExpectation_const]
      have hD₄ : pmfExpectation tailLaw (fun ω ↦ d ω ^ 4) = d₀ ^ 4 := by
        rw [hdConst, pmfExpectation_const]
      have hC : pmfExpectation tailLaw (fun ω ↦ d ω ^ 2 * e ω ^ 2) =
          d₀ ^ 2 * E₂ := by
        rw [hdConst]
        change pmfExpectation tailLaw (fun ω ↦ d₀ ^ 2 * e ω ^ 2) = d₀ ^ 2 * E₂
        rw [pmfExpectation_const_mul]
      change pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 4) ≤
        3 * pmfExpectation (independentProductPMF p)
          (fun ω ↦ productMultilinearRandomVariable a X ω ^ 2) ^ 2
      change _ = m₂ * pmfExpectation tailLaw (fun ω ↦ d ω ^ 2) + E₂ at hsecond
      change _ = m₄ * pmfExpectation tailLaw (fun ω ↦ d ω ^ 4) +
        6 * m₂ * pmfExpectation tailLaw (fun ω ↦ d ω ^ 2 * e ω ^ 2) + E₄ at hfourth
      rw [hD₂] at hsecond
      rw [hD₄, hC] at hfourth
      rw [hfourth, hsecond]
      nlinarith [sq_nonneg (m₂ * d₀ ^ 2), sq_nonneg E₂]

/-- Exercise 9.2 in its general independent-variable form: every degree-one multilinear
polynomial of independent `3`-reasonable variables whose first and third moments vanish is
itself `3`-reasonable. -/
theorem exercise9_2_independent_threeReasonable
    {Ω : Fin n → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, PMF (Ω i)) (X : ∀ i, Ω i → ℝ)
    (a : Finset (Fin n) → ℝ)
    (hmean : ∀ i, pmfExpectation (p i) (X i) = 0)
    (hthird : ∀ i, pmfExpectation (p i) (fun z ↦ X i z ^ 3) = 0)
    (hreasonable : ∀ i, IsReasonable (p i) 3 (X i))
    (hdegree : MultilinearDegreeAtMost a 1) :
    IsReasonable (independentProductPMF p) 3
      (productMultilinearRandomVariable a X) := by
  refine ⟨by norm_num, ?_⟩
  exact degreeOneReasonableProductPolynomialFourthMoment n p X a
    hmean hthird hreasonable hdegree

end FABL
