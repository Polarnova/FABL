/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.OneBitHypercontractivity
public import FABL.Chapter08.GeneralizedFourierFormulas

/-!
# Two-function hypercontractivity and product induction

Book items: equation (9.12), the Weak Two-Function Hypercontractivity Theorem,
the Two-Function Hypercontractivity Induction Theorem, Remark 9.20, and the resulting
`n`-bit `(p,2)` and `(2,q)` specializations from Section 9.4, together with Theorem 9.21.

The induction is first proved for an arbitrary finite coupling.  Its recursively nested
expectation is the finite-probability version of the book's restriction induction; subsequent
bridges identify the uniform-sign instance with the established Boolean-cube noise API.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Finite couplings and their tensor powers -/

/-- The two-function expectation associated with a finite coupling on `Ω × Ω`. -/
noncomputable def pmfCouplingInner
    {Ω : Type*} [Fintype Ω] (κ : PMF (Ω × Ω))
    (f g : Ω → ℝ) : ℝ :=
  pmfExpectation κ fun z ↦ f z.1 * g z.2

/-- Independent product of two finite PMFs, represented on an ordinary product type. -/
noncomputable def pmfProductLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (lawA : PMF A) (lawB : PMF B) : PMF (A × B) :=
  lawA.bind fun a ↦ lawB.map fun b ↦ (a, b)

/-- Fubini's identity for the ordinary two-factor PMF product. -/
theorem pmfExpectation_productLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (lawA : PMF A) (lawB : PMF B) (f : A × B → ℝ) :
    pmfExpectation (pmfProductLaw lawA lawB) f =
      pmfExpectation lawA (fun a ↦ pmfExpectation lawB fun b ↦ f (a, b)) := by
  rw [pmfProductLaw, pmfExpectation_bind]
  apply congrArg (pmfExpectation lawA)
  funext a
  rw [pmfExpectation_map]
  rfl

/-- Weighted finite `L^p` quantities are nonnegative. -/
theorem pmfLpNorm_nonneg
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (p : ℝ) (f : Ω → ℝ) :
    0 ≤ pmfLpNorm law p f := by
  unfold pmfLpNorm
  exact Real.rpow_nonneg
    (pmfExpectation_nonneg law fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p) _

/-- Raising a positive-exponent finite `L^p` quantity back to `p` gives its moment. -/
theorem pmfLpNorm_rpow
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (p : ℝ) (hp : 0 < p)
    (f : Ω → ℝ) :
    |pmfLpNorm law p f| ^ p =
      pmfExpectation law (fun x ↦ |f x| ^ p) := by
  have hmoment : 0 ≤ pmfExpectation law (fun x ↦ |f x| ^ p) :=
    pmfExpectation_nonneg law fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p
  rw [abs_of_nonneg (pmfLpNorm_nonneg law p f)]
  unfold pmfLpNorm
  change Real.rpow
      (Real.rpow (pmfExpectation law (fun x ↦ Real.rpow |f x| p)) p⁻¹) p =
    pmfExpectation law (fun x ↦ Real.rpow |f x| p)
  calc
    Real.rpow
        (Real.rpow (pmfExpectation law (fun x ↦ Real.rpow |f x| p)) p⁻¹) p =
        Real.rpow (pmfExpectation law (fun x ↦ Real.rpow |f x| p)) (p⁻¹ * p) :=
      (Real.rpow_mul hmoment p⁻¹ p).symm
    _ = pmfExpectation law (fun x ↦ Real.rpow |f x| p) := by
      rw [inv_mul_cancel₀ hp.ne']
      exact Real.rpow_one _

/-- A same-exponent nested norm is the ordinary `L^p` norm for the two-factor product law. -/
theorem pmfLpNorm_productLaw
    {A B : Type*} [Fintype A] [Fintype B]
    (lawA : PMF A) (lawB : PMF B) (p : ℝ) (hp : 0 < p)
    (f : A × B → ℝ) :
    pmfLpNorm (pmfProductLaw lawA lawB) p f =
      pmfLpNorm lawA p (fun a ↦ pmfLpNorm lawB p fun b ↦ f (a, b)) := by
  unfold pmfLpNorm
  rw [pmfExpectation_productLaw]
  congr 1
  apply congrArg (pmfExpectation lawA)
  funext a
  exact (pmfLpNorm_rpow lawB p hp (fun b ↦ f (a, b))).symm

/-- Product of two couplings, reordered as a coupling of ordinary product spaces. -/
noncomputable def pmfProductCoupling
    {A B : Type*} [Fintype A] [Fintype B]
    (κA : PMF (A × A)) (κB : PMF (B × B)) :
    PMF ((A × B) × (A × B)) :=
  (pmfProductLaw κA κB).map fun z ↦
    ((z.1.1, z.2.1), (z.1.2, z.2.2))

/-- Remark 9.20, binary heterogeneous tensor step: two base inequalities tensorize over the
product probability space.  Iterating this theorem gives the book's heterogeneous product. -/
theorem twoFunctionHypercontractivity_product
    {A B : Type*} [Fintype A] [Fintype B]
    (lawA : PMF A) (lawB : PMF B)
    (κA : PMF (A × A)) (κB : PMF (B × B))
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hA : ∀ f g : A → ℝ,
      pmfCouplingInner κA f g ≤ pmfLpNorm lawA p f * pmfLpNorm lawA q g)
    (hB : ∀ f g : B → ℝ,
      pmfCouplingInner κB f g ≤ pmfLpNorm lawB p f * pmfLpNorm lawB q g)
    (f g : A × B → ℝ) :
    pmfCouplingInner (pmfProductCoupling κA κB) f g ≤
      pmfLpNorm (pmfProductLaw lawA lawB) p f *
        pmfLpNorm (pmfProductLaw lawA lawB) q g := by
  let F : A → ℝ := fun a ↦ pmfLpNorm lawB p fun b ↦ f (a, b)
  let G : A → ℝ := fun a ↦ pmfLpNorm lawB q fun b ↦ g (a, b)
  have hinner :
      pmfCouplingInner (pmfProductCoupling κA κB) f g =
        pmfExpectation κA (fun zA ↦
          pmfExpectation κB (fun zB ↦
            f (zA.1, zB.1) * g (zA.2, zB.2))) := by
    rw [pmfCouplingInner, pmfProductCoupling, pmfExpectation_map,
      pmfExpectation_productLaw]
    rfl
  rw [hinner]
  calc
    pmfExpectation κA (fun zA ↦
        pmfExpectation κB (fun zB ↦
          f (zA.1, zB.1) * g (zA.2, zB.2))) ≤
        pmfExpectation κA (fun zA ↦ F zA.1 * G zA.2) := by
      apply pmfExpectation_mono
      intro zA
      exact hB (fun b ↦ f (zA.1, b)) (fun b ↦ g (zA.2, b))
    _ = pmfCouplingInner κA F G := rfl
    _ ≤ pmfLpNorm lawA p F * pmfLpNorm lawA q G := hA F G
    _ = pmfLpNorm (pmfProductLaw lawA lawB) p f *
        pmfLpNorm (pmfProductLaw lawA lawB) q g := by
      rw [pmfLpNorm_productLaw lawA lawB p hp f,
        pmfLpNorm_productLaw lawA lawB q hq g]

/-! ## Bridges to Chapter 8's `Fin n` product law -/

/-- Splitting off the last coordinate of a finite vector. -/
def finSnocEquiv (n : ℕ) (Ω : Type*) :
    ((Fin n → Ω) × Ω) ≃ (Fin (n + 1) → Ω) where
  toFun z := Fin.snoc z.1 z.2
  invFun x := (Fin.init x, x (Fin.last n))
  left_inv z := by
    apply Prod.ext
    · exact Fin.init_snoc (n := n) (α := fun _ ↦ Ω) z.2 z.1
    · exact Fin.snoc_last (n := n) (α := fun _ ↦ Ω) z.2 z.1
  right_inv x := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact Fin.snoc_last (x (Fin.last n)) (Fin.init x)
    · exact Fin.snoc_castSucc (x (Fin.last n)) (Fin.init x) j

@[simp] theorem finSnocEquiv_apply (n : ℕ) (Ω : Type*)
    (z : (Fin n → Ω) × Ω) :
    finSnocEquiv n Ω z = Fin.snoc z.1 z.2 := rfl

/-- Fubini recurrence for Chapter 8's product probability law, splitting off the last
coordinate. -/
theorem pmfExpectation_productProbabilityPMF_succ
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (n : ℕ)
    (f : (Fin (n + 1) → Ω) → ℝ) :
    pmfExpectation (productProbabilityPMF law (n + 1)) f =
      pmfExpectation law (fun a ↦
        pmfExpectation (productProbabilityPMF law n) (fun x ↦ f (Fin.snoc x a))) := by
  classical
  unfold pmfExpectation
  rw [show (∑ v : Fin (n + 1) → Ω,
      (productProbabilityPMF law (n + 1) v).toReal * f v) =
      ∑ z : (Fin n → Ω) × Ω,
        (productProbabilityPMF law (n + 1) (finSnocEquiv n Ω z)).toReal *
          f (finSnocEquiv n Ω z) by
    exact ((finSnocEquiv n Ω).sum_comp
      (fun v ↦ (productProbabilityPMF law (n + 1) v).toReal * f v)).symm]
  rw [Fintype.sum_prod_type]
  simp only [finSnocEquiv_apply, productProbabilityPMF_apply,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    ENNReal.toReal_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ x, (∏ i, law (x i)).toReal * (law a).toReal * f (Fin.snoc x a)) =
        ∑ x, (law a).toReal *
          ((∏ i, law (x i)).toReal * f (Fin.snoc x a)) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = (law a).toReal *
        ∑ x, (∏ i, law (x i)).toReal * f (Fin.snoc x a) :=
      (Finset.mul_sum _ _ _).symm

/-- The empty product law is the point mass on the unique empty vector. -/
theorem productProbabilityPMF_zero
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) :
    productProbabilityPMF law 0 = PMF.pure Matrix.vecEmpty := by
  ext x
  have hx : x = Matrix.vecEmpty := Subsingleton.elim _ _
  subst x
  simp [productProbabilityPMF_apply, PMF.pure_apply]

/-- The recursively nested `L^p` norm on `n` independent copies of `(Ω, law)`.
The last coordinate is integrated first in the induction step. -/
noncomputable def iteratedPmfLpNorm
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) :
    (n : ℕ) → ℝ → ((Fin n → Ω) → ℝ) → ℝ
  | 0, _, f => |f Matrix.vecEmpty|
  | n + 1, p, f =>
      pmfLpNorm law p fun a ↦
        iteratedPmfLpNorm law n p fun x ↦ f (Fin.snoc x a)

/-- The recursively nested two-function expectation for `n` independent copies of a coupling. -/
noncomputable def iteratedCouplingInner
    {Ω : Type*} [Fintype Ω] (κ : PMF (Ω × Ω)) :
    (n : ℕ) → ((Fin n → Ω) → ℝ) → ((Fin n → Ω) → ℝ) → ℝ
  | 0, f, g => f Matrix.vecEmpty * g Matrix.vecEmpty
  | n + 1, f, g =>
      pmfExpectation κ fun z ↦
        iteratedCouplingInner κ n
          (fun x ↦ f (Fin.snoc x z.1))
          (fun y ↦ g (Fin.snoc y z.2))

/-- First-coordinate vector of a vector of pairs. -/
def pairVectorFst {Ω : Type*} {n : ℕ} (z : Fin n → Ω × Ω) : Fin n → Ω :=
  fun i ↦ (z i).1

/-- Second-coordinate vector of a vector of pairs. -/
def pairVectorSnd {Ω : Type*} {n : ℕ} (z : Fin n → Ω × Ω) : Fin n → Ω :=
  fun i ↦ (z i).2

@[simp] theorem pairVectorFst_snoc
    {Ω : Type*} {n : ℕ} (z : Fin n → Ω × Ω) (a : Ω × Ω) :
    pairVectorFst (Fin.snoc z a) = Fin.snoc (pairVectorFst z) a.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [pairVectorFst]
  · simp [pairVectorFst]

@[simp] theorem pairVectorSnd_snoc
    {Ω : Type*} {n : ℕ} (z : Fin n → Ω × Ω) (a : Ω × Ω) :
    pairVectorSnd (Fin.snoc z a) = Fin.snoc (pairVectorSnd z) a.2 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [pairVectorSnd]
  · simp [pairVectorSnd]

/-- The zero-fold nested norm is absolute value. -/
@[simp] theorem iteratedPmfLpNorm_zero
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (p : ℝ)
    (f : (Fin 0 → Ω) → ℝ) :
    iteratedPmfLpNorm law 0 p f = |f Matrix.vecEmpty| := rfl

/-- The successor recurrence for the nested product norm. -/
@[simp] theorem iteratedPmfLpNorm_succ
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (n : ℕ) (p : ℝ)
    (f : (Fin (n + 1) → Ω) → ℝ) :
    iteratedPmfLpNorm law (n + 1) p f =
      pmfLpNorm law p fun a ↦
        iteratedPmfLpNorm law n p fun x ↦ f (Fin.snoc x a) := rfl

/-- The zero-fold coupling expectation. -/
@[simp] theorem iteratedCouplingInner_zero
    {Ω : Type*} [Fintype Ω] (κ : PMF (Ω × Ω))
    (f g : (Fin 0 → Ω) → ℝ) :
    iteratedCouplingInner κ 0 f g =
      f Matrix.vecEmpty * g Matrix.vecEmpty := rfl

/-- The successor recurrence for the nested coupling expectation. -/
@[simp] theorem iteratedCouplingInner_succ
    {Ω : Type*} [Fintype Ω] (κ : PMF (Ω × Ω)) (n : ℕ)
    (f g : (Fin (n + 1) → Ω) → ℝ) :
    iteratedCouplingInner κ (n + 1) f g =
      pmfExpectation κ (fun z ↦
        iteratedCouplingInner κ n
          (fun x ↦ f (Fin.snoc x z.1))
          (fun y ↦ g (Fin.snoc y z.2))) := rfl

/-- The recursively nested coupling expectation is expectation under the independent product
of the one-coordinate coupling. -/
theorem iteratedCouplingInner_eq_productProbabilityPMF
    {Ω : Type*} [Fintype Ω] (κ : PMF (Ω × Ω)) (n : ℕ)
    (f g : (Fin n → Ω) → ℝ) :
    iteratedCouplingInner κ n f g =
      pmfExpectation (productProbabilityPMF κ n) (fun z ↦
        f (pairVectorFst z) * g (pairVectorSnd z)) := by
  induction n with
  | zero =>
      rw [iteratedCouplingInner_zero, productProbabilityPMF_zero,
        pmfExpectation_pure]
      have hfst : pairVectorFst (Matrix.vecEmpty : Fin 0 → Ω × Ω) =
          (Matrix.vecEmpty : Fin 0 → Ω) := Subsingleton.elim _ _
      have hsnd : pairVectorSnd (Matrix.vecEmpty : Fin 0 → Ω × Ω) =
          (Matrix.vecEmpty : Fin 0 → Ω) := Subsingleton.elim _ _
      rw [hfst, hsnd]
  | succ n ih =>
      rw [iteratedCouplingInner_succ,
        pmfExpectation_productProbabilityPMF_succ]
      apply congrArg (pmfExpectation κ)
      funext a
      rw [ih]
      apply congrArg (pmfExpectation (productProbabilityPMF κ n))
      funext z
      simp only [pairVectorFst_snoc, pairVectorSnd_snoc]

/-- Coordinatewise pairing identifies vectors of sign pairs with pairs of sign vectors. -/
def signPairVectorEquiv (n : ℕ) :
    (Fin n → Sign × Sign) ≃ ({−1,1}^[n] × {−1,1}^[n]) where
  toFun z := (pairVectorFst z, pairVectorSnd z)
  invFun xy := fun i ↦ (xy.1 i, xy.2 i)
  left_inv z := by
    funext i
    exact Prod.ext rfl rfl
  right_inv xy := by
    exact Prod.ext rfl rfl

@[simp] theorem signPairVectorEquiv_symm_apply
    (n : ℕ) (xy : {−1,1}^[n] × {−1,1}^[n]) (i : Fin n) :
    (signPairVectorEquiv n).symm xy i = (xy.1 i, xy.2 i) := rfl

/-- The independent product of the one-coordinate correlated-sign laws is Chapter 2's
canonical correlated-pair law on the sign cube. -/
theorem productProbabilityPMF_correlatedSignPair_map
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (productProbabilityPMF (correlatedSignPairPMF ρ hρ) n).map
        (signPairVectorEquiv n) = correlatedPairPMF ρ hρ := by
  classical
  ext xy
  rw [PMF.map_apply, tsum_eq_single ((signPairVectorEquiv n).symm xy)]
  · rw [productProbabilityPMF_apply]
    simp only [(signPairVectorEquiv n).apply_symm_apply, if_true,
      signPairVectorEquiv_symm_apply, correlatedSignPairPMF_apply]
    rw [correlatedPairPMF_apply, noiseKernel, independentProductPMF_apply]
    rw [← productProbabilityPMF_uniformSign n, productProbabilityPMF_apply]
    exact Finset.prod_mul_distrib
      (s := Finset.univ)
      (f := fun i ↦ uniformPMF Sign (xy.1 i))
      (g := fun i ↦ coordinateNoisePMF ρ hρ (xy.1 i) (xy.2 i))
  · intro z hz
    have hne : xy ≠ signPairVectorEquiv n z := by
      intro heq
      apply hz
      apply (signPairVectorEquiv n).injective
      simpa using heq.symm
    simp [hne]

/-- The recursively nested norm agrees with Chapter 8's product-law `L^p` norm. -/
theorem iteratedPmfLpNorm_eq_productLpNorm
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (n : ℕ)
    (p : ℝ) (hp : 0 < p) (f : (Fin n → Ω) → ℝ) :
    iteratedPmfLpNorm law n p f = productLpNorm law n p f := by
  induction n with
  | zero =>
      rw [iteratedPmfLpNorm_zero, productLpNorm, productProbabilityPMF_zero]
      unfold pmfLpNorm
      rw [pmfExpectation_pure]
      have habs : 0 ≤ |f Matrix.vecEmpty| := abs_nonneg _
      calc
        |f Matrix.vecEmpty| = Real.rpow |f Matrix.vecEmpty| 1 :=
          (Real.rpow_one _).symm
        _ = Real.rpow |f Matrix.vecEmpty| (p * p⁻¹) := by
          rw [mul_inv_cancel₀ hp.ne']
        _ = Real.rpow (Real.rpow |f Matrix.vecEmpty| p) p⁻¹ :=
          Real.rpow_mul habs p p⁻¹
  | succ n ih =>
      rw [iteratedPmfLpNorm_succ]
      simp_rw [ih]
      rw [productLpNorm]
      unfold pmfLpNorm
      rw [pmfExpectation_productProbabilityPMF_succ]
      congr 1
      apply congrArg (pmfExpectation law)
      funext a
      exact pmfLpNorm_rpow (productProbabilityPMF law n) p hp
        (fun x ↦ f (Fin.snoc x a))

/-! ## The general product induction -/

/-- O'Donnell's Two-Function Hypercontractivity Induction Theorem for a finite base coupling.
No symmetry or special formula for the coupling is needed: positivity of its PMF is exactly what
makes the restriction induction tensorize. -/
theorem twoFunctionHypercontractivity_induction
    {Ω : Type*} [Fintype Ω]
    (law : PMF Ω) (κ : PMF (Ω × Ω)) (p q : ℝ)
    (hbase : ∀ f g : Ω → ℝ,
      pmfCouplingInner κ f g ≤ pmfLpNorm law p f * pmfLpNorm law q g) :
    ∀ (n : ℕ) (f g : (Fin n → Ω) → ℝ),
      iteratedCouplingInner κ n f g ≤
        iteratedPmfLpNorm law n p f * iteratedPmfLpNorm law n q g := by
  intro n
  induction n with
  | zero =>
      intro f g
      simp only [iteratedCouplingInner_zero, iteratedPmfLpNorm_zero]
      calc
        f Matrix.vecEmpty * g Matrix.vecEmpty ≤
            |f Matrix.vecEmpty * g Matrix.vecEmpty| := le_abs_self _
        _ = |f Matrix.vecEmpty| * |g Matrix.vecEmpty| := abs_mul _ _
  | succ n ih =>
      intro f g
      let F : Ω → ℝ := fun a ↦
        iteratedPmfLpNorm law n p fun x ↦ f (Fin.snoc x a)
      let G : Ω → ℝ := fun b ↦
        iteratedPmfLpNorm law n q fun y ↦ g (Fin.snoc y b)
      calc
        iteratedCouplingInner κ (n + 1) f g =
            pmfExpectation κ (fun z ↦
              iteratedCouplingInner κ n
                (fun x ↦ f (Fin.snoc x z.1))
                (fun y ↦ g (Fin.snoc y z.2))) := rfl
        _ ≤ pmfExpectation κ (fun z ↦ F z.1 * G z.2) := by
          apply pmfExpectation_mono
          intro z
          exact ih _ _
        _ = pmfCouplingInner κ F G := rfl
        _ ≤ pmfLpNorm law p F * pmfLpNorm law q G := hbase F G
        _ = iteratedPmfLpNorm law (n + 1) p f *
            iteratedPmfLpNorm law (n + 1) q g := rfl

/-- O'Donnell's Two-Function Hypercontractivity Induction Theorem in Chapter 8's standard
product-PMF presentation. -/
theorem twoFunctionHypercontractivity_product_induction
    {Ω : Type*} [Fintype Ω]
    (law : PMF Ω) (κ : PMF (Ω × Ω)) (p q : ℝ)
    (hp : 0 < p) (hq : 0 < q)
    (hbase : ∀ f g : Ω → ℝ,
      pmfCouplingInner κ f g ≤ pmfLpNorm law p f * pmfLpNorm law q g)
    (n : ℕ) (f g : (Fin n → Ω) → ℝ) :
    pmfExpectation (productProbabilityPMF κ n) (fun z ↦
        f (pairVectorFst z) * g (pairVectorSnd z)) ≤
      productLpNorm law n p f * productLpNorm law n q g := by
  rw [← iteratedCouplingInner_eq_productProbabilityPMF]
  rw [← iteratedPmfLpNorm_eq_productLpNorm law n p hp,
    ← iteratedPmfLpNorm_eq_productLpNorm law n q hq]
  exact twoFunctionHypercontractivity_induction law κ p q hbase n f g

/-! ## The one-bit weak two-function theorem -/

/-- The PMF-weighted norm under the uniform law is the established uniform norm. -/
theorem pmfLpNorm_uniform_eq_uniformLpNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : ℝ) (f : Ω → ℝ) :
    pmfLpNorm (uniformPMF Ω) p f = uniformLpNorm p f := by
  unfold pmfLpNorm uniformLpNorm
  rw [pmfExpectation_uniformPMF_eq_expect]

/-- The one-coordinate noise operator in even/odd affine coordinates. -/
noncomputable def signNoiseOperator (ρ : ℝ) (f : Sign → ℝ) : Sign → ℝ :=
  fun x ↦ signEvenCoeff f + ρ * signOddCoeff f * signValue x

/-- Every function on one sign is its affine-coordinate reconstruction. -/
theorem signNoiseOperator_one (f : Sign → ℝ) :
    signNoiseOperator 1 f = f := by
  funext x
  rw [signNoiseOperator, one_mul]
  exact (sign_affine_reconstruct f x).symm

/-- One-bit noise operators form a multiplicative semigroup. -/
theorem signNoiseOperator_comp (ρ σ : ℝ) (f : Sign → ℝ) :
    signNoiseOperator ρ (signNoiseOperator σ f) = signNoiseOperator (ρ * σ) f := by
  funext x
  simp only [signNoiseOperator, signEvenCoeff, signOddCoeff, signValue]
  norm_num
  ring

/-- Theorem 9.18 for an arbitrary function on the one-sign probability space. -/
theorem signNoiseOperator_pTwo
    (p ρ : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (p - 1))
    (f : Sign → ℝ) :
    pmfLpNorm (uniformPMF Sign) 2 (signNoiseOperator ρ f) ≤
      pmfLpNorm (uniformPMF Sign) p f := by
  rw [pmfLpNorm_uniform_eq_uniformLpNorm, pmfLpNorm_uniform_eq_uniformLpNorm]
  calc
    uniformLpNorm 2 (signNoiseOperator ρ f) ≤
        uniformLpNorm p
          (fun x ↦ signEvenCoeff f + signOddCoeff f * signValue x) := by
      exact oneBit_pTwo p (signEvenCoeff f) (signOddCoeff f) ρ hp1 hp2 hρ0 hρ
    _ = uniformLpNorm p f := by
      congr 1
      funext x
      exact (sign_affine_reconstruct f x).symm

/-- The one-sign correlated expectation is the expected affine coefficient pairing. -/
theorem pmfCouplingInner_correlatedSignPair
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (f g : Sign → ℝ) :
    pmfCouplingInner (correlatedSignPairPMF ρ hρ) f g =
      signEvenCoeff f * signEvenCoeff g +
        ρ * signOddCoeff f * signOddCoeff g := by
  rw [pmfCouplingInner]
  have hpoint (z : Sign × Sign) :
      f z.1 * g z.2 =
        signEvenCoeff f * signEvenCoeff g +
          signEvenCoeff f * signOddCoeff g * signValue z.2 +
          signOddCoeff f * signEvenCoeff g * signValue z.1 +
          signOddCoeff f * signOddCoeff g *
            (signValue z.1 * signValue z.2) := by
    rw [sign_affine_reconstruct f z.1, sign_affine_reconstruct g z.2]
    ring
  simp_rw [hpoint]
  rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_add,
    pmfExpectation_const]
  rw [show pmfExpectation (correlatedSignPairPMF ρ hρ)
      (fun z ↦ signEvenCoeff f * signOddCoeff g * signValue z.2) =
      (signEvenCoeff f * signOddCoeff g) *
        pmfExpectation (correlatedSignPairPMF ρ hρ) (fun z ↦ signValue z.2) by
    exact pmfExpectation_const_mul _ _ _]
  rw [correlatedSignPairPMF_expect_signValue_snd, mul_zero]
  rw [show pmfExpectation (correlatedSignPairPMF ρ hρ)
      (fun z ↦ signOddCoeff f * signEvenCoeff g * signValue z.1) =
      (signOddCoeff f * signEvenCoeff g) *
        pmfExpectation (correlatedSignPairPMF ρ hρ) (fun z ↦ signValue z.1) by
    exact pmfExpectation_const_mul _ _ _]
  rw [correlatedSignPairPMF_expect_signValue_fst, mul_zero]
  rw [show pmfExpectation (correlatedSignPairPMF ρ hρ)
      (fun z ↦ signOddCoeff f * signOddCoeff g *
        (signValue z.1 * signValue z.2)) =
      (signOddCoeff f * signOddCoeff g) *
        pmfExpectation (correlatedSignPairPMF ρ hρ)
          (fun z ↦ signValue z.1 * signValue z.2) by
    exact pmfExpectation_const_mul _ _ _]
  rw [correlatedSignPairPMF_expect_signValue_mul]
  ring

/-- Splitting a one-bit correlation across two self-adjoint noise operators. -/
theorem pmfCouplingInner_correlatedSignPair_split
    (ρ a b : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hab : a * b = ρ)
    (f g : Sign → ℝ) :
    pmfCouplingInner (correlatedSignPairPMF ρ hρ) f g =
      uniformInner (signNoiseOperator a f) (signNoiseOperator b g) := by
  rw [pmfCouplingInner_correlatedSignPair]
  rw [uniformInner, RCLike.wInner_cWeight_eq_expect,
    Fintype.expect_eq_sum_div_card]
  rw [← hab]
  norm_num [signNoiseOperator, signEvenCoeff, signOddCoeff, signValue]
  ring

/-- Split `ρ ≤ √(rs)` into two admissible one-bit noise parameters. -/
theorem exists_nonnegative_correlation_split
    (r s ρ : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (_hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (r * s)) :
    ∃ a b : ℝ,
      0 ≤ a ∧ a ≤ Real.sqrt r ∧
      0 ≤ b ∧ b ≤ Real.sqrt s ∧ a * b = ρ := by
  by_cases hrzero : r = 0
  · have hρzero : ρ = 0 := by
      have : ρ ≤ 0 := by simpa [hrzero] using hρ
      exact le_antisymm this hρ0
    refine ⟨0, 0, by norm_num, ?_, by norm_num, Real.sqrt_nonneg s, ?_⟩
    · simp [hrzero]
    · simp [hρzero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrzero)
    have hsqrtPos : 0 < Real.sqrt r := Real.sqrt_pos.2 hrpos
    refine ⟨Real.sqrt r, ρ / Real.sqrt r, Real.sqrt_nonneg r, le_rfl,
      div_nonneg hρ0 hsqrtPos.le, ?_, ?_⟩
    · apply (div_le_iff₀ hsqrtPos).2
      calc
        ρ ≤ Real.sqrt (r * s) := hρ
        _ = Real.sqrt r * Real.sqrt s := Real.sqrt_mul hr.1 s
        _ = Real.sqrt s * Real.sqrt r := mul_comm _ _
    · field_simp

/-- The Weak Two-Function Hypercontractivity Theorem on one uniform sign. -/
theorem weakTwoFunctionHypercontractivity_oneBit
    (r s ρ : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (r * s))
    (f g : Sign → ℝ) :
    pmfCouplingInner
        (correlatedSignPairPMF ρ ⟨by linarith, by
          have hrs : r * s ≤ 1 := by
            calc
              r * s ≤ 1 * s := mul_le_mul_of_nonneg_right hr.2 hs.1
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
              _ = 1 := one_mul 1
          exact hρ.trans ((Real.sqrt_le_one).2 hrs)⟩) f g ≤
      pmfLpNorm (uniformPMF Sign) (1 + r) f *
        pmfLpNorm (uniformPMF Sign) (1 + s) g := by
  have hrs : r * s ≤ 1 := by
    calc
      r * s ≤ 1 * s := mul_le_mul_of_nonneg_right hr.2 hs.1
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
      _ = 1 := one_mul 1
  let hρIcc : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, hρ.trans ((Real.sqrt_le_one).2 hrs)⟩
  rcases exists_nonnegative_correlation_split r s ρ hr hs hρ0 hρ with
    ⟨a, b, ha0, ha, hb0, hb, hab⟩
  have hfa :
      uniformLpNorm 2 (signNoiseOperator a f) ≤ uniformLpNorm (1 + r) f := by
    rw [← pmfLpNorm_uniform_eq_uniformLpNorm,
      ← pmfLpNorm_uniform_eq_uniformLpNorm]
    exact signNoiseOperator_pTwo (1 + r) a (by linarith [hr.1]) (by linarith [hr.2]) ha0
      (by simpa using ha) f
  have hgb :
      uniformLpNorm 2 (signNoiseOperator b g) ≤ uniformLpNorm (1 + s) g := by
    rw [← pmfLpNorm_uniform_eq_uniformLpNorm,
      ← pmfLpNorm_uniform_eq_uniformLpNorm]
    exact signNoiseOperator_pTwo (1 + s) b (by linarith [hs.1]) (by linarith [hs.2]) hb0
      (by simpa using hb) g
  change pmfCouplingInner (correlatedSignPairPMF ρ hρIcc) f g ≤ _
  rw [pmfCouplingInner_correlatedSignPair_split ρ a b hρIcc hab]
  rw [pmfLpNorm_uniform_eq_uniformLpNorm, pmfLpNorm_uniform_eq_uniformLpNorm]
  calc
    uniformInner (signNoiseOperator a f) (signNoiseOperator b g) ≤
        uniformLpNorm 2 (signNoiseOperator a f) *
          uniformLpNorm 2 (signNoiseOperator b g) :=
      uniformInner_le_uniformLpNorm_mul Real.HolderConjugate.two_two _ _
    _ ≤ uniformLpNorm (1 + r) f * uniformLpNorm (1 + s) g :=
      mul_le_mul hfa hgb (uniformLpNorm_nonneg 2 _) (uniformLpNorm_nonneg (1 + r) _)

/-- Equation (9.12) on one sign. -/
theorem equation9_12_oneBit
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f g : Sign → ℝ) :
    pmfCouplingInner
        (correlatedSignPairPMF ρ ⟨by linarith [hρ.1], hρ.2⟩) f g ≤
      pmfLpNorm (uniformPMF Sign) (1 + ρ) f *
        pmfLpNorm (uniformPMF Sign) (1 + ρ) g := by
  apply weakTwoFunctionHypercontractivity_oneBit ρ ρ ρ hρ hρ hρ.1
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hρ.1]

/-! ## Tensorized weak hypercontractivity -/

/-- The full Weak Two-Function Hypercontractivity Theorem in the recursive finite-product
presentation used by the restriction induction. -/
theorem weakTwoFunctionHypercontractivity
    (n : ℕ) (r s ρ : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (r * s))
    (f g : {−1,1}^[n] → ℝ) :
    iteratedCouplingInner
        (correlatedSignPairPMF ρ ⟨by linarith, by
          have hrs : r * s ≤ 1 := by
            calc
              r * s ≤ 1 * s := mul_le_mul_of_nonneg_right hr.2 hs.1
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
              _ = 1 := one_mul 1
          exact hρ.trans ((Real.sqrt_le_one).2 hrs)⟩) n f g ≤
      iteratedPmfLpNorm (uniformPMF Sign) n (1 + r) f *
        iteratedPmfLpNorm (uniformPMF Sign) n (1 + s) g := by
  apply twoFunctionHypercontractivity_induction
  intro f₁ g₁
  exact weakTwoFunctionHypercontractivity_oneBit r s ρ hr hs hρ0 hρ f₁ g₁

/-- Equation (9.12) in the recursive finite-product presentation. -/
theorem equation9_12
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f g : {−1,1}^[n] → ℝ) :
    iteratedCouplingInner
        (correlatedSignPairPMF ρ ⟨by linarith [hρ.1], hρ.2⟩) n f g ≤
      iteratedPmfLpNorm (uniformPMF Sign) n (1 + ρ) f *
        iteratedPmfLpNorm (uniformPMF Sign) n (1 + ρ) g := by
  apply weakTwoFunctionHypercontractivity n ρ ρ ρ hρ hρ hρ.1
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hρ.1]

/-! ## Standard Boolean-cube forms -/

/-- The recursively nested correlated expectation is the canonical Chapter 2 correlated-pair
expectation on the sign cube. -/
theorem iteratedCouplingInner_correlatedSign_eq_correlatedPair
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f g : {−1,1}^[n] → ℝ) :
    iteratedCouplingInner (correlatedSignPairPMF ρ hρ) n f g =
      pmfExpectation (correlatedPairPMF ρ hρ) (fun xy ↦ f xy.1 * g xy.2) := by
  rw [iteratedCouplingInner_eq_productProbabilityPMF]
  rw [← productProbabilityPMF_correlatedSignPair_map n ρ hρ,
    pmfExpectation_map]
  rfl

/-- The canonical correlated-pair expectation is the inner product with the noise operator. -/
theorem correlatedPairExpectation_eq_uniformInner_noiseOperator
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f g : {−1,1}^[n] → ℝ) :
    pmfExpectation (correlatedPairPMF ρ hρ) (fun xy ↦ f xy.1 * g xy.2) =
      uniformInner f (noiseOperator ρ g) := by
  unfold correlatedPairPMF
  rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  rw [pmfExpectation_uniformPMF_eq_expect]
  rw [uniformInner, RCLike.wInner_cWeight_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  change pmfExpectation (noiseKernel ρ hρ x) (fun y ↦ f x * g y) =
    noiseOperator ρ g x * f x
  rw [pmfExpectation_const_mul, noiseOperator_apply_eq_pmfExpectation ρ hρ]
  ring

/-- Chapter 8's uniform-sign product norm is the established Boolean-cube uniform norm. -/
theorem productLpNorm_uniformSign_eq_uniformLpNorm
    (n : ℕ) (p : ℝ) (f : {−1,1}^[n] → ℝ) :
    productLpNorm (uniformPMF Sign) n p f = uniformLpNorm p f := by
  unfold productLpNorm pmfLpNorm uniformLpNorm
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect]

/-- The Weak Two-Function Hypercontractivity Theorem on the canonical Boolean cube. -/
theorem weakTwoFunctionHypercontractivity_signCube
    (n : ℕ) (r s ρ : ℝ)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ Real.sqrt (r * s))
    (f g : {−1,1}^[n] → ℝ) :
    pmfExpectation
        (correlatedPairPMF ρ ⟨by linarith, by
          have hrs : r * s ≤ 1 := by
            calc
              r * s ≤ 1 * s := mul_le_mul_of_nonneg_right hr.2 hs.1
              _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hs.2 (by norm_num)
              _ = 1 := one_mul 1
          exact hρ.trans ((Real.sqrt_le_one).2 hrs)⟩)
        (fun xy ↦ f xy.1 * g xy.2) ≤
      uniformLpNorm (1 + r) f * uniformLpNorm (1 + s) g := by
  have h := weakTwoFunctionHypercontractivity n r s ρ hr hs hρ0 hρ f g
  rw [iteratedCouplingInner_correlatedSign_eq_correlatedPair] at h
  rw [iteratedPmfLpNorm_eq_productLpNorm (uniformPMF Sign) n (1 + r)
      (by linarith [hr.1]),
    iteratedPmfLpNorm_eq_productLpNorm (uniformPMF Sign) n (1 + s)
      (by linarith [hs.1]),
    productLpNorm_uniformSign_eq_uniformLpNorm,
    productLpNorm_uniformSign_eq_uniformLpNorm] at h
  exact h

/-- Equation (9.12) on the canonical Boolean cube. -/
theorem equation9_12_signCube
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f g : {−1,1}^[n] → ℝ) :
    pmfExpectation
        (correlatedPairPMF ρ ⟨by linarith [hρ.1], hρ.2⟩)
        (fun xy ↦ f xy.1 * g xy.2) ≤
      uniformLpNorm (1 + ρ) f * uniformLpNorm (1 + ρ) g := by
  apply weakTwoFunctionHypercontractivity_signCube n ρ ρ ρ hρ hρ hρ.1
  rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hρ.1]

/-- Stability form of the full `n`-bit `(p,2)` theorem. -/
theorem noiseStability_pSubOne_le_uniformLpNorm_sq
    (n : ℕ) (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : {−1,1}^[n] → ℝ) :
    uniformInner f (noiseOperator (p - 1) f) ≤ uniformLpNorm p f ^ 2 := by
  have hr : p - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h := weakTwoFunctionHypercontractivity_signCube
    n (p - 1) (p - 1) (p - 1) hr hr (by linarith) (f := f) (g := f) (by
      rw [← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith : 0 ≤ p - 1)])
  rw [correlatedPairExpectation_eq_uniformInner_noiseOperator] at h
  have hpEq : 1 + (p - 1) = p := by ring
  simpa only [hpEq, pow_two] using h

/-- The full `n`-bit `(p,2)`-Hypercontractivity Theorem with the sharp correlation. -/
theorem pTwoHypercontractivity
    (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm 2 (noiseOperator (Real.sqrt (p - 1)) f) ≤
      uniformLpNorm p f := by
  let root := Real.sqrt (p - 1)
  have hrootSq : root * root = p - 1 := by
    dsimp [root]
    exact Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  have hinner :
      uniformLpNorm 2 (noiseOperator root f) ^ 2 =
        uniformInner f (noiseOperator (p - 1) f) := by
    calc
      uniformLpNorm 2 (noiseOperator root f) ^ 2 =
          uniformInner (noiseOperator root f) (noiseOperator root f) :=
        uniformLpNorm_two_sq_eq_uniformInner _
      _ = uniformInner f (noiseOperator root (noiseOperator root f)) :=
        uniformInner_noiseOperator_left root f (noiseOperator root f)
      _ = uniformInner f (noiseOperator (root * root) f) := by
        rw [noiseOperator_comp]
      _ = uniformInner f (noiseOperator (p - 1) f) := by rw [hrootSq]
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0)
    (uniformLpNorm_nonneg p f)
  rw [hinner]
  simpa only [pow_two] using
    noiseStability_pSubOne_le_uniformLpNorm_sq n p hp1 hp2 f

/-- The dual `(2,q)` theorem for `q > 2`. -/
theorem twoQHypercontractivity_of_two_lt
    (q : ℝ) (hq : 2 < q) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q (noiseOperator (1 / Real.sqrt (q - 1)) f) ≤
      uniformLpNorm 2 f := by
  let p : ℝ := q / (q - 1)
  have hq1 : 1 < q := lt_trans one_lt_two hq
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
  have hp1 : 1 ≤ p := hpq.symm.lt.le
  have hp2 : p ≤ 2 := by
    dsimp [p]
    rw [div_le_iff₀ (by linarith : 0 < q - 1)]
    linarith
  have hpSub : p - 1 = (q - 1)⁻¹ := by
    dsimp [p]
    field_simp [ne_of_gt (by linarith : 0 < q - 1)]
    ring
  have hroot : Real.sqrt (p - 1) = 1 / Real.sqrt (q - 1) := by
    rw [hpSub, Real.sqrt_inv, one_div]
  let T : ({−1,1}^[n] → ℝ) → ({−1,1}^[n] → ℝ) :=
    noiseOperator (1 / Real.sqrt (q - 1))
  have hbound (g : {−1,1}^[n] → ℝ) :
      uniformLpNorm 2 (T g) ≤ 1 * uniformLpNorm p g := by
    rw [one_mul]
    dsimp [T]
    rw [← hroot]
    exact pTwoHypercontractivity p hp1 hp2 g
  have hdual := selfAdjoint_dual_bound
    p 2 q 2 1 hpq.symm Real.HolderConjugate.two_two T
    (fun g h ↦ uniformInner_noiseOperator_left (1 / Real.sqrt (q - 1)) g h)
    hbound f
  simpa [T] using hdual

/-- The full finite-exponent `n`-bit `(2,q)`-Hypercontractivity Theorem. -/
theorem twoQHypercontractivity
    (q : ℝ) (hq : 2 ≤ q) (f : {−1,1}^[n] → ℝ) :
    uniformLpNorm q (noiseOperator (1 / Real.sqrt (q - 1)) f) ≤
      uniformLpNorm 2 f := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · have hroot : (1 / Real.sqrt ((2 : ℝ) - 1)) = Real.sqrt ((2 : ℝ) - 1) := by
      norm_num
    rw [hroot]
    exact pTwoHypercontractivity (n := n) 2 (by norm_num) (by norm_num) f
  · exact twoQHypercontractivity_of_two_lt q hq f

/-! ## Low-degree norm growth -/

/-- Noise at correlation one is the identity. -/
theorem noiseOperator_one (f : {−1,1}^[n] → ℝ) :
    noiseOperator 1 f = f := by
  funext x
  rw [noiseOperator_fourier_expansion]
  simpa only [one_pow, one_mul] using (fourier_expansion f x).symm

/-- On a degree-`k` function, noise with parameter at least one grows the `L²` norm by at
most the `k`th power of the parameter. -/
theorem uniformLpNorm_two_noiseOperator_le_pow_of_degree
    (rho : ℝ) (hrho : 1 ≤ rho) (f : {−1,1}^[n] → ℝ)
    (k : ℕ) (hdegree : fourierDegree f ≤ k) :
    uniformLpNorm 2 (noiseOperator rho f) ≤ rho ^ k * uniformLpNorm 2 f := by
  have hrho0 : 0 ≤ rho := zero_le_one.trans hrho
  have hright : 0 ≤ rho ^ k * uniformLpNorm 2 f :=
    mul_nonneg (by positivity) (uniformLpNorm_nonneg 2 f)
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hright
  rw [uniformLpNorm_two_sq_eq_uniformInner, parseval, mul_pow,
    uniformLpNorm_two_sq_eq_uniformInner, parseval]
  simp_rw [fourierCoeff_noiseOperator]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hcard : S.card ≤ k
  · have hpow : rho ^ S.card ≤ rho ^ k :=
      pow_le_pow_right₀ hrho hcard
    have hpowSq : (rho ^ S.card) ^ 2 ≤ (rho ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hpow 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpowSq (sq_nonneg (fourierCoeff f S))
  · have hcoeff : fourierCoeff f S = 0 :=
      (fourierDegree_le_iff f k).1 hdegree S (lt_of_not_ge hcard)
    simp [hcoeff]

/-- O'Donnell, Theorem 9.21: low-degree `L^q` norm growth. -/
theorem lowDegree_uniformLpNorm_le
    (q : ℝ) (hq : 2 ≤ q) (f : {−1,1}^[n] → ℝ)
    (k : ℕ) (hdegree : fourierDegree f ≤ k) :
    uniformLpNorm q f ≤
      Real.sqrt (q - 1) ^ k * uniformLpNorm 2 f := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · norm_num
  · let root := Real.sqrt (q - 1)
    have hrootPos : 0 < root := Real.sqrt_pos.2 (by linarith)
    have hrootOne : 1 ≤ root := by
      apply (Real.le_sqrt (by norm_num) (by linarith)).2
      nlinarith
    let g : {−1,1}^[n] → ℝ := noiseOperator root f
    have hrecover : noiseOperator (1 / root) g = f := by
      dsimp [g]
      rw [noiseOperator_comp]
      have hprod : (1 / root) * root = 1 := by field_simp
      rw [hprod, noiseOperator_one]
    have hhyper := twoQHypercontractivity_of_two_lt q hq g
    have hparameter : 1 / Real.sqrt (q - 1) = 1 / root := by rfl
    rw [hparameter, hrecover] at hhyper
    exact hhyper.trans
      (uniformLpNorm_two_noiseOperator_le_pow_of_degree root hrootOne f k hdegree)

end FABL
