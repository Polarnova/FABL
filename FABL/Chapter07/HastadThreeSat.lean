/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.HastadTests
public import FABL.Chapter07.CSP
public import FABL.Chapter07.CSPAlgorithms
public import FABL.Chapter04.RandomRestrictions
public import FABL.Chapter04.Tribes
public import FABL.Chapter06.Pseudorandomness.RandomFunctions

/-!
# Håstad's three-satisfiability reduction

Book items: Exercises 7.20(c)--(d), 7.23--7.29, and Theorem 7.41.

This module contains the finite-cube and predicate transformations used in the proof of Håstad's
three-satisfiability theorem.  Complexity-theoretic hardness is not postulated here; the module
formalizes the pure tester and Fourier implications that precede that external reduction boundary.
-/

open Finset Filter Set
open scoped BigOperators BooleanCube Topology

set_option autoImplicit false

@[expose] public section

namespace FABL

/-! ## Randomized assignments and multilinear extensions -/

/-- The real-valued indicator of a finite sign predicate. -/
def SignPredicate.indicator (P : SignPredicate) : {−1,1}^[P.arity] → ℝ :=
  fun y ↦ if P.accepts y then 1 else 0

/-- O'Donnell, Exercise 7.20(c): the multilinear extension of a sign predicate. -/
noncomputable def SignPredicate.multilinearExtension (P : SignPredicate)
    (μ : Fin P.arity → ℝ) : ℝ :=
  ∑ S, fourierCoeff P.indicator S * ∏ i ∈ S, μ i

/-- A coordinatewise product over a subset factors under an independent product PMF. -/
private theorem pmfExpectation_independentProduct_subsetProd
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (q : ∀ i, α i → ℝ) (S : Finset ι) :
    pmfExpectation (independentProductPMF p)
        (fun x ↦ ∏ i ∈ S, q i (x i)) =
      ∏ i ∈ S, pmfExpectation (p i) (q i) := by
  classical
  let q' : ∀ i, α i → ℝ := fun i x ↦ if i ∈ S then q i x else 1
  have hprod (x : ∀ i, α i) :
      (∏ i ∈ S, q i (x i)) = ∏ i, q' i (x i) := by
    simp [q']
  have hcoordinate (i : ι) :
      pmfExpectation (p i) (q' i) =
        if i ∈ S then pmfExpectation (p i) (q i) else 1 := by
    by_cases hi : i ∈ S
    · simp [q', hi]
    · simp [q', hi, pmfExpectation_const_one]
  calc
    pmfExpectation (independentProductPMF p)
        (fun x ↦ ∏ i ∈ S, q i (x i)) =
        pmfExpectation (independentProductPMF p)
          (fun x ↦ ∏ i, q' i (x i)) := by
      apply congrArg (pmfExpectation (independentProductPMF p))
      funext x
      exact hprod x
    _ = ∏ i, pmfExpectation (p i) (q' i) :=
      pmfExpectation_independentProductPMF_prod p q'
    _ = _ := by
      simp_rw [hcoordinate]
      rw [Finset.prod_ite_mem]
      simp

/-- A Walsh monomial has the product of the prescribed coordinate means under independent
randomized signs. -/
private theorem pmfExpectation_independentSigns_monomial
    {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1)
    (S : Finset (Fin n)) :
    pmfExpectation
        (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
        (monomial S) =
      ∏ i ∈ S, μ i := by
  classical
  let q : (i : Fin n) → Sign → ℝ := fun i b ↦
    if i ∈ S then signValue b else 1
  have hmonomial (y : Fin n → Sign) : monomial S y = ∏ i, q i (y i) := by
    simp [q, monomial]
  rw [show monomial S = fun y ↦ ∏ i, q i (y i) by
    funext y
    exact hmonomial y]
  rw [pmfExpectation_independentProductPMF_prod]
  have hcoordinate (i : Fin n) :
      pmfExpectation (signPMFOfMean (μ i) (hμ i)) (q i) =
        if i ∈ S then μ i else 1 := by
    by_cases hi : i ∈ S
    · simp only [q, if_pos hi]
      exact pmfExpectation_signPMFOfMean (μ i) (hμ i)
    · simp only [q, if_neg hi]
      exact pmfExpectation_const_one _
  simp_rw [hcoordinate]
  rw [Finset.prod_ite_mem]
  simp

/-- O'Donnell, Exercise 7.20(c): evaluating the multilinear extension at the means of
independent randomized signs gives the expected predicate value. -/
theorem SignPredicate.randomizedValue_eq_multilinearExtension
    (P : SignPredicate) (μ : Fin P.arity → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    P.randomizedValue μ hμ = P.multilinearExtension μ := by
  classical
  rw [SignPredicate.randomizedValue, SignPredicate.multilinearExtension]
  change pmfExpectation
      (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
      P.indicator = _
  calc
    _ = pmfExpectation
        (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
        (fun y ↦ ∑ S, fourierCoeff P.indicator S * monomial S y) := by
      congr 1
      funext y
      exact fourier_expansion P.indicator y
    _ = ∑ S, pmfExpectation
        (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
        (fun y ↦ fourierCoeff P.indicator S * monomial S y) := by
      rw [pmfExpectation_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pmfExpectation_const_mul,
        pmfExpectation_independentSigns_monomial μ hμ S]

/-- The zero randomized assignment, whose sign at every queried variable is unbiased. -/
def BoundedCubeFunction.zero (n : ℕ) : BoundedCubeFunction n where
  toFun := fun _ ↦ 0
  mem_Icc := fun _ ↦ by norm_num

@[simp] theorem BoundedCubeFunction.zero_apply {n : ℕ} (x : {−1,1}^[n]) :
    BoundedCubeFunction.zero n x = 0 := rfl

/-- The multilinear extension at the origin is the constant Fourier coefficient. -/
theorem SignPredicate.multilinearExtension_zero (P : SignPredicate) :
    P.multilinearExtension (fun _ ↦ 0) = fourierCoeff P.indicator ∅ := by
  classical
  rw [SignPredicate.multilinearExtension]
  rw [Fintype.sum_eq_single ∅]
  · simp
  · intro S hS
    have hcard : S.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    simp [Finset.prod_const, hcard]

/-- The baseline value of a nonempty finite predicate family is its least constant Fourier
coefficient. -/
noncomputable def predicateFamilyBaseline
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → SignPredicate) : ℝ :=
  (Finset.univ : Finset ι).inf' Finset.univ_nonempty fun j ↦
    fourierCoeff (P j).indicator ∅

/-- Every predicate in a finite family has origin value at least the family baseline. -/
theorem predicateFamilyBaseline_le_multilinearExtension_zero
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → SignPredicate) (j : ι) :
    predicateFamilyBaseline P ≤
      (P j).multilinearExtension (fun _ ↦ 0) := by
  rw [SignPredicate.multilinearExtension_zero]
  exact Finset.inf'_le
    (s := (Finset.univ : Finset ι))
    (f := fun k ↦ fourierCoeff (P k).indicator ∅)
    (Finset.mem_univ j)

/-- O'Donnell, Exercise 7.20(d): for a nonempty finite predicate family, the all-zero
randomized assignment attains at least the minimum constant Fourier coefficient on every
distribution of constraints from that family. -/
theorem predicateFamilyBaseline_le_zeroAssignmentExpectation
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] [Fintype Ω]
    (P : ι → SignPredicate) (law : PMF Ω) (predicateAt : Ω → ι) :
    predicateFamilyBaseline P ≤
      pmfExpectation law fun ω ↦
        (P (predicateAt ω)).randomizedValue (fun _ ↦ 0) (fun _ ↦ by norm_num) := by
  rw [← pmfExpectation_const law (predicateFamilyBaseline P)]
  apply pmfExpectation_mono
  intro ω
  rw [(P (predicateAt ω)).randomizedValue_eq_multilinearExtension]
  exact predicateFamilyBaseline_le_multilinearExtension_zero P (predicateAt ω)

/-! ## The full randomized-assignment extension -/

/-- O'Donnell, Exercise 7.22: Equation (7.4) already holds for the full `[-1,1]`-valued
randomized-assignment semantics of Definition 7.37. -/
theorem hastadAcceptanceProbability_eq_fourierSum_randomizedSigns
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) :
    hastadAcceptanceProbability δ hδ f =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        ∑ S with Odd S.card,
          (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 :=
  hastadAcceptanceProbability_eq_fourierSum δ hδ f

/-- O'Donnell, Exercise 7.22: the Håstad family satisfies the full
Dictator-vs.-No-Notables definition, not merely its Boolean special case. -/
theorem hastad_fullRandomizedAssignment_dictatorVsNoNotables
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    IsDictatorVsNoNotablesTest maxE3LinPredicates
      (1 / 2 : ℝ) (1 - δ) (hastadSoundnessError (2 * δ))
      (hastadDictatorTestFamily δ hδ) :=
  hastad_dictatorVsNoNotables δ hδ

/-! ## Stable versus ordinary influences -/

/-- O'Donnell, Exercise 7.26: a stable influence at correlation in `[0,1]` is at most the
ordinary influence of the same coordinate. -/
theorem stableInfluence_le_influence {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    stableInfluence ρ f i ≤ influence f i := by
  classical
  rw [stableInfluence, influence_eq_sum_sq_fourierCoeff]
  apply Finset.sum_le_sum
  intro S hS
  have hpow : ρ ^ (S.card - 1) ≤ 1 := pow_le_one₀ hρ.1 hρ.2
  exact mul_le_of_le_one_left (sq_nonneg _) hpow

/-- O'Donnell, Exercise 7.26, pure tester bridge: small ordinary influences imply the
small stable influences required by Definition 7.37. -/
theorem HasSmallInfluences.hasSmallStableInfluences {n : ℕ}
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) {f : {−1,1}^[n] → ℝ}
    (hsmall : HasSmallInfluences ε f) :
    HasSmallStableInfluences ε ε f := by
  intro i
  calc
    stableInfluence (1 - ε) f i ≤ influence f i :=
      stableInfluence_le_influence (1 - ε)
        ⟨by linarith [hε.2], by linarith [hε.1]⟩ f i
    _ = stableInfluence 1 f i := (stableInfluence_one_eq_influence f i).symm
    _ ≤ ε := by simpa only [sub_zero] using hsmall i

/-! ## Odd symmetrization -/

/-- Negate precisely the inputs selected by a Boolean mask. -/
def SignPredicate.negateInputs (P : SignPredicate)
    (σ : Fin P.arity → Bool) : SignPredicate where
  arity := P.arity
  accepts y := P.accepts fun i ↦ if σ i then -y i else y i

/-- A predicate family is closed under independently negating predicate inputs. -/
def IsClosedUnderInputNegations (Ψ : Set SignPredicate) : Prop :=
  ∀ P ∈ Ψ, ∀ σ : Fin P.arity → Bool, P.negateInputs σ ∈ Ψ

/-- Independently negate the selected query points and compensate by negating the corresponding
predicate inputs. -/
def SignQueryCheck.negateQueries {n : ℕ} (C : SignQueryCheck n)
    (σ : Fin C.predicate.arity → Bool) : SignQueryCheck n where
  predicate := C.predicate.negateInputs σ
  queries i := if σ i then -C.queries i else C.queries i

/-- Closure under input negations keeps every symmetrized check inside the predicate family. -/
theorem SignQueryCheck.negateQueries_mem {n : ℕ} {C : SignQueryCheck n}
    {Ψ : Set SignPredicate} (hΨ : IsClosedUnderInputNegations Ψ)
    (hC : C.predicate ∈ Ψ) (σ : Fin C.predicate.arity → Bool) :
    (C.negateQueries σ).predicate ∈ Ψ :=
  hΨ C.predicate hC σ

/-- The involution which negates the coordinates selected by a Boolean mask. -/
private def signInputNegationEquiv {r : ℕ} (σ : Fin r → Bool) :
    (Fin r → Sign) ≃ (Fin r → Sign) where
  toFun y i := if σ i then -y i else y i
  invFun y i := if σ i then -y i else y i
  left_inv y := by
    funext i
    by_cases hi : σ i <;> simp [hi]
  right_inv y := by
    funext i
    by_cases hi : σ i <;> simp [hi]

/-- A Walsh monomial records an input-negation mask by the product of its selected signs. -/
private theorem monomial_signInputNegationEquiv {r : ℕ}
    (σ : Fin r → Bool) (S : Finset (Fin r)) (y : Fin r → Sign) :
    monomial S (signInputNegationEquiv σ y) =
      (∏ i ∈ S, if σ i then (-1 : ℝ) else 1) * monomial S y := by
  classical
  simp only [monomial, signInputNegationEquiv, Equiv.coe_fn_mk]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : σ i
  · simp [hi, signValue_neg]
  · simp [hi]

/-- Fourier coefficients transform diagonally under a predicate-input negation. -/
private theorem fourierCoeff_indicator_negateInputs (P : SignPredicate)
    (σ : Fin P.arity → Bool) (S : Finset (Fin P.arity)) :
    fourierCoeff (P.negateInputs σ).indicator S =
      (∏ i ∈ S, if σ i then (-1 : ℝ) else 1) *
        fourierCoeff P.indicator S := by
  classical
  change (𝔼 y : Fin P.arity → Sign,
      (P.negateInputs σ).indicator y * monomial S y) = _
  have hreindex :
      (𝔼 y : Fin P.arity → Sign,
        (P.negateInputs σ).indicator y * monomial S y) =
      𝔼 y : Fin P.arity → Sign,
        P.indicator y * monomial S (signInputNegationEquiv σ y) := by
    exact Fintype.expect_equiv (signInputNegationEquiv σ)
      (fun y ↦ (P.negateInputs σ).indicator y * monomial S y)
      (fun y ↦ P.indicator y * monomial S (signInputNegationEquiv σ y))
      (by
        intro y
        congr 2
        · funext i
          by_cases hi : σ i
          · simp [signInputNegationEquiv, hi]
          · simp [signInputNegationEquiv, hi])
  calc
    _ = 𝔼 y : Fin P.arity → Sign,
        P.indicator y * monomial S (signInputNegationEquiv σ y) := hreindex
    _ = 𝔼 y : Fin P.arity → Sign,
        P.indicator y *
          ((∏ i ∈ S, if σ i then (-1 : ℝ) else 1) * monomial S y) := by
      apply Finset.expect_congr rfl
      intro y _
      rw [monomial_signInputNegationEquiv]
    _ = _ := by
      rw [show (fun y : Fin P.arity → Sign ↦
          P.indicator y *
            ((∏ i ∈ S, if σ i then (-1 : ℝ) else 1) * monomial S y)) =
          fun y ↦ (∏ i ∈ S, if σ i then (-1 : ℝ) else 1) *
            (P.indicator y * monomial S y) by
        funext y
        ring]
      exact (Finset.mul_expect Finset.univ
        (fun y : Fin P.arity → Sign ↦ P.indicator y * monomial S y)
        (∏ i ∈ S, if σ i then (-1 : ℝ) else 1)).symm

/-- Negating predicate inputs is the corresponding sign substitution in its multilinear
extension. -/
private theorem SignPredicate.multilinearExtension_negateInputs
    (P : SignPredicate) (σ : Fin P.arity → Bool) (μ : Fin P.arity → ℝ) :
    (P.negateInputs σ).multilinearExtension μ =
      P.multilinearExtension (fun i ↦ if σ i then -μ i else μ i) := by
  classical
  change (∑ S : Finset (Fin P.arity),
      fourierCoeff (P.negateInputs σ).indicator S * ∏ i ∈ S, μ i) =
    ∑ S : Finset (Fin P.arity), fourierCoeff P.indicator S *
      ∏ i ∈ S, (if σ i then -μ i else μ i)
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_indicator_negateInputs]
  have hprod :
      (∏ i ∈ S, if σ i then -μ i else μ i) =
        (∏ i ∈ S, if σ i then (-1 : ℝ) else 1) * ∏ i ∈ S, μ i := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : σ i <;> simp [hi]
  rw [hprod]
  ring

/-- A negated predicate evaluated at randomized signs is the original predicate evaluated at
the correspondingly negated vector of means. -/
private theorem SignPredicate.randomizedValue_negateInputs
    (P : SignPredicate) (σ : Fin P.arity → Bool)
    (μ : Fin P.arity → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    (P.negateInputs σ).randomizedValue μ hμ =
      P.randomizedValue
        (fun i ↦ if σ i then -μ i else μ i)
        (fun i ↦ by
          by_cases hi : σ i
          · simpa [hi] using (show -μ i ∈ Set.Icc (-1 : ℝ) 1 by
              constructor <;> linarith [(hμ i).1, (hμ i).2])
          · simpa [hi] using hμ i) := by
  rw [SignPredicate.randomizedValue_eq_multilinearExtension,
    SignPredicate.randomizedValue_eq_multilinearExtension,
    SignPredicate.multilinearExtension_negateInputs]

/-- O'Donnell, Exercise 7.23: the odd part of a real-valued cube function. -/
noncomputable def oddPart {n : ℕ} (f : {−1,1}^[n] → ℝ) : {−1,1}^[n] → ℝ :=
  fun x ↦ (f x - f (-x)) / 2

/-- The odd part of a bounded cube function is still bounded by one. -/
noncomputable def BoundedCubeFunction.oddPart {n : ℕ} (f : BoundedCubeFunction n) :
    BoundedCubeFunction n where
  toFun := FABL.oddPart f.toFun
  mem_Icc x := by
    have hx := f.mem_Icc x
    have hnx := f.mem_Icc (-x)
    constructor <;> dsimp only [FABL.oddPart] <;>
      linarith [hx.1, hx.2, hnx.1, hnx.2]

/-- Bounded cube functions are equal when their underlying functions are equal. -/
@[ext] theorem BoundedCubeFunction.ext {n : ℕ} {f g : BoundedCubeFunction n}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  simp_all

@[simp] theorem BoundedCubeFunction.oddPart_apply {n : ℕ}
    (f : BoundedCubeFunction n) (x : {−1,1}^[n]) :
    f.oddPart x = (f x - f (-x)) / 2 := rfl

/-- Odd symmetrization is genuinely odd. -/
theorem odd_oddPart {n : ℕ} (f : {−1,1}^[n] → ℝ) :
    Function.Odd (oddPart f) := by
  intro x
  simp [FABL.oddPart]
  ring

/-- Odd symmetrization fixes every dictator. -/
theorem BoundedCubeFunction.oddPart_ofBoolean_dictator {n : ℕ}
    (i : Fin n) :
    (BoundedCubeFunction.ofBoolean (dictator i)).oddPart =
      BoundedCubeFunction.ofBoolean (dictator i) := by
  apply BoundedCubeFunction.ext
  funext x
  change (signValue (x i) - signValue ((-x) i)) / 2 = signValue (x i)
  rw [Pi.neg_apply, signValue_neg]
  ring

/-- The effective mean contributed by one independent odd-symmetrization choice. -/
private def oddSymmetrizedMean {n : ℕ} (f : BoundedCubeFunction n)
    (x : {−1,1}^[n]) (negate : Bool) : ℝ :=
  if negate then -f (-x) else f x

/-- The mean in an odd-symmetrized query remains in `[-1,1]`. -/
private theorem oddSymmetrizedMean_mem_Icc {n : ℕ} (f : BoundedCubeFunction n)
    (x : {−1,1}^[n]) (negate : Bool) :
    oddSymmetrizedMean f x negate ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases h : negate
  · simp only [oddSymmetrizedMean, if_pos h]
    constructor <;> linarith [(f.mem_Icc (-x)).1, (f.mem_Icc (-x)).2]
  · simpa [oddSymmetrizedMean, h] using f.mem_Icc x

/-- Uniform independent Boolean choices factor a product into the product of coordinatewise
averages. -/
private theorem expect_boolChoices_prod {r : ℕ}
    (a : Fin r → Bool → ℝ) (S : Finset (Fin r)) :
    (𝔼 σ : Fin r → Bool, ∏ i ∈ S, a i (σ i)) =
      ∏ i ∈ S, (a i false + a i true) / 2 := by
  classical
  let q : Fin r → Bool → ℝ := fun i b ↦ if i ∈ S then a i b else 1
  have hprod (σ : Fin r → Bool) :
      (∏ i ∈ S, a i (σ i)) = ∏ i, q i (σ i) := by
    simp [q]
  rw [show (fun σ : Fin r → Bool ↦ ∏ i ∈ S, a i (σ i)) =
      fun σ ↦ ∏ i, q i (σ i) by
        funext σ
        exact hprod σ]
  rw [expect_prod_finArrow]
  have hcoordinate (i : Fin r) :
      (𝔼 b : Bool, q i b) =
        if i ∈ S then (a i false + a i true) / 2 else 1 := by
    by_cases hi : i ∈ S
    · simp only [q, if_pos hi]
      rw [Fintype.expect_eq_sum_div_card]
      norm_num
      ring
    · simp [q, hi]
  simp_rw [hcoordinate]
  rw [Finset.prod_ite_mem]
  simp

/-- A multilinear extension commutes with independently averaging either of two values in each
coordinate. -/
private theorem expect_multilinearExtension_boolChoices
    (P : SignPredicate) (a : Fin P.arity → Bool → ℝ) :
    (𝔼 σ : Fin P.arity → Bool,
      P.multilinearExtension fun i ↦ a i (σ i)) =
      P.multilinearExtension fun i ↦ (a i false + a i true) / 2 := by
  classical
  unfold SignPredicate.multilinearExtension
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  change (𝔼 σ : Fin P.arity → Bool,
      fourierCoeff P.indicator S * ∏ i ∈ S, a i (σ i)) = _
  rw [← expect_boolChoices_prod a S]
  exact (Finset.mul_expect Finset.univ
    (fun σ : Fin P.arity → Bool ↦ ∏ i ∈ S, a i (σ i))
    (fourierCoeff P.indicator S)).symm

/-- The actual independently-negated query checks used in odd symmetrization. -/
noncomputable def SignQueryCheck.oddSymmetrizedValue {n : ℕ}
    (C : SignQueryCheck n) (f : BoundedCubeFunction n) : ℝ :=
  𝔼 σ : Fin C.predicate.arity → Bool,
    (C.negateQueries σ).randomizedValue f

/-- O'Donnell, Exercise 7.23(a): independently using `f(x)` or `-f(-x)` at every query has
exactly the original check's acceptance value on the odd part of `f`. -/
theorem SignQueryCheck.oddSymmetrizedValue_eq_oddPart {n : ℕ}
    (C : SignQueryCheck n) (f : BoundedCubeFunction n) :
    C.oddSymmetrizedValue f = C.randomizedValue f.oddPart := by
  classical
  unfold SignQueryCheck.oddSymmetrizedValue SignQueryCheck.randomizedValue
  have hcheck (σ : Fin C.predicate.arity → Bool) :
      (C.negateQueries σ).predicate.randomizedValue
          (fun i ↦ f ((C.negateQueries σ).queries i))
          (fun i ↦ f.mem_Icc ((C.negateQueries σ).queries i)) =
        C.predicate.randomizedValue
          (fun i ↦ oddSymmetrizedMean f (C.queries i) (σ i))
          (fun i ↦ oddSymmetrizedMean_mem_Icc f (C.queries i) (σ i)) := by
    change (C.predicate.negateInputs σ).randomizedValue
        (fun i ↦ f (if σ i then -C.queries i else C.queries i)) _ = _
    rw [SignPredicate.randomizedValue_negateInputs]
    rw [SignPredicate.randomizedValue_eq_multilinearExtension,
      SignPredicate.randomizedValue_eq_multilinearExtension]
    congr 1
    funext i
    by_cases hi : σ i <;>
      simp [oddSymmetrizedMean, hi]
  simp_rw [hcheck]
  simp_rw [SignPredicate.randomizedValue_eq_multilinearExtension]
  rw [expect_multilinearExtension_boolChoices]
  congr 1

/-- Acceptance probability of the tester obtained by independently odd-symmetrizing every query. -/
noncomputable def SignTester.oddSymmetrizedAcceptanceProbability {n : ℕ}
    (T : SignTester n) (f : BoundedCubeFunction n) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦ (T.check seed).oddSymmetrizedValue f

/-- O'Donnell, Exercise 7.23(a), tester form: odd symmetrization accepts `f` with exactly the
base tester's acceptance probability on `f^odd`. -/
theorem SignTester.oddSymmetrizedAcceptanceProbability_eq_oddPart {n : ℕ}
    (T : SignTester n) (f : BoundedCubeFunction n) :
    T.oddSymmetrizedAcceptanceProbability f =
      T.acceptanceProbability f.oddPart := by
  unfold SignTester.oddSymmetrizedAcceptanceProbability SignTester.acceptanceProbability
  apply congrArg (pmfExpectation T.seedLaw)
  funext seed
  exact (T.check seed).oddSymmetrizedValue_eq_oddPart f

/-- Walsh monomials acquire the parity sign under global input negation. -/
private theorem monomial_neg_input {n : ℕ} (S : Finset (Fin n))
    (x : {−1,1}^[n]) :
    monomial S (-x) = (-1 : ℝ) ^ S.card * monomial S x := by
  simp [monomial, signValue, Finset.prod_neg]

/-- The Fourier transform of precomposition with global negation is the parity multiplier. -/
private theorem fourierCoeff_comp_neg {n : ℕ} (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x ↦ f (-x)) S =
      (-1 : ℝ) ^ S.card * fourierCoeff f S := by
  change (𝔼 x : {−1,1}^[n], f (-x) * monomial S x) = _
  have hreindex :
      (𝔼 x : {−1,1}^[n], f (-x) * monomial S x) =
        𝔼 x : {−1,1}^[n], f x * monomial S (-x) := by
    exact Fintype.expect_equiv (signCubeNegEquiv n)
      (fun x ↦ f (-x) * monomial S x)
      (fun x ↦ f x * monomial S (-x))
      (by
        intro x
        congr 1
        apply congrArg (monomial S)
        funext i
        simp [signCubeNegEquiv])
  calc
    _ = 𝔼 x : {−1,1}^[n], f x * monomial S (-x) := hreindex
    _ = 𝔼 x : {−1,1}^[n],
        (-1 : ℝ) ^ S.card * (f x * monomial S x) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [monomial_neg_input]
      ring
    _ = _ := by
      exact (Finset.mul_expect Finset.univ
        (fun x : {−1,1}^[n] ↦ f x * monomial S x)
        ((-1 : ℝ) ^ S.card)).symm

/-- Odd symmetrization deletes the even Fourier levels and retains the odd levels. -/
theorem fourierCoeff_oddPart {n : ℕ} (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) :
    fourierCoeff (oddPart f) S =
      (1 - (-1 : ℝ) ^ S.card) / 2 * fourierCoeff f S := by
  change (𝔼 x : {−1,1}^[n], oddPart f x * monomial S x) = _
  calc
    (𝔼 x : {−1,1}^[n], oddPart f x * monomial S x) =
        (𝔼 x : {−1,1}^[n],
          (f x * monomial S x - f (-x) * monomial S x) / 2) := by
      apply Finset.expect_congr rfl
      intro x _
      simp only [oddPart]
      ring
    _ = (𝔼 x : {−1,1}^[n],
        (f x * monomial S x - f (-x) * monomial S x)) / 2 := by
      exact (Finset.expect_div Finset.univ
        (fun x : {−1,1}^[n] ↦
          f x * monomial S x - f (-x) * monomial S x) (2 : ℝ)).symm
    _ = ((𝔼 x : {−1,1}^[n], f x * monomial S x) -
        𝔼 x : {−1,1}^[n], f (-x) * monomial S x) / 2 := by
      rw [Finset.expect_sub_distrib]
    _ = (1 - (-1 : ℝ) ^ S.card) / 2 *
        (𝔼 x : {−1,1}^[n], f x * monomial S x) := by
      rw [show (𝔼 x : {−1,1}^[n], f x * monomial S x) =
          fourierCoeff f S by rfl,
        show (𝔼 x : {−1,1}^[n], f (-x) * monomial S x) =
          fourierCoeff (fun x ↦ f (-x)) S by rfl,
        fourierCoeff_comp_neg]
      ring

/-- On an even Fourier level, the odd part has zero coefficient. -/
theorem fourierCoeff_oddPart_of_even {n : ℕ} (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) (hS : Even S.card) :
    fourierCoeff (oddPart f) S = 0 := by
  rw [fourierCoeff_oddPart, hS.neg_one_pow]
  ring

/-- On an odd Fourier level, odd symmetrization preserves the coefficient. -/
theorem fourierCoeff_oddPart_of_odd {n : ℕ} (f : {−1,1}^[n] → ℝ)
    (S : Finset (Fin n)) (hS : Odd S.card) :
    fourierCoeff (oddPart f) S = fourierCoeff f S := by
  rw [fourierCoeff_oddPart, hS.neg_one_pow]
  ring

/-- Odd symmetrization cannot increase any stable influence. -/
theorem stableInfluence_oddPart_le {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (f : {−1,1}^[n] → ℝ) (i : Fin n) :
    stableInfluence ρ (oddPart f) i ≤ stableInfluence ρ f i := by
  classical
  unfold stableInfluence
  apply Finset.sum_le_sum
  intro S hS
  rcases Nat.even_or_odd S.card with hEven | hOdd
  · rw [fourierCoeff_oddPart_of_even f S hEven]
    simpa using mul_nonneg (pow_nonneg hρ.1 (S.card - 1))
      (sq_nonneg (fourierCoeff f S))
  · rw [fourierCoeff_oddPart_of_odd f S hOdd]

/-- Odd symmetrization transports any function property that is closed under taking odd parts.

This is the property-parametric form of Exercise 7.23 used when the input property also records a
specific smoothing representation. -/
theorem SignTester.oddSymmetrization_preserves_parameters_of_property {n : ℕ}
    (T : SignTester n) (property : BoundedCubeFunction n → Prop) (β bound : ℝ)
    (hproperty : ∀ f, property f → property f.oddPart)
    (hcomplete : ∀ i : Fin n,
      β ≤ T.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i)))
    (hsoundOdd : ∀ f : BoundedCubeFunction n,
      Function.Odd f.toFun → property f →
      T.acceptanceProbability f ≤ bound) :
    (∀ i : Fin n,
      β ≤ T.oddSymmetrizedAcceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i))) ∧
    ∀ f : BoundedCubeFunction n, property f →
      T.oddSymmetrizedAcceptanceProbability f ≤ bound := by
  constructor
  · intro i
    rw [T.oddSymmetrizedAcceptanceProbability_eq_oddPart,
      BoundedCubeFunction.oddPart_ofBoolean_dictator]
    exact hcomplete i
  · intro f hf
    rw [T.oddSymmetrizedAcceptanceProbability_eq_oddPart]
    exact hsoundOdd f.oddPart (odd_oddPart f.toFun) (hproperty f hf)

/-- O'Donnell, Exercise 7.23(b): odd symmetrization preserves dictator completeness and extends
soundness from odd functions to arbitrary bounded functions without changing the parameters. -/
theorem SignTester.oddSymmetrization_preserves_parameters {n : ℕ}
    (T : SignTester n) (β ε δ bound : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hcomplete : ∀ i : Fin n,
      β ≤ T.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i)))
    (hsoundOdd : ∀ f : BoundedCubeFunction n,
      Function.Odd f.toFun →
      HasSmallStableInfluences ε δ f.toFun →
      T.acceptanceProbability f ≤ bound) :
    (∀ i : Fin n,
      β ≤ T.oddSymmetrizedAcceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i))) ∧
    ∀ f : BoundedCubeFunction n,
      HasSmallStableInfluences ε δ f.toFun →
      T.oddSymmetrizedAcceptanceProbability f ≤ bound := by
  apply T.oddSymmetrization_preserves_parameters_of_property
    (fun f ↦ HasSmallStableInfluences ε δ f.toFun) β bound
  · intro f hf i
    change stableInfluence (1 - δ) (oddPart f.toFun) i ≤ ε
    exact (stableInfluence_oddPart_le (1 - δ)
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ f.toFun i).trans (hf i)
  · exact hcomplete
  · exact hsoundOdd

/-! ## Original BLR analysis -/

/-- The original three-query BLR test in sign notation. -/
@[reducible] noncomputable def originalBLRTester (n : ℕ) : SignTester n where
  Seed := {−1,1}^[n] × {−1,1}^[n]
  seedFintype := inferInstance
  seedLaw := (uniformPMF {−1,1}^[n]).bind fun x ↦
    (uniformPMF {−1,1}^[n]).map fun y ↦ (x, y)
  check seed :=
    { predicate := e3LinPredicate 1
      queries := fun i ↦
        ![seed.1, seed.2, scaledPointwiseProduct 1 seed.1 seed.2]
          (Fin.cast (by rfl) i) }

/-- The original BLR acceptance formula for bounded real-valued cube functions. -/
theorem originalBLRTester_acceptanceProbability_eq_fourierSum {n : ℕ}
    (f : BoundedCubeFunction n) :
    (originalBLRTester n).acceptanceProbability f =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        ∑ S, fourierCoeff f.toFun S ^ 3 := by
  unfold SignTester.acceptanceProbability
  change pmfExpectation
      ((uniformPMF {−1,1}^[n]).bind fun x ↦
        (uniformPMF {−1,1}^[n]).map fun y ↦ (x, y))
      (fun seed ↦ ((originalBLRTester n).check seed).randomizedValue f) = _
  rw [pmfExpectation_bind]
  simp only [pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
  have hcheck (x y : {−1,1}^[n]) :
      ((originalBLRTester n).check (x, y)).randomizedValue f =
        (1 + signValue (1 : Sign) * f x * f y *
          f (scaledPointwiseProduct 1 x y)) / 2 := by
    change (e3LinPredicate 1).randomizedValue
      ![f x, f y, f (scaledPointwiseProduct 1 x y)]
        (fun i ↦ by
          change Fin 3 at i
          fin_cases i <;> exact f.mem_Icc _) = _
    rw [e3LinPredicate_randomizedValue]
    simp
  simp_rw [hcheck]
  calc
    (𝔼 x, 𝔼 y,
        (1 + signValue (1 : Sign) * f x * f y *
          f (scaledPointwiseProduct 1 x y)) / 2) =
          (1 : ℝ) / 2 + (1 : ℝ) / 2 *
          (𝔼 x, 𝔼 y,
            f x * f y * f (scaledPointwiseProduct 1 x y)) := by
      simp only [signValue_one, one_mul]
      calc
        (𝔼 x, 𝔼 y,
            (1 + f x * f y * f (scaledPointwiseProduct 1 x y)) / 2) =
            Finset.expect Finset.univ (fun x : {−1,1}^[n] ↦
              (1 : ℝ) / 2 + (1 : ℝ) / 2 *
                Finset.expect Finset.univ (fun y : {−1,1}^[n] ↦
                  f x * f y * f (scaledPointwiseProduct 1 x y))) := by
          apply Finset.expect_congr rfl
          intro x _
          rw [show (fun y ↦
              (1 + f x * f y * f (scaledPointwiseProduct 1 x y)) / 2) =
              fun y ↦ (1 : ℝ) / 2 + (1 : ℝ) / 2 *
                (f x * f y * f (scaledPointwiseProduct 1 x y)) by
            funext y
            ring]
          rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
        _ = _ := by
          rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    _ = _ := by
      have hnoise : noiseOperator 1 f.toFun = f.toFun := by
        funext x
        calc
          noiseOperator 1 f.toFun x =
              ∑ S, 1 ^ S.card * fourierCoeff f.toFun S * monomial S x :=
            noiseOperator_fourier_expansion 1 f.toFun x
          _ = ∑ S, fourierCoeff f.toFun S * monomial S x := by simp
          _ = f.toFun x := (fourier_expansion f.toFun x).symm
      have hcore := expect_hastadCore_eq_fourierSum (n := n) 1 f.toFun (1 : Sign)
      rw [hnoise] at hcore
      simp only [signValue_one, one_pow, one_mul] at hcore
      exact congrArg ((1 : ℝ) / 2 + (1 : ℝ) / 2 * ·) hcore

/-- Every dictator passes the original BLR test. -/
theorem originalBLRTester_acceptanceProbability_dictator {n : ℕ} (i : Fin n) :
    (originalBLRTester n).acceptanceProbability
      (BoundedCubeFunction.ofBoolean (dictator i)) = 1 := by
  rw [originalBLRTester_acceptanceProbability_eq_fourierSum]
  have hdictator : (dictator i).toReal = monomial {i} := by
    funext x
    exact dictator_toReal_eq_monomial_singleton i x
  change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      ∑ S, fourierCoeff (dictator i).toReal S ^ 3 = 1
  rw [hdictator]
  simp [fourierCoeff_monomial]
  norm_num

/-! ## Query-noise transformation -/

/-- Applying the noise operator to a bounded cube function preserves the interval `[-1,1]`. -/
noncomputable def BoundedCubeFunction.noise {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (f : BoundedCubeFunction n) :
    BoundedCubeFunction n where
  toFun := noiseOperator ρ f.toFun
  mem_Icc x := by
    rw [noiseOperator_apply_eq_pmfExpectation ρ hρ]
    constructor
    · rw [← pmfExpectation_const (noiseKernel ρ hρ x) (-1 : ℝ)]
      exact pmfExpectation_mono _ fun y ↦ (f.mem_Icc y).1
    · rw [← pmfExpectation_const (noiseKernel ρ hρ x) (1 : ℝ)]
      exact pmfExpectation_mono _ fun y ↦ (f.mem_Icc y).2

@[simp] theorem BoundedCubeFunction.noise_apply {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (f : BoundedCubeFunction n)
    (x : {−1,1}^[n]) :
    f.noise ρ hρ x = noiseOperator ρ f.toFun x := rfl

/-- A predicate's multilinear extension commutes with independent expectation in its input
coordinates. -/
private theorem pmfExpectation_multilinearExtension_independentProduct
    (P : SignPredicate)
    {α : Fin P.arity → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (a : ∀ i, α i → ℝ) :
    pmfExpectation (independentProductPMF p)
        (fun y ↦ P.multilinearExtension fun i ↦ a i (y i)) =
      P.multilinearExtension fun i ↦ pmfExpectation (p i) (a i) := by
  classical
  unfold SignPredicate.multilinearExtension
  rw [pmfExpectation_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [pmfExpectation_const_mul,
    pmfExpectation_independentProduct_subsetProd]

/-- O'Donnell, Exercise 7.24: before each predicate input, independently replace the query by a
`(1-δ)`-correlated query and then evaluate the bounded function there. -/
noncomputable def SignQueryCheck.noisePreprocessedValue {n : ℕ}
    (C : SignQueryCheck n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) : ℝ :=
  let hρ : (1 - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  pmfExpectation
    (independentProductPMF fun i ↦ noiseKernel (1 - δ) hρ (C.queries i))
    fun noisyQueries ↦
      C.predicate.randomizedValue
        (fun i ↦ f (noisyQueries i))
        (fun i ↦ f.mem_Icc (noisyQueries i))

/-- O'Donnell, Exercise 7.24(a): independently adding `(1-δ)`-correlated query noise is exactly
the same as running the original check on `T_{1-δ} f`. -/
theorem SignQueryCheck.noisePreprocessedValue_eq_noiseOperator {n : ℕ}
    (C : SignQueryCheck n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) :
    C.noisePreprocessedValue δ hδ f =
      C.randomizedValue
        (f.noise (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) := by
  classical
  let hρ : (1 - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  unfold SignQueryCheck.noisePreprocessedValue SignQueryCheck.randomizedValue
  dsimp only
  calc
    pmfExpectation
        (independentProductPMF fun i ↦
          noiseKernel (1 - δ) hρ (C.queries i))
        (fun noisyQueries ↦
          C.predicate.randomizedValue
            (fun i ↦ f (noisyQueries i))
            (fun i ↦ f.mem_Icc (noisyQueries i))) =
        pmfExpectation
          (independentProductPMF fun i ↦
            noiseKernel (1 - δ) hρ (C.queries i))
          (fun noisyQueries ↦
            C.predicate.multilinearExtension fun i ↦ f (noisyQueries i)) := by
      apply congrArg (pmfExpectation
        (independentProductPMF fun i ↦
          noiseKernel (1 - δ) hρ (C.queries i)))
      funext noisyQueries
      rw [SignPredicate.randomizedValue_eq_multilinearExtension]
    _ = C.predicate.multilinearExtension fun i ↦
        pmfExpectation (noiseKernel (1 - δ) hρ (C.queries i)) f.toFun :=
      pmfExpectation_multilinearExtension_independentProduct
        C.predicate
        (fun i ↦ noiseKernel (1 - δ) hρ (C.queries i))
        (fun _ y ↦ f y)
    _ = C.predicate.multilinearExtension fun i ↦
        noiseOperator (1 - δ) f.toFun (C.queries i) := by
      congr 1
      funext i
      rw [noiseOperator_apply_eq_pmfExpectation (1 - δ) hρ]
    _ = C.predicate.randomizedValue
        (fun i ↦ noiseOperator (1 - δ) f.toFun (C.queries i)) _ := by
      rw [SignPredicate.randomizedValue_eq_multilinearExtension]

/-- Acceptance probability after independently adding noise before every tester query. -/
noncomputable def SignTester.noisePreprocessedAcceptanceProbability {n : ℕ}
    (T : SignTester n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦
    (T.check seed).noisePreprocessedValue δ hδ f

/-- O'Donnell, Exercise 7.24(a), tester form: query-noise preprocessing runs the old tester on
the noise operator. -/
theorem SignTester.noisePreprocessedAcceptanceProbability_eq_noiseOperator {n : ℕ}
    (T : SignTester n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) :
    T.noisePreprocessedAcceptanceProbability δ hδ f =
      T.acceptanceProbability
        (f.noise (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) := by
  unfold SignTester.noisePreprocessedAcceptanceProbability
    SignTester.acceptanceProbability
  apply congrArg (pmfExpectation T.seedLaw)
  funext seed
  exact (T.check seed).noisePreprocessedValue_eq_noiseOperator δ hδ f

/-- The finite tester obtained by materializing the independent noisy queries in its seed. -/
@[reducible] noncomputable def SignTester.noisePreprocessed {n : ℕ}
    (T : SignTester n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : SignTester n where
  Seed := Σ seed : T.Seed,
    Fin (T.check seed).predicate.arity → {−1,1}^[n]
  seedFintype := inferInstance
  seedLaw := T.seedLaw.bind fun seed ↦
    let hρ : (1 - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    (independentProductPMF fun i ↦
      noiseKernel (1 - δ) hρ ((T.check seed).queries i)).map fun queries ↦
        ⟨seed, queries⟩
  check sample :=
    { predicate := (T.check sample.1).predicate
      queries := sample.2 }

/-- Materializing query noise in the tester seed preserves the numerical preprocessing
semantics. -/
theorem SignTester.noisePreprocessed_acceptanceProbability {n : ℕ}
    (T : SignTester n) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) :
    (T.noisePreprocessed δ hδ).acceptanceProbability f =
      T.noisePreprocessedAcceptanceProbability δ hδ f := by
  unfold SignTester.acceptanceProbability
    SignTester.noisePreprocessedAcceptanceProbability
  change pmfExpectation
      (T.seedLaw.bind fun seed ↦
        let hρ : (1 - δ) ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        (independentProductPMF fun i ↦
          noiseKernel (1 - δ) hρ ((T.check seed).queries i)).map fun queries ↦
            ⟨seed, queries⟩)
      (fun sample ↦ ((T.noisePreprocessed δ hδ).check sample).randomizedValue f) = _
  rw [pmfExpectation_bind]
  apply congrArg (pmfExpectation T.seedLaw)
  funext seed
  rw [pmfExpectation_map]
  rfl

/-- Materializing query noise preserves the predicate family used by a tester. -/
theorem SignTester.noisePreprocessed_usesPredicates {n : ℕ}
    (T : SignTester n) (Ψ : Set SignPredicate) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (huses : T.UsesPredicates Ψ) :
    (T.noisePreprocessed δ hδ).UsesPredicates Ψ := by
  intro sample
  exact huses sample.1

/-- Odd BLR is numerically the independent odd symmetrization of the original BLR test. -/
theorem originalBLRTester_oddSymmetrizedAcceptanceProbability_eq_oddBLR {n : ℕ}
    (f : BoundedCubeFunction n) :
    (originalBLRTester n).oddSymmetrizedAcceptanceProbability f =
      oddBLRAcceptanceProbability f := by
  rw [(originalBLRTester n).oddSymmetrizedAcceptanceProbability_eq_oddPart,
    originalBLRTester_acceptanceProbability_eq_fourierSum]
  change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      ∑ S, fourierCoeff (oddPart f.toFun) S ^ 3 =
    hastadAcceptanceProbability 0 (by norm_num) f
  rw [hastadAcceptanceProbability_eq_fourierSum]
  congr 2
  simp only [sub_zero, one_pow, one_mul]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  rcases Nat.even_or_odd S.card with hSeven | hSodd
  · rw [fourierCoeff_oddPart_of_even f.toFun S hSeven]
    simp [Nat.not_odd_iff_even.mpr hSeven]
  · rw [fourierCoeff_oddPart_of_odd f.toFun S hSodd]
    simp [hSodd]

/-- Taking the odd part commutes with applying the noise operator. -/
theorem BoundedCubeFunction.noise_oddPart {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (f : BoundedCubeFunction n) :
    (f.noise ρ hρ).oddPart = f.oddPart.noise ρ hρ := by
  apply BoundedCubeFunction.ext
  funext x
  change FABL.oddPart (noiseOperator ρ f.toFun) x =
    noiseOperator ρ (FABL.oddPart f.toFun) x
  rw [fourier_expansion (FABL.oddPart (noiseOperator ρ f.toFun)) x,
    fourier_expansion (noiseOperator ρ (FABL.oddPart f.toFun)) x]
  apply Finset.sum_congr rfl
  intro S _
  rw [fourierCoeff_oddPart, fourierCoeff_noiseOperator,
    fourierCoeff_noiseOperator, fourierCoeff_oddPart]
  ring

/-- A bounded function is a fixed-noise smoothing of a function with small stable influences. -/
def IsNoiseOfSmallStableInfluences {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (ε : ℝ)
    (g : BoundedCubeFunction n) : Prop :=
  ∃ f : BoundedCubeFunction n,
    HasSmallStableInfluences ε ε f.toFun ∧ g = f.noise ρ hρ

/-- The fixed-noise small-influence property is closed under odd symmetrization. -/
theorem IsNoiseOfSmallStableInfluences.oddPart {n : ℕ} (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (g : BoundedCubeFunction n)
    (hg : IsNoiseOfSmallStableInfluences ρ hρ ε g) :
    IsNoiseOfSmallStableInfluences ρ hρ ε g.oddPart := by
  obtain ⟨f, hf, rfl⟩ := hg
  refine ⟨f.oddPart, ?_, f.noise_oddPart ρ hρ⟩
  intro i
  change stableInfluence (1 - ε) (FABL.oddPart f.toFun) i ≤ ε
  exact (stableInfluence_oddPart_le (1 - ε)
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ f.toFun i).trans (hf i)

/-- The original BLR cube analysis bounds an odd smoothing once the three copies of the
smoothing correlation are combined into the effective noise. -/
theorem originalBLRTester_acceptanceProbability_odd_noise_le
    {n : ℕ} (ε ρ : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hρnonneg : 0 ≤ ρ)
    (hcutoff : ε ≤ 1 - ρ ^ 2) (f : BoundedCubeFunction n)
    (hsmall : HasSmallStableInfluences ε ε f.toFun) :
    (originalBLRTester n).acceptanceProbability (f.noise ρ hρ).oddPart ≤
      (1 : ℝ) / 2 + Real.sqrt ε / 2 := by
  let g := (f.noise ρ hρ).oddPart
  have hcoeff (S : Finset (Fin n)) : fourierCoeff g.toFun S ≤ Real.sqrt ε := by
    rcases Nat.even_or_odd S.card with hSeven | hSodd
    · change fourierCoeff (FABL.oddPart (noiseOperator ρ f.toFun)) S ≤ _
      rw [fourierCoeff_oddPart_of_even _ S hSeven]
      exact Real.sqrt_nonneg ε
    · obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (Odd.pos hSodd)
      have hσnonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
      have hstableTerm :
          (1 - ε) ^ (S.card - 1) * fourierCoeff f.toFun S ^ 2 ≤
            stableInfluence (1 - ε) f.toFun i := by
        unfold stableInfluence
        exact Finset.single_le_sum
          (s := Finset.univ.filter fun T ↦ i ∈ T)
          (f := fun T ↦ (1 - ε) ^ (T.card - 1) * fourierCoeff f.toFun T ^ 2)
          (fun T _ ↦ mul_nonneg (pow_nonneg hσnonneg _) (sq_nonneg _))
          (by simp [hi])
      have hρsqNonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      have hρsqOne : ρ ^ 2 ≤ 1 := pow_le_one₀ hρnonneg hρ.2
      have hρsqSigma : ρ ^ 2 ≤ 1 - ε := by linarith
      have hpower : ρ ^ (2 * S.card) ≤ (1 - ε) ^ (S.card - 1) := by
        calc
          ρ ^ (2 * S.card) = (ρ ^ 2) ^ S.card := pow_mul ρ 2 S.card
          _ ≤ (ρ ^ 2) ^ (S.card - 1) :=
            pow_le_pow_of_le_one hρsqNonneg hρsqOne (by omega)
          _ ≤ (1 - ε) ^ (S.card - 1) :=
            pow_le_pow_left₀ hρsqNonneg hρsqSigma _
      have hsquare :
          (ρ ^ S.card * fourierCoeff f.toFun S) ^ 2 ≤ ε := by
        calc
          (ρ ^ S.card * fourierCoeff f.toFun S) ^ 2 =
              ρ ^ (2 * S.card) * fourierCoeff f.toFun S ^ 2 := by
            rw [mul_pow, ← pow_mul]
            congr 2
            omega
          _ ≤ (1 - ε) ^ (S.card - 1) * fourierCoeff f.toFun S ^ 2 :=
            mul_le_mul_of_nonneg_right hpower (sq_nonneg _)
          _ ≤ stableInfluence (1 - ε) f.toFun i := hstableTerm
          _ ≤ ε := hsmall i
      change fourierCoeff (FABL.oddPart (noiseOperator ρ f.toFun)) S ≤ _
      rw [fourierCoeff_oddPart_of_odd _ S hSodd, fourierCoeff_noiseOperator]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsquare)
  rw [originalBLRTester_acceptanceProbability_eq_fourierSum]
  have hsum : (∑ S, fourierCoeff g.toFun S ^ 3) ≤ Real.sqrt ε := by
    calc
      (∑ S, fourierCoeff g.toFun S ^ 3) ≤
          ∑ S, Real.sqrt ε * fourierCoeff g.toFun S ^ 2 := by
        apply Finset.sum_le_sum
        intro S _
        calc
          fourierCoeff g.toFun S ^ 3 = fourierCoeff g.toFun S *
              fourierCoeff g.toFun S ^ 2 := by ring
          _ ≤ Real.sqrt ε * fourierCoeff g.toFun S ^ 2 :=
            mul_le_mul_of_nonneg_right (hcoeff S) (sq_nonneg _)
      _ = Real.sqrt ε * ∑ S, fourierCoeff g.toFun S ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ Real.sqrt ε * 1 :=
        mul_le_mul_of_nonneg_left g.sum_sq_fourierCoeff_le_one
          (Real.sqrt_nonneg ε)
      _ = Real.sqrt ε := mul_one _
  change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      ∑ S, fourierCoeff g.toFun S ^ 3 ≤ _
  linarith

/-- Odd symmetrization transfers the smoothed original-BLR analysis to the Odd-BLR test. -/
theorem oddBLRAcceptanceProbability_noise_le
    {n : ℕ} (ε ρ : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hρnonneg : 0 ≤ ρ)
    (hcutoff : ε ≤ 1 - ρ ^ 2) (f : BoundedCubeFunction n)
    (hsmall : HasSmallStableInfluences ε ε f.toFun) :
    oddBLRAcceptanceProbability (f.noise ρ hρ) ≤
      (1 : ℝ) / 2 + Real.sqrt ε / 2 := by
  have htransport :=
    (originalBLRTester n).oddSymmetrization_preserves_parameters_of_property
      (IsNoiseOfSmallStableInfluences ρ hρ ε) 1
      ((1 : ℝ) / 2 + Real.sqrt ε / 2)
      (fun g hg ↦ hg.oddPart ρ hρ ε hε)
      (fun i ↦ (originalBLRTester_acceptanceProbability_dictator i).ge)
      (by
        intro g hgodd
        rintro ⟨u, hu, rfl⟩
        have hfixed : (u.noise ρ hρ).oddPart = u.noise ρ hρ := by
          apply BoundedCubeFunction.ext
          funext x
          change FABL.oddPart (noiseOperator ρ u.toFun) x = noiseOperator ρ u.toFun x
          have hx := hgodd x
          change noiseOperator ρ u.toFun (-x) = -noiseOperator ρ u.toFun x at hx
          rw [FABL.oddPart, hx]
          ring
        rw [← hfixed]
        exact originalBLRTester_acceptanceProbability_odd_noise_le
          ε ρ hε hρ hρnonneg hcutoff u hu)
  have hsound := htransport.2 (f.noise ρ hρ) ⟨f, hsmall, rfl⟩
  rw [originalBLRTester_oddSymmetrizedAcceptanceProbability_eq_oddBLR] at hsound
  exact hsound

/-- Under the scaled mean `(1-δ)b`, the prescribed-mean sign equals `b` with probability
`1-δ/2`. -/
private theorem coordinateNoisePMF_apply_self_for_signPMF
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (b : Sign) :
    coordinateNoisePMF ρ hρ b b =
      (correlationKeepProbability ρ hρ : ENNReal) := by
  classical
  rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [coordinateNoisePMF, Finset.sum_filter]

private theorem coordinateNoisePMF_apply_neg_for_signPMF
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (b : Sign) :
    coordinateNoisePMF ρ hρ b (-b) =
      1 - (correlationKeepProbability ρ hρ : ENNReal) := by
  classical
  rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [coordinateNoisePMF, Finset.sum_filter]

private theorem correlationKeepProbability_one_coe
    (hρ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    (correlationKeepProbability 1 hρ : ENNReal) = 1 := by
  change (correlationKeepProbability 1 hρ : ENNReal) =
    ((1 : NNReal) : ENNReal)
  apply congrArg (fun q : NNReal ↦ (q : ENNReal))
  apply NNReal.eq
  change ((1 + (1 : ℝ)) / 2 : ℝ) = 1
  norm_num

private theorem correlationKeepProbability_neg_one_coe
    (hρ : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    (correlationKeepProbability (-1) hρ : ENNReal) = 0 := by
  change (correlationKeepProbability (-1) hρ : ENNReal) =
    ((0 : NNReal) : ENNReal)
  apply congrArg (fun q : NNReal ↦ (q : ENNReal))
  apply NNReal.eq
  change ((1 + (-1 : ℝ)) / 2 : ℝ) = 0
  norm_num

private theorem signPMFOfMean_scaled_sign_apply_self_toReal
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (b : Sign) :
    let hμ : (1 - δ) * signValue b ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases Int.units_eq_one_or b with rfl | rfl <;>
        simp [signValue] <;> constructor <;> linarith [hδ.1, hδ.2]
    (signPMFOfMean ((1 - δ) * signValue b) hμ b).toReal = 1 - δ / 2 := by
  dsimp only
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp only [signValue_one, mul_one]
    rw [signPMFOfMean, coordinateNoisePMF_apply_self_for_signPMF,
      ENNReal.coe_toReal]
    change ((1 + (1 - δ)) / 2 : ℝ) = 1 - δ / 2
    ring
  · simp only [signValue_neg, signValue_one, mul_neg, mul_one, neg_sub]
    rw [signPMFOfMean, coordinateNoisePMF_apply_neg_for_signPMF]
    rw [ENNReal.toReal_sub_of_le]
    · rw [ENNReal.toReal_one, ENNReal.coe_toReal]
      change 1 - ((1 + (δ - 1)) / 2) = 1 - δ / 2
      ring
    · exact_mod_cast correlationKeepProbability_le_one ( δ - 1)
        (by constructor <;> linarith [hδ.1, hδ.2])
    · norm_num

/-- A prescribed-mean sign distribution at an extreme mean is deterministic. -/
private theorem signPMFOfMean_signValue_eq_pure (b : Sign) :
    signPMFOfMean (signValue b) (by
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [signValue]) =
      PMF.pure b := by
  apply PMF.ext
  intro c
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp only [signValue_one]
    rcases Int.units_eq_one_or c with rfl | rfl
    · rw [signPMFOfMean, coordinateNoisePMF_apply_self_for_signPMF,
        correlationKeepProbability_one_coe]
      simp
    · rw [signPMFOfMean, coordinateNoisePMF_apply_neg_for_signPMF,
        correlationKeepProbability_one_coe]
      simp
  · simp only [signValue_neg_one]
    rcases Int.units_eq_one_or c with rfl | rfl
    · rw [signPMFOfMean, coordinateNoisePMF_apply_self_for_signPMF,
        correlationKeepProbability_neg_one_coe]
      simp
    · rw [signPMFOfMean, coordinateNoisePMF_apply_neg_for_signPMF,
        correlationKeepProbability_neg_one_coe]
      simp

/-- Extreme coordinate means evaluate a predicate at the corresponding deterministic sign
assignment. -/
private theorem SignPredicate.randomizedValue_signValues
    (P : SignPredicate) (values : Fin P.arity → Sign) :
    P.randomizedValue (fun i ↦ signValue (values i)) (fun i ↦ by
      rcases Int.units_eq_one_or (values i) with hi | hi <;>
        simp [hi, signValue]) =
      if P.accepts values then (1 : ℝ) else 0 := by
  classical
  have hpure :
      independentProductPMF (fun i ↦ PMF.pure (values i)) = PMF.pure values := by
    apply PMF.ext
    intro y
    rw [independentProductPMF_apply]
    by_cases hy : y = values
    · subst y
      simp
    · have hcoordinate : ∃ i, y i ≠ values i := by
        simpa only [not_forall] using (mt funext hy)
      obtain ⟨i, hi⟩ := hcoordinate
      have hfactor : PMF.pure (values i) (y i) = 0 := by simp [hi]
      have hprod : (∏ j, PMF.pure (values j) (y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hfactor
      rw [hprod]
      simp [hy]
  unfold SignPredicate.randomizedValue
  simp_rw [signPMFOfMean_signValue_eq_pure]
  rw [hpure]
  unfold pmfExpectation
  rw [Finset.sum_eq_single values]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- Scaling every deterministic sign mean by `1-δ` decreases any `r`-ary predicate's
acceptance by at most `rδ/2`. -/
private theorem SignPredicate.randomizedValue_scaled_sign_ge
    (P : SignPredicate) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (values : Fin P.arity → Sign) :
    let μ : Fin P.arity → ℝ := fun i ↦ (1 - δ) * signValue (values i)
    let hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      rcases Int.units_eq_one_or (values i) with hi | hi <;>
        simp [μ, hi, signValue] <;> constructor <;> linarith [hδ.1, hδ.2]
    (if P.accepts values then (1 : ℝ) else 0) - P.arity * δ / 2 ≤
      P.randomizedValue μ hμ := by
  dsimp only
  let μ : Fin P.arity → ℝ := fun i ↦ (1 - δ) * signValue (values i)
  let hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    rcases Int.units_eq_one_or (values i) with hi | hi <;>
      simp [μ, hi, signValue] <;> constructor <;> linarith [hδ.1, hδ.2]
  by_cases haccepts : P.accepts values
  · rw [if_pos haccepts]
    let p : PMF (Fin P.arity → Sign) :=
      independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i)
    have hmass : (p values).toReal = (1 - δ / 2) ^ P.arity := by
      dsimp only [p]
      rw [independentProductPMF_apply, ENNReal.toReal_prod]
      calc
        (∏ i, ((signPMFOfMean (μ i) (hμ i)) (values i)).toReal) =
            ∏ _i : Fin P.arity, (1 - δ / 2) := by
          apply Finset.prod_congr rfl
          intro i _
          exact signPMFOfMean_scaled_sign_apply_self_toReal δ hδ (values i)
        _ = _ := by rw [Finset.prod_const]; simp
    have hbern : 1 - P.arity * δ / 2 ≤ (1 - δ / 2) ^ P.arity := by
      have h := one_add_mul_sub_le_pow
        (R := ℝ) (a := 1 - δ / 2) (by linarith [hδ.2]) P.arity
      calc
        1 - P.arity * δ / 2 =
            1 + (P.arity : ℝ) * ((1 - δ / 2) - 1) := by
          ring
        _ ≤ _ := h
    change 1 - P.arity * δ / 2 ≤
      pmfExpectation p fun y ↦ if P.accepts y then 1 else 0
    unfold pmfExpectation
    calc
      1 - P.arity * δ / 2 ≤ (p values).toReal := by rw [hmass]; exact hbern
      _ = (p values).toReal *
          (if P.accepts values then (1 : ℝ) else 0) := by simp [haccepts]
      _ ≤ ∑ y, (p y).toReal *
          (if P.accepts y then (1 : ℝ) else 0) := by
        exact Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin P.arity → Sign)))
          (f := fun y ↦ (p y).toReal *
            (if P.accepts y then (1 : ℝ) else 0))
          (fun y _ ↦ by by_cases hy : P.accepts y <;> simp [hy])
          (Finset.mem_univ values)
  · rw [if_neg haccepts]
    have hvalue := P.randomizedValue_mem_Icc μ hμ
    have hloss : 0 ≤ P.arity * δ / 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ.1) (by norm_num)
    linarith [hvalue.1]

/-- Query-noise preprocessing decreases a check's value on a dictator by at most half the
noise rate per predicate input. -/
private theorem SignQueryCheck.noisePreprocessedValue_dictator_ge
    {n : ℕ} (C : SignQueryCheck n) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    C.randomizedValue (BoundedCubeFunction.ofBoolean (dictator i)) -
        C.predicate.arity * δ / 2 ≤
      C.noisePreprocessedValue δ hδ
        (BoundedCubeFunction.ofBoolean (dictator i)) := by
  let values : Fin C.predicate.arity → Sign := fun j ↦
    dictator i (C.queries j)
  have hdictator : (dictator i).toReal = monomial {i} := by
    funext x
    exact dictator_toReal_eq_monomial_singleton i x
  rw [C.noisePreprocessedValue_eq_noiseOperator]
  have hold :
      C.randomizedValue (BoundedCubeFunction.ofBoolean (dictator i)) =
        if C.predicate.accepts values then (1 : ℝ) else 0 := by
    unfold SignQueryCheck.randomizedValue
    exact C.predicate.randomizedValue_signValues values
  rw [hold]
  have hscaled := C.predicate.randomizedValue_scaled_sign_ge δ hδ values
  unfold SignQueryCheck.randomizedValue
  convert hscaled using 1
  · rw [SignPredicate.randomizedValue_eq_multilinearExtension,
      SignPredicate.randomizedValue_eq_multilinearExtension]
    congr 1
    funext j
    change noiseOperator (1 - δ) (dictator i).toReal (C.queries j) =
      (1 - δ) * signValue (values j)
    rw [hdictator, noiseOperator_monomial_apply]
    simp only [Finset.card_singleton, pow_one, mul_eq_mul_left_iff]
    apply Or.inl
    rw [← dictator_toReal_eq_monomial_singleton]
    rfl

/-- Averaging the per-check loss gives the `rδ/2` dictator-completeness loss for an
`r`-ary tester. -/
theorem SignTester.noisePreprocessedAcceptanceProbability_dictator_ge
    {n : ℕ} (T : SignTester n) (r : ℕ)
    (harity : ∀ seed, (T.check seed).predicate.arity = r)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    T.acceptanceProbability (BoundedCubeFunction.ofBoolean (dictator i)) -
        r * δ / 2 ≤
      T.noisePreprocessedAcceptanceProbability δ hδ
        (BoundedCubeFunction.ofBoolean (dictator i)) := by
  unfold SignTester.acceptanceProbability
    SignTester.noisePreprocessedAcceptanceProbability
  rw [show pmfExpectation T.seedLaw (fun seed ↦
      (T.check seed).randomizedValue
        (BoundedCubeFunction.ofBoolean (dictator i))) - r * δ / 2 =
      pmfExpectation T.seedLaw (fun seed ↦
        (T.check seed).randomizedValue
          (BoundedCubeFunction.ofBoolean (dictator i)) - r * δ / 2) by
    rw [show (fun seed ↦
        (T.check seed).randomizedValue
          (BoundedCubeFunction.ofBoolean (dictator i)) - r * δ / 2) =
      fun seed ↦ (T.check seed).randomizedValue
          (BoundedCubeFunction.ofBoolean (dictator i)) + (-(r * δ / 2)) by
        funext seed
        ring,
      pmfExpectation_add, pmfExpectation_const]
    ring]
  apply pmfExpectation_mono
  intro seed
  rw [← harity seed]
  exact (T.check seed).noisePreprocessedValue_dictator_ge δ hδ i

/-- O'Donnell, Exercise 7.24(b): for an `r`-ary test, independent `δ`-noise before every
query preserves the analyzed soundness bound and changes dictator completeness from `β` to
`β-rδ/2`. -/
theorem SignTester.noisePreprocessing_preserves_parameters
    {n : ℕ} (T : SignTester n) (r : ℕ)
    (harity : ∀ seed, (T.check seed).predicate.arity = r)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (α β ε error : ℝ)
    (hcomplete : ∀ i : Fin n,
      β ≤ T.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i)))
    (hsoundOnNoise : ∀ f : BoundedCubeFunction n,
      HasSmallStableInfluences ε ε f.toFun →
      T.acceptanceProbability
        (f.noise (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩) ≤
          α + error) :
    (∀ i : Fin n,
      β - r * δ / 2 ≤
        T.noisePreprocessedAcceptanceProbability δ hδ
          (BoundedCubeFunction.ofBoolean (dictator i))) ∧
      ∀ f : BoundedCubeFunction n,
        HasSmallStableInfluences ε ε f.toFun →
        T.noisePreprocessedAcceptanceProbability δ hδ f ≤ α + error := by
  constructor
  · intro i
    have hloss := T.noisePreprocessedAcceptanceProbability_dictator_ge
      r harity δ hδ i
    linarith [hcomplete i]
  · intro f hsmall
    rw [T.noisePreprocessedAcceptanceProbability_eq_noiseOperator]
    exact hsoundOnNoise f hsmall

/-- Per-query noise rate used by the alternate BLR construction. -/
noncomputable def oddBLRQueryNoiseRate (δ : ℝ) : ℝ := 2 * δ / 3

/-- The notable-coordinate cutoff justified by smoothing all three BLR queries. -/
noncomputable def oddBLRQueryNoiseCutoff (δ : ℝ) : ℝ :=
  1 - (1 - oddBLRQueryNoiseRate δ) ^ 2

/-- Soundness error for the alternate BLR construction. -/
noncomputable def oddBLRQueryNoiseSoundnessError (δ : ℝ) : ℝ → ℝ :=
  hastadSoundnessError (oddBLRQueryNoiseCutoff δ)

/-- The alternate rate is a valid query-noise parameter. -/
theorem oddBLRQueryNoiseRate_mem_Icc (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    oddBLRQueryNoiseRate δ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold oddBLRQueryNoiseRate
  constructor <;> linarith [hδ.1, hδ.2]

/-- The smoothing cutoff is a probability parameter. -/
theorem oddBLRQueryNoiseCutoff_mem_Icc (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    oddBLRQueryNoiseCutoff δ ∈ Set.Icc (0 : ℝ) 1 := by
  have hrate := oddBLRQueryNoiseRate_mem_Icc δ hδ
  have hρ0 : 0 ≤ 1 - oddBLRQueryNoiseRate δ := by linarith [hrate.2]
  have hρ1 : 1 - oddBLRQueryNoiseRate δ ≤ 1 := by linarith [hrate.1]
  unfold oddBLRQueryNoiseCutoff
  constructor
  · exact sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1)
  · linarith [sq_nonneg (1 - oddBLRQueryNoiseRate δ)]

/-- Positive query noise gives a strictly positive smoothing cutoff. -/
theorem oddBLRQueryNoiseCutoff_pos (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    0 < oddBLRQueryNoiseCutoff δ := by
  have hrate := oddBLRQueryNoiseRate_mem_Icc δ hδ
  have hratePos : 0 < oddBLRQueryNoiseRate δ := by
    unfold oddBLRQueryNoiseRate
    linarith [hδ.1]
  have hρ0 : 0 ≤ 1 - oddBLRQueryNoiseRate δ := by linarith [hrate.2]
  have hρlt : 1 - oddBLRQueryNoiseRate δ < 1 := by linarith
  have hpow : (1 - oddBLRQueryNoiseRate δ) ^ 2 < 1 :=
    pow_lt_one₀ hρ0 hρlt (by norm_num)
  unfold oddBLRQueryNoiseCutoff
  linarith

/-- The operational family obtained by odd-symmetrizing BLR and independently noising all three
queries. -/
noncomputable def oddBLRQueryNoiseTestFamily (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ))
    (n : ℕ) (_hn : 0 < n) : SignTester n :=
  (oddBLRTester n).noisePreprocessed
    (oddBLRQueryNoiseRate δ) (oddBLRQueryNoiseRate_mem_Icc δ hδ)

/-- The alternate construction has the exact completeness and small-influence soundness bounds
before packaging them as a Dictator-vs.-No-Notables family. -/
theorem oddBLRQueryNoise_parameter_bounds {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) (hn : 0 < n)
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hεcutoff : ε ≤ oddBLRQueryNoiseCutoff δ) :
    (∀ i : Fin n, 1 - δ ≤
      (oddBLRQueryNoiseTestFamily δ hδ n hn).acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator i))) ∧
    ∀ f : BoundedCubeFunction n,
      HasSmallStableInfluences ε ε f.toFun →
      (oddBLRQueryNoiseTestFamily δ hδ n hn).acceptanceProbability f ≤
        (1 : ℝ) / 2 + Real.sqrt ε / 2 := by
  let η := oddBLRQueryNoiseRate δ
  have hη : η ∈ Set.Icc (0 : ℝ) 1 := oddBLRQueryNoiseRate_mem_Icc δ hδ
  let ρ := 1 - η
  have hρ : ρ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by dsimp only [ρ]; linarith [hη.2], by dsimp only [ρ]; linarith [hη.1]⟩
  have hρnonneg : 0 ≤ ρ := by dsimp only [ρ]; linarith [hη.2]
  have hcutoff : ε ≤ 1 - ρ ^ 2 := by
    simpa [ρ, η, oddBLRQueryNoiseCutoff] using hεcutoff
  have hparameters :=
    (oddBLRTester n).noisePreprocessing_preserves_parameters
      3 (fun _seed ↦ rfl) η hη
      ((1 : ℝ) / 2) 1 ε (Real.sqrt ε / 2)
      (by
        intro i
        change 1 ≤ hastadAcceptanceProbability 0 (by norm_num)
          (BoundedCubeFunction.ofBoolean (dictator i))
        rw [hastadAcceptanceProbability_dictator]
        norm_num)
      (by
        intro f hsmall
        change oddBLRAcceptanceProbability (f.noise ρ hρ) ≤
          (1 : ℝ) / 2 + Real.sqrt ε / 2
        exact oddBLRAcceptanceProbability_noise_le
          ε ρ hε hρ hρnonneg hcutoff f hsmall)
  constructor
  · intro i
    rw [oddBLRQueryNoiseTestFamily,
      SignTester.noisePreprocessed_acceptanceProbability]
    have hi := hparameters.1 i
    calc
      1 - δ = 1 - (3 : ℝ) * oddBLRQueryNoiseRate δ / 2 := by
        unfold oddBLRQueryNoiseRate
        ring
      _ ≤ _ := by
        simpa only [Nat.cast_ofNat, η] using hi
  · intro f hsmall
    rw [oddBLRQueryNoiseTestFamily,
      SignTester.noisePreprocessed_acceptanceProbability]
    exact hparameters.2 f hsmall

/-- O'Donnell, Exercise 7.25: original BLR analysis, odd symmetrization, and independent query
noise give a second `(1/2, 1-δ)` Dictator-vs.-No-Notables construction for Max-E3-Lin. -/
theorem hastad_dictatorVsNoNotables_via_oddBLR_and_queryNoise (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    IsDictatorVsNoNotablesTest maxE3LinPredicates
      (1 / 2 : ℝ) (1 - δ) (oddBLRQueryNoiseSoundnessError δ)
      (oddBLRQueryNoiseTestFamily δ hδ) := by
  refine
    { predicateSet_finite := maxE3LinPredicates_finite
      alpha_pos := by norm_num
      alpha_lt_beta := by linarith [hδ.2]
      beta_le_one := by linarith [hδ.1]
      error_mem_Icc := ?_
      error_tendsto_zero := ?_
      usesPredicates := ?_
      dictator_complete := ?_
      noNotables_sound := ?_ }
  · intro ε hε
    exact hastadSoundnessError_mem_Icc (oddBLRQueryNoiseCutoff δ) ε hε
  · exact hastadSoundnessError_tendsto_zero
      (oddBLRQueryNoiseCutoff δ) (oddBLRQueryNoiseCutoff_pos δ hδ)
  · intro n hn
    change ((oddBLRTester n).noisePreprocessed
      (oddBLRQueryNoiseRate δ) (oddBLRQueryNoiseRate_mem_Icc δ hδ)).UsesPredicates
        maxE3LinPredicates
    exact SignTester.noisePreprocessed_usesPredicates
      (oddBLRTester n) maxE3LinPredicates
      (oddBLRQueryNoiseRate δ) (oddBLRQueryNoiseRate_mem_Icc δ hδ)
      (by
        intro seed
        change e3LinPredicate seed.rhs ∈ Set.range e3LinPredicate
        exact ⟨seed.rhs, rfl⟩)
  · intro n hn i
    exact (oddBLRQueryNoise_parameter_bounds δ hδ hn
      (oddBLRQueryNoiseCutoff δ) (oddBLRQueryNoiseCutoff_mem_Icc δ hδ)
      le_rfl).1 i
  · intro n hn ε hε f hsmall
    by_cases hεcutoff : ε ≤ oddBLRQueryNoiseCutoff δ
    · have hsound := (oddBLRQueryNoise_parameter_bounds
          δ hδ hn ε hε hεcutoff).2 f hsmall
      rw [oddBLRQueryNoiseSoundnessError, hastadSoundnessError,
        if_pos hεcutoff]
      linarith
    · have hacc := SignTester.acceptanceProbability_mem_Icc
          (oddBLRQueryNoiseTestFamily δ hδ n hn) f
      rw [oddBLRQueryNoiseSoundnessError, hastadSoundnessError,
        if_neg hεcutoff]
      linarith [hacc.2]

/-! ## The OXR test -/

/-- The sign version of `OXR(x₀,x₁,x₂) = x₀ ∨ (x₁ ⊕ x₂)`, with `-1`
representing Boolean true. -/
def oxrPredicate : SignPredicate where
  arity := 3
  accepts y := decide (y 0 = (-1 : Sign) ∨ y 1 * y 2 = (-1 : Sign))

/-- The OXR indicator as a multilinear polynomial in its three sign inputs. -/
theorem oxrPredicate_indicator_eq (y : Fin 3 → Sign) :
    (if oxrPredicate.accepts y then (1 : ℝ) else 0) =
      3 / 4 - signValue (y 0) / 4 -
        (signValue (y 1) * signValue (y 2)) / 4 -
          (signValue (y 0) * signValue (y 1) * signValue (y 2)) / 4 := by
  rcases Int.units_eq_one_or (y 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (y 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (y 2) with h2 | h2 <;>
        simp [oxrPredicate, h0, h1, h2, signValue] <;> norm_num

/-- OXR evaluated on independent randomized signs is its multilinear polynomial evaluated at
their means. -/
theorem oxrPredicate_randomizedValue (μ : Fin 3 → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    oxrPredicate.randomizedValue μ hμ =
      3 / 4 - μ 0 / 4 - (μ 1 * μ 2) / 4 - (μ 0 * μ 1 * μ 2) / 4 := by
  classical
  let p : Fin 3 → PMF Sign := fun i ↦ signPMFOfMean (μ i) (hμ i)
  have hmom (S : Finset (Fin 3)) :
      pmfExpectation (independentProductPMF p)
          (fun y ↦ ∏ i ∈ S, signValue (y i)) =
        ∏ i ∈ S, μ i := by
    rw [pmfExpectation_independentProduct_subsetProd]
    apply Finset.prod_congr rfl
    intro i _
    exact pmfExpectation_signPMFOfMean (μ i) (hμ i)
  unfold SignPredicate.randomizedValue
  change pmfExpectation (independentProductPMF p)
      (fun y ↦ if oxrPredicate.accepts y then (1 : ℝ) else 0) = _
  rw [show (fun y : Fin 3 → Sign ↦
      if oxrPredicate.accepts y then (1 : ℝ) else 0) =
      fun y ↦ (3 / 4 : ℝ) + (-1 / 4) * signValue (y 0) +
        (-1 / 4) * (signValue (y 1) * signValue (y 2)) +
        (-1 / 4) * (signValue (y 0) * signValue (y 1) * signValue (y 2)) by
    funext y
    rw [oxrPredicate_indicator_eq]
    ring]
  rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_add,
    pmfExpectation_const, pmfExpectation_const_mul,
    pmfExpectation_const_mul, pmfExpectation_const_mul]
  rw [show (fun y : Fin 3 → Sign ↦ signValue (y 0)) =
      fun y ↦ ∏ i ∈ ({0} : Finset (Fin 3)), signValue (y i) by
        funext y
        simp]
  rw [show (fun y : Fin 3 → Sign ↦ signValue (y 1) * signValue (y 2)) =
      fun y ↦ ∏ i ∈ ({1, 2} : Finset (Fin 3)), signValue (y i) by
        funext y
        rw [Finset.prod_insert
          (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
        simp]
  rw [show (fun y : Fin 3 → Sign ↦
      signValue (y 0) * signValue (y 1) * signValue (y 2)) =
      fun y ↦ ∏ i ∈ ({0, 1, 2} : Finset (Fin 3)), signValue (y i) by
        funext y
        rw [Finset.prod_insert
          (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.prod_insert
            (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
        simp
        ring]
  rw [hmom, hmom, hmom]
  rw [Finset.prod_insert
      (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert
      (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
    Finset.prod_insert
      (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)))]
  simp
  ring

/-- The finite family consisting of all input-negated OXR predicates. -/
def maxOXRPredicates : Set SignPredicate :=
  Set.range fun σ : Fin 3 → Bool ↦ oxrPredicate.negateInputs σ

theorem maxOXRPredicates_finite : maxOXRPredicates.Finite :=
  Set.finite_range fun σ : Fin 3 → Bool ↦ oxrPredicate.negateInputs σ

/-- The two falsifying assignments of an input-negated OXR predicate. -/
def oxrFalsifyingSign (σ : Fin 3 → Bool) (b : Sign) : Fin 3 → Sign :=
  fun i ↦
    let base : Fin 3 → Sign := ![1, b, b]
    if σ i then -base i else base i

/-- Averaging the two clauses that exclude the two falsifying OXR assignments applies the
pointwise affine map `v ↦ 1/2 + v/2`. -/
theorem expect_oxrE3SatReplacementClauses (σ : Fin 3 → Bool)
    (values : Fin 3 → Sign) :
    (𝔼 b : Sign,
      if (e3SatSignClause (oxrFalsifyingSign σ b)).accepts values
        then (1 : ℝ) else 0) =
      1 / 2 +
        (if (oxrPredicate.negateInputs σ).accepts values then (1 : ℝ) else 0) / 2 := by
  rw [expect_sign]
  change
    ((if (e3SatSignClause (oxrFalsifyingSign σ 1)).accepts values
        then (1 : ℝ) else 0) +
      (if (e3SatSignClause (oxrFalsifyingSign σ (-1))).accepts values
        then (1 : ℝ) else 0)) / 2 =
      1 / 2 +
        (if decide
          ((if σ 0 then -values 0 else values 0) = (-1 : Sign) ∨
            (if σ 1 then -values 1 else values 1) *
              (if σ 2 then -values 2 else values 2) = (-1 : Sign))
          then (1 : ℝ) else 0) / 2
  rcases Int.units_eq_one_or (values 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (values 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (values 2) with h2 | h2 <;>
        by_cases hσ0 : σ 0 <;> by_cases hσ1 : σ 1 <;> by_cases hσ2 : σ 2 <;>
          norm_num [e3SatSignClause, oxrFalsifyingSign, oxrPredicate,
            SignPredicate.negateInputs, h0, h1, h2, hσ0, hσ1, hσ2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- The two-clause OXR replacement obeys the same affine identity for randomized-sign
assignments. -/
theorem expect_oxrE3SatClause_randomizedValue (σ : Fin 3 → Bool)
    (μ : Fin 3 → ℝ) (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    (𝔼 b : Sign,
      (e3SatSignClause (oxrFalsifyingSign σ b)).randomizedValue μ hμ) =
      1 / 2 + (oxrPredicate.negateInputs σ).randomizedValue μ hμ / 2 := by
  let p : PMF (Fin 3 → Sign) :=
    independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i)
  rw [expect_sign]
  change (pmfExpectation p (fun values ↦
      if (e3SatSignClause (oxrFalsifyingSign σ 1)).accepts values
        then (1 : ℝ) else 0) +
      pmfExpectation p (fun values ↦
        if (e3SatSignClause (oxrFalsifyingSign σ (-1))).accepts values
          then (1 : ℝ) else 0)) / 2 =
    1 / 2 + pmfExpectation p (fun values ↦
      if (oxrPredicate.negateInputs σ).accepts values then (1 : ℝ) else 0) / 2
  rw [← pmfExpectation_add]
  rw [show (fun values : Fin 3 → Sign ↦
      (if (e3SatSignClause (oxrFalsifyingSign σ 1)).accepts values
          then (1 : ℝ) else 0) +
        (if (e3SatSignClause (oxrFalsifyingSign σ (-1))).accepts values
          then (1 : ℝ) else 0)) =
      fun values ↦ 1 +
        (if (oxrPredicate.negateInputs σ).accepts values then (1 : ℝ) else 0) by
    funext values
    have hpoint := expect_oxrE3SatReplacementClauses σ values
    rw [expect_sign] at hpoint
    linarith]
  let g : (Fin 3 → Sign) → ℝ := fun values ↦
    if (oxrPredicate.negateInputs σ).accepts values then 1 else 0
  change pmfExpectation p (fun values ↦ 1 + g values) / 2 =
    1 / 2 + pmfExpectation p g / 2
  have hlinear : pmfExpectation p (fun values ↦ 1 + g values) =
      1 + pmfExpectation p g := by
    rw [pmfExpectation_add, pmfExpectation_const]
  rw [hlinear]
  ring

/-- An OXR tester with its input-negation mask and three queries exposed. -/
structure OXRSignTester (n : ℕ) where
  /-- Finite seed type. -/
  Seed : Type
  /-- Finiteness of the seed type. -/
  seedFintype : Fintype Seed
  /-- Seed distribution. -/
  seedLaw : PMF Seed
  /-- Predicate-input negations selected by a seed. -/
  negations : Seed → Fin 3 → Bool
  /-- Three queries selected by a seed. -/
  queries : Seed → Fin 3 → {−1,1}^[n]

attribute [instance] OXRSignTester.seedFintype

namespace OXRSignTester

/-- Forget the exposed OXR presentation and obtain the general tester interface. -/
def toSignTester {n : ℕ} (T : OXRSignTester n) : SignTester n where
  Seed := T.Seed
  seedFintype := T.seedFintype
  seedLaw := T.seedLaw
  check seed :=
    { predicate := oxrPredicate.negateInputs (T.negations seed)
      queries := T.queries seed }

/-- Replace an OXR check by a uniformly selected one of the two E3-Sat clauses excluding its
falsifying assignments. -/
noncomputable def toE3SatTester {n : ℕ} (T : OXRSignTester n) : SignTester n where
  Seed := T.Seed × Sign
  seedFintype := inferInstance
  seedLaw := T.seedLaw.bind fun seed ↦
    (uniformPMF Sign).map fun b ↦ (seed, b)
  check seedClause :=
    { predicate := e3SatSignClause
        (oxrFalsifyingSign (T.negations seedClause.1) seedClause.2)
      queries := T.queries seedClause.1 }

theorem toSignTester_usesMaxOXR {n : ℕ} (T : OXRSignTester n) :
    T.toSignTester.UsesPredicates maxOXRPredicates := by
  intro seed
  exact ⟨T.negations seed, rfl⟩

theorem toE3SatTester_usesMaxE3Sat {n : ℕ} (T : OXRSignTester n) :
    T.toE3SatTester.UsesPredicates maxE3SatSignPredicates := by
  rintro ⟨seed, b⟩
  exact ⟨oxrFalsifyingSign (T.negations seed) b, rfl⟩

/-- Tester acceptance obeys the OXR-to-E3-Sat affine transformation. -/
theorem acceptanceProbability_toE3SatTester {n : ℕ}
    (T : OXRSignTester n) (f : BoundedCubeFunction n) :
    T.toE3SatTester.acceptanceProbability f =
      1 / 2 + T.toSignTester.acceptanceProbability f / 2 := by
  let seedValue : T.Seed → ℝ := fun seed ↦
    (oxrPredicate.negateInputs (T.negations seed)).randomizedValue
      (fun i ↦ f (T.queries seed i))
      (fun i ↦ f.mem_Icc (T.queries seed i))
  have hseed (seed : T.Seed) :
      pmfExpectation (uniformPMF Sign)
          (fun b ↦ (T.toE3SatTester.check (seed, b)).randomizedValue f) =
        1 / 2 + seedValue seed / 2 := by
    rw [pmfExpectation_uniformPMF_eq_expect]
    let means : Fin 3 → ℝ := fun i ↦ f (T.queries seed i)
    let hmeans : ∀ i, means i ∈ Set.Icc (-1 : ℝ) 1 :=
      fun i ↦ f.mem_Icc (T.queries seed i)
    change (𝔼 b : Sign,
      (e3SatSignClause
        (oxrFalsifyingSign (T.negations seed) b)).randomizedValue means hmeans) =
      1 / 2 + seedValue seed / 2
    dsimp only [seedValue]
    exact expect_oxrE3SatClause_randomizedValue (T.negations seed) means hmeans
  rw [SignTester.acceptanceProbability, toE3SatTester, pmfExpectation_bind]
  simp_rw [pmfExpectation_map, Function.comp_def]
  change pmfExpectation T.seedLaw
      (fun seed ↦ pmfExpectation (uniformPMF Sign)
        (fun b ↦ (T.toE3SatTester.check (seed, b)).randomizedValue f)) = _
  rw [show (fun seed : T.Seed ↦
      pmfExpectation (uniformPMF Sign)
        (fun b ↦ (T.toE3SatTester.check (seed, b)).randomizedValue f)) =
      fun seed ↦ 1 / 2 + seedValue seed / 2 by
    funext seed
    exact hseed seed]
  rw [show (fun seed : T.Seed ↦ 1 / 2 + seedValue seed / 2) =
      fun seed ↦ (1 / 2 : ℝ) + (1 / 2) * seedValue seed by
    funext seed
    ring]
  rw [pmfExpectation_add, pmfExpectation_const, pmfExpectation_const_mul]
  rw [show T.toSignTester.acceptanceProbability f =
      pmfExpectation T.seedLaw seedValue by rfl]
  ring

end OXRSignTester

/-- Affine rescaling of the soundness error in the two-clause OXR replacement. -/
noncomputable def oxrE3SatReplacementError (error : ℝ → ℝ) (ε : ℝ) : ℝ :=
  error ε / 2

/-- O'Donnell, Exercise 7.29(a): an `(α,β)` input-negated OXR test gives an exact
`(1/2+α/2,1/2+β/2)` E3-Sat test. -/
theorem oxrDictatorTest_to_e3Sat_affine
    {α β : ℝ} {error : ℝ → ℝ}
    (T : (n : ℕ) → 0 < n → OXRSignTester n)
    (h : IsDictatorVsNoNotablesTest maxOXRPredicates α β error
      (fun n hn ↦ (T n hn).toSignTester)) :
    IsDictatorVsNoNotablesTest maxE3SatSignPredicates
      (1 / 2 + α / 2) (1 / 2 + β / 2) (oxrE3SatReplacementError error)
      (fun n hn ↦ (T n hn).toE3SatTester) := by
  refine
    { predicateSet_finite := maxE3SatSignPredicates_finite
      alpha_pos := by linarith [h.alpha_pos]
      alpha_lt_beta := by linarith [h.alpha_lt_beta]
      beta_le_one := by linarith [h.beta_le_one]
      error_mem_Icc := ?_
      error_tendsto_zero := ?_
      usesPredicates := ?_
      dictator_complete := ?_
      noNotables_sound := ?_ }
  · intro ε hε
    have herr := h.error_mem_Icc ε hε
    change error ε / 2 ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num at * <;> linarith
  · change Tendsto (fun ε ↦ error ε / 2)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)
    simpa only [zero_div] using h.error_tendsto_zero.div_const (2 : ℝ)
  · intro n hn
    exact (T n hn).toE3SatTester_usesMaxE3Sat
  · intro n hn i
    rw [(T n hn).acceptanceProbability_toE3SatTester]
    have hdictator := h.dictator_complete n hn i
    linarith
  · intro n hn ε hε f hsmall
    rw [(T n hn).acceptanceProbability_toE3SatTester]
    have hsound := h.noNotables_sound n hn ε hε f hsmall
    dsimp [oxrE3SatReplacementError]
    linarith

/-- A uniform triple satisfying `xyz = -1`, generated from two independent uniform signs. -/
def oxrParityTriple (p : Sign × Sign) : Fin 3 → Sign :=
  ![p.1, p.2, -p.1 * p.2]

@[simp] private theorem oxrParityTriple_zero (p : Sign × Sign) :
    oxrParityTriple p 0 = p.1 := rfl

@[simp] private theorem oxrParityTriple_one (p : Sign × Sign) :
    oxrParityTriple p 1 = p.2 := rfl

@[simp] private theorem oxrParityTriple_two (p : Sign × Sign) :
    oxrParityTriple p 2 = -p.1 * p.2 := rfl

/-- A uniform triple satisfying `yz = -1`, generated from two independent uniform signs. -/
def oxrPairTriple (p : Sign × Sign) : Fin 3 → Sign :=
  ![p.1, p.2, -p.2]

@[simp] private theorem oxrPairTriple_zero (p : Sign × Sign) :
    oxrPairTriple p 0 = p.1 := rfl

@[simp] private theorem oxrPairTriple_one (p : Sign × Sign) :
    oxrPairTriple p 1 = p.2 := rfl

@[simp] private theorem oxrPairTriple_two (p : Sign × Sign) :
    oxrPairTriple p 2 = -p.2 := rfl

/-- Uniform one-coordinate OXR law conditioned on `xyz = -1`. -/
noncomputable def oxrParityTriplePMF : PMF (Fin 3 → Sign) :=
  (uniformPMF (Sign × Sign)).map oxrParityTriple

/-- Uniform one-coordinate OXR law conditioned on `yz = -1`. -/
noncomputable def oxrPairTriplePMF : PMF (Fin 3 → Sign) :=
  (uniformPMF (Sign × Sign)).map oxrPairTriple

/-- The one-coordinate mixture in Exercise 7.29(b): use the `xyz=-1` law with probability
`1-δ` and the `yz=-1` law with probability `δ`. -/
noncomputable def oxrCoordinateTriplePMF (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin 3 → Sign) :=
  (pBiasedBitPMF δ hδ).bind fun usePair ↦
    if usePair then oxrPairTriplePMF else oxrParityTriplePMF

/-- Expectation under a real-parameter Bernoulli law is the corresponding affine combination. -/
private theorem pmfExpectation_pBiasedBitPMF_affine
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (g : Bool → ℝ) :
    pmfExpectation (pBiasedBitPMF δ hδ) g =
      (1 - δ) * g false + δ * g true := by
  rw [show g = fun b ↦ g false + (g true - g false) * zeroOneValue b by
    funext b
    cases b <;> simp [zeroOneValue]]
  rw [pmfExpectation_add, pmfExpectation_const, pmfExpectation_const_mul,
    pmfExpectation_pBiasedBitPMF_zeroOneValue]
  simp [zeroOneValue]
  ring

/-- Select a sign from a coordinate moment when the corresponding Fourier set contains the
coordinate. -/
private def selectedSign (selected : Bool) (s : Sign) : ℝ :=
  if selected then signValue s else 1

/-- One-coordinate moments in the `xyz=-1` component of the OXR law. -/
private theorem pmfExpectation_oxrParityTriplePMF_selectedSign
    (a b c : Bool) :
    pmfExpectation oxrParityTriplePMF
        (fun u ↦ selectedSign a (u 0) * selectedSign b (u 1) *
          selectedSign c (u 2)) =
      if a = b ∧ b = c then (if a then -1 else 1) else 0 := by
  rw [oxrParityTriplePMF, pmfExpectation_map,
    pmfExpectation_uniformPMF_eq_expect,
    ← Finset.univ_product_univ, Finset.expect_product]
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals simp only [selectedSign, Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' rw [expect_sign]
  all_goals norm_num [signValue]

/-- One-coordinate moments in the `yz=-1` component of the OXR law. -/
private theorem pmfExpectation_oxrPairTriplePMF_selectedSign
    (a b c : Bool) :
    pmfExpectation oxrPairTriplePMF
        (fun u ↦ selectedSign a (u 0) * selectedSign b (u 1) *
          selectedSign c (u 2)) =
      if a = false ∧ b = c then (if b then -1 else 1) else 0 := by
  rw [oxrPairTriplePMF, pmfExpectation_map,
    pmfExpectation_uniformPMF_eq_expect,
    ← Finset.univ_product_univ, Finset.expect_product]
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals simp only [selectedSign, Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' rw [expect_sign]
  all_goals norm_num [signValue]

/-- The complete one-coordinate moment table of the OXR query distribution. -/
private theorem pmfExpectation_oxrCoordinateTriplePMF_selectedSign
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (a b c : Bool) :
    pmfExpectation (oxrCoordinateTriplePMF δ hδ)
        (fun u ↦ selectedSign a (u 0) * selectedSign b (u 1) *
          selectedSign c (u 2)) =
      if b = c then
        if a then (if b then -(1 - δ) else 0)
        else (if b then -δ else 1)
      else 0 := by
  rw [oxrCoordinateTriplePMF, pmfExpectation_bind]
  have hinner (usePair : Bool) :
      pmfExpectation
          (if usePair then oxrPairTriplePMF else oxrParityTriplePMF)
          (fun u ↦ selectedSign a (u 0) * selectedSign b (u 1) *
            selectedSign c (u 2)) =
        if usePair then
          (if a = false ∧ b = c then (if b then -1 else 1) else 0)
        else (if a = b ∧ b = c then (if a then -1 else 1) else 0) := by
    cases usePair
    · simp [pmfExpectation_oxrParityTriplePMF_selectedSign]
    · simp [pmfExpectation_oxrPairTriplePMF_selectedSign]
  simp_rw [hinner]
  rw [pmfExpectation_pBiasedBitPMF_affine]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- Independent product of the one-coordinate OXR laws across the Boolean cube. -/
noncomputable def oxrTripleCubePMF (n : ℕ) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : PMF (Fin n → Fin 3 → Sign) :=
  independentProductPMF fun _ ↦ oxrCoordinateTriplePMF δ hδ

/-- Extract one of the three queried cube points from a coordinatewise OXR sample. -/
def oxrQueryPoint {n : ℕ} (sample : Fin n → Fin 3 → Sign)
    (query : Fin 3) : {−1,1}^[n] :=
  fun i ↦ sample i query

/-- The actual OXR tester after independent odd symmetrization of its three queries. -/
noncomputable def oxrOddSignTester (n : ℕ) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : OXRSignTester n where
  Seed := (Fin n → Fin 3 → Sign) × (Fin 3 → Bool)
  seedFintype := inferInstance
  seedLaw := (oxrTripleCubePMF n δ hδ).bind fun sample ↦
    (uniformPMF (Fin 3 → Bool)).map fun σ ↦ (sample, σ)
  negations seed := seed.2
  queries seed i :=
    if seed.2 i then -oxrQueryPoint seed.1 i else oxrQueryPoint seed.1 i

/-- Product of a two-set piecewise constant function. -/
private theorem prod_piecewise_two_sets {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Finset ι) (hAB : A ⊆ B) (a b : ℝ) :
    (∏ i, if i ∈ A then a else if i ∈ B then b else 1) =
      a ^ A.card * b ^ (B.card - A.card) := by
  classical
  have hsplitA :
      (∏ i, if i ∈ A then a else if i ∈ B then b else 1) =
        (∏ i ∈ A, a) * ∏ i ∈ Aᶜ, (if i ∈ B then b else 1) := by
    have hA : (Finset.univ.filter fun i : ι ↦ i ∈ A) = A := by ext i; simp
    have hAc : (Finset.univ.filter fun i : ι ↦ i ∉ A) = Aᶜ := by ext i; simp
    simpa only [hA, hAc] using
      (Finset.prod_ite (s := (Finset.univ : Finset ι))
        (p := fun i : ι ↦ i ∈ A) (fun _ ↦ a)
        (fun i ↦ if i ∈ B then b else 1))
  rw [hsplitA, Finset.prod_const]
  have hfilter :
      (Aᶜ.filter fun i ↦ i ∈ B) = B \ A := by
    ext i
    simp [and_comm]
  have hfilterNot :
      (Aᶜ.filter fun i ↦ i ∉ B) = (A ∪ B)ᶜ := by
    ext i
    simp
  rw [show (∏ i ∈ Aᶜ, (if i ∈ B then b else 1)) =
      (∏ i ∈ Aᶜ with i ∈ B, b) * ∏ i ∈ Aᶜ with i ∉ B, 1 by
        exact Finset.prod_ite (s := Aᶜ) (p := fun i ↦ i ∈ B)
          (fun _ ↦ b) (fun _ ↦ 1)]
  rw [hfilter, hfilterNot]
  simp only [Finset.prod_const, one_pow, mul_one]
  rw [Finset.card_sdiff_of_subset hAB]

/-- Joint Walsh moment of the three OXR query points.  It is nonzero exactly when the second
and third Fourier sets agree and the first is a subset of them. -/
theorem pmfExpectation_oxrTripleCubePMF_monomials {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (A B C : Finset (Fin n)) :
    pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ monomial A (oxrQueryPoint sample 0) *
          monomial B (oxrQueryPoint sample 1) *
          monomial C (oxrQueryPoint sample 2)) =
      if B = C ∧ A ⊆ B then
        (-(1 - δ)) ^ A.card * (-δ) ^ (B.card - A.card)
      else 0 := by
  classical
  let q : Fin n → (Fin 3 → Sign) → ℝ := fun i u ↦
    selectedSign (decide (i ∈ A)) (u 0) *
      selectedSign (decide (i ∈ B)) (u 1) *
        selectedSign (decide (i ∈ C)) (u 2)
  have hintegrand (sample : Fin n → Fin 3 → Sign) :
      monomial A (oxrQueryPoint sample 0) *
          monomial B (oxrQueryPoint sample 1) *
          monomial C (oxrQueryPoint sample 2) =
        ∏ i, q i (sample i) := by
    simp only [q, selectedSign, decide_eq_true_eq, oxrQueryPoint, monomial]
    rw [← Fintype.prod_ite_mem A (fun i ↦ signValue (sample i 0)),
      ← Fintype.prod_ite_mem B (fun i ↦ signValue (sample i 1)),
      ← Fintype.prod_ite_mem C (fun i ↦ signValue (sample i 2)),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [show (fun sample ↦ monomial A (oxrQueryPoint sample 0) *
      monomial B (oxrQueryPoint sample 1) *
      monomial C (oxrQueryPoint sample 2)) =
      fun sample ↦ ∏ i, q i (sample i) by
        funext sample
        exact hintegrand sample]
  rw [oxrTripleCubePMF, pmfExpectation_independentProductPMF_prod]
  simp_rw [show ∀ i : Fin n,
      pmfExpectation (oxrCoordinateTriplePMF δ hδ) (q i) =
        if (i ∈ B) = (i ∈ C) then
          if i ∈ A then (if i ∈ B then -(1 - δ) else 0)
          else (if i ∈ B then -δ else 1)
        else 0 by
    intro i
    simpa [q] using pmfExpectation_oxrCoordinateTriplePMF_selectedSign δ hδ
      (decide (i ∈ A)) (decide (i ∈ B)) (decide (i ∈ C))]
  by_cases hBC : B = C
  · subst C
    simp only [eq_self, true_and, ite_true]
    by_cases hAB : A ⊆ B
    · rw [if_pos hAB]
      rw [show (fun i : Fin n ↦
          if i ∈ A then (if i ∈ B then -(1 - δ) else 0)
          else if i ∈ B then -δ else 1) =
          fun i ↦ if i ∈ A then -(1 - δ) else if i ∈ B then -δ else 1 by
        funext i
        by_cases hiA : i ∈ A
        · simp [hiA, hAB hiA]
        · simp [hiA]]
      exact prod_piecewise_two_sets A B hAB (-(1 - δ)) (-δ)
    · rw [if_neg hAB]
      obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.mp hAB
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hiA, hiB]
  · rw [if_neg (fun h ↦ hBC h.1)]
    obtain ⟨i, hi⟩ : ∃ i, (i ∈ B) ≠ (i ∈ C) := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hBC (Finset.ext fun i ↦ iff_of_eq (h i))
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- The first OXR query is uniform: its expectation is the constant Fourier coefficient. -/
theorem pmfExpectation_oxrTripleCubePMF_first {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ f (oxrQueryPoint sample 0)) =
      fourierCoeff f ∅ := by
  classical
  calc
    _ = pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ ∑ S, fourierCoeff f S *
          monomial S (oxrQueryPoint sample 0)) := by
      apply congrArg (pmfExpectation (oxrTripleCubePMF n δ hδ))
      funext sample
      exact fourier_expansion f (oxrQueryPoint sample 0)
    _ = ∑ S, pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ fourierCoeff f S *
          monomial S (oxrQueryPoint sample 0)) := by
      rw [pmfExpectation_sum]
    _ = ∑ S, fourierCoeff f S *
        pmfExpectation (oxrTripleCubePMF n δ hδ)
          (fun sample ↦ monomial S (oxrQueryPoint sample 0) *
            monomial ∅ (oxrQueryPoint sample 1) *
            monomial ∅ (oxrQueryPoint sample 2)) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pmfExpectation_const_mul]
      apply congrArg (fun t ↦ fourierCoeff f S * t)
      apply congrArg (pmfExpectation (oxrTripleCubePMF n δ hδ))
      funext sample
      simp [monomial]
    _ = ∑ S, fourierCoeff f S *
        (if S ⊆ (∅ : Finset (Fin n)) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pmfExpectation_oxrTripleCubePMF_monomials]
      by_cases hS : S = ∅
      · subst S
        simp
      · simp [hS]
    _ = fourierCoeff f ∅ := by simp

/-- The second and third OXR queries form a `(-δ)`-correlated pair. -/
theorem pmfExpectation_oxrTripleCubePMF_second_mul_third {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ f (oxrQueryPoint sample 1) *
          f (oxrQueryPoint sample 2)) =
      noiseStability (-δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ f := by
  classical
  calc
    _ = pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ ∑ S, ∑ T,
          (fourierCoeff f S * fourierCoeff f T) *
            (monomial S (oxrQueryPoint sample 1) *
              monomial T (oxrQueryPoint sample 2))) := by
      apply congrArg (pmfExpectation (oxrTripleCubePMF n δ hδ))
      funext sample
      rw [fourier_expansion f (oxrQueryPoint sample 1),
        fourier_expansion f (oxrQueryPoint sample 2), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = ∑ S, ∑ T, (fourierCoeff f S * fourierCoeff f T) *
        pmfExpectation (oxrTripleCubePMF n δ hδ)
          (fun sample ↦ monomial ∅ (oxrQueryPoint sample 0) *
            monomial S (oxrQueryPoint sample 1) *
            monomial T (oxrQueryPoint sample 2)) := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro T _
      rw [pmfExpectation_const_mul]
      apply congrArg (fun t ↦ (fourierCoeff f S * fourierCoeff f T) * t)
      apply congrArg (pmfExpectation (oxrTripleCubePMF n δ hδ))
      funext sample
      simp [monomial]
    _ = ∑ S, (-δ) ^ S.card * fourierCoeff f S ^ 2 := by
      apply Finset.sum_congr rfl
      intro S _
      simp_rw [pmfExpectation_oxrTripleCubePMF_monomials]
      simp
      ring
    _ = _ := by
      rw [noiseStability_eq_sum_rho_pow_mul_sq_fourierCoeff]

/-- The exact Fourier expansion of the OXR triple product before using oddness. -/
theorem pmfExpectation_oxrTripleCubePMF_tripleProduct_fourier {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) :
    pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ f (oxrQueryPoint sample 0) *
          f (oxrQueryPoint sample 1) * f (oxrQueryPoint sample 2)) =
      ∑ S, fourierCoeff f S ^ 2 *
        ∑ J, if J ⊆ S then
          (-(1 - δ)) ^ J.card * (-δ) ^ (S.card - J.card) *
            fourierCoeff f J
        else 0 := by
  classical
  calc
    _ = pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ ∑ A, ∑ B, ∑ C,
          (fourierCoeff f A * fourierCoeff f B * fourierCoeff f C) *
            (monomial A (oxrQueryPoint sample 0) *
              monomial B (oxrQueryPoint sample 1) *
              monomial C (oxrQueryPoint sample 2))) := by
      apply congrArg (pmfExpectation (oxrTripleCubePMF n δ hδ))
      funext sample
      rw [fourier_expansion f (oxrQueryPoint sample 0),
        fourier_expansion f (oxrQueryPoint sample 1),
        fourier_expansion f (oxrQueryPoint sample 2),
        Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro C _
      ring
    _ = ∑ A, ∑ B, ∑ C,
        (fourierCoeff f A * fourierCoeff f B * fourierCoeff f C) *
          pmfExpectation (oxrTripleCubePMF n δ hδ)
            (fun sample ↦ monomial A (oxrQueryPoint sample 0) *
              monomial B (oxrQueryPoint sample 1) *
              monomial C (oxrQueryPoint sample 2)) := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro A _
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro B _
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro C _
      rw [pmfExpectation_const_mul]
    _ = ∑ A, ∑ B,
        (fourierCoeff f A * fourierCoeff f B ^ 2) *
          (if A ⊆ B then
            (-(1 - δ)) ^ A.card * (-δ) ^ (B.card - A.card)
          else 0) := by
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.sum_eq_single B]
      · rw [pmfExpectation_oxrTripleCubePMF_monomials]
        simp
        ring_nf
      · intro C _ hCB
        rw [pmfExpectation_oxrTripleCubePMF_monomials]
        simp [Ne.symm hCB]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      by_cases hJS : J ⊆ S
      · simp [hJS]
        ring
      · simp [hJS]

/-- Reindexing a random ambient subset by its intersection with a fixed set gives the usual
random-subset-of-that-set weights. -/
theorem expectDeltaRandomSubset_intersection_eq_sum {n : ℕ} (ρ : ℝ)
    (S : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    expectDeltaRandomSubset n ρ (fun K ↦ g (S ∩ K)) =
      ∑ J, if J ⊆ S then
        ρ ^ J.card * (1 - ρ) ^ (S \ J).card * g J
      else 0 := by
  classical
  unfold expectDeltaRandomSubset
  calc
    (∑ K : Finset (Fin n), deltaRandomSubsetWeight n ρ K * g (S ∩ K)) =
        ∑ K : Finset (Fin n), ∑ J : Finset (Fin n),
          if S ∩ K = J then deltaRandomSubsetWeight n ρ K * g J else 0 := by
      apply Finset.sum_congr rfl
      intro K _
      simp
    _ = ∑ J : Finset (Fin n), ∑ K : Finset (Fin n),
          if S ∩ K = J then deltaRandomSubsetWeight n ρ K * g J else 0 :=
      Finset.sum_comm
    _ = ∑ J : Finset (Fin n),
        (∑ K : Finset (Fin n),
          if S ∩ K = J then deltaRandomSubsetWeight n ρ K else 0) * g J := by
      apply Finset.sum_congr rfl
      intro J _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro K _
      by_cases h : S ∩ K = J <;> simp [h]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro J _
      rw [sum_deltaRandomSubsetWeight_inter_eq]
      by_cases hJS : J ⊆ S <;> simp [hJS]

/-- The inner random-subset Fourier average in Equation (7.7).  Sampling an ambient
`(1-δ)`-random set and intersecting with `S` realizes the book's notation
`J ⊆_{1-δ} S`. -/
noncomputable def oxrRandomSubsetFourierAverage {n : ℕ} (δ : ℝ)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectDeltaRandomSubset n (1 - δ) fun K ↦
    (-1 : ℝ) ^ (S ∩ K).card * fourierCoeff f (S ∩ K)

/-- The absolute-value random-subset average appearing in Exercise 7.29(c). -/
noncomputable def oxrRandomSubsetAbsFourierAverage {n : ℕ} (δ : ℝ)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) : ℝ :=
  expectDeltaRandomSubset n (1 - δ) fun K ↦
    |fourierCoeff f (S ∩ K)|

/-- Weighted Cauchy--Schwarz for the random-subset distribution. -/
private theorem expectDeltaRandomSubset_abs_le_sqrt_sq {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (g : Finset (Fin n) → ℝ) :
    expectDeltaRandomSubset n ρ (fun J ↦ |g J|) ≤
      Real.sqrt (expectDeltaRandomSubset n ρ fun J ↦ g J ^ 2) := by
  classical
  let w : Finset (Fin n) → ℝ := deltaRandomSubsetWeight n ρ
  have hw (J : Finset (Fin n)) : 0 ≤ w J :=
    deltaRandomSubsetWeight_nonneg n hρ.1 hρ.2 J
  have hfactor (J : Finset (Fin n)) :
      w J * |g J| = Real.sqrt (w J) * (Real.sqrt (w J) * |g J|) := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw J)]
  have hfirst :
      (∑ J, Real.sqrt (w J) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hw _)]
    exact sum_deltaRandomSubsetWeight n ρ
  have hsecond :
      (∑ J, (Real.sqrt (w J) * |g J|) ^ 2) =
        ∑ J, w J * g J ^ 2 := by
    apply Finset.sum_congr rfl
    intro J _
    rw [mul_pow, Real.sq_sqrt (hw J), sq_abs]
  unfold expectDeltaRandomSubset
  change (∑ J, w J * |g J|) ≤ Real.sqrt (∑ J, w J * g J ^ 2)
  calc
    (∑ J, w J * |g J|) =
        ∑ J, Real.sqrt (w J) * (Real.sqrt (w J) * |g J|) := by
      apply Finset.sum_congr rfl
      intro J _
      exact hfactor J
    _ ≤ Real.sqrt (∑ J, Real.sqrt (w J) ^ 2) *
        Real.sqrt (∑ J, (Real.sqrt (w J) * |g J|) ^ 2) := by
      simpa using Real.sum_mul_le_sqrt_mul_sqrt
        (Finset.univ : Finset (Finset (Fin n)))
        (fun J ↦ Real.sqrt (w J))
        (fun J ↦ Real.sqrt (w J) * |g J|)
    _ = _ := by rw [hfirst, hsecond]; simp

/-- Above degree `t`, the random-subset absolute Fourier average has the square-root
tail bound used in Exercise 7.29(c). -/
private theorem oxrRandomSubsetAbsFourierAverage_le_sqrt_of_lt_card
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hδhalf : δ ≤ 1 / 2) (f : BoundedCubeFunction n)
    (t : ℕ) (S : Finset (Fin n)) (hSt : t < S.card) :
    oxrRandomSubsetAbsFourierAverage δ f.toFun S ≤
      Real.sqrt ((1 - δ) ^ t) := by
  classical
  let q : ℝ := 1 - δ
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> dsimp only [q] <;> linarith [hδ.1, hδ.2]
  have hδq : δ ≤ q := by dsimp only [q]; linarith
  have hweight (J : Finset (Fin n)) (hJS : J ⊆ S) :
      q ^ J.card * (1 - q) ^ (S \ J).card ≤ q ^ S.card := by
    have hpow : (1 - q) ^ (S \ J).card ≤ q ^ (S \ J).card :=
      pow_le_pow_left₀ (by dsimp only [q]; linarith [hδ.1])
        (by dsimp only [q]; linarith) _
    calc
      q ^ J.card * (1 - q) ^ (S \ J).card ≤
          q ^ J.card * q ^ (S \ J).card :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hq.1 _)
      _ = q ^ S.card := by
        rw [← pow_add, Finset.card_sdiff_of_subset hJS]
        rw [Nat.add_sub_of_le (Finset.card_le_card hJS)]
  have hsquare :
      expectDeltaRandomSubset n q
          (fun K ↦ fourierCoeff f.toFun (S ∩ K) ^ 2) ≤ q ^ t := by
    let g : Finset (Fin n) → ℝ := fun J ↦ fourierCoeff f.toFun J ^ 2
    change expectDeltaRandomSubset n q (fun K ↦ g (S ∩ K)) ≤ q ^ t
    rw [expectDeltaRandomSubset_intersection_eq_sum]
    dsimp only [g]
    calc
      (∑ J, if J ⊆ S then
          q ^ J.card * (1 - q) ^ (S \ J).card *
            fourierCoeff f.toFun J ^ 2
        else 0) ≤
          ∑ J, q ^ S.card * fourierCoeff f.toFun J ^ 2 := by
        apply Finset.sum_le_sum
        intro J _
        by_cases hJS : J ⊆ S
        · rw [if_pos hJS]
          exact mul_le_mul_of_nonneg_right (hweight J hJS)
            (sq_nonneg (fourierCoeff f.toFun J))
        · rw [if_neg hJS]
          exact mul_nonneg (pow_nonneg hq.1 _)
            (sq_nonneg (fourierCoeff f.toFun J))
      _ = q ^ S.card * ∑ J, fourierCoeff f.toFun J ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ q ^ S.card * 1 :=
        mul_le_mul_of_nonneg_left f.sum_sq_fourierCoeff_le_one
          (pow_nonneg hq.1 _)
      _ ≤ q ^ t := by
        rw [mul_one]
        exact pow_le_pow_of_le_one hq.1 hq.2 (Nat.le_of_lt hSt)
  calc
    oxrRandomSubsetAbsFourierAverage δ f.toFun S =
        expectDeltaRandomSubset n q
          (fun K ↦ |fourierCoeff f.toFun (S ∩ K)|) := rfl
    _ ≤ Real.sqrt (expectDeltaRandomSubset n q
          fun K ↦ fourierCoeff f.toFun (S ∩ K) ^ 2) :=
      expectDeltaRandomSubset_abs_le_sqrt_sq q hq _
    _ ≤ Real.sqrt (q ^ t) := Real.sqrt_le_sqrt hsquare
    _ = _ := rfl

/-- The signed random-subset average is bounded below by the negative of its
absolute-value companion. -/
private theorem neg_oxrRandomSubsetFourierAverage_le_abs
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (S : Finset (Fin n)) :
    -oxrRandomSubsetFourierAverage δ f S ≤
      oxrRandomSubsetAbsFourierAverage δ f S := by
  classical
  have hq0 : 0 ≤ 1 - δ := by linarith [hδ.2]
  have hq1 : 1 - δ ≤ 1 := by linarith [hδ.1]
  unfold oxrRandomSubsetFourierAverage oxrRandomSubsetAbsFourierAverage
    expectDeltaRandomSubset
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro K _
  have hw : 0 ≤ deltaRandomSubsetWeight n (1 - δ) K :=
    deltaRandomSubsetWeight_nonneg n hq0 hq1 K
  calc
    -(deltaRandomSubsetWeight n (1 - δ) K *
        ((-1 : ℝ) ^ (S ∩ K).card * fourierCoeff f (S ∩ K))) =
        deltaRandomSubsetWeight n (1 - δ) K *
          -((-1 : ℝ) ^ (S ∩ K).card * fourierCoeff f (S ∩ K)) := by ring
    _ ≤ deltaRandomSubsetWeight n (1 - δ) K *
          |(-1 : ℝ) ^ (S ∩ K).card * fourierCoeff f (S ∩ K)| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) hw
    _ = deltaRandomSubsetWeight n (1 - δ) K *
          |fourierCoeff f (S ∩ K)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- An odd cube function has no Fourier coefficient on an even-cardinality set. -/
theorem fourierCoeff_even_eq_zero_of_odd {n : ℕ}
    {f : {−1,1}^[n] → ℝ} (hf : Function.Odd f)
    (S : Finset (Fin n)) (hS : Even S.card) :
    fourierCoeff f S = 0 := by
  have hpart : oddPart f = f := by
    funext x
    rw [oddPart, hf x]
    ring
  rw [← hpart, fourierCoeff_oddPart_of_even f S hS]

/-- The negative-correlation stability term of an odd bounded cube function is
at most its correlation magnitude after negation. -/
private theorem neg_noiseStability_neg_le_of_odd {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) (hf : Function.Odd f.toFun) :
    -noiseStability (-δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ f.toFun ≤ δ := by
  classical
  rw [noiseStability_eq_sum_rho_pow_mul_sq_fourierCoeff]
  calc
    -(∑ S, (-δ) ^ S.card * fourierCoeff f.toFun S ^ 2) =
        ∑ S, δ ^ S.card * fourierCoeff f.toFun S ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro S _
      rcases Nat.even_or_odd S.card with hSeven | hSodd
      · rw [fourierCoeff_even_eq_zero_of_odd hf S hSeven]
        simp
      · rw [show -δ = (-1 : ℝ) * δ by ring, mul_pow,
          hSodd.neg_one_pow]
        ring
    _ ≤ ∑ S, δ * fourierCoeff f.toFun S ^ 2 := by
      apply Finset.sum_le_sum
      intro S _
      rcases Nat.even_or_odd S.card with hSeven | hSodd
      · rw [fourierCoeff_even_eq_zero_of_odd hf S hSeven]
        simp
      · apply mul_le_mul_of_nonneg_right _
          (sq_nonneg (fourierCoeff f.toFun S))
        apply pow_le_of_le_one hδ.1 hδ.2
        intro hcard
        rw [hcard] at hSodd
        norm_num at hSodd
    _ = δ * ∑ S, fourierCoeff f.toFun S ^ 2 := by rw [Finset.mul_sum]
    _ ≤ δ * 1 :=
      mul_le_mul_of_nonneg_left f.sum_sq_fourierCoeff_le_one hδ.1
    _ = δ := by ring

/-- Splitting Equation (7.7)'s random-subset term at degree `t` gives the
high-degree square-root tail and the printed low-degree remainder. -/
private theorem neg_oxrFourierSum_le_low_add_tail {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hδhalf : δ ≤ 1 / 2)
    (f : BoundedCubeFunction n) (t : ℕ) :
    -(∑ S, fourierCoeff f.toFun S ^ 2 *
        oxrRandomSubsetFourierAverage δ f.toFun S) ≤
      Real.sqrt ((1 - δ) ^ t) +
        ∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S := by
  classical
  let b : ℝ := Real.sqrt ((1 - δ) ^ t)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsigned (S : Finset (Fin n)) :
      -(fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetFourierAverage δ f.toFun S) ≤
        fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S := by
    calc
      -(fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetFourierAverage δ f.toFun S) =
          fourierCoeff f.toFun S ^ 2 *
            (-oxrRandomSubsetFourierAverage δ f.toFun S) := by ring
      _ ≤ fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S :=
        mul_le_mul_of_nonneg_left
          (neg_oxrRandomSubsetFourierAverage_le_abs δ hδ f.toFun S)
          (sq_nonneg _)
  calc
    -(∑ S, fourierCoeff f.toFun S ^ 2 *
        oxrRandomSubsetFourierAverage δ f.toFun S) =
        ∑ S, -(fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetFourierAverage δ f.toFun S) := by
      rw [Finset.sum_neg_distrib]
    _ ≤ ∑ S, (
        (if S.card ≤ t then
          fourierCoeff f.toFun S ^ 2 *
            oxrRandomSubsetAbsFourierAverage δ f.toFun S
        else 0) + b * fourierCoeff f.toFun S ^ 2) := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hlow : S.card ≤ t
      · rw [if_pos hlow]
        exact (hsigned S).trans (le_add_of_nonneg_right
          (mul_nonneg hb (sq_nonneg _)))
      · rw [if_neg hlow, zero_add]
        calc
          -(fourierCoeff f.toFun S ^ 2 *
              oxrRandomSubsetFourierAverage δ f.toFun S) ≤
              fourierCoeff f.toFun S ^ 2 *
                oxrRandomSubsetAbsFourierAverage δ f.toFun S := hsigned S
          _ ≤ fourierCoeff f.toFun S ^ 2 * b :=
            mul_le_mul_of_nonneg_left
              (oxrRandomSubsetAbsFourierAverage_le_sqrt_of_lt_card
                δ hδ hδhalf f t S (Nat.lt_of_not_ge hlow))
              (sq_nonneg _)
          _ = b * fourierCoeff f.toFun S ^ 2 := mul_comm _ _
    _ = (∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S) +
        b * ∑ S, fourierCoeff f.toFun S ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter]
    _ ≤ (∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S) + b * 1 := by
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left f.sum_sq_fourierCoeff_le_one hb) _
    _ = Real.sqrt ((1 - δ) ^ t) +
        ∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S := by
      dsimp only [b]
      ring

/-- For an odd function, the raw joint-moment inner sum is exactly the random-subset average
printed in Equation (7.7). -/
private theorem oxrTripleFourierTerm_eq_randomSubsetAverage_of_odd {n : ℕ}
    (δ : ℝ) (f : {−1,1}^[n] → ℝ) (hf : Function.Odd f)
    (S : Finset (Fin n)) :
    fourierCoeff f S ^ 2 *
        (∑ J, if J ⊆ S then
          (-(1 - δ)) ^ J.card * (-δ) ^ (S.card - J.card) *
            fourierCoeff f J
        else 0) =
      fourierCoeff f S ^ 2 * oxrRandomSubsetFourierAverage δ f S := by
  classical
  rcases Nat.even_or_odd S.card with hSeven | hSodd
  · rw [fourierCoeff_even_eq_zero_of_odd hf S hSeven]
    simp
  · apply congrArg (fun t : ℝ ↦ fourierCoeff f S ^ 2 * t)
    rw [oxrRandomSubsetFourierAverage]
    let g : Finset (Fin n) → ℝ := fun J ↦
      (-1 : ℝ) ^ J.card * fourierCoeff f J
    change (∑ J, if J ⊆ S then
        (-(1 - δ)) ^ J.card * (-δ) ^ (S.card - J.card) *
          fourierCoeff f J
      else 0) = expectDeltaRandomSubset n (1 - δ) (fun K ↦ g (S ∩ K))
    rw [expectDeltaRandomSubset_intersection_eq_sum]
    dsimp only [g]
    apply Finset.sum_congr rfl
    intro J _
    by_cases hJS : J ⊆ S
    · rw [if_pos hJS]
      rw [Finset.card_sdiff_of_subset hJS]
      rcases Nat.even_or_odd J.card with hJeven | hJodd
      · rw [fourierCoeff_even_eq_zero_of_odd hf J hJeven]
        simp
      · have hdiffEven : Even (S.card - J.card) :=
          Nat.Odd.sub_odd hSodd hJodd
        rw [show (-(1 - δ)) = (-1 : ℝ) * (1 - δ) by ring,
          show -δ = (-1 : ℝ) * δ by ring, mul_pow, mul_pow,
          hJodd.neg_one_pow, hdiffEven.neg_one_pow]
        rw [if_pos hJS]
        ring
    · simp [hJS]

/-- The trilinear OXR moment in the exact Equation (7.7) form for odd functions. -/
theorem pmfExpectation_oxrTripleCubePMF_tripleProduct_eq_randomSubsetAverage
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : {−1,1}^[n] → ℝ) (hf : Function.Odd f) :
    pmfExpectation (oxrTripleCubePMF n δ hδ)
        (fun sample ↦ f (oxrQueryPoint sample 0) *
          f (oxrQueryPoint sample 1) * f (oxrQueryPoint sample 2)) =
      ∑ S, fourierCoeff f S ^ 2 *
        oxrRandomSubsetFourierAverage δ f S := by
  rw [pmfExpectation_oxrTripleCubePMF_tripleProduct_fourier]
  apply Finset.sum_congr rfl
  intro S _
  exact oxrTripleFourierTerm_eq_randomSubsetAverage_of_odd δ f hf S

/-- Acceptance probability of the OXR test from Exercise 7.29(b), with independent
randomized-sign semantics for a bounded real-valued function. -/
noncomputable def oxrAcceptanceProbability {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (f : BoundedCubeFunction n) : ℝ :=
  pmfExpectation (oxrTripleCubePMF n δ hδ) fun sample ↦
    oxrPredicate.randomizedValue
      (fun query ↦ f (oxrQueryPoint sample query))
      (fun query ↦ f.mem_Icc (oxrQueryPoint sample query))

/-- The concrete odd-symmetrized OXR tester accepts exactly as the raw OXR test applied to the
odd part of the bounded function. -/
theorem oxrOddSignTester_acceptanceProbability {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (f : BoundedCubeFunction n) :
    (oxrOddSignTester n δ hδ).toSignTester.acceptanceProbability f =
      oxrAcceptanceProbability δ hδ f.oddPart := by
  let baseCheck : (Fin n → Fin 3 → Sign) → SignQueryCheck n := fun sample ↦
    { predicate := oxrPredicate
      queries := oxrQueryPoint sample }
  rw [SignTester.acceptanceProbability, OXRSignTester.toSignTester,
    oxrOddSignTester, pmfExpectation_bind]
  simp_rw [pmfExpectation_map, Function.comp_def,
    pmfExpectation_uniformPMF_eq_expect]
  change pmfExpectation (oxrTripleCubePMF n δ hδ)
      (fun sample ↦ (baseCheck sample).oddSymmetrizedValue f) = _
  simp_rw [SignQueryCheck.oddSymmetrizedValue_eq_oddPart]
  rfl

/-- O'Donnell, Equation (7.7): the exact OXR acceptance formula for odd bounded
cube functions. -/
theorem oxrAcceptanceProbability_eq_equationSevenSeven {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) (hf : Function.Odd f.toFun) :
    oxrAcceptanceProbability δ hδ f =
      (3 : ℝ) / 4 -
        (1 : ℝ) / 4 *
          noiseStability (-δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ f.toFun -
        (1 : ℝ) / 4 *
          ∑ S, fourierCoeff f.toFun S ^ 2 *
            oxrRandomSubsetFourierAverage δ f.toFun S := by
  classical
  unfold oxrAcceptanceProbability
  simp_rw [oxrPredicate_randomizedValue]
  rw [show (fun sample : Fin n → Fin 3 → Sign ↦
      (3 : ℝ) / 4 - f (oxrQueryPoint sample 0) / 4 -
        (f (oxrQueryPoint sample 1) * f (oxrQueryPoint sample 2)) / 4 -
        (f (oxrQueryPoint sample 0) * f (oxrQueryPoint sample 1) *
          f (oxrQueryPoint sample 2)) / 4) =
      fun sample ↦ (3 : ℝ) / 4 +
        (-1 / 4) * f (oxrQueryPoint sample 0) +
        (-1 / 4) *
          (f (oxrQueryPoint sample 1) * f (oxrQueryPoint sample 2)) +
        (-1 / 4) *
          (f (oxrQueryPoint sample 0) * f (oxrQueryPoint sample 1) *
            f (oxrQueryPoint sample 2)) by
        funext sample
        ring]
  rw [pmfExpectation_add, pmfExpectation_add, pmfExpectation_add,
    pmfExpectation_const, pmfExpectation_const_mul,
    pmfExpectation_const_mul, pmfExpectation_const_mul,
    pmfExpectation_oxrTripleCubePMF_first,
    pmfExpectation_oxrTripleCubePMF_second_mul_third,
    pmfExpectation_oxrTripleCubePMF_tripleProduct_eq_randomSubsetAverage
      δ hδ f.toFun hf]
  rw [fourierCoeff_even_eq_zero_of_odd hf ∅ (by simp)]
  ring

/-- O'Donnell, Exercise 7.29(c): the OXR acceptance formula is bounded by
the negative-stability contribution, the square-root high-degree tail, and
the low-degree random-subset absolute Fourier averages. -/
theorem oxrAcceptanceProbability_le_exerciseSevenTwentyNine {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hδhalf : δ ≤ 1 / 2)
    (f : BoundedCubeFunction n) (hf : Function.Odd f.toFun) (t : ℕ) :
    oxrAcceptanceProbability δ hδ f ≤
      (3 : ℝ) / 4 + δ / 4 +
        (1 : ℝ) / 4 * Real.sqrt ((1 - δ) ^ t) +
        (1 : ℝ) / 4 *
          ∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
            oxrRandomSubsetAbsFourierAverage δ f.toFun S := by
  rw [oxrAcceptanceProbability_eq_equationSevenSeven δ hδ f hf]
  have hnoise := neg_noiseStability_neg_le_of_odd δ hδ f hf
  have hfourier := neg_oxrFourierSum_le_low_add_tail δ hδ hδhalf f t
  linarith

/-- The low-degree coefficient estimate needed by Exercise 7.29(d), stated directly at the
stable-influence representation boundary. -/
private theorem abs_fourierCoeff_le_sqrt_of_small_stableInfluences
    {n : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    {f : {−1,1}^[n] → ℝ} (hsmall : HasSmallStableInfluences ε ε f)
    (t : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty) (hSt : S.card ≤ t) :
    |fourierCoeff f S| ≤ Real.sqrt (ε / (1 - ε) ^ (t - 1)) := by
  obtain ⟨i, hi⟩ := hS
  have hbasePos : 0 < 1 - ε := by linarith [hε.2]
  have hbaseLe : 1 - ε ≤ 1 := by linarith [hε.1]
  have hpow : (1 - ε) ^ (t - 1) ≤ (1 - ε) ^ (S.card - 1) :=
    pow_le_pow_of_le_one hbasePos.le hbaseLe (by omega)
  have hterm :
      (1 - ε) ^ (S.card - 1) * fourierCoeff f S ^ 2 ≤
        stableInfluence (1 - ε) f i := by
    rw [stableInfluence]
    exact Finset.single_le_sum
      (fun T _ ↦ mul_nonneg (pow_nonneg hbasePos.le (T.card - 1))
        (sq_nonneg (fourierCoeff f T)))
      (show S ∈ (Finset.univ.filter fun T : Finset (Fin n) ↦ i ∈ T) by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
  have hweighted :
      (1 - ε) ^ (t - 1) * fourierCoeff f S ^ 2 ≤ ε := by
    calc
      _ ≤ (1 - ε) ^ (S.card - 1) * fourierCoeff f S ^ 2 :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ ≤ stableInfluence (1 - ε) f i := hterm
      _ ≤ ε := hsmall i
  apply Real.abs_le_sqrt
  exact (le_div_iff₀ (pow_pos hbasePos (t - 1))).2
    (by simpa [mul_comm] using hweighted)

/-- Low-degree Fourier regularity bounds every absolute random-subset average supported inside
a low-degree set. -/
private theorem oxrRandomSubsetAbsFourierAverage_le_of_lowDegreeRegular
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    {f : {−1,1}^[n] → ℝ} (hf : Function.Odd f)
    {R : ℝ} {t : ℕ} (hR : 0 ≤ R)
    (hregular : IsLowDegreeFourierRegular R t f)
    (S : Finset (Fin n)) (hSt : S.card ≤ t) :
    oxrRandomSubsetAbsFourierAverage δ f S ≤ R := by
  classical
  have hq0 : 0 ≤ 1 - δ := by linarith [hδ.2]
  have hq1 : 1 - δ ≤ 1 := by linarith [hδ.1]
  unfold oxrRandomSubsetAbsFourierAverage expectDeltaRandomSubset
  calc
    (∑ K, deltaRandomSubsetWeight n (1 - δ) K *
        |fourierCoeff f (S ∩ K)|) ≤
        ∑ K, deltaRandomSubsetWeight n (1 - δ) K * R := by
      apply Finset.sum_le_sum
      intro K _
      apply mul_le_mul_of_nonneg_left _
        (deltaRandomSubsetWeight_nonneg n hq0 hq1 K)
      by_cases hJ : (S ∩ K).Nonempty
      · exact hregular (S ∩ K) hJ
          ((Finset.card_le_card Finset.inter_subset_left).trans hSt)
      · have hempty : S ∩ K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        rw [hempty, fourierCoeff_even_eq_zero_of_odd hf ∅ (by simp)]
        simpa using hR
    _ = (∑ K, deltaRandomSubsetWeight n (1 - δ) K) * R := by
      rw [Finset.sum_mul]
    _ = R := by rw [sum_deltaRandomSubsetWeight]; ring

/-- The complete low-degree remainder is at most the regularity parameter. -/
private theorem oxrLowDegreeRemainder_le_of_lowDegreeRegular
    {n : ℕ} (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : BoundedCubeFunction n) (hf : Function.Odd f.toFun)
    {R : ℝ} {t : ℕ} (hR : 0 ≤ R)
    (hregular : IsLowDegreeFourierRegular R t f.toFun) :
    (∑ S with S.card ≤ t, fourierCoeff f.toFun S ^ 2 *
      oxrRandomSubsetAbsFourierAverage δ f.toFun S) ≤ R := by
  classical
  rw [Finset.sum_filter]
  calc
    (∑ S, if S.card ≤ t then
        fourierCoeff f.toFun S ^ 2 *
          oxrRandomSubsetAbsFourierAverage δ f.toFun S
      else 0) ≤ ∑ S, R * fourierCoeff f.toFun S ^ 2 := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hSt : S.card ≤ t
      · rw [if_pos hSt]
        calc
          fourierCoeff f.toFun S ^ 2 *
              oxrRandomSubsetAbsFourierAverage δ f.toFun S ≤
              fourierCoeff f.toFun S ^ 2 * R :=
            mul_le_mul_of_nonneg_left
              (oxrRandomSubsetAbsFourierAverage_le_of_lowDegreeRegular
                δ hδ hf hR hregular S hSt) (sq_nonneg _)
          _ = R * fourierCoeff f.toFun S ^ 2 := mul_comm _ _
      · rw [if_neg hSt]
        exact mul_nonneg hR (sq_nonneg _)
    _ = R * ∑ S, fourierCoeff f.toFun S ^ 2 := by rw [Finset.mul_sum]
    _ ≤ R * 1 :=
      mul_le_mul_of_nonneg_left f.sum_sq_fourierCoeff_le_one hR
    _ = R := by ring

/-- O'Donnell, Exercise 7.29(b): every dictator is accepted by the OXR test with
probability one. -/
theorem oxrAcceptanceProbability_dictator {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    oxrAcceptanceProbability δ hδ
      (BoundedCubeFunction.ofBoolean (dictator i)) = 1 := by
  classical
  have hodd : Function.Odd (dictator i).toReal := by
    intro x
    change signValue ((-x) i) = -signValue (x i)
    rw [Pi.neg_apply, signValue_neg]
  have hdictator : (dictator i).toReal = monomial {i} := by
    funext x
    exact dictator_toReal_eq_monomial_singleton i x
  have havg :
      oxrRandomSubsetFourierAverage δ (monomial {i}) {i} = -(1 - δ) := by
    rw [oxrRandomSubsetFourierAverage]
    let g : Finset (Fin n) → ℝ := fun J ↦
      (-1 : ℝ) ^ J.card * fourierCoeff (monomial {i}) J
    change expectDeltaRandomSubset n (1 - δ) (fun K ↦ g ({i} ∩ K)) = _
    rw [expectDeltaRandomSubset_intersection_eq_sum]
    dsimp only [g]
    rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
    · rw [fourierCoeff_monomial, if_pos rfl]
      simp
    · intro J _ hJ
      rw [fourierCoeff_monomial, if_neg (Ne.symm hJ)]
      simp
    · simp
  have hsum :
      (∑ S, fourierCoeff (monomial {i}) S ^ 2 *
        oxrRandomSubsetFourierAverage δ (monomial {i}) S) = -(1 - δ) := by
    rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
    · rw [fourierCoeff_monomial, if_pos rfl, havg]
      norm_num
    · intro S _ hS
      rw [fourierCoeff_monomial, if_neg (Ne.symm hS)]
      simp
    · simp
  rw [oxrAcceptanceProbability_eq_equationSevenSeven δ hδ _ hodd]
  change (3 : ℝ) / 4 - (1 : ℝ) / 4 *
      noiseStability (-δ) _ (dictator i).toReal -
        (1 : ℝ) / 4 *
          ∑ S, fourierCoeff (dictator i).toReal S ^ 2 *
            oxrRandomSubsetFourierAverage δ (dictator i).toReal S = 1
  rw [noiseStability_dictator]
  rw [hdictator, hsum]
  ring

/-! ## Parameter selection and the three-satisfiability test -/

/-- A degree at which the high-degree OXR tail is smaller than the slack reserved by
Theorem 7.41. -/
noncomputable def hastadThreeSatDegree (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ)) : ℕ :=
  Classical.choose
    (exists_pow_lt_of_lt_one
      (show 0 < (4 * δ) ^ 2 by
        exact sq_pos_of_pos (mul_pos (by norm_num) hδ.1))
      (show 1 - 4 * δ < 1 by linarith [hδ.1]))

theorem hastadThreeSatDegree_tail_lt (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ)) :
    Real.sqrt ((1 - 4 * δ) ^ hastadThreeSatDegree δ hδ) < 4 * δ := by
  rw [Real.sqrt_lt' (by linarith [hδ.1])]
  exact Classical.choose_spec
    (exists_pow_lt_of_lt_one
      (show 0 < (4 * δ) ^ 2 by
        exact sq_pos_of_pos (mul_pos (by norm_num) hδ.1))
      (show 1 - 4 * δ < 1 by linarith [hδ.1]))

/-- The uniform OXR soundness error after fixing the truncation degree. -/
noncomputable def hastadThreeSatOXRError (t : ℕ) (ε : ℝ) : ℝ :=
  if ε < 1 then
    min 1 (Real.sqrt (ε / (1 - ε) ^ (t - 1)) / 4)
  else 1

theorem hastadThreeSatOXRError_mem_Icc (t : ℕ) (ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    hastadThreeSatOXRError t ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hastadThreeSatOXRError]
  split_ifs with hεlt
  · have hbase : 0 ≤ 1 - ε := by linarith [hε.2]
    have harg : 0 ≤ ε / (1 - ε) ^ (t - 1) :=
      div_nonneg hε.1 (pow_nonneg hbase _)
    constructor
    · exact le_min (by norm_num)
        (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    · exact min_le_left _ _
  · norm_num

theorem hastadThreeSatOXRError_tendsto_zero (t : ℕ) :
    Tendsto (hastadThreeSatOXRError t)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0) := by
  let g : ℝ → ℝ := fun ε ↦
    min 1 (Real.sqrt (ε / (1 - ε) ^ (t - 1)) / 4)
  have hgContinuous : ContinuousAt g 0 := by
    dsimp only [g]
    have hden : ContinuousAt (fun ε : ℝ ↦ (1 - ε) ^ (t - 1)) 0 := by
      fun_prop
    have hquot : ContinuousAt
        (fun ε : ℝ ↦ ε / (1 - ε) ^ (t - 1)) 0 :=
      continuousAt_id.div hden (by norm_num)
    exact continuousAt_const.min (hquot.sqrt.div_const 4)
  have hg : Tendsto g (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0) := by
    have hg0 : g 0 = 0 := by simp [g]
    simpa only [hg0] using hgContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi (0 : ℝ)), ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds
  have heq : g =ᶠ[nhdsWithin 0 (Set.Ioi (0 : ℝ))]
      hastadThreeSatOXRError t := by
    filter_upwards [hlt] with ε hε
    simp [g, hastadThreeSatOXRError, hε]
  exact hg.congr' heq

/-- The input-negated OXR tester family used before the two-clause E3-Sat replacement. -/
noncomputable def hastadOXRTestFamily (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ))
    (n : ℕ) (_hn : 0 < n) : OXRSignTester n :=
  oxrOddSignTester n (4 * δ)
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- Exercise 7.29(d), OXR stage: the fixed-noise odd-symmetrized family is a
`(3/4+2δ,1)` Dictator-vs.-No-Notables test. -/
theorem hastadOXR_dictatorVsNoNotables (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ)) :
    IsDictatorVsNoNotablesTest maxOXRPredicates
      (3 / 4 + 2 * δ) 1
      (hastadThreeSatOXRError (hastadThreeSatDegree δ hδ))
      (fun n hn ↦ (hastadOXRTestFamily δ hδ n hn).toSignTester) := by
  let η : ℝ := 4 * δ
  let t : ℕ := hastadThreeSatDegree δ hδ
  have hη : η ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> dsimp only [η] <;> linarith [hδ.1, hδ.2]
  have hηhalf : η ≤ 1 / 2 := by dsimp only [η]; linarith [hδ.2]
  have htail : Real.sqrt ((1 - η) ^ t) < 4 * δ := by
    simpa only [η, t] using hastadThreeSatDegree_tail_lt δ hδ
  refine
    { predicateSet_finite := maxOXRPredicates_finite
      alpha_pos := by linarith [hδ.1]
      alpha_lt_beta := by linarith [hδ.2]
      beta_le_one := le_rfl
      error_mem_Icc := ?_
      error_tendsto_zero := ?_
      usesPredicates := ?_
      dictator_complete := ?_
      noNotables_sound := ?_ }
  · intro ε hε
    exact hastadThreeSatOXRError_mem_Icc t ε hε
  · exact hastadThreeSatOXRError_tendsto_zero t
  · intro n hn
    exact (hastadOXRTestFamily δ hδ n hn).toSignTester_usesMaxOXR
  · intro n hn i
    change 1 ≤ (oxrOddSignTester n η hη).toSignTester.acceptanceProbability
      (BoundedCubeFunction.ofBoolean (dictator i))
    rw [oxrOddSignTester_acceptanceProbability,
      BoundedCubeFunction.oddPart_ofBoolean_dictator,
      oxrAcceptanceProbability_dictator]
  · intro n hn ε hε f hsmall
    change (oxrOddSignTester n η hη).toSignTester.acceptanceProbability f ≤
      3 / 4 + 2 * δ + hastadThreeSatOXRError t ε
    rw [oxrOddSignTester_acceptanceProbability]
    by_cases hεlt : ε < 1
    · let R : ℝ := Real.sqrt (ε / (1 - ε) ^ (t - 1))
      have hR : 0 ≤ R := Real.sqrt_nonneg _
      have hsmallOdd : HasSmallStableInfluences ε ε f.oddPart.toFun := by
        intro i
        exact (stableInfluence_oddPart_le (1 - ε)
          ⟨by linarith [hε.2], by linarith [hε.1]⟩ f.toFun i).trans
            (hsmall i)
      have hregular : IsLowDegreeFourierRegular R t f.oddPart.toFun := by
        intro S hS hSt
        exact abs_fourierCoeff_le_sqrt_of_small_stableInfluences
          ⟨hε.1, hεlt⟩ hsmallOdd t S hS hSt
      have hlow := oxrLowDegreeRemainder_le_of_lowDegreeRegular
        η hη f.oddPart (odd_oddPart f.toFun) hR hregular
      by_cases hRone : R / 4 ≤ 1
      · have hacc := oxrAcceptanceProbability_le_exerciseSevenTwentyNine
          η hη hηhalf f.oddPart (odd_oddPart f.toFun) t
        rw [hastadThreeSatOXRError, if_pos hεlt, min_eq_right hRone]
        dsimp only [R] at hacc hlow ⊢
        linarith
      · have hacc := SignTester.acceptanceProbability_mem_Icc
          (oxrOddSignTester n η hη).toSignTester f
        rw [oxrOddSignTester_acceptanceProbability] at hacc
        rw [hastadThreeSatOXRError, if_pos hεlt,
          min_eq_left (le_of_not_ge hRone)]
        exact hacc.2.trans (by linarith [hδ.1])
    · have hacc := SignTester.acceptanceProbability_mem_Icc
        (oxrOddSignTester n η hη).toSignTester f
      rw [oxrOddSignTester_acceptanceProbability] at hacc
      rw [hastadThreeSatOXRError, if_neg hεlt]
      exact hacc.2.trans (by linarith [hδ.1])

/-- The E3-Sat tester family obtained from the OXR family by the exact two-clause replacement. -/
noncomputable def hastadThreeSatTesterFamily (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ))
    (n : ℕ) (hn : 0 < n) : SignTester n :=
  (hastadOXRTestFamily δ hδ n hn).toE3SatTester

/-- O'Donnell, Theorem 7.41: for every `0 < δ < 1/8`, there is a
`(7/8+δ,1)` Dictator-vs.-No-Notables test using only three-literal OR predicates. -/
theorem hastadThreeSat_dictatorVsNoNotables (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ)) :
    IsDictatorVsNoNotablesTest maxE3SatSignPredicates
      (7 / 8 + δ) 1
      (oxrE3SatReplacementError
        (hastadThreeSatOXRError (hastadThreeSatDegree δ hδ)))
      (hastadThreeSatTesterFamily δ hδ) := by
  have hOXR := hastadOXR_dictatorVsNoNotables δ hδ
  have hSat := oxrDictatorTest_to_e3Sat_affine
    (hastadOXRTestFamily δ hδ) hOXR
  convert hSat using 1 <;> first | ring | rfl

end FABL
