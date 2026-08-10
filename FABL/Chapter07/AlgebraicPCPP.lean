/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter03.SubspacesAndDecisionTrees.Subspaces
public import FABL.Chapter05.InnerProductModTwo
public import FABL.Chapter05.ThresholdCircuits
public import FABL.Chapter06.LearningAndTesting.MatrixProductVerification
public import FABL.Chapter06.Pseudorandomness.FourierFourthMoment
public import FABL.Chapter07.PCPPConstructions
public import FABL.Chapter07.PCPPGaps

/-!
# Algebraic PCPP constructions

Book items: Exercises 7.15--7.17 and Exercise 7.18(a)--(b).

The constructions stay in the finite oracle model of Chapter 7.  Binary vectors, sign truth
tables, and flattened binary matrices are connected only by the explicit equivalences displayed
below.  The machine-time and three-query reduction boundary in Theorem 7.19 is separate from
these finite semantic statements.
-/

open Finset Set
open scoped BigOperators BooleanCube Matrix

set_option autoImplicit false

@[expose] public section

namespace FABL

variable {n m d r : ℕ}

/-! ## Exercise 7.15: characters annihilating a subspace -/

/-- A finite binary decomposition exposing a subspace as the first factor. -/
structure BinarySubspaceSplit {n : ℕ} (H : Submodule 𝔽₂ (F₂Cube n)) where
  /-- The finite enumeration used by the uniform subspace sampler. -/
  subspaceFintype : Fintype H
  /-- Dimension of the complementary factor. -/
  dimension : ℕ
  /-- Linear coordinates in which `H` is the first factor. -/
  equiv : (H × F₂Cube dimension) ≃ₗ[𝔽₂] F₂Cube n
  /-- The first-factor inclusion is the original subspace inclusion. -/
  equiv_left : ∀ h : H, equiv (h, 0) = h

/-- Every binary subspace admits a finite complementary-coordinate split. -/
noncomputable def binarySubspaceSplit {n : ℕ}
    (H : Submodule 𝔽₂ (F₂Cube n)) : BinarySubspaceSplit H := by
  classical
  let K : Submodule 𝔽₂ (F₂Cube n) := Classical.choose H.exists_isCompl
  have hK : IsCompl H K := Classical.choose_spec H.exists_isCompl
  let b := Module.finBasis 𝔽₂ K
  let coord : K ≃ₗ[𝔽₂] F₂Cube (Module.finrank 𝔽₂ K) :=
    b.repr ≪≫ₗ Finsupp.linearEquivFunOnFinite 𝔽₂ 𝔽₂ (Fin (Module.finrank 𝔽₂ K))
  refine
    { subspaceFintype := Fintype.ofFinite H
      dimension := Module.finrank 𝔽₂ K
      equiv :=
        (LinearEquiv.prodCongr (LinearEquiv.refl 𝔽₂ H) coord.symm) ≪≫ₗ
          H.prodEquivOfIsCompl K hK
      equiv_left := ?_ }
  intro h
  simp [coord, Submodule.coe_prodEquivOfIsCompl']

/-- The point with `H`-coordinate `h` and complementary coordinate `x`. -/
def BinarySubspaceSplit.point {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)}
    (split : BinarySubspaceSplit H) (h : H) (x : F₂Cube split.dimension) :
    F₂Cube n :=
  split.equiv (h, x)

/-- A character of the complementary factor, pulled back to the original cube. -/
def BinarySubspaceSplit.character {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)}
    (split : BinarySubspaceSplit H) (γ : F₂Cube split.dimension) :
    F₂Cube n → Sign :=
  fun z ↦ signEncode (f₂DotProduct γ (split.equiv.symm z).2)

/-- The positive-character family described by a subspace split. -/
def IsSplitCharacter {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)}
    (split : BinarySubspaceSplit H) (f : F₂Cube n → Sign) : Prop :=
  ∃ γ : F₂Cube split.dimension, f = split.character γ

/-- The complementary-coordinate frequency as an ambient linear functional. -/
noncomputable def BinarySubspaceSplit.frequencyFunctional {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (γ : F₂Cube split.dimension) : F₂Cube n →ₗ[𝔽₂] 𝔽₂ :=
  (dotProductEquiv 𝔽₂ _ γ) ∘ₗ
    LinearMap.snd 𝔽₂ H (F₂Cube split.dimension) ∘ₗ
      split.equiv.symm.toLinearMap

/-- The ambient frequency represented by complementary coordinates. -/
noncomputable def BinarySubspaceSplit.liftFrequency {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (γ : F₂Cube split.dimension) : F₂Cube n :=
  (dotProductEquiv 𝔽₂ (Fin n)).symm (split.frequencyFunctional γ)

/-- Pulling back a complementary character is the ambient Walsh character at its lifted
frequency. -/
theorem BinarySubspaceSplit.character_eq_liftFrequency {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (γ : F₂Cube split.dimension) :
    split.character γ =
      fun z ↦ signEncode (f₂DotProduct (split.liftFrequency γ) z) := by
  funext z
  simp only [BinarySubspaceSplit.character, BinarySubspaceSplit.liftFrequency,
    f₂DotProduct]
  change signEncode (f₂DotProduct γ (split.equiv.symm z).2) =
    signEncode (((dotProductEquiv 𝔽₂ (Fin n))
      ((dotProductEquiv 𝔽₂ (Fin n)).symm (split.frequencyFunctional γ))) z)
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Every lifted complementary frequency annihilates the designated subspace. -/
theorem BinarySubspaceSplit.liftFrequency_mem_perpendicularSubspace {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (γ : F₂Cube split.dimension) :
    split.liftFrequency γ ∈ perpendicularSubspace H := by
  rw [mem_perpendicularSubspace_iff]
  intro x hx
  let h : H := ⟨x, hx⟩
  have hequiv : split.equiv.symm x = (h, 0) := by
    apply split.equiv.injective
    rw [split.equiv.apply_symm_apply]
    exact (split.equiv_left h).symm
  rw [f₂DotProduct]
  change ((dotProductEquiv 𝔽₂ (Fin n)) (split.liftFrequency γ)) x = 0
  rw [BinarySubspaceSplit.liftFrequency, LinearEquiv.apply_symm_apply]
  simp [BinarySubspaceSplit.frequencyFunctional, hequiv]

/-- Restriction of an ambient frequency to the complementary-coordinate factor. -/
noncomputable def BinarySubspaceSplit.restrictionFunctional {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (η : F₂Cube n) : F₂Cube split.dimension →ₗ[𝔽₂] 𝔽₂ :=
  (dotProductEquiv 𝔽₂ (Fin n) η) ∘ₗ split.equiv.toLinearMap ∘ₗ
    LinearMap.inr 𝔽₂ H (F₂Cube split.dimension)

/-- Complementary coordinates of the restriction of an ambient frequency. -/
noncomputable def BinarySubspaceSplit.restrictFrequency {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (η : F₂Cube n) : F₂Cube split.dimension :=
  (dotProductEquiv 𝔽₂ (Fin split.dimension)).symm
    (split.restrictionFunctional η)

/-- Restricting a frequency preserves its pairing with the complementary factor. -/
theorem BinarySubspaceSplit.dotProduct_restrictFrequency {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (η : F₂Cube n) (a : F₂Cube split.dimension) :
    f₂DotProduct (split.restrictFrequency η) a =
      f₂DotProduct η (split.equiv (0, a)) := by
  rw [f₂DotProduct]
  change ((dotProductEquiv 𝔽₂ (Fin split.dimension))
    (split.restrictFrequency η)) a = _
  rw [BinarySubspaceSplit.restrictFrequency, LinearEquiv.apply_symm_apply]
  rfl

/-- An ambient frequency annihilating `H` is recovered by its complementary restriction. -/
theorem BinarySubspaceSplit.character_restrictFrequency {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (η : F₂Cube n) (hη : η ∈ perpendicularSubspace H) :
    split.character (split.restrictFrequency η) =
      fun z ↦ signEncode (f₂DotProduct η z) := by
  funext z
  let p := split.equiv.symm z
  have hz : z = split.equiv (p.1, 0) + split.equiv (0, p.2) := by
    calc
      z = split.equiv p := (split.equiv.apply_symm_apply z).symm
      _ = split.equiv ((p.1, 0) + (0, p.2)) := by simp
      _ = _ := split.equiv.map_add _ _
  have hzero : f₂DotProduct η (split.equiv (p.1, 0)) = 0 := by
    rw [split.equiv_left]
    exact (mem_perpendicularSubspace_iff H η).1 hη p.1 p.1.2
  simp only [BinarySubspaceSplit.character]
  rw [show (split.equiv.symm z).2 = p.2 by rfl,
    split.dotProduct_restrictFrequency, hz]
  apply congrArg signEncode
  simp only [f₂DotProduct, dotProduct_add]
  simpa [f₂DotProduct] using hzero

/-- The book-facing family of positive Walsh characters indexed by `Hᵖ`. -/
def IsPerpendicularCharacter {n : ℕ}
    (H : Submodule 𝔽₂ (F₂Cube n)) (f : F₂Cube n → Sign) : Prop :=
  ∃ η ∈ perpendicularSubspace H,
    f = fun z ↦ signEncode (f₂DotProduct η z)

/-- Complementary-coordinate characters are exactly the characters indexed by `Hᵖ`. -/
theorem isSplitCharacter_iff_isPerpendicularCharacter {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) :
    IsSplitCharacter split f ↔ IsPerpendicularCharacter H f := by
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨split.liftFrequency γ,
      split.liftFrequency_mem_perpendicularSubspace γ,
      split.character_eq_liftFrequency γ⟩
  · rintro ⟨η, hη, rfl⟩
    exact ⟨split.restrictFrequency η,
      (split.character_restrictFrequency η hη).symm⟩

/-- The three queried signs satisfy their multiplicative linearity equation. -/
def splitCharacterTranscriptAccept (values : Fin 3 → Option Sign) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide (a * b = c)
  | _, _, _ => false

/-- Product coordinates for the split-character tester's seed. -/
abbrev SplitCharacterSeed
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H) :=
  (F₂Cube split.dimension × F₂Cube split.dimension) × H

/-- The zero seed witnesses nonemptiness of the split-character sampler. -/
instance SplitCharacterSeed.instNonempty
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H) :
    Nonempty (SplitCharacterSeed split) :=
  ⟨((0, 0), 0)⟩

/-- The product enumeration used for the split-character tester's uniform seed. -/
noncomputable instance SplitCharacterSeed.instFintype
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H) :
    Fintype (SplitCharacterSeed split) := by
  letI : Fintype H := split.subspaceFintype
  exact inferInstance

/-- The split-character tester queries `f(h+x)`, `f(y)`, and `f(x+y)`, where `h` is
uniform in the designated subspace and `x,y` use fixed complementary coordinates. -/
@[reducible] noncomputable def splitCharacterFunctionTester
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H) :
    NonadaptiveFunctionTester (F₂Cube n) Sign 3 where
  Seed := SplitCharacterSeed split
  seedFintype := inferInstance
  distribution := uniformPMF (SplitCharacterSeed split)
  queries seed :=
    ![some (split.point seed.2 seed.1.1), some (split.point 0 seed.1.2),
      some (split.point 0 (seed.1.1 + seed.1.2))]
  accept _ := splitCharacterTranscriptAccept

/-- Every member of the split-character family passes the three-query equation. -/
theorem splitCharacterFunctionTester_complete
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) (hf : IsSplitCharacter split f) :
    (splitCharacterFunctionTester split).acceptanceProbability f = 1 := by
  classical
  obtain ⟨γ, rfl⟩ := hf
  let T := splitCharacterFunctionTester split
  letI : Fintype T.Seed := T.seedFintype
  change T.acceptanceProbability (split.character γ) = 1
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  calc
    pmfExpectation T.distribution
        (fun seed ↦ if T.accept seed (T.transcript (split.character γ) seed) = true
          then (1 : ℝ) else 0) =
        pmfExpectation T.distribution (fun _ ↦ (1 : ℝ)) := by
      congr 1
      funext seed
      simp only [T, splitCharacterFunctionTester, splitCharacterTranscriptAccept,
        NonadaptiveFunctionTester.transcript_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Option.map_some, decide_eq_true_eq]
      simp only [BinarySubspaceSplit.character, BinarySubspaceSplit.point]
      have hfirst :
          split.equiv.symm (split.equiv (seed.2, seed.1.1)) = (seed.2, seed.1.1) :=
        split.equiv.symm_apply_apply _
      have hsecond :
          split.equiv.symm (split.equiv (0, seed.1.2)) = (0, seed.1.2) :=
        split.equiv.symm_apply_apply _
      have hthird :
          split.equiv.symm (split.equiv (0, seed.1.1 + seed.1.2)) =
            (0, seed.1.1 + seed.1.2) := split.equiv.symm_apply_apply _
      simp only [hfirst, hsecond, hthird]
      rw [← signEncode_add]
      simp [f₂DotProduct, dotProduct_add]
    _ = 1 := pmfExpectation_const_one T.distribution

/-- The real indicator of the split-character equation. -/
theorem splitCharacter_indicator_eq (a b c : Sign) :
    (if a * b = c then (1 : ℝ) else 0) =
      (1 + signValue a * signValue b * signValue c) / 2 := by
  rcases Int.units_eq_one_or a with ha | ha <;>
    rcases Int.units_eq_one_or b with hb | hb <;>
      rcases Int.units_eq_one_or c with hc | hc <;>
        norm_num [ha, hb, hc, signValue]

/-- Triple correlation measured by the split-character tester. -/
noncomputable def splitCharacterCorrelation
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) : ℝ := by
  letI : Fintype H := split.subspaceFintype
  exact
    𝔼 a : F₂Cube split.dimension,
      𝔼 b : F₂Cube split.dimension,
        𝔼 h : H,
          signValue (f (split.point h a)) *
            signValue (f (split.point 0 b)) *
              signValue (f (split.point 0 (a + b)))

/-- Uniform expectation commutes with the affine map `x ↦ (1 + x) / 2`. -/
theorem expect_one_add_div_two
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (g : Ω → ℝ) :
    (𝔼 x : Ω, (1 + g x) / 2) = (1 + 𝔼 x : Ω, g x) / 2 := by
  rw [← Finset.expect_div, Finset.expect_add_distrib, Fintype.expect_const]

/-- Acceptance is one half plus one half of the measured triple correlation. -/
theorem splitCharacterFunctionTester_acceptanceProbability
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) :
    (splitCharacterFunctionTester split).acceptanceProbability f =
      (1 + splitCharacterCorrelation split f) / 2 := by
  classical
  letI : Fintype H := split.subspaceFintype
  let T := splitCharacterFunctionTester split
  letI : Fintype T.Seed := T.seedFintype
  change T.acceptanceProbability f = _
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (uniformPMF T.Seed) _ = _
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [T, splitCharacterFunctionTester, splitCharacterTranscriptAccept,
    NonadaptiveFunctionTester.transcript_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Option.map_some, decide_eq_true_eq]
  let indicator : SplitCharacterSeed split → ℝ := fun seed ↦
    if f (split.point seed.2 seed.1.1) * f (split.point 0 seed.1.2) =
      f (split.point 0 (seed.1.1 + seed.1.2)) then 1 else 0
  change
    (𝔼 seed : SplitCharacterSeed split, indicator seed) = _
  simp only [indicator]
  change
    (𝔼 seed : (F₂Cube split.dimension × F₂Cube split.dimension) × H,
      if f (split.point seed.2 seed.1.1) * f (split.point 0 seed.1.2) =
        f (split.point 0 (seed.1.1 + seed.1.2)) then (1 : ℝ) else 0) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [splitCharacter_indicator_eq]
  unfold splitCharacterCorrelation
  let q : F₂Cube split.dimension → F₂Cube split.dimension → H → ℝ :=
    fun a b h ↦
      signValue (f (split.point h a)) * signValue (f (split.point 0 b)) *
        signValue (f (split.point 0 (a + b)))
  change
    (𝔼 a : F₂Cube split.dimension,
      𝔼 b : F₂Cube split.dimension, 𝔼 h : H, (1 + q a b h) / 2) =
      (1 + 𝔼 a : F₂Cube split.dimension,
        𝔼 b : F₂Cube split.dimension, 𝔼 h : H, q a b h) / 2
  simp_rw [expect_one_add_div_two]

/-- A coset-average/convolution correlation is bounded by one Fourier coefficient. -/
theorem exists_vectorFourierCoeff_ge_expect_mul_signConvolution
    {d : ℕ} (u : F₂Cube d → ℝ) (v : F₂Cube d → Sign) :
    ∃ γ : F₂Cube d,
      (𝔼 x, u x * convolution (fun y ↦ signValue (v y))
        (fun y ↦ signValue (v y)) x) ≤ vectorFourierCoeff u γ := by
  classical
  obtain ⟨γ, hγ⟩ := Finite.exists_max (vectorFourierCoeff u)
  refine ⟨γ, ?_⟩
  calc
    (𝔼 x, u x * convolution (fun y ↦ signValue (v y))
        (fun y ↦ signValue (v y)) x) =
        ∑ δ, vectorFourierCoeff u δ *
          vectorFourierCoeff (convolution (fun y ↦ signValue (v y))
            (fun y ↦ signValue (v y))) δ :=
      vector_plancherel u _
    _ = ∑ δ, vectorFourierCoeff u δ *
          (vectorFourierCoeff (fun y ↦ signValue (v y)) δ ^ 2) := by
      apply Finset.sum_congr rfl
      intro δ _
      rw [vectorFourierCoeff_convolution, pow_two]
    _ ≤ ∑ δ, vectorFourierCoeff u γ *
          vectorFourierCoeff (fun y ↦ signValue (v y)) δ ^ 2 := by
      apply Finset.sum_le_sum
      intro δ _
      exact mul_le_mul_of_nonneg_right (hγ δ) (sq_nonneg _)
    _ = vectorFourierCoeff u γ *
          ∑ δ, vectorFourierCoeff (fun y ↦ signValue (v y)) δ ^ 2 := by
      rw [Finset.mul_sum]
    _ = vectorFourierCoeff u γ := by
      rw [sum_sq_vectorFourierCoeff_signValue_eq_one, mul_one]

/-- Average of the tested sign over one `H`-coset. -/
noncomputable def BinarySubspaceSplit.cosetAverage {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) (a : F₂Cube split.dimension) : ℝ := by
  letI : Fintype H := split.subspaceFintype
  exact 𝔼 h : H, signValue (f (split.point h a))

/-- Restriction of the tested sign to the fixed complementary section. -/
def BinarySubspaceSplit.sectionSign {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) (a : F₂Cube split.dimension) : Sign :=
  f (split.point 0 a)

/-- The tester correlation is the coset average paired with a normalized self-convolution. -/
theorem splitCharacterCorrelation_eq_expect_mul_convolution {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) :
    splitCharacterCorrelation split f =
      𝔼 a : F₂Cube split.dimension,
        split.cosetAverage f a *
          convolution (fun b ↦ signValue (split.sectionSign f b))
            (fun b ↦ signValue (split.sectionSign f b)) a := by
  classical
  letI : Fintype H := split.subspaceFintype
  unfold splitCharacterCorrelation
  calc
    (𝔼 a : F₂Cube split.dimension,
        𝔼 b : F₂Cube split.dimension,
          𝔼 h : H,
            signValue (f (split.point h a)) *
              signValue (f (split.point 0 b)) *
                signValue (f (split.point 0 (a + b)))) =
        𝔼 a : F₂Cube split.dimension,
          𝔼 b : F₂Cube split.dimension,
            split.cosetAverage f a *
              signValue (split.sectionSign f b) *
                signValue (split.sectionSign f (a + b)) := by
      apply Finset.expect_congr rfl
      intro a _
      apply Finset.expect_congr rfl
      intro b _
      change
        (𝔼 h : H, signValue (f (split.point h a)) *
          signValue (f (split.point 0 b)) * signValue (f (split.point 0 (a + b)))) =
        (𝔼 h : H, signValue (f (split.point h a))) *
          signValue (f (split.point 0 b)) * signValue (f (split.point 0 (a + b)))
      rw [Finset.expect_mul, Finset.expect_mul]
    _ = 𝔼 a : F₂Cube split.dimension,
        split.cosetAverage f a *
          convolution (fun b ↦ signValue (split.sectionSign f b))
            (fun b ↦ signValue (split.sectionSign f b)) a := by
      apply Finset.expect_congr rfl
      intro a _
      rw [convolution_apply_add, Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro b _
      ring

/-- The Fourier coefficient of a coset average is ambient correlation with the split character. -/
theorem BinarySubspaceSplit.vectorFourierCoeff_cosetAverage {n : ℕ}
    {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H)
    (f : F₂Cube n → Sign) (γ : F₂Cube split.dimension) :
    vectorFourierCoeff (split.cosetAverage f) γ =
      𝔼 z : F₂Cube n,
        signValue (f z) * signValue (split.character γ z) := by
  classical
  letI : Fintype H := split.subspaceFintype
  rw [vectorFourierCoeff_eq_expect]
  symm
  calc
    (𝔼 z : F₂Cube n,
        signValue (f z) * signValue (split.character γ z)) =
        𝔼 p : H × F₂Cube split.dimension,
          signValue (f (split.equiv p)) *
            signValue (split.character γ (split.equiv p)) := by
      symm
      apply Fintype.expect_equiv split.equiv.toEquiv
      intro p
      rfl
    _ = 𝔼 h : H, 𝔼 x : F₂Cube split.dimension,
        signValue (f (split.point h x)) * vectorWalshCharacter γ x := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro h _
      apply Finset.expect_congr rfl
      intro x _
      simp [BinarySubspaceSplit.point, BinarySubspaceSplit.character,
        vectorWalshCharacter_apply, signValue_signEncode_eq_binarySign]
    _ = 𝔼 x : F₂Cube split.dimension, 𝔼 h : H,
        signValue (f (split.point h x)) * vectorWalshCharacter γ x := by
      rw [Finset.expect_comm]
    _ = 𝔼 x : F₂Cube split.dimension,
        split.cosetAverage f x * vectorWalshCharacter γ x := by
      apply Finset.expect_congr rfl
      intro x _
      change (𝔼 h : H, signValue (f (split.point h x)) *
          vectorWalshCharacter γ x) =
        (𝔼 h : H, signValue (f (split.point h x))) *
          vectorWalshCharacter γ x
      exact (Finset.expect_mul Finset.univ _ _).symm

/-- Sign correlation is one minus twice relative Hamming distance. -/
theorem expect_signValue_mul_eq_one_sub_two_relativeHammingDist
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → Sign) :
    (𝔼 x : Ω, signValue (f x) * signValue (g x)) =
      1 - 2 * relativeHammingDist f g := by
  rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability]
  calc
    (𝔼 x : Ω, signValue (f x) * signValue (g x)) =
        𝔼 x : Ω,
          (1 - 2 * (if f x ≠ g x then (1 : ℝ) else 0)) := by
      apply Finset.expect_congr rfl
      intro x _
      have h := signEncoded_mul_eq_one_sub_two_indicator_ne
        (binarySignEquiv.symm (f x)) (binarySignEquiv.symm (g x))
      change signValue (binarySignEquiv (binarySignEquiv.symm (f x))) *
          signValue (binarySignEquiv (binarySignEquiv.symm (g x))) = _ at h
      simpa using h
    _ = (𝔼 _x : Ω, (1 : ℝ)) -
        2 * (𝔼 x : Ω, (if f x ≠ g x then (1 : ℝ) else 0)) := by
      rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
    _ = _ := by rw [Fintype.expect_const]

/-- A coset-average coefficient is one minus twice the distance to its split character. -/
theorem BinarySubspaceSplit.vectorFourierCoeff_cosetAverage_eq_one_sub_two_distance
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)}
    (split : BinarySubspaceSplit H) (f : F₂Cube n → Sign)
    (γ : F₂Cube split.dimension) :
    vectorFourierCoeff (split.cosetAverage f) γ =
      1 - 2 * relativeHammingDist f (split.character γ) := by
  rw [split.vectorFourierCoeff_cosetAverage,
    expect_signValue_mul_eq_one_sub_two_relativeHammingDist]

/-- Exercise 7.15(a), in explicit complementary coordinates: the three-query tester has
rejection rate one for the positive characters indexed by `Hᵖ`. -/
theorem splitCharacterFunctionTester_isLocalTester
    {n : ℕ} {H : Submodule 𝔽₂ (F₂Cube n)} (split : BinarySubspaceSplit H) :
    IsLocalTester (splitCharacterFunctionTester split)
      (IsPerpendicularCharacter H) 1 := by
  apply isLocalTester_of_close_of_acceptanceProbability_ge
  · norm_num
  · intro f hf
    exact splitCharacterFunctionTester_complete split f
      ((isSplitCharacter_iff_isPerpendicularCharacter split f).2 hf)
  · intro ε _hε f haccept
    obtain ⟨γ, hγ⟩ :=
      exists_vectorFourierCoeff_ge_expect_mul_signConvolution
        (split.cosetAverage f) (split.sectionSign f)
    have hcorrelation_le :
        splitCharacterCorrelation split f ≤
          vectorFourierCoeff (split.cosetAverage f) γ := by
      rw [splitCharacterCorrelation_eq_expect_mul_convolution]
      exact hγ
    rw [splitCharacterFunctionTester_acceptanceProbability] at haccept
    have hcorrelation : 1 - 2 * ε ≤ splitCharacterCorrelation split f := by
      norm_num at haccept
      linarith
    rw [split.vectorFourierCoeff_cosetAverage_eq_one_sub_two_distance]
      at hcorrelation_le
    refine ⟨split.character γ, ?_, ?_⟩
    · exact (isSplitCharacter_iff_isPerpendicularCharacter split _).1 ⟨γ, rfl⟩
    · unfold IsClose
      linarith

/-- Exercise 7.15(a): the canonical complementary split gives a three-query, rate-one
local tester for `{χ_γ | γ ∈ Hᵖ}`. -/
theorem perpendicularCharacterFunctionTester_isLocalTester
    {n : ℕ} (H : Submodule 𝔽₂ (F₂Cube n)) :
    IsLocalTester
      (splitCharacterFunctionTester (binarySubspaceSplit H))
      (IsPerpendicularCharacter H) 1 :=
  splitCharacterFunctionTester_isLocalTester (binarySubspaceSplit H)

/-- Pointwise multiplication of a sign-valued oracle by a fixed sign phase. -/
def signTwist {Ω : Type*} (phase f : Ω → Sign) : Ω → Sign :=
  fun x ↦ f x * phase x

/-- Twisting twice by the same sign phase is the identity. -/
theorem signTwist_involutive {Ω : Type*} (phase f : Ω → Sign) :
    signTwist phase (signTwist phase f) = f := by
  funext x
  rcases Int.units_eq_one_or (phase x) with h | h <;>
    simp [signTwist, h]

/-- A common sign twist preserves relative Hamming distance. -/
theorem relativeHammingDist_signTwist {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (phase f g : Ω → Sign) :
    relativeHammingDist (signTwist phase f) (signTwist phase g) =
      relativeHammingDist f g := by
  unfold relativeHammingDist
  congr 1
  have hdist := hammingDist_comp (x := f) (y := g)
    (fun x a ↦ a * phase x) (fun _ _ _ h ↦ mul_right_cancel h)
  exact_mod_cast hdist

/-- Transcript transport applying a fixed sign phase at every queried point. -/
def signTwistTranscript
    {Ω : Type*} {r : ℕ} (T : NonadaptiveFunctionTester Ω Sign r)
    (phase : Ω → Sign) (seed : T.Seed) (values : Fin r → Option Sign) :
    Fin r → Option Sign :=
  fun j ↦
    match T.queries seed j, values j with
    | some x, some value => some (value * phase x)
    | _, _ => none

/-- A tester transported along pointwise multiplication by a fixed sign phase. -/
@[reducible] noncomputable def signTwistFunctionTester
    {Ω : Type*} {r : ℕ} (T : NonadaptiveFunctionTester Ω Sign r)
    (phase : Ω → Sign) : NonadaptiveFunctionTester Ω Sign r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries := T.queries
  accept seed values := T.accept seed (signTwistTranscript T phase seed values)

/-- Transporting an actual oracle transcript is the transcript of the twisted oracle. -/
theorem signTwistTranscript_transcript
    {Ω : Type*} {r : ℕ} (T : NonadaptiveFunctionTester Ω Sign r)
    (phase f : Ω → Sign) (seed : T.Seed) :
    signTwistTranscript T phase seed (T.transcript f seed) =
      T.transcript (signTwist phase f) seed := by
  funext j
  simp only [signTwistTranscript,
    NonadaptiveFunctionTester.transcript_apply]
  cases hquery : T.queries seed j <;>
    simp [signTwist]

/-- Twisting the tester and twisting its input oracle have identical acceptance probability. -/
theorem signTwistFunctionTester_acceptanceProbability
    {Ω : Type*} {r : ℕ} (T : NonadaptiveFunctionTester Ω Sign r)
    (phase f : Ω → Sign) :
    (signTwistFunctionTester T phase).acceptanceProbability f =
      T.acceptanceProbability (signTwist phase f) := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  congr 1
  funext seed
  rw [show (signTwistFunctionTester T phase).accept seed
      ((signTwistFunctionTester T phase).transcript f seed) =
      T.accept seed (signTwistTranscript T phase seed (T.transcript f seed)) by rfl,
    signTwistTranscript_transcript]

/-- A local tester may be transported along a fixed pointwise sign twist. -/
theorem isLocalTester_signTwist
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {r : ℕ}
    {T : NonadaptiveFunctionTester Ω Sign r} {P : (Ω → Sign) → Prop}
    {rate : ℝ} (phase : Ω → Sign) (hT : IsLocalTester T P rate) :
    IsLocalTester (signTwistFunctionTester T phase)
      (fun f ↦ P (signTwist phase f)) rate := by
  refine ⟨hT.1, ?_, ?_⟩
  · intro f hf
    rw [signTwistFunctionTester_acceptanceProbability]
    exact hT.2.1 _ hf
  · intro ε hε f hfar
    rw [NonadaptiveFunctionTester.rejectionProbability,
      signTwistFunctionTester_acceptanceProbability,
      ← NonadaptiveFunctionTester.rejectionProbability]
    apply hT.2.2 ε hε (signTwist phase f)
    intro g hg
    have hcandidate : P (signTwist phase (signTwist phase g)) := by
      simpa only [signTwist_involutive] using hg
    have hfarCandidate := hfar (signTwist phase g) hcandidate
    unfold IsFar at hfarCandidate ⊢
    rw [← relativeHammingDist_signTwist phase f (signTwist phase g),
      signTwist_involutive] at hfarCandidate
    exact hfarCandidate

/-- A local tester is unchanged when its property predicate is replaced extensionally. -/
theorem IsLocalTester.congr_property
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β] {r : ℕ}
    {T : NonadaptiveFunctionTester Ω β r} {P Q : (Ω → β) → Prop}
    {rate : ℝ} (hT : IsLocalTester T P rate) (hPQ : ∀ f, P f ↔ Q f) :
    IsLocalTester T Q rate := by
  refine ⟨hT.1, ?_, ?_⟩
  · intro f hf
    exact hT.2.1 f ((hPQ f).2 hf)
  · intro ε hε f hfar
    apply hT.2.2 ε hε f
    intro g hg
    exact hfar g ((hPQ g).1 hg)

/-- The sign-valued Walsh character at a binary frequency. -/
def f₂SignCharacter {n : ℕ} (γ : F₂Cube n) : F₂Cube n → Sign :=
  fun z ↦ signEncode (f₂DotProduct γ z)

/-- Twisting a Walsh character by another adds their frequencies. -/
theorem signTwist_f₂SignCharacter {n : ℕ} (a γ : F₂Cube n) :
    signTwist (f₂SignCharacter a) (f₂SignCharacter γ) =
      f₂SignCharacter (γ + a) := by
  funext z
  change signEncode (f₂DotProduct γ z) * signEncode (f₂DotProduct a z) =
    signEncode (f₂DotProduct (γ + a) z)
  rw [← signEncode_add]
  congr 1
  simp [f₂DotProduct, add_dotProduct]

/-- The positive Walsh characters whose frequencies lie in the affine space `V + a`. -/
def IsAffineFrequencyCharacter {n : ℕ}
    (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n)
    (f : F₂Cube n → Sign) : Prop :=
  ∃ γ ∈ binaryAffineSubspace V a, f = f₂SignCharacter γ

/-- Twisting by the affine offset identifies an affine character family with the character
family indexed by the direction subspace. -/
theorem isAffineFrequencyCharacter_iff_twist_isPerpendicularCharacter
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n)
    (f : F₂Cube n → Sign) :
    IsAffineFrequencyCharacter V a f ↔
      IsPerpendicularCharacter (perpendicularSubspace V)
        (signTwist (f₂SignCharacter a) f) := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hdirection : γ + a ∈ V :=
      (mem_binaryAffineSubspace_iff_add_mem V a γ).1 hγ
    refine ⟨γ + a, ?_, signTwist_f₂SignCharacter a γ⟩
    rw [perpendicularSubspace_perpendicularSubspace]
    exact hdirection
  · rintro ⟨δ, hδ, htwist⟩
    have hdirection : δ ∈ V := by
      rwa [perpendicularSubspace_perpendicularSubspace] at hδ
    refine ⟨δ + a, ?_, ?_⟩
    · rw [mem_binaryAffineSubspace_iff_add_mem]
      simpa [add_assoc, ZModModule.add_self] using hdirection
    · change signTwist (f₂SignCharacter a) f = f₂SignCharacter δ at htwist
      have h := congrArg (signTwist (f₂SignCharacter a)) htwist
      rw [signTwist_involutive, signTwist_f₂SignCharacter] at h
      exact h

/-- Exercise 7.15(b)'s three-query tester for an affine frequency space. -/
@[reducible] noncomputable def affineCharacterFunctionTester
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) :
    NonadaptiveFunctionTester (F₂Cube n) Sign 3 :=
  signTwistFunctionTester
    (splitCharacterFunctionTester (binarySubspaceSplit (perpendicularSubspace V)))
    (f₂SignCharacter a)

/-- Exercise 7.15(b): every affine family of positive Walsh characters has a three-query
local tester with rejection rate one. -/
theorem affineCharacterFunctionTester_isLocalTester
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) :
    IsLocalTester (affineCharacterFunctionTester V a)
      (IsAffineFrequencyCharacter V a) 1 := by
  have hlinear := perpendicularCharacterFunctionTester_isLocalTester
    (perpendicularSubspace V)
  have htwist := isLocalTester_signTwist (f₂SignCharacter a) hlinear
  apply htwist.congr_property
  intro f
  exact (isAffineFrequencyCharacter_iff_twist_isPerpendicularCharacter V a f).symm

/-! ## Exercise 7.16: affine-subspace PCPPs -/

/-- Coordinatewise Boolean/`𝔽₂` bridge used by the affine-subspace PCPP input. -/
def pcppBoolCubeEquiv (n : ℕ) : (Fin n → Bool) ≃ F₂Cube n :=
  Equiv.piCongrRight fun _ ↦ pcppBoolF₂Equiv

/-- The exact `2^n`-point enumeration of the additive binary cube. -/
noncomputable def f₂CubeIndexEquiv (n : ℕ) : F₂Cube n ≃ Fin (2 ^ n) :=
  (binaryCubeSignEquiv n).trans (signCubeIndexEquiv n)

/-- Interpret a length-`2^n` Boolean proof as a sign function on the additive cube. -/
noncomputable def f₂CubeProofFunction {n : ℕ}
    (proof : Fin (2 ^ n) → Bool) : F₂Cube n → Sign :=
  fun x ↦ pcppBoolSignEquiv (proof (f₂CubeIndexEquiv n x))

/-- Encode a sign function on the additive cube as its Boolean truth table. -/
noncomputable def encodeF₂CubeFunctionProof {n : ℕ}
    (f : F₂Cube n → Sign) : Fin (2 ^ n) → Bool :=
  fun i ↦ pcppBoolSignEquiv.symm (f ((f₂CubeIndexEquiv n).symm i))

/-- Decoding an encoded additive-cube truth table recovers the function. -/
@[simp] theorem f₂CubeProofFunction_encodeF₂CubeFunctionProof {n : ℕ}
    (f : F₂Cube n → Sign) :
    f₂CubeProofFunction (encodeF₂CubeFunctionProof f) = f := by
  funext x
  simp [f₂CubeProofFunction, encodeF₂CubeFunctionProof]

/-- Transport an additive-cube sign tester to the Boolean proof region of a PCPP word. -/
noncomputable def f₂TruthTableLiftTester
    (T : NonadaptiveFunctionTester (F₂Cube d) Sign r) (n : ℕ) :
    NonadaptiveFunctionTester (Sum (Fin n) (Fin (2 ^ d))) Bool r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries seed j := (T.queries seed j).map fun x ↦ Sum.inr (f₂CubeIndexEquiv d x)
  accept seed values := T.accept seed (fun j ↦ (values j).map pcppBoolSignEquiv)

/-- The additive-cube proof lift preserves acceptance probability exactly. -/
theorem f₂TruthTableLiftTester_acceptanceProbability
    (T : NonadaptiveFunctionTester (F₂Cube d) Sign r) (n : ℕ)
    (w : Fin n → Bool) (proof : Fin (2 ^ d) → Bool) :
    (f₂TruthTableLiftTester T n).acceptanceProbability (inputProofWord w proof) =
      T.acceptanceProbability (f₂CubeProofFunction proof) := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  congr 1
  funext seed
  congr 1
  apply congrArg (fun transcript ↦ T.accept seed transcript = true)
  funext j
  rw [NonadaptiveFunctionTester.transcript_apply,
    NonadaptiveFunctionTester.transcript_apply]
  cases hquery : T.queries seed j <;>
    simp [f₂TruthTableLiftTester, hquery, inputProofWord, f₂CubeProofFunction]

/-- The standard basis point used to read one input coordinate from a character truth table. -/
def f₂StandardBasis {n : ℕ} (i : Fin n) : F₂Cube n :=
  Pi.single i 1

/-- A Walsh character evaluated at `eᵢ` is the sign encoding of its `i`th frequency bit. -/
theorem f₂SignCharacter_standardBasis {n : ℕ} (γ : F₂Cube n) (i : Fin n) :
    f₂SignCharacter γ (f₂StandardBasis i) = signEncode (γ i) := by
  simp [f₂SignCharacter, f₂StandardBasis, f₂DotProduct, dotProduct,
    Pi.single_apply]

/-- Transcript predicate comparing an input bit with a two-query local correction. -/
def affineConsistencyTranscriptAccept (values : Fin 3 → Option Bool) : Bool :=
  match values 0, values 1, values 2 with
  | some inputBit, some left, some right =>
      decide (pcppBoolSignEquiv left * pcppBoolSignEquiv right =
        pcppBoolSignEquiv inputBit)
  | _, _, _ => false

/-- Three-query consistency between a Boolean input and an alleged character truth table. -/
@[reducible] noncomputable def affineConsistencyFunctionTester
    (n : ℕ) [NeZero n] :
    NonadaptiveFunctionTester (Sum (Fin n) (Fin (2 ^ n))) Bool 3 where
  Seed := Fin n × F₂Cube n
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n × F₂Cube n)
  queries seed :=
    let i := seed.1
    let y := seed.2
    ![some (Sum.inl i), some (Sum.inr (f₂CubeIndexEquiv n y)),
      some (Sum.inr (f₂CubeIndexEquiv n (f₂StandardBasis i + y)))]
  accept _ := affineConsistencyTranscriptAccept

/-- Probability that local correction of an alleged proof returns one requested input bit. -/
noncomputable def affineCoordinateCorrectionProbability
    (f : F₂Cube n → Sign) (i : Fin n) (bit : Bool) : ℝ :=
  uniformProbability fun y : F₂Cube n ↦
    localCorrection f (f₂StandardBasis i) y = pcppBoolSignEquiv bit

/-- Acceptance of the affine consistency component is the average local-correction success. -/
theorem affineConsistencyFunctionTester_acceptanceProbability [NeZero n]
    (w : Fin n → Bool) (proof : Fin (2 ^ n) → Bool) :
    (affineConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) =
      𝔼 i : Fin n,
        affineCoordinateCorrectionProbability (f₂CubeProofFunction proof) i (w i) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (affineConsistencyFunctionTester n).distribution =
    uniformPMF (affineConsistencyFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [affineConsistencyFunctionTester, affineConsistencyTranscriptAccept,
    NonadaptiveFunctionTester.transcript_apply, Fin.isValue, Matrix.cons_val_zero,
    Option.map_some, Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq,
    inputProofWord]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro i _
  rw [affineCoordinateCorrectionProbability, uniformProbability]
  rfl

/-- The vector-indexed and subset-indexed sign characters agree. -/
theorem f₂SignCharacter_eq_binaryParitySign {n : ℕ} (γ : F₂Cube n) :
    f₂SignCharacter γ = binaryParitySign (f₂Support γ) := by
  funext x
  simp only [f₂SignCharacter, binaryParitySign,
    f₂DotProduct_eq_coordinateSum_f₂Support]

/-- A Walsh character is locally corrected exactly at every requested point. -/
theorem localCorrection_f₂SignCharacter {n : ℕ}
    (γ x y : F₂Cube n) :
    localCorrection (f₂SignCharacter γ) x y = f₂SignCharacter γ x := by
  have hadd : f₂SignCharacter γ (x + y) =
      f₂SignCharacter γ x * f₂SignCharacter γ y := by
    simp [f₂SignCharacter, f₂DotProduct, dotProduct_add, signEncode_add]
  rw [localCorrection, hadd]
  calc
    f₂SignCharacter γ y *
        (f₂SignCharacter γ x * f₂SignCharacter γ y) =
        f₂SignCharacter γ x *
          (f₂SignCharacter γ y * f₂SignCharacter γ y) := by ac_rfl
    _ = f₂SignCharacter γ x := by rw [Int.units_mul_self, mul_one]

/-- Coordinatewise evaluation of the Boolean/`𝔽₂` bridge. -/
@[simp] theorem pcppBoolCubeEquiv_apply (w : Fin n → Bool) (i : Fin n) :
    pcppBoolCubeEquiv n w i = pcppBoolF₂Equiv (w i) := rfl

/-- The Boolean conjunction/field-multiplication bridge used by local product checks. -/
@[simp] theorem pcppBoolF₂Equiv_and (a b : Bool) :
    pcppBoolF₂Equiv (a && b) = pcppBoolF₂Equiv a * pcppBoolF₂Equiv b := by
  cases a <;> cases b <;> norm_num

/-- The inverse Boolean/field bridge sends zero to `false`. -/
@[simp] theorem pcppBoolF₂Equiv_symm_zero : pcppBoolF₂Equiv.symm 0 = false := by
  apply pcppBoolF₂Equiv.injective
  simp

/-- The inverse Boolean/field bridge sends one to `true`. -/
@[simp] theorem pcppBoolF₂Equiv_symm_one : pcppBoolF₂Equiv.symm 1 = true := by
  apply pcppBoolF₂Equiv.injective
  simp

/-- The Boolean proof alphabet and the binary sign encoding commute. -/
theorem pcppBoolSignEquiv_eq_signEncode (b : Bool) :
    pcppBoolSignEquiv b = signEncode (pcppBoolF₂Equiv b) := rfl

/-- Proposition 1.31 specialized to reading one Boolean coordinate of a nearby character. -/
theorem affineCoordinateCorrectionProbability_ge
    (f : F₂Cube n → Sign) (w₀ : Fin n → Bool) (i : Fin n) (δ : ℝ)
    (hclose : relativeHammingDist f
      (f₂SignCharacter (pcppBoolCubeEquiv n w₀)) ≤ δ) :
    1 - 2 * δ ≤ affineCoordinateCorrectionProbability f i (w₀ i) := by
  have hresult := localCorrection_successProbability f
    (f₂Support (pcppBoolCubeEquiv n w₀)) δ
    (by simpa [IsClose, f₂SignCharacter_eq_binaryParitySign] using hclose)
    (f₂StandardBasis i)
  have hvalue :
      binaryParitySign (f₂Support (pcppBoolCubeEquiv n w₀)) (f₂StandardBasis i) =
        signEncode (pcppBoolF₂Equiv (w₀ i)) := by
    rw [← f₂SignCharacter_eq_binaryParitySign,
      f₂SignCharacter_standardBasis, pcppBoolCubeEquiv_apply]
  rw [affineCoordinateCorrectionProbability]
  rw [hvalue] at hresult
  simpa [pcppBoolSignEquiv_eq_signEncode] using hresult

/-- The Boolean strings whose binary encodings lie in the affine subspace `V + a`. -/
def IsBoolAffineSubspace {n : ℕ}
    (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n)
    (w : Fin n → Bool) : Prop :=
  pcppBoolCubeEquiv n w ∈ binaryAffineSubspace V a

/-- Proof component applying Exercise 7.15(b) to the alleged character truth table. -/
noncomputable def affineSubspaceProofFunctionTester
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) :
    NonadaptiveFunctionTester (Sum (Fin n) (Fin (2 ^ n))) Bool 3 :=
  f₂TruthTableLiftTester (affineCharacterFunctionTester V a) n

/-- Exercise 7.16's verifier mixes affine-character testing and input/proof consistency. -/
noncomputable def affineSubspacePCPPSystem
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n] :
    PCPPSystem Bool n (2 ^ n) 3 where
  verifier := uniformMixtureFunctionTester two_pos
    ![affineSubspaceProofFunctionTester V a,
      affineConsistencyFunctionTester n]

/-- The affine-subspace verifier acceptance is the arithmetic mean of its two components. -/
theorem affineSubspacePCPPSystem_acceptanceProbability
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n]
    (w : Fin n → Bool) (proof : Fin (2 ^ n) → Bool) :
    (affineSubspacePCPPSystem V a).acceptanceProbability w proof =
      ((affineSubspaceProofFunctionTester V a).acceptanceProbability
          (inputProofWord w proof) +
        (affineConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof)) / 2 := by
  rw [PCPPSystem.acceptanceProbability, affineSubspacePCPPSystem,
    uniformMixtureFunctionTester_acceptanceProbability,
    Fintype.expect_eq_sum_div_card]
  norm_num

/-- The truth table of the input's Walsh character is a perfect proof for an affine member. -/
theorem affineSubspacePCPPSystem_complete
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n]
    (w : Fin n → Bool) (hw : IsBoolAffineSubspace V a w) :
    (affineSubspacePCPPSystem V a).acceptanceProbability w
        (encodeF₂CubeFunctionProof (f₂SignCharacter (pcppBoolCubeEquiv n w))) = 1 := by
  rw [affineSubspacePCPPSystem_acceptanceProbability]
  have hproof :
      (affineSubspaceProofFunctionTester V a).acceptanceProbability
          (inputProofWord w
            (encodeF₂CubeFunctionProof (f₂SignCharacter (pcppBoolCubeEquiv n w)))) = 1 := by
    rw [affineSubspaceProofFunctionTester,
      f₂TruthTableLiftTester_acceptanceProbability,
      f₂CubeProofFunction_encodeF₂CubeFunctionProof]
    exact (affineCharacterFunctionTester_isLocalTester V a).2.1 _
      ⟨pcppBoolCubeEquiv n w, hw, rfl⟩
  have hconsistency :
      (affineConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w
            (encodeF₂CubeFunctionProof (f₂SignCharacter (pcppBoolCubeEquiv n w)))) = 1 := by
    rw [affineConsistencyFunctionTester_acceptanceProbability,
      f₂CubeProofFunction_encodeF₂CubeFunctionProof]
    calc
      (𝔼 i : Fin n,
          affineCoordinateCorrectionProbability
            (f₂SignCharacter (pcppBoolCubeEquiv n w)) i (w i)) =
          𝔼 _i : Fin n, (1 : ℝ) := by
        apply Finset.expect_congr rfl
        intro i _
        rw [affineCoordinateCorrectionProbability, uniformProbability]
        calc
          (𝔼 y : F₂Cube n,
              if localCorrection (f₂SignCharacter (pcppBoolCubeEquiv n w))
                (f₂StandardBasis i) y = pcppBoolSignEquiv (w i)
              then (1 : ℝ) else 0) =
              𝔼 _y : F₂Cube n, (1 : ℝ) := by
            apply Finset.expect_congr rfl
            intro y _
            rw [localCorrection_f₂SignCharacter,
              f₂SignCharacter_standardBasis,
              pcppBoolSignEquiv_eq_signEncode]
            simp
          _ = 1 := Fintype.expect_const 1
      _ = 1 := Fintype.expect_const 1
  rw [hproof, hconsistency]
  norm_num

/-- Every affine coordinate-correction probability is at most one. -/
theorem affineCoordinateCorrectionProbability_le_one
    (f : F₂Cube n → Sign) (i : Fin n) (bit : Bool) :
    affineCoordinateCorrectionProbability f i bit ≤ 1 := by
  classical
  rw [affineCoordinateCorrectionProbability, uniformProbability]
  calc
    (𝔼 y : F₂Cube n,
        if localCorrection f (f₂StandardBasis i) y = pcppBoolSignEquiv bit
        then (1 : ℝ) else 0) ≤ 𝔼 _y : F₂Cube n, (1 : ℝ) := by
      apply Finset.expect_le_expect
      intro y _
      split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const 1

/-- A locally corrected reference bit forces rejection with probability one half at a
disagreeing alleged input coordinate. -/
theorem half_mismatch_le_affineCoordinateCorrection_rejection
    (f : F₂Cube n → Sign) (w w₀ : Fin n → Bool) (i : Fin n)
    (hcorrect : 1 / 2 ≤ affineCoordinateCorrectionProbability f i (w₀ i)) :
    (if w i ≠ w₀ i then (1 / 2 : ℝ) else 0) ≤
      1 - affineCoordinateCorrectionProbability f i (w i) := by
  by_cases hsame : w i = w₀ i
  · simp only [hsame, ne_eq, not_true_eq_false, if_false]
    exact sub_nonneg.mpr (affineCoordinateCorrectionProbability_le_one f i (w₀ i))
  · let output : F₂Cube n → Sign := fun y ↦
      localCorrection f (f₂StandardBasis i) y
    have hpartition :
        uniformProbability (fun y ↦ output y = 1) +
          uniformProbability (fun y ↦ output y = -1) = 1 :=
      uniformProbability_sign_eq_one_add_neg_one_eq_one output
    rw [if_pos hsame]
    cases hw : w i <;> cases hw₀ : w₀ i
    · exact False.elim (hsame (by rw [hw, hw₀]))
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = 1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = -1) := by
        simpa [affineCoordinateCorrectionProbability, output, hw₀] using hcorrect
      linarith
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = -1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = 1) := by
        simpa [affineCoordinateCorrectionProbability, output, hw₀] using hcorrect
      linarith
    · exact False.elim (hsame (by rw [hw, hw₀]))

/-- Coordinatewise correction lower-bounds consistency rejection by half the input distance. -/
theorem half_relativeHammingDist_le_affineConsistency_rejection [NeZero n]
    (f : F₂Cube n → Sign) (proof : Fin (2 ^ n) → Bool)
    (hproof : f₂CubeProofFunction proof = f) (w w₀ : Fin n → Bool)
    (hcorrect : ∀ i, 1 / 2 ≤ affineCoordinateCorrectionProbability f i (w₀ i)) :
    (1 / 2 : ℝ) * relativeHammingDist w w₀ ≤
      1 - (affineConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) := by
  rw [affineConsistencyFunctionTester_acceptanceProbability]
  simp only [hproof]
  rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability,
    Finset.mul_expect]
  calc
    (𝔼 i : Fin n, (1 / 2 : ℝ) * if w i ≠ w₀ i then 1 else 0) ≤
        𝔼 i : Fin n,
          (1 - affineCoordinateCorrectionProbability f i (w i)) := by
      apply Finset.expect_le_expect
      intro i _
      simpa [mul_ite] using
        half_mismatch_le_affineCoordinateCorrection_rejection f w w₀ i (hcorrect i)
    _ = 1 - 𝔼 i : Fin n,
        affineCoordinateCorrectionProbability f i (w i) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]

/-- Coordinatewise Boolean-to-binary encoding preserves relative Hamming distance. -/
theorem relativeHammingDist_pcppBoolCubeEquiv
    [NeZero n] (w w₀ : Fin n → Bool) :
    relativeHammingDist (pcppBoolCubeEquiv n w) (pcppBoolCubeEquiv n w₀) =
      relativeHammingDist w w₀ := by
  unfold relativeHammingDist
  congr 1
  have hdist := hammingDist_comp (x := w) (y := w₀)
    (fun _ ↦ pcppBoolF₂Equiv) (fun _ ↦ pcppBoolF₂Equiv.injective)
  exact_mod_cast hdist

/-- High affine-subspace verifier acceptance yields a nearby affine input. -/
theorem affineSubspacePCPPSystem_close_of_acceptanceProbability_ge
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n]
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Bool) (proof : Fin (2 ^ n) → Bool)
    (haccept : 1 - (1 / 8 : ℝ) * ε ≤
      (affineSubspacePCPPSystem V a).acceptanceProbability w proof) :
    IsCloseToProperty ε w (IsBoolAffineSubspace V a) := by
  classical
  have hoverall :
      1 - ((1 / 4 : ℝ) / (2 : ℕ)) * ε ≤
        (uniformMixtureFunctionTester two_pos
          ![affineSubspaceProofFunctionTester V a,
            affineConsistencyFunctionTester n]).acceptanceProbability
          (inputProofWord w proof) := by
    change 1 - ((1 / 4 : ℝ) / (2 : ℕ)) * ε ≤
      (affineSubspacePCPPSystem V a).acceptanceProbability w proof
    norm_num at haccept ⊢
    exact haccept
  have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
    two_pos
    ![affineSubspaceProofFunctionTester V a,
      affineConsistencyFunctionTester n]
    (inputProofWord w proof) (1 / 4 : ℝ) ε hoverall
  have hproof :
      1 - (1 / 4 : ℝ) * ε ≤
        (affineSubspaceProofFunctionTester V a).acceptanceProbability
          (inputProofWord w proof) := by
    simpa using hcomponent 0
  have hconsistency :
      1 - (1 / 4 : ℝ) * ε ≤
        (affineConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof) := by
    simpa using hcomponent 1
  rw [affineSubspaceProofFunctionTester,
    f₂TruthTableLiftTester_acceptanceProbability] at hproof
  have hscaled : ε / 4 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hε.1, hε.2]
  have hproofScaled :
      1 - (1 : ℝ) * (ε / 4) ≤
        (affineCharacterFunctionTester V a).acceptanceProbability
          (f₂CubeProofFunction proof) := by
    norm_num at hproof ⊢
    nlinarith
  obtain ⟨g, ⟨γ, hγ, rfl⟩, hproofClose⟩ :=
    (affineCharacterFunctionTester_isLocalTester V a).close_of_acceptanceProbability_ge
      hscaled (f₂CubeProofFunction proof) hproofScaled
  change relativeHammingDist (f₂CubeProofFunction proof) (f₂SignCharacter γ) ≤
    ε / 4 at hproofClose
  let w₀ : Fin n → Bool := (pcppBoolCubeEquiv n).symm γ
  have hw₀ : IsBoolAffineSubspace V a w₀ := by
    change pcppBoolCubeEquiv n w₀ ∈ binaryAffineSubspace V a
    simpa [w₀] using hγ
  have hcorrect (i : Fin n) :
      1 / 2 ≤ affineCoordinateCorrectionProbability
        (f₂CubeProofFunction proof) i (w₀ i) := by
    have hlocal := affineCoordinateCorrectionProbability_ge
      (f₂CubeProofFunction proof) w₀ i (ε / 4) (by
        simpa [w₀] using hproofClose)
    nlinarith [hε.2]
  have hdistanceBound :=
    half_relativeHammingDist_le_affineConsistency_rejection
      (f₂CubeProofFunction proof) proof rfl w w₀ hcorrect
  have hrejectionBound :
      1 - (affineConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) ≤ (1 / 4 : ℝ) * ε := by
    linarith
  refine ⟨w₀, hw₀, ?_⟩
  unfold IsClose
  have hhalf :
      (1 / 2 : ℝ) * relativeHammingDist w w₀ ≤ (1 / 4 : ℝ) * ε :=
    hdistanceBound.trans hrejectionBound
  nlinarith [hε.1]

/-- Exercise 7.16: every affine subspace has a three-query, length-`2^n` PCPP with
universal rejection rate `1/8`. -/
theorem affineSubspacePCPPSystem_isPCPP
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n] :
    IsPCPP (affineSubspacePCPPSystem V a)
      (IsBoolAffineSubspace V a) (1 / 8 : ℝ) := by
  apply isPCPP_of_exists_close_of_acceptanceProbability_ge
  · norm_num
  · intro w hw
    exact ⟨encodeF₂CubeFunctionProof (f₂SignCharacter (pcppBoolCubeEquiv n w)),
      affineSubspacePCPPSystem_complete V a w hw⟩
  · exact affineSubspacePCPPSystem_close_of_acceptanceProbability_ge V a

/-- The exact finite resource description supplied by Exercise 7.16. -/
noncomputable def affineSubspacePCPPDescription
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) [NeZero n] :
    PCPPDescription n (IsBoolAffineSubspace V a) where
  proofLength := 2 ^ n
  queryCount := 3
  system := affineSubspacePCPPSystem V a
  rejectionRate := 1 / 8
  isPCPP := affineSubspacePCPPSystem_isPCPP V a

/-- In dimension zero the unique Boolean word belongs to every affine subspace. -/
theorem isBoolAffineSubspace_zero
    (V : Submodule 𝔽₂ (F₂Cube 0)) (a : F₂Cube 0)
    (w : Fin 0 → Bool) :
    IsBoolAffineSubspace V a w := by
  rw [IsBoolAffineSubspace, mem_binaryAffineSubspace_iff_add_mem]
  have hzero : pcppBoolCubeEquiv 0 w + a = 0 := Subsingleton.elim _ _
  rw [hzero]
  exact V.zero_mem

/-- Exercise 7.16 for every dimension: dimension zero is the universal endpoint, while every
positive dimension has the stated length-`2^n`, three-query PCPP description. -/
theorem affineSubspacePCPPDescription_or_zero
    {n : ℕ} (V : Submodule 𝔽₂ (F₂Cube n)) (a : F₂Cube n) :
    (n = 0 ∧ ∀ w, IsBoolAffineSubspace V a w) ∨
      ∃ h : NeZero n,
        Nonempty (@PCPPDescription n h (IsBoolAffineSubspace V a)) := by
  by_cases hn : n = 0
  · left
    subst n
    exact ⟨rfl, isBoolAffineSubspace_zero V a⟩
  · right
    let h : NeZero n := ⟨hn⟩
    exact ⟨h, ⟨@affineSubspacePCPPDescription n V a h⟩⟩

/-! ## Exercise 7.17(a): a linear-length PCPP for inner product -/

/-- The Boolean string property `IP_{2m}(w) = 1`, through the explicit binary bridge. -/
def IsInnerProductModTwoOne (m : ℕ) (w : Fin (m + m) → Bool) : Prop :=
  innerProductModTwoBit (pcppBoolCubeEquiv (m + m) w) = 1

/-- Product of the two input bits in the `i`th inner-product pair. -/
def innerProductPairBit (w : Fin (m + m) → Bool) (i : Fin m) : 𝔽₂ :=
  pcppBoolF₂Equiv (w (Fin.castAdd m i)) *
    pcppBoolF₂Equiv (w (i.addNat m))

/-- Prefix parity of the first `k` inner-product terms. -/
def innerProductPrefixBit (w : Fin (m + m) → Bool) (k : ℕ) : 𝔽₂ :=
  ∑ i ∈ Finset.range k,
    if hi : i < m then innerProductPairBit w ⟨i, hi⟩ else 0

/-- One more inner-product term extends the prefix parity by that term. -/
theorem innerProductPrefixBit_succ
    (w : Fin (m + m) → Bool) (k : ℕ) (hk : k < m) :
    innerProductPrefixBit w (k + 1) =
      innerProductPrefixBit w k + innerProductPairBit w ⟨k, hk⟩ := by
  rw [innerProductPrefixBit, innerProductPrefixBit, Finset.sum_range_succ]
  simp [hk]

/-- The full prefix parity is the binary inner-product function from Chapter 5. -/
theorem innerProductPrefixBit_full (w : Fin (m + m) → Bool) :
    innerProductPrefixBit w m =
      innerProductModTwoBit (pcppBoolCubeEquiv (m + m) w) := by
  rw [innerProductPrefixBit, innerProductModTwoBit, f₂DotProduct, dotProduct,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  simp [innerProductPairBit, f₂CubeBlockEquiv, pcppBoolCubeEquiv_apply]

/-- Proof address of the alleged `i`th pair product. -/
def innerProductProductProofIndex (i : Fin m) : Fin (m + (m + 1)) :=
  finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin (m + 1))

/-- Proof address of the alleged prefix parity after `k` terms. -/
def innerProductPrefixProofIndex (k : Fin (m + 1)) : Fin (m + (m + 1)) :=
  finSumFinEquiv (Sum.inr k : Fin m ⊕ Fin (m + 1))

/-- Canonical linear-size proof containing pair products and their prefix parities. -/
def innerProductLinearProof (w : Fin (m + m) → Bool) :
    Fin (m + (m + 1)) → Bool :=
  fun j ↦
    match finSumFinEquiv.symm j with
    | Sum.inl i => pcppBoolF₂Equiv.symm (innerProductPairBit w i)
    | Sum.inr k => pcppBoolF₂Equiv.symm (innerProductPrefixBit w k.1)

/-- Seeds for the two endpoint checks and the two local checks per input pair. -/
abbrev InnerProductLinearCheckSeed (m : ℕ) := Bool ⊕ (Fin m × Bool)

/-- Semantic validity of one local inner-product proof check. -/
def InnerProductLinearCheckHolds
    (seed : InnerProductLinearCheckSeed m) (w : Fin (m + m) → Bool)
    (proof : Fin (m + (m + 1)) → Bool) : Prop :=
  match seed with
  | Sum.inl false =>
      proof (innerProductPrefixProofIndex ⟨0, by omega⟩) = false
  | Sum.inl true =>
      proof (innerProductPrefixProofIndex (Fin.last m)) = true
  | Sum.inr (i, false) =>
      proof (innerProductProductProofIndex i) =
        (w (Fin.castAdd m i) && w (i.addNat m))
  | Sum.inr (i, true) =>
      pcppBoolF₂Equiv
          (proof (innerProductPrefixProofIndex i.castSucc)) +
        pcppBoolF₂Equiv (proof (innerProductProductProofIndex i)) =
          pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.succ))

/-- The three visible answers decide one inner-product proof check. -/
def innerProductLinearTranscriptAccept
    (seed : InnerProductLinearCheckSeed m) (values : Fin 3 → Option Bool) : Bool :=
  match seed with
  | Sum.inl expected =>
      match values 0 with
      | some value => decide (value = expected)
      | none => false
  | Sum.inr (_, false) =>
      match values 0, values 1, values 2 with
      | some x, some y, some product => decide (product = (x && y))
      | _, _, _ => false
  | Sum.inr (_, true) =>
      match values 0, values 1, values 2 with
      | some previous, some product, some next =>
          decide (pcppBoolF₂Equiv previous + pcppBoolF₂Equiv product =
            pcppBoolF₂Equiv next)
      | _, _, _ => false

/-- Three-query verifier for the linear-length inner-product proof. -/
@[reducible] noncomputable def innerProductLinearPCPPSystem (m : ℕ) [NeZero m] :
    PCPPSystem Bool (m + m) (m + (m + 1)) 3 where
  verifier :=
    { Seed := InnerProductLinearCheckSeed m
      seedFintype := inferInstance
      distribution := uniformPMF (InnerProductLinearCheckSeed m)
      queries := fun seed ↦
        match seed with
        | Sum.inl false =>
            ![some (Sum.inr (innerProductPrefixProofIndex ⟨0, by omega⟩)), none, none]
        | Sum.inl true =>
            ![some (Sum.inr (innerProductPrefixProofIndex (Fin.last m))), none, none]
        | Sum.inr (i, false) =>
            ![some (Sum.inl (Fin.castAdd m i)), some (Sum.inl (Fin.natAdd m i)),
              some (Sum.inr (innerProductProductProofIndex i))]
        | Sum.inr (i, true) =>
            ![some (Sum.inr (innerProductPrefixProofIndex i.castSucc)),
              some (Sum.inr (innerProductProductProofIndex i)),
              some (Sum.inr (innerProductPrefixProofIndex i.succ))]
      accept := innerProductLinearTranscriptAccept }

/-- The inner-product verifier rejects exactly the failed local-check probability. -/
theorem innerProductLinearPCPPSystem_rejectionProbability [NeZero m]
    (w : Fin (m + m) → Bool) (proof : Fin (m + (m + 1)) → Bool) :
    (innerProductLinearPCPPSystem m).rejectionProbability w proof =
      @uniformProbability (InnerProductLinearCheckSeed m) _ _
        (fun seed ↦ ¬ InnerProductLinearCheckHolds seed w proof)
        (Classical.decPred _) := by
  classical
  rw [PCPPSystem.rejectionProbability, PCPPSystem.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (innerProductLinearPCPPSystem m).verifier.distribution =
    uniformPMF (InnerProductLinearCheckSeed m) by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect, uniformProbability]
  rw [← Fintype.expect_const (ι := InnerProductLinearCheckSeed m) (1 : ℝ),
    ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro seed _
  rcases seed with expected | ⟨i, transition⟩
  · cases expected
    · cases hbit : proof (innerProductPrefixProofIndex (m := m) 0) <;>
        simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hbit]
    · cases hbit : proof (innerProductPrefixProofIndex (Fin.last m)) <;>
        simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hbit]
  · cases transition
    · by_cases hproduct : proof (innerProductProductProofIndex i) =
          (w (Fin.castAdd m i) && w (i.addNat m))
      · simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hproduct]
      · simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hproduct]
    · by_cases hsum :
          pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.castSucc)) +
              pcppBoolF₂Equiv (proof (innerProductProductProofIndex i)) =
            pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.succ))
      · simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hsum]
      · simp [innerProductLinearPCPPSystem, innerProductLinearTranscriptAccept,
          InnerProductLinearCheckHolds, inputProofWord, hsum]

/-- The canonical pair-product/prefix proof satisfies every local check. -/
theorem innerProductLinearProof_checks
    (w : Fin (m + m) → Bool) (hw : IsInnerProductModTwoOne m w)
    (seed : InnerProductLinearCheckSeed m) :
    InnerProductLinearCheckHolds seed w (innerProductLinearProof w) := by
  rcases seed with expected | ⟨i, transition⟩
  · cases expected
    · simp [InnerProductLinearCheckHolds, innerProductLinearProof,
        innerProductPrefixProofIndex, innerProductPrefixBit]
    · simp only [InnerProductLinearCheckHolds, innerProductLinearProof,
        innerProductPrefixProofIndex, Equiv.symm_apply_apply]
      apply pcppBoolF₂Equiv.injective
      rw [Equiv.apply_symm_apply]
      change innerProductPrefixBit w m = pcppBoolF₂Equiv true
      rw [innerProductPrefixBit_full]
      exact hw
  · cases transition
    · simp only [InnerProductLinearCheckHolds, innerProductLinearProof,
        innerProductProductProofIndex, Equiv.symm_apply_apply]
      apply pcppBoolF₂Equiv.injective
      rw [Equiv.apply_symm_apply]
      simp [innerProductPairBit]
    · simp only [InnerProductLinearCheckHolds, innerProductLinearProof,
        innerProductPrefixProofIndex, innerProductProductProofIndex,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      simpa using (innerProductPrefixBit_succ w i.1 i.2).symm

/-- All local checks force every alleged prefix value to equal the true inner-product prefix. -/
theorem innerProductPrefixProof_eq_of_checks
    (w : Fin (m + m) → Bool) (proof : Fin (m + (m + 1)) → Bool)
    (hchecks : ∀ seed, InnerProductLinearCheckHolds seed w proof)
    (k : Fin (m + 1)) :
    pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex k)) =
      innerProductPrefixBit w k.1 := by
  induction k using Fin.induction with
  | zero =>
      have hzero := congrArg pcppBoolF₂Equiv (hchecks (Sum.inl false))
      have hindex : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      change pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex 0)) = 0
      simpa only [pcppBoolF₂Equiv_false, hindex] using hzero
  | succ i ih =>
      have hproductBool := hchecks (Sum.inr (i, false))
      have hproduct := congrArg pcppBoolF₂Equiv hproductBool
      have hsum := hchecks (Sum.inr (i, true))
      simp only [InnerProductLinearCheckHolds] at hproduct hsum
      have hproduct' :
          pcppBoolF₂Equiv (proof (innerProductProductProofIndex i)) =
            innerProductPairBit w i := by
        simpa only [pcppBoolF₂Equiv_and, innerProductPairBit] using hproduct
      have ih' :
          pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.castSucc)) =
            innerProductPrefixBit w i.1 := by
        simpa using ih
      calc
        pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.succ)) =
            pcppBoolF₂Equiv (proof (innerProductPrefixProofIndex i.castSucc)) +
              pcppBoolF₂Equiv (proof (innerProductProductProofIndex i)) := hsum.symm
        _ = innerProductPrefixBit w i.1 + innerProductPairBit w i := by
          rw [ih', hproduct']
        _ = innerProductPrefixBit w (i.1 + 1) :=
          (innerProductPrefixBit_succ w i.1 i.2).symm

/-- If every local proof check passes, then the input has inner product one. -/
theorem isInnerProductModTwoOne_of_linearChecks
    (w : Fin (m + m) → Bool) (proof : Fin (m + (m + 1)) → Bool)
    (hchecks : ∀ seed, InnerProductLinearCheckHolds seed w proof) :
    IsInnerProductModTwoOne m w := by
  have hprefix := innerProductPrefixProof_eq_of_checks w proof hchecks (Fin.last m)
  have hlast := hchecks (Sum.inl true)
  have hlast' := congrArg pcppBoolF₂Equiv hlast
  simp only [InnerProductLinearCheckHolds] at hlast hlast'
  rw [IsInnerProductModTwoOne, ← innerProductPrefixBit_full]
  exact hprefix.symm.trans (by simpa only [pcppBoolF₂Equiv_true] using hlast')

/-- A witnessed event in a nonempty finite uniform space has probability at least the reciprocal
of the space's cardinality. -/
theorem one_div_card_le_uniformProbability_of_mem
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] (sample : Ω) (hsample : P sample) :
    (1 : ℝ) / Fintype.card Ω ≤ uniformProbability P := by
  rw [uniformProbability, Fintype.expect_eq_sum_div_card]
  apply (div_le_div_iff_of_pos_right (by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω))).2
  calc
    (1 : ℝ) = if P sample then 1 else 0 := by simp [hsample]
    _ ≤ ∑ s : Ω, if P s then (1 : ℝ) else 0 := by
      refine Finset.single_le_sum
        (f := fun s : Ω ↦ if P s then (1 : ℝ) else 0)
        (s := Finset.univ) ?_ (Finset.mem_univ sample)
      intro s _
      split_ifs <;> norm_num

/-- A failed inner-product check has uniform probability at least `1 / (2m + 2)`. -/
theorem one_div_checkCount_le_innerProduct_failedCheckProbability
    (w : Fin (m + m) → Bool) (proof : Fin (m + (m + 1)) → Bool)
    (seed : InnerProductLinearCheckSeed m)
    (hseed : ¬ InnerProductLinearCheckHolds seed w proof) :
    (1 : ℝ) / (2 * m + 2) ≤
      @uniformProbability (InnerProductLinearCheckSeed m) _ _
        (fun s ↦ ¬ InnerProductLinearCheckHolds s w proof)
        (Classical.decPred _) := by
  classical
  calc
    (1 : ℝ) / (2 * m + 2) =
        (1 : ℝ) / Fintype.card (InnerProductLinearCheckSeed m) := by
      congr 1
      simp [InnerProductLinearCheckSeed]
      ring
    _ ≤ _ := @one_div_card_le_uniformProbability_of_mem
      (InnerProductLinearCheckSeed m) _ _
      (fun s ↦ ¬ InnerProductLinearCheckHolds s w proof)
      (Classical.decPred _) seed hseed

/-- Binary neighbor obtained by changing at most the first coordinate in each block so that
the first pair product flips. -/
def innerProductFlipNeighborBinary (m : ℕ) [NeZero m]
    (z : F₂Cube (m + m)) : F₂Cube (m + m) :=
  let xy := f₂CubeBlockEquiv m z
  let i : Fin m := ⟨0, NeZero.pos m⟩
  let product := xy.1 i * xy.2 i
  joinF₂CubeBlocks (Function.update xy.1 i (product + 1))
    (Function.update xy.2 i 1)

/-- The binary neighbor flips the inner-product bit. -/
theorem innerProductModTwoBit_flipNeighborBinary
    (m : ℕ) [NeZero m] (z : F₂Cube (m + m)) :
    innerProductModTwoBit (innerProductFlipNeighborBinary m z) =
      innerProductModTwoBit z + 1 := by
  classical
  let xy := f₂CubeBlockEquiv m z
  let i : Fin m := ⟨0, NeZero.pos m⟩
  let product := xy.1 i * xy.2 i
  rw [innerProductFlipNeighborBinary, innerProductModTwoBit_joinF₂CubeBlocks]
  change
    f₂DotProduct (Function.update xy.1 i (product + 1))
        (Function.update xy.2 i 1) =
      f₂DotProduct xy.1 xy.2 + 1
  rw [f₂DotProduct, f₂DotProduct, dotProduct, dotProduct]
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hother :
      (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
        Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
          Function.update xy.2 i₀ 1 j) =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀, xy.1 j * xy.2 j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp [hji]
  calc
    (∑ j, Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
        Function.update xy.2 i₀ 1 j) =
        (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
            Function.update xy.2 i₀ 1 j) +
          (xy.1 i₀ * xy.2 i₀ + 1) := by
      symm
      calc
        (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
            Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
              Function.update xy.2 i₀ 1 j) +
            (xy.1 i₀ * xy.2 i₀ + 1) =
          (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
            Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
              Function.update xy.2 i₀ 1 j) +
            (Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) i₀ *
              Function.update xy.2 i₀ 1 i₀) := by simp
        _ = ∑ j, Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1) j *
              Function.update xy.2 i₀ 1 j :=
          Finset.sum_erase_add _ _ (Finset.mem_univ i₀)
    _ = (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          xy.1 j * xy.2 j) + (xy.1 i₀ * xy.2 i₀ + 1) := by rw [hother]
    _ = ((∑ j ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          xy.1 j * xy.2 j) + xy.1 i₀ * xy.2 i₀) + 1 := by ring
    _ = (∑ j, xy.1 j * xy.2 j) + 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]

/-- The correcting inner-product neighbor changes at most one coordinate in each input block. -/
theorem hammingDist_innerProductFlipNeighborBinary_le_two
    (m : ℕ) [NeZero m] (z : F₂Cube (m + m)) :
    hammingDist z (innerProductFlipNeighborBinary m z) ≤ 2 := by
  classical
  let xy := f₂CubeBlockEquiv m z
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hz : z = joinF₂CubeBlocks xy.1 xy.2 := by
    simp [xy, joinF₂CubeBlocks]
  have hneighbor :
      innerProductFlipNeighborBinary m z =
        joinF₂CubeBlocks
          (Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1))
          (Function.update xy.2 i₀ 1) := by
    rfl
  calc
    hammingDist z (innerProductFlipNeighborBinary m z) =
        hammingDist (joinF₂CubeBlocks xy.1 xy.2)
          (joinF₂CubeBlocks
            (Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1))
            (Function.update xy.2 i₀ 1)) :=
      congrArg₂ hammingDist hz hneighbor
    _ ≤ 2 := by
      unfold hammingDist
      calc
        #{j | joinF₂CubeBlocks xy.1 xy.2 j ≠
            joinF₂CubeBlocks
              (Function.update xy.1 i₀ (xy.1 i₀ * xy.2 i₀ + 1))
              (Function.update xy.2 i₀ 1) j} ≤
            #{Fin.castAdd m i₀, Fin.natAdd m i₀} := by
          apply Finset.card_le_card
          intro j
          refine Fin.addCases ?_ ?_ j
          · intro k hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hki : k = i₀
            · exact Or.inl (congrArg (Fin.castAdd m) hki)
            · exfalso
              apply hj
              rw [joinF₂CubeBlocks_castAdd, joinF₂CubeBlocks_castAdd,
                Function.update_of_ne hki]
          · intro k hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hki : k = i₀
            · exact Or.inr (congrArg (Fin.natAdd m) hki)
            · exfalso
              apply hj
              rw [joinF₂CubeBlocks_natAdd, joinF₂CubeBlocks_natAdd,
                Function.update_of_ne hki]
        _ ≤ 2 := by
          simpa using
            (Finset.card_insert_le (Fin.castAdd m i₀) {Fin.natAdd m i₀})

/-- Boolean form of the two-coordinate correcting neighbor. -/
def innerProductFlipNeighbor (m : ℕ) [NeZero m]
    (w : Fin (m + m) → Bool) : Fin (m + m) → Bool :=
  (pcppBoolCubeEquiv (m + m)).symm
    (innerProductFlipNeighborBinary m (pcppBoolCubeEquiv (m + m) w))

/-- Encoding the Boolean correcting neighbor recovers the binary correcting neighbor. -/
@[simp] theorem pcppBoolCubeEquiv_innerProductFlipNeighbor
    (m : ℕ) [NeZero m] (w : Fin (m + m) → Bool) :
    pcppBoolCubeEquiv (m + m) (innerProductFlipNeighbor m w) =
      innerProductFlipNeighborBinary m (pcppBoolCubeEquiv (m + m) w) := by
  simp [innerProductFlipNeighbor]

/-- Every false inner-product instance has a satisfying neighbor differing in at most two
coordinates. -/
theorem innerProductFlipNeighbor_isInnerProductModTwoOne
    (m : ℕ) [NeZero m] (w : Fin (m + m) → Bool)
    (hw : ¬ IsInnerProductModTwoOne m w) :
    IsInnerProductModTwoOne m (innerProductFlipNeighbor m w) := by
  let z := pcppBoolCubeEquiv (m + m) w
  have hne : innerProductModTwoBit z ≠ 1 := by
    simpa [IsInnerProductModTwoOne, z] using hw
  have hzero : innerProductModTwoBit z = 0 := by
    apply ZMod.val_injective 2
    have hlt := ZMod.val_lt (innerProductModTwoBit z)
    have hvalne : (innerProductModTwoBit z).val ≠ 1 := by
      intro hval
      apply hne
      apply ZMod.val_injective 2
      change (innerProductModTwoBit z).val = 1
      exact hval
    change (innerProductModTwoBit z).val = 0
    omega
  rw [IsInnerProductModTwoOne,
    pcppBoolCubeEquiv_innerProductFlipNeighbor,
    innerProductModTwoBit_flipNeighborBinary, hzero]
  norm_num

/-- The correcting Boolean neighbor is at relative distance at most `1 / m`. -/
theorem relativeHammingDist_innerProductFlipNeighbor_le_one_div
    (m : ℕ) [NeZero m] (w : Fin (m + m) → Bool) :
    relativeHammingDist w (innerProductFlipNeighbor m w) ≤ (1 : ℝ) / m := by
  let z := pcppBoolCubeEquiv (m + m) w
  have hcard :
      (hammingDist z (innerProductFlipNeighborBinary m z) : ℝ) ≤ 2 := by
    exact_mod_cast hammingDist_innerProductFlipNeighborBinary_le_two m z
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  rw [← relativeHammingDist_pcppBoolCubeEquiv]
  simp only [pcppBoolCubeEquiv_innerProductFlipNeighbor]
  unfold relativeHammingDist
  simp only [Fintype.card_fin, Nat.cast_add]
  calc
    (hammingDist z (innerProductFlipNeighborBinary m z) : ℝ) / (m + m) ≤
        2 / (m + m) := div_le_div_of_nonneg_right hcard (by positivity)
    _ = (1 : ℝ) / m := by field_simp; ring

/-- Exercise 7.17(a): the inner-product-one property has a three-query PCPP with
linear proof length and universal rejection rate `1/4`. -/
theorem innerProductLinearPCPPSystem_isPCPP (m : ℕ) [NeZero m] :
    IsPCPP (innerProductLinearPCPPSystem m)
      (IsInnerProductModTwoOne m) (1 / 4 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w hw
    refine ⟨innerProductLinearProof w, ?_⟩
    have hreject :
        (innerProductLinearPCPPSystem m).rejectionProbability w
          (innerProductLinearProof w) = 0 := by
      rw [innerProductLinearPCPPSystem_rejectionProbability, uniformProbability]
      apply Finset.expect_eq_zero
      intro seed _
      simp [innerProductLinearProof_checks w hw seed]
    rw [PCPPSystem.rejectionProbability] at hreject
    linarith
  · intro ε hε w hfar proof
    have hw : ¬ IsInnerProductModTwoOne m w := by
      intro hw
      have hself := hfar w hw
      rw [IsFar] at hself
      have hzero : relativeHammingDist w w = 0 := by
        simp [relativeHammingDist]
      rw [hzero] at hself
      exact (not_lt_of_ge hε.1) hself
    have hfailed : ∃ seed, ¬ InnerProductLinearCheckHolds seed w proof := by
      by_contra hall
      push Not at hall
      exact hw (isInnerProductModTwoOne_of_linearChecks w proof hall)
    obtain ⟨failedSeed, hfailedSeed⟩ := hfailed
    have hneighbor := innerProductFlipNeighbor_isInnerProductModTwoOne m w hw
    have hdistance := hfar (innerProductFlipNeighbor m w) hneighbor
    rw [IsFar] at hdistance
    have hεm : ε < (1 : ℝ) / m :=
      hdistance.trans_le
        (relativeHammingDist_innerProductFlipNeighbor_le_one_div m w)
    have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
    have hεmul : ε * m < 1 := (lt_div_iff₀ hm).mp hεm
    have hden : (0 : ℝ) < 2 * m + 2 := by positivity
    have hrate : (1 / 4 : ℝ) * ε < 1 / (2 * m + 2) := by
      apply (lt_div_iff₀ hden).2
      nlinarith [hε.2]
    rw [innerProductLinearPCPPSystem_rejectionProbability]
    exact hrate.trans_le
      (one_div_checkCount_le_innerProduct_failedCheckProbability
        w proof failedSeed hfailedSeed)

/-- The exact finite resource description for the inner-product PCPP in Exercise 7.17(a). -/
noncomputable def innerProductLinearPCPPDescription (m : ℕ) [NeZero m] :
    PCPPDescription (m + m) (IsInnerProductModTwoOne m) where
  proofLength := m + (m + 1)
  queryCount := 3
  system := innerProductLinearPCPPSystem m
  rejectionRate := 1 / 4
  isPCPP := innerProductLinearPCPPSystem_isPCPP m

/-- The exact proof length `2m+1` is at most twice the input length `2m`. -/
theorem innerProductLinearPCPPDescription_proofLength_le_twice_inputLength
    (m : ℕ) [NeZero m] :
    (innerProductLinearPCPPDescription m).proofLength ≤ 2 * (m + m) := by
  change m + (m + 1) ≤ 2 * (m + m)
  have hm : 1 ≤ m := NeZero.one_le
  omega

/-- In dimension zero the inner-product-one property is empty. -/
theorem not_isInnerProductModTwoOne_zero (w : Fin 0 → Bool) :
    ¬IsInnerProductModTwoOne 0 w := by
  simp [IsInnerProductModTwoOne, innerProductModTwoBit, f₂DotProduct, dotProduct]

/-- Exercise 7.17(a) for every dimension: dimension zero is the empty endpoint, while every
positive half-dimension has the explicit linear-length, three-query PCPP description. -/
theorem innerProductLinearPCPPDescription_or_zero (m : ℕ) :
    (m = 0 ∧ ∀ w, ¬IsInnerProductModTwoOne m w) ∨
      ∃ h : NeZero (m + m),
        Nonempty (@PCPPDescription (m + m) h (IsInnerProductModTwoOne m)) := by
  by_cases hm : m = 0
  · left
    subst m
    exact ⟨rfl, not_isInnerProductModTwoOne_zero⟩
  · right
    let hm' : NeZero m := ⟨hm⟩
    let hsum : NeZero (m + m) := by
      letI := hm'
      infer_instance
    exact ⟨hsum, ⟨@innerProductLinearPCPPDescription m hm'⟩⟩

/-! ## Exercise 7.17(b): a linear-length PCPP for complete quadratic -/

/-- The Boolean string property `CQ_n(w) = 1`, through the explicit binary bridge. -/
def IsCompleteQuadraticOne (n : ℕ) (w : Fin n → Bool) : Prop :=
  completeQuadraticBit (pcppBoolCubeEquiv n w) = 1

/-- The derivative of the complete quadratic form in coordinate `i`: the sum of all other
coordinates. -/
def completeQuadraticDerivativeBit (x : F₂Cube n) (i : Fin n) : 𝔽₂ :=
  ∑ j ∈ ({i} : Finset (Fin n))ᶜ, x j

/-- The complete quadratic form vanishes on a vector supported on one coordinate. -/
theorem completeQuadraticBit_single (i : Fin n) (c : 𝔽₂) :
    completeQuadraticBit (Pi.single i c : F₂Cube n) = 0 := by
  classical
  rw [completeQuadraticBit]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k hk
  have hjk : j < k := by simpa using hk
  by_cases hji : j = i
  · subst j
    simp [ne_of_gt hjk]
  · simp [hji]

/-- The polar form against a one-coordinate vector is the corresponding complete-quadratic
derivative. -/
theorem completeQuadraticPolar_single_right
    (x : F₂Cube n) (i : Fin n) (c : 𝔽₂) :
    completeQuadraticPolar x (Pi.single i c) =
      c * completeQuadraticDerivativeBit x i := by
  classical
  rw [completeQuadraticPolar_eq_dotProduct]
  have hfrequency (j : Fin n) :
      (∑ k ∈ ({j} : Finset (Fin n))ᶜ, (Pi.single i c : F₂Cube n) k) =
        if i = j then 0 else c := by
    by_cases hij : i = j
    · subst j
      simp
    · rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro k _ hki
        simp [hki]
      · simp [hij]
  simp only [completeQuadraticPolarFrequency, f₂DotProduct, dotProduct, hfrequency,
    Finset.mul_sum, completeQuadraticDerivativeBit]
  rw [show ({i} : Finset (Fin n))ᶜ =
      Finset.univ.filter (fun j : Fin n ↦ j ≠ i) by ext j; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- Flipping one binary coordinate changes `CQ` by its derivative in that coordinate. -/
theorem completeQuadraticBit_add_single
    (x : F₂Cube n) (i : Fin n) (c : 𝔽₂) :
    completeQuadraticBit (x + Pi.single i c) =
      completeQuadraticBit x + c * completeQuadraticDerivativeBit x i := by
  rw [completeQuadraticBit_add, completeQuadraticBit_single,
    completeQuadraticPolar_single_right]
  ring

/-- A distinct one-coordinate update changes the derivative by the inserted bit. -/
theorem completeQuadraticDerivativeBit_add_single_of_ne
    (x : F₂Cube n) {i j : Fin n} (hij : i ≠ j) (c : 𝔽₂) :
    completeQuadraticDerivativeBit (x + Pi.single i c) j =
      completeQuadraticDerivativeBit x j + c := by
  classical
  rw [completeQuadraticDerivativeBit, completeQuadraticDerivativeBit]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · simp [hij]

/-- Flipping two distinct coordinates changes `CQ` by one plus the two original derivatives. -/
theorem completeQuadraticBit_add_two_single
    (x : F₂Cube n) {i j : Fin n} (hij : i ≠ j) :
    completeQuadraticBit (x + Pi.single i 1 + Pi.single j 1) =
      completeQuadraticBit x + completeQuadraticDerivativeBit x i +
        completeQuadraticDerivativeBit x j + 1 := by
  rw [completeQuadraticBit_add_single, completeQuadraticBit_add_single,
    completeQuadraticDerivativeBit_add_single_of_ne x hij]
  ring

/-- A binary field element distinct from one is zero. -/
theorem f₂_eq_zero_of_ne_one {x : 𝔽₂} (hx : x ≠ 1) : x = 0 := by
  apply ZMod.val_injective 2
  have hlt := ZMod.val_lt x
  have hvalne : x.val ≠ 1 := by
    intro hval
    apply hx
    apply ZMod.val_injective 2
    exact hval
  change x.val = 0
  omega

/-- A satisfying complete-quadratic neighbor changes no coordinate, one coordinate with nonzero
derivative, or the first two coordinates when all derivatives vanish. -/
noncomputable def completeQuadraticFlipNeighborBinary
    (n : ℕ) (hn : 2 ≤ n) (x : F₂Cube n) : F₂Cube n :=
  if completeQuadraticBit x = 1 then x
  else if hderivative : ∃ i, completeQuadraticDerivativeBit x i = 1 then
    x + Pi.single (Classical.choose hderivative) 1
  else
    x + Pi.single (⟨0, by omega⟩ : Fin n) 1 +
      Pi.single (⟨1, by omega⟩ : Fin n) 1

/-- The correcting binary neighbor has complete quadratic value one. -/
theorem completeQuadraticFlipNeighborBinary_is_one
    (n : ℕ) (hn : 2 ≤ n) (x : F₂Cube n) :
    completeQuadraticBit (completeQuadraticFlipNeighborBinary n hn x) = 1 := by
  classical
  rw [completeQuadraticFlipNeighborBinary]
  split_ifs with hvalue hderivative
  · exact hvalue
  · rw [completeQuadraticBit_add_single, hderivative.choose_spec]
    rw [f₂_eq_zero_of_ne_one hvalue]
    norm_num
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    have hi : completeQuadraticDerivativeBit x i = 0 :=
      f₂_eq_zero_of_ne_one fun hone ↦ hderivative ⟨i, hone⟩
    have hj : completeQuadraticDerivativeBit x j = 0 :=
      f₂_eq_zero_of_ne_one fun hone ↦ hderivative ⟨j, hone⟩
    change completeQuadraticBit (x + Pi.single i 1 + Pi.single j 1) = 1
    rw [completeQuadraticBit_add_two_single x hij,
      f₂_eq_zero_of_ne_one hvalue, hi, hj]
    norm_num

/-- Adding one coordinate changes a binary vector in at most that coordinate. -/
theorem hammingDist_add_single_le_one
    (x : F₂Cube n) (i : Fin n) (c : 𝔽₂) :
    hammingDist x (x + Pi.single i c) ≤ 1 := by
  classical
  unfold hammingDist
  calc
    #{j | x j ≠ (x + (Pi.single i c : F₂Cube n)) j} ≤ #{i} := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_singleton]
      by_contra hji
      apply hj
      simp [hji]
    _ = 1 := Finset.card_singleton i

/-- Adding two one-coordinate vectors changes a binary vector in at most those two coordinates. -/
theorem hammingDist_add_two_single_le_two
    (x : F₂Cube n) (i j : Fin n) :
    hammingDist x (x + Pi.single i 1 + Pi.single j 1) ≤ 2 := by
  classical
  unfold hammingDist
  calc
    #{k | x k ≠
        (x + (Pi.single i 1 : F₂Cube n) + (Pi.single j 1 : F₂Cube n)) k} ≤
        #{i, j} := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hki
      push Not at hki
      apply hk
      simp [hki.1, hki.2]
    _ ≤ 2 := by simpa using Finset.card_insert_le i {j}

/-- The correcting complete-quadratic neighbor changes at most two binary coordinates. -/
theorem hammingDist_completeQuadraticFlipNeighborBinary_le_two
    (n : ℕ) (hn : 2 ≤ n) (x : F₂Cube n) :
    hammingDist x (completeQuadraticFlipNeighborBinary n hn x) ≤ 2 := by
  classical
  rw [completeQuadraticFlipNeighborBinary]
  split_ifs with _hvalue hderivative
  · simp [hammingDist]
  · exact (hammingDist_add_single_le_one x hderivative.choose 1).trans (by omega)
  · exact hammingDist_add_two_single_le_two x
      ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Boolean form of the two-coordinate complete-quadratic correction. -/
noncomputable def completeQuadraticFlipNeighbor
    (n : ℕ) (hn : 2 ≤ n) (w : Fin n → Bool) : Fin n → Bool :=
  (pcppBoolCubeEquiv n).symm
    (completeQuadraticFlipNeighborBinary n hn (pcppBoolCubeEquiv n w))

/-- The Boolean correcting neighbor has complete quadratic value one. -/
theorem completeQuadraticFlipNeighbor_isCompleteQuadraticOne
    (n : ℕ) (hn : 2 ≤ n) (w : Fin n → Bool) :
    IsCompleteQuadraticOne n (completeQuadraticFlipNeighbor n hn w) := by
  rw [IsCompleteQuadraticOne, completeQuadraticFlipNeighbor]
  simp only [Equiv.apply_symm_apply]
  exact completeQuadraticFlipNeighborBinary_is_one n hn (pcppBoolCubeEquiv n w)

/-- The Boolean correcting neighbor is at relative distance at most `2 / n`. -/
theorem relativeHammingDist_completeQuadraticFlipNeighbor_le_two_div
    (n : ℕ) [NeZero n] (hn : 2 ≤ n) (w : Fin n → Bool) :
    relativeHammingDist w (completeQuadraticFlipNeighbor n hn w) ≤ (2 : ℝ) / n := by
  let x := pcppBoolCubeEquiv n w
  have hcard :
      (hammingDist x (completeQuadraticFlipNeighborBinary n hn x) : ℝ) ≤ 2 := by
    exact_mod_cast hammingDist_completeQuadraticFlipNeighborBinary_le_two n hn x
  rw [← relativeHammingDist_pcppBoolCubeEquiv]
  simp only [completeQuadraticFlipNeighbor, Equiv.apply_symm_apply]
  unfold relativeHammingDist
  simp only [Fintype.card_fin]
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)

/-- Input truncated to its first `k` coordinates. -/
def completeQuadraticTruncation
    (w : Fin n → Bool) (k : ℕ) : F₂Cube n :=
  fun i ↦ if i.1 < k then pcppBoolF₂Equiv (w i) else 0

/-- Sum of the first `k` binary input coordinates. -/
def completeQuadraticLinearPrefixBit
    (w : Fin n → Bool) (k : ℕ) : 𝔽₂ :=
  ∑ i : Fin n, if i.1 < k then pcppBoolF₂Equiv (w i) else 0

/-- Complete quadratic value on the first `k` input coordinates. -/
def completeQuadraticPrefixBit
    (w : Fin n → Bool) (k : ℕ) : 𝔽₂ :=
  completeQuadraticBit (completeQuadraticTruncation w k)

/-- Extending a truncation inserts exactly the newly exposed coordinate. -/
theorem completeQuadraticTruncation_succ
    (w : Fin n → Bool) (k : ℕ) (hk : k < n) :
    completeQuadraticTruncation w (k + 1) =
      completeQuadraticTruncation w k +
        Pi.single (⟨k, hk⟩ : Fin n) (pcppBoolF₂Equiv (w ⟨k, hk⟩)) := by
  classical
  funext i
  simp only [completeQuadraticTruncation, Pi.add_apply]
  by_cases hik : i.1 < k
  · have hine : i ≠ ⟨k, hk⟩ := by
      intro heq
      have hval : i.1 = k := by simpa using congrArg Fin.val heq
      omega
    have hsucc : i.1 < k + 1 := by omega
    simp [hik, hine, hsucc]
  · by_cases hieq : i = ⟨k, hk⟩
    · subst i
      simp
    · have hnot : ¬i.1 < k + 1 := by
        intro hi
        have hle : i.1 ≤ k := by omega
        have heq : i.1 = k := Nat.le_antisymm hle (Nat.le_of_not_gt hik)
        apply hieq
        exact Fin.ext heq
      simp [hik, hieq, hnot]

/-- One new input coordinate extends the linear prefix sum. -/
theorem completeQuadraticLinearPrefixBit_succ
    (w : Fin n → Bool) (k : ℕ) (hk : k < n) :
    completeQuadraticLinearPrefixBit w (k + 1) =
      completeQuadraticLinearPrefixBit w k + pcppBoolF₂Equiv (w ⟨k, hk⟩) := by
  classical
  unfold completeQuadraticLinearPrefixBit
  calc
    (∑ i : Fin n, if i.1 < k + 1 then pcppBoolF₂Equiv (w i) else 0) =
        ∑ i : Fin n,
          ((if i.1 < k then pcppBoolF₂Equiv (w i) else 0) +
            if i = ⟨k, hk⟩ then pcppBoolF₂Equiv (w ⟨k, hk⟩) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hik : i.1 < k
      · have hine : i ≠ ⟨k, hk⟩ := by
          intro heq
          have hval : i.1 = k := by simpa using congrArg Fin.val heq
          omega
        have hsucc : i.1 < k + 1 := by omega
        simp [hik, hine, hsucc]
      · by_cases hieq : i = ⟨k, hk⟩
        · subst i
          simp
        · have hnot : ¬i.1 < k + 1 := by
            intro hi
            have hle : i.1 ≤ k := by omega
            have heq : i.1 = k := Nat.le_antisymm hle (Nat.le_of_not_gt hik)
            apply hieq
            exact Fin.ext heq
          simp [hik, hieq, hnot]
    _ = (∑ i : Fin n, if i.1 < k then pcppBoolF₂Equiv (w i) else 0) +
        ∑ i : Fin n,
          if i = ⟨k, hk⟩ then pcppBoolF₂Equiv (w ⟨k, hk⟩) else 0 := by
      rw [Finset.sum_add_distrib]
    _ = _ := by simp

/-- The derivative of the `k`-coordinate truncation at coordinate `k` is its linear prefix sum. -/
theorem completeQuadraticDerivativeBit_truncation
    (w : Fin n → Bool) (k : ℕ) (hk : k < n) :
    completeQuadraticDerivativeBit (completeQuadraticTruncation w k) ⟨k, hk⟩ =
      completeQuadraticLinearPrefixBit w k := by
  classical
  rw [completeQuadraticDerivativeBit, completeQuadraticLinearPrefixBit]
  rw [show ({⟨k, hk⟩} : Finset (Fin n))ᶜ =
      Finset.univ.filter (fun i : Fin n ↦ i ≠ ⟨k, hk⟩) by ext i; simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hieq : i = ⟨k, hk⟩
  · subst i
    simp
  · simp [completeQuadraticTruncation, hieq]

/-- One new input coordinate extends the quadratic prefix by its product with the linear prefix. -/
theorem completeQuadraticPrefixBit_succ
    (w : Fin n → Bool) (k : ℕ) (hk : k < n) :
    completeQuadraticPrefixBit w (k + 1) =
      completeQuadraticPrefixBit w k +
        completeQuadraticLinearPrefixBit w k * pcppBoolF₂Equiv (w ⟨k, hk⟩) := by
  rw [completeQuadraticPrefixBit, completeQuadraticPrefixBit,
    completeQuadraticTruncation_succ w k hk,
    completeQuadraticBit_add_single,
    completeQuadraticDerivativeBit_truncation w k hk]
  ring

/-- The full quadratic prefix is the Chapter 5 complete quadratic function. -/
theorem completeQuadraticPrefixBit_full (w : Fin n → Bool) :
    completeQuadraticPrefixBit w n =
      completeQuadraticBit (pcppBoolCubeEquiv n w) := by
  rw [completeQuadraticPrefixBit]
  congr 1
  funext i
  simp [completeQuadraticTruncation, pcppBoolCubeEquiv_apply]

/-- Proof address of the alleged product between the linear prefix and the next input bit. -/
def completeQuadraticProductProofIndex (i : Fin n) :
    Fin (n + ((n + 1) + (n + 1))) :=
  finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin ((n + 1) + (n + 1)))

/-- Proof address of an alleged linear-prefix value. -/
def completeQuadraticLinearPrefixProofIndex (k : Fin (n + 1)) :
    Fin (n + ((n + 1) + (n + 1))) :=
  finSumFinEquiv (Sum.inr
    (finSumFinEquiv (Sum.inl k : Fin (n + 1) ⊕ Fin (n + 1))))

/-- Proof address of an alleged complete-quadratic prefix value. -/
def completeQuadraticPrefixProofIndex (k : Fin (n + 1)) :
    Fin (n + ((n + 1) + (n + 1))) :=
  finSumFinEquiv (Sum.inr
    (finSumFinEquiv (Sum.inr k : Fin (n + 1) ⊕ Fin (n + 1))))

/-- Canonical linear proof containing products, linear prefixes, and quadratic prefixes. -/
def completeQuadraticLinearProof (w : Fin n → Bool) :
    Fin (n + ((n + 1) + (n + 1))) → Bool :=
  fun index ↦
    match finSumFinEquiv.symm index with
    | Sum.inl i =>
        pcppBoolF₂Equiv.symm
          (completeQuadraticLinearPrefixBit w i.1 * pcppBoolF₂Equiv (w i))
    | Sum.inr remainder =>
        match finSumFinEquiv.symm remainder with
        | Sum.inl k => pcppBoolF₂Equiv.symm (completeQuadraticLinearPrefixBit w k.1)
        | Sum.inr k => pcppBoolF₂Equiv.symm (completeQuadraticPrefixBit w k.1)

/-- Three endpoint kinds: zero linear prefix, zero quadratic prefix, and final quadratic value
one. -/
abbrev CompleteQuadraticEndpointCheck := Bool ⊕ Unit

/-- Three transition kinds: linear-prefix update, local product, and quadratic-prefix update. -/
abbrev CompleteQuadraticTransitionCheck := Bool ⊕ Unit

/-- Uniform check space of the complete-quadratic computation proof. -/
abbrev CompleteQuadraticLinearCheckSeed (n : ℕ) :=
  CompleteQuadraticEndpointCheck ⊕ (Fin n × CompleteQuadraticTransitionCheck)

/-- Semantic validity of one local complete-quadratic computation check. -/
def CompleteQuadraticLinearCheckHolds
    (seed : CompleteQuadraticLinearCheckSeed n) (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool) : Prop :=
  match seed with
  | Sum.inl (Sum.inl false) =>
      proof (completeQuadraticLinearPrefixProofIndex ⟨0, by omega⟩) = false
  | Sum.inl (Sum.inl true) =>
      proof (completeQuadraticPrefixProofIndex ⟨0, by omega⟩) = false
  | Sum.inl (Sum.inr _) =>
      proof (completeQuadraticPrefixProofIndex (Fin.last n)) = true
  | Sum.inr (i, Sum.inl false) =>
      pcppBoolF₂Equiv
          (proof (completeQuadraticLinearPrefixProofIndex i.castSucc)) +
        pcppBoolF₂Equiv (w i) =
          pcppBoolF₂Equiv
            (proof (completeQuadraticLinearPrefixProofIndex i.succ))
  | Sum.inr (i, Sum.inl true) =>
      proof (completeQuadraticProductProofIndex i) =
        (proof (completeQuadraticLinearPrefixProofIndex i.castSucc) && w i)
  | Sum.inr (i, Sum.inr _) =>
      pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.castSucc)) +
        pcppBoolF₂Equiv (proof (completeQuadraticProductProofIndex i)) =
          pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.succ))

/-- The three visible answers decide one complete-quadratic computation check. -/
def completeQuadraticLinearTranscriptAccept
    (seed : CompleteQuadraticLinearCheckSeed n) (values : Fin 3 → Option Bool) : Bool :=
  match seed with
  | Sum.inl (Sum.inl _expected) =>
      match values 0 with
      | some value => decide (value = false)
      | none => false
  | Sum.inl (Sum.inr _) =>
      match values 0 with
      | some value => decide (value = true)
      | none => false
  | Sum.inr (_, Sum.inl false) =>
      match values 0, values 1, values 2 with
      | some previous, some input, some next =>
          decide (pcppBoolF₂Equiv previous + pcppBoolF₂Equiv input =
            pcppBoolF₂Equiv next)
      | _, _, _ => false
  | Sum.inr (_, Sum.inl true) =>
      match values 0, values 1, values 2 with
      | some previous, some input, some product => decide (product = (previous && input))
      | _, _, _ => false
  | Sum.inr (_, Sum.inr _) =>
      match values 0, values 1, values 2 with
      | some previous, some product, some next =>
          decide (pcppBoolF₂Equiv previous + pcppBoolF₂Equiv product =
            pcppBoolF₂Equiv next)
      | _, _, _ => false

/-- Three-query verifier for the linear-length complete-quadratic computation proof. -/
@[reducible] noncomputable def completeQuadraticLinearPCPPSystem (n : ℕ) :
    PCPPSystem Bool n (n + ((n + 1) + (n + 1))) 3 where
  verifier :=
    { Seed := CompleteQuadraticLinearCheckSeed n
      seedFintype := inferInstance
      distribution := uniformPMF (CompleteQuadraticLinearCheckSeed n)
      queries := fun seed ↦
        match seed with
        | Sum.inl (Sum.inl false) =>
            ![some (Sum.inr (completeQuadraticLinearPrefixProofIndex ⟨0, by omega⟩)),
              none, none]
        | Sum.inl (Sum.inl true) =>
            ![some (Sum.inr (completeQuadraticPrefixProofIndex ⟨0, by omega⟩)), none, none]
        | Sum.inl (Sum.inr _) =>
            ![some (Sum.inr (completeQuadraticPrefixProofIndex (Fin.last n))), none, none]
        | Sum.inr (i, Sum.inl false) =>
            ![some (Sum.inr (completeQuadraticLinearPrefixProofIndex i.castSucc)),
              some (Sum.inl i),
              some (Sum.inr (completeQuadraticLinearPrefixProofIndex i.succ))]
        | Sum.inr (i, Sum.inl true) =>
            ![some (Sum.inr (completeQuadraticLinearPrefixProofIndex i.castSucc)),
              some (Sum.inl i), some (Sum.inr (completeQuadraticProductProofIndex i))]
        | Sum.inr (i, Sum.inr _) =>
            ![some (Sum.inr (completeQuadraticPrefixProofIndex i.castSucc)),
              some (Sum.inr (completeQuadraticProductProofIndex i)),
              some (Sum.inr (completeQuadraticPrefixProofIndex i.succ))]
      accept := completeQuadraticLinearTranscriptAccept }

/-- The complete-quadratic verifier rejects exactly the failed local-check probability. -/
theorem completeQuadraticLinearPCPPSystem_rejectionProbability
    (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool) :
    (completeQuadraticLinearPCPPSystem n).rejectionProbability w proof =
      @uniformProbability (CompleteQuadraticLinearCheckSeed n) _ _
        (fun seed ↦ ¬ CompleteQuadraticLinearCheckHolds seed w proof)
        (Classical.decPred _) := by
  classical
  rw [PCPPSystem.rejectionProbability, PCPPSystem.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (completeQuadraticLinearPCPPSystem n).verifier.distribution =
    uniformPMF (CompleteQuadraticLinearCheckSeed n) by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect, uniformProbability]
  rw [← Fintype.expect_const
      (ι := CompleteQuadraticLinearCheckSeed n) (1 : ℝ),
    ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro seed _
  rcases seed with (expected | terminal) | ⟨i, transition⟩
  · cases expected
    · cases hbit : proof (completeQuadraticLinearPrefixProofIndex (n := n) 0) <;>
        simp [completeQuadraticLinearPCPPSystem,
          completeQuadraticLinearTranscriptAccept,
          CompleteQuadraticLinearCheckHolds, inputProofWord, hbit]
    · cases hbit : proof (completeQuadraticPrefixProofIndex (n := n) 0) <;>
        simp [completeQuadraticLinearPCPPSystem,
          completeQuadraticLinearTranscriptAccept,
          CompleteQuadraticLinearCheckHolds, inputProofWord, hbit]
  · cases terminal
    cases hbit : proof (completeQuadraticPrefixProofIndex (Fin.last n)) <;>
      simp [completeQuadraticLinearPCPPSystem,
        completeQuadraticLinearTranscriptAccept,
        CompleteQuadraticLinearCheckHolds, inputProofWord, hbit]
  · rcases transition with transition | terminal
    · cases transition
      · by_cases hlinear :
          pcppBoolF₂Equiv
              (proof (completeQuadraticLinearPrefixProofIndex i.castSucc)) +
            pcppBoolF₂Equiv (w i) =
              pcppBoolF₂Equiv
                (proof (completeQuadraticLinearPrefixProofIndex i.succ))
        · simp [completeQuadraticLinearPCPPSystem,
            completeQuadraticLinearTranscriptAccept,
            CompleteQuadraticLinearCheckHolds, inputProofWord, hlinear]
        · simp [completeQuadraticLinearPCPPSystem,
            completeQuadraticLinearTranscriptAccept,
            CompleteQuadraticLinearCheckHolds, inputProofWord, hlinear]
      · by_cases hproduct : proof (completeQuadraticProductProofIndex i) =
          (proof (completeQuadraticLinearPrefixProofIndex i.castSucc) && w i)
        · simp [completeQuadraticLinearPCPPSystem,
            completeQuadraticLinearTranscriptAccept,
            CompleteQuadraticLinearCheckHolds, inputProofWord, hproduct]
        · simp [completeQuadraticLinearPCPPSystem,
            completeQuadraticLinearTranscriptAccept,
            CompleteQuadraticLinearCheckHolds, inputProofWord, hproduct]
    · cases terminal
      by_cases hquadratic :
          pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.castSucc)) +
            pcppBoolF₂Equiv (proof (completeQuadraticProductProofIndex i)) =
              pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.succ))
      · simp [completeQuadraticLinearPCPPSystem,
          completeQuadraticLinearTranscriptAccept,
          CompleteQuadraticLinearCheckHolds, inputProofWord, hquadratic]
      · simp [completeQuadraticLinearPCPPSystem,
          completeQuadraticLinearTranscriptAccept,
          CompleteQuadraticLinearCheckHolds, inputProofWord, hquadratic]

/-- The canonical complete-quadratic computation proof satisfies every local check. -/
theorem completeQuadraticLinearProof_checks
    (w : Fin n → Bool) (hw : IsCompleteQuadraticOne n w)
    (seed : CompleteQuadraticLinearCheckSeed n) :
    CompleteQuadraticLinearCheckHolds seed w (completeQuadraticLinearProof w) := by
  rcases seed with (expected | terminal) | ⟨i, transition⟩
  · cases expected
    · simp [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
        completeQuadraticLinearPrefixProofIndex, completeQuadraticLinearPrefixBit]
    · simp only [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
        completeQuadraticPrefixProofIndex, Equiv.symm_apply_apply]
      apply pcppBoolF₂Equiv.injective
      rw [Equiv.apply_symm_apply]
      simp [completeQuadraticPrefixBit, completeQuadraticTruncation,
        completeQuadraticBit]
  · cases terminal
    simp only [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
      completeQuadraticPrefixProofIndex, Equiv.symm_apply_apply]
    apply pcppBoolF₂Equiv.injective
    rw [Equiv.apply_symm_apply]
    change completeQuadraticPrefixBit w n = pcppBoolF₂Equiv true
    rw [completeQuadraticPrefixBit_full, pcppBoolF₂Equiv_true]
    exact hw
  · rcases transition with transition | terminal
    · cases transition
      · simp only [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
          completeQuadraticLinearPrefixProofIndex, Equiv.symm_apply_apply,
          Equiv.apply_symm_apply]
        simpa using (completeQuadraticLinearPrefixBit_succ w i.1 i.2).symm
      · simp only [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
          completeQuadraticProductProofIndex,
          completeQuadraticLinearPrefixProofIndex, Equiv.symm_apply_apply]
        apply pcppBoolF₂Equiv.injective
        rw [Equiv.apply_symm_apply]
        simp [pcppBoolF₂Equiv_and]
    · cases terminal
      simp only [CompleteQuadraticLinearCheckHolds, completeQuadraticLinearProof,
        completeQuadraticPrefixProofIndex, completeQuadraticProductProofIndex,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      simpa using (completeQuadraticPrefixBit_succ w i.1 i.2).symm

/-- All local checks force every alleged linear-prefix value to equal the true prefix sum. -/
theorem completeQuadraticLinearPrefixProof_eq_of_checks
    (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool)
    (hchecks : ∀ seed, CompleteQuadraticLinearCheckHolds seed w proof)
    (k : Fin (n + 1)) :
    pcppBoolF₂Equiv (proof (completeQuadraticLinearPrefixProofIndex k)) =
      completeQuadraticLinearPrefixBit w k.1 := by
  induction k using Fin.induction with
  | zero =>
      have hzero := congrArg pcppBoolF₂Equiv
        (hchecks (Sum.inl (Sum.inl false)))
      change pcppBoolF₂Equiv
          (proof (completeQuadraticLinearPrefixProofIndex 0)) =
        completeQuadraticLinearPrefixBit w 0
      simpa [CompleteQuadraticLinearCheckHolds,
        completeQuadraticLinearPrefixBit] using hzero
  | succ i ih =>
      have hsum := hchecks (Sum.inr (i, Sum.inl false))
      simp only [CompleteQuadraticLinearCheckHolds] at hsum
      have ih' :
          pcppBoolF₂Equiv
              (proof (completeQuadraticLinearPrefixProofIndex i.castSucc)) =
            completeQuadraticLinearPrefixBit w i.1 := by
        simpa using ih
      calc
        pcppBoolF₂Equiv
            (proof (completeQuadraticLinearPrefixProofIndex i.succ)) =
            pcppBoolF₂Equiv
                (proof (completeQuadraticLinearPrefixProofIndex i.castSucc)) +
              pcppBoolF₂Equiv (w i) := hsum.symm
        _ = completeQuadraticLinearPrefixBit w i.1 +
              pcppBoolF₂Equiv (w i) := by rw [ih']
        _ = completeQuadraticLinearPrefixBit w (i.1 + 1) :=
          (completeQuadraticLinearPrefixBit_succ w i.1 i.2).symm

/-- All local checks force every alleged quadratic-prefix value to equal the true prefix value. -/
theorem completeQuadraticPrefixProof_eq_of_checks
    (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool)
    (hchecks : ∀ seed, CompleteQuadraticLinearCheckHolds seed w proof)
    (k : Fin (n + 1)) :
    pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex k)) =
      completeQuadraticPrefixBit w k.1 := by
  induction k using Fin.induction with
  | zero =>
      have hzero := congrArg pcppBoolF₂Equiv
        (hchecks (Sum.inl (Sum.inl true)))
      change pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex 0)) =
        completeQuadraticPrefixBit w 0
      simpa [CompleteQuadraticLinearCheckHolds, completeQuadraticPrefixBit,
        completeQuadraticTruncation, completeQuadraticBit] using hzero
  | succ i ih =>
      have hproductBool := hchecks (Sum.inr (i, Sum.inl true))
      have hproduct := congrArg pcppBoolF₂Equiv hproductBool
      have hsum := hchecks (Sum.inr (i, Sum.inr ()))
      simp only [CompleteQuadraticLinearCheckHolds] at hproduct hsum
      have hlinear := completeQuadraticLinearPrefixProof_eq_of_checks
        w proof hchecks i.castSucc
      have hproduct' :
          pcppBoolF₂Equiv (proof (completeQuadraticProductProofIndex i)) =
            completeQuadraticLinearPrefixBit w i.1 * pcppBoolF₂Equiv (w i) := by
        rw [pcppBoolF₂Equiv_and] at hproduct
        simpa [hlinear] using hproduct
      have ih' :
          pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.castSucc)) =
            completeQuadraticPrefixBit w i.1 := by
        simpa using ih
      calc
        pcppBoolF₂Equiv (proof (completeQuadraticPrefixProofIndex i.succ)) =
            pcppBoolF₂Equiv
                (proof (completeQuadraticPrefixProofIndex i.castSucc)) +
              pcppBoolF₂Equiv (proof (completeQuadraticProductProofIndex i)) := hsum.symm
        _ = completeQuadraticPrefixBit w i.1 +
              completeQuadraticLinearPrefixBit w i.1 * pcppBoolF₂Equiv (w i) := by
          rw [ih', hproduct']
        _ = completeQuadraticPrefixBit w (i.1 + 1) :=
          (completeQuadraticPrefixBit_succ w i.1 i.2).symm

/-- If every local proof check passes, then the input has complete quadratic value one. -/
theorem isCompleteQuadraticOne_of_linearChecks
    (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool)
    (hchecks : ∀ seed, CompleteQuadraticLinearCheckHolds seed w proof) :
    IsCompleteQuadraticOne n w := by
  have hprefix := completeQuadraticPrefixProof_eq_of_checks
    w proof hchecks (Fin.last n)
  have hlast := hchecks (Sum.inl (Sum.inr ()))
  have hlast' := congrArg pcppBoolF₂Equiv hlast
  simp only [CompleteQuadraticLinearCheckHolds] at hlast hlast'
  rw [IsCompleteQuadraticOne, ← completeQuadraticPrefixBit_full]
  exact hprefix.symm.trans (by simpa only [pcppBoolF₂Equiv_true] using hlast')

/-- A failed complete-quadratic check has probability at least `1 / (3n + 3)`. -/
theorem one_div_checkCount_le_completeQuadratic_failedCheckProbability
    (w : Fin n → Bool)
    (proof : Fin (n + ((n + 1) + (n + 1))) → Bool)
    (seed : CompleteQuadraticLinearCheckSeed n)
    (hseed : ¬ CompleteQuadraticLinearCheckHolds seed w proof) :
    (1 : ℝ) / (3 * n + 3) ≤
      @uniformProbability (CompleteQuadraticLinearCheckSeed n) _ _
        (fun s ↦ ¬ CompleteQuadraticLinearCheckHolds s w proof)
        (Classical.decPred _) := by
  classical
  calc
    (1 : ℝ) / (3 * n + 3) =
        (1 : ℝ) / Fintype.card (CompleteQuadraticLinearCheckSeed n) := by
      congr 1
      simp [CompleteQuadraticLinearCheckSeed,
        CompleteQuadraticEndpointCheck, CompleteQuadraticTransitionCheck]
      ring
    _ ≤ _ := @one_div_card_le_uniformProbability_of_mem
      (CompleteQuadraticLinearCheckSeed n) _ _
      (fun s ↦ ¬ CompleteQuadraticLinearCheckHolds s w proof)
      (Classical.decPred _) seed hseed

/-- Exercise 7.17(b): the complete-quadratic-one property has a three-query PCPP with exact
proof length `3n+2` and universal rejection rate `1/12`. -/
theorem completeQuadraticLinearPCPPSystem_isPCPP (n : ℕ) [NeZero n] :
    IsPCPP (completeQuadraticLinearPCPPSystem n)
      (IsCompleteQuadraticOne n) (1 / 12 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w hw
    refine ⟨completeQuadraticLinearProof w, ?_⟩
    have hreject :
        (completeQuadraticLinearPCPPSystem n).rejectionProbability w
          (completeQuadraticLinearProof w) = 0 := by
      rw [completeQuadraticLinearPCPPSystem_rejectionProbability,
        uniformProbability]
      apply Finset.expect_eq_zero
      intro seed _
      simp [completeQuadraticLinearProof_checks w hw seed]
    rw [PCPPSystem.rejectionProbability] at hreject
    linarith
  · intro ε hε w hfar proof
    have hw : ¬ IsCompleteQuadraticOne n w := by
      intro hw
      have hself := hfar w hw
      rw [IsFar] at hself
      have hzero : relativeHammingDist w w = 0 := by
        simp [relativeHammingDist]
      rw [hzero] at hself
      exact (not_lt_of_ge hε.1) hself
    have hfailed : ∃ seed, ¬ CompleteQuadraticLinearCheckHolds seed w proof := by
      by_contra hall
      push Not at hall
      exact hw (isCompleteQuadraticOne_of_linearChecks w proof hall)
    obtain ⟨failedSeed, hfailedSeed⟩ := hfailed
    have hrate : (1 / 12 : ℝ) * ε < 1 / (3 * n + 3) := by
      by_cases hn : 2 ≤ n
      · have hneighbor := completeQuadraticFlipNeighbor_isCompleteQuadraticOne n hn w
        have hdistance := hfar (completeQuadraticFlipNeighbor n hn w) hneighbor
        rw [IsFar] at hdistance
        have hεn : ε < (2 : ℝ) / n :=
          hdistance.trans_le
            (relativeHammingDist_completeQuadraticFlipNeighbor_le_two_div n hn w)
        have hnpos : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
        have hεmul : ε * n < 2 := (lt_div_iff₀ hnpos).mp hεn
        have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hden : (0 : ℝ) < 3 * n + 3 := by positivity
        apply (lt_div_iff₀ hden).2
        nlinarith [hε.2]
      · have hnposNat : 0 < n := NeZero.pos n
        have hnEq : n = 1 := by omega
        rw [hnEq]
        norm_num
        nlinarith [hε.2]
    rw [completeQuadraticLinearPCPPSystem_rejectionProbability]
    exact hrate.trans_le
      (one_div_checkCount_le_completeQuadratic_failedCheckProbability
        w proof failedSeed hfailedSeed)

/-- The exact finite resource description for the complete-quadratic PCPP in Exercise 7.17(b). -/
noncomputable def completeQuadraticLinearPCPPDescription (n : ℕ) [NeZero n] :
    PCPPDescription n (IsCompleteQuadraticOne n) where
  proofLength := n + ((n + 1) + (n + 1))
  queryCount := 3
  system := completeQuadraticLinearPCPPSystem n
  rejectionRate := 1 / 12
  isPCPP := completeQuadraticLinearPCPPSystem_isPCPP n

/-- The exact proof length `3n+2` is at most five times the positive input length. -/
theorem completeQuadraticLinearPCPPDescription_proofLength_le_five_mul
    (n : ℕ) [NeZero n] :
    (completeQuadraticLinearPCPPDescription n).proofLength ≤ 5 * n := by
  change n + ((n + 1) + (n + 1)) ≤ 5 * n
  have hn : 1 ≤ n := NeZero.one_le
  omega

/-- In dimension zero the complete-quadratic-one property is empty. -/
theorem not_isCompleteQuadraticOne_zero (w : Fin 0 → Bool) :
    ¬IsCompleteQuadraticOne 0 w := by
  simp [IsCompleteQuadraticOne, completeQuadraticBit]

/-- Exercise 7.17(b) for every dimension: dimension zero is the empty endpoint, while every
positive dimension has the explicit linear-length, three-query PCPP description. -/
theorem completeQuadraticLinearPCPPDescription_or_zero (n : ℕ) :
    (n = 0 ∧ ∀ w, ¬IsCompleteQuadraticOne n w) ∨
      ∃ h : NeZero n,
        Nonempty (@PCPPDescription n h (IsCompleteQuadraticOne n)) := by
  by_cases hn : n = 0
  · left
    subst n
    exact ⟨rfl, not_isCompleteQuadraticOne_zero⟩
  · right
    let h : NeZero n := ⟨hn⟩
    exact ⟨h, ⟨@completeQuadraticLinearPCPPDescription n h⟩⟩

/-! ## Exercise 7.18(a)--(b): the rank-one consistency calculation -/

/-- The bilinear form `xᵀ D y` used in Exercise 7.18. -/
def matrixBilinearForm {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) : 𝔽₂ :=
  f₂DotProduct x (D *ᵥ y)

/-- Uniform nonzero probability of the bilinear form on two independent binary vectors. -/
noncomputable def matrixBilinearNonzeroProbability {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) : ℝ :=
  uniformProbability fun xy : F₂Cube n × F₂Cube n ↦
    matrixBilinearForm D xy.1 xy.2 ≠ 0

/-- A nonzero binary frequency has dot product one on exactly half of the binary cube.
Character orthogonality is delegated to `expect_vectorWalshCharacter`. -/
theorem uniformProbability_f₂DotProduct_ne_zero {n : ℕ} (γ : F₂Cube n) :
    uniformProbability (fun x : F₂Cube n ↦ f₂DotProduct γ x ≠ 0) =
      if γ = 0 then 0 else (1 / 2 : ℝ) := by
  classical
  rw [uniformProbability]
  have hzero :
      (𝔼 x : F₂Cube n,
        if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) =
        (1 + (if γ = 0 then (1 : ℝ) else 0)) / 2 := by
    calc
      (𝔼 x : F₂Cube n,
          if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) =
          𝔼 x : F₂Cube n,
            (1 + vectorWalshCharacter γ x) / 2 := by
        apply Finset.expect_congr rfl
        intro x _
        rw [vectorWalshCharacter_apply, f₂ZeroIndicator_eq]
      _ = (Finset.expect Finset.univ
          (fun x : F₂Cube n ↦ 1 + vectorWalshCharacter γ x) : ℝ) / 2 := by
        exact (Finset.expect_div Finset.univ
          (fun x : F₂Cube n ↦ 1 + vectorWalshCharacter γ x) 2).symm
      _ = (1 + (𝔼 x : F₂Cube n, vectorWalshCharacter γ x)) / 2 := by
        rw [Finset.expect_add_distrib, Fintype.expect_const]
      _ = (1 + (if γ = 0 then (1 : ℝ) else 0)) / 2 := by
        rw [expect_vectorWalshCharacter]
  have hcomplement :
      (𝔼 x : F₂Cube n,
          if f₂DotProduct γ x ≠ 0 then (1 : ℝ) else 0) =
        1 - (𝔼 x : F₂Cube n,
          if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) := by
    calc
      (𝔼 x : F₂Cube n,
          if f₂DotProduct γ x ≠ 0 then (1 : ℝ) else 0) =
          𝔼 x : F₂Cube n,
            (1 - if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) := by
        apply Finset.expect_congr rfl
        intro x _
        by_cases hx : f₂DotProduct γ x = 0 <;> simp [hx]
      _ = (𝔼 _x : F₂Cube n, (1 : ℝ)) -
          (𝔼 x : F₂Cube n,
            if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) :=
        Finset.expect_sub_distrib Finset.univ _ _
      _ = 1 - (𝔼 x : F₂Cube n,
          if f₂DotProduct γ x = 0 then (1 : ℝ) else 0) := by
        rw [Fintype.expect_const]
  rw [hcomplement, hzero]
  split_ifs <;> norm_num

/-- Freivalds' verifier gives the one-half lower bound for a nonzero matrix to move a
uniform binary vector outside its kernel. -/
theorem one_half_le_uniformProbability_mulVec_ne_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) (hD : D ≠ 0) :
    (1 / 2 : ℝ) ≤ uniformProbability (fun x : F₂Cube n ↦ D *ᵥ x ≠ 0) := by
  classical
  have hfalseProduct : D ≠ (0 : Matrix (Fin n) (Fin n) 𝔽₂) * 0 := by
    simpa using hD
  have hfreivalds :=
    uniformMatrixProductVerificationAcceptanceProbability_le_half
      (0 : Matrix (Fin n) (Fin n) 𝔽₂) 0 D hfalseProduct
  have hkernel :
      uniformMatrixProductVerificationAcceptanceProbability
          (0 : Matrix (Fin n) (Fin n) 𝔽₂) 0 D =
        uniformProbability (fun x : F₂Cube n ↦ D *ᵥ x = 0) := by
    unfold uniformMatrixProductVerificationAcceptanceProbability uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    simp only [matrixProductVerificationPredicate_iff_difference_mulVec_eq_zero]
    simp [matrixProductDifference]
  rw [hkernel] at hfreivalds
  have hcomplement :
      uniformProbability (fun x : F₂Cube n ↦ D *ᵥ x ≠ 0) =
        1 - uniformProbability (fun x : F₂Cube n ↦ D *ᵥ x = 0) := by
    unfold uniformProbability
    calc
      (𝔼 x : F₂Cube n, if D *ᵥ x ≠ 0 then (1 : ℝ) else 0) =
          𝔼 x : F₂Cube n,
            (1 - if D *ᵥ x = 0 then (1 : ℝ) else 0) := by
        apply Finset.expect_congr rfl
        intro x _
        by_cases hx : D *ᵥ x = 0 <;> simp [hx]
      _ = (𝔼 _x : F₂Cube n, (1 : ℝ)) -
          (𝔼 x : F₂Cube n, if D *ᵥ x = 0 then (1 : ℝ) else 0) :=
        Finset.expect_sub_distrib Finset.univ _ _
      _ = 1 - (𝔼 x : F₂Cube n,
          if D *ᵥ x = 0 then (1 : ℝ) else 0) := by
        rw [Fintype.expect_const]
  rw [hcomplement]
  norm_num at hfreivalds ⊢
  linarith

/-- The two-vector bilinear experiment factors as one half of the probability that the first
matrix-vector product is nonzero. -/
theorem matrixBilinearNonzeroProbability_eq {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) :
    matrixBilinearNonzeroProbability D =
      (1 / 2 : ℝ) * uniformProbability (fun y : F₂Cube n ↦ D *ᵥ y ≠ 0) := by
  classical
  rw [matrixBilinearNonzeroProbability, uniformProbability]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  calc
    (𝔼 x : F₂Cube n, 𝔼 y : F₂Cube n,
        if matrixBilinearForm D x y ≠ 0 then (1 : ℝ) else 0) =
        𝔼 y : F₂Cube n, 𝔼 x : F₂Cube n,
          if f₂DotProduct (D *ᵥ y) x ≠ 0 then (1 : ℝ) else 0 := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro y _
      apply Finset.expect_congr rfl
      intro x _
      simp [matrixBilinearForm, f₂DotProduct, dotProduct_comm]
    _ = 𝔼 y : F₂Cube n,
        if D *ᵥ y = 0 then 0 else (1 / 2 : ℝ) := by
      apply Finset.expect_congr rfl
      intro y _
      simpa [uniformProbability] using
        uniformProbability_f₂DotProduct_ne_zero (D *ᵥ y)
    _ = 𝔼 y : F₂Cube n,
        (1 / 2 : ℝ) * (if D *ᵥ y ≠ 0 then 1 else 0) := by
      apply Finset.expect_congr rfl
      intro y _
      by_cases hy : D *ᵥ y = 0 <;> simp [hy]
    _ = (1 / 2 : ℝ) * uniformProbability
        (fun y : F₂Cube n ↦ D *ᵥ y ≠ 0) := by
      unfold uniformProbability
      exact (Finset.mul_expect Finset.univ
        (fun y : F₂Cube n ↦ if D *ᵥ y ≠ 0 then (1 : ℝ) else 0)
        (1 / 2 : ℝ)).symm

/-- Exercise 7.18(a): if `D` is nonzero then independent uniform `x,y` satisfy
`xᵀ D y ≠ 0` with probability at least `1/4`. -/
theorem one_fourth_le_matrixBilinearNonzeroProbability {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) (hD : D ≠ 0) :
    (1 / 4 : ℝ) ≤ matrixBilinearNonzeroProbability D := by
  rw [matrixBilinearNonzeroProbability_eq]
  nlinarith [one_half_le_uniformProbability_mulVec_ne_zero D hD]

/-- The rank-one matrix `γγᵀ`. -/
def rankOneSelfMatrix {n : ℕ} (γ : F₂Cube n) :
    Matrix (Fin n) (Fin n) 𝔽₂ :=
  fun i j ↦ γ i * γ j

/-- Frobenius pairing with a rank-one query `xyᵀ`, written without changing the matrix
orientation used in the book. -/
def matrixRankOnePairing {n : ℕ}
    (Γ : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) : 𝔽₂ :=
  ∑ i, ∑ j, Γ i j * (x i * y j)

/-- The rank-one frequency has the expected product character exponent. -/
theorem matrixRankOnePairing_rankOneSelfMatrix {n : ℕ}
    (γ x y : F₂Cube n) :
    matrixRankOnePairing (rankOneSelfMatrix γ) x y =
      f₂DotProduct γ x * f₂DotProduct γ y := by
  simp only [matrixRankOnePairing, rankOneSelfMatrix, f₂DotProduct, dotProduct]
  calc
    (∑ i, ∑ j, γ i * γ j * (x i * y j)) =
        ∑ i, (γ i * x i) * ∑ j, γ j * y j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ i, γ i * x i) * ∑ j, γ j * y j := by
      rw [Finset.sum_mul]

/-- The Frobenius rank-one pairing is the matrix bilinear form. -/
theorem matrixBilinearForm_eq_matrixRankOnePairing {n : ℕ}
    (D : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) :
    matrixBilinearForm D x y = matrixRankOnePairing D x y := by
  simp only [matrixBilinearForm, matrixRankOnePairing, f₂DotProduct, dotProduct,
    Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The Frobenius rank-one pairing is additive in its matrix argument. -/
theorem matrixRankOnePairing_sub {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) :
    matrixRankOnePairing (A - B) x y =
      matrixRankOnePairing A x y - matrixRankOnePairing B x y := by
  change (∑ i, ∑ j, (A i j - B i j) * (x i * y j)) =
    (∑ i, ∑ j, A i j * (x i * y j)) -
      ∑ i, ∑ j, B i j * (x i * y j)
  calc
    (∑ i, ∑ j, (A i j - B i j) * (x i * y j)) =
        ∑ i, ∑ j,
          (A i j * (x i * y j) - B i j * (x i * y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i,
        ((∑ j, A i j * (x i * y j)) -
          ∑ j, B i j * (x i * y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
    _ = (∑ i, ∑ j, A i j * (x i * y j)) -
        ∑ i, ∑ j, B i j * (x i * y j) := by
      rw [Finset.sum_sub_distrib]

/-- The discrepancy from the desired rank-one matrix is exactly the bilinear form of the
matrix difference. -/
theorem rankOneConsistency_iff_matrixBilinearForm_sub_eq_zero {n : ℕ}
    (γ : F₂Cube n) (Γ : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) :
    f₂DotProduct γ x * f₂DotProduct γ y = matrixRankOnePairing Γ x y ↔
      matrixBilinearForm (Γ - rankOneSelfMatrix γ) x y = 0 := by
  rw [← matrixRankOnePairing_rankOneSelfMatrix γ x y,
    matrixBilinearForm_eq_matrixRankOnePairing, matrixRankOnePairing_sub,
    sub_eq_zero]
  exact eq_comm

/-- Uniform acceptance probability of the rank-one consistency equation in Exercise 7.18(b). -/
noncomputable def rankOneConsistencyProbability {n : ℕ}
    (γ : F₂Cube n) (Γ : Matrix (Fin n) (Fin n) 𝔽₂) : ℝ :=
  uniformProbability fun xy : F₂Cube n × F₂Cube n ↦
    f₂DotProduct γ xy.1 * f₂DotProduct γ xy.2 =
      matrixRankOnePairing Γ xy.1 xy.2

/-- Exercise 7.18(b), completeness: the rank-one consistency equation is an identity for
`Γ = γγᵀ`. -/
theorem rankOneConsistencyProbability_eq_one {n : ℕ} (γ : F₂Cube n) :
    rankOneConsistencyProbability γ (rankOneSelfMatrix γ) = 1 := by
  classical
  unfold rankOneConsistencyProbability uniformProbability
  calc
    (𝔼 xy : F₂Cube n × F₂Cube n,
        if f₂DotProduct γ xy.1 * f₂DotProduct γ xy.2 =
          matrixRankOnePairing (rankOneSelfMatrix γ) xy.1 xy.2
        then (1 : ℝ) else 0) =
        𝔼 _xy : F₂Cube n × F₂Cube n, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro xy _
      simp [matrixRankOnePairing_rankOneSelfMatrix]
    _ = 1 := Fintype.expect_const 1

/-- Exercise 7.18(b), soundness: every matrix other than `γγᵀ` passes the rank-one
consistency equation with probability at most `3/4`. -/
theorem rankOneConsistencyProbability_le_three_fourths {n : ℕ}
    (γ : F₂Cube n) (Γ : Matrix (Fin n) (Fin n) 𝔽₂)
    (hΓ : Γ ≠ rankOneSelfMatrix γ) :
    rankOneConsistencyProbability γ Γ ≤ (3 / 4 : ℝ) := by
  classical
  have hD : Γ - rankOneSelfMatrix γ ≠ 0 := sub_ne_zero.mpr hΓ
  have hnonzero := one_fourth_le_matrixBilinearNonzeroProbability
    (Γ - rankOneSelfMatrix γ) hD
  have hcomplement :
      rankOneConsistencyProbability γ Γ =
        1 - matrixBilinearNonzeroProbability (Γ - rankOneSelfMatrix γ) := by
    unfold rankOneConsistencyProbability matrixBilinearNonzeroProbability
      uniformProbability
    calc
      (𝔼 xy : F₂Cube n × F₂Cube n,
          if f₂DotProduct γ xy.1 * f₂DotProduct γ xy.2 =
            matrixRankOnePairing Γ xy.1 xy.2 then (1 : ℝ) else 0) =
          𝔼 xy : F₂Cube n × F₂Cube n,
            (1 - if matrixBilinearForm (Γ - rankOneSelfMatrix γ) xy.1 xy.2 ≠ 0
              then (1 : ℝ) else 0) := by
        apply Finset.expect_congr rfl
        intro xy _
        simp only [rankOneConsistency_iff_matrixBilinearForm_sub_eq_zero]
        by_cases hzero :
            matrixBilinearForm (Γ - rankOneSelfMatrix γ) xy.1 xy.2 = 0
        · simp [hzero]
        · simp [hzero]
      _ = (𝔼 _xy : F₂Cube n × F₂Cube n, (1 : ℝ)) -
          (𝔼 xy : F₂Cube n × F₂Cube n,
            if matrixBilinearForm (Γ - rankOneSelfMatrix γ) xy.1 xy.2 ≠ 0
              then (1 : ℝ) else 0) :=
        Finset.expect_sub_distrib Finset.univ _ _
      _ = 1 - (𝔼 xy : F₂Cube n × F₂Cube n,
          if matrixBilinearForm (Γ - rankOneSelfMatrix γ) xy.1 xy.2 ≠ 0
            then (1 : ℝ) else 0) := by
        rw [Fintype.expect_const]
  rw [hcomplement]
  linarith

end FABL
