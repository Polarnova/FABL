/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter04.KKL
public import FABL.Chapter06.Pseudorandomness.StableInfluences

/-!
# Håstad's dictator tests

Book items: Definition 7.37, Remark 7.38, Theorem 7.42, Proposition 7.46, and equations
(7.4)--(7.6).

This module gives the amended real-valued semantics of dictator-vs.-no-notables tests and the
finite-cube Fourier analysis of the Odd BLR and noisy Håstad tests.  A repeated query occupies a
separate predicate input, as required by Remark 7.38; its randomized sign is therefore sampled
independently from the same one-coordinate law.
-/

open Finset Filter Set
open scoped BigOperators BooleanCube Topology

set_option autoImplicit false

@[expose] public section

namespace FABL

/-! ## Finite predicates and their real-valued randomized-assignment semantics -/

/-- A Boolean predicate over the sign domain, with its arity retained in the data. -/
structure SignPredicate where
  /-- Number of predicate inputs. -/
  arity : ℕ
  /-- Boolean acceptance decision. -/
  accepts : (Fin arity → Sign) → Bool

/-- A predicate together with the query string occupying each of its input positions.

No injectivity condition is imposed on `queries`: this is the repeated-query amendment in
Remark 7.38. -/
structure SignQueryCheck (n : ℕ) where
  /-- Predicate used by this check. -/
  predicate : SignPredicate
  /-- Query at each predicate input position. -/
  queries : Fin predicate.arity → {−1,1}^[n]

/-- A finite randomized, nonadaptive tester.  Its random seed may have an arbitrary finite PMF. -/
structure SignTester (n : ℕ) where
  /-- Finite random-seed type. -/
  Seed : Type
  /-- Finiteness of the random-seed type. -/
  seedFintype : Fintype Seed
  /-- Tester randomness. -/
  seedLaw : PMF Seed
  /-- Deterministic check selected by a seed. -/
  check : Seed → SignQueryCheck n

attribute [instance] SignTester.seedFintype

/-- A real-valued cube function whose values are valid means of random signs. -/
structure BoundedCubeFunction (n : ℕ) where
  /-- Underlying real-valued function. -/
  toFun : {−1,1}^[n] → ℝ
  /-- Every value lies in `[-1,1]`. -/
  mem_Icc : ∀ x, toFun x ∈ Set.Icc (-1 : ℝ) 1

instance {n : ℕ} : CoeFun (BoundedCubeFunction n) (fun _ ↦ {−1,1}^[n] → ℝ) :=
  ⟨BoundedCubeFunction.toFun⟩

/-- A Boolean function regarded as a bounded real-valued cube function. -/
def BoundedCubeFunction.ofBoolean {n : ℕ} (f : BooleanFunction n) :
    BoundedCubeFunction n where
  toFun := f.toReal
  mem_Icc x := by
    rcases Int.units_eq_one_or (f x) with h | h <;>
      simp [BooleanFunction.toReal, h]

/-- The sign distribution with prescribed mean `μ ∈ [-1,1]`. -/
noncomputable def signPMFOfMean (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) : PMF Sign :=
  coordinateNoisePMF μ hμ 1

/-- The prescribed-mean sign distribution has expectation `μ`. -/
theorem pmfExpectation_signPMFOfMean (μ : ℝ) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    pmfExpectation (signPMFOfMean μ hμ) signValue = μ := by
  rw [signPMFOfMean, pmfExpectation_coordinateNoisePMF_signValue]
  norm_num [signValue]

/-- Randomized-assignment value of a predicate at a vector of means in `[-1,1]`. -/
noncomputable def SignPredicate.randomizedValue
    (P : SignPredicate) (μ : Fin P.arity → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) : ℝ :=
  pmfExpectation
    (independentProductPMF fun i ↦ signPMFOfMean (μ i) (hμ i))
    fun y ↦ if P.accepts y then 1 else 0

/-- Acceptance value of one query check on a bounded real-valued function. -/
noncomputable def SignQueryCheck.randomizedValue {n : ℕ}
    (C : SignQueryCheck n) (f : BoundedCubeFunction n) : ℝ :=
  C.predicate.randomizedValue
    (fun i ↦ f (C.queries i))
    (fun i ↦ f.mem_Icc (C.queries i))

/-- Acceptance probability of a finite tester on a bounded real-valued function. -/
noncomputable def SignTester.acceptanceProbability {n : ℕ}
    (T : SignTester n) (f : BoundedCubeFunction n) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦ (T.check seed).randomizedValue f

/-- A tester uses only predicates from `Ψ`. -/
def SignTester.UsesPredicates {n : ℕ} (T : SignTester n)
    (Ψ : Set SignPredicate) : Prop :=
  ∀ seed, (T.check seed).predicate ∈ Ψ

/-- O'Donnell, Definition 7.37 with both amendments from Remark 7.38.

Soundness is required for all functions into `[-1,1]`, interpreted by independent randomized
signs at predicate input positions, and query tuples need not be injective. -/
structure IsDictatorVsNoNotablesTest
    (Ψ : Set SignPredicate) (α β : ℝ) (error : ℝ → ℝ)
    (T : (n : ℕ) → 0 < n → SignTester n) : Prop where
  /-- The allowed predicate set is finite. -/
  predicateSet_finite : Ψ.Finite
  /-- The lower distinguishing parameter is positive. -/
  alpha_pos : 0 < α
  /-- The distinguishing gap is nontrivial. -/
  alpha_lt_beta : α < β
  /-- Acceptance targets are probabilities. -/
  beta_le_one : β ≤ 1
  /-- The error function maps `[0,1]` to `[0,1]`. -/
  error_mem_Icc : ∀ ε ∈ Set.Icc (0 : ℝ) 1, error ε ∈ Set.Icc (0 : ℝ) 1
  /-- The soundness error tends to zero with the notable-coordinate threshold. -/
  error_tendsto_zero :
    Tendsto error (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)
  /-- Every check uses an allowed predicate. -/
  usesPredicates : ∀ n hn, (T n hn).UsesPredicates Ψ
  /-- Every dictator is accepted with probability at least `β`. -/
  dictator_complete : ∀ n hn (i : Fin n),
    β ≤ (T n hn).acceptanceProbability
      (BoundedCubeFunction.ofBoolean (dictator i))
  /-- Functions with no `(ε,ε)`-notable coordinate have acceptance at most `α + λ(ε)`. -/
  noNotables_sound : ∀ n hn (ε : ℝ), ε ∈ Set.Icc (0 : ℝ) 1 →
    ∀ f : BoundedCubeFunction n,
      HasSmallStableInfluences ε ε f.toFun →
        (T n hn).acceptanceProbability f ≤ α + error ε

/-! ## The Odd BLR and Håstad tests -/

/-- The two Max-E3-Lin predicates, expressed in sign notation. -/
def e3LinPredicate (b : Sign) : SignPredicate where
  arity := 3
  accepts y := decide (y 0 * y 1 * y 2 = b)

/-- The indicator of a three-variable sign equation is its affine character expansion. -/
theorem e3LinPredicate_indicator_eq (b : Sign) (y : Fin 3 → Sign) :
    (if (e3LinPredicate b).accepts y then (1 : ℝ) else 0) =
      (1 + signValue b * ∏ i, signValue (y i)) / 2 := by
  rcases Int.units_eq_one_or b with hb | hb <;>
    rcases Int.units_eq_one_or (y 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (y 1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (y 2) with h2 | h2 <;>
          simp [e3LinPredicate, hb, h0, h1, h2, signValue, Fin.prod_univ_succ]

/-- Multilinear value of a Max-E3-Lin predicate under independent randomized signs. -/
theorem e3LinPredicate_randomizedValue (b : Sign) (μ : Fin 3 → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    (e3LinPredicate b).randomizedValue μ hμ =
      (1 + signValue b * μ 0 * μ 1 * μ 2) / 2 := by
  let p : Fin 3 → PMF Sign := fun i ↦ signPMFOfMean (μ i) (hμ i)
  have hproduct :
      pmfExpectation (independentProductPMF p)
          (fun y ↦ ∏ i, signValue (y i)) =
        μ 0 * μ 1 * μ 2 := by
    rw [pmfExpectation_independentProductPMF_prod]
    simp_rw [p, pmfExpectation_signPMFOfMean]
    simp [Fin.prod_univ_succ]
    ring
  rw [SignPredicate.randomizedValue]
  change pmfExpectation (independentProductPMF p)
      (fun y ↦ if (e3LinPredicate b).accepts y then (1 : ℝ) else 0) = _
  simp_rw [e3LinPredicate_indicator_eq]
  rw [show (fun y : Fin 3 → Sign ↦
      (1 + signValue b * ∏ i, signValue (y i)) / 2) =
      fun y ↦ (1 / 2 : ℝ) + (signValue b / 2) * ∏ i, signValue (y i) by
        funext y
        ring]
  rw [pmfExpectation_add, pmfExpectation_const,
    pmfExpectation_const_mul, hproduct]
  ring

/-- Predicate set of three-variable binary linear equations. -/
def maxE3LinPredicates : Set SignPredicate := Set.range e3LinPredicate

theorem maxE3LinPredicates_finite : maxE3LinPredicates.Finite :=
  Set.finite_range e3LinPredicate

/-- Coordinatewise product, followed by a global sign. -/
def scaledPointwiseProduct {n : ℕ} (b : Sign)
    (x y : {−1,1}^[n]) : {−1,1}^[n] :=
  fun i ↦ b * x i * y i

/-- Walsh monomials turn a globally signed pointwise product into an ordinary product. -/
theorem monomial_scaledPointwiseProduct {n : ℕ} (b : Sign)
    (x y : {−1,1}^[n]) (S : Finset (Fin n)) :
    monomial S (scaledPointwiseProduct b x y) =
      signValue b ^ S.card * monomial S x * monomial S y := by
  classical
  simp [scaledPointwiseProduct, monomial, signValue,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- Core Fourier calculation for the two uniform queries and the noisy product query. -/
theorem expect_hastadCore_eq_fourierSum {n : ℕ} (ρ : ℝ)
    (f : {−1,1}^[n] → ℝ) (b : Sign) :
    (𝔼 x, 𝔼 y,
      f x * f y * noiseOperator ρ f (scaledPointwiseProduct b x y)) =
      ∑ S, signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S ^ 3 := by
  classical
  calc
    (𝔼 x, 𝔼 y,
        f x * f y * noiseOperator ρ f (scaledPointwiseProduct b x y)) =
        𝔼 x, 𝔼 y, f x * f y *
          (∑ S, ρ ^ S.card * fourierCoeff f S *
            monomial S (scaledPointwiseProduct b x y)) := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      rw [noiseOperator_fourier_expansion]
    _ = 𝔼 x, 𝔼 y, ∑ S,
          (signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
            (f x * monomial S x) * (f y * monomial S y) := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      rw [monomial_scaledPointwiseProduct]
      ring
    _ = 𝔼 x, ∑ S, 𝔼 y,
          (signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
            (f x * monomial S x) * (f y * monomial S y) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.expect_sum_comm]
    _ = ∑ S, 𝔼 x, 𝔼 y,
          (signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
            (f x * monomial S x) * (f y * monomial S y) := by
      rw [Finset.expect_sum_comm]
    _ = ∑ S, signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S ^ 3 := by
      apply Finset.sum_congr rfl
      intro S _
      calc
        (𝔼 x, 𝔼 y,
            (signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
              (f x * monomial S x) * (f y * monomial S y)) =
            𝔼 x,
              ((signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                (f x * monomial S x)) * fourierCoeff f S := by
          apply Finset.expect_congr rfl
          intro x _
          calc
            (𝔼 y,
                (signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                  (f x * monomial S x) * (f y * monomial S y)) =
                ((signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                  (f x * monomial S x)) *
                    (𝔼 y, f y * monomial S y) := by
              exact (Finset.mul_expect Finset.univ
                (fun y ↦ f y * monomial S y)
                ((signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                  (f x * monomial S x))).symm
            _ = ((signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                  (f x * monomial S x)) * fourierCoeff f S := rfl
        _ = signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S ^ 3 := by
          rw [show (fun x ↦
              ((signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S) *
                (f x * monomial S x)) * fourierCoeff f S) =
              fun x ↦
                (signValue b ^ S.card * ρ ^ S.card *
                  fourierCoeff f S ^ 2) * (f x * monomial S x) by
            funext x
            ring]
          rw [← Finset.mul_expect]
          change signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S ^ 2 *
              fourierCoeff f S =
            signValue b ^ S.card * ρ ^ S.card * fourierCoeff f S ^ 3
          ring

/-- One random outcome of the noisy Håstad test. -/
structure HastadSeed (n : ℕ) where
  /-- First uniform query. -/
  x : {−1,1}^[n]
  /-- Second uniform query. -/
  y : {−1,1}^[n]
  /-- Random equation right-hand side. -/
  rhs : Sign
  /-- Noisy version of `rhs · (x ∘ y)`. -/
  noisyProduct : {−1,1}^[n]
  deriving Fintype

/-- Random-seed law of the `δ`-noisy Håstad test. -/
noncomputable def hastadSeedPMF {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : PMF (HastadSeed n) :=
  (uniformPMF {−1,1}^[n]).bind fun x ↦
    (uniformPMF {−1,1}^[n]).bind fun y ↦
      (uniformPMF Sign).bind fun b ↦
        (noiseKernel (1 - δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
          (scaledPointwiseProduct b x y)).map fun z ↦
            ⟨x, y, b, z⟩

/-- The three-query `δ`-noisy Håstad test. -/
noncomputable def hastadTester (n : ℕ) (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) : SignTester n where
  Seed := HastadSeed n
  seedFintype := inferInstance
  seedLaw := hastadSeedPMF δ hδ
  check seed :=
    { predicate := e3LinPredicate seed.rhs
      queries := ![seed.x, seed.y, seed.noisyProduct] }

/-- Acceptance probability of the noisy Håstad test under the amended real-valued semantics. -/
noncomputable def hastadAcceptanceProbability {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (f : BoundedCubeFunction n) : ℝ :=
  (hastadTester n δ hδ).acceptanceProbability f

/-- The operational tester semantics is the expected multilinear E3-Lin value. -/
theorem hastadAcceptanceProbability_eq_expect {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (f : BoundedCubeFunction n) :
    hastadAcceptanceProbability δ hδ f =
      𝔼 x, 𝔼 y, 𝔼 b : Sign,
        (1 + signValue b * f x * f y *
          noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y)) / 2 := by
  rw [hastadAcceptanceProbability, SignTester.acceptanceProbability, hastadTester,
    hastadSeedPMF, pmfExpectation_bind]
  simp_rw [← pmfExpectation_uniformPMF_eq_expect]
  apply congrArg
    (pmfExpectation (uniformPMF (SignCube n)))
  funext x
  rw [pmfExpectation_bind]
  apply congrArg
    (pmfExpectation (uniformPMF (SignCube n)))
  funext y
  rw [pmfExpectation_bind]
  apply congrArg (pmfExpectation (uniformPMF Sign))
  funext b
  rw [pmfExpectation_map]
  simp only [SignQueryCheck.randomizedValue]
  simp_rw [e3LinPredicate_randomizedValue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  change pmfExpectation _
      (fun z ↦ (1 + signValue b * f x * f y * f z) / 2) = _
  rw [show (fun z : SignCube n ↦
      (1 + signValue b * f x * f y * f z) / 2) =
      fun z ↦ (1 / 2 : ℝ) +
        (signValue b * f x * f y / 2) * f z by
          funext z
          ring]
  rw [pmfExpectation_add, pmfExpectation_const,
    pmfExpectation_const_mul, ← noiseOperator_apply_eq_pmfExpectation]
  ring

private theorem expect_signValue_eq_zero :
    (𝔼 b : Sign, signValue b) = 0 := by
  have hinvariant :
      (𝔼 b : Sign, signValue (b * (-1 : Sign))) =
        𝔼 b : Sign, signValue b := by
    apply Fintype.expect_equiv (Equiv.mulRight (-1 : Sign))
    intro b
    rfl
  rw [show (fun b : Sign ↦ signValue (b * (-1 : Sign))) =
      fun b ↦ -signValue b by
        funext b
        rcases Int.units_eq_one_or b with h | h <;>
          simp [h, signValue]] at hinvariant
  rw [Finset.expect_neg_distrib] at hinvariant
  linarith

/-- Averaging the random equation sign keeps exactly the odd Fourier levels. -/
private theorem expect_signValue_pow_succ (k : ℕ) :
    (𝔼 b : Sign, signValue b ^ (k + 1)) = if Odd k then 1 else 0 := by
  by_cases hk : Odd k
  · rw [if_pos hk]
    have heven : Even (k + 1) := hk.add_one
    rw [show (fun b : Sign ↦ signValue b ^ (k + 1)) = fun _ ↦ (1 : ℝ) by
      funext b
      rcases Int.units_eq_one_or b with hb | hb <;>
        simp [hb, signValue, heven.neg_one_pow]]
    exact Fintype.expect_const (1 : ℝ)
  · rw [if_neg hk]
    have heven : Even k := Nat.not_odd_iff_even.mp hk
    have hodd : Odd (k + 1) := heven.add_odd odd_one
    rw [show (fun b : Sign ↦ signValue b ^ (k + 1)) = signValue by
      funext b
      rcases Int.units_eq_one_or b with hb | hb <;>
        simp [hb, signValue, hodd.neg_one_pow]]
    exact expect_signValue_eq_zero

private theorem expect_expect_affine
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (c d : ℝ) (g : X → Y → ℝ) :
    Finset.expect Finset.univ (fun x : X ↦
      Finset.expect Finset.univ (fun y : Y ↦ c + d * g x y)) =
      c + d * Finset.expect Finset.univ (fun x : X ↦
        Finset.expect Finset.univ (fun y : Y ↦ g x y)) := by
  calc
    Finset.expect Finset.univ (fun x : X ↦
        Finset.expect Finset.univ (fun y : Y ↦ c + d * g x y)) =
        Finset.expect Finset.univ (fun x : X ↦
          c + d * Finset.expect Finset.univ (fun y : Y ↦ g x y)) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect]
    _ = c + d * Finset.expect Finset.univ (fun x : X ↦
        Finset.expect Finset.univ (fun y : Y ↦ g x y)) := by
      rw [Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect]

private theorem expect_signValue_mul_power (k : ℕ) (c : ℝ) :
    (𝔼 b : Sign, signValue b * (signValue b ^ k * c)) =
      if Odd k then c else 0 := by
  rw [show (fun b : Sign ↦ signValue b * (signValue b ^ k * c)) =
      fun b ↦ c * signValue b ^ (k + 1) by
        funext b
        rw [pow_succ]
        ring]
  rw [← Finset.mul_expect, expect_signValue_pow_succ]
  split_ifs <;> ring

/-- O'Donnell, equation (7.4): exact Fourier acceptance formula for the Håstad test. -/
theorem hastadAcceptanceProbability_eq_fourierSum {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (f : BoundedCubeFunction n) :
    hastadAcceptanceProbability δ hδ f =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        ∑ S with Odd S.card,
          (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 := by
  classical
  rw [hastadAcceptanceProbability_eq_expect]
  calc
    (𝔼 x, 𝔼 y, 𝔼 b : Sign,
        (1 + signValue b * f x * f y *
          noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y)) / 2) =
        𝔼 b : Sign, 𝔼 x, 𝔼 y,
          (1 + signValue b * f x * f y *
            noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y)) / 2 := by
      calc
        _ = 𝔼 x, 𝔼 b : Sign, 𝔼 y,
              (1 + signValue b * f x * f y *
                noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y)) / 2 := by
            apply Finset.expect_congr rfl
            intro x _
            exact Finset.expect_comm Finset.univ Finset.univ _
        _ = _ := Finset.expect_comm Finset.univ Finset.univ _
    _ = Finset.expect Finset.univ (fun b : Sign ↦
          (1 : ℝ) / 2 + (signValue b / 2) *
            (𝔼 x, 𝔼 y, f x * f y *
              noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y))) := by
      apply Finset.expect_congr rfl
      intro b _
      calc
        (𝔼 x, 𝔼 y,
            (1 + signValue b * f x * f y *
              noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y)) / 2) =
            Finset.expect Finset.univ (fun x ↦
              Finset.expect Finset.univ (fun y ↦
                (1 : ℝ) / 2 + (signValue b / 2) *
                  (f x * f y * noiseOperator (1 - δ) f.toFun
                    (scaledPointwiseProduct b x y)))) := by
          apply Finset.expect_congr rfl
          intro x _
          apply Finset.expect_congr rfl
          intro y _
          ring
        _ = _ := expect_expect_affine ((1 : ℝ) / 2) (signValue b / 2) _
    _ = (1 : ℝ) / 2 + (1 : ℝ) / 2 *
          (𝔼 b : Sign, signValue b *
            (𝔼 x, 𝔼 y, f x * f y *
              noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y))) := by
      rw [show (fun b : Sign ↦ (1 : ℝ) / 2 + (signValue b / 2) *
          (𝔼 x, 𝔼 y, f x * f y *
            noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y))) =
          fun b ↦ (1 : ℝ) / 2 + (1 : ℝ) / 2 *
            (signValue b *
              (𝔼 x, 𝔼 y, f x * f y *
                noiseOperator (1 - δ) f.toFun (scaledPointwiseProduct b x y))) by
            funext b
            ring]
      rw [Finset.expect_add_distrib, Fintype.expect_const,
        ← Finset.mul_expect]
    _ = (1 : ℝ) / 2 + (1 : ℝ) / 2 *
          (𝔼 b : Sign, signValue b *
            (∑ S, signValue b ^ S.card * (1 - δ) ^ S.card *
              fourierCoeff f.toFun S ^ 3)) := by
      congr 2
      apply Finset.expect_congr rfl
      intro b _
      rw [expect_hastadCore_eq_fourierSum]
    _ = (1 : ℝ) / 2 + (1 : ℝ) / 2 *
          (∑ S, if Odd S.card then
            (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 else 0) := by
      congr 2
      rw [show (fun b : Sign ↦ signValue b *
          (∑ S, signValue b ^ S.card * (1 - δ) ^ S.card *
            fourierCoeff f.toFun S ^ 3)) =
          fun b ↦ ∑ S, signValue b *
            (signValue b ^ S.card *
              ((1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3)) by
            funext b
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro S _
            ring]
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro S _
      exact expect_signValue_mul_power S.card
        ((1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3)
    _ = (1 : ℝ) / 2 + (1 : ℝ) / 2 *
          ∑ S with Odd S.card,
            (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 := by
      rw [Finset.sum_filter]

/-- The Odd BLR Test is the zero-noise Håstad test. -/
noncomputable def oddBLRTester (n : ℕ) : SignTester n :=
  hastadTester n 0 (by norm_num)

/-- Acceptance probability of the Odd BLR Test. -/
noncomputable def oddBLRAcceptanceProbability {n : ℕ}
    (f : BoundedCubeFunction n) : ℝ :=
  (oddBLRTester n).acceptanceProbability f

/-- The equality in O'Donnell, Proposition 7.46. -/
theorem oddBLRAcceptanceProbability_eq_fourierSum {n : ℕ}
    (f : BooleanFunction n) :
    oddBLRAcceptanceProbability (BoundedCubeFunction.ofBoolean f) =
      (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        ∑ S with Odd S.card, fourierCoeff f.toReal S ^ 3 := by
  change hastadAcceptanceProbability 0 _ (BoundedCubeFunction.ofBoolean f) = _
  rw [hastadAcceptanceProbability_eq_fourierSum]
  simp [BoundedCubeFunction.ofBoolean]

/-- Odd Fourier frequencies occurring in the Odd BLR formula. -/
def oddFourierFrequencies (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun S ↦ Odd S.card

theorem oddFourierFrequencies_nonempty (n : ℕ) (hn : 0 < n) :
    (oddFourierFrequencies n).Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  exact ⟨{i}, by simp [oddFourierFrequencies]⟩

/-- The maximum odd Fourier coefficient appearing in the printed Proposition 7.46. -/
noncomputable def oddFourierMaximum {n : ℕ} (hn : 0 < n)
    (f : BooleanFunction n) : ℝ :=
  let values := (oddFourierFrequencies n).image (fourierCoeff f.toReal)
  values.max' ((oddFourierFrequencies_nonempty n hn).image _)

/-- Corrected maximum for Proposition 7.46: the maximum of zero and all odd coefficients.

The inserted zero makes the empty-dimensional endpoint explicit and repairs the false printed
inequality when every odd coefficient is negative. -/
noncomputable def nonnegativeOddFourierMaximum {n : ℕ}
    (f : BooleanFunction n) : ℝ :=
  let values := insert 0 ((oddFourierFrequencies n).image (fourierCoeff f.toReal))
  values.max' (by simp [values])

theorem nonnegativeOddFourierMaximum_eq_max {n : ℕ} (hn : 0 < n)
    (f : BooleanFunction n) :
    nonnegativeOddFourierMaximum f = max 0 (oddFourierMaximum hn f) := by
  unfold nonnegativeOddFourierMaximum oddFourierMaximum
  rw [Finset.max'_insert]

theorem nonnegativeOddFourierMaximum_zero_le {n : ℕ}
    (f : BooleanFunction n) :
    0 ≤ nonnegativeOddFourierMaximum f := by
  unfold nonnegativeOddFourierMaximum
  exact Finset.le_max'
    (insert 0 ((oddFourierFrequencies n).image (fourierCoeff f.toReal)))
    (0 : ℝ) (by simp)

theorem fourierCoeff_le_nonnegativeOddFourierMaximum {n : ℕ}
    (f : BooleanFunction n) (S : Finset (Fin n)) (hS : Odd S.card) :
    fourierCoeff f.toReal S ≤ nonnegativeOddFourierMaximum f := by
  unfold nonnegativeOddFourierMaximum
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  exact ⟨S, by simp [oddFourierFrequencies, hS], rfl⟩

theorem nonnegativeOddFourierMaximum_dimension_zero
    (f : BooleanFunction 0) :
    nonnegativeOddFourierMaximum f = 0 := by
  have hfrequencies : oddFourierFrequencies 0 = ∅ := by
    ext S
    simp only [oddFourierFrequencies, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false]
    intro hS
    have hSempty : S = ∅ := by
      ext i
      exact Fin.elim0 i
    subst S
    exact Nat.not_odd_zero hS
  simp [nonnegativeOddFourierMaximum, hfrequencies]

/-- Corrected inequality accompanying Proposition 7.46.

The book's printed right-hand side omits `max 0`; that claim is false already in dimension two. -/
theorem oddBLRAcceptanceProbability_le_correctedMaximum {n : ℕ}
    (f : BooleanFunction n) :
    oddBLRAcceptanceProbability (BoundedCubeFunction.ofBoolean f) ≤
      (1 : ℝ) / 2 + (1 : ℝ) / 2 * nonnegativeOddFourierMaximum f := by
  classical
  rw [oddBLRAcceptanceProbability_eq_fourierSum]
  have hfiltered :
      (∑ S with Odd S.card, fourierCoeff f.toReal S ^ 2) ≤
        ∑ S, fourierCoeff f.toReal S ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun S _ _ ↦ sq_nonneg (fourierCoeff f.toReal S))
  have hsum :
      (∑ S with Odd S.card, fourierCoeff f.toReal S ^ 3) ≤
        nonnegativeOddFourierMaximum f := by
    calc
      (∑ S with Odd S.card, fourierCoeff f.toReal S ^ 3) ≤
          ∑ S with Odd S.card,
            nonnegativeOddFourierMaximum f * fourierCoeff f.toReal S ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        have hcoeff := fourierCoeff_le_nonnegativeOddFourierMaximum f S
          (Finset.mem_filter.mp hS).2
        calc
          fourierCoeff f.toReal S ^ 3 =
              fourierCoeff f.toReal S * fourierCoeff f.toReal S ^ 2 := by ring
          _ ≤ nonnegativeOddFourierMaximum f * fourierCoeff f.toReal S ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = nonnegativeOddFourierMaximum f *
          (∑ S with Odd S.card, fourierCoeff f.toReal S ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ nonnegativeOddFourierMaximum f *
          (∑ S, fourierCoeff f.toReal S ^ 2) :=
        mul_le_mul_of_nonneg_left hfiltered
          (nonnegativeOddFourierMaximum_zero_le f)
      _ = nonnegativeOddFourierMaximum f := by
        rw [sum_sq_fourierCoeff_eq_one, mul_one]
  linarith

/-! ### The erratum in the printed inequality of Proposition 7.46 -/

/-- The two-variable Boolean function which is `-1` only at the all-`+1` input. -/
def oddBLRBookBoundCounterexample : BooleanFunction 2 :=
  fun x ↦ -(orFunction 2 x)

theorem oddBLRBookBoundCounterexample_toReal :
    oddBLRBookBoundCounterexample.toReal = fun x ↦
      (1 - monomial {0} x - monomial {1} x - monomial {0, 1} x) / 2 := by
  funext x
  let a : Sign := x 0
  let b : Sign := x 1
  have hx : x = ![a, b] := by
    funext j
    fin_cases j <;> simp [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hx]
  rcases Int.units_eq_one_or a with h₀ | h₀ <;>
    rcases Int.units_eq_one_or b with h₁ | h₁ <;>
      norm_num [oddBLRBookBoundCounterexample, BooleanFunction.toReal,
        orFunction, h₀, h₁, signValue, monomial,
        Matrix.cons_val_zero, Matrix.cons_val_one]

theorem fourierCoeff_oddBLRBookBoundCounterexample (T : Finset (Fin 2)) :
    fourierCoeff oddBLRBookBoundCounterexample.toReal T =
      ((if T = ∅ then 1 else 0) -
        (if ({0} : Finset (Fin 2)) = T then 1 else 0) -
        (if ({1} : Finset (Fin 2)) = T then 1 else 0) -
        (if ({0, 1} : Finset (Fin 2)) = T then 1 else 0)) / 2 := by
  rw [oddBLRBookBoundCounterexample_toReal, fourierCoeff]
  calc
    (𝔼 x : SignCube 2,
        ((1 - monomial {0} x - monomial {1} x - monomial {0, 1} x) / 2) *
          monomial T x) =
        𝔼 x : SignCube 2,
          (monomial T x - monomial {0} x * monomial T x -
            monomial {1} x * monomial T x -
            monomial {0, 1} x * monomial T x) / 2 := by
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = ((𝔼 x : SignCube 2, monomial T x) -
          (𝔼 x : SignCube 2, monomial {0} x * monomial T x) -
          (𝔼 x : SignCube 2, monomial {1} x * monomial T x) -
          (𝔼 x : SignCube 2, monomial {0, 1} x * monomial T x)) / 2 := by
      rw [← Finset.expect_div, Finset.expect_sub_distrib,
        Finset.expect_sub_distrib, Finset.expect_sub_distrib]
    _ = _ := by
      rw [expect_monomial, expect_monomial_mul,
        expect_monomial_mul, expect_monomial_mul]

theorem fourierCoeff_oddBLRBookBoundCounterexample_zero :
    fourierCoeff oddBLRBookBoundCounterexample.toReal {(0 : Fin 2)} = -1 / 2 := by
  have hne : ({0, 1} : Finset (Fin 2)) ≠ {0} := by
    intro h
    have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by
      rw [← h]
      simp
    norm_num at hmem
  rw [fourierCoeff_oddBLRBookBoundCounterexample]
  simp [hne]

theorem fourierCoeff_oddBLRBookBoundCounterexample_one :
    fourierCoeff oddBLRBookBoundCounterexample.toReal {(1 : Fin 2)} = -1 / 2 := by
  have hne : ({0, 1} : Finset (Fin 2)) ≠ {1} := by
    intro h
    have hmem : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by
      rw [← h]
      simp
    norm_num at hmem
  rw [fourierCoeff_oddBLRBookBoundCounterexample]
  simp [hne]

private theorem oddFourierFrequencies_two :
    oddFourierFrequencies 2 =
      {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
  decide

theorem oddBLRBookBoundCounterexample_acceptance :
    oddBLRAcceptanceProbability
      (BoundedCubeFunction.ofBoolean oddBLRBookBoundCounterexample) = 3 / 8 := by
  rw [oddBLRAcceptanceProbability_eq_fourierSum]
  change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      (∑ S ∈ oddFourierFrequencies 2,
        fourierCoeff oddBLRBookBoundCounterexample.toReal S ^ 3) = 3 / 8
  rw [oddFourierFrequencies_two]
  simp [fourierCoeff_oddBLRBookBoundCounterexample_zero,
    fourierCoeff_oddBLRBookBoundCounterexample_one]
  norm_num

theorem oddBLRBookBoundCounterexample_oddMaximum :
    oddFourierMaximum (by norm_num : 0 < 2) oddBLRBookBoundCounterexample = -1 / 2 := by
  simp [oddFourierMaximum, oddFourierFrequencies_two,
    fourierCoeff_oddBLRBookBoundCounterexample_zero,
    fourierCoeff_oddBLRBookBoundCounterexample_one]

theorem oddBLRBookBoundCounterexample_printed_rhs :
    (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      oddFourierMaximum (by norm_num : 0 < 2) oddBLRBookBoundCounterexample = 1 / 4 := by
  rw [oddBLRBookBoundCounterexample_oddMaximum]
  norm_num

/-- Strict counterexample to the uncorrected inequality printed in Proposition 7.46. -/
theorem oddBLRBookBoundCounterexample_refutes_printed_inequality :
    (1 : ℝ) / 2 + (1 : ℝ) / 2 *
        oddFourierMaximum (by norm_num : 0 < 2) oddBLRBookBoundCounterexample <
      oddBLRAcceptanceProbability
        (BoundedCubeFunction.ofBoolean oddBLRBookBoundCounterexample) := by
  rw [oddBLRBookBoundCounterexample_acceptance,
    oddBLRBookBoundCounterexample_printed_rhs]
  norm_num

/-- O'Donnell, equation (7.5), exposed through the Chapter 6 stable-influence predicate. -/
theorem hasSmallStableInfluences_iff_equation_7_5 {n : ℕ}
    (ε : ℝ) (f : BoundedCubeFunction n) :
    HasSmallStableInfluences ε ε f.toFun ↔
      ∀ i, (∑ S with i ∈ S,
        (1 - ε) ^ (S.card - 1) * fourierCoeff f.toFun S ^ 2) ≤ ε := by
  rfl

/-- Parseval mass of a function bounded pointwise by one is at most one. -/
theorem BoundedCubeFunction.sum_sq_fourierCoeff_le_one {n : ℕ}
    (f : BoundedCubeFunction n) :
    ∑ S, fourierCoeff f.toFun S ^ 2 ≤ 1 := by
  rw [← parseval, uniformInner, RCLike.wInner_cWeight_eq_expect]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (SignCube n) := by
    exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ x, f x * f x ≤ ∑ _x : SignCube n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      have hx := f.mem_Icc x
      exact abs_le_one_iff_mul_self_le_one.mp (abs_le.mpr hx)
    _ = 1 * Fintype.card (SignCube n) := by simp

private theorem stableInfluence_term_le
    {n : ℕ} (f : SignCube n → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ρ ^ (S.card - 1) * fourierCoeff f S ^ 2 ≤ stableInfluence ρ f i := by
  rw [stableInfluence]
  exact Finset.single_le_sum
    (fun T _ ↦ mul_nonneg (pow_nonneg hρ (T.card - 1))
      (sq_nonneg (fourierCoeff f T)))
    (show S ∈ (Finset.univ.filter fun T : Finset (Fin n) ↦ i ∈ T) by
      simp [hi])

private theorem hastad_weighted_fourierCoeff_le_sqrt
    {n : ℕ} (δ ε : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hεδ : ε ≤ δ) (f : BoundedCubeFunction n)
    (hsmall : HasSmallStableInfluences ε ε f.toFun)
    (S : Finset (Fin n)) (hS : Odd S.card) :
    (1 - δ) ^ S.card * fourierCoeff f.toFun S ≤ Real.sqrt ε := by
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.mp (Odd.pos hS)
  have hρ₀ : 0 ≤ 1 - δ := by linarith [hδ.2]
  have hρ₁ : 1 - δ ≤ 1 := by linarith [hδ.1]
  have hσ₀ : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hρσ : 1 - δ ≤ 1 - ε := by linarith
  have hpowDrop :
      (1 - δ) ^ (2 * S.card) ≤ (1 - δ) ^ (S.card - 1) :=
    pow_le_pow_of_le_one hρ₀ hρ₁ (by omega)
  have hpowBase :
      (1 - δ) ^ (S.card - 1) ≤ (1 - ε) ^ (S.card - 1) :=
    pow_le_pow_left₀ hρ₀ hρσ _
  have hsquare :
      ((1 - δ) ^ S.card * fourierCoeff f.toFun S) ^ 2 ≤ ε := by
    calc
      ((1 - δ) ^ S.card * fourierCoeff f.toFun S) ^ 2 =
          (1 - δ) ^ (2 * S.card) * fourierCoeff f.toFun S ^ 2 := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega
      _ ≤ (1 - ε) ^ (S.card - 1) * fourierCoeff f.toFun S ^ 2 :=
        mul_le_mul_of_nonneg_right (hpowDrop.trans hpowBase) (sq_nonneg _)
      _ ≤ stableInfluence (1 - ε) f.toFun i :=
        stableInfluence_term_le f.toFun (1 - ε) hσ₀ S i hi
      _ ≤ ε := hsmall i
  exact (le_abs_self _).trans (Real.abs_le_sqrt hsquare)

/-- O'Donnell, equation (7.6): Håstad soundness under small stable influences. -/
theorem hastadAcceptanceProbability_le_half_add_half_sqrt
    {n : ℕ} (δ ε : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hεδ : ε ≤ δ) (f : BoundedCubeFunction n)
    (hsmall : HasSmallStableInfluences ε ε f.toFun) :
    hastadAcceptanceProbability δ hδ f ≤
      (1 : ℝ) / 2 + (1 : ℝ) / 2 * Real.sqrt ε := by
  classical
  rw [hastadAcceptanceProbability_eq_fourierSum]
  have hterm (S : Finset (Fin n)) (hS : Odd S.card) :
      (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 ≤
        Real.sqrt ε * fourierCoeff f.toFun S ^ 2 := by
    have hcoefficient :=
      hastad_weighted_fourierCoeff_le_sqrt δ ε hδ hε hεδ f hsmall S hS
    calc
      (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3 =
          ((1 - δ) ^ S.card * fourierCoeff f.toFun S) *
            fourierCoeff f.toFun S ^ 2 := by ring
      _ ≤ Real.sqrt ε * fourierCoeff f.toFun S ^ 2 :=
        mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg _)
  have hfiltered :
      (∑ S with Odd S.card, fourierCoeff f.toFun S ^ 2) ≤
        ∑ S, fourierCoeff f.toFun S ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun S _ _ ↦ sq_nonneg (fourierCoeff f.toFun S))
  have hsum :
      (∑ S with Odd S.card,
        (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3) ≤ Real.sqrt ε := by
    calc
      (∑ S with Odd S.card,
          (1 - δ) ^ S.card * fourierCoeff f.toFun S ^ 3) ≤
          ∑ S with Odd S.card,
            Real.sqrt ε * fourierCoeff f.toFun S ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        exact hterm S (Finset.mem_filter.mp hS).2
      _ = Real.sqrt ε *
          (∑ S with Odd S.card, fourierCoeff f.toFun S ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ Real.sqrt ε * (∑ S, fourierCoeff f.toFun S ^ 2) :=
        mul_le_mul_of_nonneg_left hfiltered (Real.sqrt_nonneg ε)
      _ ≤ Real.sqrt ε * 1 :=
        mul_le_mul_of_nonneg_left f.sum_sq_fourierCoeff_le_one (Real.sqrt_nonneg ε)
      _ = Real.sqrt ε := mul_one _
  linarith

/-- A dictator passes the `δ`-noisy Håstad test with probability `1 - δ / 2`. -/
theorem hastadAcceptanceProbability_dictator {n : ℕ} (δ : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    hastadAcceptanceProbability δ hδ
      (BoundedCubeFunction.ofBoolean (dictator i)) = 1 - δ / 2 := by
  rw [hastadAcceptanceProbability_eq_fourierSum]
  change (1 : ℝ) / 2 + (1 : ℝ) / 2 *
      (∑ S with Odd S.card,
        (1 - δ) ^ S.card * fourierCoeff (dictator i).toReal S ^ 3) = _
  have hdictator : (dictator i).toReal = monomial {i} := by
    funext x
    exact dictator_toReal_eq_monomial_singleton i x
  rw [hdictator]
  simp [fourierCoeff_monomial]
  ring

private theorem pmfExpectation_mem_Icc_zero_one
    {Ω : Type*} [Fintype Ω] (p : PMF Ω) (g : Ω → ℝ)
    (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    pmfExpectation p g ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold pmfExpectation
    exact Finset.sum_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hg x).1
  · calc
      pmfExpectation p g ≤ pmfExpectation p (fun _ ↦ (1 : ℝ)) := by
        unfold pmfExpectation
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (hg x).2 ENNReal.toReal_nonneg
      _ = 1 := pmfExpectation_const_one p

theorem SignPredicate.randomizedValue_mem_Icc
    (P : SignPredicate) (μ : Fin P.arity → ℝ)
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) :
    P.randomizedValue μ hμ ∈ Set.Icc (0 : ℝ) 1 := by
  apply pmfExpectation_mem_Icc_zero_one
  intro y
  split <;> simp

theorem SignQueryCheck.randomizedValue_mem_Icc {n : ℕ}
    (C : SignQueryCheck n) (f : BoundedCubeFunction n) :
    C.randomizedValue f ∈ Set.Icc (0 : ℝ) 1 :=
  C.predicate.randomizedValue_mem_Icc _ _

theorem SignTester.acceptanceProbability_mem_Icc {n : ℕ}
    (T : SignTester n) (f : BoundedCubeFunction n) :
    T.acceptanceProbability f ∈ Set.Icc (0 : ℝ) 1 := by
  apply pmfExpectation_mem_Icc_zero_one
  intro seed
  exact (T.check seed).randomizedValue_mem_Icc f

/-- Soundness error used for Theorem 7.42. -/
noncomputable def hastadSoundnessError (noise : ℝ) (ε : ℝ) : ℝ :=
  if ε ≤ noise then Real.sqrt ε / 2 else 1 / 2

theorem hastadSoundnessError_mem_Icc (noise ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    hastadSoundnessError noise ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [hastadSoundnessError]
  split_ifs
  · constructor
    · positivity
    · have hsqrt : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε.2
      linarith
  · norm_num

theorem hastadSoundnessError_tendsto_zero (noise : ℝ) (hnoise : 0 < noise) :
    Tendsto (hastadSoundnessError noise)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0) := by
  have hbase : Tendsto (fun ε : ℝ ↦ Real.sqrt ε / 2)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0) := by
    simpa using ((Real.continuous_sqrt.div_const 2).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  have hle : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi (0 : ℝ)), ε ≤ noise :=
    ((eventually_lt_nhds hnoise).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
  have heq : (fun ε : ℝ ↦ Real.sqrt ε / 2) =ᶠ[
      nhdsWithin 0 (Set.Ioi (0 : ℝ))] hastadSoundnessError noise := by
    filter_upwards [hle] with ε hε
    simp [hastadSoundnessError, hε]
  exact hbase.congr' heq

/-- The family of Håstad tests used in Theorem 7.42; the test noise is twice the theorem's
completeness-loss parameter. -/
noncomputable def hastadDictatorTestFamily (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ))
    (n : ℕ) (_hn : 0 < n) : SignTester n :=
  hastadTester n (2 * δ) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩

/-- O'Donnell, Theorem 7.42: the noisy Håstad family is a
`(1/2, 1-δ)` Dictator-vs.-No-Notables test using Max-E3-Lin predicates. -/
theorem hastad_dictatorVsNoNotables (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) :
    IsDictatorVsNoNotablesTest maxE3LinPredicates
      (1 / 2 : ℝ) (1 - δ) (hastadSoundnessError (2 * δ))
      (hastadDictatorTestFamily δ hδ) := by
  have hnoise : 2 * δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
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
    exact hastadSoundnessError_mem_Icc (2 * δ) ε hε
  · exact hastadSoundnessError_tendsto_zero (2 * δ) (by linarith [hδ.1])
  · intro n hn seed
    change e3LinPredicate seed.rhs ∈ Set.range e3LinPredicate
    exact ⟨seed.rhs, rfl⟩
  · intro n hn i
    change 1 - δ ≤ hastadAcceptanceProbability (2 * δ) _
      (BoundedCubeFunction.ofBoolean (dictator i))
    rw [hastadAcceptanceProbability_dictator]
    ring_nf
    exact le_rfl
  · intro n hn ε hε f hsmall
    change hastadAcceptanceProbability (2 * δ) _ f ≤
      (1 / 2 : ℝ) + hastadSoundnessError (2 * δ) ε
    by_cases hεnoise : ε ≤ 2 * δ
    · have hsound := hastadAcceptanceProbability_le_half_add_half_sqrt
          (2 * δ) ε hnoise hε hεnoise f hsmall
      rw [hastadSoundnessError, if_pos hεnoise]
      linarith
    · have hacc := SignTester.acceptanceProbability_mem_Icc
          (hastadTester n (2 * δ) hnoise) f
      change hastadAcceptanceProbability (2 * δ) hnoise f ∈
        Set.Icc (0 : ℝ) 1 at hacc
      rw [hastadSoundnessError, if_neg hεnoise]
      linarith [hacc.2]

end FABL
