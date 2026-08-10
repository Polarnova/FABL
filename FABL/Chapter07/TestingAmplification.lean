/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.TestingExercises
public import FABL.Chapter07.PCPPConstructions
public import FABL.Chapter07.HastadTests
public import FABL.Chapter04.Tribes

/-!
# Testing amplification and exercises

Book items: Exercises 7.1, 7.3, 7.4, 7.6, and 7.8.
-/

open Finset Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

@[expose] public section

namespace FABL

universe u v

variable {n m : ℕ}

/-! ## Exercise 7.1 -/

def repeatAllTranscriptAccept
    {Domain : Type u} {Codomain : Type v} {r k : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (seed : Fin k → T.Seed)
    (values : Fin (k * r) → Option Codomain) : Bool :=
  decide (∀ i, T.accept (seed i)
    (fun j ↦ values (finProdFinEquiv (i, j))) = true)

/-- Run `k` independent copies of a nonadaptive tester and accept only if every copy accepts.
The query slots are the explicit product `Fin k × Fin r ≃ Fin (k*r)`. -/
noncomputable def repeatAndFunctionTester
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r) (k : ℕ) :
    NonadaptiveFunctionTester Domain Codomain (k * r) where
  Seed := Fin k → T.Seed
  seedFintype := inferInstance
  distribution := independentProductPMF fun _ ↦ T.distribution
  queries seed slot :=
    let pair := finProdFinEquiv.symm slot
    T.queries (seed pair.1) pair.2
  accept := repeatAllTranscriptAccept T

private theorem repeatAndFunctionTester_componentTranscript
    {Domain : Type u} {Codomain : Type v} {r k : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) (seed : Fin k → T.Seed) (i : Fin k) :
    (fun j ↦ (repeatAndFunctionTester T k).transcript f seed
      (finProdFinEquiv (i, j))) = T.transcript f (seed i) := by
  funext j
  simp [repeatAndFunctionTester, NonadaptiveFunctionTester.transcript_apply]

/-- Independent repetition raises the original acceptance probability to the `k`th power. -/
theorem repeatAndFunctionTester_acceptanceProbability
    {Domain : Type u} {Codomain : Type v} {r k : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) :
    (repeatAndFunctionTester T k).acceptanceProbability f =
      T.acceptanceProbability f ^ k := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (independentProductPMF fun _ : Fin k ↦ T.distribution)
      (fun seed ↦ if repeatAllTranscriptAccept T seed
        ((repeatAndFunctionTester T k).transcript f seed) = true then 1 else 0) = _
  have hindicator (seed : Fin k → T.Seed) :
      (if repeatAllTranscriptAccept T seed
          ((repeatAndFunctionTester T k).transcript f seed) = true
        then (1 : ℝ) else 0) =
        ∏ i : Fin k,
          if T.accept (seed i) (T.transcript f (seed i)) = true then 1 else 0 := by
    simp only [repeatAllTranscriptAccept, decide_eq_true_eq]
    simp_rw [repeatAndFunctionTester_componentTranscript T f seed]
    by_cases hall : ∀ i, T.accept (seed i) (T.transcript f (seed i)) = true
    · simp [hall]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      symm
      apply (Finset.prod_eq_zero (Finset.mem_univ i))
      simp [hi]
  simp_rw [hindicator]
  calc
    pmfExpectation (independentProductPMF fun _ : Fin k ↦ T.distribution)
        (fun seed ↦ ∏ i : Fin k,
          if T.accept (seed i) (T.transcript f (seed i)) = true then 1 else 0) =
        ∏ _ : Fin k, T.acceptanceProbability f := by
      simpa [NonadaptiveFunctionTester.acceptanceProbability] using
        pmfExpectation_independentProductPMF_prod
          (ι := Fin k) (α := fun _ ↦ T.Seed)
          (fun _ : Fin k ↦ T.distribution)
          (fun _ s ↦ if T.accept s (T.transcript f s) = true then 1 else 0)
    _ = T.acceptanceProbability f ^ k := by simp

/-- The explicit number of repetitions used in Exercise 7.1. -/
noncomputable def amplificationRepetitions (rate ε δ : ℝ) : ℕ :=
  ⌈Real.log (1 / δ) / (rate * ε)⌉₊

/-- The ceiling choice has the advertised logarithmic query bound. -/
theorem amplificationRepetitions_queryBound
    {rate ε δ : ℝ} (hrate : 0 < rate) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (r : ℕ) :
    ((amplificationRepetitions rate ε δ * r : ℕ) : ℝ) ≤
      (Real.log (1 / δ) / (rate * ε) + 1) * r := by
  have hlog : 0 ≤ Real.log (1 / δ) := by
    apply Real.log_nonneg
    have hδone : δ ≤ 1 := hδ.2.trans (by norm_num)
    exact (one_le_div hδ.1).2 hδone
  have hquotient : 0 ≤ Real.log (1 / δ) / (rate * ε) :=
    div_nonneg hlog (mul_pos hrate hε).le
  have hceil : (amplificationRepetitions rate ε δ : ℝ) <
      Real.log (1 / δ) / (rate * ε) + 1 := by
    exact Nat.ceil_lt_add_one hquotient
  norm_num only [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right hceil.le (Nat.cast_nonneg r)

/-- Exercise 7.1: the explicit ceiling-log repetition accepts property members perfectly and
accepts every `ε`-far function with probability at most `δ`, using exactly `k*r` queries. -/
theorem repeatAndFunctionTester_amplifies
    {Domain : Type u} {Codomain : Type v}
    [Fintype Domain] [Nonempty Domain] [DecidableEq Codomain]
    {r : ℕ} (T : NonadaptiveFunctionTester Domain Codomain r)
    (P : (Domain → Codomain) → Prop) {rate ε δ : ℝ}
    (hT : IsLocalTester T P rate) (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    (∀ f, P f →
      (repeatAndFunctionTester T
        (amplificationRepetitions rate ε δ)).acceptanceProbability f = 1) ∧
      ∀ f, (∀ g, P g → IsFar ε f g) →
        (repeatAndFunctionTester T
          (amplificationRepetitions rate ε δ)).acceptanceProbability f ≤ δ := by
  constructor
  · intro f hf
    rw [repeatAndFunctionTester_acceptanceProbability, hT.2.1 f hf, one_pow]
  · intro f hfar
    let k := amplificationRepetitions rate ε δ
    have hεclosed : ε ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hε.1.le, hε.2.trans (by norm_num)⟩
    have hreject := hT.2.2 ε hεclosed f hfar
    rw [NonadaptiveFunctionTester.rejectionProbability] at hreject
    have haccept_nonneg := T.acceptanceProbability_nonneg f
    have hxpos : 0 < rate * ε := mul_pos hT.1 hε.1
    have honeSub : 0 ≤ 1 - rate * ε := by linarith
    have hpow : T.acceptanceProbability f ^ k ≤ (1 - rate * ε) ^ k :=
      pow_le_pow_left₀ haccept_nonneg (by linarith) k
    have hexpBase : 1 - rate * ε ≤ Real.exp (-(rate * ε)) :=
      Real.one_sub_le_exp_neg (rate * ε)
    have hpowExp : (1 - rate * ε) ^ k ≤
        (Real.exp (-(rate * ε))) ^ k :=
      pow_le_pow_left₀ honeSub hexpBase k
    have hk : Real.log (1 / δ) / (rate * ε) ≤ (k : ℝ) := by
      exact Nat.le_ceil _
    have hlogBound : Real.log (1 / δ) ≤ rate * ε * k := by
      simpa [mul_comm] using (div_le_iff₀ hxpos).mp hk
    have hexpBound : Real.exp (-(rate * ε * k)) ≤ δ := by
      rw [← Real.exp_log hδ.1]
      apply Real.exp_le_exp.mpr
      rw [show Real.log δ = -Real.log (1 / δ) by
        rw [one_div, Real.log_inv]; ring]
      linarith
    rw [repeatAndFunctionTester_acceptanceProbability]
    exact hpow.trans (hpowExp.trans (by
      calc
        Real.exp (-(rate * ε)) ^ k =
            Real.exp ((k : ℝ) * (-(rate * ε))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(rate * ε * k)) := by congr 1; ring
        _ ≤ δ := hexpBound))

/-- Acceptance probability one is equivalent to accepting every seed in the PMF support. -/
private theorem acceptanceProbability_eq_one_iff_support_amplification
    {Domain : Type u} {Alphabet : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Alphabet r) (f : Domain → Alphabet) :
    T.acceptanceProbability f = 1 ↔
      ∀ seed ∈ T.distribution.support, T.accepts f seed := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  constructor
  · intro hprob seed hseed
    by_contra hreject
    have hreject' : T.accept seed (T.transcript f seed) ≠ true := by
      simpa [NonadaptiveFunctionTester.accepts] using hreject
    have hweight : 0 < (T.distribution seed).toReal :=
      ENNReal.toReal_pos hseed (T.distribution.apply_ne_top seed)
    have hlt : T.acceptanceProbability f < 1 := by
      rw [NonadaptiveFunctionTester.acceptanceProbability]
      calc
        pmfExpectation T.distribution (fun seed ↦
            if T.accept seed (T.transcript f seed) = true then 1 else 0) <
            pmfExpectation T.distribution (fun _ ↦ 1) := by
          unfold pmfExpectation
          apply Finset.sum_lt_sum
          · intro x _
            change (T.distribution x).toReal *
                (if T.accept x (T.transcript f x) = true then 1 else 0) ≤
              (T.distribution x).toReal * 1
            by_cases hx : T.accept x (T.transcript f x) = true <;>
              simp [hx, ENNReal.toReal_nonneg]
          · exact ⟨seed, Finset.mem_univ seed, by simp [hreject', hweight]⟩
        _ = 1 := pmfExpectation_const_one T.distribution
    linarith
  · intro hsupport
    rw [NonadaptiveFunctionTester.acceptanceProbability]
    calc
      pmfExpectation T.distribution (fun seed ↦
          if T.accept seed (T.transcript f seed) = true then 1 else 0) =
          pmfExpectation T.distribution (fun _ ↦ 1) := by
        unfold pmfExpectation
        apply Finset.sum_congr rfl
        intro seed _
        by_cases hseed : seed ∈ T.distribution.support
        · have haccept := hsupport seed hseed
          rw [NonadaptiveFunctionTester.accepts] at haccept
          simp [haccept]
        · have hzero : T.distribution seed = 0 :=
            (T.distribution.apply_eq_zero_iff seed).2 hseed
          simp [hzero]
      _ = 1 := pmfExpectation_const_one T.distribution

/-! ## Exercise 7.3 -/

/-- Extend a length-`m` proof by the final parity bit `true`. -/
def extendProofWithFinalTrue (proof : Fin m → Bool) : Fin (m + 1) → Bool :=
  Fin.lastCases true proof

/-- Omit a query to the final proof coordinate, which Exercise 7.3 hardwires to `true`. -/
def omitFinalTrueProofQuery
    (query : Option (Sum (Fin (m + 2)) (Fin (m + 1)))) :
    Option (Sum (Fin (m + 2)) (Fin m)) :=
  match query with
  | none => none
  | some (Sum.inl i) => some (Sum.inl i)
  | some (Sum.inr j) => Fin.lastCases none (fun i ↦ some (Sum.inr i)) j

/-- Restore the hardwired `true` answer when simulating the original verifier. -/
def restoreFinalTrueProofValue
    (query : Option (Sum (Fin (m + 2)) (Fin (m + 1))))
    (value : Option Bool) : Option Bool :=
  match query with
  | some (Sum.inr j) => Fin.lastCases (some true) (fun _ ↦ value) j
  | _ => value

/-- Exercise 7.3's verifier removes the redundant final proof bit from Example 7.15. -/
@[reducible] noncomputable def oddWeightShortProofPCPPSystem (m : ℕ) :
    PCPPSystem Bool (m + 2) m 3 where
  verifier :=
    { Seed := (oddWeightPartialSumPCPPSystem m).verifier.Seed
      seedFintype := (oddWeightPartialSumPCPPSystem m).verifier.seedFintype
      distribution := (oddWeightPartialSumPCPPSystem m).verifier.distribution
      queries := fun seed j ↦ omitFinalTrueProofQuery
        ((oddWeightPartialSumPCPPSystem m).verifier.queries seed j)
      accept := fun seed values ↦
        (oddWeightPartialSumPCPPSystem m).verifier.accept seed fun j ↦
          restoreFinalTrueProofValue
            ((oddWeightPartialSumPCPPSystem m).verifier.queries seed j) (values j) }

/-- Omitting and restoring an old proof query returns the extended proof value. -/
private theorem restoreFinalTrueProofValue_omit_proof
    (w : Fin (m + 2) → Bool) (proof : Fin m → Bool) (k : Fin (m + 1)) :
    restoreFinalTrueProofValue (some (Sum.inr k))
        ((omitFinalTrueProofQuery (some (Sum.inr k))).map
          (inputProofWord w proof)) =
      some (extendProofWithFinalTrue proof k) := by
  cases k using Fin.lastCases <;>
    simp [restoreFinalTrueProofValue, omitFinalTrueProofQuery,
      extendProofWithFinalTrue, inputProofWord]

/-- The shortened transcript simulates the original transcript with a final `true` proof bit. -/
private theorem oddWeightShortProofPCPPSystem_transcript
    (w : Fin (m + 2) → Bool) (proof : Fin m → Bool)
    (seed : (oddWeightShortProofPCPPSystem m).verifier.Seed) :
    (fun j ↦ restoreFinalTrueProofValue
      ((oddWeightPartialSumPCPPSystem m).verifier.queries seed j)
      ((oddWeightShortProofPCPPSystem m).verifier.transcript
        (inputProofWord w proof) seed j)) =
      (oddWeightPartialSumPCPPSystem m).verifier.transcript
        (inputProofWord w (extendProofWithFinalTrue proof)) seed := by
  funext j
  rcases seed with seed | k
  · cases seed
    · fin_cases j <;>
        simp [NonadaptiveFunctionTester.transcript_apply,
          oddWeightShortProofPCPPSystem, oddWeightPartialSumPCPPSystem,
          omitFinalTrueProofQuery, restoreFinalTrueProofValue,
          extendProofWithFinalTrue, inputProofWord]
      simpa [restoreFinalTrueProofValue, omitFinalTrueProofQuery,
        extendProofWithFinalTrue, inputProofWord] using
          (restoreFinalTrueProofValue_omit_proof w proof (0 : Fin (m + 1)))
    · fin_cases j <;>
        simp [NonadaptiveFunctionTester.transcript_apply,
          oddWeightShortProofPCPPSystem, oddWeightPartialSumPCPPSystem,
          omitFinalTrueProofQuery, restoreFinalTrueProofValue,
          extendProofWithFinalTrue, inputProofWord]
  · fin_cases j
    · simpa [NonadaptiveFunctionTester.transcript_apply,
        oddWeightShortProofPCPPSystem, oddWeightPartialSumPCPPSystem,
        inputProofWord] using
        (restoreFinalTrueProofValue_omit_proof w proof k.castSucc)
    · simp [NonadaptiveFunctionTester.transcript_apply,
        oddWeightShortProofPCPPSystem, oddWeightPartialSumPCPPSystem,
        omitFinalTrueProofQuery, restoreFinalTrueProofValue,
        inputProofWord]
    · simpa [NonadaptiveFunctionTester.transcript_apply,
        oddWeightShortProofPCPPSystem, oddWeightPartialSumPCPPSystem,
        inputProofWord] using
        (restoreFinalTrueProofValue_omit_proof w proof k.succ)

/-- Removing the final proof bit preserves the verifier's acceptance probability. -/
theorem oddWeightShortProofPCPPSystem_acceptanceProbability
    (w : Fin (m + 2) → Bool) (proof : Fin m → Bool) :
    (oddWeightShortProofPCPPSystem m).acceptanceProbability w proof =
      (oddWeightPartialSumPCPPSystem m).acceptanceProbability w
        (extendProofWithFinalTrue proof) := by
  rw [PCPPSystem.acceptanceProbability, PCPPSystem.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  apply congrArg
    (pmfExpectation (oddWeightPartialSumPCPPSystem m).verifier.distribution)
  funext seed
  change (if (oddWeightPartialSumPCPPSystem m).verifier.accept seed
      (fun j ↦ restoreFinalTrueProofValue
        ((oddWeightPartialSumPCPPSystem m).verifier.queries seed j)
        ((oddWeightShortProofPCPPSystem m).verifier.transcript
          (inputProofWord w proof) seed j)) = true then 1 else 0) = _
  rw [oddWeightShortProofPCPPSystem_transcript]

/-- Removing the final proof bit also preserves rejection probability. -/
theorem oddWeightShortProofPCPPSystem_rejectionProbability
    (w : Fin (m + 2) → Bool) (proof : Fin m → Bool) :
    (oddWeightShortProofPCPPSystem m).rejectionProbability w proof =
      (oddWeightPartialSumPCPPSystem m).rejectionProbability w
        (extendProofWithFinalTrue proof) := by
  rw [PCPPSystem.rejectionProbability, PCPPSystem.rejectionProbability,
    oddWeightShortProofPCPPSystem_acceptanceProbability]

/-- A perfectly accepted Example 7.15 proof has final bit `true`. -/
private theorem finalProofBit_eq_true_of_acceptanceProbability_eq_one
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool)
    (haccept : (oddWeightPartialSumPCPPSystem m).acceptanceProbability w proof = 1) :
    proof (Fin.last m) = true := by
  have hsupport :=
    (acceptanceProbability_eq_one_iff_support_amplification
      (oddWeightPartialSumPCPPSystem m).verifier
      (inputProofWord w proof)).mp haccept
  have hfinal := hsupport (Sum.inl true) (by
    change Sum.inl true ∈
      (oddWeightPartialSumPCPPSystem m).verifier.distribution.support
    rw [PMF.mem_support_iff, show
      (oddWeightPartialSumPCPPSystem m).verifier.distribution =
        uniformPMF (OddWeightPartialSumCheckSeed m) by rfl]
    rw [uniformPMF, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  rw [NonadaptiveFunctionTester.accepts] at hfinal
  simp [NonadaptiveFunctionTester.transcript, oddWeightPartialSumTranscriptAccept,
    inputProofWord] at hfinal
  apply pcppBoolF₂Equiv.injective
  simpa using hfinal

/-- Every length-`m+1` proof ending in `true` is the extension of its first `m` bits. -/
private theorem extendProofWithFinalTrue_init
    (proof : Fin (m + 1) → Bool) (hlast : proof (Fin.last m) = true) :
    extendProofWithFinalTrue (fun i ↦ proof i.castSucc) = proof := by
  funext i
  cases i using Fin.lastCases with
  | last => simpa [extendProofWithFinalTrue] using hlast.symm
  | cast i => simp [extendProofWithFinalTrue]

/-- Exercise 7.3: for every `n = m+2 ≥ 2`, odd weight has a three-query PCPP whose
proof length is exactly `m = n-2`. -/
theorem oddWeightShortProofPCPPSystem_isPCPP (m : ℕ) :
    IsPCPP (oddWeightShortProofPCPPSystem m) IsOddWeightString 1 := by
  have hold := oddWeightPartialSumPCPPSystem_isPCPP m
  refine ⟨hold.1, ?_, ?_⟩
  · intro w hw
    obtain ⟨proof, hproof⟩ := hold.2.1 w hw
    let shortProof : Fin m → Bool := fun i ↦ proof i.castSucc
    have hlast :=
      finalProofBit_eq_true_of_acceptanceProbability_eq_one w proof hproof
    have hext : extendProofWithFinalTrue shortProof = proof :=
      extendProofWithFinalTrue_init proof hlast
    refine ⟨shortProof, ?_⟩
    rw [oddWeightShortProofPCPPSystem_acceptanceProbability, hext]
    exact hproof
  · intro ε hε w hfar proof
    have hsound := hold.2.2 ε hε w hfar (extendProofWithFinalTrue proof)
    rwa [← oddWeightShortProofPCPPSystem_rejectionProbability] at hsound

/-! ## Exercise 7.4 -/

/-- Relative distance of a Boolean string from the two constant strings. -/
noncomputable def allEqualStringDistance [NeZero n] (w : Fin n → Bool) : ℝ :=
  min (uniformProbability fun i ↦ w i = false)
    (uniformProbability fun i ↦ w i = true)

/-- The all-equal tester rejects a string at distance `ε` with the exact probability
`1/2 - (1/2)(1 - 2ε)^2`. -/
theorem allEqualStringTester_rejectionProbability_eq_distanceFormula [NeZero n]
    (w : Fin n → Bool) :
    (allEqualStringTester n).rejectionProbability w =
      1 / 2 - 1 / 2 * (1 - 2 * allEqualStringDistance w) ^ 2 := by
  let p := uniformProbability fun i ↦ w i = false
  let q := uniformProbability fun i ↦ w i = true
  have hpq : p + q = 1 := uniformProbability_bool_false_add_true w
  rw [allEqualStringTester_rejectionProbability_eq]
  change 2 * p * q = 1 / 2 - 1 / 2 * (1 - 2 * min p q) ^ 2
  rcases le_total p q with hpqOrder | hqpOrder
  · rw [min_eq_left hpqOrder]
    nlinarith
  · rw [min_eq_right hqpOrder]
    nlinarith

/-- Exercise 7.4: the exact rejection probability of the all-equal tester is at least the
relative distance from the all-equal property. -/
theorem allEqualStringDistance_le_rejectionProbability [NeZero n]
    (w : Fin n → Bool) :
    allEqualStringDistance w ≤
      (allEqualStringTester n).rejectionProbability w := by
  let p := uniformProbability fun i ↦ w i = false
  let q := uniformProbability fun i ↦ w i = true
  have hpq : p + q = 1 := uniformProbability_bool_false_add_true w
  have hp : 0 ≤ p := by
    unfold p uniformProbability
    positivity
  have hq : 0 ≤ q := by
    unfold q uniformProbability
    positivity
  rw [allEqualStringTester_rejectionProbability_eq]
  change min p q ≤ 2 * p * q
  rcases le_total p q with hpqOrder | hqpOrder
  · rw [min_eq_left hpqOrder]
    have : 1 / 2 ≤ q := by linarith
    nlinarith
  · rw [min_eq_right hqpOrder]
    have : 1 / 2 ≤ p := by linarith
    nlinarith

/-! ## Exercise 7.6 -/

/-- Embed a smaller majority into the first `n'` coordinates of the `n`-cube. -/
noncomputable def embeddedMajority (n' n : ℕ) (h : n' ≤ n) : BooleanFunction n :=
  fun x ↦ majority n' fun i ↦ x (Fin.castLE h i)

/-- The coordinates at which an input agrees with its majority value. -/
private noncomputable def majorityAgreementCoordinates
    {d : ℕ} (x : SignCube d) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ x i = majority d x

/-- On an odd-dimensional cube, strictly more than half of the coordinates agree with majority. -/
private theorem majorityAgreementCoordinates_card
    {d : ℕ} (hd : Odd d) (x : SignCube d) :
    d < 2 * (majorityAgreementCoordinates x).card := by
  classical
  let s : ℝ := ∑ i, signValue (x i)
  have hsne : s ≠ 0 := by
    simpa [s] using sum_signValue_ne_zero_of_odd hd x
  by_cases hs : 0 ≤ s
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hsne)
    have hmajority : majority d x = 1 := by
      simp [majority, s, thresholdSign_of_nonneg hs]
    have hagreement :
        majorityAgreementCoordinates x = positiveCoordinateSet x := by
      ext i
      simp [majorityAgreementCoordinates, positiveCoordinateSet, hmajority]
    rw [hagreement]
    change d < 2 * positiveCoordinateCount x
    have hreal : (d : ℝ) < 2 * positiveCoordinateCount x := by
      dsimp [s] at hspos
      rw [sum_signValue_eq_two_mul_positiveCoordinateCount_sub] at hspos
      linarith
    exact_mod_cast hreal
  · have hsneg : s < 0 := lt_of_not_ge hs
    have hmajority : majority d x = -1 := by
      simp [majority, s, thresholdSign_of_neg hsneg]
    have hagreement : majorityAgreementCoordinates x =
        Finset.univ.filter fun i ↦ ¬ x i = 1 := by
      ext i
      simp only [majorityAgreementCoordinates, Finset.mem_filter,
        Finset.mem_univ, true_and, hmajority]
      rcases Int.units_eq_one_or (x i) with hi | hi <;> simp [hi]
    have hpartition : positiveCoordinateCount x +
        (majorityAgreementCoordinates x).card = d := by
      rw [hagreement]
      simpa [positiveCoordinateCount, positiveCoordinateSet] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin d))) (fun i ↦ x i = 1))
    have hreal : 2 * (positiveCoordinateCount x : ℝ) < d := by
      dsimp [s] at hsneg
      rw [sum_signValue_eq_two_mul_positiveCoordinateCount_sub] at hsneg
      linarith
    have hcount : 2 * positiveCoordinateCount x < d := by
      exact_mod_cast hreal
    omega

/-- Two odd-majority outcomes share a coordinate on which both inputs agree with their outcome. -/
private theorem exists_common_majorityAgreementCoordinate
    {d n : ℕ} (hd : Odd d) (h : d ≤ n) (x y : SignCube n) :
    ∃ i : Fin d,
      x (Fin.castLE h i) = majority d (fun j ↦ x (Fin.castLE h j)) ∧
        y (Fin.castLE h i) = majority d (fun j ↦ y (Fin.castLE h j)) := by
  classical
  let x' : SignCube d := fun i ↦ x (Fin.castLE h i)
  let y' : SignCube d := fun i ↦ y (Fin.castLE h i)
  have hxcard := majorityAgreementCoordinates_card hd x'
  have hycard := majorityAgreementCoordinates_card hd y'
  have hsum : d < (majorityAgreementCoordinates x').card +
      (majorityAgreementCoordinates y').card := by omega
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := (Finset.univ : Finset (Fin d)))
    (t := majorityAgreementCoordinates x')
    (u := majorityAgreementCoordinates y')
    (Finset.subset_univ _) (Finset.subset_univ _)
    (by simpa using hsum)
  refine ⟨i, ?_, ?_⟩
  · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
  · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2

/-- On every seed, the two-query transcript of an embedded odd majority is a dictator
transcript for some embedded coordinate. -/
private theorem twoQuery_embeddedMajority_transcript_eq_dictator
    (T : NonadaptiveFunctionTester (SignCube n) Sign 2)
    {d : ℕ} (hd : Odd d) (h : d ≤ n) (seed : T.Seed) :
    ∃ i : Fin n, T.transcript (embeddedMajority d n h) seed =
      T.transcript (dictator i) seed := by
  let defaultInput : SignCube n := fun _ ↦ 1
  let x : SignCube n := (T.queries seed 0).getD defaultInput
  let y : SignCube n := (T.queries seed 1).getD defaultInput
  obtain ⟨i, hxi, hyi⟩ := exists_common_majorityAgreementCoordinate hd h x y
  refine ⟨Fin.castLE h i, ?_⟩
  funext j
  fin_cases j
  · cases hquery : T.queries seed 0 with
    | none => simp [NonadaptiveFunctionTester.transcript_apply, hquery]
    | some q =>
        have hi : q (Fin.castLE h i) = embeddedMajority d n h q := by
          simpa [x, hquery, embeddedMajority] using hxi
        simp [NonadaptiveFunctionTester.transcript_apply, hquery, dictator, hi]
  · cases hquery : T.queries seed 1 with
    | none => simp [NonadaptiveFunctionTester.transcript_apply, hquery]
    | some q =>
        have hi : q (Fin.castLE h i) = embeddedMajority d n h q := by
          simpa [y, hquery, embeddedMajority] using hyi
        simp [NonadaptiveFunctionTester.transcript_apply, hquery, dictator, hi]

/-- Exercise 7.6: every two-query tester with perfect dictator completeness also accepts every
odd majority embedded in the tested cube. -/
theorem twoQueryTester_accepts_embeddedOddMajority
    (T : NonadaptiveFunctionTester (SignCube n) Sign 2)
    (hcomplete : ∀ i : Fin n, T.acceptanceProbability (dictator i) = 1)
    {d : ℕ} (hd : Odd d) (h : d ≤ n) :
    T.acceptanceProbability (embeddedMajority d n h) = 1 := by
  rw [acceptanceProbability_eq_one_iff_support_amplification]
  intro seed hseed
  obtain ⟨i, htranscript⟩ :=
    twoQuery_embeddedMajority_transcript_eq_dictator T hd h seed
  have hi :=
    (acceptanceProbability_eq_one_iff_support_amplification T (dictator i)).mp
      (hcomplete i) seed hseed
  rw [NonadaptiveFunctionTester.accepts] at hi ⊢
  simpa [htranscript] using hi

/-! ## Exercise 7.8 -/

/-- Boolean AND on signs, in the book's convention `-1 = True`. -/
def signAnd (a b : Sign) : Sign :=
  if a = -1 ∧ b = -1 then -1 else 1

/-- Coordinatewise AND of two sign-cube inputs. -/
def signCubeAnd (x y : SignCube n) : SignCube n :=
  fun i ↦ signAnd (x i) (y i)

def signAndTranscriptAccept (values : Fin 3 → Option Sign) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide (signAnd a b = c)
  | _, _, _ => false

/-- Exercise 7.8's three-query AND test. -/
@[reducible] noncomputable def signAndFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 where
  Seed := SignCube n × SignCube n
  seedFintype := inferInstance
  distribution := uniformPMF (SignCube n × SignCube n)
  queries seed := ![some seed.1, some seed.2, some (signCubeAnd seed.1 seed.2)]
  accept _ := signAndTranscriptAccept

/-- Operational semantics of the AND test as a double uniform expectation. -/
theorem signAndFunctionTester_acceptanceProbability (f : BooleanFunction n) :
    (signAndFunctionTester n).acceptanceProbability f =
      𝔼 x : SignCube n, 𝔼 y : SignCube n,
        if signAnd (f x) (f y) = f (signCubeAnd x y) then (1 : ℝ) else 0 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (signAndFunctionTester n).distribution =
    uniformPMF (signAndFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [signAndFunctionTester, signAndTranscriptAccept]
  simp only [NonadaptiveFunctionTester.transcript_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The AND-predicate indicator as a multilinear expression in its three sign inputs. -/
private theorem signAnd_indicator (a b c : Sign) :
    (if signAnd a b = c then (1 : ℝ) else 0) =
      (2 + signValue c + signValue a * signValue c +
          signValue b * signValue c -
            signValue a * signValue b * signValue c) / 4 := by
  rcases Int.units_eq_one_or a with ha | ha <;>
    rcases Int.units_eq_one_or b with hb | hb <;>
      rcases Int.units_eq_one_or c with hc | hc <;>
        norm_num [ha, hb, hc, signAnd, signValue]

/-- Uniform independent coordinates factor a product of two-input observables. -/
private theorem expect_pair_prod_finArrow
    {d : ℕ} (g : Fin d → Sign → Sign → ℝ) :
    (𝔼 x : SignCube d, 𝔼 y : SignCube d, ∏ i, g i (x i) (y i)) =
      ∏ i : Fin d, 𝔼 a : Sign, 𝔼 b : Sign, g i a b := by
  calc
    (𝔼 x : SignCube d, 𝔼 y : SignCube d, ∏ i, g i (x i) (y i)) =
        𝔼 x : SignCube d, ∏ i : Fin d, 𝔼 b : Sign, g i (x i) b := by
      apply Finset.expect_congr rfl
      intro x _
      exact expect_prod_finArrow Sign d (fun i b ↦ g i (x i) b)
    _ = ∏ i : Fin d, 𝔼 a : Sign, 𝔼 b : Sign, g i a b :=
      expect_prod_finArrow Sign d
        (fun i a ↦ 𝔼 b : Sign, g i a b)

/-- A subset product of a coordinate observable has the corresponding power moment. -/
private theorem expect_subset_pair_product
    {d : ℕ} (S : Finset (Fin d)) (g : Sign → Sign → ℝ) (c : ℝ)
    (hg : (𝔼 a : Sign, 𝔼 b : Sign, g a b) = c) :
    (𝔼 x : SignCube d, 𝔼 y : SignCube d,
      ∏ i ∈ S, g (x i) (y i)) = c ^ S.card := by
  classical
  rw [show (fun x : SignCube d ↦
      𝔼 y : SignCube d, ∏ i ∈ S, g (x i) (y i)) =
      fun x ↦ 𝔼 y : SignCube d,
        ∏ i : Fin d, if i ∈ S then g (x i) (y i) else 1 by
    funext x
    apply congrArg
      (fun q : SignCube d → ℝ ↦ 𝔼 y : SignCube d, q y)
    funext y
    simp]
  calc
    (𝔼 x : SignCube d, 𝔼 y : SignCube d,
        ∏ i : Fin d, if i ∈ S then g (x i) (y i) else 1) =
        ∏ i : Fin d, 𝔼 a : Sign, 𝔼 b : Sign,
          if i ∈ S then g a b else 1 :=
      expect_pair_prod_finArrow
        (fun i a b ↦ if i ∈ S then g a b else 1)
    _ = ∏ i : Fin d, if i ∈ S then c else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, if_pos]
        exact hg
      · simp only [hi, if_false]
        simp
    _ = c ^ S.card := by simp

/-- The coordinate AND sign has mean `1/2`. -/
private theorem expect_signAnd :
    (𝔼 a : Sign, 𝔼 b : Sign, signValue (signAnd a b)) = 1 / 2 := by
  norm_num [Fintype.expect_eq_sum_div_card, Finset.expect, signAnd, signValue, Sign]

/-- Multiplying coordinate AND by its first input still has mean `1/2`. -/
private theorem expect_signValue_mul_signAnd :
    (𝔼 a : Sign, 𝔼 b : Sign,
      signValue a * signValue (signAnd a b)) = 1 / 2 := by
  norm_num [Fintype.expect_eq_sum_div_card, Finset.expect, signAnd, signValue, Sign]

/-- Multiplying coordinate AND by its second input still has mean `1/2`. -/
private theorem expect_signValue_second_mul_signAnd :
    (𝔼 a : Sign, 𝔼 b : Sign,
      signValue b * signValue (signAnd a b)) = 1 / 2 := by
  norm_num [Fintype.expect_eq_sum_div_card, Finset.expect, signAnd, signValue, Sign]

/-- The product of both inputs and coordinate AND has mean `-1/2`. -/
private theorem expect_signValue_mul_signValue_mul_signAnd :
    (𝔼 a : Sign, 𝔼 b : Sign,
      signValue a * signValue b * signValue (signAnd a b)) = -1 / 2 := by
  norm_num [Fintype.expect_eq_sum_div_card, Finset.expect, signAnd, signValue, Sign]

/-- The parity of a coordinatewise AND has moment `(1/2)^|S|`. -/
private theorem expect_parity_signCubeAnd (S : Finset (Fin n)) :
    (𝔼 x : SignCube n, 𝔼 y : SignCube n,
      signValue (parityFunction S (signCubeAnd x y))) =
        (1 / 2 : ℝ) ^ S.card := by
  simpa [parityFunction, signCubeAnd, signValue] using
    expect_subset_pair_product S
      (fun a b ↦ signValue (signAnd a b)) (1 / 2 : ℝ) expect_signAnd

/-- The product of a parity and the parity of coordinatewise AND has moment `(1/2)^|S|`. -/
private theorem expect_parity_mul_parity_signCubeAnd_first
    (S : Finset (Fin n)) :
    (𝔼 x : SignCube n, 𝔼 y : SignCube n,
      signValue (parityFunction S x) *
        signValue (parityFunction S (signCubeAnd x y))) =
          (1 / 2 : ℝ) ^ S.card := by
  have hparity (z : SignCube n) :
      signValue (parityFunction S z) = ∏ i ∈ S, signValue (z i) := by
    exact congrFun (parityFunction_toReal S) z
  simp_rw [hparity, signCubeAnd, ← Finset.prod_mul_distrib]
  exact expect_subset_pair_product S
    (fun a b ↦ signValue a * signValue (signAnd a b)) (1 / 2 : ℝ)
    expect_signValue_mul_signAnd

/-- The symmetric second-input parity/AND-parity moment is `(1/2)^|S|`. -/
private theorem expect_parity_mul_parity_signCubeAnd_second
    (S : Finset (Fin n)) :
    (𝔼 x : SignCube n, 𝔼 y : SignCube n,
      signValue (parityFunction S y) *
        signValue (parityFunction S (signCubeAnd x y))) =
          (1 / 2 : ℝ) ^ S.card := by
  have hparity (z : SignCube n) :
      signValue (parityFunction S z) = ∏ i ∈ S, signValue (z i) := by
    exact congrFun (parityFunction_toReal S) z
  simp_rw [hparity, signCubeAnd, ← Finset.prod_mul_distrib]
  exact expect_subset_pair_product S
    (fun a b ↦ signValue b * signValue (signAnd a b)) (1 / 2 : ℝ)
    expect_signValue_second_mul_signAnd

/-- The product of both input parities and their AND-parity has moment `(-1/2)^|S|`. -/
private theorem expect_parity_mul_parity_mul_parity_signCubeAnd
    (S : Finset (Fin n)) :
    (𝔼 x : SignCube n, 𝔼 y : SignCube n,
      signValue (parityFunction S x) * signValue (parityFunction S y) *
        signValue (parityFunction S (signCubeAnd x y))) =
          (-1 / 2 : ℝ) ^ S.card := by
  have hparity (z : SignCube n) :
      signValue (parityFunction S z) = ∏ i ∈ S, signValue (z i) := by
    exact congrFun (parityFunction_toReal S) z
  simp_rw [hparity, signCubeAnd, ← Finset.prod_mul_distrib]
  exact expect_subset_pair_product S
    (fun a b ↦ signValue a * signValue b * signValue (signAnd a b))
    (-1 / 2 : ℝ) expect_signValue_mul_signValue_mul_signAnd

/-- The exact acceptance probability `p_k` from Exercise 7.8(a). -/
noncomputable def parityAndAcceptanceProbability (k : ℕ) : ℝ :=
  1 / 2 + (3 / 4 - 1 / 4 * (-1 : ℝ) ^ k) * ((2 : ℝ) ^ k)⁻¹

/-- Exercise 7.8(a): the AND test accepts a parity on `S` with probability
`p_|S| = 1/2 + (3/4 - (1/4)(-1)^|S|) 2^{-|S|}`. -/
theorem signAndFunctionTester_parity_acceptanceProbability
    (S : Finset (Fin n)) :
    (signAndFunctionTester n).acceptanceProbability (parityFunction S) =
      parityAndAcceptanceProbability S.card := by
  rw [signAndFunctionTester_acceptanceProbability]
  have hlinear (x y : SignCube n) :
      (2 + signValue (parityFunction S (signCubeAnd x y)) +
            signValue (parityFunction S x) *
              signValue (parityFunction S (signCubeAnd x y)) +
            signValue (parityFunction S y) *
              signValue (parityFunction S (signCubeAnd x y)) -
            signValue (parityFunction S x) * signValue (parityFunction S y) *
              signValue (parityFunction S (signCubeAnd x y))) / 4 =
          1 / 2 + signValue (parityFunction S (signCubeAnd x y)) / 4 +
            (signValue (parityFunction S x) *
              signValue (parityFunction S (signCubeAnd x y))) / 4 +
            (signValue (parityFunction S y) *
              signValue (parityFunction S (signCubeAnd x y))) / 4 -
            (signValue (parityFunction S x) * signValue (parityFunction S y) *
              signValue (parityFunction S (signCubeAnd x y))) / 4 := by
    ring
  calc
    (𝔼 x : SignCube n, 𝔼 y : SignCube n,
        if signAnd (parityFunction S x) (parityFunction S y) =
            parityFunction S (signCubeAnd x y) then (1 : ℝ) else 0) =
        𝔼 x : SignCube n, 𝔼 y : SignCube n,
          (2 + signValue (parityFunction S (signCubeAnd x y)) +
              signValue (parityFunction S x) *
                signValue (parityFunction S (signCubeAnd x y)) +
              signValue (parityFunction S y) *
                signValue (parityFunction S (signCubeAnd x y)) -
              signValue (parityFunction S x) * signValue (parityFunction S y) *
                signValue (parityFunction S (signCubeAnd x y))) / 4 := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      exact signAnd_indicator _ _ _
    _ = 1 / 2 + (1 / 2 : ℝ) ^ S.card / 4 +
          (1 / 2 : ℝ) ^ S.card / 4 +
          (1 / 2 : ℝ) ^ S.card / 4 -
          (-1 / 2 : ℝ) ^ S.card / 4 := by
      simp_rw [hlinear]
      simp_rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
        ← Finset.expect_div]
      rw [expect_parity_signCubeAnd,
        expect_parity_mul_parity_signCubeAnd_first,
        expect_parity_mul_parity_signCubeAnd_second,
        expect_parity_mul_parity_mul_parity_signCubeAnd]
      simp
    _ = parityAndAcceptanceProbability S.card := by
      rw [parityAndAcceptanceProbability]
      rw [div_pow, div_pow]
      norm_num only [one_pow]
      rw [inv_eq_one_div]
      ring

/-- The coordinatewise Bool-to-sign equivalence used to state Exercise 7.8(a) on its book domain. -/
def pcppBoolCubeSignEquiv (n : ℕ) : (Fin n → Bool) ≃ SignCube n where
  toFun x i := pcppBoolSignEquiv (x i)
  invFun x i := pcppBoolSignEquiv.symm (x i)
  left_inv x := by
    funext i
    exact pcppBoolSignEquiv.symm_apply_apply (x i)
  right_inv x := by
    funext i
    exact pcppBoolSignEquiv.apply_symm_apply (x i)

/-- Coordinatewise Boolean AND on the book's `{0,1}^n` domain. -/
def boolCubeAnd (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ x i && y i

/-- The explicit Bool/sign bridge carries Boolean AND to sign AND. -/
theorem pcppBoolSignEquiv_boolAnd (a b : Bool) :
    pcppBoolSignEquiv (a && b) =
      signAnd (pcppBoolSignEquiv a) (pcppBoolSignEquiv b) := by
  cases a <;> cases b <;> norm_num [signAnd]

/-- The coordinatewise Bool/sign bridge commutes with cube AND. -/
theorem pcppBoolCubeSignEquiv_boolCubeAnd (x y : Fin n → Bool) :
    pcppBoolCubeSignEquiv n (boolCubeAnd x y) =
      signCubeAnd (pcppBoolCubeSignEquiv n x) (pcppBoolCubeSignEquiv n y) := by
  funext i
  exact pcppBoolSignEquiv_boolAnd (x i) (y i)

/-- Boolean parity transported explicitly from the established sign-cube parity. -/
def boolParityFunction (S : Finset (Fin n)) : (Fin n → Bool) → Bool :=
  fun x ↦ pcppBoolSignEquiv.symm
    (parityFunction S (pcppBoolCubeSignEquiv n x))

def boolAndTranscriptAccept (values : Fin 3 → Option Bool) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide ((a && b) = c)
  | _, _, _ => false

/-- The AND test on the exact Boolean domain of Exercise 7.8(a). -/
@[reducible] noncomputable def boolAndFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (Fin n → Bool) Bool 3 where
  Seed := (Fin n → Bool) × (Fin n → Bool)
  seedFintype := inferInstance
  distribution := uniformPMF ((Fin n → Bool) × (Fin n → Bool))
  queries seed := ![some seed.1, some seed.2, some (boolCubeAnd seed.1 seed.2)]
  accept _ := boolAndTranscriptAccept

/-- Operational semantics of the Boolean-domain AND test. -/
theorem boolAndFunctionTester_acceptanceProbability
    (f : (Fin n → Bool) → Bool) :
    (boolAndFunctionTester n).acceptanceProbability f =
      𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool,
        if (f x && f y) = f (boolCubeAnd x y) then (1 : ℝ) else 0 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (boolAndFunctionTester n).distribution =
    uniformPMF (boolAndFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [boolAndFunctionTester, boolAndTranscriptAccept]
  simp only [NonadaptiveFunctionTester.transcript_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- Exercise 7.8(a) on the book's Boolean domain, obtained through the explicit sign bridge. -/
theorem boolAndFunctionTester_parity_acceptanceProbability
    (S : Finset (Fin n)) :
    (boolAndFunctionTester n).acceptanceProbability (boolParityFunction S) =
      parityAndAcceptanceProbability S.card := by
  rw [boolAndFunctionTester_acceptanceProbability]
  calc
    (𝔼 x : Fin n → Bool, 𝔼 y : Fin n → Bool,
        if (boolParityFunction S x && boolParityFunction S y) =
            boolParityFunction S (boolCubeAnd x y) then (1 : ℝ) else 0) =
        𝔼 x : SignCube n, 𝔼 y : SignCube n,
          if signAnd (parityFunction S x) (parityFunction S y) =
              parityFunction S (signCubeAnd x y) then (1 : ℝ) else 0 := by
      apply Fintype.expect_equiv (pcppBoolCubeSignEquiv n)
      intro x
      apply Fintype.expect_equiv (pcppBoolCubeSignEquiv n)
      intro y
      have heq :
          ((boolParityFunction S x && boolParityFunction S y) =
            boolParityFunction S (boolCubeAnd x y)) ↔
          (signAnd (parityFunction S (pcppBoolCubeSignEquiv n x))
              (parityFunction S (pcppBoolCubeSignEquiv n y)) =
            parityFunction S
              (signCubeAnd (pcppBoolCubeSignEquiv n x)
                (pcppBoolCubeSignEquiv n y))) := by
        constructor
        · intro h
          simpa [boolParityFunction, pcppBoolSignEquiv_boolAnd,
            pcppBoolCubeSignEquiv_boolCubeAnd] using congrArg pcppBoolSignEquiv h
        · intro h
          apply pcppBoolSignEquiv.injective
          simpa [boolParityFunction, pcppBoolSignEquiv_boolAnd,
            pcppBoolCubeSignEquiv_boolCubeAnd] using h
      rw [if_congr heq rfl rfl]
    _ = (signAndFunctionTester n).acceptanceProbability (parityFunction S) :=
      (signAndFunctionTester_acceptanceProbability (parityFunction S)).symm
    _ = parityAndAcceptanceProbability S.card :=
      signAndFunctionTester_parity_acceptanceProbability S

@[simp] theorem parityAndAcceptanceProbability_zero :
    parityAndAcceptanceProbability 0 = 1 := by
  norm_num [parityAndAcceptanceProbability]

@[simp] theorem parityAndAcceptanceProbability_one :
    parityAndAcceptanceProbability 1 = 1 := by
  norm_num [parityAndAcceptanceProbability]

/-- For every `k ≥ 2`, the parity acceptance probability is at most `1/2 + 2^{-k}`. -/
theorem parityAndAcceptanceProbability_le_twoPowInv
    {k : ℕ} (_hk : 2 ≤ k) :
    parityAndAcceptanceProbability k ≤
      1 / 2 + ((2 : ℝ) ^ k)⁻¹ := by
  have hinv : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  rcases neg_one_pow_eq_or ℝ k with hpow | hpow <;>
    rw [parityAndAcceptanceProbability, hpow] <;> nlinarith

/-- Odd BLR's three queried values must multiply to its random right-hand side. -/
def oddBLREquationTranscriptAccept
    (rhs : Sign) (values : Fin 3 → Option Sign) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide (a * b * c = rhs)
  | _, _, _ => false

/-- The Odd BLR test in the common nonadaptive-tester model used by Chapter 7.1. -/
@[reducible] noncomputable def oddBLREquationFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 where
  Seed := SignCube n × SignCube n × Sign
  seedFintype := inferInstance
  distribution := uniformPMF (SignCube n × SignCube n × Sign)
  queries seed :=
    ![some seed.1, some seed.2.1,
      some (scaledPointwiseProduct seed.2.2 seed.1 seed.2.1)]
  accept seed := oddBLREquationTranscriptAccept seed.2.2

/-- Operational semantics of Odd BLR as three nested uniform expectations. -/
theorem oddBLREquationFunctionTester_acceptanceProbability
    (f : BooleanFunction n) :
    (oddBLREquationFunctionTester n).acceptanceProbability f =
      𝔼 x : SignCube n, 𝔼 y : SignCube n, 𝔼 b : Sign,
        if f x * f y * f (scaledPointwiseProduct b x y) = b
          then (1 : ℝ) else 0 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (oddBLREquationFunctionTester n).distribution =
    uniformPMF (oddBLREquationFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [oddBLREquationFunctionTester, oddBLREquationTranscriptAccept]
  simp only [NonadaptiveFunctionTester.transcript_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro x _
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- At correlation one, the noise operator is the identity. -/
private theorem noiseOperator_one_apply_amplification
    (f : SignCube n → ℝ) (x : SignCube n) :
    noiseOperator 1 f x = f x := by
  rw [noiseOperator_fourier_expansion]
  simp only [one_pow, one_mul]
  exact (fourier_expansion f x).symm

/-- The sign equation indicator is its affine character. -/
private theorem signEquation_indicator (a b c rhs : Sign) :
    (if a * b * c = rhs then (1 : ℝ) else 0) =
      (1 + signValue rhs * signValue a * signValue b * signValue c) / 2 := by
  rcases Int.units_eq_one_or a with ha | ha <;>
    rcases Int.units_eq_one_or b with hb | hb <;>
      rcases Int.units_eq_one_or c with hc | hc <;>
        rcases Int.units_eq_one_or rhs with hrhs | hrhs <;>
          norm_num [ha, hb, hc, hrhs, signValue]

/-- The nonadaptive Odd BLR tester has exactly the acceptance semantics analyzed in
`HastadTests`. -/
theorem oddBLREquationFunctionTester_eq_oddBLRAcceptanceProbability
    (f : BooleanFunction n) :
    (oddBLREquationFunctionTester n).acceptanceProbability f =
      oddBLRAcceptanceProbability (BoundedCubeFunction.ofBoolean f) := by
  rw [oddBLREquationFunctionTester_acceptanceProbability]
  change _ = hastadAcceptanceProbability 0 (by norm_num)
    (BoundedCubeFunction.ofBoolean f)
  rw [hastadAcceptanceProbability_eq_expect]
  simp only [sub_zero]
  simp_rw [noiseOperator_one_apply_amplification]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro b _
  rw [signEquation_indicator]
  simp [BoundedCubeFunction.ofBoolean, BooleanFunction.toReal]

/-- Every Fourier coefficient of a Boolean function is at most one. -/
private theorem fourierCoeff_le_one_amplification
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    fourierCoeff f.toReal S ≤ 1 := by
  have hterm : fourierCoeff f.toReal S ^ 2 ≤
      ∑ T : Finset (Fin n), fourierCoeff f.toReal T ^ 2 := by
    apply Finset.single_le_sum (fun T _ ↦ sq_nonneg (fourierCoeff f.toReal T))
    exact Finset.mem_univ S
  rw [sum_sq_fourierCoeff_eq_one] at hterm
  exact le_of_sq_le_sq (by simpa using hterm) (by norm_num)

/-- The corrected odd Fourier maximum of a Boolean function is at most one. -/
private theorem nonnegativeOddFourierMaximum_le_one_amplification
    (f : BooleanFunction n) :
    nonnegativeOddFourierMaximum f ≤ 1 := by
  unfold nonnegativeOddFourierMaximum
  apply Finset.max'_le
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · norm_num
  · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp ha
    exact fourierCoeff_le_one_amplification f S

/-- Relative Hamming distance zero identifies two finite functions. -/
private theorem eq_of_relativeHammingDist_eq_zero_amplification
    {Domain Codomain : Type*} [Fintype Domain] [Nonempty Domain]
    [DecidableEq Codomain] (f g : Domain → Codomain)
    (hzero : relativeHammingDist f g = 0) :
    f = g := by
  rw [relativeHammingDist] at hzero
  have hcard : (Fintype.card Domain : ℝ) ≠ 0 := by positivity
  have hdistReal : (hammingDist f g : ℝ) = 0 := by
    exact ((div_eq_zero_iff).mp hzero).resolve_right hcard
  have hdist : hammingDist f g = 0 := by exact_mod_cast hdistReal
  exact hammingDist_eq_zero.mp hdist

/-- Odd BLR has perfect acceptance exactly on odd parities. -/
theorem oddBLRAcceptanceProbability_eq_one_iff_oddParity
    (f : BooleanFunction n) :
    oddBLRAcceptanceProbability (BoundedCubeFunction.ofBoolean f) = 1 ↔
      ∃ S : Finset (Fin n), Odd S.card ∧ f = parityFunction S := by
  classical
  constructor
  · intro haccept
    have hbound := oddBLRAcceptanceProbability_le_correctedMaximum f
    rw [haccept] at hbound
    have hmaxGe : 1 ≤ nonnegativeOddFourierMaximum f := by linarith
    have hmax : nonnegativeOddFourierMaximum f = 1 :=
      le_antisymm (nonnegativeOddFourierMaximum_le_one_amplification f) hmaxGe
    unfold nonnegativeOddFourierMaximum at hmax
    let values := insert 0
      ((oddFourierFrequencies n).image (fourierCoeff f.toReal))
    have hmem : (1 : ℝ) ∈ values := by
      have := Finset.max'_mem values (by simp [values])
      simpa [values, hmax] using this
    rcases Finset.mem_insert.mp hmem with honeZero | hfrequency
    · norm_num at honeZero
    · obtain ⟨S, hS, hcoeff⟩ := Finset.mem_image.mp hfrequency
      have hodd : Odd S.card := (Finset.mem_filter.mp hS).2
      have hcorr :=
        uniformInner_eq_one_sub_two_mul_relativeHammingDist f (parityFunction S)
      rw [parityFunction_toReal, ← fourierCoeff_eq_uniformInner] at hcorr
      have hcoeffOne : fourierCoeff f.toReal S = 1 := hcoeff
      rw [hcoeffOne] at hcorr
      have hdist : relativeHammingDist f (parityFunction S) = 0 := by linarith
      exact ⟨S, hodd,
        eq_of_relativeHammingDist_eq_zero_amplification f (parityFunction S) hdist⟩
  · rintro ⟨S, hodd, rfl⟩
    rw [oddBLRAcceptanceProbability_eq_fourierSum, parityFunction_toReal]
    simp [fourierCoeff_monomial, hodd]
    norm_num

/-- A parity of support size at least two fails the AND test with positive probability. -/
private theorem parityAndAcceptanceProbability_lt_one_of_two_le
    {k : ℕ} (hk : 2 ≤ k) :
    parityAndAcceptanceProbability k < 1 := by
  have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have hinv : ((2 : ℝ) ^ k)⁻¹ ≤ 1 / 4 := by
    have hinv' := (inv_le_inv₀
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 2)).2 hpow
    norm_num at hinv' ⊢
    exact hinv'
  have haccept := parityAndAcceptanceProbability_le_twoPowInv hk
  linarith

/-- The three-query tester obtained by choosing Odd BLR or AND with equal probability. -/
noncomputable def oddBLRAndAndFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 :=
  uniformMixtureFunctionTester two_pos
    ![oddBLREquationFunctionTester n, signAndFunctionTester n]

/-- The Odd-BLR/AND mixture has perfect acceptance exactly on positive dictators. -/
theorem oddBLRAndAndFunctionTester_acceptanceProbability_eq_one_iff
    (f : BooleanFunction n) :
    (oddBLRAndAndFunctionTester n).acceptanceProbability f = 1 ↔
      IsDictator f := by
  classical
  constructor
  · intro haccept
    rw [oddBLRAndAndFunctionTester,
      uniformMixtureFunctionTester_acceptanceProbability,
      Fintype.expect_eq_sum_div_card] at haccept
    have hoddLe := (oddBLREquationFunctionTester n).acceptanceProbability_le_one f
    have handLe := (signAndFunctionTester n).acceptanceProbability_le_one f
    have hodd :
        (oddBLREquationFunctionTester n).acceptanceProbability f = 1 := by
      norm_num at haccept
      nlinarith
    have hand : (signAndFunctionTester n).acceptanceProbability f = 1 := by
      norm_num at haccept
      nlinarith
    rw [oddBLREquationFunctionTester_eq_oddBLRAcceptanceProbability,
      oddBLRAcceptanceProbability_eq_one_iff_oddParity] at hodd
    obtain ⟨S, hSodd, rfl⟩ := hodd
    rw [signAndFunctionTester_parity_acceptanceProbability] at hand
    have hScard : S.card = 1 := by
      by_contra hne
      have hpositive : 0 < S.card := hSodd.pos
      have htwo : 2 ≤ S.card := by omega
      exact (ne_of_lt (parityAndAcceptanceProbability_lt_one_of_two_le htwo)) hand
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hScard
    refine ⟨i, ?_⟩
    funext x
    simp [parityFunction, dictator]
  · rintro ⟨i, rfl⟩
    rw [oddBLRAndAndFunctionTester,
      uniformMixtureFunctionTester_acceptanceProbability]
    have hparity : parityFunction ({i} : Finset (Fin n)) = dictator i := by
      funext x
      simp [parityFunction, dictator]
    have hodd :
        (oddBLREquationFunctionTester n).acceptanceProbability (dictator i) = 1 := by
      rw [oddBLREquationFunctionTester_eq_oddBLRAcceptanceProbability]
      rw [oddBLRAcceptanceProbability_eq_one_iff_oddParity]
      exact ⟨{i}, by simp, hparity.symm⟩
    have hand :
        (signAndFunctionTester n).acceptanceProbability (dictator i) = 1 := by
      rw [← hparity, signAndFunctionTester_parity_acceptanceProbability]
      simp
    rw [Fintype.expect_eq_sum_div_card]
    norm_num [hodd, hand]

/-- The finite family of Boolean functions that are not positive dictators. -/
noncomputable def nonDictatorBooleanFunctions (n : ℕ) :
    Finset (BooleanFunction n) := by
  classical
  exact Finset.univ.filter fun f ↦ ¬ IsDictator f

/-- The family of non-dictator Boolean functions is nonempty in every dimension. -/
theorem nonDictatorBooleanFunctions_nonempty (n : ℕ) :
    (nonDictatorBooleanFunctions n).Nonempty := by
  classical
  let oneFunction : BooleanFunction n := fun _ ↦ 1
  refine ⟨oneFunction, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rintro ⟨i, hi⟩
  have hpoint := congrFun hi (fun _ : Fin n ↦ (-1 : Sign))
  norm_num [oneFunction, dictator] at hpoint

/-- Rejection probabilities of all non-dictators under the Odd-BLR/AND mixture. -/
noncomputable def oddBLRAndAndRejectionValues (n : ℕ) : Finset ℝ :=
  (nonDictatorBooleanFunctions n).image fun f ↦
    (oddBLRAndAndFunctionTester n).rejectionProbability f

/-- The finite family of non-dictator rejection probabilities is nonempty. -/
theorem oddBLRAndAndRejectionValues_nonempty (n : ℕ) :
    (oddBLRAndAndRejectionValues n).Nonempty :=
  (nonDictatorBooleanFunctions_nonempty n).image _

/-- The smallest rejection probability of the mixture on a non-dictator. -/
noncomputable def oddBLRAndAndRejectionGap (n : ℕ) : ℝ :=
  (oddBLRAndAndRejectionValues n).min'
    (oddBLRAndAndRejectionValues_nonempty n)

/-- The finite rejection gap is strictly positive. -/
theorem oddBLRAndAndRejectionGap_pos (n : ℕ) :
    0 < oddBLRAndAndRejectionGap n := by
  classical
  have hmem : oddBLRAndAndRejectionGap n ∈ oddBLRAndAndRejectionValues n := by
    exact Finset.min'_mem _ _
  obtain ⟨f, hf, hvalue⟩ := Finset.mem_image.mp hmem
  have hfNot : ¬ IsDictator f := (Finset.mem_filter.mp hf).2
  have hle := (oddBLRAndAndFunctionTester n).acceptanceProbability_le_one f
  have hne :
      (oddBLRAndAndFunctionTester n).acceptanceProbability f ≠ 1 := by
    intro hone
    exact hfNot
      ((oddBLRAndAndFunctionTester_acceptanceProbability_eq_one_iff f).mp hone)
  have hlt :
      (oddBLRAndAndFunctionTester n).acceptanceProbability f < 1 :=
    lt_of_le_of_ne hle hne
  rw [← hvalue, NonadaptiveFunctionTester.rejectionProbability]
  linarith

/-- Every non-dictator is rejected with probability at least the finite rejection gap. -/
private theorem oddBLRAndAndRejectionGap_le
    (f : BooleanFunction n) (hf : ¬ IsDictator f) :
    oddBLRAndAndRejectionGap n ≤
      (oddBLRAndAndFunctionTester n).rejectionProbability f := by
  classical
  rw [oddBLRAndAndRejectionGap]
  apply Finset.min'_le
  apply Finset.mem_image.mpr
  exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩

/-- Exercise 7.8(b): the equal mixture of Odd BLR and the AND test is a three-query local
tester for positive dictatorship, with an explicit positive finite rejection rate. -/
theorem oddBLRAndAnd_isLocalTester :
    IsLocalTester (oddBLRAndAndFunctionTester n) IsDictator
      (oddBLRAndAndRejectionGap n / 2) := by
  refine ⟨by positivity [oddBLRAndAndRejectionGap_pos n], ?_, ?_⟩
  · intro f hf
    exact (oddBLRAndAndFunctionTester_acceptanceProbability_eq_one_iff f).2 hf
  · intro ε hε f hfar
    have hfNot : ¬ IsDictator f := by
      intro hf
      have hself := hfar f hf
      rw [IsFar] at hself
      have hzero : relativeHammingDist f f = 0 := by
        simp [relativeHammingDist]
      linarith [hε.1]
    have hgap := oddBLRAndAndRejectionGap_le f hfNot
    have hgapPos := oddBLRAndAndRejectionGap_pos n
    have hstrict : oddBLRAndAndRejectionGap n / 2 * ε <
        oddBLRAndAndRejectionGap n := by
      nlinarith [hε.1, hε.2]
    exact hstrict.trans_le hgap

end FABL
