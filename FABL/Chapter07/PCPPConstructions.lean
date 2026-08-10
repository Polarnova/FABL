/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.PCPP

/-!
# Finite PCPP constructions

Book items: Example 7.12, Exercise 7.5, Example 7.15, Equation (7.1), Theorem 7.16,
and the semantic construction in Theorem 7.18.

Formalization of the finite semantic constructions in Section 7.2 of O'Donnell's
*Analysis of Boolean Functions*.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n r m N : ℕ}

/-! ## Example 7.12 -/

/-- The singleton property consisting of the all-zero Boolean string. -/
def IsAllZeroString (w : Fin n → Bool) : Prop :=
  w = fun _ ↦ false

/-- The property consisting of the two constant Boolean strings. -/
def IsAllEqualString (w : Fin n → Bool) : Prop :=
  ∃ b : Bool, w = fun _ ↦ b

/-- The explicit bridge `false ↔ 0`, `true ↔ 1` between Boolean strings and `𝔽₂`. -/
def pcppBoolF₂Equiv : Bool ≃ 𝔽₂ :=
  finTwoEquiv.symm.trans (ZMod.finEquiv 2).toEquiv

@[simp] theorem pcppBoolF₂Equiv_false : pcppBoolF₂Equiv false = 0 := rfl

@[simp] theorem pcppBoolF₂Equiv_true : pcppBoolF₂Equiv true = 1 := rfl

@[simp] theorem pcppBoolF₂Equiv_not (b : Bool) :
    pcppBoolF₂Equiv (!b) = pcppBoolF₂Equiv b + 1 := by
  cases b
  · norm_num
  · exact (ZMod.natCast_self 2).symm

/-- Parity of a Boolean string, computed in `𝔽₂`. -/
def boolStringParity (w : Fin n → Bool) : 𝔽₂ :=
  ∑ i, pcppBoolF₂Equiv (w i)

/-- The property of having an odd number of `true` coordinates. -/
def IsOddWeightString (w : Fin n → Bool) : Prop :=
  boolStringParity w = 1

def allZeroTranscriptAccept (values : Fin 1 → Option Bool) : Bool :=
  decide (values 0 = some false)

/-- Example 7.12's one-query tester for the all-zero string. -/
@[reducible] noncomputable def allZeroStringTester (n : ℕ) [NeZero n] :
    NonadaptiveStringTester Bool n 1 where
  Seed := Fin n
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n)
  queries i := ![some i]
  accept _ := allZeroTranscriptAccept

/-- The all-zero tester accepts precisely the sampled zero coordinates. -/
theorem allZeroStringTester_acceptanceProbability [NeZero n] (w : Fin n → Bool) :
    (allZeroStringTester n).acceptanceProbability w =
      uniformProbability fun i ↦ w i = false := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (allZeroStringTester n).distribution =
    uniformPMF (allZeroStringTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [allZeroStringTester, NonadaptiveFunctionTester.transcript_apply,
    allZeroTranscriptAccept, Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    decide_eq_true_eq]
  rw [uniformProbability]
  apply Finset.expect_congr rfl
  intro i _
  simp

/-- The all-zero tester rejects with the relative weight of the input string. -/
theorem allZeroStringTester_rejectionProbability [NeZero n] (w : Fin n → Bool) :
    (allZeroStringTester n).rejectionProbability w =
      uniformProbability fun i ↦ w i = true := by
  rw [NonadaptiveFunctionTester.rejectionProbability,
    allZeroStringTester_acceptanceProbability]
  rw [uniformProbability, uniformProbability]
  calc
    1 - (𝔼 i, if w i = false then (1 : ℝ) else 0) =
        (𝔼 _i : Fin n, (1 : ℝ)) -
          (𝔼 i, if w i = false then (1 : ℝ) else 0) := by simp
    _ = Finset.expect Finset.univ
        (fun i : Fin n ↦ (1 : ℝ) - if w i = false then 1 else 0) := by
      rw [Finset.expect_sub_distrib]
    _ =
        𝔼 i, if w i = true then 1 else 0 := by
      apply Finset.expect_congr rfl
      intro i _
      cases w i <;> norm_num
    _ = _ := rfl

/-- Example 7.12: the all-zero property has a one-query local tester with rejection rate one. -/
theorem allZeroStringTester_isLocalTester [NeZero n] :
    IsLocalStringTester (allZeroStringTester n) IsAllZeroString 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w hw
    rw [IsAllZeroString] at hw
    subst w
    rw [allZeroStringTester_acceptanceProbability]
    simp [uniformProbability]
  · intro ε hε w hfar
    have hdist := hfar (fun _ ↦ false) rfl
    rw [IsFar, ← uniformProbability_ne_eq_relativeHammingDist] at hdist
    rw [allZeroStringTester_rejectionProbability]
    simpa using hdist

def allEqualTranscriptAccept (values : Fin 2 → Option Bool) : Bool :=
  match values 0, values 1 with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- Example 7.12's two-query equality tester. -/
@[reducible] noncomputable def allEqualStringTester (n : ℕ) [NeZero n] :
    NonadaptiveStringTester Bool n 2 where
  Seed := Fin n × Fin n
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n × Fin n)
  queries seed := ![some seed.1, some seed.2]
  accept _ := allEqualTranscriptAccept

/-- The equality tester's rejection probability is the probability that two independent
coordinates differ. -/
theorem allEqualStringTester_rejectionProbability [NeZero n] (w : Fin n → Bool) :
    (allEqualStringTester n).rejectionProbability w =
      𝔼 i : Fin n, 𝔼 j : Fin n, if w i ≠ w j then (1 : ℝ) else 0 := by
  classical
  rw [NonadaptiveFunctionTester.rejectionProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (allEqualStringTester n).distribution =
    uniformPMF (allEqualStringTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [allEqualStringTester, NonadaptiveFunctionTester.transcript_apply,
    allEqualTranscriptAccept, Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, decide_eq_true_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  change 1 - (𝔼 i : Fin n, 𝔼 j : Fin n,
    if w i = w j then (1 : ℝ) else 0) =
      𝔼 i : Fin n, 𝔼 j : Fin n, if w i ≠ w j then (1 : ℝ) else 0
  calc
    1 - (𝔼 i : Fin n, 𝔼 j : Fin n,
        if w i = w j then (1 : ℝ) else 0) =
        (𝔼 _i : Fin n, 𝔼 _j : Fin n, (1 : ℝ)) -
          (𝔼 i : Fin n, 𝔼 j : Fin n,
            if w i = w j then (1 : ℝ) else 0) := by simp
    _ = 𝔼 i : Fin n,
        ((𝔼 _j : Fin n, (1 : ℝ)) -
          (𝔼 j : Fin n, if w i = w j then (1 : ℝ) else 0)) := by
      rw [Finset.expect_sub_distrib]
    _ = 𝔼 i : Fin n, 𝔼 j : Fin n,
        ((1 : ℝ) - if w i = w j then 1 else 0) := by
      apply Finset.expect_congr rfl
      intro i _
      rw [Finset.expect_sub_distrib]
    _ = 𝔼 i : Fin n, 𝔼 j : Fin n,
        if w i ≠ w j then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro i _
      apply Finset.expect_congr rfl
      intro j _
      by_cases h : w i = w j <;> simp [h]

/-- The two independent samples disagree with probability twice the product of the zero and one
densities. -/
theorem allEqualStringTester_rejectionProbability_eq [NeZero n] (w : Fin n → Bool) :
    (allEqualStringTester n).rejectionProbability w =
      2 * uniformProbability (fun i ↦ w i = false) *
        uniformProbability (fun i ↦ w i = true) := by
  classical
  rw [allEqualStringTester_rejectionProbability]
  let p := uniformProbability fun i ↦ w i = false
  let q := uniformProbability fun i ↦ w i = true
  calc
    (𝔼 i : Fin n, 𝔼 j : Fin n, if w i ≠ w j then (1 : ℝ) else 0) =
        𝔼 i : Fin n, 𝔼 j : Fin n,
          ((if w i = false then (1 : ℝ) else 0) *
              (if w j = true then (1 : ℝ) else 0) +
            (if w i = true then (1 : ℝ) else 0) *
              (if w j = false then (1 : ℝ) else 0)) := by
      apply Finset.expect_congr rfl
      intro i _
      apply Finset.expect_congr rfl
      intro j _
      cases w i <;> cases w j <;> norm_num
    _ = p * q + q * p := by
      simp_rw [Finset.expect_add_distrib]
      rw [← Fintype.expect_mul_expect, ← Fintype.expect_mul_expect]
      rfl
    _ = 2 * p * q := by ring

/-- The zero and one coordinate densities partition the uniform probability space. -/
theorem uniformProbability_bool_false_add_true [NeZero n] (w : Fin n → Bool) :
    uniformProbability (fun i ↦ w i = false) +
      uniformProbability (fun i ↦ w i = true) = 1 := by
  rw [uniformProbability, uniformProbability, ← Finset.expect_add_distrib]
  calc
    (𝔼 i : Fin n,
      ((if w i = false then (1 : ℝ) else 0) +
        if w i = true then (1 : ℝ) else 0)) = 𝔼 _i : Fin n, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro i _
      cases w i <;> norm_num
    _ = 1 := Fintype.expect_const 1

/-- Example 7.12: the all-equal property has a two-query local tester with rejection rate one. -/
theorem allEqualStringTester_isLocalTester [NeZero n] :
    IsLocalStringTester (allEqualStringTester n) IsAllEqualString 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w
    rintro ⟨b, rfl⟩
    have hreject :
        (allEqualStringTester n).rejectionProbability (fun _ ↦ b) = 0 := by
      rw [allEqualStringTester_rejectionProbability]
      simp
    rw [NonadaptiveFunctionTester.rejectionProbability] at hreject
    linarith
  · intro ε hε w hfar
    let p := uniformProbability fun i ↦ w i = false
    let q := uniformProbability fun i ↦ w i = true
    have hp : ε < p := by
      have hdist := hfar (fun _ ↦ true) ⟨true, rfl⟩
      rw [IsFar, ← uniformProbability_ne_eq_relativeHammingDist] at hdist
      simpa [p] using hdist
    have hq : ε < q := by
      have hdist := hfar (fun _ ↦ false) ⟨false, rfl⟩
      rw [IsFar, ← uniformProbability_ne_eq_relativeHammingDist] at hdist
      simpa [q] using hdist
    have hpq : p + q = 1 := uniformProbability_bool_false_add_true w
    have hp_nonneg : 0 ≤ p := by
      unfold p uniformProbability
      positivity
    have hq_nonneg : 0 ≤ q := by
      unfold q uniformProbability
      positivity
    rw [allEqualStringTester_rejectionProbability_eq]
    change 1 * ε < 2 * p * q
    by_cases hp_le_q : p ≤ q
    · have : (1 : ℝ) / 2 ≤ q := by linarith
      nlinarith
    · have : (1 : ℝ) / 2 ≤ p := by linarith
      nlinarith

/-! ## Exercise 7.5 -/

private theorem acceptanceProbability_eq_one_iff_accepts_on_support
    {Domain Alphabet : Type*} {r : ℕ}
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

private noncomputable def queriedCoordinates
    (T : NonadaptiveStringTester Bool n r) (seed : T.Seed) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ j, T.queries seed j = some i

private theorem queriedCoordinates_card_le
    (T : NonadaptiveStringTester Bool n r) (seed : T.Seed) :
    (queriedCoordinates T seed).card ≤ r := by
  classical
  have hmem (i : Fin n) : i ∈ queriedCoordinates T seed ↔
      ∃ j, T.queries seed j = some i := by
    simp [queriedCoordinates]
  let chooseQuery : {i // i ∈ queriedCoordinates T seed} → Fin r := fun i ↦
    Classical.choose ((hmem i.1).mp i.2)
  have chooseQuery_spec (i : {i // i ∈ queriedCoordinates T seed}) :
      T.queries seed (chooseQuery i) = some i.1 :=
    Classical.choose_spec ((hmem i.1).mp i.2)
  have hinjective : Function.Injective chooseQuery := by
    intro i j hij
    apply Subtype.ext
    have hi := chooseQuery_spec i
    have hj := chooseQuery_spec j
    rw [hij, hj] at hi
    exact (Option.some.inj hi).symm
  simpa using Fintype.card_le_of_injective chooseQuery hinjective

private theorem exists_unqueried_coordinate
    (T : NonadaptiveStringTester Bool n r) (seed : T.Seed) (hr : r < n) :
    ∃ i : Fin n, ∀ j, T.queries seed j ≠ some i := by
  classical
  have hcard : (queriedCoordinates T seed).card < n :=
    (queriedCoordinates_card_le T seed).trans_lt hr
  have hproper : queriedCoordinates T seed ⊂ (Finset.univ : Finset (Fin n)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    rw [heq] at hcard
    simp at hcard
  obtain ⟨i, _, hi⟩ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ (queriedCoordinates T seed))).mp hproper
  refine ⟨i, ?_⟩
  intro j hquery
  apply hi
  simp only [queriedCoordinates, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨j, hquery⟩

private def singletonTrueString (i : Fin n) : Fin n → Bool :=
  Function.update (fun _ ↦ false) i true

private theorem singletonTrueString_isOddWeight (i : Fin n) :
    IsOddWeightString (singletonTrueString i) := by
  classical
  rw [IsOddWeightString, boolStringParity]
  calc
    (∑ j : Fin n, pcppBoolF₂Equiv (singletonTrueString i j)) =
        pcppBoolF₂Equiv (singletonTrueString i i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [singletonTrueString, hji]
      · simp
    _ = 1 := by simp [singletonTrueString]

private theorem singletonTrueString_transcript_eq
    (T : NonadaptiveStringTester Bool n r) (seed : T.Seed) (i : Fin n)
    (hi : ∀ j, T.queries seed j ≠ some i) :
    T.transcript (singletonTrueString i) seed =
      T.transcript (fun _ ↦ false) seed := by
  funext j
  rw [NonadaptiveFunctionTester.transcript_apply,
    NonadaptiveFunctionTester.transcript_apply]
  cases hquery : T.queries seed j with
  | none => simp
  | some k =>
      have hki : k ≠ i := by
        intro h
        subst k
        exact hi j hquery
      simp [singletonTrueString, hki]

/-- Exercise 7.5: in the finite nonadaptive model, every local tester for odd Hamming weight must
have at least `n` query slots. -/
theorem oddWeightString_no_localTester_of_queries_lt [NeZero n]
    (T : NonadaptiveStringTester Bool n r) (hr : r < n) (rate : ℝ) :
    ¬ IsLocalStringTester T IsOddWeightString rate := by
  intro hlocal
  have hbaseAccepts : ∀ seed ∈ T.distribution.support,
      T.accepts (fun _ ↦ false) seed := by
    intro seed hseed
    obtain ⟨i, hi⟩ := exists_unqueried_coordinate T seed hr
    have hcomplete := hlocal.2.1 (singletonTrueString i)
      (singletonTrueString_isOddWeight i)
    have hpoint :=
      (acceptanceProbability_eq_one_iff_accepts_on_support T (singletonTrueString i)).mp
        hcomplete seed hseed
    rw [NonadaptiveFunctionTester.accepts,
      singletonTrueString_transcript_eq T seed i hi] at hpoint
    exact hpoint
  have hbaseProbability : T.acceptanceProbability (fun _ ↦ false) = 1 :=
    (acceptanceProbability_eq_one_iff_accepts_on_support T (fun _ ↦ false)).mpr
      hbaseAccepts
  have hfar : ∀ w : Fin n → Bool,
      IsOddWeightString w → IsFar 0 (fun _ : Fin n ↦ false) w := by
    intro w hw
    rw [IsFar]
    have hne : (fun _ ↦ false) ≠ w := by
      intro heq
      subst w
      simp [IsOddWeightString, boolStringParity] at hw
    have hpos : 0 < relativeHammingDist (fun _ : Fin n ↦ false) w :=
      div_pos (by exact_mod_cast (hammingDist_pos.mpr hne)) (by positivity)
    exact hpos
  have hreject := hlocal.2.2 0 (by constructor <;> norm_num) (fun _ ↦ false) hfar
  rw [NonadaptiveFunctionTester.rejectionProbability, hbaseProbability] at hreject
  linarith

/-! ## Example 7.15 -/

/-- Toggle exactly one coordinate of a Boolean string. -/
def toggleStringAt (w : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j ↦ if j = i then !(w j) else w j

/-- Toggling one coordinate toggles the parity in `𝔽₂`. -/
theorem boolStringParity_toggleStringAt (w : Fin n → Bool) (i : Fin n) :
    boolStringParity (toggleStringAt w i) = boolStringParity w + 1 := by
  classical
  rw [boolStringParity, boolStringParity]
  calc
    (∑ j : Fin n, pcppBoolF₂Equiv (toggleStringAt w i j)) =
        pcppBoolF₂Equiv (!(w i)) +
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
            pcppBoolF₂Equiv (w j) := by
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun j ↦ pcppBoolF₂Equiv (toggleStringAt w i j)) (Finset.mem_univ i)]
      congr 1
      · simp [toggleStringAt]
      · apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [toggleStringAt, hji]
    _ = (pcppBoolF₂Equiv (w i) +
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
            pcppBoolF₂Equiv (w j)) + 1 := by
      rw [pcppBoolF₂Equiv_not]
      abel
    _ = (∑ j : Fin n, pcppBoolF₂Equiv (w j)) + 1 := by
      rw [Finset.add_sum_erase (Finset.univ : Finset (Fin n))
        (fun j ↦ pcppBoolF₂Equiv (w j)) (Finset.mem_univ i)]

private theorem f₂_eq_zero_or_one (a : 𝔽₂) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Toggling any coordinate of an even-weight string produces an odd-weight string. -/
theorem toggleStringAt_isOddWeight_of_not (w : Fin n → Bool) (i : Fin n)
    (hw : ¬ IsOddWeightString w) :
    IsOddWeightString (toggleStringAt w i) := by
  rw [IsOddWeightString, boolStringParity_toggleStringAt]
  rcases f₂_eq_zero_or_one (boolStringParity w) with hzero | hone
  · simp [hzero]
  · exact False.elim (hw hone)

/-- A one-coordinate toggle has relative Hamming distance exactly `1 / n`. -/
theorem relativeHammingDist_toggleStringAt [NeZero n] (w : Fin n → Bool) (i : Fin n) :
    relativeHammingDist w (toggleStringAt w i) = 1 / n := by
  classical
  rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  congr 1
  calc
    (∑ j : Fin n, if w j ≠ toggleStringAt w i j then (1 : ℝ) else 0) =
        if w i ≠ toggleStringAt w i i then (1 : ℝ) else 0 := by
      apply Fintype.sum_eq_single i
      intro j hji
      simp [toggleStringAt, hji]
    _ = 1 := by simp [toggleStringAt]

/-- The `n = m + 2` checks in Example 7.15: the two Boolean seeds are the explicit first and
last checks, while `Fin m` indexes the recurrence checks. -/
abbrev OddWeightPartialSumCheckSeed (m : ℕ) := Bool ⊕ Fin m

/-- The parity of the first `k` coordinates, interpreted in `𝔽₂`. -/
def boolPrefixParity (w : Fin (m + 2) → Bool) (k : ℕ) : 𝔽₂ :=
  ∑ i ∈ Finset.range k,
    if hi : i < m + 2 then pcppBoolF₂Equiv (w ⟨i, hi⟩) else 0

theorem boolPrefixParity_succ (w : Fin (m + 2) → Bool) (k : ℕ) (hk : k < m + 2) :
    boolPrefixParity w (k + 1) =
      boolPrefixParity w k + pcppBoolF₂Equiv (w ⟨k, hk⟩) := by
  rw [boolPrefixParity, boolPrefixParity, Finset.sum_range_succ]
  simp [hk]

theorem boolPrefixParity_full (w : Fin (m + 2) → Bool) :
    boolPrefixParity w (m + 2) = boolStringParity w := by
  rw [boolPrefixParity, boolStringParity, Finset.sum_fin_eq_sum_range]

/-- The canonical proof string in Example 7.15 contains the successive partial parities through
coordinates `1, ..., m + 1`. -/
def oddWeightPartialSumProof (w : Fin (m + 2) → Bool) : Fin (m + 1) → Bool :=
  fun j ↦ pcppBoolF₂Equiv.symm (boolPrefixParity w (j.1 + 2))

def linearTripleTranscriptAccept (values : Fin 3 → Option Bool) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c =>
      decide (pcppBoolF₂Equiv c = pcppBoolF₂Equiv a + pcppBoolF₂Equiv b)
  | _, _, _ => false

def oddWeightPartialSumTranscriptAccept
    (seed : OddWeightPartialSumCheckSeed m) (values : Fin 3 → Option Bool) : Bool :=
  match seed with
  | Sum.inl false => linearTripleTranscriptAccept values
  | Sum.inl true =>
      match values 0 with
      | some a => decide (pcppBoolF₂Equiv a = 1)
      | none => false
  | Sum.inr _ => linearTripleTranscriptAccept values

/-- The mathematical equation checked by each of Example 7.15's explicit endpoint or recurrence
seeds. -/
def OddWeightPartialSumCheckHolds
    (seed : OddWeightPartialSumCheckSeed m)
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) : Prop :=
  match seed with
  | Sum.inl false =>
      pcppBoolF₂Equiv (proof 0) =
        pcppBoolF₂Equiv (w 0) + pcppBoolF₂Equiv (w 1)
  | Sum.inl true => pcppBoolF₂Equiv (proof (Fin.last m)) = 1
  | Sum.inr k =>
      pcppBoolF₂Equiv (proof k.succ) =
        pcppBoolF₂Equiv (proof k.castSucc) +
          pcppBoolF₂Equiv (w ⟨k.1 + 2, by omega⟩)

instance oddWeightPartialSumCheckHoldsDecidable
    (seed : OddWeightPartialSumCheckSeed m)
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    Decidable (OddWeightPartialSumCheckHolds seed w proof) := by
  rcases seed with seed | k
  · cases seed <;> simp only [OddWeightPartialSumCheckHolds] <;> infer_instance
  · simp only [OddWeightPartialSumCheckHolds]
    infer_instance

/-- Example 7.15's three-query, length-`m + 1` PCPP system for odd-weight strings of length
`m + 2`. The `m = 0` instance has exactly the first and last checks and proof length one. -/
@[reducible] noncomputable def oddWeightPartialSumPCPPSystem (m : ℕ) :
    PCPPSystem Bool (m + 2) (m + 1) 3 where
  verifier :=
    { Seed := OddWeightPartialSumCheckSeed m
      seedFintype := inferInstance
      distribution := uniformPMF (OddWeightPartialSumCheckSeed m)
      queries := fun seed ↦
        match seed with
        | Sum.inl false =>
            ![some (Sum.inl (⟨0, by omega⟩ : Fin (m + 2))),
              some (Sum.inl (⟨1, by omega⟩ : Fin (m + 2))),
              some (Sum.inr (⟨0, by omega⟩ : Fin (m + 1)))]
        | Sum.inl true =>
            ![some (Sum.inr (Fin.last m)), none, none]
        | Sum.inr k =>
            ![some (Sum.inr k.castSucc),
              some (Sum.inl (⟨k.1 + 2, by omega⟩ : Fin (m + 2))),
              some (Sum.inr k.succ)]
      accept := oddWeightPartialSumTranscriptAccept }

private theorem oddWeightPartialSumPCPPSystem_accepts_iff
    (seed : OddWeightPartialSumCheckSeed m)
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    (oddWeightPartialSumPCPPSystem m).verifier.accepts
        (inputProofWord w proof) seed ↔
      OddWeightPartialSumCheckHolds seed w proof := by
  rcases seed with seed | k
  · cases seed <;>
      simp [NonadaptiveFunctionTester.accepts, NonadaptiveFunctionTester.transcript,
        oddWeightPartialSumTranscriptAccept,
        linearTripleTranscriptAccept, OddWeightPartialSumCheckHolds, inputProofWord]
  · simp [NonadaptiveFunctionTester.accepts, NonadaptiveFunctionTester.transcript,
      oddWeightPartialSumTranscriptAccept,
      linearTripleTranscriptAccept, OddWeightPartialSumCheckHolds, inputProofWord]

/-- Example 7.15's verifier rejects with the uniform fraction of failed prefix equations. -/
theorem oddWeightPartialSumPCPPSystem_rejectionProbability
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool) :
    (oddWeightPartialSumPCPPSystem m).rejectionProbability w proof =
      uniformProbability fun seed : OddWeightPartialSumCheckSeed m ↦
        ¬ OddWeightPartialSumCheckHolds seed w proof := by
  classical
  rw [PCPPSystem.rejectionProbability, PCPPSystem.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (oddWeightPartialSumPCPPSystem m).verifier.distribution =
    uniformPMF (OddWeightPartialSumCheckSeed m) by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect, uniformProbability]
  calc
    1 - (𝔼 seed : OddWeightPartialSumCheckSeed m,
        if (oddWeightPartialSumPCPPSystem m).verifier.accept seed
          ((oddWeightPartialSumPCPPSystem m).verifier.transcript
            (inputProofWord w proof) seed) = true then (1 : ℝ) else 0) =
        (𝔼 _seed : OddWeightPartialSumCheckSeed m, (1 : ℝ)) -
          (𝔼 seed : OddWeightPartialSumCheckSeed m,
            if (oddWeightPartialSumPCPPSystem m).verifier.accept seed
              ((oddWeightPartialSumPCPPSystem m).verifier.transcript
                (inputProofWord w proof) seed) = true then (1 : ℝ) else 0) := by simp
    _ = 𝔼 seed : OddWeightPartialSumCheckSeed m,
        ((1 : ℝ) - if (oddWeightPartialSumPCPPSystem m).verifier.accept seed
          ((oddWeightPartialSumPCPPSystem m).verifier.transcript
            (inputProofWord w proof) seed) = true then 1 else 0) := by
      rw [Finset.expect_sub_distrib]
    _ = 𝔼 seed : OddWeightPartialSumCheckSeed m,
        if ¬ OddWeightPartialSumCheckHolds seed w proof then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro seed _
      have hiff := oddWeightPartialSumPCPPSystem_accepts_iff seed w proof
      rw [NonadaptiveFunctionTester.accepts] at hiff
      rw [if_congr hiff rfl rfl]
      by_cases hcheck : OddWeightPartialSumCheckHolds seed w proof <;> simp [hcheck]

/-- Correct partial sums satisfy every first, recurrence, and final check. -/
theorem oddWeightPartialSumProof_checks
    (w : Fin (m + 2) → Bool) (hw : IsOddWeightString w)
    (seed : OddWeightPartialSumCheckSeed m) :
    OddWeightPartialSumCheckHolds seed w (oddWeightPartialSumProof w) := by
  rcases seed with seed | k
  · cases seed
    · simp only [OddWeightPartialSumCheckHolds, oddWeightPartialSumProof,
        Equiv.apply_symm_apply]
      change boolPrefixParity w 2 =
        pcppBoolF₂Equiv (w 0) + pcppBoolF₂Equiv (w 1)
      simp [boolPrefixParity, Finset.sum_range_succ]
    · simp only [OddWeightPartialSumCheckHolds, oddWeightPartialSumProof,
        Equiv.apply_symm_apply]
      change boolPrefixParity w (m + 2) = 1
      rw [boolPrefixParity_full]
      exact hw
  · simp only [OddWeightPartialSumCheckHolds, oddWeightPartialSumProof,
      Equiv.apply_symm_apply]
    change boolPrefixParity w (k.1 + 3) =
      boolPrefixParity w (k.1 + 2) +
        pcppBoolF₂Equiv (w ⟨k.1 + 2, by omega⟩)
    rw [show k.1 + 3 = (k.1 + 2) + 1 by omega,
      boolPrefixParity_succ w (k.1 + 2) (by omega)]

/-- If all prefix equations hold, then the input has odd weight. -/
theorem isOddWeightString_of_partialSumChecks
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool)
    (hchecks : ∀ seed, OddWeightPartialSumCheckHolds seed w proof) :
    IsOddWeightString w := by
  have hproof (j : Fin (m + 1)) :
      pcppBoolF₂Equiv (proof j) = boolPrefixParity w (j.1 + 2) := by
    refine Fin.induction ?_ ?_ j
    · have hfirst := hchecks (Sum.inl false)
      simp only [OddWeightPartialSumCheckHolds] at hfirst
      calc
        pcppBoolF₂Equiv (proof 0) =
            pcppBoolF₂Equiv (w 0) + pcppBoolF₂Equiv (w 1) := hfirst
        _ = boolPrefixParity w 2 := by
          simp [boolPrefixParity, Finset.sum_range_succ]
    · intro k ih
      have hstep := hchecks (Sum.inr k)
      simp only [OddWeightPartialSumCheckHolds] at hstep
      rw [hstep, ih]
      symm
      change boolPrefixParity w (k.1 + 3) =
        boolPrefixParity w (k.1 + 2) +
          pcppBoolF₂Equiv (w ⟨k.1 + 2, by omega⟩)
      rw [show k.1 + 3 = (k.1 + 2) + 1 by omega,
        boolPrefixParity_succ w (k.1 + 2) (by omega)]
  have hlast := hchecks (Sum.inl true)
  simp only [OddWeightPartialSumCheckHolds] at hlast
  rw [hproof (Fin.last m)] at hlast
  change boolPrefixParity w (m + 2) = 1 at hlast
  rw [boolPrefixParity_full] at hlast
  exact hlast

/-- A failed check has uniform probability at least `1 / (m + 2)`. -/
private theorem one_div_length_le_failedCheckProbability
    (w : Fin (m + 2) → Bool) (proof : Fin (m + 1) → Bool)
    (seed : OddWeightPartialSumCheckSeed m)
    (hseed : ¬ OddWeightPartialSumCheckHolds seed w proof) :
    (1 : ℝ) / (m + 2) ≤
      uniformProbability fun s : OddWeightPartialSumCheckSeed m ↦
        ¬ OddWeightPartialSumCheckHolds s w proof := by
  rw [uniformProbability, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have hdenom : ((2 + m : ℕ) : ℝ) = (m : ℝ) + 2 := by norm_num [add_comm]
  rw [hdenom]
  apply (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < m + 2)).2
  have hsingle : (1 : ℝ) ≤
      ∑ s : OddWeightPartialSumCheckSeed m,
        if ¬ OddWeightPartialSumCheckHolds s w proof then 1 else 0 := by
    calc
      (1 : ℝ) = if ¬ OddWeightPartialSumCheckHolds seed w proof then 1 else 0 := by
        simp [hseed]
      _ ≤ ∑ s : OddWeightPartialSumCheckSeed m,
          if ¬ OddWeightPartialSumCheckHolds s w proof then 1 else 0 := by
        refine Finset.single_le_sum
          (f := fun s : OddWeightPartialSumCheckSeed m ↦
            if ¬ OddWeightPartialSumCheckHolds s w proof then (1 : ℝ) else 0)
          (s := Finset.univ) ?_ (Finset.mem_univ seed)
        · intro s _
          split_ifs <;> norm_num
  simpa using hsingle

/-- O'Donnell, Example 7.15, including the explicit `n = 2` endpoint: odd-weight strings of
length `m + 2` have a three-query, length-`m + 1` PCPP with rejection rate one. -/
theorem oddWeightPartialSumPCPPSystem_isPCPP (m : ℕ) :
    IsPCPP (oddWeightPartialSumPCPPSystem m) IsOddWeightString 1 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro w hw
    refine ⟨oddWeightPartialSumProof w, ?_⟩
    have hreject :
        (oddWeightPartialSumPCPPSystem m).rejectionProbability w
          (oddWeightPartialSumProof w) = 0 := by
      rw [oddWeightPartialSumPCPPSystem_rejectionProbability, uniformProbability]
      apply Finset.expect_eq_zero
      intro seed _
      simp [oddWeightPartialSumProof_checks w hw seed]
    rw [PCPPSystem.rejectionProbability] at hreject
    linarith
  · intro ε hε w hfar proof
    have hw : ¬ IsOddWeightString w := by
      intro hw
      have hself := hfar w hw
      rw [IsFar] at hself
      have hzero : relativeHammingDist w w = 0 := by
        simp [relativeHammingDist]
      rw [hzero] at hself
      exact (not_lt_of_ge hε.1) hself
    have hfailed : ∃ seed, ¬ OddWeightPartialSumCheckHolds seed w proof := by
      by_contra hall
      push Not at hall
      exact hw (isOddWeightString_of_partialSumChecks w proof hall)
    obtain ⟨failedSeed, hfailedSeed⟩ := hfailed
    let first : Fin (m + 2) := ⟨0, by omega⟩
    have htoggleOdd : IsOddWeightString (toggleStringAt w first) :=
      toggleStringAt_isOddWeight_of_not w first hw
    have hdistance := hfar (toggleStringAt w first) htoggleOdd
    rw [IsFar, relativeHammingDist_toggleStringAt] at hdistance
    have hdistance' : ε < (1 : ℝ) / (m + 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hdistance
    rw [oddWeightPartialSumPCPPSystem_rejectionProbability]
    simpa only [one_mul] using lt_of_lt_of_le hdistance'
      (one_div_length_le_failedCheckProbability w proof failedSeed hfailedSeed)

/-! ## Equation (7.1) and Theorem 7.16 -/

/-- The explicit alphabet equivalence used to interpret a Boolean proof string as a
sign-valued truth table. -/
def pcppBoolSignEquiv : Bool ≃ Sign :=
  pcppBoolF₂Equiv.trans binarySignEquiv

@[simp] theorem pcppBoolSignEquiv_false : pcppBoolSignEquiv false = 1 := rfl

@[simp] theorem pcppBoolSignEquiv_true : pcppBoolSignEquiv true = -1 := rfl

/-- A fixed enumeration of length-`n` Boolean strings. -/
noncomputable def booleanStringIndexEquiv (n : ℕ) :
    (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp)

/-- A fixed enumeration of the sign cube, used for proof-string addresses. -/
noncomputable def signCubeIndexEquiv (N : ℕ) :
    SignCube N ≃ Fin (2 ^ N) :=
  Fintype.equivFinOfCardEq (by simp [SignCube])

/-- Interpret a Boolean proof string as a sign-valued Boolean function. -/
noncomputable def pcppProofFunction {N : ℕ}
    (proof : Fin (2 ^ N) → Bool) : BooleanFunction N :=
  fun x ↦ pcppBoolSignEquiv (proof (signCubeIndexEquiv N x))

/-- Encode a sign-valued Boolean function as its Boolean proof truth table. -/
noncomputable def encodeBooleanFunctionProof {N : ℕ}
    (f : BooleanFunction N) : Fin (2 ^ N) → Bool :=
  fun i ↦ pcppBoolSignEquiv.symm (f ((signCubeIndexEquiv N).symm i))

@[simp] theorem pcppProofFunction_encodeBooleanFunctionProof {N : ℕ}
    (f : BooleanFunction N) :
    pcppProofFunction (encodeBooleanFunctionProof f) = f := by
  funext x
  simp [pcppProofFunction, encodeBooleanFunctionProof]

@[simp] theorem encodeBooleanFunctionProof_pcppProofFunction {N : ℕ}
    (proof : Fin (2 ^ N) → Bool) :
    encodeBooleanFunctionProof (pcppProofFunction proof) = proof := by
  funext i
  simp [pcppProofFunction, encodeBooleanFunctionProof]

/-- The truth table of the `j`th coordinate on length-`n` Boolean strings. -/
noncomputable def coordinateTruthTable (n : ℕ) (j : Fin n) :
    SignCube (2 ^ n) :=
  fun i ↦ pcppBoolSignEquiv ((booleanStringIndexEquiv n).symm i j)

@[simp] theorem coordinateTruthTable_apply_index
    (w : Fin n → Bool) (j : Fin n) :
    coordinateTruthTable n j (booleanStringIndexEquiv n w) =
      pcppBoolSignEquiv (w j) := by
  simp [coordinateTruthTable]

/-- The truth-table indices of the strings in a fixed property. -/
noncomputable def propertyIndexSet
    (P : (Fin n → Bool) → Prop) : Finset (Fin (2 ^ n)) := by
  classical
  exact Finset.univ.filter fun i ↦ P ((booleanStringIndexEquiv n).symm i)

@[simp] theorem mem_propertyIndexSet
    (P : (Fin n → Bool) → Prop) (w : Fin n → Bool) :
    booleanStringIndexEquiv n w ∈ propertyIndexSet P ↔ P w := by
  classical
  simp [propertyIndexSet]

/-- Transport a sign-valued truth-table tester to the proof region of a Boolean PCPP word. -/
noncomputable def boolTruthTableLiftTester
    (T : NonadaptiveFunctionTester (SignCube N) Sign r) (n : ℕ) :
    NonadaptiveFunctionTester (Sum (Fin n) (Fin (2 ^ N))) Bool r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries seed j :=
    (T.queries seed j).map fun x ↦ Sum.inr (signCubeIndexEquiv N x)
  accept seed values := T.accept seed (fun j ↦ (values j).map pcppBoolSignEquiv)

private theorem boolTruthTableLiftTester_visibleTranscript
    (T : NonadaptiveFunctionTester (SignCube N) Sign r) (n : ℕ)
    (w : Fin n → Bool) (proof : Fin (2 ^ N) → Bool) (seed : T.Seed) :
    (fun j ↦
      (((boolTruthTableLiftTester T n).transcript
        (inputProofWord w proof) seed) j).map pcppBoolSignEquiv) =
      T.transcript (pcppProofFunction proof) seed := by
  funext j
  rw [NonadaptiveFunctionTester.transcript_apply,
    NonadaptiveFunctionTester.transcript_apply]
  cases hquery : T.queries seed j with
  | none => simp [boolTruthTableLiftTester, hquery]
  | some x =>
      simp [boolTruthTableLiftTester, hquery, inputProofWord, pcppProofFunction]

/-- The lift preserves the tested truth table's acceptance probability exactly. -/
theorem boolTruthTableLiftTester_acceptanceProbability
    (T : NonadaptiveFunctionTester (SignCube N) Sign r) (n : ℕ)
    (w : Fin n → Bool) (proof : Fin (2 ^ N) → Bool) :
    (boolTruthTableLiftTester T n).acceptanceProbability (inputProofWord w proof) =
      T.acceptanceProbability (pcppProofFunction proof) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation T.distribution (fun seed : T.Seed ↦
      if T.accept seed (fun j ↦
        (((boolTruthTableLiftTester T n).transcript
          (inputProofWord w proof) seed) j).map pcppBoolSignEquiv) = true
      then 1 else 0) =
    pmfExpectation T.distribution (fun seed : T.Seed ↦
      if T.accept seed (T.transcript (pcppProofFunction proof) seed) = true
      then 1 else 0)
  congr 1
  funext seed
  rw [boolTruthTableLiftTester_visibleTranscript T n w proof seed]

/-- Indices at which the `j`th coordinate truth table has value `-1`. -/
noncomputable def coordinateTrueIndexSet (n : ℕ) (j : Fin n) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i ↦ (booleanStringIndexEquiv n).symm i j = true

@[simp] theorem mem_coordinateTrueIndexSet (n : ℕ) (j : Fin n)
    (i : Fin (2 ^ n)) :
    i ∈ coordinateTrueIndexSet n j ↔
      (booleanStringIndexEquiv n).symm i j = true := by
  simp [coordinateTrueIndexSet]

/-- The subset-indicator sign vector at a coordinate is its full Boolean truth table. -/
theorem subsetIndicatorSign_coordinateTrueIndexSet (n : ℕ) (j : Fin n) :
    subsetIndicatorSign (coordinateTrueIndexSet n j) = coordinateTruthTable n j := by
  funext i
  by_cases h : (booleanStringIndexEquiv n).symm i j = true
  · simp [subsetIndicatorSign, coordinateTruthTable, h]
  · have hfalse : (booleanStringIndexEquiv n).symm i j = false := by
      cases hvalue : (booleanStringIndexEquiv n).symm i j
      · rfl
      · exact False.elim (h hvalue)
    simp [subsetIndicatorSign, coordinateTruthTable, h]

/-- Local correction at a coordinate truth table recovers the corresponding bit of a nearby
dictator with probability at least `1 - 2δ`. -/
theorem coordinateLocalCorrection_correctProbability_ge
    (f : BooleanFunction (2 ^ n)) (j : Fin n) (i : Fin (2 ^ n)) (δ : ℝ)
    (hclose : relativeHammingDist f (dictator i) ≤ δ) :
    1 - 2 * δ ≤
      uniformProbability fun y : F₂Cube (2 ^ n) ↦
        localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
          ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
            pcppBoolSignEquiv ((booleanStringIndexEquiv n).symm i j) := by
  have hparity : parityFunction ({i} : Finset (Fin (2 ^ n))) = dictator i := by
    funext x
    simp [parityFunction, dictator]
  have hresult := subsetLocalCorrection_correctProbability_ge
    (coordinateTrueIndexSet n j) ({i} : Finset (Fin (2 ^ n))) f δ
    (by simpa [hparity] using hclose)
  rw [subsetIndicatorSign_coordinateTrueIndexSet] at hresult
  simpa [hparity, dictator, coordinateTruthTable] using hresult

/-- O'Donnell, Equation (7.1): at rate `λ = .001`, a proof within `200λε` of a dictator
locally corrects every requested bit with probability at least `1 - 400λε`, hence at least
one half for `ε ≤ 1`. -/
theorem equation_7_1
    (f : BooleanFunction (2 ^ n)) (j : Fin n) (i : Fin (2 ^ n))
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hclose : relativeHammingDist f (dictator i) ≤
      200 * (1 / 1000 : ℝ) * ε) :
    (1 - 400 * (1 / 1000 : ℝ) * ε ≤
        uniformProbability fun y : F₂Cube (2 ^ n) ↦
          localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
            ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
              pcppBoolSignEquiv ((booleanStringIndexEquiv n).symm i j)) ∧
      1 / 2 ≤
        uniformProbability fun y : F₂Cube (2 ^ n) ↦
          localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
            ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
              pcppBoolSignEquiv ((booleanStringIndexEquiv n).symm i j) := by
  have hcorrect := coordinateLocalCorrection_correctProbability_ge f j i
    (200 * (1 / 1000 : ℝ) * ε) hclose
  constructor
  · nlinarith only [hcorrect]
  · nlinarith only [hcorrect, hε.2]

/-- Success probability of local correction at one requested Boolean coordinate. -/
noncomputable def coordinateCorrectionProbability
    (f : BooleanFunction (2 ^ n)) (j : Fin n) (bit : Bool) : ℝ :=
  uniformProbability fun y : F₂Cube (2 ^ n) ↦
    localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
      ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
        pcppBoolSignEquiv bit

def coordinateConsistencyTranscriptAccept (values : Fin 3 → Option Bool) : Bool :=
  match values 0, values 1, values 2 with
  | some inputBit, some left, some right =>
      decide (pcppBoolSignEquiv left * pcppBoolSignEquiv right =
        pcppBoolSignEquiv inputBit)
  | _, _, _ => false

/-- The three-query consistency test compares one alleged input bit with its two-query local
correction from the alleged proof truth table. -/
@[reducible] noncomputable def coordinateConsistencyFunctionTester
    (n : ℕ) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ (2 ^ n)))) Bool 3 where
  Seed := Fin n × F₂Cube (2 ^ n)
  seedFintype := inferInstance
  distribution := uniformPMF (Fin n × F₂Cube (2 ^ n))
  queries seed :=
    let j := seed.1
    let y := seed.2
    let x := (binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)
    ![some (Sum.inl j),
      some (Sum.inr (signCubeIndexEquiv (2 ^ n)
        (binaryCubeSignEquiv (2 ^ n) y))),
      some (Sum.inr (signCubeIndexEquiv (2 ^ n)
        (binaryCubeSignEquiv (2 ^ n) (x + y))))]
  accept _ := coordinateConsistencyTranscriptAccept

/-- Acceptance of the consistency component is the coordinate average of local-correction
success probabilities. -/
theorem coordinateConsistencyFunctionTester_acceptanceProbability [NeZero n]
    (w : Fin n → Bool) (proof : Fin (2 ^ (2 ^ n)) → Bool) :
    (coordinateConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) =
      𝔼 j : Fin n,
        coordinateCorrectionProbability (pcppProofFunction proof) j (w j) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (coordinateConsistencyFunctionTester n).distribution =
    uniformPMF (coordinateConsistencyFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [coordinateConsistencyFunctionTester,
    NonadaptiveFunctionTester.transcript_apply,
    coordinateConsistencyTranscriptAccept, Fin.isValue, Matrix.cons_val_zero,
    Option.map_some, Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq,
    inputProofWord]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro j _
  rw [coordinateCorrectionProbability, uniformProbability]
  rfl

/-- Local correction of the truth table of a dictator returns the corresponding original
Boolean coordinate on every correction seed. -/
theorem coordinateLocalCorrection_dictator
    (w : Fin n → Bool) (j : Fin n) (y : F₂Cube (2 ^ n)) :
    localCorrection
        (fun z ↦ dictator (booleanStringIndexEquiv n w)
          (binaryCubeSignEquiv (2 ^ n) z))
        ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
      pcppBoolSignEquiv (w j) := by
  let x := (binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)
  have hx : signEncode (x (booleanStringIndexEquiv n w)) =
      pcppBoolSignEquiv (w j) := by
    calc
      signEncode (x (booleanStringIndexEquiv n w)) =
          coordinateTruthTable n j (booleanStringIndexEquiv n w) := by
        exact congrFun ((binaryCubeSignEquiv (2 ^ n)).apply_symm_apply
          (coordinateTruthTable n j)) (booleanStringIndexEquiv n w)
      _ = pcppBoolSignEquiv (w j) := coordinateTruthTable_apply_index w j
  change signEncode (y (booleanStringIndexEquiv n w)) *
      signEncode ((x + y) (booleanStringIndexEquiv n w)) =
        pcppBoolSignEquiv (w j)
  rw [Pi.add_apply, signEncode_add, hx]
  calc
    signEncode (y (booleanStringIndexEquiv n w)) *
        (pcppBoolSignEquiv (w j) *
          signEncode (y (booleanStringIndexEquiv n w))) =
        pcppBoolSignEquiv (w j) *
          (signEncode (y (booleanStringIndexEquiv n w)) *
            signEncode (y (booleanStringIndexEquiv n w))) := by ac_rfl
    _ = pcppBoolSignEquiv (w j) := by rw [Int.units_mul_self, mul_one]

/-- The proof-test component applies Theorem 7.9 to the truth-table indices of a property. -/
noncomputable def propertyTruthTableFunctionTester
    (P : (Fin n → Bool) → Prop) :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ (2 ^ n)))) Bool 3 :=
  boolTruthTableLiftTester
    (dictatorSubclassFunctionTester (propertyIndexSet P)) n

/-- Theorem 7.16's verifier uniformly chooses the property truth-table test or the input/proof
consistency test. -/
noncomputable def arbitraryPropertyPCPPSystem
    (P : (Fin n → Bool) → Prop) [NeZero n] :
    PCPPSystem Bool n (2 ^ (2 ^ n)) 3 where
  verifier := uniformMixtureFunctionTester two_pos
    ![propertyTruthTableFunctionTester P,
      coordinateConsistencyFunctionTester n]

/-- The two components give the verifier acceptance probability as their arithmetic mean. -/
theorem arbitraryPropertyPCPPSystem_acceptanceProbability
    (P : (Fin n → Bool) → Prop) [NeZero n]
    (w : Fin n → Bool) (proof : Fin (2 ^ (2 ^ n)) → Bool) :
    (arbitraryPropertyPCPPSystem P).acceptanceProbability w proof =
      ((propertyTruthTableFunctionTester P).acceptanceProbability
          (inputProofWord w proof) +
        (coordinateConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof)) / 2 := by
  rw [PCPPSystem.acceptanceProbability, arbitraryPropertyPCPPSystem,
    uniformMixtureFunctionTester_acceptanceProbability,
    Fintype.expect_eq_sum_div_card]
  norm_num

/-- The encoded dictator truth table is a perfect proof for every member of the property. -/
theorem arbitraryPropertyPCPPSystem_complete
    (P : (Fin n → Bool) → Prop) [NeZero n]
    (w : Fin n → Bool) (hw : P w) :
    (arbitraryPropertyPCPPSystem P).acceptanceProbability w
        (encodeBooleanFunctionProof (dictator (booleanStringIndexEquiv n w))) = 1 := by
  rw [arbitraryPropertyPCPPSystem_acceptanceProbability]
  have hproof :
      (propertyTruthTableFunctionTester P).acceptanceProbability
          (inputProofWord w
            (encodeBooleanFunctionProof (dictator (booleanStringIndexEquiv n w)))) = 1 := by
    rw [propertyTruthTableFunctionTester,
      boolTruthTableLiftTester_acceptanceProbability,
      pcppProofFunction_encodeBooleanFunctionProof]
    exact (dictatorSubclass_isLocalTester (propertyIndexSet P)).2.1 _
      ⟨booleanStringIndexEquiv n w, (mem_propertyIndexSet P w).2 hw, rfl⟩
  have hconsistency :
      (coordinateConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w
            (encodeBooleanFunctionProof (dictator (booleanStringIndexEquiv n w)))) = 1 := by
    rw [coordinateConsistencyFunctionTester_acceptanceProbability]
    simp only [pcppProofFunction_encodeBooleanFunctionProof]
    have hcoordinate (j : Fin n) :
        coordinateCorrectionProbability (dictator (booleanStringIndexEquiv n w)) j (w j) = 1 := by
      rw [coordinateCorrectionProbability, uniformProbability]
      calc
        (𝔼 y : F₂Cube (2 ^ n),
            if localCorrection
                (fun z ↦ dictator (booleanStringIndexEquiv n w)
                  (binaryCubeSignEquiv (2 ^ n) z))
                ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
                  pcppBoolSignEquiv (w j) then (1 : ℝ) else 0) =
            𝔼 _y : F₂Cube (2 ^ n), (1 : ℝ) := by
          apply Finset.expect_congr rfl
          intro y _
          simp [coordinateLocalCorrection_dictator w j y]
        _ = 1 := Fintype.expect_const 1
    simp_rw [hcoordinate]
    exact Fintype.expect_const 1
  rw [hproof, hconsistency]
  norm_num

private theorem coordinateCorrectionProbability_le_one
    (f : BooleanFunction (2 ^ n)) (j : Fin n) (bit : Bool) :
    coordinateCorrectionProbability f j bit ≤ 1 := by
  classical
  rw [coordinateCorrectionProbability, uniformProbability]
  calc
    (𝔼 y : F₂Cube (2 ^ n),
        if localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
            ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y =
              pcppBoolSignEquiv bit then (1 : ℝ) else 0) ≤
        𝔼 _y : F₂Cube (2 ^ n), (1 : ℝ) := by
      apply Finset.expect_le_expect
      intro y _
      split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const 1

/-- If local correction returns a reference bit with probability at least one half, then at a
disagreeing alleged input bit the consistency test rejects with probability at least one half. -/
private theorem half_mismatch_le_coordinateCorrection_rejection
    (f : BooleanFunction (2 ^ n)) (w w₀ : Fin n → Bool) (j : Fin n)
    (hcorrect : 1 / 2 ≤ coordinateCorrectionProbability f j (w₀ j)) :
    (if w j ≠ w₀ j then (1 / 2 : ℝ) else 0) ≤
      1 - coordinateCorrectionProbability f j (w j) := by
  by_cases hsame : w j = w₀ j
  · simp only [hsame, ne_eq, not_true_eq_false, if_false]
    exact sub_nonneg.mpr (coordinateCorrectionProbability_le_one f j (w₀ j))
  · let output : F₂Cube (2 ^ n) → Sign := fun y ↦
      localCorrection (fun z ↦ f (binaryCubeSignEquiv (2 ^ n) z))
        ((binaryCubeSignEquiv (2 ^ n)).symm (coordinateTruthTable n j)) y
    have hpartition :
        uniformProbability (fun y ↦ output y = 1) +
          uniformProbability (fun y ↦ output y = -1) = 1 :=
      uniformProbability_sign_eq_one_add_neg_one_eq_one output
    have hmismatch : w j ≠ w₀ j := hsame
    rw [if_pos hmismatch]
    cases hw : w j <;> cases hw₀ : w₀ j
    · exact False.elim (hmismatch (by rw [hw, hw₀]))
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = 1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = -1) := by
        simpa [coordinateCorrectionProbability, output, hw₀] using hcorrect
      nlinarith
    · change 1 / 2 ≤ 1 - uniformProbability (fun y ↦ output y = -1)
      have hcorrect' : 1 / 2 ≤ uniformProbability (fun y ↦ output y = 1) := by
        simpa [coordinateCorrectionProbability, output, hw₀] using hcorrect
      nlinarith
    · exact False.elim (hmismatch (by rw [hw, hw₀]))

/-- Coordinatewise local-correction success lower-bounds the consistency rejection probability
by half the relative Hamming distance of the input strings. -/
private theorem half_relativeHammingDist_le_coordinateConsistency_rejection [NeZero n]
    (f : BooleanFunction (2 ^ n)) (proof : Fin (2 ^ (2 ^ n)) → Bool)
    (hproof : pcppProofFunction proof = f) (w w₀ : Fin n → Bool)
    (hcorrect : ∀ j, 1 / 2 ≤ coordinateCorrectionProbability f j (w₀ j)) :
    (1 / 2 : ℝ) * relativeHammingDist w w₀ ≤
      1 - (coordinateConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) := by
  rw [coordinateConsistencyFunctionTester_acceptanceProbability]
  simp only [hproof]
  rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability,
    Finset.mul_expect]
  calc
    (𝔼 j : Fin n,
        (1 / 2 : ℝ) * if w j ≠ w₀ j then 1 else 0) ≤
        𝔼 j : Fin n,
          (1 - coordinateCorrectionProbability f j (w j)) := by
      apply Finset.expect_le_expect
      intro j _
      simpa [mul_ite] using
        half_mismatch_le_coordinateCorrection_rejection f w w₀ j (hcorrect j)
    _ = 1 - 𝔼 j : Fin n,
        coordinateCorrectionProbability f j (w j) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]

/-- High acceptance of Theorem 7.16's verifier yields an input within `ε` of the property.
The empty-property case is discharged by the property component itself. -/
theorem arbitraryPropertyPCPPSystem_close_of_acceptanceProbability_ge
    (P : (Fin n → Bool) → Prop) [NeZero n]
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Bool) (proof : Fin (2 ^ (2 ^ n)) → Bool)
    (haccept : 1 - (1 / 1000 : ℝ) * ε ≤
      (arbitraryPropertyPCPPSystem P).acceptanceProbability w proof) :
    IsCloseToProperty ε w P := by
  classical
  have hoverall :
      1 - ((1 / 500 : ℝ) / (2 : ℕ)) * ε ≤
        (uniformMixtureFunctionTester two_pos
          ![propertyTruthTableFunctionTester P,
            coordinateConsistencyFunctionTester n]).acceptanceProbability
          (inputProofWord w proof) := by
    change 1 - ((1 / 500 : ℝ) / (2 : ℕ)) * ε ≤
      (arbitraryPropertyPCPPSystem P).acceptanceProbability w proof
    have hrate : ((1 / 500 : ℝ) / (2 : ℕ)) * ε = (1 / 1000 : ℝ) * ε := by
      ring
    rw [hrate]
    exact haccept
  have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
    two_pos
    ![propertyTruthTableFunctionTester P,
      coordinateConsistencyFunctionTester n]
    (inputProofWord w proof) (1 / 500 : ℝ) ε hoverall
  have hproperty :
      1 - (1 / 500 : ℝ) * ε ≤
        (propertyTruthTableFunctionTester P).acceptanceProbability
          (inputProofWord w proof) := by
    simpa using hcomponent 0
  have hconsistency :
      1 - (1 / 500 : ℝ) * ε ≤
        (coordinateConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof) := by
    simpa using hcomponent 1
  rw [propertyTruthTableFunctionTester,
    boolTruthTableLiftTester_acceptanceProbability] at hproperty
  have hscaled : (ε / 5) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith only [hε.1]
    · nlinarith only [hε.2]
  have hpropertyScaled :
      1 - (1 / 100 : ℝ) * (ε / 5) ≤
        (dictatorSubclassFunctionTester (propertyIndexSet P)).acceptanceProbability
          (pcppProofFunction proof) := by
    have hrate : (1 / 100 : ℝ) * (ε / 5) = (1 / 500 : ℝ) * ε := by
      ring
    rw [hrate]
    exact hproperty
  obtain ⟨g, ⟨i, hiProperty, rfl⟩, hproofClose⟩ :=
    (dictatorSubclass_isLocalTester (propertyIndexSet P)).close_of_acceptanceProbability_ge
      hscaled (pcppProofFunction proof) hpropertyScaled
  change relativeHammingDist (pcppProofFunction proof) (dictator i) ≤ ε / 5 at hproofClose
  let w₀ : Fin n → Bool := (booleanStringIndexEquiv n).symm i
  have hw₀ : P w₀ := by
    have hi := (mem_propertyIndexSet P w₀).1
      (by simpa [w₀] using hiProperty)
    exact hi
  by_cases hnonempty : ∃ u, P u
  · have hproofCloseEquation :
        relativeHammingDist (pcppProofFunction proof) (dictator i) ≤
          200 * (1 / 1000 : ℝ) * ε := by
      calc
        relativeHammingDist (pcppProofFunction proof) (dictator i) ≤ ε / 5 :=
          hproofClose
        _ = 200 * (1 / 1000 : ℝ) * ε := by ring
    have hcorrect (j : Fin n) :
        1 / 2 ≤ coordinateCorrectionProbability (pcppProofFunction proof) j (w₀ j) := by
      have hequation :=
        (equation_7_1 (pcppProofFunction proof) j i ε hε hproofCloseEquation).2
      simpa [coordinateCorrectionProbability, w₀] using hequation
    have hdistanceBound :=
      half_relativeHammingDist_le_coordinateConsistency_rejection
        (pcppProofFunction proof) proof rfl w w₀ hcorrect
    have hrejectionBound :
        1 - (coordinateConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof) ≤ (1 / 500 : ℝ) * ε := by
      linarith
    refine ⟨w₀, hw₀, ?_⟩
    have hhalf :
        (1 / 2 : ℝ) * relativeHammingDist w w₀ ≤ (1 / 500 : ℝ) * ε :=
      hdistanceBound.trans hrejectionBound
    calc
      relativeHammingDist w w₀ =
          2 * ((1 / 2 : ℝ) * relativeHammingDist w w₀) := by ring
      _ ≤ 2 * ((1 / 500 : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hhalf (by norm_num)
      _ ≤ ε := by nlinarith only [hε.1]
  · exact False.elim (hnonempty ⟨w₀, hw₀⟩)

/-- O'Donnell, Theorem 7.16: every nonempty-length Boolean string property has a three-query
PCPP with proof length exactly `2^(2^n)` and rejection rate `.001`. -/
theorem arbitraryPropertyPCPPSystem_isPCPP
    (P : (Fin n → Bool) → Prop) [NeZero n] :
    IsPCPP (arbitraryPropertyPCPPSystem P) P (1 / 1000 : ℝ) := by
  apply isPCPP_of_exists_close_of_acceptanceProbability_ge
  · norm_num
  · intro w hw
    exact ⟨encodeBooleanFunctionProof (dictator (booleanStringIndexEquiv n w)),
      arbitraryPropertyPCPPSystem_complete P w hw⟩
  · exact arbitraryPropertyPCPPSystem_close_of_acceptanceProbability_ge P

/-- The exact semantic resource description supplied by Theorem 7.16. -/
noncomputable def arbitraryPropertyPCPPDescription
    (P : (Fin n → Bool) → Prop) [NeZero n] : PCPPDescription n P where
  proofLength := 2 ^ (2 ^ n)
  queryCount := 3
  system := arbitraryPropertyPCPPSystem P
  rejectionRate := 1 / 1000
  isPCPP := arbitraryPropertyPCPPSystem_isPCPP P

/-- The existential book-facing form of Theorem 7.16, retaining its exact proof length,
query count, and rejection rate. -/
theorem exists_arbitraryPropertyPCPPSystem
    (P : (Fin n → Bool) → Prop) [NeZero n] :
    ∃ V : PCPPSystem Bool n (2 ^ (2 ^ n)) 3,
      IsPCPP V P (1 / 1000 : ℝ) :=
  ⟨arbitraryPropertyPCPPSystem P, arbitraryPropertyPCPPSystem_isPCPP P⟩

/-- The pure semantic reduction in Theorem 7.18 applies Theorem 7.16 to the property accepted
by the input circuit. Its output-sensitive running-time certification belongs to the complexity
adapter. -/
noncomputable def exhaustiveCircuitSemanticPCPPReduction : SemanticPCPPReduction :=
  fun C ↦ arbitraryPropertyPCPPDescription C.acceptedProperty

/-- O'Donnell, Theorem 7.18, semantic part: the exhaustive circuit reduction has proof length
`2^(2^n)`, three queries, and rejection rate `.001`. -/
theorem exhaustiveCircuitSemanticPCPPReduction_resources [NeZero n]
    (C : BooleanCircuit n) :
    (exhaustiveCircuitSemanticPCPPReduction C).proofLength = 2 ^ (2 ^ n) ∧
      (exhaustiveCircuitSemanticPCPPReduction C).queryCount = 3 ∧
        (exhaustiveCircuitSemanticPCPPReduction C).rejectionRate = (1 / 1000 : ℝ) := by
  simp [exhaustiveCircuitSemanticPCPPReduction, arbitraryPropertyPCPPDescription]

end FABL
