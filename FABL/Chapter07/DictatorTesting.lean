/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter01.BLR
public import FABL.Chapter02.Arrow
public import FABL.Chapter06.F₂Polynomials.Encoding

/-!
# Dictator testing

Book items: Definitions 7.1 and 7.2, Example 7.3, NAE Test, Theorems 7.5--7.7,
Remark 7.8, and Theorem 7.9.

Formalization of Section 7.1 of O'Donnell's *Analysis of Boolean Functions*.
-/

open Finset
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

universe u v

variable {n : ℕ}

/-- O'Donnell, Definition 7.1: a finite nonadaptive tester making at most `r` queries.

The random seed fixes every query before the oracle is consulted. An unused query slot is
represented by `none`, and the deterministic acceptance predicate receives only the seed and the
resulting query transcript. In particular, it has no access to the tested function. -/
structure NonadaptiveFunctionTester (Domain : Type u) (Codomain : Type v) (r : ℕ) where
  /-- The finite source of the tester's randomness. -/
  Seed : Type (max u v)
  /-- Finiteness witness for the tester's seed space. -/
  seedFintype : Fintype Seed
  /-- Probability law used to sample a seed. -/
  distribution : PMF Seed
  /-- The query address at each nonadaptive transcript position. -/
  queries : Seed → Fin r → Option Domain
  /-- Deterministic acceptance predicate on the answered transcript. -/
  accept : Seed → (Fin r → Option Codomain) → Bool

/-- The finite seed space carried by a tester supplies its local `Fintype` instance. -/
instance NonadaptiveFunctionTester.instFintypeSeed
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r) : Fintype T.Seed :=
  T.seedFintype

/-- A probability mass function carried by a tester witnesses that its seed type is nonempty. -/
noncomputable instance NonadaptiveFunctionTester.instNonemptySeed
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r) : Nonempty T.Seed :=
  ⟨Classical.choose T.distribution.support_nonempty⟩

/-- The values visible to a nonadaptive tester after its queries are answered. -/
def NonadaptiveFunctionTester.transcript
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) (seed : T.Seed) : Fin r → Option Codomain :=
  fun j ↦ (T.queries seed j).map f

/-- Pointwise evaluation of the query transcript. -/
@[simp] theorem NonadaptiveFunctionTester.transcript_apply
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) (seed : T.Seed) (j : Fin r) :
    T.transcript f seed j = (T.queries seed j).map f := rfl

/-- The deterministic outcome of a tester on one random seed. -/
def NonadaptiveFunctionTester.accepts
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) (seed : T.Seed) : Prop :=
  T.accept seed (T.transcript f seed) = true

/-- Acceptance probability of a finite nonadaptive tester. -/
noncomputable def NonadaptiveFunctionTester.acceptanceProbability
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) : ℝ := by
  classical
  exact @pmfExpectation T.Seed T.seedFintype T.distribution fun seed ↦
    if T.accept seed (T.transcript f seed) = true then 1 else 0

/-- Rejection probability of a finite nonadaptive tester. -/
noncomputable def NonadaptiveFunctionTester.rejectionProbability
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) : ℝ :=
  1 - T.acceptanceProbability f

/-- Every tester acceptance probability is at most one. -/
theorem NonadaptiveFunctionTester.acceptanceProbability_le_one
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) :
    T.acceptanceProbability f ≤ 1 := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  calc
    pmfExpectation T.distribution
        (fun seed ↦ if T.accept seed (T.transcript f seed) = true then 1 else 0) ≤
        pmfExpectation T.distribution (fun _ ↦ 1) := by
      apply pmfExpectation_mono
      intro seed
      split_ifs <;> norm_num
    _ = 1 := pmfExpectation_const_one T.distribution

/-- Every tester acceptance probability is nonnegative. -/
theorem NonadaptiveFunctionTester.acceptanceProbability_nonneg
    {Domain : Type u} {Codomain : Type v} {r : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) :
    0 ≤ T.acceptanceProbability f := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  calc
    0 = pmfExpectation T.distribution (fun _ ↦ 0) :=
      (pmfExpectation_const T.distribution 0).symm
    _ ≤
        pmfExpectation T.distribution
          (fun seed ↦ if T.accept seed (T.transcript f seed) = true then 1 else 0) := by
      apply pmfExpectation_mono
      intro seed
      split_ifs <;> norm_num
    _ = _ := rfl

/-- On any finite nonempty domain, a sign-valued random variable equals exactly one of the two
signs. -/
theorem uniformProbability_sign_eq_one_add_neg_one_eq_one
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → Sign) :
    uniformProbability (fun x ↦ f x = 1) +
      uniformProbability (fun x ↦ f x = -1) = 1 := by
  classical
  rw [uniformProbability, uniformProbability, ← Finset.expect_add_distrib]
  calc
    (𝔼 x, ((if f x = 1 then (1 : ℝ) else 0) +
      (if f x = -1 then (1 : ℝ) else 0))) = 𝔼 _x : Ω, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro x _
      rcases Int.units_eq_one_or (f x) with h | h <;> simp [h]
    _ = 1 := Fintype.expect_const 1

/-- O'Donnell, Definition 7.2: `T` locally tests `P` with rejection rate `λ`.

The second conjunct is the book's strict soundness formulation: every function farther than
`ε` from every member of `P` is rejected with probability strictly greater than `λ * ε`. -/
def IsLocalTester
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β] {r : ℕ}
    (T : NonadaptiveFunctionTester Ω β r) (P : (Ω → β) → Prop)
    (rate : ℝ) : Prop :=
  0 < rate ∧
    (∀ f, P f → T.acceptanceProbability f = 1) ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ f,
        (∀ g, P g → IsFar ε f g) →
          rate * ε < T.rejectionProbability f

/-- The equivalent high-acceptance conclusion in Definition 7.2. -/
theorem IsLocalTester.close_of_acceptanceProbability_ge
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β] {r : ℕ}
    {T : NonadaptiveFunctionTester Ω β r} {P : (Ω → β) → Prop}
    {rate ε : ℝ} (hT : IsLocalTester T P rate) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (f : Ω → β) (haccept : 1 - rate * ε ≤ T.acceptanceProbability f) :
    IsCloseToProperty ε f P := by
  classical
  by_contra hclose
  have hfar : ∀ g, P g → IsFar ε f g := by
    intro g hg
    rw [IsFar]
    exact lt_of_not_ge fun hdist ↦ hclose ⟨g, hg, hdist⟩
  have hsound := hT.2.2 ε hε f hfar
  rw [NonadaptiveFunctionTester.rejectionProbability] at hsound
  linarith

/-- The high-acceptance implication suffices to prove the strict soundness formulation of a
local tester. -/
theorem isLocalTester_of_close_of_acceptanceProbability_ge
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β] {r : ℕ}
    (T : NonadaptiveFunctionTester Ω β r) (P : (Ω → β) → Prop)
    (rate : ℝ) (hrate : 0 < rate)
    (hcomplete : ∀ f, P f → T.acceptanceProbability f = 1)
    (hclose : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ f,
      1 - rate * ε ≤ T.acceptanceProbability f → IsCloseToProperty ε f P) :
    IsLocalTester T P rate := by
  refine ⟨hrate, hcomplete, ?_⟩
  intro ε hε f hfar
  rw [NonadaptiveFunctionTester.rejectionProbability]
  by_contra hsound
  have haccept : 1 - rate * ε ≤ T.acceptanceProbability f := by linarith
  obtain ⟨g, hg, hdist⟩ := hclose ε hε f haccept
  exact (not_lt_of_ge hdist) (hfar g hg)

def blrTranscriptAccept (values : Fin 3 → Option 𝔽₂) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide (a + b = c)
  | _, _, _ => false

/-- The three-query BLR test as a finite nonadaptive tester. -/
@[reducible] noncomputable def blrFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (F₂Cube n) 𝔽₂ 3 where
  Seed := F₂Cube n × F₂Cube n
  seedFintype := inferInstance
  distribution := uniformPMF (F₂Cube n × F₂Cube n)
  queries seed := ![some seed.1, some seed.2, some (seed.1 + seed.2)]
  accept _ := blrTranscriptAccept

/-- The finite tester's acceptance probability is the BLR acceptance probability from Chapter 1. -/
theorem blrFunctionTester_acceptanceProbability (f : F₂Cube n → 𝔽₂) :
    (blrFunctionTester n).acceptanceProbability f = blrAcceptanceProbability f := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (blrFunctionTester n).distribution =
    uniformPMF (blrFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [blrFunctionTester, blrTranscriptAccept]
  simp only [NonadaptiveFunctionTester.transcript_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Option.map_some, Matrix.cons_val_one,
    Matrix.cons_val, decide_eq_true_eq]
  change (𝔼 seed : F₂Cube n × F₂Cube n,
    if f seed.1 + f seed.2 = f (seed.1 + seed.2) then (1 : ℝ) else 0) =
      blrAcceptanceProbability f
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [blrAcceptanceProbability]
  simp only [blrAccepts]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  by_cases h : f x + f y = f (x + y) <;> simp [h]

/-- Linear functions pass every BLR test seed. -/
theorem blrFunctionTester_complete (f : F₂Cube n → 𝔽₂) (hf : IsF₂Linear f) :
    (blrFunctionTester n).acceptanceProbability f = 1 := by
  classical
  rw [blrFunctionTester_acceptanceProbability]
  rw [blrAcceptanceProbability]
  calc
    (𝔼 x, 𝔼 y, if blrAccepts f x y then (1 : ℝ) else 0) =
        𝔼 x, 𝔼 _y : F₂Cube n, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      simp [blrAccepts, (hf x y).symm]
    _ = 1 := by simp

/-- O'Donnell, Example 7.3: BLR is a three-query local tester for binary linear functions,
with rejection rate one. -/
theorem blrFunctionTester_isLocalTester :
    IsLocalTester (blrFunctionTester n) IsF₂Linear 1 := by
  apply isLocalTester_of_close_of_acceptanceProbability_ge
  · norm_num
  · exact blrFunctionTester_complete
  · intro ε hε f haccept
    let δ := 1 - blrAcceptanceProbability f
    obtain ⟨g, hg, hdist⟩ :=
      close_to_linear_of_blrAcceptanceProbability_eq f δ (by simp [δ])
    refine ⟨g, hg, hdist.trans ?_⟩
    rw [blrFunctionTester_acceptanceProbability] at haccept
    dsimp [δ]
    linarith

/-- The class of positive dictators. The negated dictators are deliberately excluded. -/
def IsDictator (f : BooleanFunction n) : Prop :=
  ∃ i : Fin n, f = dictator i

/-- The subclass of positive dictators whose coordinates lie in the fixed set `S`. -/
def IsDictatorIn (S : Finset (Fin n)) (f : BooleanFunction n) : Prop :=
  ∃ i ∈ S, f = dictator i

def signBlrTranscriptAccept (values : Fin 3 → Option Sign) : Bool :=
  match values 0, values 1, values 2 with
  | some a, some b, some c => decide (a * b = c)
  | _, _, _ => false

/-- BLR transported explicitly to the sign cube. -/
@[reducible] noncomputable def signBlrFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 where
  Seed := F₂Cube n × F₂Cube n
  seedFintype := inferInstance
  distribution := uniformPMF (F₂Cube n × F₂Cube n)
  queries seed :=
    ![some (binaryCubeSignEquiv n seed.1),
      some (binaryCubeSignEquiv n seed.2),
      some (binaryCubeSignEquiv n (seed.1 + seed.2))]
  accept _ := signBlrTranscriptAccept

private theorem signBlr_accepts_iff_blrAccepts
    (f : BooleanFunction n) (x y : F₂Cube n) :
    (signBlrFunctionTester n).accepts f (x, y) ↔
      blrAccepts (booleanFunctionF₂Encoding f) x y := by
  simp only [NonadaptiveFunctionTester.accepts, signBlrTranscriptAccept,
    NonadaptiveFunctionTester.transcript, Fin.isValue, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq, blrAccepts]
  rw [← signEncode_booleanFunctionF₂Encoding f x,
    ← signEncode_booleanFunctionF₂Encoding f y,
    ← signEncode_booleanFunctionF₂Encoding f (x + y), ← signEncode_add]
  exact binarySignEquiv.injective.eq_iff

/-- Sign-cube BLR has exactly the Chapter 1 BLR acceptance probability after the canonical
binary encoding. -/
theorem signBlrFunctionTester_acceptanceProbability (f : BooleanFunction n) :
    (signBlrFunctionTester n).acceptanceProbability f =
      blrAcceptanceProbability (booleanFunctionF₂Encoding f) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (signBlrFunctionTester n).distribution =
    uniformPMF (signBlrFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [signBlrFunctionTester]
  simp only [signBlrTranscriptAccept, Fin.isValue,
    NonadaptiveFunctionTester.transcript_apply, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq]
  change (𝔼 seed : F₂Cube n × F₂Cube n,
    if f (binaryCubeSignEquiv n seed.1) * f (binaryCubeSignEquiv n seed.2) =
        f (binaryCubeSignEquiv n (seed.1 + seed.2)) then (1 : ℝ) else 0) =
      blrAcceptanceProbability (booleanFunctionF₂Encoding f)
  rw [← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  have hiff :
      f (binaryCubeSignEquiv n x) * f (binaryCubeSignEquiv n y) =
          f (binaryCubeSignEquiv n (x + y)) ↔
        blrAccepts (booleanFunctionF₂Encoding f) x y := by
    simpa [NonadaptiveFunctionTester.accepts, NonadaptiveFunctionTester.transcript,
      signBlrTranscriptAccept] using signBlr_accepts_iff_blrAccepts f x y
  rw [if_congr hiff rfl rfl]

private theorem signEncode_coordinateSum_local (S : Finset (Fin n)) (x : F₂Cube n) :
    signEncode (coordinateSum S x) = ∏ i ∈ S, signEncode (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coordinateSum]
  | @insert i S hi ih =>
      change signEncode (∑ j ∈ insert i S, x j) =
        ∏ j ∈ insert i S, signEncode (x j)
      rw [Finset.sum_insert hi, signEncode_add, Finset.prod_insert hi]
      simpa [coordinateSum] using congrArg (fun z ↦ signEncode (x i) * z) ih

/-- A binary coordinate sum transported to signs is the usual sign-cube parity. -/
theorem binaryParitySign_transport_eq_parityFunction (S : Finset (Fin n)) :
    (fun x : SignCube n ↦ binaryParitySign S ((binaryCubeSignEquiv n).symm x)) =
      parityFunction S := by
  funext x
  obtain ⟨y, rfl⟩ := (binaryCubeSignEquiv n).surjective x
  rw [Equiv.symm_apply_apply, binaryParitySign, signEncode_coordinateSum_local]
  simp [parityFunction, binaryCubeSignEquiv_apply]

/-- The canonical binary encoding preserves distance to each parity under the explicit cube and
output equivalences. -/
theorem relativeHammingDist_booleanFunctionF₂Encoding_coordinateSum
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    relativeHammingDist (booleanFunctionF₂Encoding f) (coordinateSum S) =
      relativeHammingDist f (parityFunction S) := by
  classical
  rw [← uniformProbability_ne_eq_relativeHammingDist,
    ← uniformProbability_ne_eq_relativeHammingDist]
  unfold uniformProbability
  apply Fintype.expect_equiv (binaryCubeSignEquiv n)
  intro x
  have hparity :
      binaryParitySign S x = parityFunction S (binaryCubeSignEquiv n x) := by
    simpa using congrFun (binaryParitySign_transport_eq_parityFunction S)
      (binaryCubeSignEquiv n x)
  have heq :
      booleanFunctionF₂Encoding f x = coordinateSum S x ↔
        f (binaryCubeSignEquiv n x) = parityFunction S (binaryCubeSignEquiv n x) := by
    constructor
    · intro h
      rw [← hparity, binaryParitySign]
      rw [← h, signEncode_booleanFunctionF₂Encoding]
    · intro h
      apply binarySignEquiv.injective
      change signEncode (booleanFunctionF₂Encoding f x) = signEncode (coordinateSum S x)
      rw [signEncode_booleanFunctionF₂Encoding, ← binaryParitySign, hparity]
      exact h
  by_cases h : booleanFunctionF₂Encoding f x = coordinateSum S x
  · simp [h, heq.mp h]
  · have h' : f (binaryCubeSignEquiv n x) ≠
        parityFunction S (binaryCubeSignEquiv n x) := fun h' ↦ h (heq.mpr h')
    simp [h, h']

/-- High sign-cube BLR acceptance gives closeness to a positive parity, with the same deficit.
This is the bridge that rules out affine (negated) parities. -/
theorem exists_parity_close_of_signBlr_acceptanceProbability_ge
    (f : BooleanFunction n) (η : ℝ)
    (haccept : 1 - η ≤ (signBlrFunctionTester n).acceptanceProbability f) :
    ∃ S : Finset (Fin n), relativeHammingDist f (parityFunction S) ≤ η := by
  let F := booleanFunctionF₂Encoding f
  let δ := 1 - blrAcceptanceProbability F
  obtain ⟨g, hg, hdist⟩ :=
    close_to_linear_of_blrAcceptanceProbability_eq F δ (by simp [δ])
  obtain ⟨S, hS⟩ := (isF₂Linear_iff_exists_coordinateSum g).mp hg
  refine ⟨S, ?_⟩
  rw [← relativeHammingDist_booleanFunctionF₂Encoding_coordinateSum]
  calc
    relativeHammingDist F (coordinateSum S) = relativeHammingDist F g := by
      congr 1
      funext x
      exact (hS x).symm
    _ ≤ δ := hdist
    _ ≤ η := by
      rw [signBlrFunctionTester_acceptanceProbability] at haccept
      dsimp [δ]
      linarith

/-- Positive dictators pass every sign-cube BLR seed. -/
theorem signBlrFunctionTester_complete (i : Fin n) :
    (signBlrFunctionTester n).acceptanceProbability (dictator i) = 1 := by
  rw [signBlrFunctionTester_acceptanceProbability]
  rw [← blrFunctionTester_acceptanceProbability]
  apply blrFunctionTester_complete
  have hencoding :
      booleanFunctionF₂Encoding (dictator i) = fun x : F₂Cube n ↦ x i := by
    funext x
    exact binarySignEquiv.symm_apply_apply (x i)
  rw [hencoding]
  intro x y
  rfl

noncomputable def naeTranscriptAccept (values : Fin 3 → Option Sign) : Bool := by
  classical
  exact match values 0, values 1, values 2 with
    | some a, some b, some c => decide (IsNAE3 ![a, b, c])
    | _, _, _ => false

/-- The NAE Test, with one independent uniform strict ranking per coordinate. -/
@[reducible] noncomputable def naeFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 where
  Seed := RankingProfile n
  seedFintype := inferInstance
  distribution := uniformPMF (RankingProfile n)
  queries p := ![some (pairwiseVotes p 0), some (pairwiseVotes p 1), some (pairwiseVotes p 2)]
  accept _ := naeTranscriptAccept

/-- The NAE Test acceptance probability is the Condorcet-winner probability from Chapter 2. -/
theorem naeFunctionTester_acceptanceProbability (f : BooleanFunction n) :
    (naeFunctionTester n).acceptanceProbability f = condorcetWinnerProbability f := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (naeFunctionTester n).distribution =
    uniformPMF (naeFunctionTester n).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [naeFunctionTester]
  rw [condorcetWinnerProbability]
  apply Finset.expect_congr rfl
  intro p _
  rw [condorcetWinnerIndicator_eq_nae3]
  simp only [naeTranscriptAccept, Fin.isValue,
    NonadaptiveFunctionTester.transcript_apply, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, Matrix.cons_val, decide_eq_true_eq]
  change (if IsNAE3 (societalOutcome f p) then (1 : ℝ) else 0) =
    nae3Indicator (societalOutcome f p)
  rfl

/-- Every positive or negative dictator passes the NAE Test. -/
theorem naeFunctionTester_complete_signedDictator (i : Fin n) (negated : Bool) :
    (naeFunctionTester n).acceptanceProbability (signedDictator i negated) = 1 := by
  rw [naeFunctionTester_acceptanceProbability, condorcetWinnerProbability]
  have hpoint (p : RankingProfile n) :
      (if HasSocietalCondorcetWinner (signedDictator i negated) p then (1 : ℝ) else 0) = 1 := by
    have hnae : IsNAE3 (societalOutcome (signedDictator i negated) p) := by
      cases negated <;> cases hpi : p i <;>
        simp [signedDictator, societalOutcome, pairwiseVotes, dictator,
          IsNAE3, rankingPreference, hpi]
    have hcondorcet := (hasCondorcetWinner_iff_isNAE3 _).mpr hnae
    simp [HasSocietalCondorcetWinner, hcondorcet]
  simp_rw [hpoint]
  exact Fintype.expect_const 1

/-- The level-one conclusion in O'Donnell, Theorem 7.5, reusing Corollary 2.59. -/
theorem naeTest_levelOneWeight_ge
    (f : BooleanFunction n) (ε : ℝ)
    (haccept : (naeFunctionTester n).acceptanceProbability f = 1 - ε) :
    1 - (9 / 2 : ℝ) * ε ≤ fourierWeightAtLevel 1 f.toReal := by
  have hbound := condorcetWinnerProbability_le f
  rw [← naeFunctionTester_acceptanceProbability, haccept] at hbound
  linarith

/-- O'Donnell, Theorem 7.5: NAE acceptance `1 - ε` makes `f` `O(ε)`-close to a signed
dictator. The displayed universal constant closes the large-error case by the trivial distance
bound, while the small-error case delegates to FKN. -/
theorem naeTest_close_to_signedDictator
    (f : BooleanFunction n) (hn : 0 < n) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (haccept : (naeFunctionTester n).acceptanceProbability f = 1 - ε) :
    ∃ i : Fin n, ∃ negated : Bool,
      relativeHammingDist f (signedDictator i negated) ≤ 7205 * ε := by
  by_cases hsmall : (9 / 2 : ℝ) * ε ≤ (1 : ℝ) / 1600
  · obtain ⟨i, negated, hdist⟩ :=
      exists_signedDictator_relativeHammingDist_le_of_condorcetWinnerProbability_eq_one_sub
        f ε (by simpa [naeFunctionTester_acceptanceProbability] using haccept) hε₀ hsmall
    refine ⟨i, negated, hdist.trans ?_⟩
    nlinarith
  · let i : Fin n := ⟨0, hn⟩
    refine ⟨i, false, (relativeHammingDist_le_one f (signedDictator i false)).trans ?_⟩
    have hlarge : (1 : ℝ) / 1600 < (9 / 2 : ℝ) * ε := lt_of_not_ge hsmall
    nlinarith

/-- Fourier mass at level one together with a coefficient off level one cannot exceed total
Parseval mass. -/
theorem fourierWeightAtLevel_one_add_coeff_sq_le_one_of_card_ne_one
    (f : BooleanFunction n) (S : Finset (Fin n)) (hcard : S.card ≠ 1) :
    fourierWeightAtLevel 1 f.toReal + fourierCoeff f.toReal S ^ 2 ≤ 1 := by
  classical
  let levelOne := (Finset.univ : Finset (Finset (Fin n))).filter fun T ↦ T.card = 1
  have hS : S ∉ levelOne := by simp [levelOne, hcard]
  have hsubset : insert S levelOne ⊆ (Finset.univ : Finset (Finset (Fin n))) := by simp
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun T _ _ ↦ sq_nonneg (fourierCoeff f.toReal T))
  rw [Finset.sum_insert hS, sum_sq_fourierCoeff_eq_one f] at hsum
  simpa [fourierWeightAtLevel, fourierWeight, levelOne, add_comm] using hsum

/-- The quantitative core shared by the six-query and mixed three-query dictator tests. -/
theorem exists_dictator_close_of_signBlr_and_nae_acceptance_ge
    (f : BooleanFunction n) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hblr : 1 - (1 / 10 : ℝ) * ε ≤
      (signBlrFunctionTester n).acceptanceProbability f)
    (hnae : 1 - (1 / 10 : ℝ) * ε ≤
      (naeFunctionTester n).acceptanceProbability f) :
    ∃ i : Fin n, relativeHammingDist f (dictator i) ≤ ε := by
  have hweight :
      1 - (9 / 20 : ℝ) * ε ≤ fourierWeightAtLevel 1 f.toReal := by
    have hbound := condorcetWinnerProbability_le f
    rw [← naeFunctionTester_acceptanceProbability] at hbound
    linarith
  obtain ⟨S, hdist⟩ :=
    exists_parity_close_of_signBlr_acceptanceProbability_ge f ((1 / 10 : ℝ) * ε) hblr
  have hcoeff :
      1 - (1 / 5 : ℝ) * ε ≤ fourierCoeff f.toReal S := by
    have hcorr := uniformInner_eq_one_sub_two_mul_relativeHammingDist f (parityFunction S)
    rw [parityFunction_toReal, ← fourierCoeff_eq_uniformInner] at hcorr
    linarith
  have hcard : S.card = 1 := by
    by_contra hcard
    have hmass := fourierWeightAtLevel_one_add_coeff_sq_le_one_of_card_ne_one f S hcard
    have hbase : 0 ≤ 1 - (1 / 5 : ℝ) * ε := by nlinarith [hε.2]
    have hcoeffNonneg : 0 ≤ fourierCoeff f.toReal S := hbase.trans hcoeff
    have hsq :
        (1 - (1 / 5 : ℝ) * ε) ^ 2 ≤ fourierCoeff f.toReal S ^ 2 := by
      nlinarith [sq_nonneg
        (fourierCoeff f.toReal S - (1 - (1 / 5 : ℝ) * ε))]
    nlinarith [hε.1, hε.2]
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, ?_⟩
  have hparity : parityFunction ({i} : Finset (Fin n)) = dictator i := by
    funext x
    simp [parityFunction, dictator]
  rw [hparity] at hdist
  nlinarith [hε.1]

/-- Run two nonadaptive testers independently and accept exactly when both accept. -/
noncomputable def andFunctionTester
    {Domain : Type u} {Codomain : Type v} {r s : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (U : NonadaptiveFunctionTester Domain Codomain s) :
    NonadaptiveFunctionTester Domain Codomain (r + s) := by
  letI : Fintype T.Seed := T.seedFintype
  letI : Fintype U.Seed := U.seedFintype
  exact
    { Seed := T.Seed × U.Seed
      seedFintype := inferInstance
      distribution := T.distribution.bind fun t ↦ U.distribution.map fun u ↦ (t, u)
      queries := fun seed ↦ Fin.addCases (T.queries seed.1) (U.queries seed.2)
      accept := fun seed values ↦
        T.accept seed.1 (fun i ↦ values (Fin.castAdd s i)) &&
          U.accept seed.2 (fun j ↦ values (Fin.natAdd r j)) }

/-- The independent conjunction tester's acceptance probability factors. -/
theorem andFunctionTester_acceptanceProbability
    {Domain : Type u} {Codomain : Type v} {r s : ℕ}
    (T : NonadaptiveFunctionTester Domain Codomain r)
    (U : NonadaptiveFunctionTester Domain Codomain s)
    (f : Domain → Codomain) :
    (andFunctionTester T U).acceptanceProbability f =
      T.acceptanceProbability f * U.acceptanceProbability f := by
  letI : Fintype T.Seed := T.seedFintype
  letI : Fintype U.Seed := U.seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  simp only [andFunctionTester]
  rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  simp only [NonadaptiveFunctionTester.transcript, Fin.addCases_left, Fin.addCases_right,
    Bool.and_eq_true]
  simp_rw [show ∀ (t : T.Seed) (u : U.Seed),
      (if T.accept t (fun i ↦ (T.queries t i).map f) = true ∧
          U.accept u (fun j ↦ (U.queries u j).map f) = true then (1 : ℝ) else 0) =
        (if T.accept t (fun i ↦ (T.queries t i).map f) = true then 1 else 0) *
          (if U.accept u (fun j ↦ (U.queries u j).map f) = true then 1 else 0) by
    intro t u
    by_cases ht : T.accept t (fun i ↦ (T.queries t i).map f) = true <;>
      by_cases hu : U.accept u (fun j ↦ (U.queries u j).map f) = true <;>
      simp [ht, hu]]
  change pmfExpectation T.distribution (fun t ↦
      pmfExpectation U.distribution (fun u ↦
        (if T.accept t (T.transcript f t) = true then (1 : ℝ) else 0) *
          (if U.accept u (U.transcript f u) = true then (1 : ℝ) else 0))) =
    pmfExpectation T.distribution
        (fun t ↦ if T.accept t (T.transcript f t) = true then (1 : ℝ) else 0) *
      pmfExpectation U.distribution
        (fun u ↦ if U.accept u (U.transcript f u) = true then (1 : ℝ) else 0)
  simp_rw [pmfExpectation_const_mul]
  rw [pmfExpectation_mul_const]

/-- O'Donnell, Theorem 7.6: performing both BLR and NAE is a six-query local tester for positive
dictators, with rejection rate `0.1`. -/
theorem blrAndNae_isLocalTester :
    IsLocalTester
      (andFunctionTester (signBlrFunctionTester n) (naeFunctionTester n))
      IsDictator (1 / 10 : ℝ) := by
  apply isLocalTester_of_close_of_acceptanceProbability_ge
  · norm_num
  · intro f
    rintro ⟨i, rfl⟩
    rw [andFunctionTester_acceptanceProbability, signBlrFunctionTester_complete]
    have hnae : (naeFunctionTester n).acceptanceProbability (dictator i) = 1 := by
      simpa only [signedDictator, Bool.false_eq_true, if_false] using
        naeFunctionTester_complete_signedDictator i false
    rw [hnae]
    norm_num
  · intro ε hε f haccept
    rw [andFunctionTester_acceptanceProbability] at haccept
    have hblrOne := (signBlrFunctionTester n).acceptanceProbability_le_one f
    have hnaeOne := (naeFunctionTester n).acceptanceProbability_le_one f
    have hblrNonneg := (signBlrFunctionTester n).acceptanceProbability_nonneg f
    have hnaeNonneg := (naeFunctionTester n).acceptanceProbability_nonneg f
    have hblr : 1 - (1 / 10 : ℝ) * ε ≤
        (signBlrFunctionTester n).acceptanceProbability f := by
      nlinarith
    have hnae : 1 - (1 / 10 : ℝ) * ε ≤
        (naeFunctionTester n).acceptanceProbability f := by
      nlinarith
    obtain ⟨i, hdist⟩ :=
      exists_dictator_close_of_signBlr_and_nae_acceptance_ge f ε hε hblr hnae
    exact ⟨dictator i, ⟨i, rfl⟩, hdist⟩

/-- Uniformly choose one tester from a positive finite family. The seed records the chosen
subtest and that subtest's private randomness. -/
noncomputable def uniformMixtureFunctionTester
    {Domain : Type u} {Codomain : Type v} {r t : ℕ} (ht : 0 < t)
    (T : Fin t → NonadaptiveFunctionTester Domain Codomain r) :
    NonadaptiveFunctionTester Domain Codomain r := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let seedFintype (i : Fin t) : Fintype (T i).Seed := (T i).seedFintype
  letI (i : Fin t) : Fintype (T i).Seed := seedFintype i
  exact
    { Seed := Σ i, (T i).Seed
      seedFintype := inferInstance
      distribution := (uniformPMF (Fin t)).bind fun i ↦
        (T i).distribution.map fun seed ↦ ⟨i, seed⟩
      queries := fun seed ↦ (T seed.1).queries seed.2
      accept := fun seed ↦ (T seed.1).accept seed.2 }

/-- Acceptance of a uniform mixture is the uniform average of the component acceptances. -/
theorem uniformMixtureFunctionTester_acceptanceProbability
    {Domain : Type u} {Codomain : Type v} {r t : ℕ} (ht : 0 < t)
    (T : Fin t → NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) :
    (uniformMixtureFunctionTester ht T).acceptanceProbability f =
      𝔼 i : Fin t, (T i).acceptanceProbability f := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  letI (i : Fin t) : Fintype (T i).Seed := (T i).seedFintype
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  simp only [uniformMixtureFunctionTester]
  rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  rw [pmfExpectation_uniformPMF_eq_expect]
  apply Finset.expect_congr rfl
  intro i _
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rfl

/-- O'Donnell, Remark 7.8: if a uniform mixture of `t` tests accepts with probability at least
`1 - (λ / t) ε`, every component accepts with probability at least `1 - λ ε`. -/
theorem component_acceptanceProbability_ge_of_uniformMixture_ge
    {Domain : Type u} {Codomain : Type v} {r t : ℕ} (ht : 0 < t)
    (T : Fin t → NonadaptiveFunctionTester Domain Codomain r)
    (f : Domain → Codomain) (rate ε : ℝ)
    (haccept : 1 - (rate / t) * ε ≤
      (uniformMixtureFunctionTester ht T).acceptanceProbability f)
    (i : Fin t) :
    1 - rate * ε ≤ (T i).acceptanceProbability f := by
  letI : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [uniformMixtureFunctionTester_acceptanceProbability] at haccept
  have hupper (j : Fin t) : (T j).acceptanceProbability f ≤ 1 :=
    (T j).acceptanceProbability_le_one f
  have hdeficit :
      1 - (T i).acceptanceProbability f ≤
        ∑ j : Fin t, (1 - (T j).acceptanceProbability f) := by
    apply Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hupper j))
    exact Finset.mem_univ i
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin] at haccept
  have htReal : (0 : ℝ) < t := by exact_mod_cast ht
  have hsum :
      (∑ j : Fin t, (1 - (T j).acceptanceProbability f)) =
        t * (1 - (∑ j : Fin t, (T j).acceptanceProbability f) / t) := by
    rw [Finset.sum_sub_distrib]
    simp
    field_simp
  rw [hsum] at hdeficit
  have havgDeficit :
      1 - (∑ j : Fin t, (T j).acceptanceProbability f) / t ≤
        (rate / t) * ε := by
    linarith
  have : 1 - (T i).acceptanceProbability f ≤ rate * ε := by
    calc
      1 - (T i).acceptanceProbability f ≤
          t * (1 - (∑ j : Fin t, (T j).acceptanceProbability f) / t) := hdeficit
      _ ≤ t * ((rate / t) * ε) :=
        mul_le_mul_of_nonneg_left havgDeficit htReal.le
      _ = rate * ε := by field_simp
  linarith

/-- The two-element index type used by the binary tester mixtures is nonempty. -/
theorem two_pos : 0 < 2 := by norm_num

/-- The three-query BLR+NAE Test chooses either component with probability one half. -/
noncomputable def blrNaeFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester (SignCube n) Sign 3 :=
  uniformMixtureFunctionTester two_pos
    ![signBlrFunctionTester n, naeFunctionTester n]

/-- O'Donnell, Theorem 7.7: the BLR+NAE Test is a three-query local tester for positive
dictators, with rejection rate `0.05`. -/
theorem blrNae_isLocalTester :
    IsLocalTester (blrNaeFunctionTester n) IsDictator (1 / 20 : ℝ) := by
  apply isLocalTester_of_close_of_acceptanceProbability_ge
  · norm_num
  · intro f
    rintro ⟨i, rfl⟩
    rw [blrNaeFunctionTester, uniformMixtureFunctionTester_acceptanceProbability]
    have hnae : (naeFunctionTester n).acceptanceProbability (dictator i) = 1 := by
      simpa only [signedDictator, Bool.false_eq_true, if_false] using
        naeFunctionTester_complete_signedDictator i false
    rw [show (𝔼 j : Fin 2,
        (![signBlrFunctionTester n, naeFunctionTester n] j).acceptanceProbability
          (dictator i)) = 1 by
      rw [Fintype.expect_eq_sum_div_card]
      norm_num [signBlrFunctionTester_complete,
        hnae]]
  · intro ε hε f haccept
    have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
      two_pos
      ![signBlrFunctionTester n, naeFunctionTester n] f (1 / 10 : ℝ) ε
      (by convert haccept using 1 <;> norm_num [blrNaeFunctionTester])
    have hblr := hcomponent 0
    have hnae := hcomponent 1
    obtain ⟨i, hdist⟩ :=
      exists_dictator_close_of_signBlr_and_nae_acceptance_ge f ε hε
        (by simpa using hblr) (by simpa using hnae)
    exact ⟨dictator i, ⟨i, rfl⟩, hdist⟩

/-- The sign-cube encoding of the subset indicator `1_S`: membership is represented by `-1`. -/
def subsetIndicatorSign (S : Finset (Fin n)) : SignCube n :=
  fun i ↦ if i ∈ S then -1 else 1

def localCorrectionTranscriptAccept (values : Fin 3 → Option Sign) : Bool :=
  match values 0, values 1 with
  | some a, some b => decide (a * b = -1)
  | _, _ => false

/-- The two-query local correction check at the fixed subset indicator, padded to three query
slots so it can be mixed with BLR+NAE. -/
@[reducible] noncomputable def subsetLocalCorrectionFunctionTester
    (S : Finset (Fin n)) : NonadaptiveFunctionTester (SignCube n) Sign 3 where
  Seed := F₂Cube n
  seedFintype := inferInstance
  distribution := uniformPMF (F₂Cube n)
  queries y :=
    let x := (binaryCubeSignEquiv n).symm (subsetIndicatorSign S)
    ![some (binaryCubeSignEquiv n y), some (binaryCubeSignEquiv n (x + y)), none]
  accept _ := localCorrectionTranscriptAccept

/-- The local correction check accepts a dictator exactly when its coordinate belongs to `S`. -/
theorem subsetLocalCorrectionFunctionTester_dictator
    (S : Finset (Fin n)) (i : Fin n) :
    (subsetLocalCorrectionFunctionTester S).acceptanceProbability (dictator i) =
      if i ∈ S then 1 else 0 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (subsetLocalCorrectionFunctionTester S).distribution =
    uniformPMF (subsetLocalCorrectionFunctionTester S).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [subsetLocalCorrectionFunctionTester]
  simp only [localCorrectionTranscriptAccept, Fin.isValue,
    NonadaptiveFunctionTester.transcript_apply, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, decide_eq_true_eq]
  change (𝔼 y : F₂Cube n,
    if (dictator i) (binaryCubeSignEquiv n y) *
        (dictator i) (binaryCubeSignEquiv n
          ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S) + y)) = -1
      then (1 : ℝ) else 0) = if i ∈ S then 1 else 0
  calc
    (𝔼 y : F₂Cube n,
      if (dictator i) (binaryCubeSignEquiv n y) *
          (dictator i) (binaryCubeSignEquiv n
            ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S) + y)) = -1
        then (1 : ℝ) else 0) =
        𝔼 _y : F₂Cube n, if i ∈ S then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro y _
      have hx :
          signEncode ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S) i) =
            subsetIndicatorSign S i := by
        exact congrFun ((binaryCubeSignEquiv n).apply_symm_apply (subsetIndicatorSign S)) i
      have hy :
          signEncode (y i) * (subsetIndicatorSign S i * signEncode (y i)) =
            subsetIndicatorSign S i := by
        calc
          signEncode (y i) * (subsetIndicatorSign S i * signEncode (y i)) =
              subsetIndicatorSign S i * (signEncode (y i) * signEncode (y i)) := by
            ac_rfl
          _ = subsetIndicatorSign S i := by rw [Int.units_mul_self, mul_one]
      simp only [dictator, binaryCubeSignEquiv_apply, Pi.add_apply, signEncode_add]
      rw [hx, hy]
      simp [subsetIndicatorSign]
    _ = if i ∈ S then 1 else 0 := Fintype.expect_const _

/-- The local correction component is correct with probability at least `1 - 2δ` when `f` is
`δ`-close to a parity. -/
theorem subsetLocalCorrection_correctProbability_ge
    (S A : Finset (Fin n)) (f : BooleanFunction n) (δ : ℝ)
    (hclose : relativeHammingDist f (parityFunction A) ≤ δ) :
    1 - 2 * δ ≤
      uniformProbability fun y : F₂Cube n ↦
        localCorrection (fun z ↦ f (binaryCubeSignEquiv n z))
          ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S)) y =
            parityFunction A (subsetIndicatorSign S) := by
  have hcloseBinary : IsClose δ
      (fun z : F₂Cube n ↦ f (binaryCubeSignEquiv n z)) (binaryParitySign A) := by
    rw [IsClose]
    calc
      relativeHammingDist (fun z : F₂Cube n ↦ f (binaryCubeSignEquiv n z))
          (binaryParitySign A) = relativeHammingDist f (parityFunction A) := by
        classical
        rw [← uniformProbability_ne_eq_relativeHammingDist,
          ← uniformProbability_ne_eq_relativeHammingDist]
        unfold uniformProbability
        apply Fintype.expect_equiv (binaryCubeSignEquiv n)
        intro x
        have hparity := congrFun (binaryParitySign_transport_eq_parityFunction A)
          (binaryCubeSignEquiv n x)
        have hparity' : binaryParitySign A x =
            parityFunction A (binaryCubeSignEquiv n x) := by simpa using hparity
        change (if f (binaryCubeSignEquiv n x) ≠ binaryParitySign A x then (1 : ℝ) else 0) =
          if f (binaryCubeSignEquiv n x) ≠
            parityFunction A (binaryCubeSignEquiv n x) then 1 else 0
        rw [hparity']
      _ ≤ δ := hclose
  have hresult := localCorrection_successProbability
    (fun z : F₂Cube n ↦ f (binaryCubeSignEquiv n z)) A δ hcloseBinary
    ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S))
  have hparity := congrFun (binaryParitySign_transport_eq_parityFunction A)
    (subsetIndicatorSign S)
  rw [hparity] at hresult
  exact hresult

/-- The local correction tester's acceptance event is output `-1`. -/
theorem subsetLocalCorrectionFunctionTester_acceptanceProbability
    (S : Finset (Fin n)) (f : BooleanFunction n) :
    (subsetLocalCorrectionFunctionTester S).acceptanceProbability f =
      uniformProbability fun y : F₂Cube n ↦
        localCorrection (fun z ↦ f (binaryCubeSignEquiv n z))
          ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S)) y = -1 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  rw [show (subsetLocalCorrectionFunctionTester S).distribution =
    uniformPMF (subsetLocalCorrectionFunctionTester S).Seed by rfl]
  rw [pmfExpectation_uniformPMF_eq_expect]
  simp only [subsetLocalCorrectionFunctionTester]
  simp only [localCorrectionTranscriptAccept, Fin.isValue,
    NonadaptiveFunctionTester.transcript_apply, Matrix.cons_val_zero, Option.map_some,
    Matrix.cons_val_one, decide_eq_true_eq]
  change (𝔼 y : F₂Cube n,
      if f (binaryCubeSignEquiv n y) *
          f (binaryCubeSignEquiv n
            ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S) + y)) = -1
        then (1 : ℝ) else 0) = _
  unfold uniformProbability localCorrection
  rfl

/-- The tester for a fixed subclass `S` mixes BLR+NAE with local correction at `1_S`. -/
noncomputable def dictatorSubclassFunctionTester
    (S : Finset (Fin n)) : NonadaptiveFunctionTester (SignCube n) Sign 3 :=
  uniformMixtureFunctionTester two_pos
    ![blrNaeFunctionTester n, subsetLocalCorrectionFunctionTester S]

/-- O'Donnell, Theorem 7.9: every fixed subclass of the positive dictators has a three-query
local tester with rejection rate `0.01`. -/
theorem dictatorSubclass_isLocalTester (S : Finset (Fin n)) :
    IsLocalTester (dictatorSubclassFunctionTester S) (IsDictatorIn S) (1 / 100 : ℝ) := by
  apply isLocalTester_of_close_of_acceptanceProbability_ge
  · norm_num
  · intro f
    rintro ⟨i, hiS, rfl⟩
    have hmainComplete :
        (blrNaeFunctionTester n).acceptanceProbability (dictator i) = 1 :=
      blrNae_isLocalTester.2.1 (dictator i) ⟨i, rfl⟩
    have hlocalComplete :
        (subsetLocalCorrectionFunctionTester S).acceptanceProbability (dictator i) = 1 := by
      rw [subsetLocalCorrectionFunctionTester_dictator, if_pos hiS]
    rw [dictatorSubclassFunctionTester,
      uniformMixtureFunctionTester_acceptanceProbability]
    rw [show (𝔼 j : Fin 2,
        (![
          blrNaeFunctionTester n,
          subsetLocalCorrectionFunctionTester S] j).acceptanceProbability (dictator i)) = 1 by
      rw [Fintype.expect_eq_sum_div_card]
      norm_num [hmainComplete, hlocalComplete]]
  · intro ε hε f haccept
    have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
      two_pos
      ![blrNaeFunctionTester n, subsetLocalCorrectionFunctionTester S]
      f (1 / 50 : ℝ) ε (by
        convert haccept using 1 <;> norm_num [dictatorSubclassFunctionTester])
    have hmain :
        1 - (1 / 50 : ℝ) * ε ≤ (blrNaeFunctionTester n).acceptanceProbability f := by
      simpa using hcomponent 0
    have hlocal :
        1 - (1 / 50 : ℝ) * ε ≤
          (subsetLocalCorrectionFunctionTester S).acceptanceProbability f := by
      simpa using hcomponent 1
    have hscaled : (2 / 5 : ℝ) * ε ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith only [hε.1]
      · nlinarith only [hε.2]
    have hmainScaled :
        1 - (1 / 20 : ℝ) * ((2 / 5 : ℝ) * ε) ≤
          (blrNaeFunctionTester n).acceptanceProbability f := by
      convert hmain using 1
      ring
    obtain ⟨g, ⟨i, rfl⟩, hdist⟩ :=
      blrNae_isLocalTester.close_of_acceptanceProbability_ge hscaled f hmainScaled
    let correctionOutput : F₂Cube n → Sign := fun y ↦
      localCorrection (fun z ↦ f (binaryCubeSignEquiv n z))
        ((binaryCubeSignEquiv n).symm (subsetIndicatorSign S)) y
    have hiS : i ∈ S := by
      by_contra hiS
      have hparity : parityFunction ({i} : Finset (Fin n)) = dictator i := by
        funext x
        simp [parityFunction, dictator]
      change relativeHammingDist f (dictator i) ≤ (2 / 5 : ℝ) * ε at hdist
      have hcorrect := subsetLocalCorrection_correctProbability_ge
        S ({i} : Finset (Fin n)) f ((2 / 5 : ℝ) * ε) (by simpa [hparity] using hdist)
      have hvalue : parityFunction ({i} : Finset (Fin n)) (subsetIndicatorSign S) = 1 := by
        simp [parityFunction, subsetIndicatorSign, hiS]
      rw [hvalue] at hcorrect
      rw [subsetLocalCorrectionFunctionTester_acceptanceProbability] at hlocal
      change 1 - 2 * ((2 / 5 : ℝ) * ε) ≤
        uniformProbability (fun y ↦ correctionOutput y = 1) at hcorrect
      change 1 - (1 / 50 : ℝ) * ε ≤
        uniformProbability (fun y ↦ correctionOutput y = -1) at hlocal
      have hpartition :
          uniformProbability (fun y ↦ correctionOutput y = 1) +
            uniformProbability (fun y ↦ correctionOutput y = -1) = 1 :=
        uniformProbability_sign_eq_one_add_neg_one_eq_one correctionOutput
      nlinarith only [hcorrect, hlocal, hpartition, hε.2]
    refine ⟨dictator i, ⟨i, hiS, rfl⟩, ?_⟩
    change relativeHammingDist f (dictator i) ≤ (2 / 5 : ℝ) * ε at hdist
    exact hdist.trans (by nlinarith only [hε.1])

end FABL
