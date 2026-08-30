/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.RecursiveNANDComposition

/-!
# Decision-tree symmetrization

Book item: Exercise 8.37.

This module relabels finite deterministic trees by coordinate permutations and then averages a
randomized tree over the finite symmetry group of a transitive-symmetric Boolean function.  The
product input law is invariant under these relabelings, so average cost is preserved while every
coordinate receives the same query probability.  The construction also identifies minimum
revealment with minimum average complexity divided by the dimension, including the zero-dimensional
boundary.
-/

open Finset Function Set
open scoped BigOperators BooleanCube ENNReal

@[expose] public section

namespace FABL

/-! ## Relabeling deterministic trees -/

/-- Relabel every query coordinate by `σ`; the available-coordinate index is relabeled in the
same way. -/
def FiniteDecisionTree.permuteCoordinatesAux
    {Ω α : Type*} {n : ℕ} {available : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) :
    FiniteDecisionTree Ω α n available →
      FiniteDecisionTree Ω α n (available.map σ.toEmbedding)
  | .leaf value => .leaf value
  | .query coordinate hcoordinate child =>
      .query (σ coordinate) (by simpa using hcoordinate) fun value ↦
        FiniteDecisionTree.castAvailable
          (Finset.map_erase σ.toEmbedding _ _)
          ((child value).permuteCoordinatesAux σ)

@[simp] theorem FiniteDecisionTree.eval_permuteCoordinatesAux
    {Ω α : Type*} {n : ℕ} {available : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (T : FiniteDecisionTree Ω α n available)
    (x : Fin n → Ω) :
    (T.permuteCoordinatesAux σ).eval x = T.eval (fun i ↦ x (σ i)) := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [permuteCoordinatesAux, eval, FiniteDecisionTree.eval_castAvailable]
      exact ih (x (σ coordinate))

@[simp] theorem FiniteDecisionTree.queryTrace_permuteCoordinatesAux
    {Ω α : Type*} {n : ℕ} {available : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (T : FiniteDecisionTree Ω α n available)
    (x : Fin n → Ω) :
    (T.permuteCoordinatesAux σ).queryTrace x =
      (T.queryTrace (fun i ↦ x (σ i))).map σ := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [permuteCoordinatesAux, queryTrace,
        FiniteDecisionTree.queryTrace_castAvailable,
        List.map_cons]
      rw [ih (x (σ coordinate))]

/-- Relabel a complete finite decision tree by a coordinate permutation. -/
def FiniteDecisionTree.permuteCoordinates
    {Ω α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : FiniteAlphabetDecisionTree Ω α n) :
    FiniteAlphabetDecisionTree Ω α n :=
  (T.permuteCoordinatesAux σ).castAvailable (by simp)

@[simp] theorem FiniteDecisionTree.eval_permuteCoordinates
    {Ω α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) :
    (T.permuteCoordinates σ).eval x = T.eval (fun i ↦ x (σ i)) := by
  simp [permuteCoordinates]

@[simp] theorem FiniteDecisionTree.queryTrace_permuteCoordinates
    {Ω α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) :
    (T.permuteCoordinates σ).queryTrace x =
      (T.queryTrace (fun i ↦ x (σ i))).map σ := by
  simp [permuteCoordinates]

theorem FiniteDecisionTree.queries_permuteCoordinates_iff
    {Ω α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : FiniteAlphabetDecisionTree Ω α n) (i : Fin n) (x : Fin n → Ω) :
    (T.permuteCoordinates σ).Queries i x ↔
      T.Queries (σ.symm i) (fun j ↦ x (σ j)) := by
  rw [FiniteDecisionTree.Queries, queryTrace_permuteCoordinates,
    List.mem_map, FiniteDecisionTree.Queries]
  constructor
  · rintro ⟨j, hj, hji⟩
    have hjEq : j = σ.symm i := by
      apply σ.injective
      simpa using hji
    simpa [hjEq] using hj
  · intro hi
    exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩

@[simp] theorem FiniteDecisionTree.queryCount_permuteCoordinates
    {Ω α : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) :
    (T.permuteCoordinates σ).queryCount x =
      T.queryCount (fun i ↦ x (σ i)) := by
  unfold queryCount
  rw [queryTrace_permuteCoordinates, List.length_map]

theorem FiniteDecisionTree.computes_permuteCoordinates
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : BooleanFunction n)
    (hσ : ∀ x, f (permuteInput σ x) = f x)
    (T : FiniteAlphabetDecisionTree Sign Sign n) (hT : T.Computes f) :
    (T.permuteCoordinates σ).Computes f := by
  apply funext
  intro x
  rw [eval_permuteCoordinates]
  change T.eval (permuteInput σ x) = f x
  rw [congrFun hT, hσ]

theorem FiniteDecisionTree.deterministicQueryProbability_permuteCoordinates
    {Ω α : Type*} [Fintype Ω] {n : ℕ} (π : PMF Ω)
    (σ : Equiv.Perm (Fin n)) (T : FiniteAlphabetDecisionTree Ω α n)
    (i : Fin n) :
    deterministicQueryProbability π (T.permuteCoordinates σ) i =
      deterministicQueryProbability π T (σ.symm i) := by
  unfold deterministicQueryProbability productMean
  rw [show (fun x ↦ if i ∈ (T.permuteCoordinates σ).queryTrace x then (1 : ℝ) else 0) =
      (fun y ↦ if σ.symm i ∈ T.queryTrace y then (1 : ℝ) else 0) ∘
        (fun x j ↦ x (σ j)) by
    funext x
    exact if_congr (T.queries_permuteCoordinates_iff σ i x) rfl rfl]
  exact productMean_comp_permuteInput π σ _

theorem FiniteDecisionTree.deterministicAverageCost_permuteCoordinates
    {Ω α : Type*} [Fintype Ω] {n : ℕ} (π : PMF Ω)
    (σ : Equiv.Perm (Fin n)) (T : FiniteAlphabetDecisionTree Ω α n) :
    RandomizedDecisionTree.deterministicAverageCost π (T.permuteCoordinates σ) =
      RandomizedDecisionTree.deterministicAverageCost π T := by
  unfold RandomizedDecisionTree.deterministicAverageCost
  change productMean π (fun x ↦ ((T.permuteCoordinates σ).queryCount x : ℝ)) =
    productMean π (fun x ↦ (T.queryCount x : ℝ))
  rw [show (fun x ↦ ((T.permuteCoordinates σ).queryCount x : ℝ)) =
      (fun y ↦ (T.queryCount y : ℝ)) ∘ (fun x j ↦ x (σ j)) by
    funext x
    rw [queryCount_permuteCoordinates]
    rfl]
  exact productMean_comp_permuteInput π σ _

/-! ## The finite symmetry group -/

/-- Coordinate permutations preserving a Boolean function. -/
def booleanFunctionSymmetryGroup {n : ℕ} (f : BooleanFunction n) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, f (permuteInput σ x) = f x}
  one_mem' := by
    intro x
    rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    calc
      f (permuteInput (σ * τ) x) =
          f (permuteInput τ (permuteInput σ x)) := by
        congr 1
      _ = f (permuteInput σ x) := hτ _
      _ = f x := hσ x
  inv_mem' := by
    intro σ hσ x
    have h := hσ (permuteInput σ⁻¹ x)
    have hcancel : permuteInput σ (permuteInput σ⁻¹ x) = x := by
      funext i
      simp [permuteInput]
    rw [hcancel] at h
    exact h.symm

noncomputable instance booleanFunctionSymmetryGroupFintype
    {n : ℕ} (f : BooleanFunction n) :
    Fintype (booleanFunctionSymmetryGroup f) :=
  Fintype.ofFinite _

@[simp] theorem mem_booleanFunctionSymmetryGroup
    {n : ℕ} (f : BooleanFunction n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ booleanFunctionSymmetryGroup f ↔
      ∀ x, f (permuteInput σ x) = f x :=
  Iff.rfl

theorem exists_booleanFunctionSymmetry_apply_eq
    {n : ℕ} (f : BooleanFunction n) (hf : IsTransitiveSymmetric f)
    (i j : Fin n) :
    ∃ σ : booleanFunctionSymmetryGroup f, σ.1 i = j := by
  obtain ⟨σ, hσij, hσ⟩ := hf i j
  exact ⟨⟨σ, hσ⟩, hσij⟩

namespace RandomizedDecisionTree

variable {n : ℕ} {f : BooleanFunction n}

/-- Add an independent uniform symmetry seed to an existing randomized tree seed. -/
noncomputable def symmetrizedSeedLaw
    (T : RandomizedDecisionTree Sign Sign n f) :
    PMF (booleanFunctionSymmetryGroup f × T.Seed) :=
  (uniformPMF (booleanFunctionSymmetryGroup f)).bind fun σ ↦
    T.seedLaw.map fun seed ↦ (σ, seed)

theorem pmfExpectation_symmetrizedSeedLaw
    (T : RandomizedDecisionTree Sign Sign n f)
    (g : booleanFunctionSymmetryGroup f × T.Seed → ℝ) :
    pmfExpectation T.symmetrizedSeedLaw g =
      pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)) fun σ ↦
        pmfExpectation T.seedLaw fun seed ↦ g (σ, seed) := by
  rw [symmetrizedSeedLaw, pmfExpectation_bind]
  apply congrArg (pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)))
  funext σ
  rw [pmfExpectation_map]
  rfl

/-- Exercise 8.37's symmetrized randomized tree.  Its seed records both a uniform symmetry and
the original tree seed. -/
noncomputable def symmetrization
    (T : RandomizedDecisionTree Sign Sign n f) :
    RandomizedDecisionTree Sign Sign n f where
  Seed := booleanFunctionSymmetryGroup f × T.Seed
  seedFintype := inferInstance
  seedNonempty := inferInstance
  seedLaw := T.symmetrizedSeedLaw
  tree := fun seed ↦ (T.tree seed.2).permuteCoordinates seed.1.1
  computes := fun seed ↦ (T.tree seed.2).computes_permuteCoordinates
    seed.1.1 f seed.1.2 (T.computes seed.2)

theorem queryProbability_eq_seed_deterministicQueryProbability
    {Ω α : Type*} [Fintype Ω] {n : ℕ} {g : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n g) (π : PMF Ω) (i : Fin n) :
    T.queryProbability π i = pmfExpectation T.seedLaw fun seed ↦
      FiniteDecisionTree.deterministicQueryProbability π (T.tree seed) i := by
  unfold queryProbability queryProbabilityOnInput
  unfold FiniteDecisionTree.deterministicQueryProbability productMean
  exact pmfExpectation_comm _ _ _

theorem symmetrization_averageCost
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign) :
    T.symmetrization.averageCost π = T.averageCost π := by
  rw [averageCost_eq_seedExpectation]
  change pmfExpectation T.symmetrizedSeedLaw (fun seed ↦
      deterministicAverageCost π ((T.tree seed.2).permuteCoordinates seed.1.1)) = _
  rw [pmfExpectation_symmetrizedSeedLaw]
  simp_rw [FiniteDecisionTree.deterministicAverageCost_permuteCoordinates]
  rw [← T.averageCost_eq_seedExpectation, pmfExpectation_const]

theorem symmetrization_queryProbability
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign) (i : Fin n) :
    T.symmetrization.queryProbability π i =
      pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)) fun σ ↦
        T.queryProbability π (σ.1.symm i) := by
  rw [queryProbability_eq_seed_deterministicQueryProbability]
  change pmfExpectation T.symmetrizedSeedLaw (fun seed ↦
      FiniteDecisionTree.deterministicQueryProbability π
        ((T.tree seed.2).permuteCoordinates seed.1.1) i) = _
  rw [pmfExpectation_symmetrizedSeedLaw]
  apply congrArg (pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)))
  funext σ
  simp_rw [FiniteDecisionTree.deterministicQueryProbability_permuteCoordinates]
  exact (T.queryProbability_eq_seed_deterministicQueryProbability π (σ.1.symm i)).symm

theorem symmetryAverage_queryProbability_eq
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign)
    (hf : IsTransitiveSymmetric f) (i j : Fin n) :
    (pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)) fun σ ↦
        T.queryProbability π (σ.1.symm i)) =
      pmfExpectation (uniformPMF (booleanFunctionSymmetryGroup f)) fun σ ↦
        T.queryProbability π (σ.1.symm j) := by
  obtain ⟨τ, hτ⟩ := exists_booleanFunctionSymmetry_apply_eq f hf i j
  rw [pmfExpectation_uniformPMF_eq_expect, pmfExpectation_uniformPMF_eq_expect]
  apply Fintype.expect_equiv (Equiv.mulLeft τ)
  intro σ
  congr 1
  change σ.1.symm i = (τ.1 * σ.1).symm j
  apply (τ.1 * σ.1).injective
  simp [hτ]

/-- The symmetrized tree has equal coordinate query probabilities. -/
theorem symmetrization_hasEqualQueryProbabilities
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign)
    (hf : IsTransitiveSymmetric f) :
    T.symmetrization.HasEqualQueryProbabilities π := by
  intro i j
  rw [symmetrization_queryProbability, symmetrization_queryProbability]
  exact T.symmetryAverage_queryProbability_eq π hf i j

/-- Every coordinate of the symmetrized tree is queried with probability equal to the original
average cost divided by the dimension. -/
theorem symmetrization_queryProbability_eq_averageCost_div
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign)
    (hf : IsTransitiveSymmetric f) (hn : 0 < n) (i : Fin n) :
    T.symmetrization.queryProbability π i = T.averageCost π / n := by
  have hequal := T.symmetrization_hasEqualQueryProbabilities π hf
  have haverage : T.symmetrization.averageCost π =
      (n : ℝ) * T.symmetrization.queryProbability π i := by
    rw [← T.symmetrization.sum_queryProbability_eq_averageCost π]
    calc
      (∑ j, T.symmetrization.queryProbability π j) =
          ∑ _j : Fin n, T.symmetrization.queryProbability π i := by
        apply Finset.sum_congr rfl
        intro j _
        exact hequal j i
      _ = (n : ℝ) * T.symmetrization.queryProbability π i := by simp
  rw [T.symmetrization_averageCost π] at haverage
  rw [haverage]
  field_simp

/-- The symmetrized tree preserves average cost and has revealment equal to that cost divided by
the dimension. -/
theorem symmetrization_revealment_eq_averageCost_div
    (T : RandomizedDecisionTree Sign Sign n f) (π : PMF Sign)
    (hf : IsTransitiveSymmetric f) (hn : 0 < n) :
    T.symmetrization.revealment π = T.averageCost π / n := by
  rw [T.symmetrization.revealment_eq_averageCost_div π hn
      (T.symmetrization_hasEqualQueryProbabilities π hf),
    T.symmetrization_averageCost]

/-- Revealment is nonnegative, including in dimension zero. -/
theorem revealment_nonneg
    {Ω α : Type*} [Fintype Ω] {n : ℕ} {g : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n g) (π : PMF Ω) :
    0 ≤ T.revealment π := by
  rw [revealment]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (T.queryProbability_nonneg π i).trans
      (Finset.le_sup' (T.queryProbability π) hi)
  · exact le_rfl

/-- With no coordinates, every randomized tree has zero average cost. -/
theorem averageCost_zero_dimension
    {Ω α : Type*} [Fintype Ω] {g : (Fin 0 → Ω) → α}
    (T : RandomizedDecisionTree Ω α 0 g) (π : PMF Ω) :
    T.averageCost π = 0 := by
  rw [← T.sum_queryProbability_eq_averageCost π]
  simp

/-- With no coordinates, maximum coordinate revealment is definitionally zero. -/
theorem revealment_zero_dimension
    {Ω α : Type*} [Fintype Ω] {g : (Fin 0 → Ω) → α}
    (T : RandomizedDecisionTree Ω α 0 g) (π : PMF Ω) :
    T.revealment π = 0 := by
  simp [revealment]

/-- Minimum average complexity is bounded above by the cost of every computing randomized tree. -/
theorem averageComplexity_le_averageCost
    {Ω α : Type*} [Fintype Ω] {n : ℕ} {g : (Fin n → Ω) → α}
    (π : PMF Ω) (T : RandomizedDecisionTree Ω α n g) :
    averageComplexity π g ≤ T.averageCost π := by
  rw [averageComplexity]
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro cost hcost
    rcases hcost with ⟨S, rfl⟩
    exact S.averageCost_nonneg π
  · exact ⟨T, rfl⟩

/-- Minimum function revealment is bounded above by the revealment of every computing randomized
tree. -/
theorem functionRevealment_le_revealment
    {Ω α : Type*} [Fintype Ω] {n : ℕ} {g : (Fin n → Ω) → α}
    (π : PMF Ω) (T : RandomizedDecisionTree Ω α n g) :
    functionRevealment π g ≤ T.revealment π := by
  rw [functionRevealment]
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro δ hδ
    rcases hδ with ⟨S, rfl⟩
    exact S.revealment_nonneg π
  · exact ⟨T, rfl⟩

/-- Minimum function revealment is nonnegative. -/
theorem functionRevealment_nonneg
    {Ω α : Type*} [Fintype Ω] {n : ℕ}
    (π : PMF Ω) (g : (Fin n → Ω) → α) :
    0 ≤ functionRevealment π g := by
  letI : Nonempty Ω := ⟨π.support_nonempty.choose⟩
  rw [functionRevealment]
  apply le_csInf
  · let T := ofDeterministic (FiniteDecisionTree.completeTree g)
      (FiniteDecisionTree.completeTree_computes g)
    exact ⟨T.revealment π, T, rfl⟩
  · intro δ hδ
    rcases hδ with ⟨T, rfl⟩
    exact T.revealment_nonneg π

/-- The minimum average complexity is zero in dimension zero. -/
theorem averageComplexity_zero_dimension
    {Ω α : Type*} [Fintype Ω] (π : PMF Ω) (g : (Fin 0 → Ω) → α) :
    averageComplexity π g = 0 := by
  letI : Nonempty Ω := ⟨π.support_nonempty.choose⟩
  let T := ofDeterministic (FiniteDecisionTree.completeTree g)
    (FiniteDecisionTree.completeTree_computes g)
  apply le_antisymm
  · exact (averageComplexity_le_averageCost π T).trans_eq
      (T.averageCost_zero_dimension π)
  · exact averageComplexity_nonneg π g

/-- The minimum revealment is zero in dimension zero. -/
theorem functionRevealment_zero_dimension
    {Ω α : Type*} [Fintype Ω] (π : PMF Ω) (g : (Fin 0 → Ω) → α) :
    functionRevealment π g = 0 := by
  letI : Nonempty Ω := ⟨π.support_nonempty.choose⟩
  let T := ofDeterministic (FiniteDecisionTree.completeTree g)
    (FiniteDecisionTree.completeTree_computes g)
  apply le_antisymm
  · exact (functionRevealment_le_revealment π T).trans_eq
      (T.revealment_zero_dimension π)
  · exact functionRevealment_nonneg π g

/-- Exercise 8.37: for a transitive-symmetric Boolean function under an identical-marginal
product input law, minimum revealment is minimum average complexity divided by the dimension.
Both quantities are zero when `n = 0`, so the displayed identity remains honest at the boundary. -/
theorem functionRevealment_eq_averageComplexity_div
    (π : PMF Sign) (f : BooleanFunction n) (hf : IsTransitiveSymmetric f) :
    functionRevealment π f = averageComplexity π f / n := by
  by_cases hn : n = 0
  · subst n
    rw [functionRevealment_zero_dimension, averageComplexity_zero_dimension]
    norm_num
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnreal : (0 : ℝ) < n := by positivity
    apply le_antisymm
    · apply (le_div_iff₀ hnreal).2
      rw [averageComplexity]
      apply le_csInf
      · let T₀ := ofDeterministic (FiniteDecisionTree.completeTree f)
          (FiniteDecisionTree.completeTree_computes f)
        exact ⟨T₀.averageCost π, T₀, rfl⟩
      · intro cost hcost
        rcases hcost with ⟨T, rfl⟩
        have hminimum : functionRevealment π f ≤ T.symmetrization.revealment π :=
          functionRevealment_le_revealment π T.symmetrization
        rw [T.symmetrization_revealment_eq_averageCost_div π hf hnpos] at hminimum
        calc
          functionRevealment π f * (n : ℝ) ≤
              (T.averageCost π / n) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hminimum hnreal.le
          _ = T.averageCost π := by field_simp
    · rw [functionRevealment]
      apply le_csInf
      · let T₀ := ofDeterministic (FiniteDecisionTree.completeTree f)
          (FiniteDecisionTree.completeTree_computes f)
        exact ⟨T₀.revealment π, T₀, rfl⟩
      · intro δ hδ
        rcases hδ with ⟨T, rfl⟩
        have hminimum : averageComplexity π f ≤ T.averageCost π :=
          averageComplexity_le_averageCost π T
        have hdiv : averageComplexity π f / n ≤ T.averageCost π / n := by
          exact div_le_div_of_nonneg_right hminimum hnreal.le
        have hcost : T.averageCost π / n ≤ T.revealment π := by
          apply (div_le_iff₀ hnreal).2
          simpa [mul_comm] using T.averageCost_le_card_mul_revealment π
        exact hdiv.trans hcost

end RandomizedDecisionTree

end FABL
