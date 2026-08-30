/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.DecisionTreeExercises

/-!
# Recursive NAND composition

Book item: Exercise 8.40.

This module supplies the composition layer deliberately kept separate from the finite one-level
calculations: coordinate reindexing and sequencing for finite decision trees, recursive NAND
trees with finite random seeds, the evasiveness lower bound, and the even-depth identification
with iterated `Tribes_{2,2}`.  It also records the two numerical inconsistencies in the printed
exercise as proved counterexamples and gives the corrected conditional-cost bound.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-! ## Structural operations on finite decision trees -/

/-- Transport the available-coordinate index across an equality. -/
def FiniteDecisionTree.castAvailable
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (h : A = B) :
    FiniteDecisionTree Ω α n A → FiniteDecisionTree Ω α n B := by
  subst B
  exact id

@[simp] theorem FiniteDecisionTree.eval_castAvailable
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.castAvailable h).eval x = T.eval x := by
  subst B
  rfl

@[simp] theorem FiniteDecisionTree.queryTrace_castAvailable
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.castAvailable h).queryTrace x = T.queryTrace x := by
  subst B
  rfl

@[simp] theorem FiniteDecisionTree.queryCount_castAvailable
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.castAvailable h).queryCount x = T.queryCount x := by
  unfold FiniteDecisionTree.queryCount
  rw [FiniteDecisionTree.queryTrace_castAvailable]

/-- Enlarge the available-coordinate index without changing the represented tree. -/
def FiniteDecisionTree.weaken
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    FiniteDecisionTree Ω α n A → FiniteDecisionTree Ω α n B
  | .leaf value => .leaf value
  | .query coordinate hcoordinate child =>
      .query coordinate (hAB hcoordinate) fun value ↦
        (child value).weaken fun j hj ↦ by
          have hj' := Finset.mem_erase.mp hj
          exact Finset.mem_erase.mpr
            ⟨hj'.1, hAB (Finset.mem_of_mem_erase hj)⟩

@[simp] theorem FiniteDecisionTree.eval_weaken
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.weaken hAB).eval x = T.eval x := by
  induction T generalizing B with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.weaken, FiniteDecisionTree.eval]
      exact ih (x coordinate) (Finset.erase_subset_erase coordinate hAB)

@[simp] theorem FiniteDecisionTree.queryTrace_weaken
    {Ω α : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.weaken hAB).queryTrace x = T.queryTrace x := by
  induction T generalizing B with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.weaken, FiniteDecisionTree.queryTrace]
      apply congrArg (List.cons coordinate)
      exact ih (x coordinate) (Finset.erase_subset_erase coordinate hAB)

/-- Apply a function to every leaf label. -/
def FiniteDecisionTree.mapOutput
    {Ω α β : Type*} {n : ℕ} {A : Finset (Fin n)} (g : α → β) :
    FiniteDecisionTree Ω α n A → FiniteDecisionTree Ω β n A
  | .leaf value => .leaf (g value)
  | .query coordinate hcoordinate child =>
      .query coordinate hcoordinate fun value ↦ (child value).mapOutput g

@[simp] theorem FiniteDecisionTree.eval_mapOutput
    {Ω α β : Type*} {n : ℕ} {A : Finset (Fin n)} (g : α → β)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.mapOutput g).eval x = g (T.eval x) := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.mapOutput, FiniteDecisionTree.eval]
      exact ih (x coordinate)

@[simp] theorem FiniteDecisionTree.queryTrace_mapOutput
    {Ω α β : Type*} {n : ℕ} {A : Finset (Fin n)} (g : α → β)
    (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.mapOutput g).queryTrace x = T.queryTrace x := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.mapOutput, FiniteDecisionTree.queryTrace]
      rw [ih]

/-- Reindex every queried coordinate along an embedding. -/
def FiniteDecisionTree.reindex
    {Ω α : Type*} {m n : ℕ} (e : Fin m ↪ Fin n) {A : Finset (Fin m)} :
    FiniteDecisionTree Ω α m A → FiniteDecisionTree Ω α n (A.map e)
  | .leaf value => .leaf value
  | .query coordinate hcoordinate child =>
      .query (e coordinate) (Finset.mem_map.mpr ⟨coordinate, hcoordinate, rfl⟩)
        fun value ↦ ((child value).reindex e).castAvailable
          (Finset.map_erase e A coordinate)

@[simp] theorem FiniteDecisionTree.eval_reindex
    {Ω α : Type*} {m n : ℕ} (e : Fin m ↪ Fin n) {A : Finset (Fin m)}
    (T : FiniteDecisionTree Ω α m A) (x : Fin n → Ω) :
    (T.reindex e).eval x = T.eval (fun i ↦ x (e i)) := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.reindex, FiniteDecisionTree.eval,
        FiniteDecisionTree.eval_castAvailable]
      exact ih (x (e coordinate))

@[simp] theorem FiniteDecisionTree.queryTrace_reindex_length
    {Ω α : Type*} {m n : ℕ} (e : Fin m ↪ Fin n) {A : Finset (Fin m)}
    (T : FiniteDecisionTree Ω α m A) (x : Fin n → Ω) :
    ((T.reindex e).queryTrace x).length =
      (T.queryTrace (fun i ↦ x (e i))).length := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.reindex, FiniteDecisionTree.queryTrace,
        FiniteDecisionTree.queryTrace_castAvailable, List.length_cons]
      rw [ih]

/-- Run `T`, then run the continuation tree on a disjoint coordinate set. -/
def FiniteDecisionTree.thenOnDisjoint
    {Ω α β : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (T : FiniteDecisionTree Ω α n A)
    (K : α → FiniteDecisionTree Ω β n B) :
    FiniteDecisionTree Ω β n (A ∪ B) :=
  match T with
  | .leaf value => (K value).weaken Finset.subset_union_right
  | .query coordinate hcoordinate child =>
      .query coordinate (Finset.mem_union_left B hcoordinate) fun value ↦
        (FiniteDecisionTree.thenOnDisjoint
          (hAB.mono_left (Finset.erase_subset coordinate A)) (child value) K).castAvailable
          (by
            have hic : coordinate ∉ B := Finset.disjoint_left.mp hAB hcoordinate
            rw [Finset.erase_union_distrib]
            simp [hic])

@[simp] theorem FiniteDecisionTree.eval_thenOnDisjoint
    {Ω α β : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (T : FiniteDecisionTree Ω α n A)
    (K : α → FiniteDecisionTree Ω β n B) (x : Fin n → Ω) :
    (T.thenOnDisjoint hAB K).eval x = (K (T.eval x)).eval x := by
  induction T with
  | leaf value =>
      simp only [FiniteDecisionTree.thenOnDisjoint, FiniteDecisionTree.eval_weaken,
        FiniteDecisionTree.eval]
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.thenOnDisjoint, FiniteDecisionTree.eval,
        FiniteDecisionTree.eval_castAvailable]
      exact ih (x coordinate) _

@[simp] theorem FiniteDecisionTree.queryTrace_thenOnDisjoint
    {Ω α β : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (T : FiniteDecisionTree Ω α n A)
    (K : α → FiniteDecisionTree Ω β n B) (x : Fin n → Ω) :
    (T.thenOnDisjoint hAB K).queryTrace x =
      T.queryTrace x ++ (K (T.eval x)).queryTrace x := by
  induction T with
  | leaf value =>
      simp only [FiniteDecisionTree.thenOnDisjoint,
        FiniteDecisionTree.queryTrace_weaken, FiniteDecisionTree.queryTrace,
        FiniteDecisionTree.eval, List.nil_append]
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.thenOnDisjoint, FiniteDecisionTree.queryTrace,
        FiniteDecisionTree.queryTrace_castAvailable, FiniteDecisionTree.eval,
        List.cons_append]
      apply congrArg (List.cons coordinate)
      exact ih (x coordinate) _

theorem FiniteDecisionTree.queryCount_thenOnDisjoint
    {Ω α β : Type*} {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (T : FiniteDecisionTree Ω α n A)
    (K : α → FiniteDecisionTree Ω β n B) (x : Fin n → Ω) :
    (T.thenOnDisjoint hAB K).queryCount x =
      T.queryCount x + (K (T.eval x)).queryCount x := by
  unfold FiniteDecisionTree.queryCount
  rw [FiniteDecisionTree.queryTrace_thenOnDisjoint, List.length_append]

/-! ## Recursive NAND trees -/

/-- The `i`th binary block inside a depth-`d+1` formula. -/
def recursiveNandBlockEmbedding (d : ℕ) (i : Fin 2) :
    Fin (2 ^ d) ↪ Fin (2 ^ (d + 1)) where
  toFun j := Fin.cast (by rw [pow_succ, Nat.mul_comm]) (finProdFinEquiv (i, j))
  inj' a b h := by
    have hcast := Fin.cast_injective (by rw [pow_succ, Nat.mul_comm]) h
    exact congrArg Prod.snd (finProdFinEquiv.injective hcast)

/-- Coordinates belonging to one recursive binary block. -/
def recursiveNandBlockCoordinates (d : ℕ) (i : Fin 2) :
    Finset (Fin (2 ^ (d + 1))) :=
  Finset.univ.map (recursiveNandBlockEmbedding d i)

theorem recursiveNandBlockCoordinates_disjoint (d : ℕ) :
    Disjoint (recursiveNandBlockCoordinates d 0)
      (recursiveNandBlockCoordinates d 1) := by
  rw [Finset.disjoint_left]
  intro k hk0 hk1
  rcases Finset.mem_map.mp hk0 with ⟨j0, _, hj0⟩
  rcases Finset.mem_map.mp hk1 with ⟨j1, _, hj1⟩
  have hcast : finProdFinEquiv ((0 : Fin 2), j0) =
      finProdFinEquiv ((1 : Fin 2), j1) :=
    Fin.cast_injective (by rw [pow_succ, Nat.mul_comm]) (hj0.trans hj1.symm)
  have hp := finProdFinEquiv.injective hcast
  have : (0 : Fin 2) = 1 := congrArg Prod.fst hp
  norm_num at this

theorem recursiveNandBlockCoordinates_union (d : ℕ) :
    recursiveNandBlockCoordinates d 0 ∪ recursiveNandBlockCoordinates d 1 =
      Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro k
  let p : Fin 2 × Fin (2 ^ d) :=
    finProdFinEquiv.symm (Fin.cast (by rw [pow_succ, Nat.mul_comm]) k)
  have hp : recursiveNandBlockEmbedding d p.1 p.2 = k := by
    unfold recursiveNandBlockEmbedding p
    apply Fin.ext
    change (finProdFinEquiv p).1 = k.1
    rw [finProdFinEquiv.apply_symm_apply]
    rfl
  rcases p with ⟨i, j⟩
  fin_cases i
  · exact Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hp⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hp⟩)

/-- Binary NAND as an ordinary two-argument operation. -/
def nandPair (first second : Sign) : Sign :=
  if first = -1 ∧ second = -1 then 1 else -1

theorem nandFunction_eq_nandPair (x : SignCube 2) :
    nandFunction x = nandPair (x 0) (x 1) := rfl

/-- The depth-zero formula queries its sole input. -/
def recursiveNandIdentityTree : FiniteAlphabetDecisionTree Sign Sign 1 :=
  .query 0 (by simp) fun value ↦ .leaf value

theorem recursiveNandIdentityTree_computes :
    recursiveNandIdentityTree.Computes (recursiveNAND 0) := by
  funext x
  rfl

/-- Continue with the second subtree exactly when the first NAND input was true. -/
def nandContinuationTree
    {n : ℕ} {B : Finset (Fin n)} (first : Sign)
    (second : FiniteDecisionTree Sign Sign n B) :
    FiniteDecisionTree Sign Sign n B :=
  if first = 1 then .leaf (-1)
  else second.mapOutput (nandPair first)

@[simp] theorem eval_nandContinuationTree
    {n : ℕ} {B : Finset (Fin n)} (first : Sign)
    (second : FiniteDecisionTree Sign Sign n B) (x : SignCube n) :
    (nandContinuationTree first second).eval x = nandPair first (second.eval x) := by
  rcases Int.units_eq_one_or first with hfirst | hfirst
  · simp [nandContinuationTree, nandPair, FiniteDecisionTree.eval, hfirst]
  · simp [nandContinuationTree, nandPair, hfirst]

theorem queryCount_nandContinuationTree
    {n : ℕ} {B : Finset (Fin n)} (first : Sign)
    (second : FiniteDecisionTree Sign Sign n B) (x : SignCube n) :
    (nandContinuationTree first second).queryCount x =
      if first = 1 then 0 else second.queryCount x := by
  rcases Int.units_eq_one_or first with hfirst | hfirst <;>
    simp [nandContinuationTree, FiniteDecisionTree.queryCount,
      FiniteDecisionTree.queryTrace, hfirst]

/-- Evaluate two disjoint subformula trees in the specified order, stopping when NAND is known. -/
def orderedNandTree
    {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B) :
    FiniteDecisionTree Sign Sign n (A ∪ B) :=
  first.thenOnDisjoint hAB fun value ↦ nandContinuationTree value second

@[simp] theorem eval_orderedNandTree
    {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B) (x : SignCube n) :
    (orderedNandTree hAB first second).eval x =
      nandPair (first.eval x) (second.eval x) := by
  simp [orderedNandTree]

theorem queryCount_orderedNandTree
    {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B) (x : SignCube n) :
    (orderedNandTree hAB first second).queryCount x =
      first.queryCount x + if first.eval x = 1 then 0 else second.queryCount x := by
  rw [orderedNandTree, FiniteDecisionTree.queryCount_thenOnDisjoint,
    queryCount_nandContinuationTree]

/-- Finite random seeds recording one query order and two recursive child seeds per internal
formula node. -/
@[reducible] def RecursiveNandSeed : ℕ → Type
  | 0 => PUnit
  | d + 1 => Fin 2 × (RecursiveNandSeed d × RecursiveNandSeed d)

instance recursiveNandSeedFintype (d : ℕ) : Fintype (RecursiveNandSeed d) := by
  induction d with
  | zero =>
      change Fintype PUnit
      infer_instance
  | succ d ih =>
      change Fintype (Fin 2 × (RecursiveNandSeed d × RecursiveNandSeed d))
      infer_instance

instance recursiveNandSeedNonempty (d : ℕ) : Nonempty (RecursiveNandSeed d) := by
  induction d with
  | zero =>
      change Nonempty PUnit
      infer_instance
  | succ d ih =>
      change Nonempty (Fin 2 × (RecursiveNandSeed d × RecursiveNandSeed d))
      infer_instance

/-- Reindex a recursive child tree into block `i`. -/
def recursiveNandTreeInBlock (d : ℕ) (i : Fin 2)
    (T : FiniteAlphabetDecisionTree Sign Sign (2 ^ d)) :
    FiniteDecisionTree Sign Sign (2 ^ (d + 1))
      (recursiveNandBlockCoordinates d i) :=
  T.reindex (recursiveNandBlockEmbedding d i)

@[simp] theorem eval_recursiveNandTreeInBlock
    (d : ℕ) (i : Fin 2) (T : FiniteAlphabetDecisionTree Sign Sign (2 ^ d))
    (x : SignCube (2 ^ (d + 1))) :
    (recursiveNandTreeInBlock d i T).eval x =
      T.eval (recursiveInputBlock x i) := by
  unfold recursiveNandTreeInBlock recursiveNandBlockCoordinates
  rw [FiniteDecisionTree.eval_reindex]
  rfl

theorem queryCount_recursiveNandTreeInBlock
    (d : ℕ) (i : Fin 2) (T : FiniteAlphabetDecisionTree Sign Sign (2 ^ d))
    (x : SignCube (2 ^ (d + 1))) :
    (recursiveNandTreeInBlock d i T).queryCount x =
      T.queryCount (recursiveInputBlock x i) := by
  unfold FiniteDecisionTree.queryCount
  unfold recursiveNandTreeInBlock recursiveNandBlockCoordinates
  rw [FiniteDecisionTree.queryTrace_reindex_length]
  rfl

/-- Deterministic tree selected by a complete recursive seed. -/
noncomputable def recursiveNandTree :
    (d : ℕ) → RecursiveNandSeed d →
      FiniteAlphabetDecisionTree Sign Sign (2 ^ d)
  | 0, _ => recursiveNandIdentityTree
  | d + 1, seed =>
      let left := recursiveNandTreeInBlock d 0 (recursiveNandTree d seed.2.1)
      let right := recursiveNandTreeInBlock d 1 (recursiveNandTree d seed.2.2)
      let combined := if seed.1 = 0 then
        orderedNandTree (recursiveNandBlockCoordinates_disjoint d) left right
      else
        (orderedNandTree (recursiveNandBlockCoordinates_disjoint d).symm right left).castAvailable
          (Finset.union_comm _ _)
      combined.castAvailable (recursiveNandBlockCoordinates_union d)

theorem recursiveNandTree_computes :
    ∀ d (seed : RecursiveNandSeed d),
      (recursiveNandTree d seed).Computes (recursiveNAND d) := by
  intro d
  induction d with
  | zero =>
      intro seed
      exact recursiveNandIdentityTree_computes
  | succ d ih =>
      intro seed
      change Fin 2 × (RecursiveNandSeed d × RecursiveNandSeed d) at seed
      rcases seed with ⟨order, leftSeed, rightSeed⟩
      funext x
      simp only [recursiveNandTree, FiniteDecisionTree.eval_castAvailable]
      by_cases horder : order = 0
      · rw [if_pos horder, eval_orderedNandTree,
          eval_recursiveNandTreeInBlock, eval_recursiveNandTreeInBlock,
          congrFun (ih leftSeed), congrFun (ih rightSeed)]
        rfl
      · rw [if_neg horder, FiniteDecisionTree.eval_castAvailable, eval_orderedNandTree,
          eval_recursiveNandTreeInBlock, eval_recursiveNandTreeInBlock,
          congrFun (ih rightSeed), congrFun (ih leftSeed)]
        rcases Int.units_eq_one_or
            (recursiveNAND d (recursiveInputBlock x 0)) with h0 | h0 <;>
          rcases Int.units_eq_one_or
            (recursiveNAND d (recursiveInputBlock x 1)) with h1 | h1 <;>
            simp [recursiveNAND, nandFunction, nandPair, h0, h1]

theorem queryCount_recursiveNandTree_succ
    (d : ℕ) (order : Fin 2) (leftSeed rightSeed : RecursiveNandSeed d)
    (x : SignCube (2 ^ (d + 1))) :
    (recursiveNandTree (d + 1) (order, leftSeed, rightSeed)).queryCount x =
      if order = 0 then
        (recursiveNandTree d leftSeed).queryCount (recursiveInputBlock x 0) +
          if recursiveNAND d (recursiveInputBlock x 0) = 1 then 0
          else (recursiveNandTree d rightSeed).queryCount (recursiveInputBlock x 1)
      else
        (recursiveNandTree d rightSeed).queryCount (recursiveInputBlock x 1) +
          if recursiveNAND d (recursiveInputBlock x 1) = 1 then 0
          else (recursiveNandTree d leftSeed).queryCount (recursiveInputBlock x 0) := by
  rw [recursiveNandTree]
  by_cases horder : order = 0
  · rw [if_pos horder, FiniteDecisionTree.queryCount_castAvailable,
      queryCount_orderedNandTree, queryCount_recursiveNandTreeInBlock,
      eval_recursiveNandTreeInBlock, congrFun (recursiveNandTree_computes d leftSeed),
      queryCount_recursiveNandTreeInBlock]
    simp [horder]
  · rw [if_neg horder, FiniteDecisionTree.queryCount_castAvailable,
      FiniteDecisionTree.queryCount_castAvailable, queryCount_orderedNandTree,
      queryCount_recursiveNandTreeInBlock, eval_recursiveNandTreeInBlock,
      congrFun (recursiveNandTree_computes d rightSeed),
      queryCount_recursiveNandTreeInBlock]
    simp [horder]

/-- Recursive product law on the finite seed type. -/
noncomputable def recursiveNandSeedLaw :
    (d : ℕ) → PMF (RecursiveNandSeed d)
  | 0 => PMF.pure PUnit.unit
  | d + 1 => (uniformPMF (Fin 2)).bind fun order ↦
      (recursiveNandSeedLaw d).bind fun leftSeed ↦
        (recursiveNandSeedLaw d).map fun rightSeed ↦
          (order, leftSeed, rightSeed)

/-- The genuine finite-seed randomized recursive NAND tree family from Exercise 8.40(f). -/
noncomputable def recursiveNandRandomizedTree (d : ℕ) :
    RandomizedDecisionTree Sign Sign (2 ^ d) (recursiveNAND d) where
  Seed := RecursiveNandSeed d
  seedFintype := recursiveNandSeedFintype d
  seedNonempty := recursiveNandSeedNonempty d
  seedLaw := recursiveNandSeedLaw d
  tree := recursiveNandTree d
  computes := recursiveNandTree_computes d

theorem pmfExpectation_const_add_general
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    pmfExpectation π (fun x ↦ c + f x) = c + pmfExpectation π f := by
  rw [show (fun x ↦ c + f x) = (fun _ ↦ c) + f by rfl,
    pmfExpectation_add_fun, pmfExpectation_const]

theorem pmfExpectation_add_const_general
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    pmfExpectation π (fun x ↦ f x + c) = pmfExpectation π f + c := by
  rw [show (fun x ↦ f x + c) = f + (fun _ ↦ c) by rfl,
    pmfExpectation_add_fun, pmfExpectation_const]

/-- Exact one-step input-cost formula for the genuine recursive randomized tree. -/
theorem recursiveNandRandomizedTree_inputCost_succ
    (d : ℕ) (x : SignCube (2 ^ (d + 1))) :
    (recursiveNandRandomizedTree (d + 1)).inputCost x =
      (((recursiveNandRandomizedTree d).inputCost (recursiveInputBlock x 0) +
          if recursiveNAND d (recursiveInputBlock x 0) = 1 then 0
          else (recursiveNandRandomizedTree d).inputCost (recursiveInputBlock x 1)) +
        ((recursiveNandRandomizedTree d).inputCost (recursiveInputBlock x 1) +
          if recursiveNAND d (recursiveInputBlock x 1) = 1 then 0
          else (recursiveNandRandomizedTree d).inputCost (recursiveInputBlock x 0))) / 2 := by
  unfold RandomizedDecisionTree.inputCost
  simp only [recursiveNandRandomizedTree]
  change pmfExpectation (recursiveNandSeedLaw (d + 1))
      (fun seed ↦ ((recursiveNandTree (d + 1) seed).queryCount x : ℝ)) = _
  rw [recursiveNandSeedLaw, pmfExpectation_bind]
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_two]
  simp_rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  simp only [Function.comp_def]
  simp_rw [queryCount_recursiveNandTree_succ]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
    if_neg (by decide : (1 : Fin 2) ≠ 0)]
  by_cases hzero : recursiveNAND d (recursiveInputBlock x 0) = 1 <;>
    by_cases hone : recursiveNAND d (recursiveInputBlock x 1) = 1 <;>
      simp [hzero, hone, pmfExpectation_const_add_general,
        pmfExpectation_add_const_general, pmfExpectation_const] <;> rfl

/-! ## Conditional costs and the Saks--Wigderson recurrence -/

/-- Maximum expected cost among inputs having output `value`. Inputs with another output
contribute zero, so this definition also behaves canonically for an empty fiber. -/
noncomputable def RandomizedDecisionTree.outputConditionalCost
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq α]
    {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) (value : α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x ↦
    if f x = value then T.inputCost x else 0

theorem RandomizedDecisionTree.outputConditionalCost_nonneg
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq α]
    {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) (value : α) :
    0 ≤ T.outputConditionalCost value := by
  rw [RandomizedDecisionTree.outputConditionalCost]
  let x : Fin n → Ω := fun _ ↦ Classical.choice inferInstance
  calc
    0 ≤ if f x = value then T.inputCost x else 0 := by
      split_ifs
      · exact T.inputCost_nonneg x
      · rfl
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ if f x = value then T.inputCost x else 0) :=
      Finset.le_sup' (fun x ↦ if f x = value then T.inputCost x else 0)
        (Finset.mem_univ x)

theorem RandomizedDecisionTree.inputCost_le_outputConditionalCost
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq α]
    {n : ℕ} {f : (Fin n → Ω) → α}
    (T : RandomizedDecisionTree Ω α n f) (value : α)
    (x : Fin n → Ω) (hx : f x = value) :
    T.inputCost x ≤ T.outputConditionalCost value := by
  rw [RandomizedDecisionTree.outputConditionalCost]
  calc
    T.inputCost x = if f x = value then T.inputCost x else 0 := by rw [if_pos hx]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ if f y = value then T.inputCost y else 0) :=
      Finset.le_sup' (fun y ↦ if f y = value then T.inputCost y else 0)
        (Finset.mem_univ x)

/-- Book notation `RDT_False(T_d)`; false is sign `+1`. -/
noncomputable def recursiveNandFalseOutputCost (d : ℕ) : ℝ :=
  (recursiveNandRandomizedTree d).outputConditionalCost 1

/-- Book notation `RDT_True(T_d)`; true is sign `-1`. -/
noncomputable def recursiveNandTrueOutputCost (d : ℕ) : ℝ :=
  (recursiveNandRandomizedTree d).outputConditionalCost (-1)

theorem recursiveNandRandomizedTree_inputCost_zero (x : SignCube (2 ^ 0)) :
    (recursiveNandRandomizedTree 0).inputCost x = 1 := by
  unfold RandomizedDecisionTree.inputCost
  change pmfExpectation (recursiveNandSeedLaw 0)
      (fun seed ↦ ((recursiveNandTree 0 seed).queryCount x : ℝ)) = 1
  rw [recursiveNandSeedLaw, pmfExpectation_pure]
  simp [recursiveNandTree, recursiveNandIdentityTree,
    FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace]

@[simp] theorem recursiveNandFalseOutputCost_zero :
    recursiveNandFalseOutputCost 0 = 1 := by
  rw [recursiveNandFalseOutputCost, RandomizedDecisionTree.outputConditionalCost]
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty
    intro x _
    split_ifs <;> simp [recursiveNandRandomizedTree_inputCost_zero]
  · let x : SignCube (2 ^ 0) := fun _ ↦ 1
    calc
      (1 : ℝ) = if recursiveNAND 0 x = 1 then
          (recursiveNandRandomizedTree 0).inputCost x else 0 := by
        rw [if_pos (by simp [x, recursiveNAND]),
          recursiveNandRandomizedTree_inputCost_zero]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ if recursiveNAND 0 y = 1 then
            (recursiveNandRandomizedTree 0).inputCost y else 0) :=
        Finset.le_sup' (fun y ↦ if recursiveNAND 0 y = 1 then
          (recursiveNandRandomizedTree 0).inputCost y else 0) (Finset.mem_univ x)

@[simp] theorem recursiveNandTrueOutputCost_zero :
    recursiveNandTrueOutputCost 0 = 1 := by
  rw [recursiveNandTrueOutputCost, RandomizedDecisionTree.outputConditionalCost]
  apply le_antisymm
  · apply Finset.sup'_le Finset.univ_nonempty
    intro x _
    split_ifs <;> simp [recursiveNandRandomizedTree_inputCost_zero]
  · let x : SignCube (2 ^ 0) := fun _ ↦ -1
    calc
      (1 : ℝ) = if recursiveNAND 0 x = -1 then
          (recursiveNandRandomizedTree 0).inputCost x else 0 := by
        rw [if_pos (by simp [x, recursiveNAND]),
          recursiveNandRandomizedTree_inputCost_zero]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ if recursiveNAND 0 y = -1 then
            (recursiveNandRandomizedTree 0).inputCost y else 0) :=
        Finset.le_sup' (fun y ↦ if recursiveNAND 0 y = -1 then
          (recursiveNandRandomizedTree 0).inputCost y else 0) (Finset.mem_univ x)

/-- Exercise 8.40(f), false-output recurrence for the actual finite-seed tree family. -/
theorem recursiveNandFalseOutputCost_succ_le (d : ℕ) :
    recursiveNandFalseOutputCost (d + 1) ≤ 2 * recursiveNandTrueOutputCost d := by
  rw [recursiveNandFalseOutputCost, RandomizedDecisionTree.outputConditionalCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  by_cases hx : recursiveNAND (d + 1) x = 1
  · have hchildren :
        recursiveNAND d (recursiveInputBlock x 0) = -1 ∧
          recursiveNAND d (recursiveInputBlock x 1) = -1 := by
      rcases Int.units_eq_one_or (recursiveNAND d (recursiveInputBlock x 0)) with h0 | h0 <;>
        rcases Int.units_eq_one_or (recursiveNAND d (recursiveInputBlock x 1)) with h1 | h1
      all_goals simp [recursiveNAND, nandFunction, h0, h1] at hx
      exact ⟨h0, h1⟩
    rw [if_pos hx, recursiveNandRandomizedTree_inputCost_succ]
    simp [hchildren.1, hchildren.2]
    have hleft := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
      (-1) (recursiveInputBlock x 0) hchildren.1
    have hright := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
      (-1) (recursiveInputBlock x 1) hchildren.2
    change _ ≤ recursiveNandTrueOutputCost d at hleft hright
    nlinarith
  · rw [if_neg hx]
    exact mul_nonneg (by norm_num)
      (RandomizedDecisionTree.outputConditionalCost_nonneg
        (recursiveNandRandomizedTree d) (-1))

/-- Exercise 8.40(f), true-output recurrence for the actual finite-seed tree family. -/
theorem recursiveNandTrueOutputCost_succ_le (d : ℕ) :
    recursiveNandTrueOutputCost (d + 1) ≤
      recursiveNandFalseOutputCost d + recursiveNandTrueOutputCost d / 2 := by
  rw [recursiveNandTrueOutputCost, RandomizedDecisionTree.outputConditionalCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  by_cases hx : recursiveNAND (d + 1) x = -1
  · rw [if_pos hx, recursiveNandRandomizedTree_inputCost_succ]
    rcases Int.units_eq_one_or (recursiveNAND d (recursiveInputBlock x 0)) with h0 | h0 <;>
      rcases Int.units_eq_one_or (recursiveNAND d (recursiveInputBlock x 1)) with h1 | h1
    · rw [if_pos h0, if_pos h1]
      have hc0 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        1 (recursiveInputBlock x 0) h0
      have hc1 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        1 (recursiveInputBlock x 1) h1
      have ht := RandomizedDecisionTree.outputConditionalCost_nonneg
        (recursiveNandRandomizedTree d) (-1)
      change _ ≤ recursiveNandFalseOutputCost d + recursiveNandTrueOutputCost d / 2
      change _ ≤ recursiveNandFalseOutputCost d at hc0 hc1
      change 0 ≤ recursiveNandTrueOutputCost d at ht
      nlinarith
    · rw [if_pos h0, if_neg (by rw [h1]; norm_num)]
      have hc0 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        1 (recursiveInputBlock x 0) h0
      have hc1 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        (-1) (recursiveInputBlock x 1) h1
      change _ ≤ recursiveNandFalseOutputCost d at hc0
      change _ ≤ recursiveNandTrueOutputCost d at hc1
      nlinarith
    · rw [if_neg (by rw [h0]; norm_num), if_pos h1]
      have hc0 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        (-1) (recursiveInputBlock x 0) h0
      have hc1 := (recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost
        1 (recursiveInputBlock x 1) h1
      change _ ≤ recursiveNandTrueOutputCost d at hc0
      change _ ≤ recursiveNandFalseOutputCost d at hc1
      nlinarith
    · have : False := by
        simp [recursiveNAND, nandFunction, h0, h1] at hx
      exact this.elim
  · rw [if_neg hx]
    exact add_nonneg
      (RandomizedDecisionTree.outputConditionalCost_nonneg
        (recursiveNandRandomizedTree d) 1)
      (div_nonneg
        (RandomizedDecisionTree.outputConditionalCost_nonneg
          (recursiveNandRandomizedTree d) (-1)) (by norm_num))

/-- The actual conditional costs are bounded by the algebraic recurrence from the finite
calculation module. -/
theorem recursiveNandOutputCosts_le_recurrence (d : ℕ) :
    recursiveNandFalseOutputCost d ≤ recursiveNandFalseCost d ∧
      recursiveNandTrueOutputCost d ≤ recursiveNandTrueCost d := by
  induction d with
  | zero => simp
  | succ d ih =>
      constructor
      · calc
          recursiveNandFalseOutputCost (d + 1) ≤
              2 * recursiveNandTrueOutputCost d :=
            recursiveNandFalseOutputCost_succ_le d
          _ ≤ 2 * recursiveNandTrueCost d := by nlinarith [ih.2]
          _ = recursiveNandFalseCost (d + 1) := by
            rw [recursiveNandFalseCost_succ]
      · calc
          recursiveNandTrueOutputCost (d + 1) ≤
              recursiveNandFalseOutputCost d + recursiveNandTrueOutputCost d / 2 :=
            recursiveNandTrueOutputCost_succ_le d
          _ ≤ recursiveNandFalseCost d + recursiveNandTrueCost d / 2 := by
            nlinarith [ih.1, ih.2]
          _ = recursiveNandTrueCost (d + 1) := by
            rw [recursiveNandTrueCost_succ]

/-- Every input cost is controlled by one of the two conditional maxima. -/
theorem recursiveNandRandomizedTree_worstCaseCost_le_maxOutputCost (d : ℕ) :
    (recursiveNandRandomizedTree d).worstCaseCost ≤
      max (recursiveNandFalseOutputCost d) (recursiveNandTrueOutputCost d) := by
  rw [RandomizedDecisionTree.worstCaseCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  rcases Int.units_eq_one_or (recursiveNAND d x) with hx | hx
  · exact ((recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost 1 x hx).trans
      (le_max_left _ _)
  · exact ((recursiveNandRandomizedTree d).inputCost_le_outputConditionalCost (-1) x hx).trans
      (le_max_right _ _)

theorem recursiveNandRandomizedTree_worstCaseCost_le_recurrence (d : ℕ) :
    (recursiveNandRandomizedTree d).worstCaseCost ≤
      max (recursiveNandFalseCost d) (recursiveNandTrueCost d) := by
  exact (recursiveNandRandomizedTree_worstCaseCost_le_maxOutputCost d).trans
    (max_le_max (recursiveNandOutputCosts_le_recurrence d).1
      (recursiveNandOutputCosts_le_recurrence d).2)

/-- Exercise 8.40(g), corrected zero-error upper bound with the necessary prefactor. -/
theorem recursiveNandRandomizedTree_worstCaseCost_le_growth (d : ℕ) :
    (recursiveNandRandomizedTree d).worstCaseCost ≤
      (2 / nandGrowthRate) * nandGrowthRate ^ d := by
  exact (recursiveNandRandomizedTree_worstCaseCost_le_recurrence d).trans
    (recursiveNand_maxCost_le d)

/-- The recursive tree family witnesses the corresponding randomized-complexity upper bound. -/
theorem randomizedDecisionTreeComplexity_recursiveNAND_le (d : ℕ) :
    RandomizedDecisionTree.complexity (recursiveNAND d) ≤
      (2 / nandGrowthRate) * nandGrowthRate ^ d := by
  rw [RandomizedDecisionTree.complexity]
  calc
    sInf {cost | ∃ T : RandomizedDecisionTree Sign Sign (2 ^ d) (recursiveNAND d),
        cost = T.worstCaseCost} ≤
        (recursiveNandRandomizedTree d).worstCaseCost := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro cost hcost
        rcases hcost with ⟨T, rfl⟩
        exact T.worstCaseCost_nonneg
      · exact ⟨recursiveNandRandomizedTree d, rfl⟩
    _ ≤ (2 / nandGrowthRate) * nandGrowthRate ^ d :=
      recursiveNandRandomizedTree_worstCaseCost_le_growth d

/-- Exact false-output cost at depth one. -/
theorem recursiveNandFalseOutputCost_one :
    recursiveNandFalseOutputCost 1 = 2 := by
  apply le_antisymm
  · calc
      recursiveNandFalseOutputCost 1 ≤ recursiveNandFalseCost 1 :=
        (recursiveNandOutputCosts_le_recurrence 1).1
      _ = 2 := recursiveNand_costs_one.1
  · let x : SignCube (2 ^ 1) := fun _ ↦ -1
    have hx : recursiveNAND 1 x = 1 := by
      simp [recursiveNAND, nandFunction, x, recursiveInputBlock]
    have hcost : (recursiveNandRandomizedTree 1).inputCost x = 2 := by
      rw [recursiveNandRandomizedTree_inputCost_succ]
      simp_rw [recursiveNandRandomizedTree_inputCost_zero]
      norm_num [x, recursiveInputBlock, recursiveNAND]
    rw [← hcost]
    exact (recursiveNandRandomizedTree 1).inputCost_le_outputConditionalCost 1 x hx

/-- Exact true-output cost at depth one. -/
theorem recursiveNandTrueOutputCost_one :
    recursiveNandTrueOutputCost 1 = (3 : ℝ) / 2 := by
  apply le_antisymm
  · calc
      recursiveNandTrueOutputCost 1 ≤ recursiveNandTrueCost 1 :=
        (recursiveNandOutputCosts_le_recurrence 1).2
      _ = (3 : ℝ) / 2 := recursiveNand_costs_one.2
  · let x : SignCube (2 ^ 1) := fun i ↦ if i = 0 then 1 else -1
    have hx : recursiveNAND 1 x = -1 := by
      have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin 2) := by
        decide
      have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = (1 : Fin 2) := by
        decide
      norm_num [recursiveNAND, nandFunction, x, recursiveInputBlock,
        h00, h10]
    have hcost : (recursiveNandRandomizedTree 1).inputCost x = (3 : ℝ) / 2 := by
      rw [recursiveNandRandomizedTree_inputCost_succ]
      simp_rw [recursiveNandRandomizedTree_inputCost_zero]
      have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = (0 : Fin 2) := by
        decide
      have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = (1 : Fin 2) := by
        decide
      norm_num [x, recursiveInputBlock, recursiveNAND, h00, h10]
    rw [← hcost]
    exact (recursiveNandRandomizedTree 1).inputCost_le_outputConditionalCost (-1) x hx

/-- Formal counterexample to the swapped label in Exercise 8.40(d). -/
theorem exercise8_40d_printed_false_label_is_wrong :
    recursiveNandFalseOutputCost 1 ≠ (3 : ℝ) / 2 := by
  rw [recursiveNandFalseOutputCost_one]
  norm_num

theorem recursiveNandRandomizedTree_worstCaseCost_one :
    (recursiveNandRandomizedTree 1).worstCaseCost = 2 := by
  apply le_antisymm
  · calc
      (recursiveNandRandomizedTree 1).worstCaseCost ≤
          max (recursiveNandFalseOutputCost 1) (recursiveNandTrueOutputCost 1) :=
        recursiveNandRandomizedTree_worstCaseCost_le_maxOutputCost 1
      _ = 2 := by
        rw [recursiveNandFalseOutputCost_one, recursiveNandTrueOutputCost_one]
        norm_num [max_def]
  · let x : SignCube (2 ^ 1) := fun _ ↦ -1
    have hcost : (recursiveNandRandomizedTree 1).inputCost x = 2 := by
      rw [recursiveNandRandomizedTree_inputCost_succ]
      simp_rw [recursiveNandRandomizedTree_inputCost_zero]
      norm_num [x, recursiveInputBlock, recursiveNAND]
    rw [← hcost]
    exact (recursiveNandRandomizedTree 1).inputCost_le_worstCaseCost x

theorem nandGrowthRate_lt_two : nandGrowthRate < 2 := by
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg := Real.sqrt_nonneg 33
  unfold nandGrowthRate
  nlinarith

/-- Formal counterexample to the coefficient-one inequality printed in Exercise 8.40(g). -/
theorem exercise8_40g_coefficient_one_fails_at_depth_one :
    ¬(recursiveNandRandomizedTree 1).worstCaseCost ≤ nandGrowthRate ^ 1 := by
  rw [recursiveNandRandomizedTree_worstCaseCost_one, pow_one]
  exact not_le_of_gt nandGrowthRate_lt_two

/-! ## Formula addresses and Fourier-degree evasiveness -/

/-- Tree-shaped addresses for leaves of an arity-`arity`, depth-`d` formula. -/
@[reducible] def FormulaAddress (arity : ℕ) : ℕ → Type
  | 0 => PUnit
  | d + 1 => Fin arity × FormulaAddress arity d

instance formulaAddressFintype (arity d : ℕ) : Fintype (FormulaAddress arity d) := by
  induction d with
  | zero =>
      change Fintype PUnit
      infer_instance
  | succ d ih =>
      change Fintype (Fin arity × FormulaAddress arity d)
      infer_instance

instance formulaAddressNonempty (arity d : ℕ) [NeZero arity] :
    Nonempty (FormulaAddress arity d) := by
  induction d with
  | zero =>
      change Nonempty PUnit
      infer_instance
  | succ d ih =>
      change Nonempty (Fin arity × FormulaAddress arity d)
      infer_instance

instance formulaAddressDecidableEq (arity d : ℕ) :
    DecidableEq (FormulaAddress arity d) := by
  induction d with
  | zero =>
      change DecidableEq PUnit
      infer_instance
  | succ d ih =>
      change DecidableEq (Fin arity × FormulaAddress arity d)
      infer_instance

/-- Canonical equivalence between flat indices and recursive formula addresses. -/
noncomputable def finFormulaAddressEquiv (arity : ℕ) :
    (d : ℕ) → Fin (arity ^ d) ≃ FormulaAddress arity d
  | 0 =>
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ 0
        left_inv := by intro i; apply Fin.ext; simp
        right_inv := by intro u; exact Subsingleton.elim _ _ }
  | d + 1 =>
      (finCongr (by rw [pow_succ, Nat.mul_comm])).trans
        (finProdFinEquiv.symm.trans
          ((Equiv.refl (Fin arity)).prodCongr (finFormulaAddressEquiv arity d)))

/-- Recursive NAND on the tree-shaped address type. -/
noncomputable def addressRecursiveNAND :
    (d : ℕ) → (FormulaAddress 2 d → Sign) → Sign
  | 0, x => x PUnit.unit
  | d + 1, x => nandPair
      (addressRecursiveNAND d fun a ↦ x (0, a))
      (addressRecursiveNAND d fun a ↦ x (1, a))

/-- The flat and tree-address presentations of recursive NAND agree exactly under the canonical
coordinate equivalence. -/
theorem recursiveNAND_eq_addressRecursiveNAND :
    ∀ d (x : SignCube (2 ^ d)),
      recursiveNAND d x = addressRecursiveNAND d
        (fun a ↦ x ((finFormulaAddressEquiv 2 d).symm a)) := by
  intro d
  induction d with
  | zero =>
      intro x
      simp [recursiveNAND, addressRecursiveNAND, finFormulaAddressEquiv]
  | succ d ih =>
      intro x
      rw [recursiveNAND_succ]
      change nandPair
          (recursiveNAND d (recursiveInputBlock x 0))
          (recursiveNAND d (recursiveInputBlock x 1)) = _
      rw [ih, ih]
      rfl

/-- Reindex a full finite product along an equivalence of coordinate types. -/
def piReindexEquiv {ι κ : Type*} (e : ι ≃ κ) :
    (ι → Sign) ≃ (κ → Sign) where
  toFun x k := x (e.symm k)
  invFun y i := y (e i)
  left_inv x := by funext i; simp
  right_inv y := by funext k; simp

/-- Full-parity correlation on an arbitrary finite coordinate type. -/
noncomputable def topCorrelation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Sign) → ℝ) : ℝ :=
  𝔼 x, f x * ∏ i, signValue (x i)

/-- Full-parity correlation is invariant under coordinate reindexing. -/
theorem topCorrelation_reindex
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (f : (κ → Sign) → ℝ) :
    topCorrelation (fun x ↦ f (piReindexEquiv e x)) = topCorrelation f := by
  unfold topCorrelation
  apply Fintype.expect_equiv (piReindexEquiv e)
  intro x
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [piReindexEquiv]

/-- The uniform mean of full parity is zero on every nonempty finite coordinate type. -/
theorem expect_fullParity_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (𝔼 x : ι → Sign, ∏ i, signValue (x i)) = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let inputEquiv := piReindexEquiv e
  calc
    (𝔼 x : ι → Sign, ∏ i, signValue (x i)) =
        𝔼 y : Fin (Fintype.card ι) → Sign,
          ∏ j, signValue (y j) := by
      apply Fintype.expect_equiv inputEquiv
      intro x
      apply Fintype.prod_equiv e
      intro i
      simp [inputEquiv, piReindexEquiv]
    _ = 𝔼 y : SignCube (Fintype.card ι), monomial Finset.univ y := by
      apply Finset.expect_congr rfl
      intro y _
      simp [monomial]
    _ = 0 := by
      rw [expect_monomial]
      have hcard : 0 < Fintype.card ι := Fintype.card_pos
      have huniv : (Finset.univ : Finset (Fin (Fintype.card ι))) ≠ ∅ := by
        intro h
        let i : Fin (Fintype.card ι) := ⟨0, hcard⟩
        have hi : i ∈ (Finset.univ : Finset (Fin (Fintype.card ι))) := Finset.mem_univ i
        rw [h] at hi
        simp at hi
      rw [if_neg huniv]

/-- The full coefficient of an address-form recursive NAND. -/
noncomputable def addressRecursiveNANDTopCoeff (d : ℕ) : ℝ :=
  topCorrelation fun x ↦ signValue (addressRecursiveNAND d x)

/-- The full Walsh coefficient of flat recursive NAND is the address-form top correlation. -/
theorem fourierCoeff_recursiveNAND_univ_eq_addressTopCoeff (d : ℕ) :
    fourierCoeff (recursiveNAND d).toReal Finset.univ =
      addressRecursiveNANDTopCoeff d := by
  unfold addressRecursiveNANDTopCoeff
  rw [← topCorrelation_reindex (finFormulaAddressEquiv 2 d)
    (fun x ↦ signValue (addressRecursiveNAND d x))]
  unfold topCorrelation fourierCoeff
  apply Finset.expect_congr rfl
  intro x _
  simp only [BooleanFunction.toReal]
  rw [recursiveNAND_eq_addressRecursiveNAND]
  simp [piReindexEquiv, monomial]

/-- Split an input indexed by `Fin 2 × A` into its two blocks. -/
def splitTwoBlocksEquiv (A : Type*) :
    ((Fin 2 × A) → Sign) ≃ ((A → Sign) × (A → Sign)) where
  toFun x := (fun a ↦ x (0, a), fun a ↦ x (1, a))
  invFun blocks p := if p.1 = 0 then blocks.1 p.2 else blocks.2 p.2
  left_inv x := by
    funext p
    rcases p with ⟨i, a⟩
    fin_cases i <;> simp
  right_inv blocks := by
    rcases blocks with ⟨first, second⟩
    apply Prod.ext <;> funext a <;> simp

/-- Real polynomial for NAND. -/
theorem signValue_nandPair (first second : Sign) :
    signValue (nandPair first second) =
      (-1 - signValue first - signValue second +
        signValue first * signValue second) / 2 := by
  rcases Int.units_eq_one_or first with hfirst | hfirst <;>
    rcases Int.units_eq_one_or second with hsecond | hsecond <;>
      norm_num [nandPair, hfirst, hsecond, signValue]

/-- Uniform expectation of a product of observables on two independent finite factors. -/
theorem expect_pair_mul_separate
    {A B : Type*} [Fintype A] [Fintype B]
    (f : A → ℝ) (g : B → ℝ) :
    (𝔼 p : A × B, f p.1 * g p.2) = (𝔼 a, f a) * 𝔼 b, g b := by
  rw [show (Finset.univ : Finset (A × B)) =
      (Finset.univ : Finset A) ×ˢ (Finset.univ : Finset B) by ext p; simp,
    Finset.expect_product]
  exact (Finset.expect_mul_expect Finset.univ Finset.univ f g).symm

theorem expect_div_const
    {A : Type*} [Fintype A] (f : A → ℝ) (c : ℝ) :
    (𝔼 a, f a / c) = (𝔼 a, f a) / c := by
  rw [show (fun a ↦ f a / c) = fun a ↦ f a * c⁻¹ by funext a; rw [div_eq_mul_inv],
    ← Finset.expect_mul]
  rw [div_eq_mul_inv]

/-- Algebraic expectation step underlying the full-degree proof. -/
theorem expect_nandParity_step
    {A : Type*} [Fintype A]
    (F P : A → ℝ) (hP : (𝔼 a, P a) = 0) :
    (𝔼 pair : A × A,
      ((-1 - F pair.1 - F pair.2 + F pair.1 * F pair.2) / 2) *
        (P pair.1 * P pair.2)) =
      (𝔼 a, F a * P a) ^ 2 / 2 := by
  rw [show (fun pair : A × A ↦
      ((-1 - F pair.1 - F pair.2 + F pair.1 * F pair.2) / 2) *
        (P pair.1 * P pair.2)) =
      (fun pair ↦
        (-P pair.1 / 2) * P pair.2 +
        (-(F pair.1 * P pair.1) / 2) * P pair.2 +
        P pair.1 * (-(F pair.2 * P pair.2) / 2) +
        ((F pair.1 * P pair.1) / 2) * (F pair.2 * P pair.2)) by
    funext pair
    ring]
  simp only [Finset.expect_add_distrib]
  rw [expect_pair_mul_separate (fun a ↦ -P a / 2) P,
    expect_pair_mul_separate (fun a ↦ -(F a * P a) / 2) P,
    expect_pair_mul_separate P (fun a ↦ -(F a * P a) / 2),
    expect_pair_mul_separate (fun a ↦ (F a * P a) / 2)
      (fun a ↦ F a * P a), hP]
  simp only [mul_zero, zero_mul, zero_add]
  rw [expect_div_const]
  ring

@[simp] theorem addressRecursiveNANDTopCoeff_zero :
    addressRecursiveNANDTopCoeff 0 = 1 := by
  unfold addressRecursiveNANDTopCoeff topCorrelation
  calc
    (𝔼 x : PUnit → Sign,
        signValue (addressRecursiveNAND 0 x) * ∏ i, signValue (x i)) =
        𝔼 value : Sign, signValue value * signValue value := by
      apply Fintype.expect_equiv (Equiv.funUnique PUnit Sign)
      intro x
      simp [addressRecursiveNAND]
    _ = 1 := by
      rw [Fintype.expect_eq_sum_div_card,
        show (Finset.univ : Finset Sign) = {1, -1} by
        ext x
        simp [Int.units_eq_one_or],
        Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
        Finset.sum_singleton]
      norm_num [Fintype.card_units_int, signValue]

/-- The full coefficient squares and picks up the top NAND coefficient `1/2` at every level. -/
theorem addressRecursiveNANDTopCoeff_succ (d : ℕ) :
    addressRecursiveNANDTopCoeff (d + 1) =
      addressRecursiveNANDTopCoeff d ^ 2 / 2 := by
  let F : (FormulaAddress 2 d → Sign) → ℝ := fun block ↦
    signValue (addressRecursiveNAND d block)
  let P : (FormulaAddress 2 d → Sign) → ℝ := fun block ↦
    ∏ a : FormulaAddress 2 d, signValue (block a)
  have hP : (𝔼 block : FormulaAddress 2 d → Sign, P block) = 0 := by
    exact expect_fullParity_eq_zero
  unfold addressRecursiveNANDTopCoeff topCorrelation
  calc
    (𝔼 x : FormulaAddress 2 (d + 1) → Sign,
        signValue (addressRecursiveNAND (d + 1) x) *
          ∏ i, signValue (x i)) =
        𝔼 pair : (FormulaAddress 2 d → Sign) × (FormulaAddress 2 d → Sign),
          ((-1 - F pair.1 - F pair.2 + F pair.1 * F pair.2) / 2) *
            (P pair.1 * P pair.2) := by
      apply Fintype.expect_equiv (splitTwoBlocksEquiv (FormulaAddress 2 d))
      intro x
      change signValue (nandPair
          (addressRecursiveNAND d fun a ↦ x (0, a))
          (addressRecursiveNAND d fun a ↦ x (1, a))) *
          (∏ i, signValue (x i)) = _
      rw [signValue_nandPair]
      simp only [F, P, splitTwoBlocksEquiv]
      congr 1
      rw [Fintype.prod_prod_type, Fin.prod_univ_two]
      rfl
    _ = (𝔼 block : FormulaAddress 2 d → Sign, F block * P block) ^ 2 / 2 :=
      expect_nandParity_step F P hP
    _ = (𝔼 x : FormulaAddress 2 d → Sign,
        signValue (addressRecursiveNAND d x) *
          ∏ i, signValue (x i)) ^ 2 / 2 := rfl

theorem addressRecursiveNANDTopCoeff_ne_zero (d : ℕ) :
    addressRecursiveNANDTopCoeff d ≠ 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [addressRecursiveNANDTopCoeff_succ]
      exact div_ne_zero (pow_ne_zero 2 ih) (by norm_num)

theorem fourierCoeff_recursiveNAND_univ_ne_zero (d : ℕ) :
    fourierCoeff (recursiveNAND d).toReal Finset.univ ≠ 0 := by
  rw [fourierCoeff_recursiveNAND_univ_eq_addressTopCoeff]
  exact addressRecursiveNANDTopCoeff_ne_zero d

/-- Recursive NAND has the maximum possible Fourier degree. -/
theorem fourierDegree_recursiveNAND (d : ℕ) :
    fourierDegree (recursiveNAND d).toReal = 2 ^ d := by
  apply le_antisymm (fourierDegree_le_dimension _)
  by_contra hnot
  have hlt : fourierDegree (recursiveNAND d).toReal < 2 ^ d :=
    Nat.lt_of_not_ge hnot
  have hpred : fourierDegree (recursiveNAND d).toReal ≤ 2 ^ d - 1 := by omega
  have hzero := (fourierDegree_le_iff (recursiveNAND d).toReal (2 ^ d - 1)).1
    hpred Finset.univ (by simp)
  exact fourierCoeff_recursiveNAND_univ_ne_zero d hzero

/-! ### Bridge from sign-alphabet trees to Chapter 3's binary Fourier lower bound -/

/-- Encode a sign-input/sign-output tree as a binary-input real-output Chapter 3 tree. -/
def FiniteDecisionTree.toF₂Real
    {n : ℕ} {A : Finset (Fin n)} :
    FiniteDecisionTree Sign Sign n A → F₂DecisionTree n ℝ A
  | .leaf value => .leaf (signValue value)
  | .query coordinate hcoordinate child =>
      .query coordinate hcoordinate
        ((child 1).toF₂Real) ((child (-1)).toF₂Real)

@[simp] theorem FiniteDecisionTree.eval_toF₂Real
    {n : ℕ} {A : Finset (Fin n)}
    (T : FiniteDecisionTree Sign Sign n A) (x : F₂Cube n) :
    T.toF₂Real.eval x = signValue (T.eval (binaryCubeSignEquiv n x)) := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      simp only [FiniteDecisionTree.toF₂Real, F₂DecisionTree.eval,
        FiniteDecisionTree.eval, binaryCubeSignEquiv_apply]
      by_cases hbit : x coordinate = 0
      · rw [if_pos hbit, hbit, signEncode_zero]
        exact ih 1
      · rw [if_neg hbit]
        have hsign : signEncode (x coordinate) = -1 := by
          rcases Int.units_eq_one_or (signEncode (x coordinate)) with hone | hneg
          · exfalso
            apply hbit
            apply binarySignEquiv.injective
            change signEncode (x coordinate) = signEncode 0
            rw [hone, signEncode_zero]
          · exact hneg
        rw [hsign]
        exact ih (-1)

theorem FiniteDecisionTree.depth_toF₂Real_le
    {n : ℕ} {A : Finset (Fin n)}
    (T : FiniteDecisionTree Sign Sign n A) :
    T.toF₂Real.depth ≤ T.depth := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate child ih =>
      rw [FiniteDecisionTree.toF₂Real, F₂DecisionTree.depth,
        FiniteDecisionTree.depth]
      apply Nat.add_le_add_right
      apply max_le
      · exact (ih 1).trans (Finset.le_sup (s := Finset.univ)
          (f := fun value ↦ (child value).depth) (Finset.mem_univ 1))
      · exact (ih (-1)).trans (Finset.le_sup (s := Finset.univ)
          (f := fun value ↦ (child value).depth) (Finset.mem_univ (-1)))

theorem FiniteDecisionTree.toF₂Real_computes
    {n : ℕ} {A : Finset (Fin n)}
    (target : BooleanFunction n) (T : FiniteDecisionTree Sign Sign n A)
    (hT : T.Computes target) :
    T.toF₂Real.Computes fun x ↦ target.toReal (binaryCubeSignEquiv n x) := by
  funext x
  rw [FiniteDecisionTree.eval_toF₂Real, congrFun hT]
  rfl

/-- Every deterministic sign tree computing recursive NAND has full depth. -/
theorem FiniteDecisionTree.recursiveNAND_depth_le
    (d : ℕ) (T : FiniteAlphabetDecisionTree Sign Sign (2 ^ d))
    (hT : T.Computes (recursiveNAND d)) :
    2 ^ d ≤ T.depth := by
  have hdegree := fourierDegree_toReal_le_depth_of_decisionTree
    (recursiveNAND d) T.toF₂Real
      (T.toF₂Real_computes (recursiveNAND d) hT)
  rw [fourierDegree_recursiveNAND] at hdegree
  exact hdegree.trans T.depth_toF₂Real_le

/-- Exercise 8.40(b): recursive NAND is evasive. -/
theorem deterministicDepth_recursiveNAND (d : ℕ) :
    FiniteDecisionTree.deterministicDepth (recursiveNAND d) = 2 ^ d := by
  apply le_antisymm (deterministicDepth_recursiveNAND_le d)
  obtain ⟨T, hT, hdepth⟩ :=
    FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth (recursiveNAND d)
  rw [← hdepth]
  exact T.recursiveNAND_depth_le d hT

/-! ## Even depths as iterated `Tribes_{2,2}` -/

/-- Pair two binary address digits into one quaternary digit. -/
def finFourPairEquiv : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

/-- Group consecutive pairs of binary formula-address digits. -/
noncomputable def evenFormulaAddressEquiv :
    (k : ℕ) → FormulaAddress 4 k ≃ FormulaAddress 2 (2 * k)
  | 0 => Equiv.refl PUnit
  | k + 1 =>
      { toFun := fun address ↦ by
          change Fin 2 × (Fin 2 × FormulaAddress 2 (2 * k))
          let pair := finFourPairEquiv address.1
          exact (pair.1, (pair.2, evenFormulaAddressEquiv k address.2))
        invFun := fun address ↦ by
          change Fin 2 × (Fin 2 × FormulaAddress 2 (2 * k)) at address
          exact (finFourPairEquiv.symm (address.1, address.2.1),
            (evenFormulaAddressEquiv k).symm address.2.2)
        left_inv := by
          intro address
          rcases address with ⟨digit, tail⟩
          change (finFourPairEquiv.symm (finFourPairEquiv digit),
            (evenFormulaAddressEquiv k).symm (evenFormulaAddressEquiv k tail)) =
              (digit, tail)
          simp
        right_inv := by
          intro address
          change Fin 2 × (Fin 2 × FormulaAddress 2 (2 * k)) at address
          rcases address with ⟨first, second, tail⟩
          change ((finFourPairEquiv (finFourPairEquiv.symm (first, second))).1,
            ((finFourPairEquiv (finFourPairEquiv.symm (first, second))).2,
              evenFormulaAddressEquiv k ((evenFormulaAddressEquiv k).symm tail))) =
              (first, (second, tail))
          simp }

/-- Iterated tensor composition of `Tribes_{2,2}` on quaternary formula addresses. -/
noncomputable def addressIteratedTribesTwoTwo :
    (k : ℕ) → (FormulaAddress 4 k → Sign) → Sign
  | 0, x => x PUnit.unit
  | k + 1, x => tribes 2 2 fun digit ↦
      addressIteratedTribesTwoTwo k fun tail ↦ x (digit, tail)

/-- Two NAND levels are one `Tribes_{2,2}` gate. -/
theorem nandPair_two_levels_eq_tribes (x : SignCube 4) :
    nandPair
        (nandPair (x (finFourPairEquiv.symm (0, 0)))
          (x (finFourPairEquiv.symm (0, 1))))
        (nandPair (x (finFourPairEquiv.symm (1, 0)))
          (x (finFourPairEquiv.symm (1, 1)))) =
      tribes 2 2 x := by
  change nandPair
      (nandPair
        (x (finProdFinEquiv (m := 2) (n := 2) (0, 0)))
        (x (finProdFinEquiv (m := 2) (n := 2) (0, 1))))
      (nandPair
        (x (finProdFinEquiv (m := 2) (n := 2) (1, 0)))
        (x (finProdFinEquiv (m := 2) (n := 2) (1, 1)))) = tribes 2 2 x
  rcases Int.units_eq_one_or
      (x (finProdFinEquiv (m := 2) (n := 2) ((0 : Fin 2), (0 : Fin 2)))) with h00 | h00 <;>
    rcases Int.units_eq_one_or
      (x (finProdFinEquiv (m := 2) (n := 2) ((0 : Fin 2), (1 : Fin 2)))) with h01 | h01 <;>
      rcases Int.units_eq_one_or
        (x (finProdFinEquiv (m := 2) (n := 2) ((1 : Fin 2), (0 : Fin 2)))) with h10 | h10 <;>
        rcases Int.units_eq_one_or
          (x (finProdFinEquiv (m := 2) (n := 2) ((1 : Fin 2), (1 : Fin 2)))) with h11 | h11 <;>
          simp [tribes, orFunction, andFunction, inputBlock, nandPair,
            h00, h01, h10, h11, Fin.forall_fin_two]

/-- Address-form equality `NAND^{⊗2k} = Tribes_{2,2}^{⊗k}`. -/
theorem addressRecursiveNAND_even_eq_iteratedTribes :
    ∀ k (x : FormulaAddress 4 k → Sign),
      addressRecursiveNAND (2 * k)
          (fun address ↦ x ((evenFormulaAddressEquiv k).symm address)) =
        addressIteratedTribesTwoTwo k x := by
  intro k
  induction k with
  | zero =>
      intro x
      rfl
  | succ k ih =>
      intro x
      simp only [Nat.mul_succ]
      change nandPair
          (nandPair
            (addressRecursiveNAND (2 * k)
              (fun address ↦ x (finFourPairEquiv.symm ((0 : Fin 2), (0 : Fin 2)),
                (evenFormulaAddressEquiv k).symm address)))
            (addressRecursiveNAND (2 * k)
              (fun address ↦ x (finFourPairEquiv.symm ((0 : Fin 2), (1 : Fin 2)),
                (evenFormulaAddressEquiv k).symm address))))
          (nandPair
            (addressRecursiveNAND (2 * k)
              (fun address ↦ x (finFourPairEquiv.symm ((1 : Fin 2), (0 : Fin 2)),
                (evenFormulaAddressEquiv k).symm address)))
            (addressRecursiveNAND (2 * k)
              (fun address ↦ x (finFourPairEquiv.symm ((1 : Fin 2), (1 : Fin 2)),
                (evenFormulaAddressEquiv k).symm address)))) = _
      rw [ih (fun tail ↦ x (finFourPairEquiv.symm (0, 0), tail)),
        ih (fun tail ↦ x (finFourPairEquiv.symm (0, 1), tail)),
        ih (fun tail ↦ x (finFourPairEquiv.symm (1, 0), tail)),
        ih (fun tail ↦ x (finFourPairEquiv.symm (1, 1), tail))]
      exact nandPair_two_levels_eq_tribes fun digit ↦
        addressIteratedTribesTwoTwo k fun tail ↦ x (digit, tail)

/-- Flat-coordinate version of the iterated `Tribes_{2,2}` tensor power. -/
noncomputable def iteratedTribesTwoTwo (k : ℕ) : BooleanFunction (4 ^ k) :=
  fun x ↦ addressIteratedTribesTwoTwo k
    (fun address ↦ x ((finFormulaAddressEquiv 4 k).symm address))

/-- Explicit coordinate equivalence grouping two binary levels into each quaternary level. -/
noncomputable def recursiveNandEvenTribesCoordinateEquiv (k : ℕ) :
    Fin (2 ^ (2 * k)) ≃ Fin (4 ^ k) :=
  (finFormulaAddressEquiv 2 (2 * k)).trans
    ((evenFormulaAddressEquiv k).symm.trans (finFormulaAddressEquiv 4 k).symm)

/-- Exercise 8.40(a): at even depth, recursive NAND is the iterated `Tribes_{2,2}` function,
under the explicit grouping of consecutive binary address digits. -/
theorem recursiveNAND_even_eq_iteratedTribesTwoTwo
    (k : ℕ) (x : SignCube (2 ^ (2 * k))) :
    recursiveNAND (2 * k) x =
      iteratedTribesTwoTwo k
        (piReindexEquiv (recursiveNandEvenTribesCoordinateEquiv k) x) := by
  rw [recursiveNAND_eq_addressRecursiveNAND]
  let y : FormulaAddress 4 k → Sign := fun address ↦
    x ((finFormulaAddressEquiv 2 (2 * k)).symm
      (evenFormulaAddressEquiv k address))
  have h := addressRecursiveNAND_even_eq_iteratedTribes k y
  simpa [y, iteratedTribesTwoTwo, piReindexEquiv,
    recursiveNandEvenTribesCoordinateEquiv, Equiv.trans_apply] using h

end FABL
