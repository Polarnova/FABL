/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.ProductFourierBases
public import FABL.Chapter03.SubspacesAndDecisionTrees.DecisionTrees
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Randomized decision-tree complexity on finite product spaces

Book items implemented here: Definitions 8.61--8.62; Remark 8.63; Example 8.64; the exact
geometric formula from Example 8.65 and Exercise 8.39(a); the recursive-majority resource
recurrences from Exercise 8.38; the equal-query-profile identity from Exercise 8.37(b);
Definition 8.70; and Exercise 8.42. The symmetry construction in Exercise 8.37(a), recursive NAND
construction, OS-dependent learning consequence, and entropy bound require their respective
group-action, composition, OS, and entropy theorem clusters and are not claimed by this module.

The model is finite and extensional. A deterministic tree has one branch for every symbol of an
arbitrary finite alphabet and its available-coordinate index prevents repeated queries. A
randomized tree is a finite PMF of seeds, each selecting a deterministic tree that computes the
target exactly. This is the book's zero-error model; no machine model or CSLib boundary is used.
-/

open Finset Function MeasureTheory Set
open scoped BigOperators BooleanCube ENNReal

@[expose] public section

namespace FABL

/-! ## Deterministic finite-alphabet decision trees -/

/-- A deterministic decision tree over a finite alphabet. The index is the set of coordinates
still available for query, enforcing at most one query per coordinate on every path. -/
inductive FiniteDecisionTree (Ω : Type*) (α : Type*) (n : ℕ) :
    Finset (Fin n) → Type _ where
  /-- A leaf returns its label. -/
  | leaf {available} (value : α) : FiniteDecisionTree Ω α n available
  /-- Query an available coordinate and choose the corresponding alphabet-labelled child. -/
  | query {available} (coordinate : Fin n) (mem_available : coordinate ∈ available)
      (child : Ω → FiniteDecisionTree Ω α n (available.erase coordinate)) :
      FiniteDecisionTree Ω α n available

/-- A complete finite-alphabet decision tree starts with every coordinate available. -/
abbrev FiniteAlphabetDecisionTree (Ω : Type*) (α : Type*) (n : ℕ) :=
  FiniteDecisionTree Ω α n Finset.univ

namespace FiniteDecisionTree

variable {Ω α : Type*} {n : ℕ}

/-- Execute a deterministic tree on an input. -/
def eval {available : Finset (Fin n)} :
    FiniteDecisionTree Ω α n available → (Fin n → Ω) → α
  | .leaf value, _ => value
  | .query coordinate _ child, x => (child (x coordinate)).eval x

/-- Ordered trace of queried coordinates on one input. -/
def queryTrace {available : Finset (Fin n)} :
    FiniteDecisionTree Ω α n available → (Fin n → Ω) → List (Fin n)
  | .leaf _, _ => []
  | .query coordinate _ child, x =>
      coordinate :: (child (x coordinate)).queryTrace x

/-- The set of coordinates queried on one input. -/
def querySet {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω) : Finset (Fin n) :=
  (T.queryTrace x).toFinset

/-- Number of queries made on one input. -/
def queryCount {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω) : ℕ :=
  (T.queryTrace x).length

/-- Number of leaves of a finite-alphabet decision tree. -/
def leafCount [Fintype Ω] {available : Finset (Fin n)} :
    FiniteDecisionTree Ω α n available → ℕ
  | .leaf _ => 1
  | .query _ _ child => ∑ value, (child value).leafCount

/-- Maximum root-to-leaf query count. -/
def depth [Fintype Ω] {available : Finset (Fin n)} :
    FiniteDecisionTree Ω α n available → ℕ
  | .leaf _ => 0
  | .query _ _ child => Finset.univ.sup (fun value ↦ (child value).depth) + 1

/-- A coordinate is queried exactly when it occurs in the query trace. -/
def Queries (T : FiniteAlphabetDecisionTree Ω α n)
    (coordinate : Fin n) (x : Fin n → Ω) : Prop :=
  coordinate ∈ T.queryTrace x

instance queriesDecidable (T : FiniteAlphabetDecisionTree Ω α n)
    (coordinate : Fin n) (x : Fin n → Ω) : Decidable (T.Queries coordinate x) := by
  unfold Queries
  infer_instance

/-- Every queried coordinate belongs to the tree's available-coordinate index. -/
theorem queryTrace_subset_available {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω) :
    ∀ i ∈ T.queryTrace x, i ∈ available := by
  induction T with
  | leaf value => simp [queryTrace]
  | @query available coordinate hcoordinate child ih =>
      intro i hi
      rw [queryTrace, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hcoordinate
      · exact (Finset.mem_erase.mp (ih (x coordinate) i hi)).2

/-- Query traces contain no repeated coordinate. -/
theorem queryTrace_nodup {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω) :
    (T.queryTrace x).Nodup := by
  induction T with
  | leaf value => simp [queryTrace]
  | @query available coordinate hcoordinate child ih =>
      rw [queryTrace, List.nodup_cons]
      constructor
      · intro hmem
        have havailable := queryTrace_subset_available (child (x coordinate)) x coordinate hmem
        exact (Finset.mem_erase.mp havailable).1 rfl
      · exact ih (x coordinate)

/-- Query count is the cardinality of the queried-coordinate set. -/
theorem card_querySet_eq_queryCount
    {available : Finset (Fin n)} (T : FiniteDecisionTree Ω α n available)
    (x : Fin n → Ω) :
    (T.querySet x).card = T.queryCount x := by
  exact List.toFinset_card_of_nodup (T.queryTrace_nodup x)

/-- Every path makes at most as many queries as there are available coordinates. -/
theorem queryCount_le_card_available
    {available : Finset (Fin n)} (T : FiniteDecisionTree Ω α n available)
    (x : Fin n → Ω) :
    T.queryCount x ≤ available.card := by
  rw [← card_querySet_eq_queryCount]
  exact Finset.card_le_card fun i hi ↦
    T.queryTrace_subset_available x i (by simpa [querySet] using hi)

/-- A complete tree makes at most `n` queries. -/
theorem queryCount_le_dimension
    (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) :
    T.queryCount x ≤ n := by
  simpa using T.queryCount_le_card_available x

/-- Pointwise query count is bounded by structural depth. -/
theorem queryCount_le_depth [Fintype Ω] {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x : Fin n → Ω) :
    T.queryCount x ≤ T.depth := by
  induction T with
  | leaf value => simp [queryCount, queryTrace, depth]
  | query coordinate hcoordinate child ih =>
      rw [queryCount, queryTrace, List.length_cons, depth]
      have hle : (child (x coordinate)).depth ≤
          Finset.univ.sup (fun value ↦ (child value).depth) :=
        Finset.le_sup (s := Finset.univ) (f := fun value ↦ (child value).depth)
          (Finset.mem_univ (x coordinate))
      exact Nat.succ_le_succ ((ih (x coordinate)).trans hle)

/-- Structural depth is at most the number of available coordinates. -/
theorem depth_le_card_available [Fintype Ω] {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) :
    T.depth ≤ available.card := by
  induction T with
  | leaf value => simp [depth]
  | @query available coordinate hcoordinate child ih =>
      rw [depth]
      have hsup : Finset.univ.sup (fun value ↦ (child value).depth) ≤
          (available.erase coordinate).card := by
        apply Finset.sup_le
        intro value _
        exact ih value
      have herase := Finset.card_erase_of_mem hcoordinate
      have hcard : 0 < available.card := Finset.card_pos.mpr ⟨coordinate, hcoordinate⟩
      omega

/-- Every complete tree has structural depth at most `n`. -/
theorem depth_le_dimension [Fintype Ω] (T : FiniteAlphabetDecisionTree Ω α n) :
    T.depth ≤ n := by
  simpa using T.depth_le_card_available

/-- A tree computes `f` when its evaluation is extensionally equal to `f`. -/
def Computes {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (f : (Fin n → Ω) → α) : Prop :=
  T.eval = f

theorem computes_iff {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (f : (Fin n → Ω) → α) :
    T.Computes f ↔ ∀ x, T.eval x = f x :=
  funext_iff

/-- Sum of the coordinate query indicators is the path query count. -/
theorem sum_queryIndicator_eq_queryCount
    (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) :
    (∑ i, if T.Queries i x then (1 : ℝ) else 0) = T.queryCount x := by
  classical
  calc
    (∑ i, if T.Queries i x then (1 : ℝ) else 0) =
        (((Finset.univ.filter fun i : Fin n ↦ T.Queries i x).card : ℕ) : ℝ) := by
      simpa only [Finset.sum_filter] using
        (Finset.sum_boole (R := ℝ) (fun i : Fin n ↦ T.Queries i x) Finset.univ)
    _ = ((T.querySet x).card : ℝ) := by
      have hsets : (Finset.univ.filter fun i : Fin n ↦ T.Queries i x) = T.querySet x := by
        ext i
        simp [Queries, querySet]
      rw [hsets]
    _ = T.queryCount x := by rw [T.card_querySet_eq_queryCount]

/-! ## Bridge to Chapter 3's binary trees -/

/-- Regard a Chapter 3 binary tree as a finite-alphabet tree over `ZMod 2`. -/
def ofF₂DecisionTree {available : Finset (Fin n)} :
    F₂DecisionTree n α available → FiniteDecisionTree (ZMod 2) α n available
  | .leaf value => .leaf value
  | .query coordinate hcoordinate zeroChild oneChild =>
      .query coordinate hcoordinate fun bit ↦
        if bit = 0 then ofF₂DecisionTree zeroChild else ofF₂DecisionTree oneChild

/-- The binary bridge preserves evaluation. -/
theorem eval_ofF₂DecisionTree {available : Finset (Fin n)}
    (T : F₂DecisionTree n α available) (x : Fin n → ZMod 2) :
    (ofF₂DecisionTree T).eval x = T.eval x := by
  induction T with
  | leaf value => rfl
  | query coordinate hcoordinate zeroChild oneChild hzero hone =>
      by_cases hx : x coordinate = 0
      · simpa [ofF₂DecisionTree, eval, F₂DecisionTree.eval, hx] using hzero
      · simpa [ofF₂DecisionTree, eval, F₂DecisionTree.eval, hx] using hone

/-! ## Complete trees -/

/-- Full finite-alphabet tree obtained by querying every still-available coordinate. -/
noncomputable def completeTreeAux [Nonempty Ω]
    (f : (Fin n → Ω) → α) (partialInput : Fin n → Ω)
    (available : Finset (Fin n)) : FiniteDecisionTree Ω α n available :=
  if h : available.Nonempty then
    let coordinate := available.min' h
    .query coordinate (available.min'_mem h) fun value ↦
      completeTreeAux f (Function.update partialInput coordinate value)
        (available.erase coordinate)
  else
    .leaf (f partialInput)
termination_by available.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (available.min'_mem h)

/-- Evaluation of a complete-tree suffix agrees with `f` whenever the fixed prefix agrees with
the input outside the available coordinates. -/
theorem eval_completeTreeAux [Nonempty Ω]
    (f : (Fin n → Ω) → α) (partialInput x : Fin n → Ω)
    (available : Finset (Fin n))
    (hagrees : ∀ i, i ∉ available → partialInput i = x i) :
    (completeTreeAux f partialInput available).eval x = f x := by
  rw [completeTreeAux]
  split_ifs with hnonempty
  · let coordinate := available.min' hnonempty
    have hcoordinate : coordinate ∈ available := available.min'_mem hnonempty
    change (completeTreeAux f (Function.update partialInput coordinate (x coordinate))
      (available.erase coordinate)).eval x = f x
    apply eval_completeTreeAux
    intro i hi
    by_cases hic : i = coordinate
    · subst i
      simp
    · rw [Function.update_of_ne hic]
      apply hagrees i
      intro hmem
      exact hi (Finset.mem_erase.mpr ⟨hic, hmem⟩)
  · have hempty : available = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    change f partialInput = f x
    congr 1
    funext i
    apply hagrees i
    simp [hempty]
termination_by available.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hcoordinate

/-- Canonical complete tree representing any function on a finite product alphabet. -/
noncomputable def completeTree [Nonempty Ω]
    (f : (Fin n → Ω) → α) : FiniteAlphabetDecisionTree Ω α n :=
  completeTreeAux f (fun _ ↦ Classical.choice ‹Nonempty Ω›) Finset.univ

/-- The complete tree computes its source function. -/
theorem completeTree_computes [Nonempty Ω]
    (f : (Fin n → Ω) → α) : (completeTree f).Computes f := by
  apply funext
  intro x
  apply eval_completeTreeAux
  simp

/-- A deterministic computing-tree depth always exists. -/
theorem exists_computingTree_with_depth [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) :
    ∃ depth, ∃ T : FiniteAlphabetDecisionTree Ω α n,
      T.Computes f ∧ T.depth = depth :=
  ⟨(completeTree f).depth, completeTree f, completeTree_computes f, rfl⟩

/-- Deterministic decision-tree depth over a finite alphabet. -/
noncomputable def deterministicDepth [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) : ℕ :=
  by
    classical
    exact Nat.find (exists_computingTree_with_depth f)

/-- A depth-optimal deterministic tree exists. -/
theorem exists_computingTree_depth_eq_deterministicDepth [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) :
    ∃ T : FiniteAlphabetDecisionTree Ω α n,
      T.Computes f ∧ T.depth = deterministicDepth f :=
  by
    classical
    exact Nat.find_spec (exists_computingTree_with_depth f)

/-- Deterministic depth is at most the depth of any computing tree. -/
theorem deterministicDepth_le_of_computes [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) (T : FiniteAlphabetDecisionTree Ω α n)
    (hT : T.Computes f) :
    deterministicDepth f ≤ T.depth :=
  by
    classical
    exact Nat.find_min' (exists_computingTree_with_depth f) ⟨T, hT, rfl⟩

/-- A deterministic computing-tree leaf count always exists. -/
theorem exists_computingTree_with_leafCount [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) :
    ∃ size, ∃ T : FiniteAlphabetDecisionTree Ω α n,
      T.Computes f ∧ T.leafCount = size :=
  ⟨(completeTree f).leafCount, completeTree f, completeTree_computes f, rfl⟩

/-- Minimum number of leaves of a deterministic tree computing `f`. -/
noncomputable def deterministicSize [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) : ℕ :=
  by
    classical
    exact Nat.find (exists_computingTree_with_leafCount f)

/-! ## The decision-tree process -/

/-- O'Donnell, Definition 8.70: a coupled outcome of the decision-tree process. The entire
independent input is sampled up front and then revealed in the tree's adaptive query order; this is
the standard eager coupling of the book's lazy process. -/
structure ProcessSample (T : FiniteAlphabetDecisionTree Ω α n) where
  /-- Final input string. -/
  input : Fin n → Ω
  /-- Adaptive order in which coordinates were revealed. -/
  trace : List (Fin n)
  /-- The trace is exactly the tree execution trace on the final input. -/
  trace_eq : trace = T.queryTrace input

namespace ProcessSample

/-- Couple an input with its adaptive query trace. -/
def ofInput (T : FiniteAlphabetDecisionTree Ω α n) (x : Fin n → Ω) : ProcessSample T where
  input := x
  trace := T.queryTrace x
  trace_eq := rfl

/-- Queried coordinate set `J` from Definition 8.70. -/
def queriedSet (T : FiniteAlphabetDecisionTree Ω α n) (sample : ProcessSample T) :
    Finset (Fin n) :=
  sample.trace.toFinset

/-- The trace of a process sample has no repeated coordinate. -/
theorem trace_nodup (T : FiniteAlphabetDecisionTree Ω α n) (sample : ProcessSample T) :
    sample.trace.Nodup := by
  rw [sample.trace_eq]
  exact T.queryTrace_nodup sample.input

end ProcessSample

/-- Distribution of the coupled decision-tree process under the product law `π⊗n`. -/
noncomputable def decisionTreeProcessPMF [Fintype Ω]
    (π : PMF Ω) (T : FiniteAlphabetDecisionTree Ω α n) : PMF (ProcessSample T) :=
  (productProbabilityPMF π n).map (ProcessSample.ofInput T)

/-- Exercise 8.42: the final string generated by the decision-tree process has exactly the product
distribution `π⊗n`. -/
theorem decisionTreeProcessPMF_map_input [Fintype Ω]
    (π : PMF Ω) (T : FiniteAlphabetDecisionTree Ω α n) :
    (decisionTreeProcessPMF π T).map ProcessSample.input = productProbabilityPMF π n := by
  rw [decisionTreeProcessPMF, PMF.map_comp]
  have hcomp : ProcessSample.input ∘ ProcessSample.ofInput T =
      id := by
    funext x
    rfl
  rw [hcomp, PMF.map_id]

/-- A computing tree's value is already determined after the process reaches its leaf. -/
theorem ProcessSample.eval_eq_of_computes
    (T : FiniteAlphabetDecisionTree Ω α n) {f : (Fin n → Ω) → α}
    (hT : T.Computes f) (sample : ProcessSample T) :
    T.eval sample.input = f sample.input := by
  exact congrFun hT sample.input

end FiniteDecisionTree

/-! ## Zero-error randomized trees -/

/-- O'Donnell, Definition 8.61: a finite presentation of a probability distribution over
deterministic trees, all of which compute `f` exactly. -/
structure RandomizedDecisionTree
    (Ω : Type*) (α : Type*) (n : ℕ) (f : (Fin n → Ω) → α) where
  /-- Finite random seed selecting a deterministic tree. -/
  Seed : Type
  /-- The seed space is finite. -/
  seedFintype : Fintype Seed
  /-- The seed space is nonempty. -/
  seedNonempty : Nonempty Seed
  /-- Distribution of the random seed. -/
  seedLaw : PMF Seed
  /-- Deterministic tree selected by a seed. -/
  tree : Seed → FiniteAlphabetDecisionTree Ω α n
  /-- Zero-error correctness. -/
  computes : ∀ seed, (tree seed).Computes f

attribute [instance] RandomizedDecisionTree.seedFintype
attribute [instance] RandomizedDecisionTree.seedNonempty

namespace RandomizedDecisionTree

variable {Ω α : Type*} {n : ℕ} {f : (Fin n → Ω) → α}

/-- A deterministic computing tree as a point-mass randomized tree. -/
noncomputable def ofDeterministic
    (T : FiniteAlphabetDecisionTree Ω α n) (hT : T.Computes f) :
    RandomizedDecisionTree Ω α n f where
  Seed := PUnit
  seedFintype := inferInstance
  seedNonempty := inferInstance
  seedLaw := PMF.pure PUnit.unit
  tree := fun _ ↦ T
  computes := fun _ ↦ hT

/-- The induced PMF on deterministic trees. -/
noncomputable def treePMF (T : RandomizedDecisionTree Ω α n f) :
    PMF (FiniteAlphabetDecisionTree Ω α n) :=
  T.seedLaw.map T.tree

/-- Every tree in the induced distribution's support computes the target exactly. -/
theorem treePMF_support_computes (T : RandomizedDecisionTree Ω α n f)
    (tree : FiniteAlphabetDecisionTree Ω α n) (htree : tree ∈ T.treePMF.support) :
    tree.Computes f := by
  rw [treePMF, PMF.mem_support_map_iff] at htree
  rcases htree with ⟨seed, _, rfl⟩
  exact T.computes seed

/-- Expected query count on a fixed input. -/
noncomputable def inputCost (T : RandomizedDecisionTree Ω α n f)
    (x : Fin n → Ω) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦ ((T.tree seed).queryCount x : ℝ)

/-- Definition 8.61: worst-case expected query cost. -/
noncomputable def worstCaseCost [Fintype Ω] [Nonempty Ω]
    (T : RandomizedDecisionTree Ω α n f) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty T.inputCost

/-- Every input cost is bounded by the randomized tree's worst-case cost. -/
theorem inputCost_le_worstCaseCost [Fintype Ω] [Nonempty Ω]
    (T : RandomizedDecisionTree Ω α n f) (x : Fin n → Ω) :
    T.inputCost x ≤ T.worstCaseCost := by
  exact Finset.le_sup' T.inputCost (Finset.mem_univ x)

/-- Every zero-error randomized decision tree uses at most `n` queries in expectation. -/
theorem inputCost_le_dimension
    (T : RandomizedDecisionTree Ω α n f) (x : Fin n → Ω) :
    T.inputCost x ≤ n := by
  unfold inputCost pmfExpectation
  calc
    (∑ seed, (T.seedLaw seed).toReal * ((T.tree seed).queryCount x : ℝ)) ≤
        ∑ seed, (T.seedLaw seed).toReal * n := by
      apply Finset.sum_le_sum
      intro seed _
      gcongr
      exact_mod_cast (T.tree seed).queryCount_le_dimension x
    _ = n := by
      rw [← Finset.sum_mul]
      have hmass : ∑ seed, (T.seedLaw seed).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun seed _ ↦ T.seedLaw.apply_ne_top seed)]
        simpa only [tsum_fintype, ENNReal.toReal_one] using
          congrArg ENNReal.toReal T.seedLaw.tsum_coe
      rw [hmass, one_mul]

/-- Probability that coordinate `i` is queried on input `x`. -/
noncomputable def queryProbabilityOnInput
    (T : RandomizedDecisionTree Ω α n f) (i : Fin n) (x : Fin n → Ω) : ℝ :=
  pmfExpectation T.seedLaw fun seed ↦
    if (T.tree seed).Queries i x then 1 else 0

/-- O'Donnell, Definition 8.62: query probability under the product input law. -/
noncomputable def queryProbability [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) (i : Fin n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦ T.queryProbabilityOnInput i x

/-- Definition 8.62: average number of queried coordinates under `π⊗n`. -/
noncomputable def averageCost [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) T.inputCost

/-- Expected input cost is nonnegative. -/
theorem inputCost_nonneg (T : RandomizedDecisionTree Ω α n f) (x : Fin n → Ω) :
    0 ≤ T.inputCost x := by
  exact pmfExpectation_nonneg T.seedLaw fun seed ↦ by positivity

/-- Worst-case query cost is nonnegative. -/
theorem worstCaseCost_nonneg [Fintype Ω] [Nonempty Ω]
    (T : RandomizedDecisionTree Ω α n f) :
    0 ≤ T.worstCaseCost := by
  let x₀ : Fin n → Ω := fun _ ↦ Classical.choice ‹Nonempty Ω›
  exact (T.inputCost_nonneg x₀).trans
    (Finset.le_sup' T.inputCost (Finset.mem_univ x₀))

/-- Average query cost is nonnegative. -/
theorem averageCost_nonneg [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    0 ≤ T.averageCost π :=
  pmfExpectation_nonneg (productProbabilityPMF π n) T.inputCost_nonneg

/-- Coordinate query probabilities are nonnegative. -/
theorem queryProbability_nonneg [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) (i : Fin n) :
    0 ≤ T.queryProbability π i := by
  apply pmfExpectation_nonneg
  intro x
  apply pmfExpectation_nonneg
  intro seed
  split <;> norm_num

/-- Coordinate query probabilities are at most one. -/
theorem queryProbability_le_one [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) (i : Fin n) :
    T.queryProbability π i ≤ 1 := by
  calc
    T.queryProbability π i ≤ pmfExpectation (productProbabilityPMF π n) (fun _ ↦ 1) := by
      apply pmfExpectation_mono
      intro x
      calc
        T.queryProbabilityOnInput i x ≤ pmfExpectation T.seedLaw (fun _ ↦ 1) := by
          apply pmfExpectation_mono
          intro seed
          split <;> norm_num
        _ = 1 := pmfExpectation_const_one _
    _ = 1 := pmfExpectation_const_one _

/-- Maximum coordinate revealment of a randomized tree. -/
noncomputable def revealment [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (T.queryProbability π)
  else 0

/-- Equation (8.10) on a fixed input: the sum of coordinate query probabilities is the expected
query count. -/
theorem sum_queryProbabilityOnInput_eq_inputCost
    (T : RandomizedDecisionTree Ω α n f) (x : Fin n → Ω) :
    (∑ i, T.queryProbabilityOnInput i x) = T.inputCost x := by
  classical
  unfold queryProbabilityOnInput inputCost
  calc
    (∑ i, pmfExpectation T.seedLaw fun seed ↦
        if (T.tree seed).Queries i x then 1 else 0) =
      pmfExpectation T.seedLaw (fun seed ↦
        ∑ i, if (T.tree seed).Queries i x then 1 else 0) := by
      rw [pmfExpectation_sum]
    _ = pmfExpectation T.seedLaw (fun seed ↦ ((T.tree seed).queryCount x : ℝ)) := by
      apply congrArg (pmfExpectation T.seedLaw)
      funext seed
      exact (T.tree seed).sum_queryIndicator_eq_queryCount x

/-- O'Donnell, equation (8.10): `Δ(T) = ∑ᵢ δᵢ(T)` equals the expected number of queried
coordinates. -/
theorem sum_queryProbability_eq_averageCost [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    (∑ i, T.queryProbability π i) = T.averageCost π := by
  classical
  unfold queryProbability averageCost
  calc
    (∑ i, pmfExpectation (productProbabilityPMF π n)
        fun x ↦ T.queryProbabilityOnInput i x) =
      pmfExpectation (productProbabilityPMF π n)
        (fun x ↦ ∑ i, T.queryProbabilityOnInput i x) := by
      rw [pmfExpectation_sum]
    _ = pmfExpectation (productProbabilityPMF π n) T.inputCost := by
      apply congrArg (pmfExpectation (productProbabilityPMF π n))
      funext x
      exact T.sum_queryProbabilityOnInput_eq_inputCost x

/-- The distributional average cost is at most the worst-case input cost. -/
theorem averageCost_le_worstCaseCost [Fintype Ω] [Nonempty Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    T.averageCost π ≤ T.worstCaseCost := by
  calc
    T.averageCost π ≤ pmfExpectation (productProbabilityPMF π n)
        (fun _ ↦ T.worstCaseCost) :=
      pmfExpectation_mono _ fun x ↦ T.inputCost_le_worstCaseCost x
    _ = T.worstCaseCost := pmfExpectation_const _ _

/-- Maximum revealment is at most the total average number of queries. -/
theorem revealment_le_averageCost [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    T.revealment π ≤ T.averageCost π := by
  rw [revealment]
  split_ifs with hnonempty
  · apply Finset.sup'_le hnonempty
    intro i hi
    calc
      T.queryProbability π i ≤ ∑ j, T.queryProbability π j := by
        exact Finset.single_le_sum (fun j _ ↦ T.queryProbability_nonneg π j) hi
      _ = T.averageCost π := T.sum_queryProbability_eq_averageCost π
  · exact T.averageCost_nonneg π

/-- Every coordinate query probability is bounded by maximum revealment. -/
theorem queryProbability_le_revealment [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) (i : Fin n) :
    T.queryProbability π i ≤ T.revealment π := by
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i, Finset.mem_univ i⟩
  rw [revealment, dif_pos hnonempty]
  exact Finset.le_sup' (T.queryProbability π) (Finset.mem_univ i)

/-- Total average query cost is at most dimension times maximum revealment. -/
theorem averageCost_le_card_mul_revealment [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    T.averageCost π ≤ (n : ℝ) * T.revealment π := by
  rw [← T.sum_queryProbability_eq_averageCost π]
  calc
    (∑ i, T.queryProbability π i) ≤ ∑ _i : Fin n, T.revealment π := by
      apply Finset.sum_le_sum
      intro i _
      exact T.queryProbability_le_revealment π i
    _ = (n : ℝ) * T.revealment π := by simp

/-- A randomized tree has equal query probabilities in all coordinates. -/
def HasEqualQueryProbabilities [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) : Prop :=
  ∀ i j, T.queryProbability π i = T.queryProbability π j

/-- Exercise 8.37(b): when all coordinate query probabilities are equal, revealment is
`Δ(T)/n`. -/
theorem revealment_eq_averageCost_div [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω)
    (hn : 0 < n) (hequal : T.HasEqualQueryProbabilities π) :
    T.revealment π = T.averageCost π / n := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨i₀, Finset.mem_univ i₀⟩
  have hreveal : T.revealment π = T.queryProbability π i₀ := by
    rw [revealment, dif_pos hnonempty]
    apply le_antisymm
    · apply Finset.sup'_le hnonempty
      intro i _
      exact (hequal i i₀).le
    · exact Finset.le_sup' (T.queryProbability π) (Finset.mem_univ i₀)
  have haverage : T.averageCost π = (n : ℝ) * T.queryProbability π i₀ := by
    rw [← T.sum_queryProbability_eq_averageCost π]
    calc
      (∑ i, T.queryProbability π i) = ∑ _i : Fin n, T.queryProbability π i₀ := by
        apply Finset.sum_congr rfl
        intro i _
        exact hequal i i₀
      _ = (n : ℝ) * T.queryProbability π i₀ := by simp
  rw [hreveal, haverage]
  field_simp

/-- Average query cost of one deterministic tree. -/
noncomputable def deterministicAverageCost [Fintype Ω]
    (π : PMF Ω) (T : FiniteAlphabetDecisionTree Ω α n) : ℝ :=
  pmfExpectation (productProbabilityPMF π n) fun x ↦ (T.queryCount x : ℝ)

/-- Average cost is equivalently the seed expectation of deterministic average costs. -/
theorem averageCost_eq_seedExpectation [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    T.averageCost π =
      pmfExpectation T.seedLaw fun seed ↦ deterministicAverageCost π (T.tree seed) := by
  unfold averageCost inputCost deterministicAverageCost pmfExpectation
  simp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- A point-mass randomized tree has the deterministic tree's average cost. -/
theorem averageCost_ofDeterministic [Fintype Ω]
    (π : PMF Ω) (T : FiniteAlphabetDecisionTree Ω α n) (hT : T.Computes f) :
    (ofDeterministic T hT).averageCost π = deterministicAverageCost π T := by
  rw [averageCost_eq_seedExpectation]
  simp [ofDeterministic, pmfExpectation_pure]

/-- Point-mass randomization preserves pointwise query count. -/
theorem inputCost_ofDeterministic
    (T : FiniteAlphabetDecisionTree Ω α n) (hT : T.Computes f)
    (x : Fin n → Ω) :
    (ofDeterministic T hT).inputCost x = T.queryCount x := by
  simp [inputCost, ofDeterministic, pmfExpectation_pure]

/-- Point-mass worst-case cost is bounded by structural depth. -/
theorem worstCaseCost_ofDeterministic_le_depth [Fintype Ω] [Nonempty Ω]
    (T : FiniteAlphabetDecisionTree Ω α n) (hT : T.Computes f) :
    (ofDeterministic T hT).worstCaseCost ≤ T.depth := by
  rw [worstCaseCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  rw [inputCost_ofDeterministic]
  exact_mod_cast T.queryCount_le_depth x

/-- Remark 8.63: some deterministic tree in a randomized tree's support has no larger average
cost. -/
theorem exists_deterministic_averageCost_le [Fintype Ω]
    (T : RandomizedDecisionTree Ω α n f) (π : PMF Ω) :
    ∃ seed, deterministicAverageCost π (T.tree seed) ≤ T.averageCost π := by
  letI : MeasurableSpace T.Seed := ⊤
  letI : MeasurableSingletonClass T.Seed :=
    ⟨fun _ ↦ by simp⟩
  have hint : Integrable
      (fun seed ↦ deterministicAverageCost π (T.tree seed)) T.seedLaw.toMeasure :=
    Integrable.of_finite
  obtain ⟨seed, hseed⟩ := MeasureTheory.exists_le_integral hint
  refine ⟨seed, ?_⟩
  rw [← pmfExpectation_eq_integral, ← T.averageCost_eq_seedExpectation] at hseed
  exact hseed

/-- Definition 8.61: zero-error randomized decision-tree complexity. -/
noncomputable def complexity [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) : ℝ :=
  sInf {cost | ∃ T : RandomizedDecisionTree Ω α n f, cost = T.worstCaseCost}

/-- Definition 8.62: minimum average query cost under `π⊗n`. -/
noncomputable def averageComplexity [Fintype Ω]
    (π : PMF Ω) (f : (Fin n → Ω) → α) : ℝ :=
  sInf {cost | ∃ T : RandomizedDecisionTree Ω α n f, cost = T.averageCost π}

/-- Exercise 8.37(b): minimum maximum-coordinate revealment. -/
noncomputable def functionRevealment [Fintype Ω]
    (π : PMF Ω) (f : (Fin n → Ω) → α) : ℝ :=
  sInf {δ | ∃ T : RandomizedDecisionTree Ω α n f, δ = T.revealment π}

/-- Randomized decision-tree complexity is nonnegative. -/
theorem complexity_nonneg [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) :
    0 ≤ complexity f := by
  rw [complexity]
  apply le_csInf
  · let T := ofDeterministic (FiniteDecisionTree.completeTree f)
      (FiniteDecisionTree.completeTree_computes f)
    exact ⟨T.worstCaseCost, T, rfl⟩
  · intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.worstCaseCost_nonneg

/-- The randomized complexity is at most deterministic decision-tree depth. -/
theorem complexity_le_deterministicDepth [Fintype Ω] [Nonempty Ω]
    (f : (Fin n → Ω) → α) :
    complexity f ≤ FiniteDecisionTree.deterministicDepth f := by
  obtain ⟨T, hT, hdepth⟩ :=
    FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth f
  rw [complexity]
  calc
    sInf {cost | ∃ S : RandomizedDecisionTree Ω α n f, cost = S.worstCaseCost} ≤
        (ofDeterministic T hT).worstCaseCost := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro cost hcost
        rcases hcost with ⟨S, rfl⟩
        exact S.worstCaseCost_nonneg
      · exact ⟨ofDeterministic T hT, rfl⟩
    _ ≤ T.depth := worstCaseCost_ofDeterministic_le_depth T hT
    _ = FiniteDecisionTree.deterministicDepth f := by exact_mod_cast hdepth

/-- Minimum average query cost is nonnegative. -/
theorem averageComplexity_nonneg [Fintype Ω]
    (π : PMF Ω) (f : (Fin n → Ω) → α) :
    0 ≤ averageComplexity π f := by
  rw [averageComplexity]
  apply le_csInf
  · letI : Nonempty Ω := ⟨π.support_nonempty.choose⟩
    let T := ofDeterministic (FiniteDecisionTree.completeTree f)
      (FiniteDecisionTree.completeTree_computes f)
    exact ⟨T.averageCost π, T, rfl⟩
  · intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.averageCost_nonneg π

end RandomizedDecisionTree

/-! ## Example 8.64: randomized evaluation of `Maj₃` -/

/-- Query two distinct coordinates; return their common value when equal and otherwise query the
third coordinate. -/
def majorityThreePairTree (i j k : Fin 3) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    FiniteAlphabetDecisionTree Sign Sign 3 :=
  .query i (by simp) fun first ↦
    .query j (by simp [hji]) fun second ↦
      if first = second then
        .leaf first
      else
        .query k (by simp [hki, hkj]) fun third ↦ .leaf third

/-- The tree querying coordinates `0,1,2`. -/
def majorityThreeTree01 : FiniteAlphabetDecisionTree Sign Sign 3 :=
  majorityThreePairTree 0 1 2 (by decide) (by decide) (by decide)

/-- The tree querying coordinates `0,2,1`. -/
def majorityThreeTree02 : FiniteAlphabetDecisionTree Sign Sign 3 :=
  majorityThreePairTree 0 2 1 (by decide) (by decide) (by decide)

/-- The tree querying coordinates `1,2,0`. -/
def majorityThreeTree12 : FiniteAlphabetDecisionTree Sign Sign 3 :=
  majorityThreePairTree 1 2 0 (by decide) (by decide) (by decide)

theorem majorityThreeTree01_computes :
    majorityThreeTree01.Computes (majority 3) := by
  apply funext
  intro x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [majorityThreeTree01, majorityThreePairTree,
          FiniteDecisionTree.eval, majority, thresholdSign, h0, h1, h2] <;>
        norm_num [Fin.sum_univ_three, h0, h1, h2, signValue]

theorem majorityThreeTree02_computes :
    majorityThreeTree02.Computes (majority 3) := by
  apply funext
  intro x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [majorityThreeTree02, majorityThreePairTree,
          FiniteDecisionTree.eval, majority, thresholdSign, h0, h1, h2] <;>
        norm_num [Fin.sum_univ_three, h0, h1, h2, signValue]

theorem majorityThreeTree12_computes :
    majorityThreeTree12.Computes (majority 3) := by
  apply funext
  intro x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [majorityThreeTree12, majorityThreePairTree,
          FiniteDecisionTree.eval, majority, thresholdSign, h0, h1, h2] <;>
        norm_num [Fin.sum_univ_three, h0, h1, h2, signValue]

/-- The three equiprobable pair-first trees from Example 8.64. -/
def majorityThreeTreeBySeed (seed : Fin 3) : FiniteAlphabetDecisionTree Sign Sign 3 :=
  if seed = 0 then majorityThreeTree01
  else if seed = 1 then majorityThreeTree02
  else majorityThreeTree12

@[simp] theorem majorityThreeTreeBySeed_zero :
    majorityThreeTreeBySeed 0 = majorityThreeTree01 := by
  simp [majorityThreeTreeBySeed]

@[simp] theorem majorityThreeTreeBySeed_one :
    majorityThreeTreeBySeed 1 = majorityThreeTree02 := by
  simp [majorityThreeTreeBySeed]

@[simp] theorem majorityThreeTreeBySeed_two :
    majorityThreeTreeBySeed 2 = majorityThreeTree12 := by
  rw [majorityThreeTreeBySeed, if_neg (by decide), if_neg (by decide)]

theorem majorityThreeTreeBySeed_computes (seed : Fin 3) :
    (majorityThreeTreeBySeed seed).Computes (majority 3) := by
  fin_cases seed <;>
    simp [majorityThreeTreeBySeed, majorityThreeTree01_computes,
      majorityThreeTree02_computes, majorityThreeTree12_computes]

/-- The zero-error randomized `Maj₃` tree from Example 8.64. -/
noncomputable def majorityThreeRandomizedTree :
    RandomizedDecisionTree Sign Sign 3 (majority 3) where
  Seed := Fin 3
  seedFintype := inferInstance
  seedNonempty := inferInstance
  seedLaw := uniformPMF (Fin 3)
  tree := majorityThreeTreeBySeed
  computes := majorityThreeTreeBySeed_computes

theorem queryCount_majorityThreeTree01 (x : SignCube 3) :
    majorityThreeTree01.queryCount x = if x 0 = x 1 then 2 else 3 := by
  by_cases h : x 0 = x 1 <;>
    simp [majorityThreeTree01, majorityThreePairTree,
      FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace, h]

theorem queryCount_majorityThreeTree02 (x : SignCube 3) :
    majorityThreeTree02.queryCount x = if x 0 = x 2 then 2 else 3 := by
  by_cases h : x 0 = x 2 <;>
    simp [majorityThreeTree02, majorityThreePairTree,
      FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace, h]

theorem queryCount_majorityThreeTree12 (x : SignCube 3) :
    majorityThreeTree12.queryCount x = if x 1 = x 2 then 2 else 3 := by
  by_cases h : x 1 = x 2 <;>
    simp [majorityThreeTree12, majorityThreePairTree,
      FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace, h]

/-- Exact input-cost formula for the randomized `Maj₃` tree. -/
theorem majorityThreeRandomizedTree_inputCost (x : SignCube 3) :
    majorityThreeRandomizedTree.inputCost x =
      ((if x 0 = x 1 then (2 : ℝ) else 3) +
        (if x 0 = x 2 then (2 : ℝ) else 3) +
        (if x 1 = x 2 then (2 : ℝ) else 3)) / 3 := by
  change pmfExpectation (uniformPMF (Fin 3))
      (fun seed ↦ ((majorityThreeTreeBySeed seed).queryCount x : ℝ)) = _
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_three,
    queryCount_majorityThreeTree01, queryCount_majorityThreeTree02,
    queryCount_majorityThreeTree12]

/-- Example 8.64: every input costs at most `8/3` in expectation. -/
theorem majorityThreeRandomizedTree_inputCost_le (x : SignCube 3) :
    majorityThreeRandomizedTree.inputCost x ≤ (8 : ℝ) / 3 := by
  rw [majorityThreeRandomizedTree_inputCost]
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [h0, h1, h2] <;> norm_num

/-- A worst-case `Maj₃` input with exactly one dissenting coordinate. -/
def majorityThreeWorstInput : SignCube 3 :=
  fun i ↦ if i = 2 then -1 else 1

theorem majorityThreeRandomizedTree_worstInputCost :
    majorityThreeRandomizedTree.inputCost majorityThreeWorstInput = (8 : ℝ) / 3 := by
  rw [majorityThreeRandomizedTree_inputCost]
  simp [majorityThreeWorstInput, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  norm_num

/-- Example 8.64: the randomized `Maj₃` tree has worst-case cost at most `8/3`. -/
theorem majorityThreeRandomizedTree_worstCaseCost_le :
    majorityThreeRandomizedTree.worstCaseCost ≤ (8 : ℝ) / 3 := by
  rw [RandomizedDecisionTree.worstCaseCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  exact majorityThreeRandomizedTree_inputCost_le x

/-- Example 8.64: the worst-case cost of the displayed randomized tree is exactly `8/3`. -/
theorem majorityThreeRandomizedTree_worstCaseCost :
    majorityThreeRandomizedTree.worstCaseCost = (8 : ℝ) / 3 := by
  apply le_antisymm majorityThreeRandomizedTree_worstCaseCost_le
  calc
    (8 : ℝ) / 3 = majorityThreeRandomizedTree.inputCost majorityThreeWorstInput :=
      majorityThreeRandomizedTree_worstInputCost.symm
    _ ≤ majorityThreeRandomizedTree.worstCaseCost :=
      majorityThreeRandomizedTree.inputCost_le_worstCaseCost majorityThreeWorstInput

/-- Example 8.64: a fixed pair-first `Maj₃` tree uses `5/2` queries on average under the uniform
input law. -/
theorem majorityThreeTree01_uniform_averageCost :
    RandomizedDecisionTree.deterministicAverageCost (uniformPMF Sign) majorityThreeTree01 =
      (5 : ℝ) / 2 := by
  unfold RandomizedDecisionTree.deterministicAverageCost
  have huniform : productProbabilityPMF (uniformPMF Sign) 3 = uniformPMF (SignCube 3) := by
    ext x
    simp only [productProbabilityPMF_apply, uniformPMF, PMF.uniformOfFintype_apply,
      Fintype.card_pi, Fintype.card_fin, Fintype.card_units_int,
      Finset.prod_const, Finset.card_univ, Nat.cast_ofNat, Nat.cast_pow]
    exact ENNReal.inv_pow.symm
  rw [huniform]
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : SignCube 3, if x 0 = x 1 then (2 : ℝ) else 3) = 20 := by
    let e : SignCube 3 ≃ Sign × (Sign × Sign) :=
      { toFun := fun x ↦ (x 0, x 1, x 2)
        invFun := fun values i ↦
          if i = 0 then values.1 else if i = 1 then values.2.1 else values.2.2
        left_inv := by
          intro x
          funext i
          fin_cases i <;> simp
        right_inv := by
          intro values
          rcases values with ⟨first, second, third⟩
          simp }
    calc
      (∑ x : SignCube 3, if x 0 = x 1 then (2 : ℝ) else 3) =
          ∑ values : Sign × (Sign × Sign),
            if values.1 = values.2.1 then (2 : ℝ) else 3 := by
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ first : Sign, ∑ second : Sign, ∑ _third : Sign,
            if first = second then (2 : ℝ) else 3 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro first _
        rw [Fintype.sum_prod_type]
      _ = ∑ first : Sign, ∑ second : Sign,
            2 * (if first = second then (2 : ℝ) else 3) := by
        apply Finset.sum_congr rfl
        intro first _
        apply Finset.sum_congr rfl
        intro second _
        norm_num
      _ = ∑ _first : Sign, (10 : ℝ) := by
        apply Finset.sum_congr rfl
        intro first _
        calc
          (∑ second : Sign, 2 * (if first = second then (2 : ℝ) else 3)) =
              ∑ second : Sign, (6 + if second = first then (-2 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro second _
            by_cases h : first = second
            · rw [if_pos h, if_pos h.symm]
              norm_num
            · rw [if_neg h, if_neg (Ne.symm h)]
              norm_num
          _ = (∑ _second : Sign, (6 : ℝ)) +
              ∑ second : Sign, if second = first then (-2 : ℝ) else 0 := by
            rw [Finset.sum_add_distrib]
          _ = 10 := by
            rw [Fintype.sum_ite_eq']
            norm_num [Fintype.card_units_int]
      _ = 20 := by norm_num [Fintype.card_units_int]
  simp_rw [queryCount_majorityThreeTree01]
  have hsumCast :
      (∑ x : SignCube 3, ((if x 0 = x 1 then 2 else 3 : ℕ) : ℝ)) = 20 := by
    calc
      (∑ x : SignCube 3, ((if x 0 = x 1 then 2 else 3 : ℕ) : ℝ)) =
          ∑ x : SignCube 3, if x 0 = x 1 then (2 : ℝ) else 3 := by
        apply Finset.sum_congr rfl
        intro x _
        split <;> norm_num
      _ = 20 := hsum
  rw [hsumCast]
  norm_num [Fintype.card_pi, Fintype.card_units_int]

/-- Example 8.64: `RDT(Maj₃) ≤ 8/3`. -/
theorem randomizedDecisionTreeComplexity_majority_three_le :
    RandomizedDecisionTree.complexity (majority 3) ≤ (8 : ℝ) / 3 := by
  rw [RandomizedDecisionTree.complexity]
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.worstCaseCost_nonneg
  · refine ⟨majorityThreeRandomizedTree, ?_⟩
    exact majorityThreeRandomizedTree_worstCaseCost.symm

/-- The point-mass randomized presentation of the fixed pair-first `Maj₃` tree. -/
noncomputable def majorityThreeDeterministicRandomizedTree :
    RandomizedDecisionTree Sign Sign 3 (majority 3) :=
  RandomizedDecisionTree.ofDeterministic majorityThreeTree01
    majorityThreeTree01_computes

theorem majorityThreeDeterministicRandomizedTree_averageCost :
    majorityThreeDeterministicRandomizedTree.averageCost (uniformPMF Sign) =
      (5 : ℝ) / 2 := by
  rw [majorityThreeDeterministicRandomizedTree,
    RandomizedDecisionTree.averageCost_ofDeterministic]
  exact majorityThreeTree01_uniform_averageCost

/-- Example 8.64: `Δ(Maj₃) ≤ 5/2` under the uniform input law. -/
theorem averageDecisionTreeComplexity_majority_three_le :
    RandomizedDecisionTree.averageComplexity (uniformPMF Sign) (majority 3) ≤
      (5 : ℝ) / 2 := by
  rw [RandomizedDecisionTree.averageComplexity]
  apply csInf_le
  · refine ⟨0, ?_⟩
    intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.averageCost_nonneg (uniformPMF Sign)
  · refine ⟨majorityThreeDeterministicRandomizedTree, ?_⟩
    exact majorityThreeDeterministicRandomizedTree_averageCost.symm

/-! ## Example 8.65: the OR query-cost formula -/

/-- The tail-sum expression for the expected number of sequential OR queries when each input bit
is true independently with probability `p`. -/
noncomputable def orAverageQueryCost (n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 - p) ^ k

/-- Example 8.65 and Exercise 8.39(a): the OR tail sum is the displayed geometric quotient. -/
theorem orAverageQueryCost_eq (n : ℕ) {p : ℝ} (hp : p ≠ 0) :
    orAverageQueryCost n p = (1 - (1 - p) ^ n) / p := by
  rw [orAverageQueryCost, geom_sum_eq]
  · ring
  · intro h
    apply hp
    linarith

/-- The finite recurrence behind the sequential OR decision tree. -/
theorem orAverageQueryCost_succ (n : ℕ) (p : ℝ) :
    orAverageQueryCost (n + 1) p = 1 + (1 - p) * orAverageQueryCost n p := by
  rw [orAverageQueryCost, orAverageQueryCost, Finset.sum_range_succ]
  have hgeom := geom_sum_mul (1 - p) n
  ring_nf at hgeom ⊢
  nlinarith

/-- At an OR critical probability, where the all-false probability is `1/2`, the expected
sequential query cost is exactly `1/(2p)`. -/
theorem orAverageQueryCost_at_critical (n : ℕ) {p : ℝ} (hp : p ≠ 0)
    (hcritical : (1 - p) ^ n = (1 : ℝ) / 2) :
    orAverageQueryCost n p = 1 / (2 * p) := by
  rw [orAverageQueryCost_eq n hp, hcritical]
  field_simp
  ring

/-! ## Recursive-majority resource recurrences from Exercise 8.38 -/

/-- The product recurrence for the randomized `Maj₃` worst-case upper bound. -/
noncomputable def recursiveMajorityRandomizedCostBound (d : ℕ) : ℝ :=
  ((8 : ℝ) / 3) ^ d

/-- The product recurrence for the uniform-average `Maj₃` upper bound. -/
noncomputable def recursiveMajorityAverageCostBound (d : ℕ) : ℝ :=
  ((5 : ℝ) / 2) ^ d

@[simp] theorem recursiveMajorityRandomizedCostBound_zero :
    recursiveMajorityRandomizedCostBound 0 = 1 := by
  simp [recursiveMajorityRandomizedCostBound]

theorem recursiveMajorityRandomizedCostBound_succ (d : ℕ) :
    recursiveMajorityRandomizedCostBound (d + 1) =
      (8 / 3 : ℝ) * recursiveMajorityRandomizedCostBound d := by
  simp [recursiveMajorityRandomizedCostBound, pow_succ, mul_comm]

@[simp] theorem recursiveMajorityAverageCostBound_zero :
    recursiveMajorityAverageCostBound 0 = 1 := by
  simp [recursiveMajorityAverageCostBound]

theorem recursiveMajorityAverageCostBound_succ (d : ℕ) :
    recursiveMajorityAverageCostBound (d + 1) =
      (5 / 2 : ℝ) * recursiveMajorityAverageCostBound d := by
  simp [recursiveMajorityAverageCostBound, pow_succ, mul_comm]

end FABL
