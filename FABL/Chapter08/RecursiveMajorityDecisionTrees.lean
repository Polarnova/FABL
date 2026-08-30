/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.RecursiveNANDComposition

/-!
# Decision trees for recursive majority

Book items: Example 8.64 and Exercise 8.38.

The declarations here close the exact one-level lower bounds, construct the finite-seed
recursive randomized tree rather than merely recording its numerical recurrence, prove the
deterministic, randomized, and uniform-average recursive bounds, and give an explicit depth-two
tree strictly improving on the naive squared bound.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-! ## Exact lower bounds for three-bit majority -/

/-- An input with coordinate `i` fixed to `a` and both other coordinates equal to `s`. -/
def majorityThreeFixedOneInput (i : Fin 3) (a s : Sign) : SignCube 3 :=
  Function.update (fun _ ↦ s) i a

theorem majority_majorityThreeFixedOneInput
    (i : Fin 3) (a s : Sign) :
    majority 3 (majorityThreeFixedOneInput i a s) = s := by
  fin_cases i <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        simp [majorityThreeFixedOneInput, majority, thresholdSign,
          Fin.sum_univ_three, signValue, Function.update]

/-- An input with two distinct coordinates fixed to opposite signs and the remaining
coordinate equal to `s`. -/
def majorityThreeFixedTwoInput
    (i j : Fin 3) (a b s : Sign) : SignCube 3 :=
  Function.update (Function.update (fun _ ↦ s) i a) j b

theorem majority_majorityThreeFixedTwoInput
    (i j : Fin 3) (hij : i ≠ j) (a b s : Sign) (hab : a ≠ b) :
    majority 3 (majorityThreeFixedTwoInput i j a b s) = s := by
  fin_cases i <;> fin_cases j <;>
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
        rcases Int.units_eq_one_or s with rfl | rfl <;>
          simp_all [majorityThreeFixedTwoInput, majority, thresholdSign,
            Fin.sum_univ_three, signValue, Function.update]

/-- Every deterministic tree computing `Maj₃` has a first query, a second query after either
first answer, and a third query whenever the first two answers disagree. -/
theorem FiniteDecisionTree.exists_majorityThree_querySkeleton
    (T : FiniteAlphabetDecisionTree Sign Sign 3)
    (hT : T.Computes (majority 3)) :
    ∃ (i : Fin 3) (hi : i ∈ (Finset.univ : Finset (Fin 3)))
      (child : Sign → FiniteDecisionTree Sign Sign 3 (Finset.univ.erase i)),
      T = .query i hi child ∧
      ∀ a : Sign,
        ∃ (j : Fin 3) (hj : j ∈ Finset.univ.erase i)
          (grandchild : Sign →
            FiniteDecisionTree Sign Sign 3 ((Finset.univ.erase i).erase j)),
          child a = .query j hj grandchild ∧
          ∀ b : Sign, b ≠ a →
            ∃ (k : Fin 3) (hk : k ∈ (Finset.univ.erase i).erase j)
              (next : Sign → FiniteDecisionTree Sign Sign 3
                (((Finset.univ.erase i).erase j).erase k)),
              grandchild b = .query k hk next := by
  cases T with
  | leaf value =>
      exfalso
      have hplus := congrFun hT (fun _ ↦ (1 : Sign))
      have hminus := congrFun hT (fun _ ↦ (-1 : Sign))
      have hplus' : value = 1 := by
        calc
          value = majority 3 (fun _ ↦ (1 : Sign)) := hplus
          _ = 1 := by
            norm_num [majority, thresholdSign, signValue, Fin.sum_univ_three]
      have hminus' : value = -1 := by
        calc
          value = majority 3 (fun _ ↦ (-1 : Sign)) := hminus
          _ = -1 := by
            norm_num [majority, thresholdSign, signValue, Fin.sum_univ_three]
      exact (show (1 : Sign) ≠ -1 by decide) (hplus'.symm.trans hminus')
  | @query _ i hi child =>
      refine ⟨i, hi, child, rfl, ?_⟩
      intro a
      generalize hchild : child a = childTree
      cases childTree with
      | leaf value =>
          exfalso
          let xplus := majorityThreeFixedOneInput i a 1
          let xminus := majorityThreeFixedOneInput i a (-1)
          have hxplus : xplus i = a := by simp [xplus, majorityThreeFixedOneInput]
          have hxminus : xminus i = a := by simp [xminus, majorityThreeFixedOneInput]
          have hplus := congrFun hT xplus
          have hminus := congrFun hT xminus
          simp only [FiniteDecisionTree.eval, hxplus, hxminus, hchild] at hplus hminus
          rw [majority_majorityThreeFixedOneInput] at hplus hminus
          exact (show (1 : Sign) ≠ -1 by decide) (hplus.symm.trans hminus)
      | @query _ j hj grandchild =>
          refine ⟨j, hj, grandchild, rfl, ?_⟩
          intro b hab
          generalize hgrandchild : grandchild b = grandchildTree
          cases grandchildTree with
          | leaf value =>
              exfalso
              have hij : i ≠ j := by
                exact fun hijEq ↦ (Finset.mem_erase.mp hj).1 hijEq.symm
              let xplus := majorityThreeFixedTwoInput i j a b 1
              let xminus := majorityThreeFixedTwoInput i j a b (-1)
              have hxplusI : xplus i = a := by
                simp [xplus, majorityThreeFixedTwoInput, hij]
              have hxplusJ : xplus j = b := by
                simp [xplus, majorityThreeFixedTwoInput]
              have hxminusI : xminus i = a := by
                simp [xminus, majorityThreeFixedTwoInput, hij]
              have hxminusJ : xminus j = b := by
                simp [xminus, majorityThreeFixedTwoInput]
              have hplus := congrFun hT xplus
              have hminus := congrFun hT xminus
              simp only [FiniteDecisionTree.eval, hxplusI, hxminusI, hchild,
                hxplusJ, hxminusJ, hgrandchild] at hplus hminus
              change value = majority 3
                (majorityThreeFixedTwoInput i j a b 1) at hplus
              change value = majority 3
                (majorityThreeFixedTwoInput i j a b (-1)) at hminus
              rw [majority_majorityThreeFixedTwoInput
                i j hij a b 1 (Ne.symm hab)] at hplus
              rw [majority_majorityThreeFixedTwoInput
                i j hij a b (-1) (Ne.symm hab)] at hminus
              exact (show (1 : Sign) ≠ -1 by decide) (hplus.symm.trans hminus)
          | @query _ k hk next =>
              exact ⟨k, hk, next, rfl⟩

/-- A compact consequence of the query skeleton: after a fixed first coordinate, the second
coordinate may depend on the first answer, and a disagreement forces at least three queries. -/
theorem FiniteDecisionTree.exists_majorityThree_first_second
    (T : FiniteAlphabetDecisionTree Sign Sign 3)
    (hT : T.Computes (majority 3)) :
    ∃ (i : Fin 3) (j : Sign → Fin 3),
      (∀ a, j a ≠ i) ∧
      ∀ x : SignCube 3,
        2 + (if x i = x (j (x i)) then 0 else 1) ≤ T.queryCount x := by
  obtain ⟨i, hi, child, htree, hskeleton⟩ :=
    T.exists_majorityThree_querySkeleton hT
  choose j hj grandchild hchild hthird using hskeleton
  refine ⟨i, j, ?_, ?_⟩
  · intro a hij
    exact (Finset.mem_erase.mp (hj a)).1 hij
  · intro x
    rw [htree]
    change 2 + (if x i = x (j (x i)) then 0 else 1) ≤
      (FiniteDecisionTree.query i hi child).queryCount x
    simp only [FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace, List.length_cons]
    rw [hchild (x i)]
    simp only [FiniteDecisionTree.queryTrace, List.length_cons]
    by_cases heq : x i = x (j (x i))
    · rw [if_pos heq]
      omega
    · obtain ⟨k, hk, next, hnext⟩ :=
        hthird (x i) (x (j (x i))) (Ne.symm heq)
      rw [if_neg heq, hnext]
      simp only [FiniteDecisionTree.queryTrace, List.length_cons]
      omega

/-- Under the uniform input law, the first two coordinates from any valid query skeleton
disagree with probability exactly `1/2`. -/
theorem expect_majorityThree_skeleton_disagreement
    (i : Fin 3) (j : Sign → Fin 3) (hji : ∀ a, j a ≠ i) :
    (𝔼 x : SignCube 3,
      if x i = x (j (x i)) then (0 : ℝ) else 1) = 1 / 2 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  let g : SignCube 3 → ℝ := fun x ↦
    if x i = x (j (x i)) then 0 else 1
  have hsum : (∑ x : SignCube 3, g x) =
      ∑ values : Sign × (Sign × Sign), g (signCubeThreeEquiv.symm values) := by
    exact (signCubeThreeEquiv.symm.sum_comp g).symm
  change (∑ x : SignCube 3, g x) / _ = _
  rw [hsum]
  generalize hplus : j 1 = jplus
  generalize hminus : j (-1) = jminus
  fin_cases i <;> fin_cases jplus <;> fin_cases jminus <;>
    simp_all [g, signCubeThreeEquiv, Fintype.sum_prod_type,
      Fintype.card_pi, Fintype.card_units_int]
  all_goals norm_num

/-- Six-input hard distribution: choose the majority sign and the unique dissenting
coordinate uniformly. -/
def majorityThreeHardInput (seed : Sign × Fin 3) : SignCube 3 :=
  fun i ↦ if i = seed.2 then -seed.1 else seed.1

@[simp] theorem majority_majorityThreeHardInput (seed : Sign × Fin 3) :
    majority 3 (majorityThreeHardInput seed) = seed.1 := by
  rcases seed with ⟨s, r⟩
  fin_cases r <;>
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp [majorityThreeHardInput, majority, thresholdSign,
        Fin.sum_univ_three, signValue]

/-- On the six hard inputs, every valid first/second query skeleton sees a disagreement with
probability exactly `2/3`. -/
theorem expect_majorityThreeHardInput_skeleton_disagreement
    (i : Fin 3) (j : Sign → Fin 3) (hji : ∀ a, j a ≠ i) :
    (𝔼 seed : Sign × Fin 3,
      if majorityThreeHardInput seed i =
          majorityThreeHardInput seed (j (majorityThreeHardInput seed i))
        then (0 : ℝ) else 1) = 2 / 3 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  rw [Fintype.sum_prod_type]
  generalize hplus : j 1 = jplus
  generalize hminus : j (-1) = jminus
  fin_cases i <;> fin_cases jplus <;> fin_cases jminus <;>
    simp_all [majorityThreeHardInput, Fin.sum_univ_three,
      Fintype.card_units_int]
  all_goals norm_num

/-- Average query cost under an arbitrary finite law on complete inputs. -/
noncomputable def RandomizedDecisionTree.averageCostUnder
    {Ω α : Type*} {n : ℕ} {f : (Fin n → Ω) → α} [Fintype (Fin n → Ω)]
    (T : RandomizedDecisionTree Ω α n f) (μ : PMF (Fin n → Ω)) : ℝ :=
  pmfExpectation μ T.inputCost

/-- Deterministic average query cost under an arbitrary finite input law. -/
noncomputable def RandomizedDecisionTree.deterministicAverageCostUnder
    {Ω α : Type*} {n : ℕ} [Fintype (Fin n → Ω)]
    (μ : PMF (Fin n → Ω)) (T : FiniteAlphabetDecisionTree Ω α n) : ℝ :=
  pmfExpectation μ fun x ↦ (T.queryCount x : ℝ)

theorem RandomizedDecisionTree.averageCostUnder_eq_seedExpectation
    {Ω α : Type*} {n : ℕ} {f : (Fin n → Ω) → α}
    [Fintype (Fin n → Ω)]
    (T : RandomizedDecisionTree Ω α n f) (μ : PMF (Fin n → Ω)) :
    T.averageCostUnder μ =
      pmfExpectation T.seedLaw fun seed ↦
        deterministicAverageCostUnder μ (T.tree seed) := by
  unfold averageCostUnder inputCost deterministicAverageCostUnder pmfExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro seed _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem RandomizedDecisionTree.averageCostUnder_le_worstCaseCost
    {Ω α : Type*} {n : ℕ} {f : (Fin n → Ω) → α}
    [Fintype Ω] [Nonempty Ω]
    (T : RandomizedDecisionTree Ω α n f) (μ : PMF (Fin n → Ω)) :
    T.averageCostUnder μ ≤ T.worstCaseCost := by
  unfold averageCostUnder
  calc
    pmfExpectation μ T.inputCost ≤
        pmfExpectation μ (fun _ ↦ T.worstCaseCost) :=
      pmfExpectation_mono μ fun x ↦ T.inputCost_le_worstCaseCost x
    _ = T.worstCaseCost := pmfExpectation_const _ _

/-- The hard law is the image of the uniform majority-sign/dissent-coordinate seed. -/
noncomputable def majorityThreeHardPMF : PMF (SignCube 3) :=
  (uniformPMF (Sign × Fin 3)).map majorityThreeHardInput

theorem deterministicAverageCostUnder_majorityThreeHardPMF
    (T : FiniteAlphabetDecisionTree Sign Sign 3) :
    RandomizedDecisionTree.deterministicAverageCostUnder majorityThreeHardPMF T =
      𝔼 seed : Sign × Fin 3, (T.queryCount (majorityThreeHardInput seed) : ℝ) := by
  unfold RandomizedDecisionTree.deterministicAverageCostUnder majorityThreeHardPMF
  rw [pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
  rfl

/-- Every deterministic tree computing `Maj₃` uses at least `5/2` queries on average under
the uniform input law. -/
theorem FiniteDecisionTree.majorityThree_uniform_averageCost_ge
    (T : FiniteAlphabetDecisionTree Sign Sign 3)
    (hT : T.Computes (majority 3)) :
    (5 : ℝ) / 2 ≤
      RandomizedDecisionTree.deterministicAverageCost (uniformPMF Sign) T := by
  obtain ⟨i, j, hji, hcost⟩ := T.exists_majorityThree_first_second hT
  unfold RandomizedDecisionTree.deterministicAverageCost
  have huniform : productProbabilityPMF (uniformPMF Sign) 3 =
      uniformPMF (SignCube 3) := by
    ext x
    simp only [productProbabilityPMF_apply, uniformPMF, PMF.uniformOfFintype_apply,
      Fintype.card_pi, Fintype.card_fin, Fintype.card_units_int,
      Finset.prod_const, Finset.card_univ, Nat.cast_ofNat, Nat.cast_pow]
    exact ENNReal.inv_pow.symm
  rw [huniform, pmfExpectation_uniformPMF_eq_expect]
  calc
    (5 : ℝ) / 2 = (2 : ℝ) + 1 / 2 := by norm_num
    _ = (𝔼 _x : SignCube 3, (2 : ℝ)) +
        𝔼 x : SignCube 3, if x i = x (j (x i)) then 0 else 1 := by
      rw [Fintype.expect_const,
        expect_majorityThree_skeleton_disagreement i j hji]
    _ = 𝔼 x : SignCube 3,
        ((2 : ℝ) + if x i = x (j (x i)) then 0 else 1) := by
      exact (Finset.expect_add_distrib Finset.univ
        (fun _x : SignCube 3 ↦ (2 : ℝ))
        (fun x ↦ if x i = x (j (x i)) then 0 else 1)).symm
    _ ≤ 𝔼 x : SignCube 3, (T.queryCount x : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Finset.sum_le_sum fun x _ ↦ by exact_mod_cast hcost x

/-- Every deterministic tree computing `Maj₃` has average cost at least `8/3` under the six
hard inputs. -/
theorem FiniteDecisionTree.majorityThree_hard_averageCost_ge
    (T : FiniteAlphabetDecisionTree Sign Sign 3)
    (hT : T.Computes (majority 3)) :
    (8 : ℝ) / 3 ≤
      RandomizedDecisionTree.deterministicAverageCostUnder majorityThreeHardPMF T := by
  obtain ⟨i, j, hji, hcost⟩ := T.exists_majorityThree_first_second hT
  rw [deterministicAverageCostUnder_majorityThreeHardPMF]
  calc
    (8 : ℝ) / 3 = (2 : ℝ) + 2 / 3 := by norm_num
    _ = (𝔼 _seed : Sign × Fin 3, (2 : ℝ)) +
        𝔼 seed : Sign × Fin 3,
          if majorityThreeHardInput seed i =
              majorityThreeHardInput seed (j (majorityThreeHardInput seed i))
            then 0 else 1 := by
      rw [Fintype.expect_const,
        expect_majorityThreeHardInput_skeleton_disagreement i j hji]
    _ = 𝔼 seed : Sign × Fin 3,
        ((2 : ℝ) +
          if majorityThreeHardInput seed i =
              majorityThreeHardInput seed (j (majorityThreeHardInput seed i))
            then 0 else 1) := by
      exact (Finset.expect_add_distrib Finset.univ
        (fun _seed : Sign × Fin 3 ↦ (2 : ℝ))
        (fun seed ↦ if majorityThreeHardInput seed i =
            majorityThreeHardInput seed (j (majorityThreeHardInput seed i))
          then 0 else 1)).symm
    _ ≤ 𝔼 seed : Sign × Fin 3,
        (T.queryCount (majorityThreeHardInput seed) : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact Finset.sum_le_sum fun seed _ ↦ by
        exact_mod_cast hcost (majorityThreeHardInput seed)

/-- Every zero-error randomized tree for `Maj₃` has worst-case cost at least `8/3`. -/
theorem RandomizedDecisionTree.majorityThree_worstCaseCost_ge
    (T : RandomizedDecisionTree Sign Sign 3 (majority 3)) :
    (8 : ℝ) / 3 ≤ T.worstCaseCost := by
  have hdet : ∀ seed,
      (8 : ℝ) / 3 ≤ deterministicAverageCostUnder majorityThreeHardPMF (T.tree seed) :=
    fun seed ↦ (T.tree seed).majorityThree_hard_averageCost_ge (T.computes seed)
  calc
    (8 : ℝ) / 3 = pmfExpectation T.seedLaw (fun _ ↦ (8 : ℝ) / 3) := by
      rw [pmfExpectation_const]
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦
        deterministicAverageCostUnder majorityThreeHardPMF (T.tree seed)) :=
      pmfExpectation_mono T.seedLaw hdet
    _ = T.averageCostUnder majorityThreeHardPMF :=
      (T.averageCostUnder_eq_seedExpectation majorityThreeHardPMF).symm
    _ ≤ T.worstCaseCost := T.averageCostUnder_le_worstCaseCost majorityThreeHardPMF

/-- Example 8.64: `RDT(Maj₃) = 8/3`. -/
theorem randomizedDecisionTreeComplexity_majority_three :
    RandomizedDecisionTree.complexity (majority 3) = (8 : ℝ) / 3 := by
  apply le_antisymm randomizedDecisionTreeComplexity_majority_three_le
  rw [RandomizedDecisionTree.complexity]
  apply le_csInf
  · exact ⟨majorityThreeRandomizedTree.worstCaseCost,
      majorityThreeRandomizedTree, rfl⟩
  · intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.majorityThree_worstCaseCost_ge

/-- Every randomized tree for `Maj₃` has uniform average cost at least `5/2`. -/
theorem RandomizedDecisionTree.majorityThree_averageCost_ge
    (T : RandomizedDecisionTree Sign Sign 3 (majority 3)) :
    (5 : ℝ) / 2 ≤ T.averageCost (uniformPMF Sign) := by
  rw [T.averageCost_eq_seedExpectation]
  calc
    (5 : ℝ) / 2 = pmfExpectation T.seedLaw (fun _ ↦ (5 : ℝ) / 2) := by
      rw [pmfExpectation_const]
    _ ≤ pmfExpectation T.seedLaw (fun seed ↦
        deterministicAverageCost (uniformPMF Sign) (T.tree seed)) := by
      apply pmfExpectation_mono
      intro seed
      exact (T.tree seed).majorityThree_uniform_averageCost_ge (T.computes seed)

/-- Example 8.64: `Delta(Maj₃) = 5/2` under the uniform input law. -/
theorem averageDecisionTreeComplexity_majority_three :
    RandomizedDecisionTree.averageComplexity (uniformPMF Sign) (majority 3) =
      (5 : ℝ) / 2 := by
  apply le_antisymm averageDecisionTreeComplexity_majority_three_le
  rw [RandomizedDecisionTree.averageComplexity]
  apply le_csInf
  · exact ⟨majorityThreeDeterministicRandomizedTree.averageCost (uniformPMF Sign),
      majorityThreeDeterministicRandomizedTree, rfl⟩
  · intro cost hcost
    rcases hcost with ⟨T, rfl⟩
    exact T.majorityThree_averageCost_ge

/-! ## Full Fourier degree and deterministic evasiveness -/

/-- Recursive majority on tree-shaped ternary addresses. -/
noncomputable def addressRecursiveMajorityThree :
    (d : ℕ) → (FormulaAddress 3 d → Sign) → Sign
  | 0, x => x PUnit.unit
  | d + 1, x => majority 3 fun i ↦
      addressRecursiveMajorityThree d fun a ↦ x (i, a)

/-- Flat and address-form recursive majority agree under the canonical coordinate
equivalence. -/
theorem recursiveMajorityThree_eq_addressRecursiveMajorityThree :
    ∀ d (x : SignCube (3 ^ d)),
      recursiveMajority 3 d x = addressRecursiveMajorityThree d
        (fun a ↦ x ((finFormulaAddressEquiv 3 d).symm a)) := by
  intro d
  induction d with
  | zero =>
      intro x
      simp [recursiveMajority, addressRecursiveMajorityThree, finFormulaAddressEquiv]
  | succ d ih =>
      intro x
      rw [recursiveMajority_succ]
      simp_rw [ih]
      rfl

/-- Split a ternary family into its three coordinate blocks. -/
def splitThreeBlocksEquiv (A : Type*) :
    ((Fin 3 × A) → Sign) ≃ ((A → Sign) × ((A → Sign) × (A → Sign))) where
  toFun x := (fun a ↦ x (0, a), fun a ↦ x (1, a), fun a ↦ x (2, a))
  invFun blocks p :=
    if p.1 = 0 then blocks.1 p.2 else
      if p.1 = 1 then blocks.2.1 p.2 else blocks.2.2 p.2
  left_inv x := by
    funext p
    rcases p with ⟨i, a⟩
    fin_cases i <;> simp
  right_inv blocks := by
    rcases blocks with ⟨first, second, third⟩
    apply Prod.ext
    · funext a
      simp
    · apply Prod.ext <;> funext a <;> simp

/-- The real multilinear formula for three-bit majority. -/
theorem signValue_majority_three (x : SignCube 3) :
    signValue (majority 3 x) =
      (signValue (x 0) + signValue (x 1) + signValue (x 2) -
        signValue (x 0) * signValue (x 1) * signValue (x 2)) / 2 := by
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [majority, thresholdSign, signValue, h0, h1, h2,
          Fin.sum_univ_three] <;> norm_num

/-- Uniform expectation of a product of observables on three independent finite factors. -/
theorem expect_triple_mul_separate
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → ℝ) (g : B → ℝ) (h : C → ℝ) :
    (𝔼 p : A × (B × C), f p.1 * g p.2.1 * h p.2.2) =
      (𝔼 a, f a) * (𝔼 b, g b) * 𝔼 c, h c := by
  rw [show (fun p : A × (B × C) ↦ f p.1 * g p.2.1 * h p.2.2) =
      fun p ↦ f p.1 * (g p.2.1 * h p.2.2) by funext p; ring,
    expect_pair_mul_separate f (fun bc : B × C ↦ g bc.1 * h bc.2),
    expect_pair_mul_separate g h]
  ring

/-- Algebraic expectation step for the full coefficient of recursive majority. -/
theorem expect_majorityThreeParity_step
    {A : Type*} [Fintype A]
    (F P : A → ℝ) (hP : (𝔼 a, P a) = 0) :
    (𝔼 triple : A × (A × A),
      ((F triple.1 + F triple.2.1 + F triple.2.2 -
          F triple.1 * F triple.2.1 * F triple.2.2) / 2) *
        (P triple.1 * P triple.2.1 * P triple.2.2)) =
      -(𝔼 a, F a * P a) ^ 3 / 2 := by
  rw [show (fun triple : A × (A × A) ↦
      ((F triple.1 + F triple.2.1 + F triple.2.2 -
          F triple.1 * F triple.2.1 * F triple.2.2) / 2) *
        (P triple.1 * P triple.2.1 * P triple.2.2)) =
      (fun triple ↦
        (F triple.1 * P triple.1 / 2) * P triple.2.1 * P triple.2.2 +
        P triple.1 * (F triple.2.1 * P triple.2.1 / 2) * P triple.2.2 +
        P triple.1 * P triple.2.1 * (F triple.2.2 * P triple.2.2 / 2) -
        ((F triple.1 * P triple.1 / 2) *
          (F triple.2.1 * P triple.2.1) *
          (F triple.2.2 * P triple.2.2))) by
    funext triple
    ring]
  rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_add_distrib,
    expect_triple_mul_separate (fun a ↦ F a * P a / 2) P P,
    expect_triple_mul_separate P (fun a ↦ F a * P a / 2) P,
    expect_triple_mul_separate P P (fun a ↦ F a * P a / 2),
    expect_triple_mul_separate (fun a ↦ F a * P a / 2)
      (fun a ↦ F a * P a) (fun a ↦ F a * P a), hP]
  simp only [mul_zero, zero_mul, zero_add]
  rw [expect_div_const]
  ring

/-- Full-parity correlation of address-form recursive majority. -/
noncomputable def addressRecursiveMajorityThreeTopCoeff (d : ℕ) : ℝ :=
  topCorrelation fun x ↦ signValue (addressRecursiveMajorityThree d x)

theorem fourierCoeff_recursiveMajorityThree_univ_eq_addressTopCoeff (d : ℕ) :
    fourierCoeff (recursiveMajority 3 d).toReal Finset.univ =
      addressRecursiveMajorityThreeTopCoeff d := by
  unfold addressRecursiveMajorityThreeTopCoeff
  rw [← topCorrelation_reindex (finFormulaAddressEquiv 3 d)
    (fun x ↦ signValue (addressRecursiveMajorityThree d x))]
  unfold topCorrelation fourierCoeff
  apply Finset.expect_congr rfl
  intro x _
  simp only [BooleanFunction.toReal]
  rw [recursiveMajorityThree_eq_addressRecursiveMajorityThree]
  simp [piReindexEquiv, monomial]

@[simp] theorem addressRecursiveMajorityThreeTopCoeff_zero :
    addressRecursiveMajorityThreeTopCoeff 0 = 1 := by
  unfold addressRecursiveMajorityThreeTopCoeff topCorrelation
  calc
    (𝔼 x : PUnit → Sign,
      signValue (addressRecursiveMajorityThree 0 x) * ∏ i, signValue (x i)) =
        𝔼 value : Sign, signValue value * signValue value := by
      apply Fintype.expect_equiv (Equiv.funUnique PUnit Sign)
      intro x
      simp [addressRecursiveMajorityThree]
    _ = 1 := by
      rw [Fintype.expect_eq_sum_div_card,
        show (Finset.univ : Finset Sign) = {1, -1} by
          ext x
          simp [Int.units_eq_one_or],
        Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
        Finset.sum_singleton]
      norm_num [Fintype.card_units_int, signValue]

theorem addressRecursiveMajorityThreeTopCoeff_succ (d : ℕ) :
    addressRecursiveMajorityThreeTopCoeff (d + 1) =
      -(addressRecursiveMajorityThreeTopCoeff d) ^ 3 / 2 := by
  let F : (FormulaAddress 3 d → Sign) → ℝ := fun block ↦
    signValue (addressRecursiveMajorityThree d block)
  let P : (FormulaAddress 3 d → Sign) → ℝ := fun block ↦
    ∏ a : FormulaAddress 3 d, signValue (block a)
  have hP : (𝔼 block : FormulaAddress 3 d → Sign, P block) = 0 :=
    expect_fullParity_eq_zero
  unfold addressRecursiveMajorityThreeTopCoeff topCorrelation
  calc
    (𝔼 x : FormulaAddress 3 (d + 1) → Sign,
      signValue (addressRecursiveMajorityThree (d + 1) x) *
        ∏ i, signValue (x i)) =
        𝔼 triple : (FormulaAddress 3 d → Sign) ×
            ((FormulaAddress 3 d → Sign) × (FormulaAddress 3 d → Sign)),
          ((F triple.1 + F triple.2.1 + F triple.2.2 -
              F triple.1 * F triple.2.1 * F triple.2.2) / 2) *
            (P triple.1 * P triple.2.1 * P triple.2.2) := by
      apply Fintype.expect_equiv (splitThreeBlocksEquiv (FormulaAddress 3 d))
      intro x
      change signValue (majority 3 fun i ↦
          addressRecursiveMajorityThree d fun a ↦ x (i, a)) *
          (∏ i, signValue (x i)) = _
      rw [signValue_majority_three]
      simp only [F, P, splitThreeBlocksEquiv]
      congr 1
      rw [Fintype.prod_prod_type, Fin.prod_univ_three]
      rfl
    _ = -(𝔼 block : FormulaAddress 3 d → Sign, F block * P block) ^ 3 / 2 :=
      expect_majorityThreeParity_step F P hP
    _ = -(𝔼 x : FormulaAddress 3 d → Sign,
        signValue (addressRecursiveMajorityThree d x) *
          ∏ i, signValue (x i)) ^ 3 / 2 := rfl

theorem addressRecursiveMajorityThreeTopCoeff_ne_zero (d : ℕ) :
    addressRecursiveMajorityThreeTopCoeff d ≠ 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [addressRecursiveMajorityThreeTopCoeff_succ]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ih)) (by norm_num)

/-- Recursive majority of three has full Fourier degree. -/
theorem fourierDegree_recursiveMajority_three (d : ℕ) :
    fourierDegree (recursiveMajority 3 d).toReal = 3 ^ d := by
  apply le_antisymm (fourierDegree_le_dimension _)
  by_contra hnot
  have hlt : fourierDegree (recursiveMajority 3 d).toReal < 3 ^ d :=
    Nat.lt_of_not_ge hnot
  have hpred : fourierDegree (recursiveMajority 3 d).toReal ≤ 3 ^ d - 1 := by omega
  have hzero := (fourierDegree_le_iff (recursiveMajority 3 d).toReal (3 ^ d - 1)).1
    hpred Finset.univ (by simp)
  rw [fourierCoeff_recursiveMajorityThree_univ_eq_addressTopCoeff] at hzero
  exact addressRecursiveMajorityThreeTopCoeff_ne_zero d hzero

/-- Every deterministic tree computing depth-`d` recursive majority has full depth. -/
theorem FiniteDecisionTree.recursiveMajorityThree_depth_le
    (d : ℕ) (T : FiniteAlphabetDecisionTree Sign Sign (3 ^ d))
    (hT : T.Computes (recursiveMajority 3 d)) :
    3 ^ d ≤ T.depth := by
  have hdegree := fourierDegree_toReal_le_depth_of_decisionTree
    (recursiveMajority 3 d) T.toF₂Real
      (T.toF₂Real_computes (recursiveMajority 3 d) hT)
  rw [fourierDegree_recursiveMajority_three] at hdegree
  exact hdegree.trans T.depth_toF₂Real_le

/-- Exercise 8.38(a): recursive majority is deterministic-evasive. -/
theorem deterministicDepth_recursiveMajority_three (d : ℕ) :
    FiniteDecisionTree.deterministicDepth (recursiveMajority 3 d) = 3 ^ d := by
  apply le_antisymm
  · obtain ⟨T, _hT, hdepth⟩ :=
      FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth
        (recursiveMajority 3 d)
    rw [← hdepth]
    exact T.depth_le_dimension
  · obtain ⟨T, hT, hdepth⟩ :=
      FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth
        (recursiveMajority 3 d)
    rw [← hdepth]
    exact T.recursiveMajorityThree_depth_le d hT

/-! ## Genuine recursive randomized tree -/

/-- The `i`th ternary block inside a depth-`d+1` formula. -/
def recursiveMajorityThreeBlockEmbedding (d : ℕ) (i : Fin 3) :
    Fin (3 ^ d) ↪ Fin (3 ^ (d + 1)) where
  toFun j := Fin.cast (by rw [pow_succ, Nat.mul_comm]) (finProdFinEquiv (i, j))
  inj' a b h := by
    have hcast := Fin.cast_injective (by rw [pow_succ, Nat.mul_comm]) h
    exact congrArg Prod.snd (finProdFinEquiv.injective hcast)

def recursiveMajorityThreeBlockCoordinates (d : ℕ) (i : Fin 3) :
    Finset (Fin (3 ^ (d + 1))) :=
  Finset.univ.map (recursiveMajorityThreeBlockEmbedding d i)

theorem recursiveMajorityThreeBlockCoordinates_disjoint
    (d : ℕ) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (recursiveMajorityThreeBlockCoordinates d i)
      (recursiveMajorityThreeBlockCoordinates d j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  rcases Finset.mem_map.mp hki with ⟨a, _, ha⟩
  rcases Finset.mem_map.mp hkj with ⟨b, _, hb⟩
  have hcast : finProdFinEquiv (i, a) = finProdFinEquiv (j, b) :=
    Fin.cast_injective (by rw [pow_succ, Nat.mul_comm]) (ha.trans hb.symm)
  exact hij (congrArg Prod.fst (finProdFinEquiv.injective hcast))

theorem recursiveMajorityThreeBlockCoordinates_union (d : ℕ) :
    recursiveMajorityThreeBlockCoordinates d 0 ∪
        recursiveMajorityThreeBlockCoordinates d 1 ∪
      recursiveMajorityThreeBlockCoordinates d 2 = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro k
  let p : Fin 3 × Fin (3 ^ d) :=
    finProdFinEquiv.symm (Fin.cast (by rw [pow_succ, Nat.mul_comm]) k)
  have hp : recursiveMajorityThreeBlockEmbedding d p.1 p.2 = k := by
    unfold recursiveMajorityThreeBlockEmbedding p
    apply Fin.ext
    change (finProdFinEquiv p).1 = k.1
    rw [finProdFinEquiv.apply_symm_apply]
    rfl
  rcases p with ⟨i, j⟩
  fin_cases i
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hp⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hp⟩))
  · exact Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hp⟩)

/-- Majority of three signs in the pair-first evaluation form. -/
def majorityThreePairValue (first second third : Sign) : Sign :=
  if first = second then first else third

theorem majorityThreePairValue_eq_majority
    (first second third : Sign) :
    majorityThreePairValue first second third =
      majority 3 (fun i ↦ if i = 0 then first else if i = 1 then second else third) := by
  rcases Int.units_eq_one_or first with rfl | rfl <;>
    rcases Int.units_eq_one_or second with rfl | rfl <;>
      rcases Int.units_eq_one_or third with rfl | rfl <;>
        simp [majorityThreePairValue, majority, thresholdSign,
          Fin.sum_univ_three, signValue]

theorem majorityThreePairValue_swap_second_third
    (first second third : Sign) :
    majorityThreePairValue first third second =
      majority 3 (fun i ↦ if i = 0 then first else if i = 1 then second else third) := by
  rcases Int.units_eq_one_or first with rfl | rfl <;>
    rcases Int.units_eq_one_or second with rfl | rfl <;>
      rcases Int.units_eq_one_or third with rfl | rfl <;>
        simp [majorityThreePairValue, majority, thresholdSign,
          Fin.sum_univ_three, signValue]

theorem majorityThreePairValue_rotate
    (first second third : Sign) :
    majorityThreePairValue second third first =
      majority 3 (fun i ↦ if i = 0 then first else if i = 1 then second else third) := by
  rcases Int.units_eq_one_or first with rfl | rfl <;>
    rcases Int.units_eq_one_or second with rfl | rfl <;>
      rcases Int.units_eq_one_or third with rfl | rfl <;>
        simp [majorityThreePairValue, majority, thresholdSign,
          Fin.sum_univ_three, signValue]

theorem majorityThreePairValue_permutation
    (first second third : Fin 3)
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (value : Fin 3 → Sign) :
    majorityThreePairValue (value first) (value second) (value third) =
      majority 3 value := by
  fin_cases first <;> fin_cases second <;> fin_cases third
  all_goals try { exfalso; exact h12 rfl }
  all_goals try { exfalso; exact h13 rfl }
  all_goals try { exfalso; exact h23 rfl }
  all_goals
    rcases Int.units_eq_one_or (value 0) with h0 | h0 <;>
      rcases Int.units_eq_one_or (value 1) with h1 | h1 <;>
        rcases Int.units_eq_one_or (value 2) with h2 | h2 <;>
          simp [majorityThreePairValue, majority, thresholdSign,
            Fin.sum_univ_three, signValue, h0, h1, h2]
  all_goals norm_num

/-- After two block values are known, stop if they agree and otherwise evaluate the third. -/
def majorityThreeContinuationTree
    {n : ℕ} {C : Finset (Fin n)} (first second : Sign)
    (third : FiniteDecisionTree Sign Sign n C) :
    FiniteDecisionTree Sign Sign n C :=
  if first = second then .leaf first else third

@[simp] theorem eval_majorityThreeContinuationTree
    {n : ℕ} {C : Finset (Fin n)} (first second : Sign)
    (third : FiniteDecisionTree Sign Sign n C) (x : SignCube n) :
    (majorityThreeContinuationTree first second third).eval x =
      majorityThreePairValue first second (third.eval x) := by
  by_cases h : first = second <;>
    simp [majorityThreeContinuationTree, majorityThreePairValue, h,
      FiniteDecisionTree.eval]

theorem queryCount_majorityThreeContinuationTree
    {n : ℕ} {C : Finset (Fin n)} (first second : Sign)
    (third : FiniteDecisionTree Sign Sign n C) (x : SignCube n) :
    (majorityThreeContinuationTree first second third).queryCount x =
      if first = second then 0 else third.queryCount x := by
  by_cases h : first = second <;>
    simp [majorityThreeContinuationTree, h, FiniteDecisionTree.queryCount,
      FiniteDecisionTree.queryTrace]

/-- Evaluate three disjoint block trees in a specified order, stopping after two equal
outputs. -/
def orderedMajorityThreeTree
    {n : ℕ} {A B C : Finset (Fin n)}
    (hABC : Disjoint A (B ∪ C)) (hBC : Disjoint B C)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B)
    (third : FiniteDecisionTree Sign Sign n C) :
    FiniteDecisionTree Sign Sign n (A ∪ (B ∪ C)) :=
  first.thenOnDisjoint hABC fun firstValue ↦
    second.thenOnDisjoint hBC fun secondValue ↦
      majorityThreeContinuationTree firstValue secondValue third

@[simp] theorem eval_orderedMajorityThreeTree
    {n : ℕ} {A B C : Finset (Fin n)}
    (hABC : Disjoint A (B ∪ C)) (hBC : Disjoint B C)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B)
    (third : FiniteDecisionTree Sign Sign n C) (x : SignCube n) :
    (orderedMajorityThreeTree hABC hBC first second third).eval x =
      majorityThreePairValue (first.eval x) (second.eval x) (third.eval x) := by
  simp [orderedMajorityThreeTree]

theorem queryCount_orderedMajorityThreeTree
    {n : ℕ} {A B C : Finset (Fin n)}
    (hABC : Disjoint A (B ∪ C)) (hBC : Disjoint B C)
    (first : FiniteDecisionTree Sign Sign n A)
    (second : FiniteDecisionTree Sign Sign n B)
    (third : FiniteDecisionTree Sign Sign n C) (x : SignCube n) :
    (orderedMajorityThreeTree hABC hBC first second third).queryCount x =
      first.queryCount x + second.queryCount x +
        if first.eval x = second.eval x then 0 else third.queryCount x := by
  rw [orderedMajorityThreeTree, FiniteDecisionTree.queryCount_thenOnDisjoint,
    FiniteDecisionTree.queryCount_thenOnDisjoint,
    queryCount_majorityThreeContinuationTree]
  ring

/-- Reindex a recursive child tree into ternary block `i`. -/
def recursiveMajorityThreeTreeInBlock (d : ℕ) (i : Fin 3)
    (T : FiniteAlphabetDecisionTree Sign Sign (3 ^ d)) :
    FiniteDecisionTree Sign Sign (3 ^ (d + 1))
      (recursiveMajorityThreeBlockCoordinates d i) :=
  T.reindex (recursiveMajorityThreeBlockEmbedding d i)

@[simp] theorem eval_recursiveMajorityThreeTreeInBlock
    (d : ℕ) (i : Fin 3) (T : FiniteAlphabetDecisionTree Sign Sign (3 ^ d))
    (x : SignCube (3 ^ (d + 1))) :
    (recursiveMajorityThreeTreeInBlock d i T).eval x =
      T.eval (recursiveInputBlock x i) := by
  unfold recursiveMajorityThreeTreeInBlock recursiveMajorityThreeBlockCoordinates
  rw [FiniteDecisionTree.eval_reindex]
  rfl

theorem queryCount_recursiveMajorityThreeTreeInBlock
    (d : ℕ) (i : Fin 3) (T : FiniteAlphabetDecisionTree Sign Sign (3 ^ d))
    (x : SignCube (3 ^ (d + 1))) :
    (recursiveMajorityThreeTreeInBlock d i T).queryCount x =
      T.queryCount (recursiveInputBlock x i) := by
  unfold FiniteDecisionTree.queryCount recursiveMajorityThreeTreeInBlock
    recursiveMajorityThreeBlockCoordinates
  rw [FiniteDecisionTree.queryTrace_reindex_length]
  rfl

/-- Finite seeds for the genuine recursively composed pair-first algorithm. -/
@[reducible] def RecursiveMajorityThreeSeed : ℕ → Type
  | 0 => PUnit
  | d + 1 => Fin 3 ×
      (RecursiveMajorityThreeSeed d ×
        (RecursiveMajorityThreeSeed d × RecursiveMajorityThreeSeed d))

instance recursiveMajorityThreeSeedFintype (d : ℕ) :
    Fintype (RecursiveMajorityThreeSeed d) := by
  induction d with
  | zero =>
      change Fintype PUnit
      infer_instance
  | succ d ih =>
      change Fintype (Fin 3 ×
        (RecursiveMajorityThreeSeed d ×
          (RecursiveMajorityThreeSeed d × RecursiveMajorityThreeSeed d)))
      infer_instance

instance recursiveMajorityThreeSeedNonempty (d : ℕ) :
    Nonempty (RecursiveMajorityThreeSeed d) := by
  induction d with
  | zero =>
      change Nonempty PUnit
      infer_instance
  | succ d ih =>
      change Nonempty (Fin 3 ×
        (RecursiveMajorityThreeSeed d ×
          (RecursiveMajorityThreeSeed d × RecursiveMajorityThreeSeed d)))
      infer_instance

/-- Deterministic tree selected by a complete recursive seed. -/
noncomputable def recursiveMajorityThreeTree :
    (d : ℕ) → RecursiveMajorityThreeSeed d →
      FiniteAlphabetDecisionTree Sign Sign (3 ^ d)
  | 0, _ => recursiveNandIdentityTree
  | d + 1, seed => by
      let block0 := recursiveMajorityThreeTreeInBlock d 0
        (recursiveMajorityThreeTree d seed.2.1)
      let block1 := recursiveMajorityThreeTreeInBlock d 1
        (recursiveMajorityThreeTree d seed.2.2.1)
      let block2 := recursiveMajorityThreeTreeInBlock d 2
        (recursiveMajorityThreeTree d seed.2.2.2)
      have h01 := recursiveMajorityThreeBlockCoordinates_disjoint d
        (i := (0 : Fin 3)) (j := 1) (by decide)
      have h02 := recursiveMajorityThreeBlockCoordinates_disjoint d
        (i := (0 : Fin 3)) (j := 2) (by decide)
      have h12 := recursiveMajorityThreeBlockCoordinates_disjoint d
        (i := (1 : Fin 3)) (j := 2) (by decide)
      let tree012 := orderedMajorityThreeTree
        (Finset.disjoint_union_right.mpr ⟨h01, h02⟩) h12 block0 block1 block2
      let tree021 := orderedMajorityThreeTree
        (Finset.disjoint_union_right.mpr ⟨h02, h01⟩) h12.symm block0 block2 block1
      let tree120 := orderedMajorityThreeTree
        (Finset.disjoint_union_right.mpr ⟨h12, h01.symm⟩) h02.symm block1 block2 block0
      let tree021' : FiniteDecisionTree Sign Sign (3 ^ (d + 1))
          (recursiveMajorityThreeBlockCoordinates d 0 ∪
            (recursiveMajorityThreeBlockCoordinates d 1 ∪
              recursiveMajorityThreeBlockCoordinates d 2)) := tree021.castAvailable (by
        ext i
        simp only [Finset.mem_union]
        aesop)
      let tree120' : FiniteDecisionTree Sign Sign (3 ^ (d + 1))
          (recursiveMajorityThreeBlockCoordinates d 0 ∪
            (recursiveMajorityThreeBlockCoordinates d 1 ∪
              recursiveMajorityThreeBlockCoordinates d 2)) := tree120.castAvailable (by
        ext i
        simp only [Finset.mem_union]
        aesop)
      let selected := if seed.1 = 0 then tree012
        else if seed.1 = 1 then tree021' else tree120'
      exact selected.castAvailable (by
        rw [← Finset.union_assoc, recursiveMajorityThreeBlockCoordinates_union d])

theorem recursiveMajorityThreeTree_computes :
    ∀ d (seed : RecursiveMajorityThreeSeed d),
      (recursiveMajorityThreeTree d seed).Computes (recursiveMajority 3 d) := by
  intro d
  induction d with
  | zero =>
      intro seed
      funext x
      rfl
  | succ d ih =>
      intro seed
      change Fin 3 × (RecursiveMajorityThreeSeed d ×
        (RecursiveMajorityThreeSeed d × RecursiveMajorityThreeSeed d)) at seed
      rcases seed with ⟨order, seed0, seed1, seed2⟩
      funext x
      simp only [recursiveMajorityThreeTree, FiniteDecisionTree.eval_castAvailable]
      by_cases h0 : order = 0
      · rw [if_pos h0, eval_orderedMajorityThreeTree,
          eval_recursiveMajorityThreeTreeInBlock,
          eval_recursiveMajorityThreeTreeInBlock,
          eval_recursiveMajorityThreeTreeInBlock,
          congrFun (ih seed0), congrFun (ih seed1), congrFun (ih seed2)]
        rw [recursiveMajority_succ, majorityThreePairValue_eq_majority]
        congr 2
        funext i
        fin_cases i <;> simp
      · rw [if_neg h0]
        by_cases h1 : order = 1
        · rw [if_pos h1, FiniteDecisionTree.eval_castAvailable,
            eval_orderedMajorityThreeTree,
            eval_recursiveMajorityThreeTreeInBlock,
            eval_recursiveMajorityThreeTreeInBlock,
            eval_recursiveMajorityThreeTreeInBlock,
            congrFun (ih seed0), congrFun (ih seed2), congrFun (ih seed1)]
          rw [recursiveMajority_succ]
          exact majorityThreePairValue_swap_second_third _ _ _
        · rw [if_neg h1, FiniteDecisionTree.eval_castAvailable,
            eval_orderedMajorityThreeTree,
            eval_recursiveMajorityThreeTreeInBlock,
            eval_recursiveMajorityThreeTreeInBlock,
            eval_recursiveMajorityThreeTreeInBlock,
            congrFun (ih seed1), congrFun (ih seed2), congrFun (ih seed0)]
          rw [recursiveMajority_succ]
          exact majorityThreePairValue_rotate _ _ _

theorem queryCount_recursiveMajorityThreeTree_succ
    (d : ℕ) (order : Fin 3)
    (seed0 seed1 seed2 : RecursiveMajorityThreeSeed d)
    (x : SignCube (3 ^ (d + 1))) :
    (recursiveMajorityThreeTree (d + 1)
        (order, seed0, seed1, seed2)).queryCount x =
      if order = 0 then
        (recursiveMajorityThreeTree d seed0).queryCount (recursiveInputBlock x 0) +
        (recursiveMajorityThreeTree d seed1).queryCount (recursiveInputBlock x 1) +
          if recursiveMajority 3 d (recursiveInputBlock x 0) =
              recursiveMajority 3 d (recursiveInputBlock x 1) then 0
          else (recursiveMajorityThreeTree d seed2).queryCount (recursiveInputBlock x 2)
      else if order = 1 then
        (recursiveMajorityThreeTree d seed0).queryCount (recursiveInputBlock x 0) +
        (recursiveMajorityThreeTree d seed2).queryCount (recursiveInputBlock x 2) +
          if recursiveMajority 3 d (recursiveInputBlock x 0) =
              recursiveMajority 3 d (recursiveInputBlock x 2) then 0
          else (recursiveMajorityThreeTree d seed1).queryCount (recursiveInputBlock x 1)
      else
        (recursiveMajorityThreeTree d seed1).queryCount (recursiveInputBlock x 1) +
        (recursiveMajorityThreeTree d seed2).queryCount (recursiveInputBlock x 2) +
          if recursiveMajority 3 d (recursiveInputBlock x 1) =
              recursiveMajority 3 d (recursiveInputBlock x 2) then 0
          else (recursiveMajorityThreeTree d seed0).queryCount (recursiveInputBlock x 0) := by
  rw [recursiveMajorityThreeTree]
  by_cases h0 : order = 0
  · rw [if_pos h0, FiniteDecisionTree.queryCount_castAvailable,
      queryCount_orderedMajorityThreeTree,
      queryCount_recursiveMajorityThreeTreeInBlock,
      queryCount_recursiveMajorityThreeTreeInBlock,
      queryCount_recursiveMajorityThreeTreeInBlock,
      eval_recursiveMajorityThreeTreeInBlock,
      eval_recursiveMajorityThreeTreeInBlock,
      congrFun (recursiveMajorityThreeTree_computes d seed0),
      congrFun (recursiveMajorityThreeTree_computes d seed1)]
    simp [h0]
  · rw [if_neg h0]
    by_cases h1 : order = 1
    · rw [if_pos h1, FiniteDecisionTree.queryCount_castAvailable,
        FiniteDecisionTree.queryCount_castAvailable,
        queryCount_orderedMajorityThreeTree,
        queryCount_recursiveMajorityThreeTreeInBlock,
        queryCount_recursiveMajorityThreeTreeInBlock,
        queryCount_recursiveMajorityThreeTreeInBlock,
        eval_recursiveMajorityThreeTreeInBlock,
        eval_recursiveMajorityThreeTreeInBlock,
        congrFun (recursiveMajorityThreeTree_computes d seed0),
        congrFun (recursiveMajorityThreeTree_computes d seed2)]
      simp [h1]
    · rw [if_neg h1, FiniteDecisionTree.queryCount_castAvailable,
        FiniteDecisionTree.queryCount_castAvailable,
        queryCount_orderedMajorityThreeTree,
        queryCount_recursiveMajorityThreeTreeInBlock,
        queryCount_recursiveMajorityThreeTreeInBlock,
        queryCount_recursiveMajorityThreeTreeInBlock,
        eval_recursiveMajorityThreeTreeInBlock,
        eval_recursiveMajorityThreeTreeInBlock,
        congrFun (recursiveMajorityThreeTree_computes d seed1),
        congrFun (recursiveMajorityThreeTree_computes d seed2)]
      simp [h0, h1]

/-- Recursive product law on the finite seed type. -/
noncomputable def recursiveMajorityThreeSeedLaw :
    (d : ℕ) → PMF (RecursiveMajorityThreeSeed d)
  | 0 => PMF.pure PUnit.unit
  | d + 1 => (uniformPMF (Fin 3)).bind fun order ↦
      (recursiveMajorityThreeSeedLaw d).bind fun seed0 ↦
        (recursiveMajorityThreeSeedLaw d).bind fun seed1 ↦
          (recursiveMajorityThreeSeedLaw d).map fun seed2 ↦
            (order, seed0, seed1, seed2)

/-- The actual finite-seed recursively composed randomized tree. -/
noncomputable def recursiveMajorityThreeRandomizedTree (d : ℕ) :
    RandomizedDecisionTree Sign Sign (3 ^ d) (recursiveMajority 3 d) where
  Seed := RecursiveMajorityThreeSeed d
  seedFintype := recursiveMajorityThreeSeedFintype d
  seedNonempty := recursiveMajorityThreeSeedNonempty d
  seedLaw := recursiveMajorityThreeSeedLaw d
  tree := recursiveMajorityThreeTree d
  computes := recursiveMajorityThreeTree_computes d

/-- Exact one-step input-cost formula for the genuine recursive randomized tree. -/
theorem recursiveMajorityThreeRandomizedTree_inputCost_succ
    (d : ℕ) (x : SignCube (3 ^ (d + 1))) :
    (recursiveMajorityThreeRandomizedTree (d + 1)).inputCost x =
      (((recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 0) +
          (recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 1) +
          if recursiveMajority 3 d (recursiveInputBlock x 0) =
              recursiveMajority 3 d (recursiveInputBlock x 1) then 0
          else (recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 2)) +
        ((recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 0) +
          (recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 2) +
          if recursiveMajority 3 d (recursiveInputBlock x 0) =
              recursiveMajority 3 d (recursiveInputBlock x 2) then 0
          else (recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 1)) +
        ((recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 1) +
          (recursiveMajorityThreeRandomizedTree d).inputCost (recursiveInputBlock x 2) +
          if recursiveMajority 3 d (recursiveInputBlock x 1) =
              recursiveMajority 3 d (recursiveInputBlock x 2) then 0
          else (recursiveMajorityThreeRandomizedTree d).inputCost
            (recursiveInputBlock x 0))) / 3 := by
  have hinputCost (y : SignCube (3 ^ d)) :
      (recursiveMajorityThreeRandomizedTree d).inputCost y =
        pmfExpectation (recursiveMajorityThreeSeedLaw d)
          (fun seed ↦ ((recursiveMajorityThreeTree d seed).queryCount y : ℝ)) := by
    rfl
  simp_rw [hinputCost]
  unfold RandomizedDecisionTree.inputCost
  simp only [recursiveMajorityThreeRandomizedTree]
  change pmfExpectation (recursiveMajorityThreeSeedLaw (d + 1))
      (fun seed ↦ ((recursiveMajorityThreeTree (d + 1) seed).queryCount x : ℝ)) = _
  rw [recursiveMajorityThreeSeedLaw, pmfExpectation_bind,
    pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_three]
  simp_rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  simp only [Function.comp_def]
  simp_rw [queryCount_recursiveMajorityThreeTree_succ]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero,
    if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 1)]
  split_ifs <;>
    (try simp only [pmfExpectation_add, pmfExpectation_const])

@[simp] theorem recursiveMajorityThreeRandomizedTree_inputCost_zero
    (x : SignCube (3 ^ 0)) :
    (recursiveMajorityThreeRandomizedTree 0).inputCost x = 1 := by
  unfold RandomizedDecisionTree.inputCost recursiveMajorityThreeRandomizedTree
    recursiveMajorityThreeSeedLaw
  rw [pmfExpectation_pure]
  change (recursiveNandIdentityTree.queryCount x : ℝ) = 1
  simp [recursiveNandIdentityTree, FiniteDecisionTree.queryCount,
    FiniteDecisionTree.queryTrace]

/-- Every input of the genuine recursive tree satisfies the naive product bound. -/
theorem recursiveMajorityThreeRandomizedTree_inputCost_le (d : ℕ) :
    ∀ x : SignCube (3 ^ d),
      (recursiveMajorityThreeRandomizedTree d).inputCost x ≤
        recursiveMajorityRandomizedCostBound d := by
  induction d with
  | zero =>
      intro x
      rw [recursiveMajorityThreeRandomizedTree_inputCost_zero,
        recursiveMajorityRandomizedCostBound_zero]
  | succ d ih =>
      intro x
      rw [recursiveMajorityThreeRandomizedTree_inputCost_succ,
        recursiveMajorityRandomizedCostBound_succ]
      let C := recursiveMajorityRandomizedCostBound d
      let c0 := (recursiveMajorityThreeRandomizedTree d).inputCost
        (recursiveInputBlock x 0)
      let c1 := (recursiveMajorityThreeRandomizedTree d).inputCost
        (recursiveInputBlock x 1)
      let c2 := (recursiveMajorityThreeRandomizedTree d).inputCost
        (recursiveInputBlock x 2)
      have hc0 : c0 ≤ C := ih (recursiveInputBlock x 0)
      have hc1 : c1 ≤ C := ih (recursiveInputBlock x 1)
      have hc2 : c2 ≤ C := ih (recursiveInputBlock x 2)
      have hc0nonneg : 0 ≤ c0 :=
        (recursiveMajorityThreeRandomizedTree d).inputCost_nonneg _
      have hc1nonneg : 0 ≤ c1 :=
        (recursiveMajorityThreeRandomizedTree d).inputCost_nonneg _
      have hc2nonneg : 0 ≤ c2 :=
        (recursiveMajorityThreeRandomizedTree d).inputCost_nonneg _
      have hC : 0 ≤ C := by
        dsimp only [C, recursiveMajorityRandomizedCostBound]
        positivity
      rcases Int.units_eq_one_or
          (recursiveMajority 3 d (recursiveInputBlock x 0)) with h0 | h0 <;>
        rcases Int.units_eq_one_or
          (recursiveMajority 3 d (recursiveInputBlock x 1)) with h1 | h1 <;>
          rcases Int.units_eq_one_or
            (recursiveMajority 3 d (recursiveInputBlock x 2)) with h2 | h2 <;>
            simp [h0, h1, h2] <;> nlinarith

/-- Worst-case cost of the genuine recursive tree. -/
theorem recursiveMajorityThreeRandomizedTree_worstCaseCost_le (d : ℕ) :
    (recursiveMajorityThreeRandomizedTree d).worstCaseCost ≤
      recursiveMajorityRandomizedCostBound d := by
  rw [RandomizedDecisionTree.worstCaseCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  exact recursiveMajorityThreeRandomizedTree_inputCost_le d x

/-- Exercise 8.38(a): the actual recursive tree witnesses
`RDT(Maj₃^{tensor d}) <= (8/3)^d`. -/
theorem randomizedDecisionTreeComplexity_recursiveMajority_three_le (d : ℕ) :
    RandomizedDecisionTree.complexity (recursiveMajority 3 d) ≤
      recursiveMajorityRandomizedCostBound d := by
  rw [RandomizedDecisionTree.complexity]
  calc
    sInf {cost | ∃ T : RandomizedDecisionTree Sign Sign (3 ^ d)
        (recursiveMajority 3 d), cost = T.worstCaseCost} ≤
        (recursiveMajorityThreeRandomizedTree d).worstCaseCost := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro cost hcost
        rcases hcost with ⟨T, rfl⟩
        exact T.worstCaseCost_nonneg
      · exact ⟨recursiveMajorityThreeRandomizedTree d, rfl⟩
    _ ≤ recursiveMajorityRandomizedCostBound d :=
      recursiveMajorityThreeRandomizedTree_worstCaseCost_le d

/-! ## Uniform average cost of the recursive tree -/

/-- Reindex a flat depth-`d+1` input as three independent depth-`d` blocks. -/
noncomputable def recursiveMajorityThreeBlocksEquiv (d : ℕ) :
    SignCube (3 ^ (d + 1)) ≃ (Fin 3 → SignCube (3 ^ d)) :=
  (piReindexEquiv
      ((finCongr (by rw [pow_succ, Nat.mul_comm])).trans
        (finProdFinEquiv (m := 3) (n := 3 ^ d)).symm)).trans
    (Equiv.curry (Fin 3) (Fin (3 ^ d)) Sign)

@[simp] theorem recursiveMajorityThreeBlocksEquiv_apply
    (d : ℕ) (x : SignCube (3 ^ (d + 1))) (i : Fin 3) :
    recursiveMajorityThreeBlocksEquiv d x i = recursiveInputBlock x i := by
  rfl

/-- Recursive majority is balanced under uniform input. -/
theorem expect_recursiveMajorityThree_toReal_eq_zero (d : ℕ) :
    (𝔼 x : SignCube (3 ^ d), signValue (recursiveMajority 3 d x)) = 0 := by
  have hodd : Function.Odd fun x : SignCube (3 ^ d) ↦
      signValue (recursiveMajority 3 d x) := by
    intro x
    change signValue (recursiveMajority 3 d (-x)) =
      -signValue (recursiveMajority 3 d x)
    rw [recursiveMajority_odd (by decide : Odd 3) d x]
    rcases Int.units_eq_one_or (recursiveMajority 3 d x) with h | h <;>
      simp [h, signValue]
  rw [Fintype.expect_eq_sum_div_card, hodd.sum_eq_zero, zero_div]

/-- Two independent recursive-majority outputs disagree with probability `1/2`. -/
theorem expect_recursiveMajorityThree_disagreement (d : ℕ) :
    (𝔼 pair : SignCube (3 ^ d) × SignCube (3 ^ d),
      if recursiveMajority 3 d pair.1 = recursiveMajority 3 d pair.2
        then (0 : ℝ) else 1) = 1 / 2 := by
  let f : SignCube (3 ^ d) → ℝ := fun x ↦ signValue (recursiveMajority 3 d x)
  rw [show (fun pair : SignCube (3 ^ d) × SignCube (3 ^ d) ↦
      if recursiveMajority 3 d pair.1 = recursiveMajority 3 d pair.2
        then (0 : ℝ) else 1) =
      fun pair ↦ (1 - f pair.1 * f pair.2) / 2 by
    funext pair
    rcases Int.units_eq_one_or (recursiveMajority 3 d pair.1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (recursiveMajority 3 d pair.2) with h2 | h2 <;>
        simp [f, h1, h2, signValue]]
  rw [expect_div_const]
  change ((𝔼 pair : SignCube (3 ^ d) × SignCube (3 ^ d),
    ((1 : ℝ) - f pair.1 * f pair.2)) / 2) = 1 / 2
  rw [Finset.expect_sub_distrib, Fintype.expect_const,
    expect_pair_mul_separate f f]
  have hf : (𝔼 x, f x) = 0 := expect_recursiveMajorityThree_toReal_eq_zero d
  rw [hf]
  norm_num

/-- Uniform input average of the recursive randomized tree's input cost. -/
theorem recursiveMajorityThreeRandomizedTree_averageCost_eq_expect (d : ℕ) :
    (recursiveMajorityThreeRandomizedTree d).averageCost (uniformPMF Sign) =
      𝔼 x : SignCube (3 ^ d),
        (recursiveMajorityThreeRandomizedTree d).inputCost x := by
  unfold RandomizedDecisionTree.averageCost
  rw [productProbabilityPMF_uniformSign, pmfExpectation_uniformPMF_eq_expect]

/-- Each of the three pair-first orders has average cost `5/2` times the child average. -/
theorem expect_recursiveMajorityThree_pairCost
    (d : ℕ) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let cost := (recursiveMajorityThreeRandomizedTree d).inputCost
    let value := recursiveMajority 3 d
    (𝔼 blocks : Fin 3 → SignCube (3 ^ d),
      (cost (blocks i) + cost (blocks j) +
        if value (blocks i) = value (blocks j) then 0 else cost (blocks k))) =
      (5 / 2 : ℝ) * (𝔼 x : SignCube (3 ^ d), cost x) := by
  dsimp only
  let A := SignCube (3 ^ d)
  let cost : A → ℝ := (recursiveMajorityThreeRandomizedTree d).inputCost
  let value : A → Sign := recursiveMajority 3 d
  let e : (Fin 3 → A) ≃ A × (A × A) :=
    { toFun := fun blocks ↦ (blocks i, blocks j, blocks k)
      invFun := fun triple coordinate ↦
        if coordinate = i then triple.1 else
          if coordinate = j then triple.2.1 else triple.2.2
      left_inv := by
        intro blocks
        funext coordinate
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases coordinate <;>
          simp_all
      right_inv := by
        intro triple
        rcases triple with ⟨first, second, third⟩
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp_all }
  change (𝔼 blocks : Fin 3 → A,
      (cost (blocks i) + cost (blocks j) +
        if value (blocks i) = value (blocks j) then 0 else cost (blocks k))) =
    (5 / 2 : ℝ) * (𝔼 x : A, cost x)
  have hreindex :
      (𝔼 blocks : Fin 3 → A,
        (cost (blocks i) + cost (blocks j) +
          if value (blocks i) = value (blocks j) then 0 else cost (blocks k))) =
        𝔼 triple : A × (A × A),
          (cost triple.1 + cost triple.2.1 +
            if value triple.1 = value triple.2.1 then 0 else cost triple.2.2) := by
    apply Fintype.expect_equiv e
    intro blocks
    rfl
  rw [hreindex]
  let avg := 𝔼 x : A, cost x
  have hfirst :
      (𝔼 triple : A × (A × A), cost triple.1) = avg := by
    rw [show (fun triple : A × (A × A) ↦ cost triple.1) =
        fun triple ↦ cost triple.1 * (1 : ℝ) * 1 by funext triple; ring,
      expect_triple_mul_separate cost (fun _ : A ↦ 1) (fun _ : A ↦ 1)]
    dsimp only [avg]
    simp
  have hsecond :
      (𝔼 triple : A × (A × A), cost triple.2.1) = avg := by
    rw [show (fun triple : A × (A × A) ↦ cost triple.2.1) =
        fun triple ↦ (1 : ℝ) * cost triple.2.1 * 1 by funext triple; ring,
      expect_triple_mul_separate (fun _ : A ↦ 1) cost (fun _ : A ↦ 1)]
    dsimp only [avg]
    simp
  have hthirdTerm :
      (𝔼 triple : A × (A × A),
        if value triple.1 = value triple.2.1 then 0 else cost triple.2.2) =
        (1 / 2 : ℝ) * avg := by
    calc
      (𝔼 triple : A × (A × A),
        if value triple.1 = value triple.2.1 then 0 else cost triple.2.2) =
          𝔼 pairCost : (A × A) × A,
            (if value pairCost.1.1 = value pairCost.1.2 then (0 : ℝ) else 1) *
              cost pairCost.2 := by
        symm
        apply Fintype.expect_equiv (Equiv.prodAssoc A A A)
        intro pairCost
        change
          ((if value pairCost.1.1 = value pairCost.1.2 then (0 : ℝ) else 1) *
              cost pairCost.2) =
            if value pairCost.1.1 = value pairCost.1.2 then 0 else cost pairCost.2
        split_ifs <;> ring
      _ = (𝔼 pair : A × A,
          if value pair.1 = value pair.2 then (0 : ℝ) else 1) *
            (𝔼 x : A, cost x) :=
        expect_pair_mul_separate
          (fun pair : A × A ↦ if value pair.1 = value pair.2 then 0 else 1) cost
      _ = (1 / 2 : ℝ) * avg := by
        rw [expect_recursiveMajorityThree_disagreement d]
  calc
    (𝔼 triple : A × (A × A),
      (cost triple.1 + cost triple.2.1 +
        if value triple.1 = value triple.2.1 then 0 else cost triple.2.2)) =
        (𝔼 triple : A × (A × A), (cost triple.1 + cost triple.2.1)) +
          𝔼 triple : A × (A × A),
            if value triple.1 = value triple.2.1 then 0 else cost triple.2.2 :=
      Finset.expect_add_distrib _ _ _
    _ = ((𝔼 triple : A × (A × A), cost triple.1) +
          𝔼 triple : A × (A × A), cost triple.2.1) +
        𝔼 triple : A × (A × A),
          if value triple.1 = value triple.2.1 then 0 else cost triple.2.2 := by
      rw [Finset.expect_add_distrib]
    _ = (5 / 2 : ℝ) * (𝔼 x : A, cost x) := by
      rw [hfirst, hsecond, hthirdTerm]
      dsimp only [avg]
      ring

/-- Exact multiplicative uniform-average recurrence of the actual recursive tree. -/
theorem recursiveMajorityThreeRandomizedTree_averageCost_succ (d : ℕ) :
    (recursiveMajorityThreeRandomizedTree (d + 1)).averageCost (uniformPMF Sign) =
      (5 / 2 : ℝ) *
        (recursiveMajorityThreeRandomizedTree d).averageCost (uniformPMF Sign) := by
  rw [recursiveMajorityThreeRandomizedTree_averageCost_eq_expect,
    recursiveMajorityThreeRandomizedTree_averageCost_eq_expect]
  let cost := (recursiveMajorityThreeRandomizedTree d).inputCost
  let value := recursiveMajority 3 d
  calc
    (𝔼 x : SignCube (3 ^ (d + 1)),
      (recursiveMajorityThreeRandomizedTree (d + 1)).inputCost x) =
        𝔼 blocks : Fin 3 → SignCube (3 ^ d),
          (((cost (blocks 0) + cost (blocks 1) +
              if value (blocks 0) = value (blocks 1) then 0 else cost (blocks 2)) +
            (cost (blocks 0) + cost (blocks 2) +
              if value (blocks 0) = value (blocks 2) then 0 else cost (blocks 1)) +
            (cost (blocks 1) + cost (blocks 2) +
              if value (blocks 1) = value (blocks 2) then 0 else cost (blocks 0))) / 3) := by
      apply Fintype.expect_equiv (recursiveMajorityThreeBlocksEquiv d)
      intro x
      rw [recursiveMajorityThreeRandomizedTree_inputCost_succ]
      simp only [cost, value, recursiveMajorityThreeBlocksEquiv_apply]
    _ = ((𝔼 blocks : Fin 3 → SignCube (3 ^ d),
          (cost (blocks 0) + cost (blocks 1) +
            if value (blocks 0) = value (blocks 1) then 0 else cost (blocks 2))) +
        (𝔼 blocks : Fin 3 → SignCube (3 ^ d),
          (cost (blocks 0) + cost (blocks 2) +
            if value (blocks 0) = value (blocks 2) then 0 else cost (blocks 1))) +
        (𝔼 blocks : Fin 3 → SignCube (3 ^ d),
          (cost (blocks 1) + cost (blocks 2) +
            if value (blocks 1) = value (blocks 2) then 0 else cost (blocks 0)))) / 3 := by
      rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
      exact expect_div_const _ 3
    _ = (((5 / 2 : ℝ) * (𝔼 x : SignCube (3 ^ d), cost x)) +
          ((5 / 2 : ℝ) * (𝔼 x : SignCube (3 ^ d), cost x)) +
        ((5 / 2 : ℝ) * (𝔼 x : SignCube (3 ^ d), cost x))) / 3 := by
      rw [expect_recursiveMajorityThree_pairCost d 0 1 2 (by decide) (by decide) (by decide),
        expect_recursiveMajorityThree_pairCost d 0 2 1 (by decide) (by decide) (by decide),
        expect_recursiveMajorityThree_pairCost d 1 2 0 (by decide) (by decide) (by decide)]
    _ = (5 / 2 : ℝ) * (𝔼 x : SignCube (3 ^ d), cost x) := by ring

@[simp] theorem recursiveMajorityThreeRandomizedTree_averageCost_zero :
    (recursiveMajorityThreeRandomizedTree 0).averageCost (uniformPMF Sign) = 1 := by
  rw [recursiveMajorityThreeRandomizedTree_averageCost_eq_expect]
  simp_rw [recursiveMajorityThreeRandomizedTree_inputCost_zero]
  exact Fintype.expect_const 1

/-- Uniform average cost of the actual recursive tree is exactly `(5/2)^d`. -/
theorem recursiveMajorityThreeRandomizedTree_averageCost (d : ℕ) :
    (recursiveMajorityThreeRandomizedTree d).averageCost (uniformPMF Sign) =
      recursiveMajorityAverageCostBound d := by
  induction d with
  | zero =>
      rw [recursiveMajorityThreeRandomizedTree_averageCost_zero,
        recursiveMajorityAverageCostBound_zero]
  | succ d ih =>
      rw [recursiveMajorityThreeRandomizedTree_averageCost_succ,
        ih, recursiveMajorityAverageCostBound_succ]

/-- Exercise 8.38(a): the actual recursive tree witnesses
`Delta(Maj₃^{tensor d}) <= (5/2)^d`. -/
theorem averageDecisionTreeComplexity_recursiveMajority_three_le (d : ℕ) :
    RandomizedDecisionTree.averageComplexity (uniformPMF Sign)
      (recursiveMajority 3 d) ≤ recursiveMajorityAverageCostBound d := by
  rw [RandomizedDecisionTree.averageComplexity]
  calc
    sInf {cost | ∃ T : RandomizedDecisionTree Sign Sign (3 ^ d)
        (recursiveMajority 3 d), cost = T.averageCost (uniformPMF Sign)} ≤
        (recursiveMajorityThreeRandomizedTree d).averageCost (uniformPMF Sign) := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro cost hcost
        rcases hcost with ⟨T, rfl⟩
        exact T.averageCost_nonneg (uniformPMF Sign)
      · exact ⟨recursiveMajorityThreeRandomizedTree d, rfl⟩
    _ = recursiveMajorityAverageCostBound d :=
      recursiveMajorityThreeRandomizedTree_averageCost d

/-! ## Exercise 8.38(b): an interleaved depth-two tree -/

/-- Cyclic query order `seed, seed+1, seed+2` on three coordinates. -/
def majorityThreeCyclicFirst (seed : Fin 3) : Fin 3 := seed

def majorityThreeCyclicSecond (seed : Fin 3) : Fin 3 :=
  if seed = 0 then 1 else if seed = 1 then 2 else 0

def majorityThreeCyclicThird (seed : Fin 3) : Fin 3 :=
  if seed = 0 then 2 else if seed = 1 then 0 else 1

theorem majorityThreeCyclicSecond_ne_first (seed : Fin 3) :
    majorityThreeCyclicSecond seed ≠ majorityThreeCyclicFirst seed := by
  fin_cases seed <;> decide

theorem majorityThreeCyclicThird_ne_first (seed : Fin 3) :
    majorityThreeCyclicThird seed ≠ majorityThreeCyclicFirst seed := by
  fin_cases seed <;> decide

theorem majorityThreeCyclicThird_ne_second (seed : Fin 3) :
    majorityThreeCyclicThird seed ≠ majorityThreeCyclicSecond seed := by
  fin_cases seed <;> decide

/-- Pair-first `Maj₃` tree in a cyclic order. -/
def majorityThreeCyclicTree (seed : Fin 3) :
    FiniteAlphabetDecisionTree Sign Sign 3 :=
  majorityThreePairTree (majorityThreeCyclicFirst seed)
    (majorityThreeCyclicSecond seed) (majorityThreeCyclicThird seed)
    (majorityThreeCyclicSecond_ne_first seed)
    (majorityThreeCyclicThird_ne_first seed)
    (majorityThreeCyclicThird_ne_second seed)

@[simp] theorem eval_majorityThreeCyclicTree
    (seed : Fin 3) (x : SignCube 3) :
    (majorityThreeCyclicTree seed).eval x =
      majorityThreePairValue
        (x (majorityThreeCyclicFirst seed))
        (x (majorityThreeCyclicSecond seed))
        (x (majorityThreeCyclicThird seed)) := by
  fin_cases seed <;>
    simp [majorityThreeCyclicTree, majorityThreeCyclicFirst,
      majorityThreeCyclicSecond, majorityThreeCyclicThird,
      majorityThreePairTree, majorityThreePairValue,
      FiniteDecisionTree.eval]
  all_goals split_ifs <;> simp_all [FiniteDecisionTree.eval]

theorem majorityThreeCyclicTree_computes (seed : Fin 3) :
    (majorityThreeCyclicTree seed).Computes (majority 3) := by
  rw [FiniteDecisionTree.computes_iff]
  intro x
  rw [eval_majorityThreeCyclicTree]
  exact majorityThreePairValue_permutation
    (majorityThreeCyclicFirst seed) (majorityThreeCyclicSecond seed)
    (majorityThreeCyclicThird seed)
    (majorityThreeCyclicSecond_ne_first seed).symm
    (majorityThreeCyclicThird_ne_first seed).symm
    (majorityThreeCyclicThird_ne_second seed).symm x

/-- Finish a `Maj₃` gate after the first cyclicly selected child is already known. -/
def majorityThreeCyclicCompletionTree (seed : Fin 3) (known : Sign) :
    FiniteDecisionTree Sign Sign 3
      (Finset.univ.erase (majorityThreeCyclicFirst seed)) :=
  .query (majorityThreeCyclicSecond seed) (by
      fin_cases seed <;> simp [majorityThreeCyclicFirst, majorityThreeCyclicSecond])
    fun second ↦
      if known = second then .leaf known
      else .query (majorityThreeCyclicThird seed) (by
        fin_cases seed <;>
          simp [majorityThreeCyclicFirst, majorityThreeCyclicSecond,
            majorityThreeCyclicThird]) fun third ↦ .leaf third

@[simp] theorem eval_majorityThreeCyclicCompletionTree
    (seed : Fin 3) (known : Sign) (x : SignCube 3) :
    (majorityThreeCyclicCompletionTree seed known).eval x =
      majorityThreePairValue known
        (x (majorityThreeCyclicSecond seed))
        (x (majorityThreeCyclicThird seed)) := by
  by_cases h : known = x (majorityThreeCyclicSecond seed) <;>
    simp [majorityThreeCyclicCompletionTree, FiniteDecisionTree.eval,
      majorityThreePairValue, h]

/-- Complete two partially evaluated disjoint blocks after their known values disagree. -/
def depthTwoFinishDifferent
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ x₂ : Sign) : FiniteDecisionTree Sign Sign n (R₁ ∪ (R₂ ∪ B₃)) := by
  let h₁₂ : Disjoint R₁ R₂ := h₁.mono_right Finset.subset_union_left
  let h₁₃ : Disjoint R₁ B₃ := h₁.mono_right Finset.subset_union_right
  have h₃₁₂ : Disjoint B₃ (R₁ ∪ R₂) :=
    Finset.disjoint_union_right.mpr ⟨h₁₃.symm, h₂₃.symm⟩
  let afterThird : Sign → FiniteDecisionTree Sign Sign n (R₁ ∪ R₂) := fun y₃ ↦
    if y₃ = x₁ then
      (C₁ x₁).thenOnDisjoint h₁₂ fun y₁ ↦
        if y₁ = y₃ then .leaf y₃
        else (C₂ x₂).mapOutput fun y₂ ↦ majorityThreePairValue y₁ y₂ y₃
    else
      ((C₂ x₂).thenOnDisjoint h₁₂.symm fun y₂ ↦
        if y₂ = y₃ then .leaf y₃
        else (C₁ x₁).mapOutput fun y₁ ↦ majorityThreePairValue y₁ y₂ y₃).castAvailable
          (Finset.union_comm _ _)
  exact (E₃.thenOnDisjoint h₃₁₂ afterThird).castAvailable (by
    ext i
    simp only [Finset.mem_union]
    aesop)

/-- Complete two partially evaluated disjoint blocks after their known values agree. -/
def depthTwoFinishEqual
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ : Sign) : FiniteDecisionTree Sign Sign n (R₁ ∪ (R₂ ∪ B₃)) := by
  let h₁₂ : Disjoint R₁ R₂ := h₁.mono_right Finset.subset_union_left
  let h₁₃ : Disjoint R₁ B₃ := h₁.mono_right Finset.subset_union_right
  let afterFirst : Sign → FiniteDecisionTree Sign Sign n (R₂ ∪ B₃) := fun y₁ ↦
    if y₁ = x₁ then
      (C₂ x₁).thenOnDisjoint h₂₃ fun y₂ ↦
        if y₂ = y₁ then .leaf y₁
        else E₃.mapOutput fun y₃ ↦ majorityThreePairValue y₁ y₂ y₃
    else
      (E₃.thenOnDisjoint h₂₃.symm fun y₃ ↦
        if y₃ = y₁ then .leaf y₁
        else (C₂ x₁).mapOutput fun y₂ ↦ majorityThreePairValue y₁ y₂ y₃).castAvailable
          (Finset.union_comm _ _)
  exact (C₁ x₁).thenOnDisjoint h₁ afterFirst

@[simp] theorem eval_depthTwoFinishDifferent
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ x₂ : Sign) (hne : x₁ ≠ x₂) (x : SignCube n) :
    (depthTwoFinishDifferent h₁ h₂₃ C₁ C₂ E₃ x₁ x₂).eval x =
      majorityThreePairValue ((C₁ x₁).eval x) ((C₂ x₂).eval x) (E₃.eval x) := by
  rcases Int.units_eq_one_or x₁ with hx1 | hx1 <;>
    rcases Int.units_eq_one_or x₂ with hx2 | hx2 <;>
      rcases Int.units_eq_one_or ((C₁ x₁).eval x) with hy1 | hy1 <;>
        rcases Int.units_eq_one_or ((C₂ x₂).eval x) with hy2 | hy2 <;>
          rcases Int.units_eq_one_or (E₃.eval x) with hy3 | hy3 <;>
            simp_all [depthTwoFinishDifferent, FiniteDecisionTree.eval_castAvailable,
              FiniteDecisionTree.eval_thenOnDisjoint, FiniteDecisionTree.eval_mapOutput,
              FiniteDecisionTree.eval, majorityThreePairValue]

@[simp] theorem eval_depthTwoFinishEqual
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ : Sign) (x : SignCube n) :
    (depthTwoFinishEqual h₁ h₂₃ C₁ C₂ E₃ x₁).eval x =
      majorityThreePairValue ((C₁ x₁).eval x) ((C₂ x₁).eval x) (E₃.eval x) := by
  rcases Int.units_eq_one_or x₁ with hx1 | hx1 <;>
    rcases Int.units_eq_one_or ((C₁ x₁).eval x) with hy1 | hy1 <;>
      rcases Int.units_eq_one_or ((C₂ x₁).eval x) with hy2 | hy2 <;>
        rcases Int.units_eq_one_or (E₃.eval x) with hy3 | hy3 <;>
          simp_all [depthTwoFinishEqual, FiniteDecisionTree.eval_castAvailable,
            FiniteDecisionTree.eval_thenOnDisjoint, FiniteDecisionTree.eval_mapOutput,
            FiniteDecisionTree.eval, majorityThreePairValue]

theorem FiniteDecisionTree.queryCount_mapOutput
    {Ω α β : Type*} {n : ℕ} {A : Finset (Fin n)}
    (g : α → β) (T : FiniteDecisionTree Ω α n A) (x : Fin n → Ω) :
    (T.mapOutput g).queryCount x = T.queryCount x := by
  unfold FiniteDecisionTree.queryCount
  rw [FiniteDecisionTree.queryTrace_mapOutput]

theorem queryCount_depthTwoFinishDifferent
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ x₂ : Sign) (x : SignCube n) :
    (depthTwoFinishDifferent h₁ h₂₃ C₁ C₂ E₃ x₁ x₂).queryCount x =
      E₃.queryCount x +
        if E₃.eval x = x₁ then
          (C₁ x₁).queryCount x +
            if (C₁ x₁).eval x = E₃.eval x then 0 else (C₂ x₂).queryCount x
        else
          (C₂ x₂).queryCount x +
            if (C₂ x₂).eval x = E₃.eval x then 0 else (C₁ x₁).queryCount x := by
  unfold depthTwoFinishDifferent
  rw [FiniteDecisionTree.queryCount_castAvailable,
    FiniteDecisionTree.queryCount_thenOnDisjoint]
  by_cases h3 : E₃.eval x = x₁
  · rw [if_pos h3, FiniteDecisionTree.queryCount_thenOnDisjoint]
    by_cases h1 : (C₁ x₁).eval x = E₃.eval x
    · simp [h3, h1, FiniteDecisionTree.queryCount,
        FiniteDecisionTree.queryTrace]
    · have h1' : ¬(C₁ x₁).eval x = x₁ := by
        intro heq
        exact h1 (heq.trans h3.symm)
      simp [h3, h1', FiniteDecisionTree.queryCount_mapOutput]
  · rw [if_neg h3, FiniteDecisionTree.queryCount_castAvailable,
      FiniteDecisionTree.queryCount_thenOnDisjoint]
    by_cases h2 : (C₂ x₂).eval x = E₃.eval x
    · simp [h3, h2, FiniteDecisionTree.queryCount,
        FiniteDecisionTree.queryTrace]
    · simp [h3, h2, FiniteDecisionTree.queryCount_mapOutput]

theorem queryCount_depthTwoFinishEqual
    {n : ℕ} {R₁ R₂ B₃ : Finset (Fin n)}
    (h₁ : Disjoint R₁ (R₂ ∪ B₃)) (h₂₃ : Disjoint R₂ B₃)
    (C₁ : Sign → FiniteDecisionTree Sign Sign n R₁)
    (C₂ : Sign → FiniteDecisionTree Sign Sign n R₂)
    (E₃ : FiniteDecisionTree Sign Sign n B₃)
    (x₁ : Sign) (x : SignCube n) :
    (depthTwoFinishEqual h₁ h₂₃ C₁ C₂ E₃ x₁).queryCount x =
      (C₁ x₁).queryCount x +
        if (C₁ x₁).eval x = x₁ then
          (C₂ x₁).queryCount x +
            if (C₂ x₁).eval x = (C₁ x₁).eval x then 0 else E₃.queryCount x
        else
          E₃.queryCount x +
            if E₃.eval x = (C₁ x₁).eval x then 0 else (C₂ x₁).queryCount x := by
  unfold depthTwoFinishEqual
  rw [FiniteDecisionTree.queryCount_thenOnDisjoint]
  by_cases h1 : (C₁ x₁).eval x = x₁
  · rw [if_pos h1, FiniteDecisionTree.queryCount_thenOnDisjoint]
    by_cases h2 : (C₂ x₁).eval x = (C₁ x₁).eval x
    · simp [h1, h2, FiniteDecisionTree.queryCount,
        FiniteDecisionTree.queryTrace]
    · have h2' : ¬(C₂ x₁).eval x = x₁ := by
        intro heq
        exact h2 (heq.trans h1.symm)
      simp [h1, h2', FiniteDecisionTree.queryCount_mapOutput]
  · rw [if_neg h1, FiniteDecisionTree.queryCount_castAvailable,
      FiniteDecisionTree.queryCount_thenOnDisjoint]
    by_cases h3 : E₃.eval x = (C₁ x₁).eval x
    · simp [h1, h3, FiniteDecisionTree.queryCount,
        FiniteDecisionTree.queryTrace]
    · simp [h1, h3, FiniteDecisionTree.queryCount_mapOutput]

/-- The initially queried leaf in a depth-two block. -/
def depthTwoInitialCoordinate (block seed : Fin 3) : Fin 9 :=
  recursiveMajorityThreeBlockEmbedding 1 block (majorityThreeCyclicFirst seed)

def depthTwoInitialCoordinates (block seed : Fin 3) : Finset (Fin 9) :=
  {depthTwoInitialCoordinate block seed}

/-- The two unqueried leaves in the same block. -/
def depthTwoRemainingCoordinates (block seed : Fin 3) : Finset (Fin 9) :=
  (Finset.univ.erase (majorityThreeCyclicFirst seed)).map
    (recursiveMajorityThreeBlockEmbedding 1 block)

theorem depthTwoInitial_union_remaining (block seed : Fin 3) :
    depthTwoInitialCoordinates block seed ∪ depthTwoRemainingCoordinates block seed =
      recursiveMajorityThreeBlockCoordinates 1 block := by
  unfold depthTwoInitialCoordinates depthTwoInitialCoordinate
    depthTwoRemainingCoordinates recursiveMajorityThreeBlockCoordinates
  rw [← Finset.map_singleton, ← Finset.map_union]
  congr 1
  ext leaf
  simp

theorem depthTwoInitial_remaining_disjoint (block seed : Fin 3) :
    Disjoint (depthTwoInitialCoordinates block seed)
      (depthTwoRemainingCoordinates block seed) := by
  rw [Finset.disjoint_left]
  intro coordinate hq hr
  simp only [depthTwoInitialCoordinates, Finset.mem_singleton] at hq
  subst coordinate
  rcases Finset.mem_map.mp hr with ⟨leaf, hleaf, heq⟩
  have hinj := (recursiveMajorityThreeBlockEmbedding 1 block).injective heq
  exact (Finset.mem_erase.mp hleaf).1 hinj

theorem depthTwoInitial_subset_block (block seed : Fin 3) :
    depthTwoInitialCoordinates block seed ⊆
      recursiveMajorityThreeBlockCoordinates 1 block := by
  rw [← depthTwoInitial_union_remaining block seed]
  exact Finset.subset_union_left

theorem depthTwoRemaining_subset_block (block seed : Fin 3) :
    depthTwoRemainingCoordinates block seed ⊆
      recursiveMajorityThreeBlockCoordinates 1 block := by
  rw [← depthTwoInitial_union_remaining block seed]
  exact Finset.subset_union_right

/-- Query the cyclicly selected initial leaf of a block. -/
def depthTwoInitialTree (block seed : Fin 3) :
    FiniteDecisionTree Sign Sign 9 (depthTwoInitialCoordinates block seed) :=
  .query (depthTwoInitialCoordinate block seed) (by simp [depthTwoInitialCoordinates])
    fun value ↦ .leaf value

/-- Complete a block after its initial leaf has already been queried. -/
def depthTwoCompletionTree (block seed : Fin 3) (known : Sign) :
    FiniteDecisionTree Sign Sign 9 (depthTwoRemainingCoordinates block seed) :=
  (majorityThreeCyclicCompletionTree seed known).reindex
    (recursiveMajorityThreeBlockEmbedding 1 block)

/-- Evaluate a fresh block by its cyclic pair-first tree. -/
def depthTwoEvaluationTree (block seed : Fin 3) :
    FiniteDecisionTree Sign Sign 9 (recursiveMajorityThreeBlockCoordinates 1 block) :=
  (majorityThreeCyclicTree seed).reindex
    (recursiveMajorityThreeBlockEmbedding 1 block)

@[simp] theorem eval_depthTwoInitialTree
    (block seed : Fin 3) (x : SignCube 9) :
    (depthTwoInitialTree block seed).eval x = x (depthTwoInitialCoordinate block seed) := by
  rfl

@[simp] theorem eval_depthTwoCompletionTree
    (block seed : Fin 3) (known : Sign) (x : SignCube 9) :
    (depthTwoCompletionTree block seed known).eval x =
      majorityThreePairValue known
        ((recursiveInputBlock (n := 3) (d := 1) x block)
          (majorityThreeCyclicSecond seed))
        ((recursiveInputBlock (n := 3) (d := 1) x block)
          (majorityThreeCyclicThird seed)) := by
  unfold depthTwoCompletionTree depthTwoRemainingCoordinates
  rw [FiniteDecisionTree.eval_reindex,
    eval_majorityThreeCyclicCompletionTree]
  rfl

@[simp] theorem eval_depthTwoEvaluationTree
    (block seed : Fin 3) (x : SignCube 9) :
    (depthTwoEvaluationTree block seed).eval x =
      majority 3 (recursiveInputBlock (n := 3) (d := 1) x block) := by
  unfold depthTwoEvaluationTree recursiveMajorityThreeBlockCoordinates
  rw [FiniteDecisionTree.eval_reindex,
    congrFun (majorityThreeCyclicTree_computes seed)]
  rfl

theorem eval_depthTwoCompletionTree_known_initial
    (block seed : Fin 3) (x : SignCube 9) :
    (depthTwoCompletionTree block seed
      (x (depthTwoInitialCoordinate block seed))).eval x =
      majority 3 (recursiveInputBlock (n := 3) (d := 1) x block) := by
  rw [eval_depthTwoCompletionTree]
  have hcyclic := congrFun (majorityThreeCyclicTree_computes seed)
    (recursiveInputBlock (n := 3) (d := 1) x block)
  change majorityThreePairValue
      ((recursiveInputBlock (n := 3) (d := 1) x block)
        (majorityThreeCyclicFirst seed))
      ((recursiveInputBlock (n := 3) (d := 1) x block)
        (majorityThreeCyclicSecond seed))
      ((recursiveInputBlock (n := 3) (d := 1) x block)
        (majorityThreeCyclicThird seed)) = _
  calc
    majorityThreePairValue
        ((recursiveInputBlock (n := 3) (d := 1) x block)
          (majorityThreeCyclicFirst seed))
        ((recursiveInputBlock (n := 3) (d := 1) x block)
          (majorityThreeCyclicSecond seed))
        ((recursiveInputBlock (n := 3) (d := 1) x block)
          (majorityThreeCyclicThird seed)) =
        (majorityThreeCyclicTree seed).eval
          (recursiveInputBlock (n := 3) (d := 1) x block) := by
      rw [eval_majorityThreeCyclicTree]
    _ = majority 3 (recursiveInputBlock (n := 3) (d := 1) x block) := hcyclic

theorem recursiveMajorityThree_one_block
    (x : SignCube 9) (block : Fin 3) :
    recursiveMajority 3 1 (recursiveInputBlock (n := 3) (d := 1) x block) =
      majority 3 (recursiveInputBlock (n := 3) (d := 1) x block) := by
  simpa using recursiveMajority_one 3
    (recursiveInputBlock (n := 3) (d := 1) x block)

theorem recursiveMajorityThreeBlockCoordinates_union_ordered
    (first second third : Fin 3)
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third) :
    recursiveMajorityThreeBlockCoordinates 1 first ∪
        recursiveMajorityThreeBlockCoordinates 1 second ∪
      recursiveMajorityThreeBlockCoordinates 1 third = Finset.univ := by
  fin_cases first <;> fin_cases second <;> fin_cases third <;>
    simp_all only <;>
    rw [← recursiveMajorityThreeBlockCoordinates_union 1] <;>
    ext i <;> simp only [Finset.mem_union] <;> aesop

/-- One deterministic seed of the height-two interleaved algorithm. -/
def depthTwoInterleavedTreeOrdered
    (first second third : Fin 3)
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (seedFirst seedSecond seedThird : Fin 3) :
    FiniteAlphabetDecisionTree Sign Sign 9 := by
  let Q₁ := depthTwoInitialCoordinates first seedFirst
  let R₁ := depthTwoRemainingCoordinates first seedFirst
  let Q₂ := depthTwoInitialCoordinates second seedSecond
  let R₂ := depthTwoRemainingCoordinates second seedSecond
  let B₃ := recursiveMajorityThreeBlockCoordinates 1 third
  let I₁ := depthTwoInitialTree first seedFirst
  let I₂ := depthTwoInitialTree second seedSecond
  let C₁ := depthTwoCompletionTree first seedFirst
  let C₂ := depthTwoCompletionTree second seedSecond
  let E₃ := depthTwoEvaluationTree third seedThird
  have hBlock12 := recursiveMajorityThreeBlockCoordinates_disjoint 1 h12
  have hBlock13 := recursiveMajorityThreeBlockCoordinates_disjoint 1 h13
  have hBlock23 := recursiveMajorityThreeBlockCoordinates_disjoint 1 h23
  have hR₁ : Disjoint R₁ (R₂ ∪ B₃) :=
    Finset.disjoint_union_right.mpr
      ⟨hBlock12.mono (depthTwoRemaining_subset_block _ _) (depthTwoRemaining_subset_block _ _),
       hBlock13.mono (depthTwoRemaining_subset_block _ _) (by rfl)⟩
  have hR₂B₃ : Disjoint R₂ B₃ :=
    hBlock23.mono (depthTwoRemaining_subset_block _ _) (by rfl)
  let rest : Sign → Sign → FiniteDecisionTree Sign Sign 9 (R₁ ∪ (R₂ ∪ B₃)) :=
    fun x₁ x₂ ↦ if x₁ = x₂ then
      depthTwoFinishEqual hR₁ hR₂B₃ C₁ C₂ E₃ x₁
    else depthTwoFinishDifferent hR₁ hR₂B₃ C₁ C₂ E₃ x₁ x₂
  have hQ₂Rest : Disjoint Q₂ (R₁ ∪ (R₂ ∪ B₃)) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨hBlock12.symm.mono (depthTwoInitial_subset_block _ _)
        (depthTwoRemaining_subset_block _ _),
      depthTwoInitial_remaining_disjoint second seedSecond,
      hBlock23.mono (depthTwoInitial_subset_block _ _) (by rfl)⟩
  let afterFirst : Sign → FiniteDecisionTree Sign Sign 9
      (Q₂ ∪ (R₁ ∪ (R₂ ∪ B₃))) := fun x₁ ↦
    I₂.thenOnDisjoint hQ₂Rest fun x₂ ↦ rest x₁ x₂
  have hQ₁After : Disjoint Q₁ (Q₂ ∪ (R₁ ∪ (R₂ ∪ B₃))) := by
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨hBlock12.mono (depthTwoInitial_subset_block _ _)
        (depthTwoInitial_subset_block _ _),
      depthTwoInitial_remaining_disjoint first seedFirst,
      hBlock12.mono (depthTwoInitial_subset_block _ _)
        (depthTwoRemaining_subset_block _ _),
      hBlock13.mono (depthTwoInitial_subset_block _ _) (by rfl)⟩
  exact (I₁.thenOnDisjoint hQ₁After afterFirst).castAvailable (by
    dsimp only [Q₁, R₁, Q₂, R₂, B₃]
    calc
      depthTwoInitialCoordinates first seedFirst ∪
          (depthTwoInitialCoordinates second seedSecond ∪
            (depthTwoRemainingCoordinates first seedFirst ∪
              (depthTwoRemainingCoordinates second seedSecond ∪
                recursiveMajorityThreeBlockCoordinates 1 third))) =
          (depthTwoInitialCoordinates first seedFirst ∪
              depthTwoRemainingCoordinates first seedFirst) ∪
            (depthTwoInitialCoordinates second seedSecond ∪
              depthTwoRemainingCoordinates second seedSecond) ∪
            recursiveMajorityThreeBlockCoordinates 1 third := by
        ext i
        simp only [Finset.mem_union]
        aesop
      _ = recursiveMajorityThreeBlockCoordinates 1 first ∪
          recursiveMajorityThreeBlockCoordinates 1 second ∪
            recursiveMajorityThreeBlockCoordinates 1 third := by
        rw [depthTwoInitial_union_remaining, depthTwoInitial_union_remaining]
      _ = Finset.univ :=
        recursiveMajorityThreeBlockCoordinates_union_ordered
          first second third h12 h13 h23)

/-- Every ordered interleaving tree computes depth-two recursive majority. -/
theorem depthTwoInterleavedTreeOrdered_computes
    (first second third : Fin 3)
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (seedFirst seedSecond seedThird : Fin 3) :
    (depthTwoInterleavedTreeOrdered first second third h12 h13 h23
      seedFirst seedSecond seedThird).Computes (recursiveMajority 3 2) := by
  funext x
  have hC₁ := eval_depthTwoCompletionTree_known_initial first seedFirst x
  have hC₂ := eval_depthTwoCompletionTree_known_initial second seedSecond x
  have hE₃ := eval_depthTwoEvaluationTree third seedThird x
  simp only [depthTwoInterleavedTreeOrdered,
    FiniteDecisionTree.eval_castAvailable, FiniteDecisionTree.eval_thenOnDisjoint,
    eval_depthTwoInitialTree]
  by_cases heq : x (depthTwoInitialCoordinate first seedFirst) =
      x (depthTwoInitialCoordinate second seedSecond)
  · rw [if_pos heq, eval_depthTwoFinishEqual]
    have hC₂' :
        (depthTwoCompletionTree second seedSecond
          (x (depthTwoInitialCoordinate first seedFirst))).eval x =
          majority 3 (recursiveInputBlock (n := 3) (d := 1) x second) := by
      rw [heq]
      exact hC₂
    rw [hC₁, hC₂', hE₃, recursiveMajority_succ]
    simp_rw [recursiveMajorityThree_one_block]
    exact majorityThreePairValue_permutation first second third h12 h13 h23
      (fun block ↦ majority 3 (recursiveInputBlock (n := 3) (d := 1) x block))
  · rw [if_neg heq, eval_depthTwoFinishDifferent _ _ _ _ _ _ _ heq]
    rw [hC₁, hC₂, hE₃, recursiveMajority_succ]
    simp_rw [recursiveMajorityThree_one_block]
    exact majorityThreePairValue_permutation first second third h12 h13 h23
      (fun block ↦ majority 3 (recursiveInputBlock (n := 3) (d := 1) x block))

/-- The first block in a cyclicly selected top-block order. -/
def depthTwoTopFirst (order : Fin 3) : Fin 3 :=
  majorityThreeCyclicFirst order

/-- The second block in a cyclicly selected top-block order. -/
def depthTwoTopSecond (order : Fin 3) : Fin 3 :=
  majorityThreeCyclicSecond order

/-- The third block in a cyclicly selected top-block order. -/
def depthTwoTopThird (order : Fin 3) : Fin 3 :=
  majorityThreeCyclicThird order

theorem depthTwoTopFirst_ne_second (order : Fin 3) :
    depthTwoTopFirst order ≠ depthTwoTopSecond order := by
  fin_cases order <;> decide

theorem depthTwoTopFirst_ne_third (order : Fin 3) :
    depthTwoTopFirst order ≠ depthTwoTopThird order := by
  fin_cases order <;> decide

theorem depthTwoTopSecond_ne_third (order : Fin 3) :
    depthTwoTopSecond order ≠ depthTwoTopThird order := by
  fin_cases order <;> decide

/-- Select the cyclic leaf order attached to a block. -/
def depthTwoLeafSeed (seeds : Fin 3 × (Fin 3 × Fin 3)) (block : Fin 3) : Fin 3 :=
  if block = 0 then seeds.1 else if block = 1 then seeds.2.1 else seeds.2.2

/-- One cyclic top-block order, together with one cyclic leaf order for each block. -/
abbrev DepthTwoInterleavedSeed := Fin 3 × (Fin 3 × (Fin 3 × Fin 3))

/-- The deterministic height-two interleaved tree selected by one finite seed. -/
def depthTwoInterleavedTreeBySeed (seed : DepthTwoInterleavedSeed) :
    FiniteAlphabetDecisionTree Sign Sign 9 :=
  depthTwoInterleavedTreeOrdered
    (depthTwoTopFirst seed.1) (depthTwoTopSecond seed.1) (depthTwoTopThird seed.1)
    (depthTwoTopFirst_ne_second seed.1) (depthTwoTopFirst_ne_third seed.1)
    (depthTwoTopSecond_ne_third seed.1)
    (depthTwoLeafSeed seed.2 (depthTwoTopFirst seed.1))
    (depthTwoLeafSeed seed.2 (depthTwoTopSecond seed.1))
    (depthTwoLeafSeed seed.2 (depthTwoTopThird seed.1))

theorem depthTwoInterleavedTreeBySeed_computes (seed : DepthTwoInterleavedSeed) :
    (depthTwoInterleavedTreeBySeed seed).Computes (recursiveMajority 3 2) := by
  unfold depthTwoInterleavedTreeBySeed
  exact depthTwoInterleavedTreeOrdered_computes _ _ _ _ _ _ _ _ _

/-- The genuine finite randomized tree for the strict depth-two improvement. -/
noncomputable def depthTwoInterleavedRandomizedTree :
    RandomizedDecisionTree Sign Sign 9 (recursiveMajority 3 2) where
  Seed := DepthTwoInterleavedSeed
  seedFintype := inferInstance
  seedNonempty := inferInstance
  seedLaw := uniformPMF DepthTwoInterleavedSeed
  tree := depthTwoInterleavedTreeBySeed
  computes := depthTwoInterleavedTreeBySeed_computes

/-- Additional queries required to complete a block after its first leaf is known. -/
def depthTwoCompletionModelCost
    (block seed : Fin 3) (known : Sign) (x : SignCube 9) : ℕ :=
  if known = (recursiveInputBlock (n := 3) (d := 1) x block)
      (majorityThreeCyclicSecond seed) then 1 else 2

/-- Query cost of evaluating a fresh block in its cyclic order. -/
def depthTwoEvaluationModelCost
    (block seed : Fin 3) (x : SignCube 9) : ℕ :=
  if (recursiveInputBlock (n := 3) (d := 1) x block)
      (majorityThreeCyclicFirst seed) =
      (recursiveInputBlock (n := 3) (d := 1) x block)
        (majorityThreeCyclicSecond seed) then 2 else 3

@[simp] theorem queryCount_depthTwoInitialTree
    (block seed : Fin 3) (x : SignCube 9) :
    (depthTwoInitialTree block seed).queryCount x = 1 := by
  rfl

theorem queryCount_depthTwoCompletionTree
    (block seed : Fin 3) (known : Sign) (x : SignCube 9) :
    (depthTwoCompletionTree block seed known).queryCount x =
      depthTwoCompletionModelCost block seed known x := by
  unfold depthTwoCompletionTree depthTwoRemainingCoordinates
    depthTwoCompletionModelCost FiniteDecisionTree.queryCount
  rw [FiniteDecisionTree.queryTrace_reindex_length]
  have hblock (leaf : Fin 3) :
      x (recursiveMajorityThreeBlockEmbedding 1 block leaf) =
        (recursiveInputBlock (n := 3) (d := 1) x block) leaf := rfl
  simp_rw [hblock]
  fin_cases seed <;>
    simp [majorityThreeCyclicCompletionTree, majorityThreeCyclicFirst,
      majorityThreeCyclicSecond, majorityThreeCyclicThird,
      FiniteDecisionTree.queryTrace]
  all_goals split_ifs <;> simp_all [FiniteDecisionTree.queryTrace]

theorem queryCount_depthTwoEvaluationTree
    (block seed : Fin 3) (x : SignCube 9) :
    (depthTwoEvaluationTree block seed).queryCount x =
      depthTwoEvaluationModelCost block seed x := by
  unfold depthTwoEvaluationTree recursiveMajorityThreeBlockCoordinates
    depthTwoEvaluationModelCost FiniteDecisionTree.queryCount
  rw [FiniteDecisionTree.queryTrace_reindex_length]
  have hblock (leaf : Fin 3) :
      x (recursiveMajorityThreeBlockEmbedding 1 block leaf) =
        (recursiveInputBlock (n := 3) (d := 1) x block) leaf := rfl
  simp_rw [hblock]
  fin_cases seed <;>
    simp [majorityThreeCyclicTree, majorityThreeCyclicFirst,
      majorityThreeCyclicSecond, majorityThreeCyclicThird,
      majorityThreePairTree, FiniteDecisionTree.queryTrace]
  all_goals split_ifs <;> simp_all [FiniteDecisionTree.queryTrace]

/-- Pure numerical cost model of the height-two interleaving algorithm in one top-block
order. -/
def depthTwoBlockModelValue (x : SignCube 9) (block : Fin 3) : Sign :=
  majorityThreePairValue
    ((recursiveInputBlock (n := 3) (d := 1) x block) 0)
    ((recursiveInputBlock (n := 3) (d := 1) x block) 1)
    ((recursiveInputBlock (n := 3) (d := 1) x block) 2)

theorem depthTwoBlockModelValue_eq_majority
    (x : SignCube 9) (block : Fin 3) :
    depthTwoBlockModelValue x block =
      majority 3 (recursiveInputBlock (n := 3) (d := 1) x block) := by
  unfold depthTwoBlockModelValue
  exact majorityThreePairValue_eq_majority _ _ _

def depthTwoInterleavedModelCostOrdered
    (first second third : Fin 3)
    (seedFirst seedSecond seedThird : Fin 3) (x : SignCube 9) : ℕ :=
  let x₁ := x (depthTwoInitialCoordinate first seedFirst)
  let x₂ := x (depthTwoInitialCoordinate second seedSecond)
  let y₁ := depthTwoBlockModelValue x first
  let y₂ := depthTwoBlockModelValue x second
  let y₃ := depthTwoBlockModelValue x third
  let C₁ := depthTwoCompletionModelCost first seedFirst x₁ x
  let C₂ := depthTwoCompletionModelCost second seedSecond x₂ x
  let E₃ := depthTwoEvaluationModelCost third seedThird x
  2 + if x₁ = x₂ then
    C₁ + if y₁ = x₁ then
      C₂ + if y₂ = y₁ then 0 else E₃
    else E₃ + if y₃ = y₁ then 0 else C₂
  else E₃ + if y₃ = x₁ then
    C₁ + if y₁ = y₃ then 0 else C₂
  else C₂ + if y₂ = y₃ then 0 else C₁

theorem queryCount_depthTwoInterleavedTreeOrdered
    (first second third : Fin 3)
    (h12 : first ≠ second) (h13 : first ≠ third) (h23 : second ≠ third)
    (seedFirst seedSecond seedThird : Fin 3) (x : SignCube 9) :
    (depthTwoInterleavedTreeOrdered first second third h12 h13 h23
      seedFirst seedSecond seedThird).queryCount x =
      depthTwoInterleavedModelCostOrdered first second third
        seedFirst seedSecond seedThird x := by
  have hC₁ := eval_depthTwoCompletionTree_known_initial first seedFirst x
  have hC₂ := eval_depthTwoCompletionTree_known_initial second seedSecond x
  have hE₃ := eval_depthTwoEvaluationTree third seedThird x
  unfold depthTwoInterleavedTreeOrdered
  rw [FiniteDecisionTree.queryCount_castAvailable,
    FiniteDecisionTree.queryCount_thenOnDisjoint,
    queryCount_depthTwoInitialTree,
    FiniteDecisionTree.queryCount_thenOnDisjoint,
    queryCount_depthTwoInitialTree]
  simp only [eval_depthTwoInitialTree]
  by_cases heq : x (depthTwoInitialCoordinate first seedFirst) =
      x (depthTwoInitialCoordinate second seedSecond)
  · rw [if_pos heq, queryCount_depthTwoFinishEqual]
    have hC₂' :
        (depthTwoCompletionTree second seedSecond
          (x (depthTwoInitialCoordinate first seedFirst))).eval x =
          majority 3 (recursiveInputBlock (n := 3) (d := 1) x second) := by
      rw [heq]
      exact hC₂
    rw [queryCount_depthTwoCompletionTree, queryCount_depthTwoCompletionTree,
      queryCount_depthTwoEvaluationTree, hC₁, hC₂', hE₃]
    rw [← depthTwoBlockModelValue_eq_majority x first,
      ← depthTwoBlockModelValue_eq_majority x second,
      ← depthTwoBlockModelValue_eq_majority x third]
    unfold depthTwoInterleavedModelCostOrdered
    dsimp only
    rw [if_pos heq]
    rw [← heq]
    ring
  · rw [if_neg heq, queryCount_depthTwoFinishDifferent,
      queryCount_depthTwoCompletionTree, queryCount_depthTwoCompletionTree,
      queryCount_depthTwoEvaluationTree, hC₁, hC₂, hE₃]
    rw [← depthTwoBlockModelValue_eq_majority x first,
      ← depthTwoBlockModelValue_eq_majority x second,
      ← depthTwoBlockModelValue_eq_majority x third]
    unfold depthTwoInterleavedModelCostOrdered
    dsimp only
    rw [if_neg heq]
    ring

def depthTwoInterleavedModelCost
    (seed : DepthTwoInterleavedSeed) (x : SignCube 9) : ℕ :=
  depthTwoInterleavedModelCostOrdered
    (depthTwoTopFirst seed.1) (depthTwoTopSecond seed.1) (depthTwoTopThird seed.1)
    (depthTwoLeafSeed seed.2 (depthTwoTopFirst seed.1))
    (depthTwoLeafSeed seed.2 (depthTwoTopSecond seed.1))
    (depthTwoLeafSeed seed.2 (depthTwoTopThird seed.1)) x

theorem queryCount_depthTwoInterleavedTreeBySeed
    (seed : DepthTwoInterleavedSeed) (x : SignCube 9) :
    (depthTwoInterleavedTreeBySeed seed).queryCount x =
      depthTwoInterleavedModelCost seed x := by
  unfold depthTwoInterleavedTreeBySeed depthTwoInterleavedModelCost
  exact queryCount_depthTwoInterleavedTreeOrdered _ _ _ _ _ _ _ _ _ _

/-- The total query count of the eighty-one explicitly randomized height-two trees. -/
def depthTwoInterleavedModelCostSum (x : SignCube 9) : ℕ :=
  ∑ seed : DepthTwoInterleavedSeed, depthTwoInterleavedModelCost seed x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
-- Kernel reduction checks half of the finite `2^9` input table for all eighty-one seeds.
/-- The finite cost-table bound on inputs whose first coordinate is positive.  The finite
decision procedure is scoped to a larger local heartbeat budget. -/
theorem depthTwoInterleavedModelCostSum_le_of_first_eq_one :
    ∀ x : SignCube 9, x 0 = 1 → depthTwoInterleavedModelCostSum x ≤ 571 := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
-- Kernel reduction checks the complementary half of the same finite cost table.
/-- The finite cost-table bound on inputs whose first coordinate is negative.  The finite
decision procedure is scoped to a larger local heartbeat budget. -/
theorem depthTwoInterleavedModelCostSum_le_of_first_eq_neg_one :
    ∀ x : SignCube 9, x 0 = -1 → depthTwoInterleavedModelCostSum x ≤ 571 := by
  decide


/-- The finite height-two cost table is pointwise bounded by `571` queries over its
eighty-one equally likely seeds. -/
theorem depthTwoInterleavedModelCostSum_le (x : SignCube 9) :
    depthTwoInterleavedModelCostSum x ≤ 571 := by
  rcases Int.units_eq_one_or (x 0) with h | h
  · exact depthTwoInterleavedModelCostSum_le_of_first_eq_one x h
  · exact depthTwoInterleavedModelCostSum_le_of_first_eq_neg_one x h

theorem card_depthTwoInterleavedSeed :
    Fintype.card DepthTwoInterleavedSeed = 81 := by
  norm_num [Fintype.card_prod]

/-- On a fixed input, the explicit randomized tree's expected query count is the
finite cost-table sum divided by its eighty-one equiprobable seeds. -/
theorem depthTwoInterleavedRandomizedTree_inputCost (x : SignCube 9) :
    depthTwoInterleavedRandomizedTree.inputCost x =
      (depthTwoInterleavedModelCostSum x : ℝ) / 81 := by
  change pmfExpectation (uniformPMF DepthTwoInterleavedSeed)
      (fun seed ↦ ((depthTwoInterleavedTreeBySeed seed).queryCount x : ℝ)) = _
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  simp_rw [queryCount_depthTwoInterleavedTreeBySeed]
  rw [card_depthTwoInterleavedSeed]
  simp only [depthTwoInterleavedModelCostSum, Nat.cast_sum]
  norm_num

/-- Every input costs at most `571/81` queries for the explicit height-two tree. -/
theorem depthTwoInterleavedRandomizedTree_inputCost_le (x : SignCube 9) :
    depthTwoInterleavedRandomizedTree.inputCost x ≤ (571 : ℝ) / 81 := by
  rw [depthTwoInterleavedRandomizedTree_inputCost]
  calc
    (depthTwoInterleavedModelCostSum x : ℝ) / 81 ≤ (571 : ℝ) / 81 := by
      gcongr
      exact_mod_cast depthTwoInterleavedModelCostSum_le x

/-- The actual height-two randomized tree has worst-case cost at most `571/81`. -/
theorem depthTwoInterleavedRandomizedTree_worstCaseCost_le :
    depthTwoInterleavedRandomizedTree.worstCaseCost ≤ (571 : ℝ) / 81 := by
  rw [RandomizedDecisionTree.worstCaseCost]
  apply Finset.sup'_le Finset.univ_nonempty
  intro x _
  exact depthTwoInterleavedRandomizedTree_inputCost_le x

set_option maxRecDepth 10000 in
/-- The explicit interleaved tree witnesses the height-two bound `RDT ≤ 571/81`. -/
theorem randomizedDecisionTreeComplexity_recursiveMajority_three_two_le :
    RandomizedDecisionTree.complexity (recursiveMajority 3 2) ≤ (571 : ℝ) / 81 := by
  rw [RandomizedDecisionTree.complexity]
  calc
    sInf {cost | ∃ T : RandomizedDecisionTree Sign Sign 9
        (recursiveMajority 3 2), cost = T.worstCaseCost} ≤
        depthTwoInterleavedRandomizedTree.worstCaseCost := by
      apply csInf_le
      · refine ⟨0, ?_⟩
        intro cost hcost
        rcases hcost with ⟨T, rfl⟩
        exact T.worstCaseCost_nonneg
      · exact ⟨depthTwoInterleavedRandomizedTree, rfl⟩
    _ ≤ (571 : ℝ) / 81 :=
      depthTwoInterleavedRandomizedTree_worstCaseCost_le

theorem five_seventy_one_div_eighty_one_lt_recursiveMajorityRandomizedCostBound_two :
    (571 : ℝ) / 81 < recursiveMajorityRandomizedCostBound 2 := by
  norm_num [recursiveMajorityRandomizedCostBound]

/-- Exercise 8.38(b): at depth two the explicit interleaved randomized tree strictly
improves on independently composing the optimal one-level tree. -/
theorem randomizedDecisionTreeComplexity_recursiveMajority_three_two_lt :
    RandomizedDecisionTree.complexity (recursiveMajority 3 2) <
      recursiveMajorityRandomizedCostBound 2 :=
  randomizedDecisionTreeComplexity_recursiveMajority_three_two_le.trans_lt
    five_seventy_one_div_eighty_one_lt_recursiveMajorityRandomizedCostBound_two

end FABL
