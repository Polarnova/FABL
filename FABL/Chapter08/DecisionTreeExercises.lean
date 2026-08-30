/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.DecisionTreeInequalities
public import FABL.Chapter04.Tribes
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Further decision-tree exercises

Book items: Exercises 8.39, 8.40, 8.43, and 8.47.

This module contains the remaining finite decision-tree calculations: the exact OR query law,
recursive NAND cost recurrences, the leaf-count entropy bound, and an explicit real-valued
counterexample to extending OSSS beyond sign-valued functions.
-/

open Finset Function Set
open scoped BigOperators BooleanCube Topology

@[expose] public section

namespace FABL

/-! ## Exercise 8.39: OR -/

/-- OR restricted to a named set of coordinates. -/
def orOnCoordinates {n : ℕ} (available : Finset (Fin n)) : BooleanFunction n :=
  fun x ↦ if ∀ i ∈ available, x i = 1 then 1 else -1

@[simp] theorem orOnCoordinates_empty {n : ℕ} :
    orOnCoordinates (∅ : Finset (Fin n)) = fun _ ↦ 1 := by
  funext x
  simp [orOnCoordinates]

theorem orOnCoordinates_univ {n : ℕ} :
    orOnCoordinates (Finset.univ : Finset (Fin n)) = orFunction n := by
  funext x
  simp [orOnCoordinates, orFunction]

/-- Sequential OR tree on the available coordinates. -/
noncomputable def sequentialOrTreeAux {n : ℕ}
    (available : Finset (Fin n)) : FiniteDecisionTree Sign Sign n available :=
  if h : available.Nonempty then
    let i := available.min' h
    .query i (available.min'_mem h) fun value ↦
      if value = -1 then .leaf (-1)
      else sequentialOrTreeAux (available.erase i)
  else
    .leaf 1
termination_by available.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (available.min'_mem h)

/-- The complete sequential OR tree. -/
noncomputable def sequentialOrTree (n : ℕ) :
    FiniteAlphabetDecisionTree Sign Sign n :=
  sequentialOrTreeAux Finset.univ

/-- The sequential auxiliary tree computes OR on exactly its available coordinates. -/
theorem sequentialOrTreeAux_computes {n : ℕ} (available : Finset (Fin n)) :
    (sequentialOrTreeAux available).Computes (orOnCoordinates available) := by
  classical
  induction available using Finset.strongInductionOn with
  | _ available ih =>
      rw [sequentialOrTreeAux]
      split_ifs with h
      · let i := available.min' h
        apply funext
        intro x
        have hi : i ∈ available := available.min'_mem h
        simp only [FiniteDecisionTree.eval]
        by_cases hxi : x i = -1
        · rw [if_pos (show x (available.min' h) = -1 by exact hxi)]
          simp only [FiniteDecisionTree.eval]
          unfold orOnCoordinates
          rw [if_neg]
          intro hAll
          have hone := hAll i hi
          rw [hxi] at hone
          norm_num at hone
        · have hxiOne : x i = 1 :=
            (Int.units_eq_one_or (x i)).resolve_right hxi
          rw [if_neg (show ¬x (available.min' h) = -1 by exact hxi)]
          rw [ih (available.erase i) (Finset.erase_ssubset hi)]
          unfold orOnCoordinates
          by_cases hall : ∀ j ∈ available.erase i, x j = 1
          · rw [if_pos hall, if_pos]
            intro j hj
            by_cases hji : j = i
            · subst j
              exact hxiOne
            · exact hall j (Finset.mem_erase.mpr ⟨hji, hj⟩)
          · rw [if_neg hall, if_neg]
            intro hAll
            apply hall
            intro j hj
            exact hAll j (Finset.mem_of_mem_erase hj)
      · have hempty : available = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst available
        apply funext
        intro x
        simp [FiniteDecisionTree.eval, orOnCoordinates]

/-- The sequential tree computes the book's OR function. -/
theorem sequentialOrTree_computes (n : ℕ) :
    (sequentialOrTree n).Computes (orFunction n) := by
  rw [sequentialOrTree, ← orOnCoordinates_univ]
  exact sequentialOrTreeAux_computes Finset.univ

/-- Average query count for a tree with an arbitrary available-coordinate index. -/
noncomputable def FiniteDecisionTree.auxiliaryAverageCost
    {Ω α : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) : ℝ :=
  productMean π fun x ↦ (T.queryCount x : ℝ)

/-- The auxiliary average agrees with the public complete-tree definition. -/
theorem FiniteDecisionTree.auxiliaryAverageCost_complete
    {Ω α : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (T : FiniteAlphabetDecisionTree Ω α n) :
    T.auxiliaryAverageCost π =
      RandomizedDecisionTree.deterministicAverageCost π T := by
  rfl

theorem FiniteDecisionTree.auxiliaryAverageCost_nonneg
    {Ω α : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) :
    0 ≤ T.auxiliaryAverageCost π := by
  unfold auxiliaryAverageCost productMean
  exact pmfExpectation_nonneg _ fun x ↦ by positivity

/-- Average query count recursion at a query node. -/
theorem FiniteDecisionTree.auxiliaryAverageCost_query
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {available : Finset (Fin n)}
    (coordinate : Fin n) (hcoordinate : coordinate ∈ available)
    (child : Ω → FiniteDecisionTree Ω α n (available.erase coordinate)) :
    (FiniteDecisionTree.query coordinate hcoordinate child).auxiliaryAverageCost π =
      1 + pmfExpectation π (fun value ↦ (child value).auxiliaryAverageCost π) := by
  let branchCost : Ω → ProductL2 Ω n := fun value x ↦
    (1 + (child value).queryCount x : ℕ)
  unfold auxiliaryAverageCost
  rw [show (fun x ↦
      ((FiniteDecisionTree.query coordinate hcoordinate child).queryCount x : ℝ)) =
      fun x ↦ branchCost (x coordinate) x by
    funext x
    simp [branchCost, FiniteDecisionTree.queryCount,
      FiniteDecisionTree.queryTrace]
    ring]
  rw [FiniteDecisionTree.productMean_diagonal_section B coordinate
    (fun value x ↦ (branchCost value x : ℝ))]
  · rw [show (fun value ↦ productMean π (fun x ↦ (branchCost value x : ℝ))) =
        fun value ↦ 1 + (child value).auxiliaryAverageCost π by
      funext value
      unfold branchCost auxiliaryAverageCost productMean
      rw [show (fun x ↦ ((1 + (child value).queryCount x : ℕ) : ℝ)) =
          (fun _ ↦ (1 : ℝ)) + (fun x ↦ ((child value).queryCount x : ℝ)) by
        funext x
        simp,
        pmfExpectation_add_fun, pmfExpectation_const]]
    rw [show (fun value ↦ 1 + (child value).auxiliaryAverageCost π) =
        (fun _ ↦ (1 : ℝ)) + (fun value ↦ (child value).auxiliaryAverageCost π) by rfl,
      pmfExpectation_add_fun, pmfExpectation_const]
    rfl
  · intro value x
    unfold branchCost
    congr 1
    unfold FiniteDecisionTree.queryCount
    apply congrArg (fun m : ℕ ↦ 1 + m)
    apply congrArg List.length
    apply (child value).queryTrace_eq_of_agreeOn
      (x := replaceCoordinate x coordinate value) (y := x)
    intro j hj
    have hji : j ≠ coordinate := Finset.ne_of_mem_erase hj
    simp [replaceCoordinate, Function.update_of_ne hji]

/-- Exact average query cost of the sequential auxiliary tree. -/
theorem sequentialOrTreeAux_averageCost
    {n : ℕ} (available : Finset (Fin n))
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (sequentialOrTreeAux available).auxiliaryAverageCost
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) =
      orAverageQueryCost available.card p := by
  classical
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  induction available using Finset.strongInductionOn with
  | _ available ih =>
      rw [sequentialOrTreeAux]
      split_ifs with h
      · let i := available.min' h
        have hi : i ∈ available := available.min'_mem h
        let child : Sign → FiniteDecisionTree Sign Sign n (available.erase i) :=
          fun value ↦ if value = -1 then .leaf (-1)
            else sequentialOrTreeAux (available.erase i)
        let branchCost : Sign → ProductL2 Sign n := fun value x ↦
          (1 + if value = -1 then 0
            else (sequentialOrTreeAux (available.erase i)).queryCount x : ℕ)
        unfold FiniteDecisionTree.auxiliaryAverageCost
        rw [show (fun x ↦
            ((FiniteDecisionTree.query i hi child).queryCount x : ℝ)) =
            fun x ↦ branchCost (x i) x by
          funext x
          by_cases hx : x i = -1
          · simp [child, branchCost, FiniteDecisionTree.queryCount,
              FiniteDecisionTree.queryTrace, hx]
          · simp [child, branchCost, FiniteDecisionTree.queryCount,
              FiniteDecisionTree.queryTrace, hx]
            ring]
        change productMean law (fun x ↦ branchCost (x i) x) = _
        rw [FiniteDecisionTree.productMean_diagonal_section B i
          (fun value x ↦ branchCost value x)]
        · rw [show (fun value ↦ productMean law
              (fun x ↦ branchCost value x)) =
              fun value ↦ if value = -1 then 1
                else 1 + FiniteDecisionTree.auxiliaryAverageCost law
                  (sequentialOrTreeAux (available.erase i)) by
            funext value
            by_cases hv : value = -1
            · simp [branchCost, hv, productMean, pmfExpectation_const]
            · simp only [branchCost, hv, if_false]
              unfold FiniteDecisionTree.auxiliaryAverageCost productMean
              rw [show (fun x ↦ ((1 +
                  (sequentialOrTreeAux (available.erase i)).queryCount x : ℕ) : ℝ)) =
                  (fun _ ↦ (1 : ℝ)) +
                    (fun x ↦ ((sequentialOrTreeAux (available.erase i)).queryCount x : ℝ)) by
                funext x
                simp,
                pmfExpectation_add_fun, pmfExpectation_const]]
          rw [pmfExpectation_biasedSignPMF p hp]
          simp only [if_neg (by norm_num : (1 : Sign) ≠ -1), if_pos]
          rw [ih (available.erase i) (Finset.erase_ssubset hi)]
          rw [Finset.card_erase_of_mem hi]
          have hcard : 0 < available.card := Finset.card_pos.mpr ⟨i, hi⟩
          have hcardEq : available.card - 1 + 1 = available.card :=
            Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hcard.ne')
          have hrec := orAverageQueryCost_succ (available.card - 1) p
          rw [hcardEq] at hrec
          rw [hrec]
          ring
        · intro value x
          by_cases hv : value = -1
          · simp [branchCost, hv]
          · simp only [branchCost, hv, if_false]
            congr 2
            unfold FiniteDecisionTree.queryCount
            apply congrArg List.length
            apply (sequentialOrTreeAux (available.erase i)).queryTrace_eq_of_agreeOn
              (x := replaceCoordinate x i value) (y := x)
            intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [replaceCoordinate, Function.update_of_ne hji]
      · have hempty : available = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst available
        simp [FiniteDecisionTree.auxiliaryAverageCost,
          FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace,
          orAverageQueryCost, productMean, pmfExpectation_const]

/-- Exercise 8.39(a): exact cost of the displayed sequential OR tree. -/
theorem sequentialOrTree_averageCost
    (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    RandomizedDecisionTree.deterministicAverageCost
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) (sequentialOrTree n) =
      orAverageQueryCost n p := by
  rw [← FiniteDecisionTree.auxiliaryAverageCost_complete]
  simpa [sequentialOrTree] using
    sequentialOrTreeAux_averageCost (Finset.univ : Finset (Fin n)) p hp

/-- Exercise 8.39(a), optimality: every deterministic tree computing OR on its available
coordinates has the same lower bound as the sequential tree. -/
theorem FiniteDecisionTree.orAverageQueryCost_le_auxiliaryAverageCost
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign Sign n available)
    (hT : T.Computes (orOnCoordinates available)) :
    orAverageQueryCost available.card p ≤
      T.auxiliaryAverageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) := by
  classical
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let B := biasedSiteFourierBasis p hp
  induction T with
  | @leaf available value =>
      have hempty : available = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        let allOne : SignCube n := fun _ ↦ 1
        let oneTrue : SignCube n := Function.update allOne i (-1)
        have hone := congrFun hT allOne
        have htrue := congrFun hT oneTrue
        have hAllOne : ∀ j ∈ available, allOne j = 1 := by simp [allOne]
        have hNotAll : ¬∀ j ∈ available, oneTrue j = 1 := by
          intro h
          have := h i hi
          simp [oneTrue] at this
        have honeVal : value = 1 := by
          change value = if ∀ j ∈ available, allOne j = 1 then 1 else -1 at hone
          rw [if_pos hAllOne] at hone
          exact hone
        have htrueVal : value = -1 := by
          change value = if ∀ j ∈ available, oneTrue j = 1 then 1 else -1 at htrue
          rw [if_neg hNotAll] at htrue
          exact htrue
        rw [honeVal] at htrueVal
        norm_num at htrueVal
      subst available
      simp [orAverageQueryCost, FiniteDecisionTree.auxiliaryAverageCost,
        FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace,
        productMean, pmfExpectation_const]
  | @query available coordinate hcoordinate child ih =>
      have hchildOne : (child 1).Computes (orOnCoordinates (available.erase coordinate)) := by
        funext x
        have hparent := congrFun hT (replaceCoordinate x coordinate 1)
        have heval : (child 1).eval x =
            (child 1).eval (replaceCoordinate x coordinate 1) := by
          apply (child 1).eval_eq_of_agreeOn
          intro j hj
          have hjc : j ≠ coordinate := Finset.ne_of_mem_erase hj
          simp [replaceCoordinate, Function.update_of_ne hjc]
        have hor : orOnCoordinates available (replaceCoordinate x coordinate 1) =
            orOnCoordinates (available.erase coordinate) x := by
          unfold orOnCoordinates
          congr 1
          apply propext
          constructor
          · intro hall j hj
            have hjc : j ≠ coordinate := Finset.ne_of_mem_erase hj
            simpa [replaceCoordinate, Function.update_of_ne hjc] using
              hall j (Finset.mem_of_mem_erase hj)
          · intro hall j hj
            by_cases hjc : j = coordinate
            · subst j
              simp [replaceCoordinate]
            · simpa [replaceCoordinate, Function.update_of_ne hjc] using
                hall j (Finset.mem_erase.mpr ⟨hjc, hj⟩)
        calc
          (child 1).eval x = (child 1).eval (replaceCoordinate x coordinate 1) := heval
          _ = orOnCoordinates available (replaceCoordinate x coordinate 1) := by
            simpa [FiniteDecisionTree.eval, replaceCoordinate] using hparent
          _ = orOnCoordinates (available.erase coordinate) x := hor
      have hIH := ih 1 hchildOne
      rw [FiniteDecisionTree.auxiliaryAverageCost_query B]
      rw [pmfExpectation_biasedSignPMF p hp]
      have hneg := (child (-1)).auxiliaryAverageCost_nonneg law
      have hcard : 0 < available.card :=
        Finset.card_pos.mpr ⟨coordinate, hcoordinate⟩
      have hcardEq : available.card - 1 + 1 = available.card :=
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hcard.ne')
      rw [Finset.card_erase_of_mem hcoordinate] at hIH
      have hrec := orAverageQueryCost_succ (available.card - 1) p
      rw [hcardEq] at hrec
      rw [hrec]
      have hmul := mul_le_mul_of_nonneg_left hIH (sub_nonneg.mpr hp.2.le)
      have hbranch : 0 ≤ p * (child (-1)).auxiliaryAverageCost law :=
        mul_nonneg hp.1.le hneg
      nlinarith

/-- Every zero-error randomized OR tree has average cost at least the geometric value. -/
theorem RandomizedDecisionTree.orAverageQueryCost_le_averageCost
    {n : ℕ} (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (T : RandomizedDecisionTree Sign Sign n (orFunction n)) :
    orAverageQueryCost n p ≤
      T.averageCost (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  obtain ⟨seed, hseed⟩ := T.exists_deterministic_averageCost_le law
  calc
    orAverageQueryCost n p ≤
        RandomizedDecisionTree.deterministicAverageCost law (T.tree seed) := by
      rw [← (T.tree seed).auxiliaryAverageCost_complete]
      simpa [law] using (T.tree seed).orAverageQueryCost_le_auxiliaryAverageCost p hp
        (by simpa [orOnCoordinates_univ] using T.computes seed)
    _ ≤ T.averageCost law := hseed

/-- Exercise 8.39(a): the minimum distributional OR cost is the exact geometric quotient. -/
theorem averageComplexity_orFunction_eq
    (n : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    RandomizedDecisionTree.averageComplexity
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) (orFunction n) =
      orAverageQueryCost n p := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  apply le_antisymm
  · let T := RandomizedDecisionTree.ofDeterministic
      (sequentialOrTree n) (sequentialOrTree_computes n)
    rw [RandomizedDecisionTree.averageComplexity]
    calc
      sInf {cost | ∃ R : RandomizedDecisionTree Sign Sign n (orFunction n),
        cost = R.averageCost law} ≤ T.averageCost law := by
          apply csInf_le
          · refine ⟨0, ?_⟩
            intro cost hcost
            rcases hcost with ⟨R, rfl⟩
            exact R.averageCost_nonneg law
          · exact ⟨T, rfl⟩
      _ = RandomizedDecisionTree.deterministicAverageCost law
          (sequentialOrTree n) :=
        RandomizedDecisionTree.averageCost_ofDeterministic law _ _
      _ = orAverageQueryCost n p := sequentialOrTree_averageCost n p hp
  · rw [RandomizedDecisionTree.averageComplexity]
    apply le_csInf
    · let T := RandomizedDecisionTree.ofDeterministic
        (sequentialOrTree n) (sequentialOrTree_computes n)
      exact ⟨T.averageCost law, T, rfl⟩
    · intro cost hcost
      rcases hcost with ⟨T, rfl⟩
      exact T.orAverageQueryCost_le_averageCost p hp

/-- An explicit critical probability for `ORₙ`; the value at `n = 0` is irrelevant to the
asymptotic statement. -/
noncomputable def orCriticalProbability (n : ℕ) : ℝ :=
  1 - Real.exp (-Real.log 2 / n)

/-- The explicit parameter is critical: the all-false input has probability one half. -/
theorem one_sub_orCriticalProbability_pow (n : ℕ) (hn : 0 < n) :
    (1 - orCriticalProbability n) ^ n = (1 : ℝ) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [orCriticalProbability, sub_sub_cancel, ← Real.exp_nat_mul]
  have hexponent : (n : ℝ) * (-Real.log 2 / n) = -Real.log 2 := by
    field_simp [hn0]
  rw [hexponent, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem orCriticalProbability_pos (n : ℕ) (hn : 0 < n) :
    0 < orCriticalProbability n := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold orCriticalProbability
  have hexp : Real.exp (-Real.log 2 / n) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos hlog) hnR)
  linarith

theorem orCriticalProbability_mem_Icc (n : ℕ) :
    orCriticalProbability n ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hn : n = 0
  · subst n
    simp [orCriticalProbability]
  · have hpos := orCriticalProbability_pos n (Nat.pos_of_ne_zero hn)
    constructor
    · exact hpos.le
    · unfold orCriticalProbability
      have := Real.exp_pos (-Real.log 2 / n)
      linarith

/-- The derivative limit behind the critical OR asymptotic. -/
theorem tendsto_one_sub_exp_neg_div :
    Filter.Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x)
      (nhdsWithin 0 {0}ᶜ) (𝓝 1) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-1) 0 := by
      convert ((hasDerivAt_id (𝕜 := ℝ) (x := (0 : ℝ))).neg.exp) using 1 <;> norm_num
    simpa using hexp.const_sub (1 : ℝ)
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hderiv.tendsto_slope_zero

/-- The critical scale satisfies `n p_c(n) → log 2`. -/
theorem tendsto_nat_mul_orCriticalProbability :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * orCriticalProbability n)
      Filter.atTop (𝓝 (Real.log 2)) := by
  let x : ℕ → ℝ := fun n ↦ Real.log 2 / n
  have hx0 : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    exact tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)
  have hxne : ∀ᶠ n : ℕ in Filter.atTop, x n ∈ ({0}ᶜ : Set ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [x, div_ne_zero hlog hn0]
  have hx : Filter.Tendsto x Filter.atTop (nhdsWithin 0 {0}ᶜ) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hx0, hxne⟩)
  have hratio : Filter.Tendsto
      (fun n : ℕ ↦ (1 - Real.exp (-x n)) / x n)
      Filter.atTop (𝓝 1) := tendsto_one_sub_exp_neg_div.comp hx
  have hscaled : Filter.Tendsto
      (fun n : ℕ ↦ Real.log 2 * ((1 - Real.exp (-x n)) / x n))
      Filter.atTop (𝓝 (Real.log 2)) := by
    simpa using hratio.const_mul (Real.log 2)
  refine hscaled.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [orCriticalProbability, x]
  field_simp [hn0, hlog]

/-- Exercise 8.39(b): at the critical probability, optimal average OR cost divided by `n`
tends to `1 / (2 log 2)`. -/
theorem tendsto_averageComplexity_or_at_critical :
    Filter.Tendsto
      (fun n : ℕ ↦
        RandomizedDecisionTree.averageComplexity
            (biasedSignPMF (orCriticalProbability n)
              (orCriticalProbability_mem_Icc n))
            (orFunction n) / n)
      Filter.atTop
      (𝓝 (1 / (2 * Real.log 2))) := by
  have hscale := tendsto_nat_mul_orCriticalProbability
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ 2 * ((n : ℝ) * orCriticalProbability n))
      Filter.atTop (𝓝 (2 * Real.log 2)) := hscale.const_mul 2
  have hlog : 2 * Real.log 2 ≠ 0 := by positivity
  have hinv := hden.inv₀ hlog
  have hinv' : Filter.Tendsto
      (fun n : ℕ ↦ (2 * ((n : ℝ) * orCriticalProbability n))⁻¹)
      Filter.atTop (𝓝 ((2 * Real.log 2)⁻¹)) := hinv
  have hcongr : ∀ᶠ n : ℕ in Filter.atTop,
      RandomizedDecisionTree.averageComplexity
          (biasedSignPMF (orCriticalProbability n)
            (orCriticalProbability_mem_Icc n))
          (orFunction n) / n =
        (2 * ((n : ℝ) * orCriticalProbability n))⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hp : orCriticalProbability n ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact orCriticalProbability_pos n hn
      · unfold orCriticalProbability
        have := Real.exp_pos (-Real.log 2 / n)
        linarith
    rw [averageComplexity_orFunction_eq n (orCriticalProbability n) hp]
    rw [orAverageQueryCost_at_critical n hp.1.ne'
      (one_sub_orCriticalProbability_pow n hn)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp0 : orCriticalProbability n ≠ 0 := hp.1.ne'
    field_simp [hn0, hp0]
  have hmain : Filter.Tendsto
      (fun n : ℕ ↦
        RandomizedDecisionTree.averageComplexity
            (biasedSignPMF (orCriticalProbability n)
              (orCriticalProbability_mem_Icc n))
            (orFunction n) / n)
      Filter.atTop (𝓝 (1 / (2 * Real.log 2))) := by
    have hcongr' : ∀ᶠ n : ℕ in Filter.atTop,
        (2 * ((n : ℝ) * orCriticalProbability n))⁻¹ =
          RandomizedDecisionTree.averageComplexity
              (biasedSignPMF (orCriticalProbability n)
                (orCriticalProbability_mem_Icc n))
              (orFunction n) / n := hcongr.mono fun _ hn ↦ hn.symm
    have hmainInv := hinv'.congr' hcongr'
    simpa [one_div] using hmainInv
  exact hmain

/-! ## Exercise 8.40: recursive NAND -/

/-- Binary NAND in the book's convention `-1 = True`. -/
def nandFunction : BooleanFunction 2 :=
  fun x ↦ if x 0 = -1 ∧ x 1 = -1 then 1 else -1

/-- Query coordinate `0` first, stopping as soon as NAND is known to be true. -/
def nandTree01 : FiniteAlphabetDecisionTree Sign Sign 2 :=
  .query 0 (by simp) fun first ↦
    if first = 1 then .leaf (-1)
    else .query 1 (by simp) fun second ↦
      .leaf (if second = -1 then 1 else -1)

/-- Query coordinate `1` first, stopping as soon as NAND is known to be true. -/
def nandTree10 : FiniteAlphabetDecisionTree Sign Sign 2 :=
  .query 1 (by simp) fun second ↦
    if second = 1 then .leaf (-1)
    else .query 0 (by simp) fun first ↦
      .leaf (if first = -1 then 1 else -1)

theorem nandTree01_computes : nandTree01.Computes nandFunction := by
  funext x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      simp [nandTree01, nandFunction, FiniteDecisionTree.eval, h0, h1]

theorem nandTree10_computes : nandTree10.Computes nandFunction := by
  funext x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      simp [nandTree10, nandFunction, FiniteDecisionTree.eval, h0, h1]

theorem nandTree01_queryCount (x : SignCube 2) :
    nandTree01.queryCount x = if x 0 = 1 then 1 else 2 := by
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    simp [nandTree01, FiniteDecisionTree.queryCount,
      FiniteDecisionTree.queryTrace, h0]

theorem nandTree10_queryCount (x : SignCube 2) :
    nandTree10.queryCount x = if x 1 = 1 then 1 else 2 := by
  rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
    simp [nandTree10, FiniteDecisionTree.queryCount,
      FiniteDecisionTree.queryTrace, h1]

/-- The two equally likely query orders for the zero-error NAND algorithm. -/
noncomputable def nandRandomizedTree :
    RandomizedDecisionTree Sign Sign 2 nandFunction where
  Seed := Fin 2
  seedFintype := inferInstance
  seedNonempty := inferInstance
  seedLaw := uniformPMF (Fin 2)
  tree := fun seed ↦ if seed = 0 then nandTree01 else nandTree10
  computes := by
    intro seed
    fin_cases seed
    · simpa using nandTree01_computes
    · simpa using nandTree10_computes

/-- Exact pointwise cost of the uniformly randomized query order. -/
theorem nandRandomizedTree_inputCost (x : SignCube 2) :
    nandRandomizedTree.inputCost x =
      ((if x 0 = 1 then (1 : ℝ) else 2) +
        (if x 1 = 1 then (1 : ℝ) else 2)) / 2 := by
  change pmfExpectation (uniformPMF (Fin 2))
      (fun seed ↦ (((if seed = 0 then nandTree01 else nandTree10).queryCount x : ℕ) : ℝ)) = _
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [Fin.sum_univ_two, nandTree01_queryCount, nandTree10_queryCount]

/-- On the unique false-output input, both coordinates must be read. -/
theorem nandRandomizedTree_inputCost_of_eq_one
    (x : SignCube 2) (hx : nandFunction x = 1) :
    nandRandomizedTree.inputCost x = 2 := by
  have hboth : x 0 = -1 ∧ x 1 = -1 := by
    simpa [nandFunction] using hx
  rw [nandRandomizedTree_inputCost]
  simp [hboth.1, hboth.2]

/-- On every true-output input, the random-order NAND algorithm costs at most `3/2`.  This is the
mathematically consistent form of Exercise 8.40(d); the printed exercise interchanges the labels
`True` and `False`, since a zero-error algorithm must read both bits on the false NAND input. -/
theorem nandRandomizedTree_inputCost_of_eq_neg_one
    (x : SignCube 2) (hx : nandFunction x = -1) :
    nandRandomizedTree.inputCost x ≤ (3 : ℝ) / 2 := by
  rw [nandRandomizedTree_inputCost]
  rcases Int.units_eq_one_or (x 0) with h0 | h0
  · rcases Int.units_eq_one_or (x 1) with h1 | h1 <;> simp [h0, h1] <;> norm_num
  · rcases Int.units_eq_one_or (x 1) with h1 | h1
    · simp [h0, h1]
      norm_num
    · have : False := by
        have hfalse : nandFunction x = 1 := by simp [nandFunction, h0, h1]
        rw [hfalse] at hx
        norm_num at hx
      exact this.elim

/-- Changing an input only at coordinate `i` can change a tree's output only if its execution on
the original input queries `i`. -/
theorem FiniteDecisionTree.mem_queryTrace_of_eval_ne_of_agreeExcept
    {Ω α : Type*} {n : ℕ} {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) (x y : Fin n → Ω) (i : Fin n)
    (hagree : ∀ j, j ≠ i → x j = y j) (hne : T.eval x ≠ T.eval y) :
    i ∈ T.queryTrace x := by
  induction T generalizing x y i with
  | leaf value =>
      exact (hne rfl).elim
  | @query available coordinate hcoordinate child ih =>
      rw [FiniteDecisionTree.queryTrace, List.mem_cons]
      by_cases hic : i = coordinate
      · exact Or.inl hic
      · right
        have hci : coordinate ≠ i := fun h ↦ hic h.symm
        have hxy : x coordinate = y coordinate := hagree coordinate hci
        have hneChild :
            (child (x coordinate)).eval x ≠ (child (x coordinate)).eval y := by
          simpa [FiniteDecisionTree.eval, hxy] using hne
        exact ih (x coordinate) x y i hagree hneChild

/-- The all-true NAND input. -/
def nandAllTrue : SignCube 2 := fun _ ↦ -1

/-- Every deterministic tree computing NAND queries both bits on the all-true (false-output)
input. -/
theorem FiniteDecisionTree.queryCount_nandAllTrue_eq_two
    (T : FiniteAlphabetDecisionTree Sign Sign 2) (hT : T.Computes nandFunction) :
    T.queryCount nandAllTrue = 2 := by
  have hmem : ∀ i : Fin 2, i ∈ T.queryTrace nandAllTrue := by
    intro i
    let y := replaceCoordinate nandAllTrue i 1
    apply T.mem_queryTrace_of_eval_ne_of_agreeExcept nandAllTrue y i
    · intro j hji
      simp [y, replaceCoordinate, Function.update_of_ne hji]
    · rw [congrFun hT nandAllTrue, congrFun hT y]
      fin_cases i <;>
        simp [nandFunction, nandAllTrue, y, replaceCoordinate]
  rw [← T.card_querySet_eq_queryCount]
  have hset : T.querySet nandAllTrue = Finset.univ := by
    ext i
    simp only [FiniteDecisionTree.querySet, List.mem_toFinset, Finset.mem_univ,
      iff_true]
    exact hmem i
  rw [hset]
  simp

/-- Every zero-error randomized NAND tree pays exactly two queries on the false-output input. -/
theorem RandomizedDecisionTree.inputCost_nandAllTrue_eq_two
    (T : RandomizedDecisionTree Sign Sign 2 nandFunction) :
    T.inputCost nandAllTrue = 2 := by
  unfold RandomizedDecisionTree.inputCost
  rw [show (fun seed ↦ ((T.tree seed).queryCount nandAllTrue : ℝ)) =
      fun _ ↦ (2 : ℝ) by
    funext seed
    norm_num [(T.tree seed).queryCount_nandAllTrue_eq_two (T.computes seed)],
    pmfExpectation_const]

/-- The displayed randomized NAND tree has worst-case cost exactly two. -/
theorem nandRandomizedTree_worstCaseCost :
    nandRandomizedTree.worstCaseCost = 2 := by
  apply le_antisymm
  · rw [RandomizedDecisionTree.worstCaseCost]
    apply Finset.sup'_le Finset.univ_nonempty
    intro x _
    rw [nandRandomizedTree_inputCost]
    split_ifs <;> norm_num
  · calc
      (2 : ℝ) = nandRandomizedTree.inputCost nandAllTrue :=
        nandRandomizedTree.inputCost_nandAllTrue_eq_two.symm
      _ ≤ nandRandomizedTree.worstCaseCost :=
        nandRandomizedTree.inputCost_le_worstCaseCost nandAllTrue

/-- Exercise 8.40(c): `RDT(NAND) = 2`. -/
theorem randomizedDecisionTreeComplexity_nand :
    RandomizedDecisionTree.complexity nandFunction = 2 := by
  rw [RandomizedDecisionTree.complexity]
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      intro cost hcost
      rcases hcost with ⟨T, rfl⟩
      exact T.worstCaseCost_nonneg
    · exact ⟨nandRandomizedTree, nandRandomizedTree_worstCaseCost.symm⟩
  · apply le_csInf
    · exact ⟨nandRandomizedTree.worstCaseCost, nandRandomizedTree, rfl⟩
    · intro cost hcost
      rcases hcost with ⟨T, rfl⟩
      calc
        (2 : ℝ) = T.inputCost nandAllTrue := T.inputCost_nandAllTrue_eq_two.symm
        _ ≤ T.worstCaseCost := T.inputCost_le_worstCaseCost nandAllTrue

/-- The depth-`d` complete binary NAND formula. -/
noncomputable def recursiveNAND : (d : ℕ) → BooleanFunction (2 ^ d)
  | 0 => fun x ↦ x 0
  | d + 1 => fun x ↦ nandFunction
      (fun i ↦ recursiveNAND d (recursiveInputBlock x i))

@[simp] theorem recursiveNAND_zero (x : SignCube (2 ^ 0)) :
    recursiveNAND 0 x = x 0 := rfl

@[simp] theorem recursiveNAND_succ (d : ℕ) (x : SignCube (2 ^ (d + 1))) :
    recursiveNAND (d + 1) x =
      nandFunction (fun i ↦ recursiveNAND d (recursiveInputBlock x i)) := rfl

/-- The general finite decision-tree model gives the deterministic upper bound in
Exercise 8.40(b); the matching evasiveness lower bound is a separate composition argument. -/
theorem deterministicDepth_recursiveNAND_le (d : ℕ) :
    FiniteDecisionTree.deterministicDepth (recursiveNAND d) ≤ 2 ^ d := by
  obtain ⟨T, hT, hdepth⟩ :=
    FiniteDecisionTree.exists_computingTree_depth_eq_deterministicDepth (recursiveNAND d)
  rw [← hdepth]
  exact T.depth_le_dimension

mutual
  /-- Conditional false-output costs in the recursive random-order construction. -/
  noncomputable def recursiveNandFalseCost : ℕ → ℝ
    | 0 => 1
    | d + 1 => 2 * recursiveNandTrueCost d

  /-- Conditional true-output costs in the recursive random-order construction. -/
  noncomputable def recursiveNandTrueCost : ℕ → ℝ
    | 0 => 1
    | d + 1 => recursiveNandFalseCost d + recursiveNandTrueCost d / 2
end

@[simp] theorem recursiveNandFalseCost_zero : recursiveNandFalseCost 0 = 1 := rfl
@[simp] theorem recursiveNandFalseCost_succ (d : ℕ) :
    recursiveNandFalseCost (d + 1) = 2 * recursiveNandTrueCost d := rfl
@[simp] theorem recursiveNandTrueCost_zero : recursiveNandTrueCost 0 = 1 := rfl
@[simp] theorem recursiveNandTrueCost_succ (d : ℕ) :
    recursiveNandTrueCost (d + 1) =
      recursiveNandFalseCost d + recursiveNandTrueCost d / 2 := rfl

/-- Exercise 8.40(d), with the true/false labels corrected as explained above. -/
theorem recursiveNand_costs_one :
    recursiveNandFalseCost 1 = 2 ∧ recursiveNandTrueCost 1 = (3 : ℝ) / 2 := by
  norm_num [recursiveNandFalseCost, recursiveNandTrueCost]

/-- Exercise 8.40(e): the depth-two recurrence has cost at most three. -/
theorem recursiveNand_costs_two :
    max (recursiveNandFalseCost 2) (recursiveNandTrueCost 2) = 3 := by
  norm_num [recursiveNandFalseCost, recursiveNandTrueCost, max_def]

/-- The dominant eigenvalue of the conditional-cost recurrence. -/
noncomputable def nandGrowthRate : ℝ := (1 + Real.sqrt 33) / 4

theorem nandGrowthRate_pos : 0 < nandGrowthRate := by
  unfold nandGrowthRate
  positivity

theorem nandGrowthRate_sq : nandGrowthRate ^ 2 = nandGrowthRate / 2 + 2 := by
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  unfold nandGrowthRate
  nlinarith

theorem two_div_nandGrowthRate_add_half :
    2 / nandGrowthRate + 1 / 2 = nandGrowthRate := by
  have hne : nandGrowthRate ≠ 0 := nandGrowthRate_pos.ne'
  field_simp [hne]
  nlinarith [nandGrowthRate_sq]

/-- Exercise 8.40(f--g), exact recurrence bound.  The multiplicative factor `2/λ` is necessary
at depth one (`RDT(NAND)=2 > λ`); thus the coefficient-one inequality printed in part (g) cannot
hold with the indexing and zero-error model stated in the exercise. -/
theorem recursiveNand_conditionalCost_bounds (d : ℕ) :
    recursiveNandFalseCost d ≤
        (2 / nandGrowthRate) * nandGrowthRate ^ d ∧
      recursiveNandTrueCost d ≤ nandGrowthRate ^ d := by
  induction d with
  | zero =>
      constructor
      · simp only [recursiveNandFalseCost_zero, pow_zero, mul_one]
        exact (le_div_iff₀ nandGrowthRate_pos).2 (by nlinarith [nandGrowthRate_sq])
      · simp
  | succ d ih =>
      have hpow : 0 ≤ nandGrowthRate ^ d := pow_nonneg nandGrowthRate_pos.le d
      constructor
      · rw [recursiveNandFalseCost_succ, pow_succ]
        calc
          2 * recursiveNandTrueCost d ≤ 2 * nandGrowthRate ^ d := by
            nlinarith [ih.2]
          _ = 2 / nandGrowthRate * (nandGrowthRate ^ d * nandGrowthRate) := by
            field_simp [nandGrowthRate_pos.ne']
      · rw [recursiveNandTrueCost_succ, pow_succ]
        calc
          recursiveNandFalseCost d + recursiveNandTrueCost d / 2 ≤
              (2 / nandGrowthRate) * nandGrowthRate ^ d +
                nandGrowthRate ^ d / 2 := by
            nlinarith [ih.1, ih.2]
          _ = nandGrowthRate ^ d *
              (2 / nandGrowthRate + 1 / 2) := by ring
          _ = nandGrowthRate ^ d * nandGrowthRate := by
            rw [two_div_nandGrowthRate_add_half]

/-- A single bound for both conditional recurrence costs. -/
theorem recursiveNand_maxCost_le (d : ℕ) :
    max (recursiveNandFalseCost d) (recursiveNandTrueCost d) ≤
      (2 / nandGrowthRate) * nandGrowthRate ^ d := by
  apply max_le (recursiveNand_conditionalCost_bounds d).1
  have hrate_le_two : nandGrowthRate ≤ 2 := by
    have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    have hsqrt_nonneg := Real.sqrt_nonneg 33
    unfold nandGrowthRate
    nlinarith
  have hone : 1 ≤ 2 / nandGrowthRate :=
    (le_div_iff₀ nandGrowthRate_pos).2 (by simpa using hrate_le_two)
  have hpow : 0 ≤ nandGrowthRate ^ d := pow_nonneg nandGrowthRate_pos.le d
  exact (recursiveNand_conditionalCost_bounds d).2.trans
    (by nlinarith)

/-! ## Exercise 8.43: leaf entropy -/

/-- Binary logarithm inequality used at a binary query node. -/
theorem one_add_average_logb_two_le_logb_two_add
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    1 + (Real.logb 2 a + Real.logb 2 b) / 2 ≤ Real.logb 2 (a + b) := by
  have hA : (0 : ℝ) < a := by exact_mod_cast ha
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hsum : (0 : ℝ) < a + b := by positivity
  have hhalf : (0 : ℝ) < ((a : ℝ) + b) / 2 := by positivity
  have hamgm : (a : ℝ) * b ≤ (((a : ℝ) + b) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  have hlog : Real.log (a : ℝ) + Real.log (b : ℝ) ≤
      2 * (Real.log ((a : ℝ) + b) - Real.log 2) := by
    calc
      Real.log (a : ℝ) + Real.log (b : ℝ) = Real.log ((a : ℝ) * b) :=
        (Real.log_mul hA.ne' hB.ne').symm
      _ ≤ Real.log ((((a : ℝ) + b) / 2) ^ 2) :=
        Real.log_le_log (mul_pos hA hB) hamgm
      _ = 2 * Real.log (((a : ℝ) + b) / 2) := by
        rw [Real.log_pow]
        norm_num
      _ = 2 * (Real.log ((a : ℝ) + b) - Real.log 2) := by
        rw [Real.log_div hsum.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Real.logb
  apply (le_div_iff₀ hlog2).2
  field_simp [ne_of_gt hlog2]
  nlinarith

/-- Every finite-alphabet decision tree has at least one leaf. -/
theorem FiniteDecisionTree.leafCount_pos'
    {Ω α : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    {available : Finset (Fin n)}
    (T : FiniteDecisionTree Ω α n available) :
    0 < T.leafCount := by
  induction T with
  | leaf value => simp [FiniteDecisionTree.leafCount]
  | query coordinate hcoordinate child ih =>
      unfold FiniteDecisionTree.leafCount
      exact Finset.sum_pos' (fun value _ ↦ (ih value).le)
        ⟨Classical.choice inferInstance,
          Finset.mem_univ (Classical.choice inferInstance), ih _⟩

/-- Exercise 8.43: under uniform binary input, average queries are at most `log₂` leaf count. -/
theorem FiniteDecisionTree.auxiliaryAverageCost_uniform_le_log_leafCount
    {α : Type*} {n : ℕ} {available : Finset (Fin n)}
    (T : FiniteDecisionTree Sign α n available) :
    T.auxiliaryAverageCost (uniformPMF Sign) ≤ Real.logb 2 T.leafCount := by
  let B := signSiteFourierBasis
  induction T with
  | leaf value =>
      simp [FiniteDecisionTree.auxiliaryAverageCost,
        FiniteDecisionTree.queryCount, FiniteDecisionTree.queryTrace,
        FiniteDecisionTree.leafCount, productMean, Real.logb, pmfExpectation_const]
  | @query available coordinate hcoordinate child ih =>
      rw [FiniteDecisionTree.auxiliaryAverageCost_query B]
      rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
      rw [show (Finset.univ : Finset Sign) = {1, -1} by
        ext x
        simp [Int.units_eq_one_or],
        Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
        Finset.sum_singleton]
      norm_num [Fintype.card_units_int]
      unfold FiniteDecisionTree.leafCount
      rw [show (∑ value : Sign, (child value).leafCount) =
          (child 1).leafCount + (child (-1)).leafCount by
        rw [show (Finset.univ : Finset Sign) = {1, -1} by
          ext x
          simp [Int.units_eq_one_or],
          Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
          Finset.sum_singleton]]
      calc
        1 + ((child 1).auxiliaryAverageCost (uniformPMF Sign) +
            (child (-1)).auxiliaryAverageCost (uniformPMF Sign)) / 2 ≤
            1 + (Real.logb 2 (child 1).leafCount +
              Real.logb 2 (child (-1)).leafCount) / 2 := by
          nlinarith [ih 1, ih (-1)]
        _ ≤ Real.logb 2 ((child 1).leafCount + (child (-1)).leafCount) :=
          one_add_average_logb_two_le_logb_two_add
            (child 1).leafCount_pos' (child (-1)).leafCount_pos'
        _ = Real.logb 2 (↑((child 1).leafCount + (child (-1)).leafCount) : ℝ) := by
          norm_num

/-- Exercise 8.43 in the public complete-tree average-cost notation. -/
theorem FiniteDecisionTree.deterministicAverageCost_le_log_leafCount
    {α : Type*} {n : ℕ} (T : FiniteAlphabetDecisionTree Sign α n) :
    RandomizedDecisionTree.deterministicAverageCost (uniformPMF Sign) T ≤
      Real.logb 2 T.leafCount := by
  rw [← T.auxiliaryAverageCost_complete]
  exact T.auxiliaryAverageCost_uniform_le_log_leafCount

/-! ## Exercise 8.47: a real-valued OSSS counterexample -/

/-- Package three signs as a three-dimensional sign-cube input. -/
def signCubeThreeOfSigns (first second third : Sign) : SignCube 3 :=
  fun i ↦ if i = 0 then first else if i = 1 then second else third

@[simp] theorem signCubeThreeOfSigns_zero (first second third : Sign) :
    signCubeThreeOfSigns first second third 0 = first := by
  simp [signCubeThreeOfSigns]

@[simp] theorem signCubeThreeOfSigns_one (first second third : Sign) :
    signCubeThreeOfSigns first second third 1 = second := by
  simp [signCubeThreeOfSigns]

@[simp] theorem signCubeThreeOfSigns_two (first second third : Sign) :
    signCubeThreeOfSigns first second third 2 = third := by
  simp [signCubeThreeOfSigns]

/-- The coordinate equivalence used to evaluate three-variable uniform moments. -/
def signCubeThreeEquiv : SignCube 3 ≃ Sign × (Sign × Sign) where
  toFun x := (x 0, x 1, x 2)
  invFun values := signCubeThreeOfSigns values.1 values.2.1 values.2.2
  left_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro values
    rcases values with ⟨first, second, third⟩
    simp

/-- A sum over the two signs is the sum of its two displayed values. -/
theorem sum_sign_eq (g : Sign → ℝ) :
    (∑ value : Sign, g value) = g 1 + g (-1) := by
  rw [show (Finset.univ : Finset Sign) = {1, -1} by
    ext x
    simp [Int.units_eq_one_or],
    Finset.sum_insert (by norm_num : (1 : Sign) ∉ {(-1 : Sign)}),
    Finset.sum_singleton]

/-- Uniform expectation on the three-cube as an iterated eight-point average. -/
theorem expect_signCube_three_eq (g : SignCube 3 → ℝ) :
    (𝔼 x : SignCube 3, g x) =
      (∑ first : Sign, ∑ second : Sign, ∑ third : Sign,
        g (signCubeThreeOfSigns first second third)) / 8 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hsum : (∑ x : SignCube 3, g x) =
      ∑ first : Sign, ∑ second : Sign, ∑ third : Sign,
        g (signCubeThreeOfSigns first second third) := by
    calc
      (∑ x : SignCube 3, g x) =
          ∑ values : Sign × (Sign × Sign), g (signCubeThreeEquiv.symm values) := by
        exact Fintype.sum_equiv signCubeThreeEquiv _ _ fun x ↦
          congrArg g (signCubeThreeEquiv.symm_apply_apply x).symm
      _ = ∑ first : Sign, ∑ second : Sign, ∑ third : Sign,
            g (signCubeThreeOfSigns first second third) := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro first _
        rw [Fintype.sum_prod_type]
        rfl
  rw [hsum]
  norm_num [Fintype.card_pi, Fintype.card_units_int]

/-- A one-site uniform-sign expectation as an explicit average. -/
theorem pmfExpectation_uniformSign_eq_average (g : Sign → ℝ) :
    pmfExpectation (uniformPMF Sign) g = (g 1 + g (-1)) / 2 := by
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card,
    sum_sign_eq]
  norm_num [Fintype.card_units_int]

/-- The real-valued function carried by the Figure 8.2 tree, with its last leaf value exposed as
a parameter.  In sign coordinates it is written in its six-term Walsh expansion. -/
noncomputable def osssCounterexampleAt (t : ℝ) : SignCube 3 → ℝ :=
  fun x ↦
    (t + 1) / 4 +
      (t / 4) * signValue (x 1) +
      (t / 4) * signValue (x 2) -
      (1 / 4) * signValue (x 0) * signValue (x 1) +
      (1 / 4) * signValue (x 0) * signValue (x 2) +
      ((t - 1) / 4) * signValue (x 1) * signValue (x 2)

/-- The asymmetric six-leaf decision tree in Figure 8.2. -/
noncomputable def osssCounterexampleTree (t : ℝ) :
    FiniteAlphabetDecisionTree Sign ℝ 3 :=
  .query 0 (by simp) fun first ↦
    if first = -1 then
      .query 1 (by simp) fun second ↦
        if second = -1 then .leaf 0
        else .query 2 (by simp) fun third ↦
          .leaf (if third = -1 then 1 else t)
    else
      .query 2 (by simp) fun third ↦
        if third = -1 then .leaf 0
        else .query 1 (by simp) fun second ↦
          .leaf (if second = -1 then 1 else t)

/-- The Figure 8.2 tree computes the displayed Walsh polynomial. -/
theorem osssCounterexampleTree_computes (t : ℝ) :
    (osssCounterexampleTree t).Computes (osssCounterexampleAt t) := by
  funext x
  rcases Int.units_eq_one_or (x 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (x 1) with h1 | h1 <;>
      rcases Int.units_eq_one_or (x 2) with h2 | h2 <;>
        simp [osssCounterexampleTree, osssCounterexampleAt,
          FiniteDecisionTree.eval, h0, h1, h2, signValue] <;> ring

/-- Point-mass randomized presentation of the Figure 8.2 tree at an arbitrary leaf value. -/
noncomputable def osssCounterexampleRandomizedTreeAt (t : ℝ) :
    RandomizedDecisionTree Sign ℝ 3 (osssCounterexampleAt t) :=
  RandomizedDecisionTree.ofDeterministic (osssCounterexampleTree t)
    (osssCounterexampleTree_computes t)

/-- The query profile of the Figure 8.2 tree is independent of its leaf labels. -/
theorem osssCounterexampleRandomizedTreeAt_queryProbability_zero (t : ℝ) :
    (osssCounterexampleRandomizedTreeAt t).queryProbability (uniformPMF Sign) 0 = 1 := by
  rw [(osssCounterexampleRandomizedTreeAt t).queryProbability_eq_seed_structural
    signSiteFourierBasis]
  simp [osssCounterexampleRandomizedTreeAt, RandomizedDecisionTree.ofDeterministic,
    FiniteDecisionTree.structuralQueryProbability, osssCounterexampleTree,
    pmfExpectation_pure]

theorem osssCounterexampleRandomizedTreeAt_queryProbability_one (t : ℝ) :
    (osssCounterexampleRandomizedTreeAt t).queryProbability (uniformPMF Sign) 1 = 3 / 4 := by
  rw [(osssCounterexampleRandomizedTreeAt t).queryProbability_eq_seed_structural
    signSiteFourierBasis]
  simp only [osssCounterexampleRandomizedTreeAt,
    RandomizedDecisionTree.ofDeterministic, pmfExpectation_pure]
  simp [FiniteDecisionTree.structuralQueryProbability, osssCounterexampleTree,
    pmfExpectation_uniformSign_eq_average]
  norm_num

theorem osssCounterexampleRandomizedTreeAt_queryProbability_two (t : ℝ) :
    (osssCounterexampleRandomizedTreeAt t).queryProbability (uniformPMF Sign) 2 = 3 / 4 := by
  rw [(osssCounterexampleRandomizedTreeAt t).queryProbability_eq_seed_structural
    signSiteFourierBasis]
  simp only [osssCounterexampleRandomizedTreeAt,
    RandomizedDecisionTree.ofDeterministic, pmfExpectation_pure]
  simp [FiniteDecisionTree.structuralQueryProbability, osssCounterexampleTree,
    pmfExpectation_uniformSign_eq_average]
  norm_num

/-- Mean of the parameterized counterexample. -/
theorem mean_osssCounterexampleAt (t : ℝ) :
    mean (osssCounterexampleAt t) = (t + 1) / 4 := by
  unfold mean
  rw [expect_signCube_three_eq]
  simp_rw [sum_sign_eq]
  simp [osssCounterexampleAt, signValue]
  ring

/-- Variance of the parameterized counterexample. -/
theorem variance_osssCounterexampleAt (t : ℝ) :
    variance (osssCounterexampleAt t) = (3 * t ^ 2 - 2 * t + 3) / 16 := by
  rw [variance, mean_osssCounterexampleAt, expect_signCube_three_eq]
  simp_rw [sum_sign_eq]
  simp [osssCounterexampleAt, signValue]
  ring

theorem discreteDerivative_osssCounterexampleAt_zero (t : ℝ) (x : SignCube 3) :
    discreteDerivative 0 (osssCounterexampleAt t) x =
      (-signValue (x 1) + signValue (x 2)) / 4 := by
  rw [discreteDerivative_apply]
  simp [osssCounterexampleAt, setCoordinate, Function.update, signValue]
  ring

theorem discreteDerivative_osssCounterexampleAt_one (t : ℝ) (x : SignCube 3) :
    discreteDerivative 1 (osssCounterexampleAt t) x =
      (t - signValue (x 0) + (t - 1) * signValue (x 2)) / 4 := by
  rw [discreteDerivative_apply]
  simp [osssCounterexampleAt, setCoordinate, Function.update, signValue]
  ring

theorem discreteDerivative_osssCounterexampleAt_two (t : ℝ) (x : SignCube 3) :
    discreteDerivative 2 (osssCounterexampleAt t) x =
      (t + signValue (x 0) + (t - 1) * signValue (x 1)) / 4 := by
  rw [discreteDerivative_apply]
  simp [osssCounterexampleAt, setCoordinate, Function.update, signValue]
  ring

/-- The root-coordinate influence is constant in the leaf parameter. -/
theorem influence_osssCounterexampleAt_zero (t : ℝ) :
    influence (osssCounterexampleAt t) 0 = 1 / 8 := by
  rw [influence]
  simp_rw [discreteDerivative_osssCounterexampleAt_zero]
  rw [expect_signCube_three_eq]
  simp_rw [sum_sign_eq]
  simp [signValue]
  ring

/-- The two non-root influences are equal. -/
theorem influence_osssCounterexampleAt_one (t : ℝ) :
    influence (osssCounterexampleAt t) 1 = (t ^ 2 - t + 1) / 8 := by
  rw [influence]
  simp_rw [discreteDerivative_osssCounterexampleAt_one]
  rw [expect_signCube_three_eq]
  simp_rw [sum_sign_eq]
  simp [signValue]
  ring

theorem influence_osssCounterexampleAt_two (t : ℝ) :
    influence (osssCounterexampleAt t) 2 = (t ^ 2 - t + 1) / 8 := by
  rw [influence]
  simp_rw [discreteDerivative_osssCounterexampleAt_two]
  rw [expect_signCube_three_eq]
  simp_rw [sum_sign_eq]
  simp [signValue]
  ring

/-- The leaf value that maximizes the ratio in this symmetric Figure 8.2 family. -/
noncomputable def osssCounterexampleParameter : ℝ := 2 + Real.sqrt 33 / 3

/-- The explicit real-valued counterexample function. -/
noncomputable def osssCounterexample : SignCube 3 → ℝ :=
  osssCounterexampleAt osssCounterexampleParameter

/-- Its deterministic presentation as a zero-error randomized tree. -/
noncomputable def osssCounterexampleRandomizedTree :
    RandomizedDecisionTree Sign ℝ 3 osssCounterexample :=
  osssCounterexampleRandomizedTreeAt osssCounterexampleParameter

/-- The Figure 8.2 query profile is `(1, 3/4, 3/4)`. -/
theorem osssCounterexample_queryProbability_zero :
    osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) 0 = 1 := by
  exact osssCounterexampleRandomizedTreeAt_queryProbability_zero
    osssCounterexampleParameter

theorem osssCounterexample_queryProbability_one :
    osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) 1 = 3 / 4 := by
  exact osssCounterexampleRandomizedTreeAt_queryProbability_one
    osssCounterexampleParameter

theorem osssCounterexample_queryProbability_two :
    osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) 2 = 3 / 4 := by
  exact osssCounterexampleRandomizedTreeAt_queryProbability_two
    osssCounterexampleParameter

/-- Exact variance at the optimizing leaf value. -/
theorem productVariance_osssCounterexample :
    productVariance (uniformPMF Sign) osssCounterexample =
      11 / 8 + 5 * Real.sqrt 33 / 24 := by
  rw [productVariance_uniformSign]
  simp only [osssCounterexample]
  rw [variance_osssCounterexampleAt]
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  unfold osssCounterexampleParameter
  nlinarith

theorem productInfluence_osssCounterexample_zero :
    productInfluence (uniformPMF Sign) osssCounterexample 0 = 1 / 8 := by
  rw [productInfluence_uniformSign_eq_influence]
  exact influence_osssCounterexampleAt_zero osssCounterexampleParameter

theorem productInfluence_osssCounterexample_one :
    productInfluence (uniformPMF Sign) osssCounterexample 1 =
      5 / 6 + Real.sqrt 33 / 8 := by
  rw [productInfluence_uniformSign_eq_influence]
  simp only [osssCounterexample]
  rw [influence_osssCounterexampleAt_one]
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  unfold osssCounterexampleParameter
  nlinarith

theorem productInfluence_osssCounterexample_two :
    productInfluence (uniformPMF Sign) osssCounterexample 2 =
      5 / 6 + Real.sqrt 33 / 8 := by
  rw [productInfluence_uniformSign_eq_influence]
  simp only [osssCounterexample]
  rw [influence_osssCounterexampleAt_two]
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  unfold osssCounterexampleParameter
  nlinarith

/-- Exact right-hand side of the (invalid for real-valued functions) OSSS extension. -/
theorem osssCounterexample_weightedInfluenceSum :
    (∑ i, osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) i *
      productInfluence (uniformPMF Sign) osssCounterexample i) =
        11 / 8 + 3 * Real.sqrt 33 / 16 := by
  rw [Fin.sum_univ_three, osssCounterexample_queryProbability_zero,
    osssCounterexample_queryProbability_one, osssCounterexample_queryProbability_two,
    productInfluence_osssCounterexample_zero,
    productInfluence_osssCounterexample_one,
    productInfluence_osssCounterexample_two]
  ring

/-- Exercise 8.47: the sign-range hypothesis in OSSS is essential. -/
theorem osssCounterexample_violates_real_valued_extension :
    (∑ i, osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) i *
      productInfluence (uniformPMF Sign) osssCounterexample i) <
        productVariance (uniformPMF Sign) osssCounterexample := by
  rw [osssCounterexample_weightedInfluenceSum, productVariance_osssCounterexample]
  have hsqrt_pos : 0 < Real.sqrt 33 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

/-- The exact variance-to-weighted-influence ratio of the explicit example. -/
theorem osssCounterexample_exact_ratio :
    productVariance (uniformPMF Sign) osssCounterexample /
        (∑ i, osssCounterexampleRandomizedTree.queryProbability (uniformPMF Sign) i *
          productInfluence (uniformPMF Sign) osssCounterexample i) =
      (42 + 2 * Real.sqrt 33) / 51 := by
  rw [productVariance_osssCounterexample, osssCounterexample_weightedInfluenceSum]
  have hsqrt : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg := Real.sqrt_nonneg 33
  have hden : 11 / 8 + 3 * Real.sqrt 33 / 16 ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

/-- The leaf value producing the numerical ratio requested explicitly in Exercise 8.47. -/
noncomputable def osssBookCounterexampleParameter : ℝ := 2 + Real.sqrt 3

/-- The book's requested real-valued counterexample. -/
noncomputable def osssBookCounterexample : SignCube 3 → ℝ :=
  osssCounterexampleAt osssBookCounterexampleParameter

/-- The corresponding Figure 8.2 tree. -/
noncomputable def osssBookCounterexampleTree :
    RandomizedDecisionTree Sign ℝ 3 osssBookCounterexample :=
  osssCounterexampleRandomizedTreeAt osssBookCounterexampleParameter

theorem productVariance_osssBookCounterexample :
    productVariance (uniformPMF Sign) osssBookCounterexample =
      (20 + 10 * Real.sqrt 3) / 16 := by
  rw [productVariance_uniformSign]
  simp only [osssBookCounterexample]
  rw [variance_osssCounterexampleAt]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold osssBookCounterexampleParameter
  nlinarith

/-- Exact weighted-influence side for the book's parameter choice. -/
theorem osssBookCounterexample_weightedInfluenceSum :
    (∑ i, osssBookCounterexampleTree.queryProbability (uniformPMF Sign) i *
      productInfluence (uniformPMF Sign) osssBookCounterexample i) =
        (20 + 9 * Real.sqrt 3) / 16 := by
  change (∑ i,
      (osssCounterexampleRandomizedTreeAt osssBookCounterexampleParameter).queryProbability
          (uniformPMF Sign) i *
        productInfluence (uniformPMF Sign)
          (osssCounterexampleAt osssBookCounterexampleParameter) i) = _
  rw [Fin.sum_univ_three,
    osssCounterexampleRandomizedTreeAt_queryProbability_zero,
    osssCounterexampleRandomizedTreeAt_queryProbability_one,
    osssCounterexampleRandomizedTreeAt_queryProbability_two]
  rw [productInfluence_uniformSign_eq_influence,
    productInfluence_uniformSign_eq_influence,
    productInfluence_uniformSign_eq_influence]
  rw [influence_osssCounterexampleAt_zero,
    influence_osssCounterexampleAt_one, influence_osssCounterexampleAt_two]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold osssBookCounterexampleParameter
  nlinarith

/-- Exercise 8.47's displayed exact ratio `(130 + 20√3) / 157`. -/
theorem osssBookCounterexample_exact_ratio :
    productVariance (uniformPMF Sign) osssBookCounterexample /
        (∑ i, osssBookCounterexampleTree.queryProbability (uniformPMF Sign) i *
          productInfluence (uniformPMF Sign) osssBookCounterexample i) =
      (130 + 20 * Real.sqrt 3) / 157 := by
  rw [productVariance_osssBookCounterexample,
    osssBookCounterexample_weightedInfluenceSum]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_nonneg := Real.sqrt_nonneg 3
  have hden : (20 + 9 * Real.sqrt 3) / 16 ≠ 0 := by positivity
  field_simp [hden]
  nlinarith

/-- The optimized Figure 8.2 labels answer the final question in Exercise 8.47 affirmatively:
the ratio can be made strictly larger than the displayed book value. -/
theorem osssCounterexample_ratio_strictly_larger_than_book :
    (130 + 20 * Real.sqrt 3) / 157 <
      (42 + 2 * Real.sqrt 33) / 51 := by
  have hsqrtThree : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrtThirtyThree : (Real.sqrt 33) ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hthree : Real.sqrt 3 < (1351 : ℝ) / 780 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num)).mp
    rw [hsqrtThree]
    norm_num
  have hthirtyThree : (718 : ℝ) / 125 < Real.sqrt 33 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 33)).mp
    rw [hsqrtThirtyThree]
    norm_num
  nlinarith

end FABL
