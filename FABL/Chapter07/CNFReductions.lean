/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter04.DNFFormulas
public import FABL.Chapter07.PCPPGaps
public import FABL.Chapter07.Complexity

/-!
# Width-three CNF reductions

Book items: Exercises 7.11(a)--(b) and 7.13(a)--(c).

The finite reductions use the canonical `Literal`, `DNFTerm`, `CNFFormula`, and ordered-DAG
`BooleanCircuit` representations.  Polynomial running time is recorded only by explicit
`PolytimeMap` certificates at the binary-string boundary.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

set_option autoImplicit false

@[expose] public section

namespace FABL

/-! ## Exercise 7.11(a): the clause chain -/

private def literalHolds {n : ℕ} (assignment : {−1,1}^[n])
    (literal : Literal n) : Prop :=
  assignment literal.index = literal.required

private def literalListHolds {n : ℕ} (assignment : {−1,1}^[n])
    (literals : List (Literal n)) : Prop :=
  ∃ literal ∈ literals, literalHolds assignment literal

private def literalListsHold {n : ℕ} (assignment : {−1,1}^[n])
    (clauses : List (List (Literal n))) : Prop :=
  ∀ clause ∈ clauses, literalListHolds assignment clause

private def literalListHoldsDecision {n : ℕ} (assignment : {−1,1}^[n])
    (literals : List (Literal n)) : Bool :=
  literals.any fun literal ↦ decide (assignment literal.index = literal.required)

@[simp] private theorem literalListHoldsDecision_eq_true {n : ℕ}
    (assignment : {−1,1}^[n]) (literals : List (Literal n)) :
    literalListHoldsDecision assignment literals = true ↔
      literalListHolds assignment literals := by
  simp [literalListHoldsDecision, literalListHolds, literalHolds]

/-- The standard Tseitin chain for one clause.  The auxiliary literals are consumed from left
to right; any unused suffix is ignored. -/
def tseitinClauseChain {n : ℕ} :
    List (Literal n) → List (Literal n) → List (List (Literal n))
  | first :: second :: third :: fourth :: rest, auxiliary :: auxiliaries =>
      [first, second, auxiliary] ::
        tseitinClauseChain
          (auxiliary.negate :: third :: fourth :: rest) auxiliaries
  | literals, _ => [literals]
termination_by literals _ => literals.length

private theorem literalHolds_negate_iff_not {n : ℕ}
    (assignment : {−1,1}^[n]) (literal : Literal n) :
    literalHolds assignment literal.negate ↔ ¬ literalHolds assignment literal := by
  rcases Int.units_eq_one_or (assignment literal.index) with hx | hx <;>
    rcases Int.units_eq_one_or literal.required with hr | hr <;>
      simp [literalHolds, Literal.negate, hx, hr]

private theorem literalListHolds_of_tseitinClauseChain {n : ℕ}
    (assignment : {−1,1}^[n]) (literals auxiliaries : List (Literal n))
    (hchain : literalListsHold assignment (tseitinClauseChain literals auxiliaries)) :
    literalListHolds assignment literals := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      have hfirst : literalListHolds assignment [first, second, auxiliary] :=
        hchain _ (by simp [tseitinClauseChain])
      have hremaining : literalListsHold assignment
          (tseitinClauseChain
            (auxiliary.negate :: third :: fourth :: rest) remaining) := by
        intro clause hclause
        exact hchain clause (by simp [tseitinClauseChain, hclause])
      have htail := literalListHolds_of_tseitinClauseChain assignment
        (auxiliary.negate :: third :: fourth :: rest) remaining hremaining
      rcases htail with ⟨literal, hliteral, hholds⟩
      simp only [List.mem_cons] at hliteral
      rcases hliteral with hnegated | hthird | hfourth | hliteral
      · rcases hfirst with ⟨firstLiteral, hfirstLiteral, hfirstHolds⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirstLiteral
        rcases hfirstLiteral with hfirst | hsecond | hauxiliary
        · exact ⟨first, by simp, by simpa [hfirst] using hfirstHolds⟩
        · exact ⟨second, by simp, by simpa [hsecond] using hfirstHolds⟩
        · have hauxiliaryHolds : literalHolds assignment auxiliary := by
            simpa [hauxiliary] using hfirstHolds
          have hnegatedHolds : literalHolds assignment auxiliary.negate := by
            simpa [hnegated] using hholds
          exact ((literalHolds_negate_iff_not assignment auxiliary).mp
            hnegatedHolds hauxiliaryHolds).elim
      · exact ⟨third, by simp, by simpa [hthird] using hholds⟩
      · exact ⟨fourth, by simp, by simpa [hfourth] using hholds⟩
      · exact ⟨literal, by simp [hliteral], hholds⟩
  | first :: second :: third :: fourth :: rest, [] =>
      exact hchain _ (by simp [tseitinClauseChain])
  | [], auxiliaries =>
      exact hchain _ (by simp [tseitinClauseChain])
  | [first], auxiliaries =>
      exact hchain _ (by simp [tseitinClauseChain])
  | [first, second], auxiliaries =>
      exact hchain _ (by simp [tseitinClauseChain])
  | [first, second, third], auxiliaries =>
      exact hchain _ (by simp [tseitinClauseChain])
termination_by literals.length

private theorem tseitinStep_invariants {n : ℕ}
    (first second third fourth auxiliary : Literal n)
    (rest remaining : List (Literal n))
    (hliterals : ((first :: second :: third :: fourth :: rest).map
      Literal.index).Nodup)
    (hauxiliaries : ((auxiliary :: remaining).map Literal.index).Nodup)
    (hdisjoint : ((first :: second :: third :: fourth :: rest).map
      Literal.index).Disjoint ((auxiliary :: remaining).map Literal.index)) :
    (((auxiliary.negate :: third :: fourth :: rest).map Literal.index).Nodup) ∧
      (remaining.map Literal.index).Nodup ∧
      ((auxiliary.negate :: third :: fourth :: rest).map Literal.index).Disjoint
        (remaining.map Literal.index) := by
  have hthirdAuxiliary : third.index ≠ auxiliary.index := by
    intro heq
    have hleft : third.index ∈
        (first :: second :: third :: fourth :: rest).map Literal.index := by
      simp
    have hright : third.index ∈
        (auxiliary :: remaining).map Literal.index := by
      simp [heq]
    exact hdisjoint hleft hright
  have hfourthAuxiliary : fourth.index ≠ auxiliary.index := by
    intro heq
    have hleft : fourth.index ∈
        (first :: second :: third :: fourth :: rest).map Literal.index := by
      simp
    have hright : fourth.index ∈
        (auxiliary :: remaining).map Literal.index := by
      simp [heq]
    exact hdisjoint hleft hright
  have hauxiliaryThird : auxiliary.index ≠ third.index := hthirdAuxiliary.symm
  have hauxiliaryFourth : auxiliary.index ≠ fourth.index := hfourthAuxiliary.symm
  simp_all [List.Disjoint, Literal.negate]

/-- Every clause of a canonical Tseitin chain retains pairwise-distinct variable indices. -/
theorem tseitinClauseChain_nodupIndices {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hliterals : (literals.map Literal.index).Nodup)
    (hauxiliaries : (auxiliaries.map Literal.index).Nodup)
    (hdisjoint : (literals.map Literal.index).Disjoint
      (auxiliaries.map Literal.index)) :
    ∀ clause ∈ tseitinClauseChain literals auxiliaries,
      (clause.map Literal.index).Nodup := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      obtain ⟨hnextLiterals, hnextAuxiliaries, hnextDisjoint⟩ :=
        tseitinStep_invariants first second third fourth auxiliary rest remaining
          hliterals hauxiliaries hdisjoint
      intro clause hclause
      simp only [tseitinClauseChain, List.mem_cons] at hclause
      rcases hclause with rfl | hclause
      · simp_all [List.Disjoint]
      · apply tseitinClauseChain_nodupIndices
          (auxiliary.negate :: third :: fourth :: rest) remaining
        · exact hnextLiterals
        · exact hnextAuxiliaries
        · exact hnextDisjoint
        · exact hclause
  | first :: second :: third :: fourth :: rest, [] =>
      intro clause hclause
      have hclauseEq : clause = first :: second :: third :: fourth :: rest := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact hliterals
  | [], auxiliaries =>
      intro clause hclause
      have hclauseEq : clause = [] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact hliterals
  | [first], auxiliaries =>
      intro clause hclause
      have hclauseEq : clause = [first] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact hliterals
  | [first, second], auxiliaries =>
      intro clause hclause
      have hclauseEq : clause = [first, second] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact hliterals
  | [first, second, third], auxiliaries =>
      intro clause hclause
      have hclauseEq : clause = [first, second, third] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact hliterals

/-- Fill the auxiliary coordinates of one clause chain.  A chain bit records whether all
original literals seen so far are false. -/
private def fillTseitinClauseAux {n : ℕ} :
    List (Literal n) → List (Literal n) → {−1,1}^[n] → {−1,1}^[n]
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining, assignment =>
      let value :=
        if literalListHoldsDecision assignment [first, second]
          then -auxiliary.required else auxiliary.required
      fillTseitinClauseAux
        (auxiliary.negate :: third :: fourth :: rest) remaining
        (Function.update assignment auxiliary.index value)
  | _, _, assignment => assignment
termination_by literals _ _ => literals.length

private theorem fillTseitinClauseAux_eq_of_not_mem {n : ℕ}
    (literals auxiliaries : List (Literal n)) (assignment : {−1,1}^[n])
    (index : Fin n) (hindex : index ∉ auxiliaries.map Literal.index) :
    fillTseitinClauseAux literals auxiliaries assignment index = assignment index := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      have hne : index ≠ auxiliary.index := by
        intro heq
        exact hindex (by simp [heq])
      have hremaining : index ∉ remaining.map Literal.index := by
        intro hmem
        exact hindex (by simp [hmem])
      rw [fillTseitinClauseAux]
      rw [fillTseitinClauseAux_eq_of_not_mem
        (auxiliary.negate :: third :: fourth :: rest) remaining _ index hremaining]
      exact Function.update_of_ne hne _ _
  | first :: second :: third :: fourth :: rest, [] =>
      simp [fillTseitinClauseAux]
  | [], auxiliaries =>
      simp [fillTseitinClauseAux]
  | [first], auxiliaries =>
      simp [fillTseitinClauseAux]
  | [first, second], auxiliaries =>
      simp [fillTseitinClauseAux]
  | [first, second, third], auxiliaries =>
      simp [fillTseitinClauseAux]
termination_by literals.length

private theorem tseitinClauseChain_complete {n : ℕ}
    (literals auxiliaries : List (Literal n)) (assignment : {−1,1}^[n])
    (hliterals : (literals.map Literal.index).Nodup)
    (hauxiliaries : (auxiliaries.map Literal.index).Nodup)
    (hdisjoint : (literals.map Literal.index).Disjoint
      (auxiliaries.map Literal.index))
    (hholds : literalListHolds assignment literals) :
    literalListsHold (fillTseitinClauseAux literals auxiliaries assignment)
      (tseitinClauseChain literals auxiliaries) := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      let updated : {−1,1}^[n] :=
        Function.update assignment auxiliary.index
          (if literalListHoldsDecision assignment [first, second]
            then -auxiliary.required else auxiliary.required)
      obtain ⟨hnextLiterals, hnextAuxiliaries, hnextDisjoint⟩ :=
        tseitinStep_invariants first second third fourth auxiliary rest remaining
          hliterals hauxiliaries hdisjoint
      have hnextClause : literalListHolds updated
          (auxiliary.negate :: third :: fourth :: rest) := by
        by_cases hpair : literalListHolds assignment [first, second]
        · have hdecision :
              literalListHoldsDecision assignment [first, second] = true :=
            (literalListHoldsDecision_eq_true assignment _).2 hpair
          refine ⟨auxiliary.negate, by simp, ?_⟩
          simp [literalHolds, Literal.negate, updated, hdecision]
        · have htail : literalListHolds assignment (third :: fourth :: rest) := by
            rcases hholds with ⟨literal, hliteral, hliteralHolds⟩
            simp only [List.mem_cons] at hliteral
            rcases hliteral with hfirst | hsecond | hliteral
            · exfalso
              apply hpair
              exact ⟨first, by simp, by simpa [hfirst] using hliteralHolds⟩
            · exfalso
              apply hpair
              exact ⟨second, by simp, by simpa [hsecond] using hliteralHolds⟩
            · exact ⟨literal, by simpa only [List.mem_cons] using hliteral,
                hliteralHolds⟩
          rcases htail with ⟨literal, hliteral, hliteralHolds⟩
          have horiginal : literal ∈ first :: second :: third :: fourth :: rest := by
            simp only [List.mem_cons]
            exact Or.inr (Or.inr (by simpa only [List.mem_cons] using hliteral))
          have hnotAuxiliary : literal.index ≠ auxiliary.index := by
            intro heq
            have hleft : literal.index ∈
                (first :: second :: third :: fourth :: rest).map Literal.index :=
              List.mem_map_of_mem horiginal
            have hright : literal.index ∈
                (auxiliary :: remaining).map Literal.index := by
              simp [heq]
            exact hdisjoint hleft hright
          refine ⟨literal, by simp [hliteral], ?_⟩
          simp only [literalHolds, updated]
          rw [Function.update_of_ne hnotAuxiliary]
          exact hliteralHolds
      have hnext := tseitinClauseChain_complete
        (auxiliary.negate :: third :: fourth :: rest) remaining updated
        hnextLiterals hnextAuxiliaries hnextDisjoint hnextClause
      have hfirstClause : literalListHolds
          (fillTseitinClauseAux
            (auxiliary.negate :: third :: fourth :: rest) remaining updated)
          [first, second, auxiliary] := by
        by_cases hpair : literalListHolds assignment [first, second]
        · rcases hpair with ⟨literal, hliteral, hliteralHolds⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hliteral
          have horiginal : literal ∈ first :: second :: third :: fourth :: rest := by
            simp only [List.mem_cons]
            exact hliteral.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
          have hnotAllAuxiliaries : literal.index ∉
              (auxiliary :: remaining).map Literal.index := by
            intro hmem
            exact hdisjoint (List.mem_map_of_mem horiginal) hmem
          have hnotAuxiliary : literal.index ≠ auxiliary.index := by
            intro heq
            exact hnotAllAuxiliaries (by simp [heq])
          have hnotRemaining : literal.index ∉ remaining.map Literal.index := by
            intro hmem
            exact hnotAllAuxiliaries (by simp [hmem])
          refine ⟨literal, by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            exact hliteral.elim Or.inl (fun h ↦ Or.inr (Or.inl h)), ?_⟩
          simp only [literalHolds]
          rw [fillTseitinClauseAux_eq_of_not_mem _ remaining updated
            literal.index hnotRemaining]
          simp only [updated]
          rw [Function.update_of_ne hnotAuxiliary]
          exact hliteralHolds
        · have hdecision :
              literalListHoldsDecision assignment [first, second] = false := by
            apply Bool.eq_false_iff.mpr
            intro htrue
            exact hpair ((literalListHoldsDecision_eq_true assignment _).1 htrue)
          have hnotRemaining : auxiliary.index ∉
              remaining.map Literal.index := by
            have hauxNodup :
                (auxiliary.index :: remaining.map Literal.index).Nodup := by
              simpa only [List.map_cons] using hauxiliaries
            exact (List.nodup_cons.mp hauxNodup).1
          refine ⟨auxiliary, by simp, ?_⟩
          simp only [literalHolds]
          rw [fillTseitinClauseAux_eq_of_not_mem _ remaining updated
            auxiliary.index hnotRemaining]
          simp [updated, hdecision]
      rw [fillTseitinClauseAux]
      intro clause hclause
      simp only [tseitinClauseChain, List.mem_cons] at hclause
      rcases hclause with rfl | hclause
      · exact hfirstClause
      · exact hnext clause hclause
  | first :: second :: third :: fourth :: rest, [] =>
      simpa [fillTseitinClauseAux, tseitinClauseChain, literalListsHold] using hholds
  | [], auxiliaries =>
      simpa [fillTseitinClauseAux, tseitinClauseChain, literalListsHold] using hholds
  | [first], auxiliaries =>
      simpa [fillTseitinClauseAux, tseitinClauseChain, literalListsHold] using hholds
  | [first, second], auxiliaries =>
      simpa [fillTseitinClauseAux, tseitinClauseChain, literalListsHold] using hholds
  | [first, second, third], auxiliaries =>
      simpa [fillTseitinClauseAux, tseitinClauseChain, literalListsHold] using hholds
termination_by literals.length

private theorem length_tseitinClauseChain {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hcapacity : literals.length ≤ auxiliaries.length + 3) :
    (tseitinClauseChain literals auxiliaries).length =
      max (literals.length - 2) 1 := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      rw [tseitinClauseChain, List.length_cons,
        length_tseitinClauseChain
          (auxiliary.negate :: third :: fourth :: rest) remaining (by
            simp only [List.length_cons] at hcapacity ⊢
            omega)]
      simp only [List.length_cons]
      omega
  | first :: second :: third :: fourth :: rest, [] =>
      simp only [List.length_cons, List.length_nil] at hcapacity
      omega
  | [], auxiliaries => simp [tseitinClauseChain]
  | [first], auxiliaries => simp [tseitinClauseChain]
  | [first, second], auxiliaries => simp [tseitinClauseChain]
  | [first, second, third], auxiliaries => simp [tseitinClauseChain]
termination_by literals.length

private theorem length_le_three_of_mem_tseitinClauseChain {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hcapacity : literals.length ≤ auxiliaries.length + 3) :
    ∀ clause ∈ tseitinClauseChain literals auxiliaries, clause.length ≤ 3 := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      intro clause hclause
      simp only [tseitinClauseChain, List.mem_cons] at hclause
      rcases hclause with rfl | hclause
      · simp
      · exact length_le_three_of_mem_tseitinClauseChain
          (auxiliary.negate :: third :: fourth :: rest) remaining (by
            simp only [List.length_cons] at hcapacity ⊢
            omega) clause hclause
  | first :: second :: third :: fourth :: rest, [] =>
      simp only [List.length_cons, List.length_nil] at hcapacity
      omega
  | [], auxiliaries => simp [tseitinClauseChain]
  | [first], auxiliaries => simp [tseitinClauseChain]
  | [first, second], auxiliaries => simp [tseitinClauseChain]
  | [first, second, third], auxiliaries => simp [tseitinClauseChain]
termination_by literals.length

namespace CNFFormula

/-- A canonical CNF clause is true exactly when one of its stored literals holds. -/
theorem clauseEval_eq_neg_one_iff {n : ℕ} (clause : DNFTerm n)
    (assignment : {−1,1}^[n]) :
    clauseEval clause assignment = -1 ↔
      ∃ literal ∈ clause.literals,
        assignment literal.index = literal.required := by
  simp [clauseEval, List.any_eq_true, Literal.eval_eq_neg_one_iff]

/-- A canonical CNF is true exactly when every clause is true. -/
theorem eval_eq_neg_one_iff {n : ℕ} (formula : CNFFormula n)
    (assignment : {−1,1}^[n]) :
    formula.eval assignment = -1 ↔
      ∀ clause ∈ formula.clauses, clauseEval clause assignment = -1 := by
  simp [eval, List.all_eq_true]

end CNFFormula

/-- Lift an original literal into a variable space with a disjoint auxiliary suffix. -/
def tseitinLiftLiteral {n : ℕ} (auxiliaryCount : ℕ)
    (literal : Literal n) : Literal (n + auxiliaryCount) where
  index := Fin.castAdd auxiliaryCount literal.index
  required := literal.required

/-- Lift all literals of one original clause. -/
def tseitinLiftLiterals {n : ℕ} (auxiliaryCount : ℕ)
    (clause : DNFTerm n) : List (Literal (n + auxiliaryCount)) :=
  clause.literals.map (tseitinLiftLiteral auxiliaryCount)

/-- The dedicated auxiliary block of one clause. -/
def tseitinAuxiliaryLiterals (n clauseCount blockSize : ℕ)
    (clauseIndex : Fin clauseCount) :
    List (Literal (n + blockSize * clauseCount)) :=
  List.ofFn fun position : Fin blockSize ↦
    { index := Fin.natAdd n (finProdFinEquiv (position, clauseIndex))
      required := -1 }

@[simp] theorem length_tseitinLiftLiterals {n auxiliaryCount : ℕ}
    (clause : DNFTerm n) :
    (tseitinLiftLiterals auxiliaryCount clause).length = clause.width := by
  simp [tseitinLiftLiterals, DNFTerm.width]

@[simp] theorem length_tseitinAuxiliaryLiterals
    (n clauseCount blockSize : ℕ) (clauseIndex : Fin clauseCount) :
    (tseitinAuxiliaryLiterals n clauseCount blockSize clauseIndex).length = blockSize := by
  simp [tseitinAuxiliaryLiterals]

theorem nodupIndices_tseitinLiftLiterals {n auxiliaryCount : ℕ}
    (clause : DNFTerm n) :
    ((tseitinLiftLiterals auxiliaryCount clause).map Literal.index).Nodup := by
  simpa [tseitinLiftLiterals, tseitinLiftLiteral, List.map_map,
    Function.comp_def] using
      clause.nodupIndices.map (Fin.castAdd_injective n auxiliaryCount)

theorem nodupIndices_tseitinAuxiliaryLiterals
    (n clauseCount blockSize : ℕ) (clauseIndex : Fin clauseCount) :
    ((tseitinAuxiliaryLiterals n clauseCount blockSize clauseIndex).map
      Literal.index).Nodup := by
  simp only [tseitinAuxiliaryLiterals, List.map_ofFn]
  rw [List.nodup_ofFn]
  intro first second heq
  change Fin.natAdd n (finProdFinEquiv (first, clauseIndex)) =
    Fin.natAdd n (finProdFinEquiv (second, clauseIndex)) at heq
  have hproduct := Fin.natAdd_injective (blockSize * clauseCount) n heq
  have hpair := finProdFinEquiv.injective hproduct
  exact congrArg Prod.fst hpair

theorem disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
    {n clauseCount blockSize : ℕ} (clause : DNFTerm n)
    (clauseIndex : Fin clauseCount) :
    ((tseitinLiftLiterals (blockSize * clauseCount) clause).map
      Literal.index).Disjoint
      ((tseitinAuxiliaryLiterals n clauseCount blockSize clauseIndex).map
        Literal.index) := by
  intro index hOriginal hAuxiliary
  simp only [tseitinLiftLiterals, List.map_map, Function.comp_def,
    tseitinLiftLiteral, List.mem_map] at hOriginal
  obtain ⟨original, _horiginal, rfl⟩ := hOriginal
  simp only [tseitinAuxiliaryLiterals, List.map_ofFn, List.mem_ofFn] at hAuxiliary
  obtain ⟨position, heq⟩ := hAuxiliary
  have hsum : (finSumFinEquiv (Sum.inl original.index) :
      Fin (n + blockSize * clauseCount)) =
      finSumFinEquiv (Sum.inr (finProdFinEquiv (position, clauseIndex))) := by
    simpa using heq.symm
  cases finSumFinEquiv.injective hsum

/-- Package the literal lists of a Tseitin chain as canonical `DNFTerm` clauses. -/
def tseitinClauseTerms {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hliterals : (literals.map Literal.index).Nodup)
    (hauxiliaries : (auxiliaries.map Literal.index).Nodup)
    (hdisjoint : (literals.map Literal.index).Disjoint
      (auxiliaries.map Literal.index)) : List (DNFTerm n) :=
  List.pmap (P := fun clause ↦ (clause.map Literal.index).Nodup)
    (fun clause hnodup ↦
      { literals := clause
        nodupIndices := hnodup })
    (tseitinClauseChain literals auxiliaries)
    (tseitinClauseChain_nodupIndices literals auxiliaries
      hliterals hauxiliaries hdisjoint)

@[simp] private theorem length_tseitinClauseTerms {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hliterals hauxiliaries hdisjoint) :
    (tseitinClauseTerms literals auxiliaries
      hliterals hauxiliaries hdisjoint).length =
      (tseitinClauseChain literals auxiliaries).length := by
  simp [tseitinClauseTerms]

private theorem width_le_three_of_mem_tseitinClauseTerms {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hliterals hauxiliaries hdisjoint)
    (hcapacity : literals.length ≤ auxiliaries.length + 3)
    {term : DNFTerm n}
    (hterm : term ∈ tseitinClauseTerms literals auxiliaries
      hliterals hauxiliaries hdisjoint) :
    term.width ≤ 3 := by
  rw [tseitinClauseTerms, List.mem_pmap] at hterm
  obtain ⟨clause, hclause, hterm⟩ := hterm
  subst term
  exact length_le_three_of_mem_tseitinClauseChain
    literals auxiliaries hcapacity clause hclause

private theorem literalListsHold_iff_tseitinClauseTerms {n : ℕ}
    (literals auxiliaries : List (Literal n))
    (hliterals hauxiliaries hdisjoint) (assignment : {−1,1}^[n]) :
    literalListsHold assignment (tseitinClauseChain literals auxiliaries) ↔
      ∀ term ∈ tseitinClauseTerms literals auxiliaries
        hliterals hauxiliaries hdisjoint,
        CNFFormula.clauseEval term assignment = -1 := by
  constructor
  · intro hraw term hterm
    rw [tseitinClauseTerms, List.mem_pmap] at hterm
    obtain ⟨clause, hclause, hterm⟩ := hterm
    subst term
    rw [CNFFormula.clauseEval_eq_neg_one_iff]
    exact hraw clause hclause
  · intro hterms clause hclause
    let hnodup := tseitinClauseChain_nodupIndices literals auxiliaries
      hliterals hauxiliaries hdisjoint clause hclause
    let term : DNFTerm n := ⟨clause, hnodup⟩
    have hterm : term ∈ tseitinClauseTerms literals auxiliaries
        hliterals hauxiliaries hdisjoint := by
      rw [tseitinClauseTerms, List.mem_pmap]
      exact ⟨clause, hclause, by rfl⟩
    exact (CNFFormula.clauseEval_eq_neg_one_iff term assignment).mp
      (hterms term hterm)

/-- Clause `i` of a canonical CNF. -/
def CNFFormula.clauseAt {n : ℕ} (formula : CNFFormula n)
    (i : Fin formula.size) : DNFTerm n :=
  formula.clauses.get ⟨i.1, i.2⟩

@[simp] theorem CNFFormula.clauseAt_mem {n : ℕ} (formula : CNFFormula n)
    (i : Fin formula.size) : formula.clauseAt i ∈ formula.clauses := by
  simp [CNFFormula.clauseAt]

/-- The chain of canonical width-three clauses replacing one input clause. -/
def widthThreeTseitinClauseBlock {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (i : Fin formula.size) :
    List (DNFTerm (n + (width - 3) * formula.size)) :=
  let lifted := tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i)
  let auxiliaries := tseitinAuxiliaryLiterals n formula.size (width - 3) i
  tseitinClauseTerms lifted auxiliaries
    (nodupIndices_tseitinLiftLiterals (formula.clauseAt i))
    (nodupIndices_tseitinAuxiliaryLiterals n formula.size (width - 3) i)
    (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals (formula.clauseAt i) i)

/-- Number of auxiliary coordinates in the canonical clause-chain construction. -/
abbrev widthThreeTseitinAuxiliaryCount {n : ℕ} (formula : CNFFormula n) (width : ℕ) : ℕ :=
  (width - 3) * formula.size

/-- O'Donnell, Exercise 7.11(a): the canonical width-three Tseitin extension.  Clause `i`
receives its own block of `width - 3` auxiliary variables. -/
def widthThreeTseitin {n : ℕ} (formula : CNFFormula n) (width : ℕ) :
    CNFFormula (n + (width - 3) * formula.size) where
  clauses := (List.ofFn fun i : Fin formula.size ↦
    widthThreeTseitinClauseBlock formula width i).flatten

private theorem length_flatten_le_mul {A : Type*} (lists : List (List A)) (bound : ℕ)
    (hbound : ∀ list ∈ lists, list.length ≤ bound) :
    lists.flatten.length ≤ bound * lists.length := by
  induction lists with
  | nil => simp
  | cons list lists ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      have hlist := hbound list (by simp)
      have hlists : ∀ other ∈ lists, other.length ≤ bound := by
        intro other hother
        exact hbound other (by simp [hother])
      have := ih hlists
      calc
        list.length + lists.flatten.length ≤ bound + bound * lists.length :=
          Nat.add_le_add hlist this
        _ = bound * (lists.length + 1) := by
          simp [Nat.mul_add, Nat.add_comm]

private theorem length_widthThreeTseitinClauseBlock_le {n : ℕ}
    (formula : CNFFormula n) {width : ℕ} (hwidth : 3 ≤ width)
    (hformula : formula.width ≤ width) (i : Fin formula.size) :
    (widthThreeTseitinClauseBlock formula width i).length ≤ width - 2 := by
  have hclause : (formula.clauseAt i).width ≤ width :=
    (DNFFormula.width_le_of_mem (CNFFormula.switchAndOr formula)
      (formula.clauseAt_mem i)).trans hformula
  rw [widthThreeTseitinClauseBlock, length_tseitinClauseTerms,
    length_tseitinClauseChain]
  · rw [length_tseitinLiftLiterals]
    omega
  · rw [length_tseitinLiftLiterals, length_tseitinAuxiliaryLiterals]
    omega

/-- Exercise 7.11(a), exact size bound: at most `(width - 2) * size` clauses. -/
theorem widthThreeTseitin_size_le {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} (hwidth : 3 ≤ width) (hformula : formula.width ≤ width) :
    (widthThreeTseitin formula width).size ≤
      (width - 2) * formula.size := by
  have hbound : ∀ block ∈
      (List.ofFn fun i : Fin formula.size ↦
        widthThreeTseitinClauseBlock formula width i),
      block.length ≤ width - 2 := by
    intro block hblock
    rw [List.mem_ofFn] at hblock
    obtain ⟨i, rfl⟩ := hblock
    exact length_widthThreeTseitinClauseBlock_le formula hwidth hformula i
  have h := length_flatten_le_mul
    (List.ofFn fun i : Fin formula.size ↦
      widthThreeTseitinClauseBlock formula width i) (width - 2) hbound
  simpa [widthThreeTseitin, CNFFormula.size] using h

/-- Exercise 7.11(a), exact auxiliary-variable count, strengthening the book's upper bound. -/
theorem widthThreeTseitin_auxiliaryCount_eq {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} :
    widthThreeTseitinAuxiliaryCount formula width =
      (width - 3) * formula.size :=
  rfl

/-- Exercise 7.11(a), width bound: every generated clause has width at most three. -/
theorem widthThreeTseitin_width_le {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} (hwidth : 3 ≤ width) (hformula : formula.width ≤ width) :
    (widthThreeTseitin formula width).width ≤ 3 := by
  rw [CNFFormula.width, DNFFormula.width_le_iff]
  intro term hterm
  simp only [widthThreeTseitin, List.mem_flatten, List.mem_ofFn] at hterm
  obtain ⟨block, ⟨i, rfl⟩, hterm⟩ := hterm
  have hterm' : term ∈ tseitinClauseTerms
      (tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i))
      (tseitinAuxiliaryLiterals n formula.size (width - 3) i)
      (nodupIndices_tseitinLiftLiterals (formula.clauseAt i))
      (nodupIndices_tseitinAuxiliaryLiterals n formula.size (width - 3) i)
      (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
        (formula.clauseAt i) i) := by
    simpa [widthThreeTseitinClauseBlock] using hterm
  apply width_le_three_of_mem_tseitinClauseTerms _ _ _ _ _ _ hterm'
  rw [length_tseitinLiftLiterals, length_tseitinAuxiliaryLiterals]
  have hclause : (formula.clauseAt i).width ≤ width :=
    (DNFFormula.width_le_of_mem (CNFFormula.switchAndOr formula)
      (formula.clauseAt_mem i)).trans hformula
  omega

/-- Restrict an assignment on original plus auxiliary variables to the original coordinates. -/
def restrictCNFAssignment {n auxiliaryCount : ℕ}
    (assignment : {−1,1}^[n + auxiliaryCount]) : {−1,1}^[n] :=
  fun i ↦ assignment (Fin.castAdd auxiliaryCount i)

/-- Combine an original assignment and an auxiliary assignment along the canonical sum of
coordinate ranges. -/
def extendCNFAssignment {n auxiliaryCount : ℕ}
    (assignment : {−1,1}^[n]) (auxiliaries : {−1,1}^[auxiliaryCount]) :
    {−1,1}^[n + auxiliaryCount] :=
  Sum.elim assignment auxiliaries ∘ finSumFinEquiv.symm

@[simp] theorem extendCNFAssignment_castAdd {n auxiliaryCount : ℕ}
    (assignment : {−1,1}^[n]) (auxiliaries : {−1,1}^[auxiliaryCount])
    (i : Fin n) :
    extendCNFAssignment assignment auxiliaries (Fin.castAdd auxiliaryCount i) =
      assignment i := by
  simp [extendCNFAssignment]

@[simp] theorem extendCNFAssignment_natAdd {n auxiliaryCount : ℕ}
    (assignment : {−1,1}^[n]) (auxiliaries : {−1,1}^[auxiliaryCount])
    (i : Fin auxiliaryCount) :
    extendCNFAssignment assignment auxiliaries (Fin.natAdd n i) = auxiliaries i := by
  simp [extendCNFAssignment]

@[simp] theorem restrict_extendCNFAssignment {n auxiliaryCount : ℕ}
    (assignment : {−1,1}^[n]) (auxiliaries : {−1,1}^[auxiliaryCount]) :
    restrictCNFAssignment (extendCNFAssignment assignment auxiliaries) = assignment := by
  funext i
  simp [restrictCNFAssignment]

private theorem clauseAt_true_of_widthThreeTseitinClauseBlock_true {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (i : Fin formula.size)
    (assignment : {−1,1}^[n + (width - 3) * formula.size])
    (hblock : ∀ term ∈ widthThreeTseitinClauseBlock formula width i,
      CNFFormula.clauseEval term assignment = -1) :
    CNFFormula.clauseEval (formula.clauseAt i)
      (restrictCNFAssignment assignment) = -1 := by
  let lifted := tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i)
  let auxiliaries := tseitinAuxiliaryLiterals n formula.size (width - 3) i
  have hraw : literalListsHold assignment (tseitinClauseChain lifted auxiliaries) := by
    apply (literalListsHold_iff_tseitinClauseTerms lifted auxiliaries
      (nodupIndices_tseitinLiftLiterals (formula.clauseAt i))
      (nodupIndices_tseitinAuxiliaryLiterals n formula.size (width - 3) i)
      (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
        (formula.clauseAt i) i) assignment).2
    simpa [widthThreeTseitinClauseBlock, lifted, auxiliaries] using hblock
  have hlifted := literalListHolds_of_tseitinClauseChain
    assignment lifted auxiliaries hraw
  rw [CNFFormula.clauseEval_eq_neg_one_iff]
  rcases hlifted with ⟨literal, hliteral, hliteralHolds⟩
  simp only [lifted, tseitinLiftLiterals, List.mem_map] at hliteral
  obtain ⟨original, horiginal, rfl⟩ := hliteral
  exact ⟨original, horiginal, by
    simpa [literalHolds, tseitinLiftLiteral, restrictCNFAssignment] using
      hliteralHolds⟩

/-- Exercise 7.11(a), soundness direction: no auxiliary assignment can satisfy the extension
when the original assignment falsifies the input CNF. -/
theorem widthThreeTseitin_sound {n : ℕ} (formula : CNFFormula n) (width : ℕ)
    (assignment : {−1,1}^[n + (width - 3) * formula.size])
    (houtput : (widthThreeTseitin formula width).eval assignment = -1) :
    formula.eval (restrictCNFAssignment assignment) = -1 := by
  rw [CNFFormula.eval_eq_neg_one_iff] at houtput ⊢
  intro clause hclause
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hclause
  let clauseIndex : Fin formula.size :=
    ⟨i.1, i.2⟩
  have hclauseAt : formula.clauseAt clauseIndex = clause := by
    simpa [CNFFormula.clauseAt, clauseIndex] using hi
  rw [← hclauseAt]
  apply clauseAt_true_of_widthThreeTseitinClauseBlock_true
  intro term hterm
  apply houtput term
  simp only [widthThreeTseitin, List.mem_flatten, List.mem_ofFn]
  exact ⟨widthThreeTseitinClauseBlock formula width clauseIndex,
    ⟨clauseIndex, rfl⟩, hterm⟩

private theorem index_mem_original_or_auxiliary_of_mem_tseitinClauseChain {n : ℕ}
    (literals auxiliaries : List (Literal n))
    {clause : List (Literal n)}
    (hclause : clause ∈ tseitinClauseChain literals auxiliaries)
    {literal : Literal n} (hliteral : literal ∈ clause) :
    literal.index ∈ literals.map Literal.index ∨
      literal.index ∈ auxiliaries.map Literal.index := by
  match literals, auxiliaries with
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining =>
      simp only [tseitinClauseChain, List.mem_cons] at hclause
      rcases hclause with rfl | hclause
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hliteral
        rcases hliteral with hfirst | hsecond | hauxiliary
        · left
          simp [hfirst]
        · left
          simp [hsecond]
        · right
          simp [hauxiliary]
      · have hrecursive :=
          index_mem_original_or_auxiliary_of_mem_tseitinClauseChain
            (auxiliary.negate :: third :: fourth :: rest) remaining
            hclause hliteral
        rcases hrecursive with hrecursive | hrecursive
        · simp only [List.map_cons, List.mem_cons, Literal.negate] at hrecursive
          rcases hrecursive with hauxiliary | htail
          · right
            simp [hauxiliary]
          · left
            simp only [List.map_cons, List.mem_cons]
            exact Or.inr (Or.inr htail)
        · right
          simp [hrecursive]
  | first :: second :: third :: fourth :: rest, [] =>
      have hclauseEq : clause = first :: second :: third :: fourth :: rest := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact Or.inl (List.mem_map_of_mem hliteral)
  | [], auxiliaries =>
      have hclauseEq : clause = [] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      simp at hliteral
  | [first], auxiliaries =>
      have hclauseEq : clause = [first] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact Or.inl (List.mem_map_of_mem hliteral)
  | [first, second], auxiliaries =>
      have hclauseEq : clause = [first, second] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact Or.inl (List.mem_map_of_mem hliteral)
  | [first, second, third], auxiliaries =>
      have hclauseEq : clause = [first, second, third] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      exact Or.inl (List.mem_map_of_mem hliteral)
termination_by literals.length

private def widthThreeTseitinBaseAssignment {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (assignment : {−1,1}^[n]) :
    {−1,1}^[n + (width - 3) * formula.size] :=
  extendCNFAssignment assignment fun _ ↦ 1

private def widthThreeTseitinLocalAssignment {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (assignment : {−1,1}^[n])
    (i : Fin formula.size) : {−1,1}^[n + (width - 3) * formula.size] :=
  fillTseitinClauseAux
    (tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i))
    (tseitinAuxiliaryLiterals n formula.size (width - 3) i)
    (widthThreeTseitinBaseAssignment formula width assignment)

private def widthThreeTseitinProof {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (assignment : {−1,1}^[n]) :
    {−1,1}^[(width - 3) * formula.size] :=
  fun auxiliaryIndex ↦
    let positionClause := finProdFinEquiv.symm auxiliaryIndex
    widthThreeTseitinLocalAssignment formula width assignment positionClause.2
      (Fin.natAdd n auxiliaryIndex)

private def widthThreeTseitinCompletedAssignment {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (assignment : {−1,1}^[n]) :
    {−1,1}^[n + (width - 3) * formula.size] :=
  extendCNFAssignment assignment (widthThreeTseitinProof formula width assignment)

private theorem widthThreeTseitinCompletedAssignment_eq_local_of_mem_chain {n : ℕ}
    (formula : CNFFormula n) (width : ℕ) (assignment : {−1,1}^[n])
    (i : Fin formula.size) {clause : List (Literal (n + (width - 3) * formula.size))}
    (hclause : clause ∈ tseitinClauseChain
      (tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i))
      (tseitinAuxiliaryLiterals n formula.size (width - 3) i))
    {literal : Literal (n + (width - 3) * formula.size)}
    (hliteral : literal ∈ clause) :
    widthThreeTseitinCompletedAssignment formula width assignment literal.index =
      widthThreeTseitinLocalAssignment formula width assignment i literal.index := by
  have hindex := index_mem_original_or_auxiliary_of_mem_tseitinClauseChain
    (tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i))
    (tseitinAuxiliaryLiterals n formula.size (width - 3) i)
    hclause hliteral
  rcases hindex with horiginal | hauxiliary
  · simp only [tseitinLiftLiterals, List.map_map, Function.comp_def,
      tseitinLiftLiteral, List.mem_map] at horiginal
    obtain ⟨original, _horiginal, hindex⟩ := horiginal
    have hnotAuxiliary : Fin.castAdd ((width - 3) * formula.size) original.index ∉
        (tseitinAuxiliaryLiterals n formula.size (width - 3) i).map
          Literal.index := by
      intro hmem
      exact (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
        (formula.clauseAt i) i)
        (by
          simp only [tseitinLiftLiterals, List.map_map, Function.comp_def,
            tseitinLiftLiteral, List.mem_map]
          exact ⟨original, _horiginal, rfl⟩)
        hmem
    rw [← hindex]
    simp only [widthThreeTseitinCompletedAssignment,
      extendCNFAssignment_castAdd]
    unfold widthThreeTseitinLocalAssignment
    rw [fillTseitinClauseAux_eq_of_not_mem _ _ _ _ hnotAuxiliary]
    simp [widthThreeTseitinBaseAssignment]
  · simp only [tseitinAuxiliaryLiterals, List.map_ofFn, List.mem_ofFn] at hauxiliary
    obtain ⟨position, hindex⟩ := hauxiliary
    rw [← hindex]
    simp [widthThreeTseitinCompletedAssignment, widthThreeTseitinProof,
      widthThreeTseitinLocalAssignment]

/-- Exercise 7.11(a), completeness direction: every satisfying original assignment extends to
a satisfying assignment of the width-three Tseitin formula. -/
theorem widthThreeTseitin_complete {n : ℕ} (formula : CNFFormula n) (width : ℕ)
    (assignment : {−1,1}^[n]) (hinput : formula.eval assignment = -1) :
    ∃ proof : {−1,1}^[(width - 3) * formula.size],
      (widthThreeTseitin formula width).eval
        (extendCNFAssignment assignment proof) = -1 := by
  refine ⟨widthThreeTseitinProof formula width assignment, ?_⟩
  change (widthThreeTseitin formula width).eval
    (widthThreeTseitinCompletedAssignment formula width assignment) = -1
  rw [CNFFormula.eval_eq_neg_one_iff]
  intro term hterm
  simp only [widthThreeTseitin, List.mem_flatten, List.mem_ofFn] at hterm
  obtain ⟨block, ⟨i, rfl⟩, hterm⟩ := hterm
  have hinputClauses := (CNFFormula.eval_eq_neg_one_iff formula assignment).mp hinput
  have hinputClause := hinputClauses (formula.clauseAt i) (formula.clauseAt_mem i)
  rw [CNFFormula.clauseEval_eq_neg_one_iff] at hinputClause
  let lifted := tseitinLiftLiterals ((width - 3) * formula.size) (formula.clauseAt i)
  let auxiliaries := tseitinAuxiliaryLiterals n formula.size (width - 3) i
  let base := widthThreeTseitinBaseAssignment formula width assignment
  have hlifted : literalListHolds base lifted := by
    rcases hinputClause with ⟨literal, hliteral, hliteralHolds⟩
    refine ⟨tseitinLiftLiteral ((width - 3) * formula.size) literal, ?_, ?_⟩
    · exact List.mem_map_of_mem hliteral
    · simpa [literalHolds, lifted, base, widthThreeTseitinBaseAssignment,
        tseitinLiftLiteral] using hliteralHolds
  have hlocalRaw := tseitinClauseChain_complete lifted auxiliaries base
    (nodupIndices_tseitinLiftLiterals (formula.clauseAt i))
    (nodupIndices_tseitinAuxiliaryLiterals n formula.size (width - 3) i)
    (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
      (formula.clauseAt i) i) hlifted
  have hglobalRaw : literalListsHold
      (widthThreeTseitinCompletedAssignment formula width assignment)
      (tseitinClauseChain lifted auxiliaries) := by
    intro clause hclause
    rcases hlocalRaw clause hclause with ⟨literal, hliteral, hliteralHolds⟩
    refine ⟨literal, hliteral, ?_⟩
    change widthThreeTseitinCompletedAssignment formula width assignment
        literal.index = literal.required
    change widthThreeTseitinLocalAssignment formula width assignment i
        literal.index = literal.required at hliteralHolds
    rw [widthThreeTseitinCompletedAssignment_eq_local_of_mem_chain
      formula width assignment i hclause hliteral]
    exact hliteralHolds
  have hblock := (literalListsHold_iff_tseitinClauseTerms lifted auxiliaries
    (nodupIndices_tseitinLiftLiterals (formula.clauseAt i))
    (nodupIndices_tseitinAuxiliaryLiterals n formula.size (width - 3) i)
    (disjoint_tseitinLiftLiterals_tseitinAuxiliaryLiterals
      (formula.clauseAt i) i)
    (widthThreeTseitinCompletedAssignment formula width assignment)).mp hglobalRaw
  exact hblock term (by
    simpa [widthThreeTseitinClauseBlock, lifted, auxiliaries] using hterm)

/-- O'Donnell, Exercise 7.11(a), exact equisatisfiability over each original assignment. -/
theorem widthThreeTseitin_eval_iff_exists {n : ℕ} (formula : CNFFormula n)
    (width : ℕ) (assignment : {−1,1}^[n]) :
    formula.eval assignment = -1 ↔
      ∃ proof : {−1,1}^[(width - 3) * formula.size],
        (widthThreeTseitin formula width).eval
          (extendCNFAssignment assignment proof) = -1 := by
  constructor
  · exact widthThreeTseitin_complete formula width assignment
  · rintro ⟨proof, hproof⟩
    have hsound := widthThreeTseitin_sound formula width
      (extendCNFAssignment assignment proof) hproof
    simpa [restrictCNFAssignment] using hsound

/-! ## Exercise 7.11(b): padding to exactly three literals -/

/-- A canonical clause containing exactly three literals. -/
def DNFTerm.ofThree {n : ℕ} (first second third : Literal n)
    (hFirstSecond : first.index ≠ second.index)
    (hFirstThird : first.index ≠ third.index)
    (hSecondThird : second.index ≠ third.index) : DNFTerm n where
  literals := [first, second, third]
  nodupIndices := by
    simp [hFirstSecond, hFirstThird, hSecondThird]

/-- One of three global padding variables appended to a canonical CNF. -/
def exactlyThreePaddingLiteral (n : ℕ) (i : Fin 3) (required : Sign) :
    Literal (n + 3) where
  index := Fin.natAdd n i
  required := required

theorem exactlyThreePaddingLiteral_index_ne {n : ℕ} {first second : Fin 3}
    (h : first ≠ second) (firstSign secondSign : Sign) :
    (exactlyThreePaddingLiteral n first firstSign).index ≠
      (exactlyThreePaddingLiteral n second secondSign).index := by
  intro heq
  exact h (Fin.natAdd_injective 3 n heq)

theorem tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral
    {n : ℕ} (literal : Literal n) (i : Fin 3) (required : Sign) :
    (tseitinLiftLiteral 3 literal).index ≠
      (exactlyThreePaddingLiteral n i required).index := by
  intro heq
  have hsum : (finSumFinEquiv (Sum.inl literal.index) : Fin (n + 3)) =
      finSumFinEquiv (Sum.inr i) := by
    simpa [tseitinLiftLiteral, exactlyThreePaddingLiteral] using heq
  cases finSumFinEquiv.injective hsum

/-- Replace one clause of width at most three by clauses containing exactly three distinct
literals.  Three global padding variables handle the empty-clause case without an assumption. -/
def exactlyThreePadClause {n : ℕ} (clause : DNFTerm n) :
    List (DNFTerm (n + 3)) :=
  match h : clause.literals with
  | [] =>
      [DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 1)
          (exactlyThreePaddingLiteral n 2 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 1)
          (exactlyThreePaddingLiteral n 2 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 (-1))
          (exactlyThreePaddingLiteral n 2 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 (-1))
          (exactlyThreePaddingLiteral n 2 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 1)
          (exactlyThreePaddingLiteral n 2 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 1)
          (exactlyThreePaddingLiteral n 2 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 (-1))
          (exactlyThreePaddingLiteral n 2 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 (-1))
          (exactlyThreePaddingLiteral n 2 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)]
  | [first] =>
      [DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 1)
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 1)
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 1 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (exactlyThreePaddingLiteral n 0 1)
          (exactlyThreePaddingLiteral n 1 (-1))
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 1)
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 1 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 1)
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 (-1))
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 1 1)
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _),
        DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (exactlyThreePaddingLiteral n 0 (-1))
          (exactlyThreePaddingLiteral n 1 (-1))
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 (-1))
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 1 (-1))
          (exactlyThreePaddingLiteral_index_ne (by decide) _ _)]
  | [first, second] =>
      have hFirstSecond : first.index ≠ second.index := by
        have hnodup := clause.nodupIndices
        rw [h] at hnodup
        simpa using hnodup
      have hLifted : (tseitinLiftLiteral 3 first).index ≠
          (tseitinLiftLiteral 3 second).index := by
        intro heq
        exact hFirstSecond (Fin.castAdd_injective n 3 heq)
      [DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (tseitinLiftLiteral 3 second)
          (exactlyThreePaddingLiteral n 0 1)
          hLifted
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 1)
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral second 0 1),
        DNFTerm.ofThree
          (tseitinLiftLiteral 3 first)
          (tseitinLiftLiteral 3 second)
          (exactlyThreePaddingLiteral n 0 (-1))
          hLifted
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral first 0 (-1))
          (tseitinLiftLiteral_index_ne_exactlyThreePaddingLiteral second 0 (-1))]
  | [first, second, third] =>
      have hFirstSecond : first.index ≠ second.index := by
        intro heq
        have hnodup := clause.nodupIndices
        rw [h] at hnodup
        simp [heq] at hnodup
      have hFirstThird : first.index ≠ third.index := by
        intro heq
        have hnodup := clause.nodupIndices
        rw [h] at hnodup
        simp [heq] at hnodup
      have hSecondThird : second.index ≠ third.index := by
        intro heq
        have hnodup := clause.nodupIndices
        rw [h] at hnodup
        simp [heq] at hnodup
      [DNFTerm.ofThree
        (tseitinLiftLiteral 3 first)
        (tseitinLiftLiteral 3 second)
        (tseitinLiftLiteral 3 third)
        (fun heq ↦ hFirstSecond (Fin.castAdd_injective n 3 heq))
        (fun heq ↦ hFirstThird (Fin.castAdd_injective n 3 heq))
        (fun heq ↦ hSecondThird (Fin.castAdd_injective n 3 heq))]
  | _ => []

/-- Every clause produced by exact-three padding has exactly three literals, provided the input
clause has width at most three. -/
theorem exactlyThreePadClause_width_eq_three {n : ℕ} (clause : DNFTerm n)
    (hwidth : clause.width ≤ 3) {padded : DNFTerm (n + 3)}
    (hpadded : padded ∈ exactlyThreePadClause clause) :
    padded.width = 3 := by
  rcases clause with ⟨literals, hnodup⟩
  match literals with
  | [] =>
      simp only [exactlyThreePadClause, List.mem_cons, List.not_mem_nil,
        or_false] at hpadded
      rcases hpadded with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | [first] =>
      simp only [exactlyThreePadClause, List.mem_cons, List.not_mem_nil,
        or_false] at hpadded
      rcases hpadded with rfl | rfl | rfl | rfl <;> rfl
  | [first, second] =>
      simp only [exactlyThreePadClause, List.mem_cons, List.not_mem_nil,
        or_false] at hpadded
      rcases hpadded with rfl | rfl <;> rfl
  | [first, second, third] =>
      simp only [exactlyThreePadClause, List.mem_singleton] at hpadded
      subst padded
      rfl
  | first :: second :: third :: fourth :: rest =>
      change (first :: second :: third :: fourth :: rest).length ≤ 3 at hwidth
      simp only [List.length_cons] at hwidth
      omega

/-- Padding one width-three clause creates at most eight exact-three clauses. -/
theorem exactlyThreePadClause_length_le_eight {n : ℕ} (clause : DNFTerm n) :
    (exactlyThreePadClause clause).length ≤ 8 := by
  rcases clause with ⟨literals, hnodup⟩
  match literals with
  | [] => simp [exactlyThreePadClause]
  | [first] => simp [exactlyThreePadClause]
  | [first, second] => simp [exactlyThreePadClause]
  | [first, second, third] => simp [exactlyThreePadClause]
  | first :: second :: third :: fourth :: rest => simp [exactlyThreePadClause]

private theorem exactlyThreePadClause_eval_iff {n : ℕ} (clause : DNFTerm n)
    (hwidth : clause.width ≤ 3) (assignment : {−1,1}^[n + 3]) :
    (∀ padded ∈ exactlyThreePadClause clause,
        CNFFormula.clauseEval padded assignment = -1) ↔
      CNFFormula.clauseEval clause (restrictCNFAssignment assignment) = -1 := by
  rcases clause with ⟨literals, hnodup⟩
  match literals with
  | [] =>
      rcases Int.units_eq_one_or (assignment (Fin.natAdd n (0 : Fin 3))) with hzero | hzero <;>
        rcases Int.units_eq_one_or (assignment (Fin.natAdd n (1 : Fin 3))) with hone | hone <;>
          rcases Int.units_eq_one_or (assignment (Fin.natAdd n (2 : Fin 3))) with htwo | htwo <;>
            simp [exactlyThreePadClause, CNFFormula.clauseEval_eq_neg_one_iff,
              DNFTerm.ofThree, exactlyThreePaddingLiteral, hzero, hone, htwo]
  | [first] =>
      rcases Int.units_eq_one_or (assignment (Fin.natAdd n (0 : Fin 3))) with hzero | hzero <;>
        rcases Int.units_eq_one_or (assignment (Fin.natAdd n (1 : Fin 3))) with hone | hone <;>
          simp [exactlyThreePadClause, CNFFormula.clauseEval_eq_neg_one_iff,
            DNFTerm.ofThree, exactlyThreePaddingLiteral, tseitinLiftLiteral,
            restrictCNFAssignment, hzero, hone]
  | [first, second] =>
      rcases Int.units_eq_one_or (assignment (Fin.natAdd n (0 : Fin 3))) with hzero | hzero <;>
        simp [exactlyThreePadClause, CNFFormula.clauseEval_eq_neg_one_iff,
          DNFTerm.ofThree, exactlyThreePaddingLiteral, tseitinLiftLiteral,
          restrictCNFAssignment, hzero]
  | [first, second, third] =>
      simp [exactlyThreePadClause, CNFFormula.clauseEval_eq_neg_one_iff,
        DNFTerm.ofThree, tseitinLiftLiteral, restrictCNFAssignment]
  | first :: second :: third :: fourth :: rest =>
      change (first :: second :: third :: fourth :: rest).length ≤ 3 at hwidth
      simp only [List.length_cons] at hwidth
      omega

/-- Exercise 7.11(b): pad every width-at-most-three clause to clauses with exactly three
distinct literals. Three padding coordinates cover unit, binary, and empty clauses uniformly. -/
def exactlyThreeCNF {n : ℕ} (formula : CNFFormula n) : CNFFormula (n + 3) where
  clauses := formula.clauses.flatMap exactlyThreePadClause

/-- Exercise 7.11(b), exact-width guarantee for every output clause. -/
theorem exactlyThreeCNF_clause_width_eq_three {n : ℕ} (formula : CNFFormula n)
    (hwidth : formula.width ≤ 3) {clause : DNFTerm (n + 3)}
    (hclause : clause ∈ (exactlyThreeCNF formula).clauses) :
    clause.width = 3 := by
  simp only [exactlyThreeCNF, List.mem_flatMap] at hclause
  obtain ⟨original, horiginal, hclause⟩ := hclause
  exact exactlyThreePadClause_width_eq_three original
    ((DNFFormula.width_le_of_mem (CNFFormula.switchAndOr formula) horiginal).trans hwidth)
    hclause

private theorem length_bind_exactlyThreePadClause_le {n : ℕ}
    (clauses : List (DNFTerm n)) :
    (clauses.flatMap exactlyThreePadClause).length ≤ 8 * clauses.length := by
  induction clauses with
  | nil => simp
  | cons clause clauses ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hclause := exactlyThreePadClause_length_le_eight clause
      omega

/-- Exercise 7.11(b), linear size bound: exact-three padding creates at most eight clauses per
input clause. -/
theorem exactlyThreeCNF_size_le {n : ℕ} (formula : CNFFormula n) :
    (exactlyThreeCNF formula).size ≤ 8 * formula.size := by
  exact length_bind_exactlyThreePadClause_le formula.clauses

/-- Exercise 7.11(b), soundness and completeness over each fixed original assignment. -/
theorem exactlyThreeCNF_eval_iff {n : ℕ} (formula : CNFFormula n)
    (hwidth : formula.width ≤ 3) (assignment : {−1,1}^[n + 3]) :
    (exactlyThreeCNF formula).eval assignment = -1 ↔
      formula.eval (restrictCNFAssignment assignment) = -1 := by
  rw [CNFFormula.eval_eq_neg_one_iff, CNFFormula.eval_eq_neg_one_iff]
  constructor
  · intro hpadded original horiginal
    apply (exactlyThreePadClause_eval_iff original
      ((DNFFormula.width_le_of_mem (CNFFormula.switchAndOr formula) horiginal).trans hwidth)
      assignment).1
    intro padded hpaddedMem
    exact hpadded padded (by
      simp only [exactlyThreeCNF, List.mem_flatMap]
      exact ⟨original, horiginal, hpaddedMem⟩)
  · intro horiginal padded hpadded
    simp only [exactlyThreeCNF, List.mem_flatMap] at hpadded
    obtain ⟨original, horiginalMem, hpaddedMem⟩ := hpadded
    have horiginal := horiginal original horiginalMem
    exact ((exactlyThreePadClause_eval_iff original
      ((DNFFormula.width_le_of_mem (CNFFormula.switchAndOr formula) horiginalMem).trans hwidth)
      assignment).2 horiginal) padded hpaddedMem

/-- The complete Exercise 7.11 reduction: clause chaining followed by exact-three padding. -/
def exactlyThreeTseitin {n : ℕ} (formula : CNFFormula n) (width : ℕ) :
    CNFFormula (n + (width - 3) * formula.size + 3) :=
  exactlyThreeCNF (widthThreeTseitin formula width)

/-- Exercise 7.11(a)--(b), every clause of the final formula has exactly three literals. -/
theorem exactlyThreeTseitin_clause_width_eq_three {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} (hwidth : 3 ≤ width) (hformula : formula.width ≤ width)
    {clause : DNFTerm (n + (width - 3) * formula.size + 3)}
    (hclause : clause ∈ (exactlyThreeTseitin formula width).clauses) :
    clause.width = 3 :=
  exactlyThreeCNF_clause_width_eq_three (widthThreeTseitin formula width)
    (widthThreeTseitin_width_le formula hwidth hformula) hclause

/-- Exercise 7.11(a)--(b), the composed exact clause bound. -/
theorem exactlyThreeTseitin_size_le {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} (hwidth : 3 ≤ width) (hformula : formula.width ≤ width) :
    (exactlyThreeTseitin formula width).size ≤
      8 * ((width - 2) * formula.size) :=
  (exactlyThreeCNF_size_le (widthThreeTseitin formula width)).trans
    (Nat.mul_le_mul_left 8 (widthThreeTseitin_size_le formula hwidth hformula))

/-- Exercise 7.11(a)--(b), per-assignment equisatisfiability with the exact chain and padding
auxiliary spaces exposed separately. -/
theorem exactlyThreeTseitin_eval_iff_exists {n : ℕ} (formula : CNFFormula n)
    {width : ℕ} (hwidth : 3 ≤ width) (hformula : formula.width ≤ width)
    (assignment : {−1,1}^[n]) :
    formula.eval assignment = -1 ↔
      ∃ chainProof : {−1,1}^[(width - 3) * formula.size],
        ∃ paddingProof : {−1,1}^[3],
          (exactlyThreeTseitin formula width).eval
            (extendCNFAssignment
              (extendCNFAssignment assignment chainProof) paddingProof) = -1 := by
  rw [widthThreeTseitin_eval_iff_exists]
  constructor
  · rintro ⟨chainProof, hchain⟩
    refine ⟨chainProof, fun _ ↦ 1, ?_⟩
    exact (exactlyThreeCNF_eval_iff (widthThreeTseitin formula width)
      (widthThreeTseitin_width_le formula hwidth hformula) _).2 (by
        simpa using hchain)
  · rintro ⟨chainProof, paddingProof, hpadded⟩
    refine ⟨chainProof, ?_⟩
    have := (exactlyThreeCNF_eval_iff (widthThreeTseitin formula width)
      (widthThreeTseitin_width_le formula hwidth hformula) _).1 hpadded
    simpa using this

/-! ## Exercise 7.13: circuits to width-three CNF -/

/-- A one-literal canonical clause. -/
def DNFTerm.ofOne {n : ℕ} (literal : Literal n) : DNFTerm n where
  literals := [literal]
  nodupIndices := by simp

/-- A two-literal canonical clause. -/
def DNFTerm.ofTwo {n : ℕ} (first second : Literal n)
    (hFirstSecond : first.index ≠ second.index) : DNFTerm n where
  literals := [first, second]
  nodupIndices := by simp [hFirstSecond]

/-- The book's sign representation of a Boolean value. -/
def signOfBool : Bool → Sign
  | false => 1
  | true => -1

/-- Read a Boolean value from the book's sign representation. -/
def boolOfSign (value : Sign) : Bool :=
  decide (value = -1)

@[simp] theorem boolOfSign_signOfBool (value : Bool) :
    boolOfSign (signOfBool value) = value := by
  cases value <;> simp [boolOfSign, signOfBool]

namespace BooleanCircuit

variable {n : ℕ}

/-- Coordinate occupied by an input bit in the circuit CNF. -/
def inputCoordinate (C : BooleanCircuit n) (i : Fin n) : Fin (n + C.gateCount) :=
  Fin.castAdd C.gateCount i

/-- Coordinate occupied by a gate value in the circuit CNF. -/
def gateCoordinate (C : BooleanCircuit n) (i : Fin C.gateCount) :
    Fin (n + C.gateCount) :=
  Fin.natAdd n i

/-- Promote a reference local to gate `i` to the circuit's global gate index. -/
def previousGateIndex (C : BooleanCircuit n) (i : Fin C.gateCount) (j : Fin i.1) :
    Fin C.gateCount :=
  ⟨j.1, j.2.trans i.2⟩

@[simp] theorem previousGateIndex_val (C : BooleanCircuit n) (i : Fin C.gateCount)
    (j : Fin i.1) :
    (C.previousGateIndex i j).1 = j.1 := rfl

theorem gateCoordinate_ne_inputCoordinate (C : BooleanCircuit n)
    (gate : Fin C.gateCount) (input : Fin n) :
    C.gateCoordinate gate ≠ C.inputCoordinate input := by
  intro h
  have : (finSumFinEquiv (Sum.inr gate) : Fin (n + C.gateCount)) =
      finSumFinEquiv (Sum.inl input) := by
    simpa [gateCoordinate, inputCoordinate] using h
  cases finSumFinEquiv.injective this

theorem gateCoordinate_ne_previousGateCoordinate (C : BooleanCircuit n)
    (i : Fin C.gateCount) (j : Fin i.1) :
    C.gateCoordinate i ≠ C.gateCoordinate (C.previousGateIndex i j) := by
  intro h
  have hindex := Fin.natAdd_injective C.gateCount n h
  have hval := congrArg Fin.val hindex
  simp only [previousGateIndex_val] at hval
  omega

theorem previousGateCoordinate_ne {C : BooleanCircuit n} (i : Fin C.gateCount)
    {left right : Fin i.1} (h : left ≠ right) :
    C.gateCoordinate (C.previousGateIndex i left) ≠
      C.gateCoordinate (C.previousGateIndex i right) := by
  intro heq
  apply h
  apply Fin.ext
  have hval := congrArg Fin.val (Fin.natAdd_injective C.gateCount n heq)
  simpa only [previousGateIndex_val] using hval

def gateLiteral (C : BooleanCircuit n) (i : Fin C.gateCount)
    (required : Sign) : Literal (n + C.gateCount) :=
  ⟨C.gateCoordinate i, required⟩

def previousGateLiteral (C : BooleanCircuit n) (i : Fin C.gateCount)
    (j : Fin i.1) (required : Sign) : Literal (n + C.gateCount) :=
  ⟨C.gateCoordinate (C.previousGateIndex i j), required⟩

def inputLiteral (C : BooleanCircuit n) (i : Fin n) (required : Sign) :
    Literal (n + C.gateCount) :=
  ⟨C.inputCoordinate i, required⟩

/-- Width-at-most-three CNF clauses enforcing the local semantics of one ordered-DAG gate. -/
def gateClauses (C : BooleanCircuit n) (i : Fin C.gateCount) :
    List (DNFTerm (n + C.gateCount)) :=
  match C.gates i with
  | .input input =>
      [DNFTerm.ofTwo (gateLiteral C i 1) (inputLiteral C input (-1))
          (C.gateCoordinate_ne_inputCoordinate i input),
        DNFTerm.ofTwo (gateLiteral C i (-1)) (inputLiteral C input 1)
          (C.gateCoordinate_ne_inputCoordinate i input)]
  | .const value =>
      [DNFTerm.ofOne (gateLiteral C i (signOfBool value))]
  | .neg source =>
      [DNFTerm.ofTwo (gateLiteral C i 1) (previousGateLiteral C i source 1)
          (C.gateCoordinate_ne_previousGateCoordinate i source),
        DNFTerm.ofTwo (gateLiteral C i (-1)) (previousGateLiteral C i source (-1))
          (C.gateCoordinate_ne_previousGateCoordinate i source)]
  | .and left right =>
      [DNFTerm.ofTwo (gateLiteral C i 1) (previousGateLiteral C i left (-1))
          (C.gateCoordinate_ne_previousGateCoordinate i left),
        DNFTerm.ofTwo (gateLiteral C i 1) (previousGateLiteral C i right (-1))
          (C.gateCoordinate_ne_previousGateCoordinate i right)] ++
        if h : left = right then
          [DNFTerm.ofTwo (gateLiteral C i (-1)) (previousGateLiteral C i left 1)
            (C.gateCoordinate_ne_previousGateCoordinate i left)]
        else
          [DNFTerm.ofThree
            (gateLiteral C i (-1))
            (previousGateLiteral C i left 1)
            (previousGateLiteral C i right 1)
            (C.gateCoordinate_ne_previousGateCoordinate i left)
            (C.gateCoordinate_ne_previousGateCoordinate i right)
            (previousGateCoordinate_ne i h)]
  | .or left right =>
      [DNFTerm.ofTwo (gateLiteral C i (-1)) (previousGateLiteral C i left 1)
          (C.gateCoordinate_ne_previousGateCoordinate i left),
        DNFTerm.ofTwo (gateLiteral C i (-1)) (previousGateLiteral C i right 1)
          (C.gateCoordinate_ne_previousGateCoordinate i right)] ++
        if h : left = right then
          [DNFTerm.ofTwo (gateLiteral C i 1) (previousGateLiteral C i left (-1))
            (C.gateCoordinate_ne_previousGateCoordinate i left)]
        else
          [DNFTerm.ofThree
            (gateLiteral C i 1)
            (previousGateLiteral C i left (-1))
            (previousGateLiteral C i right (-1))
            (C.gateCoordinate_ne_previousGateCoordinate i left)
            (C.gateCoordinate_ne_previousGateCoordinate i right)
            (previousGateCoordinate_ne i h)]

/-- Local Boolean semantics read directly from a signed circuit-CNF assignment. -/
def gateRelation (C : BooleanCircuit n) (i : Fin C.gateCount)
    (assignment : {−1,1}^[n + C.gateCount]) : Prop :=
  boolOfSign (assignment (C.gateCoordinate i)) =
    match C.gates i with
    | .input input => boolOfSign (assignment (C.inputCoordinate input))
    | .const value => value
    | .neg source =>
        !(boolOfSign (assignment (C.gateCoordinate (C.previousGateIndex i source))))
    | .and left right =>
        boolOfSign (assignment (C.gateCoordinate (C.previousGateIndex i left))) &&
          boolOfSign (assignment (C.gateCoordinate (C.previousGateIndex i right)))
    | .or left right =>
        boolOfSign (assignment (C.gateCoordinate (C.previousGateIndex i left))) ||
          boolOfSign (assignment (C.gateCoordinate (C.previousGateIndex i right)))

/-- The local gate clauses are equivalent to the corresponding Boolean gate equation. -/
theorem gateClauses_eval_iff (C : BooleanCircuit n) (i : Fin C.gateCount)
    (assignment : {−1,1}^[n + C.gateCount]) :
    (∀ clause ∈ C.gateClauses i,
        CNFFormula.clauseEval clause assignment = -1) ↔
      C.gateRelation i assignment := by
  match hgate : C.gates i with
  | .input input =>
      rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
        rcases Int.units_eq_one_or (assignment (C.inputCoordinate input)) with hin | hin <;>
          simp [gateClauses, gateRelation, hgate,
            CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo,
            gateLiteral, inputLiteral, boolOfSign, hout, hin]
  | .const value =>
      rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
        cases value <;>
          simp [gateClauses, gateRelation, hgate,
            CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofOne,
            gateLiteral, boolOfSign, signOfBool, hout]
  | .neg source =>
      rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
        rcases Int.units_eq_one_or
          (assignment (C.gateCoordinate (C.previousGateIndex i source))) with hsource | hsource <;>
          simp [gateClauses, gateRelation, hgate,
            CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo,
            gateLiteral, previousGateLiteral, boolOfSign, hout, hsource]
  | .and left right =>
      by_cases heq : left = right
      · subst right
        rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
          rcases Int.units_eq_one_or
            (assignment (C.gateCoordinate (C.previousGateIndex i left))) with hleft | hleft <;>
            simp [gateClauses, gateRelation, hgate,
              CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo,
              gateLiteral, previousGateLiteral, boolOfSign, hout, hleft]
      · rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
          rcases Int.units_eq_one_or
            (assignment (C.gateCoordinate (C.previousGateIndex i left))) with hleft | hleft <;>
            rcases Int.units_eq_one_or
              (assignment (C.gateCoordinate (C.previousGateIndex i right))) with hright | hright <;>
              simp [gateClauses, gateRelation, hgate, heq,
                CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo, DNFTerm.ofThree,
                gateLiteral, previousGateLiteral, boolOfSign, hout, hleft, hright]
  | .or left right =>
      by_cases heq : left = right
      · subst right
        rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
          rcases Int.units_eq_one_or
            (assignment (C.gateCoordinate (C.previousGateIndex i left))) with hleft | hleft <;>
            simp [gateClauses, gateRelation, hgate,
              CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo,
              gateLiteral, previousGateLiteral, boolOfSign, hout, hleft]
      · rcases Int.units_eq_one_or (assignment (C.gateCoordinate i)) with hout | hout <;>
          rcases Int.units_eq_one_or
            (assignment (C.gateCoordinate (C.previousGateIndex i left))) with hleft | hleft <;>
            rcases Int.units_eq_one_or
              (assignment (C.gateCoordinate (C.previousGateIndex i right))) with hright | hright <;>
              simp [gateClauses, gateRelation, hgate, heq,
                CNFFormula.clauseEval_eq_neg_one_iff, DNFTerm.ofTwo, DNFTerm.ofThree,
                gateLiteral, previousGateLiteral, boolOfSign, hout, hleft, hright]

/-- The output unit clause of the circuit CNF. -/
def outputClause (C : BooleanCircuit n) : DNFTerm (n + C.gateCount) :=
  DNFTerm.ofOne (C.gateLiteral C.output (-1))

/-- Exercise 7.13(a): the canonical width-three CNF of an ordered Boolean DAG. The first `n`
coordinates are inputs and the following `gateCount` coordinates record gate values. -/
def toWidthThreeCNF (C : BooleanCircuit n) : CNFFormula (n + C.gateCount) where
  clauses := (List.ofFn fun i : Fin C.gateCount ↦ C.gateClauses i).flatten ++
    [C.outputClause]

/-- A local gate contributes at most three clauses. -/
theorem gateClauses_length_le_three (C : BooleanCircuit n) (i : Fin C.gateCount) :
    (C.gateClauses i).length ≤ 3 := by
  match hgate : C.gates i with
  | .input input => simp [gateClauses, hgate]
  | .const value => simp [gateClauses, hgate]
  | .neg source => simp [gateClauses, hgate]
  | .and left right =>
      by_cases h : left = right <;> simp [gateClauses, hgate, h]
  | .or left right =>
      by_cases h : left = right <;> simp [gateClauses, hgate, h]

/-- Every local gate clause has width at most three. -/
theorem gateClauses_width_le_three (C : BooleanCircuit n) (i : Fin C.gateCount)
    {clause : DNFTerm (n + C.gateCount)} (hclause : clause ∈ C.gateClauses i) :
    clause.width ≤ 3 := by
  match hgate : C.gates i with
  | .input input =>
      simp only [gateClauses, hgate, List.mem_cons, List.not_mem_nil,
        or_false] at hclause
      rcases hclause with rfl | rfl <;> simp [DNFTerm.width, DNFTerm.ofTwo]
  | .const value =>
      simp only [gateClauses, hgate, List.mem_singleton] at hclause
      subst clause
      simp [DNFTerm.width, DNFTerm.ofOne]
  | .neg source =>
      simp only [gateClauses, hgate, List.mem_cons, List.not_mem_nil,
        or_false] at hclause
      rcases hclause with rfl | rfl <;> simp [DNFTerm.width, DNFTerm.ofTwo]
  | .and left right =>
      by_cases h : left = right
      · simp only [gateClauses, hgate, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, dif_pos h] at hclause
        rcases hclause with (rfl | rfl) | rfl <;>
          simp [DNFTerm.width, DNFTerm.ofTwo]
      · simp only [gateClauses, hgate, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, dif_neg h] at hclause
        rcases hclause with (rfl | rfl) | rfl <;>
          simp [DNFTerm.width, DNFTerm.ofTwo, DNFTerm.ofThree]
  | .or left right =>
      by_cases h : left = right
      · simp only [gateClauses, hgate, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, dif_pos h] at hclause
        rcases hclause with (rfl | rfl) | rfl <;>
          simp [DNFTerm.width, DNFTerm.ofTwo]
      · simp only [gateClauses, hgate, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, dif_neg h] at hclause
        rcases hclause with (rfl | rfl) | rfl <;>
          simp [DNFTerm.width, DNFTerm.ofTwo, DNFTerm.ofThree]

/-- Exercise 7.13(a), linear clause bound for the canonical circuit CNF. -/
theorem toWidthThreeCNF_size_le (C : BooleanCircuit n) :
    C.toWidthThreeCNF.size ≤ 3 * C.gateCount + 1 := by
  have hblocks : ∀ block ∈
      (List.ofFn fun i : Fin C.gateCount ↦ C.gateClauses i),
      block.length ≤ 3 := by
    intro block hblock
    rw [List.mem_ofFn] at hblock
    obtain ⟨i, rfl⟩ := hblock
    exact C.gateClauses_length_le_three i
  have hflatten := length_flatten_le_mul
    (List.ofFn fun i : Fin C.gateCount ↦ C.gateClauses i) 3 hblocks
  simpa [toWidthThreeCNF, CNFFormula.size] using Nat.add_le_add_right hflatten 1

/-- Exercise 7.13(a), every clause in the circuit encoding has width at most three. -/
theorem toWidthThreeCNF_width_le (C : BooleanCircuit n) :
    C.toWidthThreeCNF.width ≤ 3 := by
  rw [CNFFormula.width, DNFFormula.width_le_iff]
  intro clause hclause
  simp only [toWidthThreeCNF, List.mem_append, List.mem_flatten,
    List.mem_ofFn, List.mem_singleton] at hclause
  rcases hclause with ⟨block, ⟨i, rfl⟩, hclause⟩ | rfl
  · exact C.gateClauses_width_le_three i hclause
  · simp [outputClause, DNFTerm.width, DNFTerm.ofOne]

/-- Signed assignment recording both an input and all recursively evaluated gate values. -/
def cnfAssignment (C : BooleanCircuit n) (input : Fin n → Bool) :
    {−1,1}^[n + C.gateCount] :=
  extendCNFAssignment (fun i ↦ signOfBool (input i))
    (fun i ↦ signOfBool (C.evalGate input i))

@[simp] theorem cnfAssignment_inputCoordinate (C : BooleanCircuit n)
    (input : Fin n → Bool) (i : Fin n) :
    C.cnfAssignment input (C.inputCoordinate i) = signOfBool (input i) := by
  simp [cnfAssignment, inputCoordinate]

@[simp] theorem cnfAssignment_gateCoordinate (C : BooleanCircuit n)
    (input : Fin n → Bool) (i : Fin C.gateCount) :
    C.cnfAssignment input (C.gateCoordinate i) = signOfBool (C.evalGate input i) := by
  simp [cnfAssignment, gateCoordinate]

theorem evalGate_eq_input (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) (inputIndex : Fin n)
    (hgate : C.gates i = .input inputIndex) :
    C.evalGate input i = input inputIndex := by
  rw [BooleanCircuit.evalGate, hgate]

theorem evalGate_eq_const (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) (value : Bool)
    (hgate : C.gates i = .const value) :
    C.evalGate input i = value := by
  rw [BooleanCircuit.evalGate, hgate]

theorem evalGate_eq_neg (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) (source : Fin i.1)
    (hgate : C.gates i = .neg source) :
    C.evalGate input i = !(C.evalGate input (C.previousGateIndex i source)) := by
  rw [BooleanCircuit.evalGate, hgate]
  rfl

theorem evalGate_eq_and (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) (left right : Fin i.1)
    (hgate : C.gates i = .and left right) :
    C.evalGate input i =
      (C.evalGate input (C.previousGateIndex i left) &&
        C.evalGate input (C.previousGateIndex i right)) := by
  rw [BooleanCircuit.evalGate, hgate]
  rfl

theorem evalGate_eq_or (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) (left right : Fin i.1)
    (hgate : C.gates i = .or left right) :
    C.evalGate input i =
      (C.evalGate input (C.previousGateIndex i left) ||
        C.evalGate input (C.previousGateIndex i right)) := by
  rw [BooleanCircuit.evalGate, hgate]
  rfl

/-- The canonical evaluation assignment obeys every local gate equation. -/
theorem gateRelation_cnfAssignment (C : BooleanCircuit n) (input : Fin n → Bool)
    (i : Fin C.gateCount) :
    C.gateRelation i (C.cnfAssignment input) := by
  match hgate : C.gates i with
  | .input inputIndex =>
      rw [gateRelation, hgate]
      simp only [cnfAssignment_gateCoordinate, cnfAssignment_inputCoordinate,
        boolOfSign_signOfBool]
      exact C.evalGate_eq_input input i inputIndex hgate
  | .const value =>
      rw [gateRelation, hgate]
      simp only [cnfAssignment_gateCoordinate, boolOfSign_signOfBool]
      exact C.evalGate_eq_const input i value hgate
  | .neg source =>
      rw [gateRelation, hgate]
      simp only [cnfAssignment_gateCoordinate, boolOfSign_signOfBool]
      exact C.evalGate_eq_neg input i source hgate
  | .and left right =>
      rw [gateRelation, hgate]
      simp only [cnfAssignment_gateCoordinate, boolOfSign_signOfBool]
      exact C.evalGate_eq_and input i left right hgate
  | .or left right =>
      rw [gateRelation, hgate]
      simp only [cnfAssignment_gateCoordinate, boolOfSign_signOfBool]
      exact C.evalGate_eq_or input i left right hgate

private theorem gateRelations_of_toWidthThreeCNF_eval (C : BooleanCircuit n)
    (assignment : {−1,1}^[n + C.gateCount])
    (hformula : C.toWidthThreeCNF.eval assignment = -1) :
    ∀ i, C.gateRelation i assignment := by
  have hclauses := (CNFFormula.eval_eq_neg_one_iff _ _).1 hformula
  intro i
  apply (C.gateClauses_eval_iff i assignment).1
  intro clause hclause
  apply hclauses clause
  simp only [toWidthThreeCNF, List.mem_append, List.mem_flatten,
    List.mem_ofFn, List.mem_singleton]
  exact Or.inl ⟨C.gateClauses i, ⟨i, rfl⟩, hclause⟩

private theorem output_true_of_toWidthThreeCNF_eval (C : BooleanCircuit n)
    (assignment : {−1,1}^[n + C.gateCount])
    (hformula : C.toWidthThreeCNF.eval assignment = -1) :
    boolOfSign (assignment (C.gateCoordinate C.output)) = true := by
  have hclauses := (CNFFormula.eval_eq_neg_one_iff _ _).1 hformula
  have houtput := hclauses C.outputClause (by
    simp [toWidthThreeCNF])
  rw [CNFFormula.clauseEval_eq_neg_one_iff] at houtput
  rcases houtput with ⟨literal, hliteral, hliteralValue⟩
  simp [outputClause, DNFTerm.ofOne] at hliteral
  subst literal
  simpa [gateLiteral, boolOfSign, hliteralValue]

/-- Local consistency determines every gate value by topological induction. -/
theorem gateValue_eq_evalGate (C : BooleanCircuit n)
    (assignment : {−1,1}^[n + C.gateCount])
    (hrelations : ∀ i, C.gateRelation i assignment)
    (i : Fin C.gateCount) :
    boolOfSign (assignment (C.gateCoordinate i)) =
      C.evalGate (fun input ↦ boolOfSign (assignment (C.inputCoordinate input))) i := by
  have hi := hrelations i
  match hgate : C.gates i with
  | .input input =>
      rw [gateRelation, hgate] at hi
      rw [C.evalGate_eq_input _ i input hgate]
      exact hi
  | .const value =>
      rw [gateRelation, hgate] at hi
      rw [C.evalGate_eq_const _ i value hgate]
      exact hi
  | .neg source =>
      have hsource := C.gateValue_eq_evalGate assignment hrelations
        (C.previousGateIndex i source)
      rw [gateRelation, hgate] at hi
      rw [C.evalGate_eq_neg _ i source hgate, ← hsource]
      exact hi
  | .and left right =>
      have hleft := C.gateValue_eq_evalGate assignment hrelations
        (C.previousGateIndex i left)
      have hright := C.gateValue_eq_evalGate assignment hrelations
        (C.previousGateIndex i right)
      rw [gateRelation, hgate] at hi
      rw [C.evalGate_eq_and _ i left right hgate, ← hleft, ← hright]
      exact hi
  | .or left right =>
      have hleft := C.gateValue_eq_evalGate assignment hrelations
        (C.previousGateIndex i left)
      have hright := C.gateValue_eq_evalGate assignment hrelations
        (C.previousGateIndex i right)
      rw [gateRelation, hgate] at hi
      rw [C.evalGate_eq_or _ i left right hgate, ← hleft, ← hright]
      exact hi
termination_by i.1

/-- A satisfying circuit input extends canonically to a satisfying assignment of its CNF. -/
theorem toWidthThreeCNF_complete (C : BooleanCircuit n) (input : Fin n → Bool)
    (hinput : C.acceptedProperty input) :
    C.toWidthThreeCNF.eval (C.cnfAssignment input) = -1 := by
  rw [CNFFormula.eval_eq_neg_one_iff]
  intro clause hclause
  simp only [toWidthThreeCNF, List.mem_append, List.mem_flatten,
    List.mem_ofFn, List.mem_singleton] at hclause
  rcases hclause with ⟨block, ⟨i, rfl⟩, hclause⟩ | rfl
  · exact ((C.gateClauses_eval_iff i (C.cnfAssignment input)).2
      (C.gateRelation_cnfAssignment input i)) clause hclause
  · rw [CNFFormula.clauseEval_eq_neg_one_iff]
    refine ⟨C.gateLiteral C.output (-1), by simp [outputClause, DNFTerm.ofOne], ?_⟩
    simp only [gateLiteral]
    rw [cnfAssignment_gateCoordinate]
    change C.evalGate input C.output = true at hinput
    rw [hinput]
    rfl

/-- Any satisfying assignment of the circuit CNF restricts to an accepted circuit input. -/
theorem acceptedProperty_of_toWidthThreeCNF_eval (C : BooleanCircuit n)
    (assignment : {−1,1}^[n + C.gateCount])
    (hformula : C.toWidthThreeCNF.eval assignment = -1) :
    C.acceptedProperty
      (fun input ↦ boolOfSign (assignment (C.inputCoordinate input))) := by
  have hrelations := gateRelations_of_toWidthThreeCNF_eval C assignment hformula
  have hgate := C.gateValue_eq_evalGate assignment hrelations C.output
  have houtput := output_true_of_toWidthThreeCNF_eval C assignment hformula
  unfold acceptedProperty BooleanCircuit.eval
  exact hgate.symm.trans houtput

/-- Exercise 7.13(a), per-input equisatisfiability of the canonical circuit CNF. -/
theorem toWidthThreeCNF_eval_iff_exists (C : BooleanCircuit n) (input : Fin n → Bool) :
    C.acceptedProperty input ↔
      ∃ gateValues : {−1,1}^[C.gateCount],
        C.toWidthThreeCNF.eval
          (extendCNFAssignment (fun i ↦ signOfBool (input i)) gateValues) = -1 := by
  constructor
  · intro hinput
    refine ⟨fun i ↦ signOfBool (C.evalGate input i), ?_⟩
    exact C.toWidthThreeCNF_complete input hinput
  · rintro ⟨gateValues, hformula⟩
    have haccepted := C.acceptedProperty_of_toWidthThreeCNF_eval _ hformula
    simpa [inputCoordinate] using haccepted

/-- Exercise 7.13(a), a circuit is satisfiable exactly when its canonical width-three CNF is. -/
theorem satisfiable_iff_toWidthThreeCNF_satisfiable (C : BooleanCircuit n) :
    C.Satisfiable ↔
      ∃ assignment : {−1,1}^[n + C.gateCount],
        C.toWidthThreeCNF.eval assignment = -1 := by
  constructor
  · rintro ⟨input, hinput⟩
    exact ⟨C.cnfAssignment input, C.toWidthThreeCNF_complete input hinput⟩
  · rintro ⟨assignment, hformula⟩
    exact ⟨fun input ↦ boolOfSign (assignment (C.inputCoordinate input)),
      C.acceptedProperty_of_toWidthThreeCNF_eval assignment hformula⟩

/-- The exact-three form of the canonical circuit CNF. -/
def toExactlyThreeCNF (C : BooleanCircuit n) :
    CNFFormula (n + C.gateCount + 3) :=
  exactlyThreeCNF C.toWidthThreeCNF

/-- Every clause of the exact-three circuit CNF contains exactly three distinct literals. -/
theorem toExactlyThreeCNF_clause_width_eq_three (C : BooleanCircuit n)
    {clause : DNFTerm (n + C.gateCount + 3)}
    (hclause : clause ∈ C.toExactlyThreeCNF.clauses) :
    clause.width = 3 :=
  exactlyThreeCNF_clause_width_eq_three C.toWidthThreeCNF C.toWidthThreeCNF_width_le hclause

/-- The exact-three circuit CNF retains a linear clause bound. -/
theorem toExactlyThreeCNF_size_le (C : BooleanCircuit n) :
    C.toExactlyThreeCNF.size ≤ 8 * (3 * C.gateCount + 1) :=
  (exactlyThreeCNF_size_le C.toWidthThreeCNF).trans
    (Nat.mul_le_mul_left 8 C.toWidthThreeCNF_size_le)

/-- A circuit is satisfiable exactly when its exact-three CNF is satisfiable. -/
theorem satisfiable_iff_toExactlyThreeCNF_satisfiable (C : BooleanCircuit n) :
    C.Satisfiable ↔
      ∃ assignment : {−1,1}^[n + C.gateCount + 3],
        C.toExactlyThreeCNF.eval assignment = -1 := by
  rw [C.satisfiable_iff_toWidthThreeCNF_satisfiable]
  constructor
  · rintro ⟨assignment, hassignment⟩
    refine ⟨extendCNFAssignment assignment (fun _ ↦ 1), ?_⟩
    exact (exactlyThreeCNF_eval_iff C.toWidthThreeCNF C.toWidthThreeCNF_width_le _).2
      (by simpa using hassignment)
  · rintro ⟨assignment, hassignment⟩
    exact ⟨restrictCNFAssignment assignment,
      (exactlyThreeCNF_eval_iff C.toWidthThreeCNF C.toWidthThreeCNF_width_le _).1
        hassignment⟩

end BooleanCircuit

namespace CNFFormula

/-- A CNF formula has a satisfying signed assignment. -/
def Satisfiable {n : ℕ} (formula : CNFFormula n) : Prop :=
  ∃ assignment, formula.eval assignment = -1

end CNFFormula

/-- Size-indexed canonical Boolean circuits at the encoding boundary. -/
abbrev EncodedBooleanCircuit := Σ n : ℕ, BooleanCircuit n

/-- Arity-indexed exact-three CNF formulas at the encoding boundary. -/
abbrev EncodedThreeCNF := Σ n : ℕ, CNFFormula n

/-- The pure canonical reduction underlying Exercise 7.13(a). -/
def circuitToThreeCNF : EncodedBooleanCircuit → EncodedThreeCNF
  | ⟨n, circuit⟩ => ⟨n + circuit.gateCount + 3, circuit.toExactlyThreeCNF⟩

/-- Satisfiable encoded circuits, with malformed strings excluded explicitly. -/
def encodedCircuitSatLanguage (encoding : BinaryEncoding EncodedBooleanCircuit) :
    Language Bool :=
  {bits | match encoding.decode bits with
    | some ⟨_n, circuit⟩ => circuit.Satisfiable
    | none => False}

/-- Satisfiable encoded exact-three CNFs, with malformed strings excluded explicitly. -/
def encodedThreeCNFSatLanguage (encoding : BinaryEncoding EncodedThreeCNF) :
    Language Bool :=
  {bits | match encoding.decode bits with
    | some ⟨_n, formula⟩ => formula.Satisfiable
    | none => False}

/-- The narrow CSLib boundary for the canonical Circuit-Sat to exact-three-CNF reduction.
Malformed source strings must remain malformed; no finite computability claim is promoted to a
polynomial-time claim. -/
structure CircuitThreeCNFPolytimeAdapter
    (circuitEncoding : BinaryEncoding EncodedBooleanCircuit)
    (cnfEncoding : BinaryEncoding EncodedThreeCNF) where
  /-- Certified polynomial-time binary-string implementation. -/
  reduction : PolytimeMap
  /-- Exact behavior on canonical circuit encodings. -/
  reduction_encode : ∀ circuit,
    reduction (circuitEncoding.encode circuit) =
      cnfEncoding.encode (circuitToThreeCNF circuit)
  /-- Malformed encodings cannot become target instances. -/
  reduction_malformed : ∀ bits,
    circuitEncoding.decode bits = none →
      cnfEncoding.decode (reduction bits) = none

namespace CircuitThreeCNFPolytimeAdapter

/-- Exercise 7.13(a), encoded form: the supplied CSLib machine is a Karp reduction from
Circuit-Sat to exact-three-CNF-Sat. -/
theorem karpReducible
    {circuitEncoding : BinaryEncoding EncodedBooleanCircuit}
    {cnfEncoding : BinaryEncoding EncodedThreeCNF}
    (adapter : CircuitThreeCNFPolytimeAdapter circuitEncoding cnfEncoding) :
    encodedCircuitSatLanguage circuitEncoding ≤ₖ
      encodedThreeCNFSatLanguage cnfEncoding := by
  refine ⟨adapter.reduction, ?_⟩
  intro bits
  change (match circuitEncoding.decode bits with
      | some ⟨_n, circuit⟩ => circuit.Satisfiable
      | none => False) ↔
    (match cnfEncoding.decode (adapter.reduction bits) with
      | some ⟨_n, formula⟩ => formula.Satisfiable
      | none => False)
  cases hdecode : circuitEncoding.decode bits with
  | none =>
      have htarget := adapter.reduction_malformed bits hdecode
      rw [htarget]
  | some circuit =>
      have hcanonical := circuitEncoding.encode_decode hdecode
      have htarget : cnfEncoding.decode (adapter.reduction bits) =
          some (circuitToThreeCNF circuit) := by
        rw [← hcanonical, adapter.reduction_encode, cnfEncoding.decode_encode]
      rcases circuit with ⟨n, circuit⟩
      rw [htarget]
      change circuit.Satisfiable ↔ CNFFormula.Satisfiable circuit.toExactlyThreeCNF
      exact circuit.satisfiable_iff_toExactlyThreeCNF_satisfiable

/-- Exercise 7.13(c), formalizable reduction component: Circuit-Sat Karp-reduces to the
satisfiability language of exact-three CNFs. The external NP-hardness premise for Circuit-Sat is
deliberately not asserted by this theorem. -/
theorem circuitSatKarpReducibleToMaxE3Sat
    {circuitEncoding : BinaryEncoding EncodedBooleanCircuit}
    {cnfEncoding : BinaryEncoding EncodedThreeCNF}
    (adapter : CircuitThreeCNFPolytimeAdapter circuitEncoding cnfEncoding) :
    encodedCircuitSatLanguage circuitEncoding ≤ₖ
      encodedThreeCNFSatLanguage cnfEncoding :=
  adapter.karpReducible

/-- The well-formed Circuit-Sat promise: satisfiable versus unsatisfiable decoded circuits. -/
def circuitSatPromise (encoding : BinaryEncoding EncodedBooleanCircuit) :
    BinaryPromiseProblem where
  yesInstances := encodedCircuitSatLanguage encoding
  noInstances := {bits | match encoding.decode bits with
    | some ⟨_n, circuit⟩ => ¬ circuit.Satisfiable
    | none => False}
  disjoint := Set.disjoint_left.2 fun bits hyes hno ↦ by
    change (match encoding.decode bits with
      | some ⟨_n, circuit⟩ => circuit.Satisfiable
      | none => False) at hyes
    change (match encoding.decode bits with
      | some ⟨_n, circuit⟩ => ¬ circuit.Satisfiable
      | none => False) at hno
    cases hdecode : encoding.decode bits with
    | none =>
        rw [hdecode] at hyes
        exact hyes.elim
    | some circuit =>
        rw [hdecode] at hyes hno
        rcases circuit with ⟨n, circuit⟩
        exact hno hyes

/-- The well-formed exact-three-CNF-Sat promise. -/
def threeCNFSatPromise (encoding : BinaryEncoding EncodedThreeCNF) :
    BinaryPromiseProblem where
  yesInstances := encodedThreeCNFSatLanguage encoding
  noInstances := {bits | match encoding.decode bits with
    | some ⟨_n, formula⟩ => ¬ formula.Satisfiable
    | none => False}
  disjoint := Set.disjoint_left.2 fun bits hyes hno ↦ by
    change (match encoding.decode bits with
      | some ⟨_n, formula⟩ => formula.Satisfiable
      | none => False) at hyes
    change (match encoding.decode bits with
      | some ⟨_n, formula⟩ => ¬ formula.Satisfiable
      | none => False) at hno
    cases hdecode : encoding.decode bits with
    | none =>
        rw [hdecode] at hyes
        exact hyes.elim
    | some formula =>
        rw [hdecode] at hyes hno
        rcases formula with ⟨n, formula⟩
        exact hno hyes

/-- The canonical encoded reduction preserves both sides of the satisfiability promise. -/
theorem promiseKarpReducible
    {circuitEncoding : BinaryEncoding EncodedBooleanCircuit}
    {cnfEncoding : BinaryEncoding EncodedThreeCNF}
    (adapter : CircuitThreeCNFPolytimeAdapter circuitEncoding cnfEncoding) :
    PromiseKarpReducible (circuitSatPromise circuitEncoding)
      (threeCNFSatPromise cnfEncoding) := by
  refine ⟨adapter.reduction, ?_, ?_⟩
  · intro bits hbits
    change (match circuitEncoding.decode bits with
      | some ⟨_n, circuit⟩ => circuit.Satisfiable
      | none => False) at hbits
    change (match cnfEncoding.decode (adapter.reduction bits) with
      | some ⟨_n, formula⟩ => formula.Satisfiable
      | none => False)
    cases hdecode : circuitEncoding.decode bits with
    | none =>
        rw [hdecode] at hbits
        exact hbits.elim
    | some circuit =>
        rw [hdecode] at hbits
        have hcanonical := circuitEncoding.encode_decode hdecode
        have htarget : cnfEncoding.decode (adapter.reduction bits) =
            some (circuitToThreeCNF circuit) := by
          rw [← hcanonical, adapter.reduction_encode, cnfEncoding.decode_encode]
        rcases circuit with ⟨n, circuit⟩
        rw [htarget]
        exact circuit.satisfiable_iff_toExactlyThreeCNF_satisfiable.1 hbits
  · intro bits hbits
    change (match circuitEncoding.decode bits with
      | some ⟨_n, circuit⟩ => ¬ circuit.Satisfiable
      | none => False) at hbits
    change (match cnfEncoding.decode (adapter.reduction bits) with
      | some ⟨_n, formula⟩ => ¬ formula.Satisfiable
      | none => False)
    cases hdecode : circuitEncoding.decode bits with
    | none =>
        rw [hdecode] at hbits
        exact hbits.elim
    | some circuit =>
        rw [hdecode] at hbits
        have hcanonical := circuitEncoding.encode_decode hdecode
        have htarget : cnfEncoding.decode (adapter.reduction bits) =
            some (circuitToThreeCNF circuit) := by
          rw [← hcanonical, adapter.reduction_encode, cnfEncoding.decode_encode]
        rcases circuit with ⟨n, circuit⟩
        rw [htarget]
        exact fun hformula ↦ hbits
          (circuit.satisfiable_iff_toExactlyThreeCNF_satisfiable.2 hformula)

end CircuitThreeCNFPolytimeAdapter

/-- Semantic presentation of encoded Max-3-Sat on the exact-three instances produced by the
reduction. The concrete encoder and objective implementation are injected; normalization and the
exact optimum-one criterion are not inferred from finite computability. The same interface
specializes directly to Max-E3-Sat for Exercise 7.13(c). -/
structure EncodedMaxThreeSatModel (encoding : BinaryEncoding EncodedThreeCNF) where
  /-- Encoded maximization problem used by the approximation algorithm. -/
  problem : EncodedMaximizationProblem
  /-- Every canonical exact-three formula is a valid maximization instance. -/
  encode_mem_instances : ∀ formula, encoding.encode formula ∈ problem.instances
  /-- Max-E3-Sat values are normalized by one. -/
  optimum_le_one : ∀ formula,
    problem.optimum (encoding.encode formula) ≤ 1
  /-- Optimum one is exactly satisfiability of the encoded formula. -/
  optimum_eq_one_iff : ∀ formula,
    problem.optimum (encoding.encode formula) = 1 ↔ formula.2.Satisfiable

namespace EncodedMaxThreeSatModel

/-- A certified `(1,1)` Max-E3-Sat approximation, together with a certified value-one test,
distinguishes satisfiable from unsatisfiable canonical exact-three formulas. -/
theorem distinguishesThreeCNFSat
    {encoding : BinaryEncoding EncodedThreeCNF}
    (model : EncodedMaxThreeSatModel encoding)
    (algorithm : PolytimeMap)
    (happrox : algorithm.IsThresholdApproximation model.problem 1 1)
    (thresholdTest : PolytimeMap.ValueThresholdTest algorithm model.problem 1) :
    thresholdTest.decision.DistinguishesPromise
      (CircuitThreeCNFPolytimeAdapter.threeCNFSatPromise encoding) := by
  constructor
  · intro bits hbits
    change (match encoding.decode bits with
      | some ⟨_n, formula⟩ => formula.Satisfiable
      | none => False) at hbits
    cases hdecode : encoding.decode bits with
    | none =>
        rw [hdecode] at hbits
        exact hbits.elim
    | some formula =>
        rw [hdecode] at hbits
        have hcanonical := encoding.encode_decode hdecode
        have hinstance : bits ∈ model.problem.instances := by
          rw [← hcanonical]
          exact model.encode_mem_instances formula
        have hsatisfiable : formula.2.Satisfiable := by
          exact hbits
        have hoptimum : model.problem.optimum bits = 1 := by
          rw [← hcanonical]
          exact (model.optimum_eq_one_iff formula).2 hsatisfiable
        have hvalue := (happrox bits hinstance).2 (by rw [hoptimum])
        rw [thresholdTest.decision_eq]
        simp [hvalue]
  · intro bits hbits
    change (match encoding.decode bits with
      | some ⟨_n, formula⟩ => ¬ formula.Satisfiable
      | none => False) at hbits
    cases hdecode : encoding.decode bits with
    | none =>
        rw [hdecode] at hbits
        exact hbits.elim
    | some formula =>
        rw [hdecode] at hbits
        have hcanonical := encoding.encode_decode hdecode
        have hinstance : bits ∈ model.problem.instances := by
          rw [← hcanonical]
          exact model.encode_mem_instances formula
        have hnotsatisfiable : ¬ formula.2.Satisfiable := by
          exact hbits
        have hoptimumLe : model.problem.optimum bits ≤ 1 := by
          rw [← hcanonical]
          exact model.optimum_le_one formula
        have hoptimumNe : model.problem.optimum bits ≠ 1 := by
          intro hoptimum
          apply hnotsatisfiable
          apply (model.optimum_eq_one_iff formula).1
          simpa [hcanonical] using hoptimum
        have hoptimumLt : model.problem.optimum bits < 1 :=
          lt_of_le_of_ne hoptimumLe hoptimumNe
        have hvalueLe := model.problem.value_le_optimum hinstance (happrox bits hinstance).1
        have hvalueLt : model.problem.value bits (algorithm bits) < 1 :=
          hvalueLe.trans_lt hoptimumLt
        rw [thresholdTest.decision_eq]
        simp [not_le_of_gt hvalueLt]

/-- Exercise 7.13(b), fully encoded conditional form: an efficient `(1,1)` Max-3-Sat
approximation on the exact-three instances produced by the reduction yields an efficient
Circuit-Sat promise distinguisher through the canonical CSLib-certified reduction. -/
theorem circuitSatDistinguisherOfOneOneApproximation
    {circuitEncoding : BinaryEncoding EncodedBooleanCircuit}
    {cnfEncoding : BinaryEncoding EncodedThreeCNF}
    (adapter : CircuitThreeCNFPolytimeAdapter circuitEncoding cnfEncoding)
    (model : EncodedMaxThreeSatModel cnfEncoding)
    (algorithm : PolytimeMap)
    (happrox : algorithm.IsThresholdApproximation model.problem 1 1)
    (thresholdTest : PolytimeMap.ValueThresholdTest algorithm model.problem 1) :
    HasPolytimeDistinguisher
      (CircuitThreeCNFPolytimeAdapter.circuitSatPromise circuitEncoding) :=
  (adapter.promiseKarpReducible).hasPolytimeDistinguisher
    ⟨thresholdTest.decision,
      model.distinguishesThreeCNFSat algorithm happrox thresholdTest⟩

end EncodedMaxThreeSatModel

end FABL
