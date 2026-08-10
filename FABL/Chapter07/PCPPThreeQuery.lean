/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.PCPPConstructions
public import FABL.Chapter07.CNFReductions

/-!
# Reducing PCPP verifiers to three queries

Book item: Exercise 7.12.

An `r`-query Boolean PCPP verifier, for positive `r`, is converted seed by seed to a canonical CNF
for its `r`-bit acceptance predicate.  Exercise 7.11's Tseitin chain turns clauses of width at least
three into exactly-three-literal clauses; at widths one and two, the final occurrence view repeats
literals while the canonical CNF remains duplicate-free.  The resulting verifier has three
queries, rejection rate at least `lambda / (r * 2 ^ r)`, and proof length equal to the old proof
length plus `r * 2 ^ r` bits for every seed in the finite description.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n proofLength r : ℕ}

/-! ## Truth-table CNFs -/

/-- The full clause which is false exactly at one sign assignment. -/
def excludingClause (assignment : SignCube r) : DNFTerm r where
  literals := (List.finRange r).map fun i ↦
    { index := i
      required := -assignment i }
  nodupIndices := by
    simpa [List.map_map, Function.comp_def] using List.nodup_finRange r

@[simp] theorem excludingClause_width (assignment : SignCube r) :
    (excludingClause assignment).width = r := by
  simp [excludingClause, DNFTerm.width]

/-- The excluding clause is true precisely away from its excluded assignment. -/
theorem excludingClause_eval_eq_neg_one_iff
    (excluded assignment : SignCube r) :
    CNFFormula.clauseEval (excludingClause excluded) assignment = -1 ↔
      assignment ≠ excluded := by
  rw [CNFFormula.clauseEval_eq_neg_one_iff]
  constructor
  · rintro ⟨literal, hliteral, hliteralValue⟩ rfl
    simp only [excludingClause, List.mem_map, List.mem_finRange, true_and] at hliteral
    obtain ⟨i, rfl⟩ := hliteral
    simp at hliteralValue
  · intro hne
    have hcoordinate : ∃ i, assignment i ≠ excluded i := by
      by_contra hall
      apply hne
      funext i
      exact not_ne_iff.mp (not_exists.mp hall i)
    obtain ⟨i, hi⟩ := hcoordinate
    have hneg : assignment i = -excluded i := by
      rcases Int.units_eq_one_or (assignment i) with hassignment | hassignment <;>
        rcases Int.units_eq_one_or (excluded i) with hexcluded | hexcluded <;>
        simp [hassignment, hexcluded] at hi ⊢
    exact ⟨{ index := i, required := -excluded i }, by simp [excludingClause], hneg⟩

/-- Canonical CNF obtained by excluding every falsifying truth-table row of a sign-valued
Boolean predicate. -/
noncomputable def truthTableCNF (predicate : BooleanFunction r) : CNFFormula r := by
  classical
  exact
    { clauses :=
        ((Finset.univ.filter fun assignment : SignCube r ↦ predicate assignment = 1).toList.map
          excludingClause) }

/-- The truth-table CNF has at most one clause per Boolean input. -/
theorem truthTableCNF_size_le (predicate : BooleanFunction r) :
    (truthTableCNF predicate).size ≤ 2 ^ r := by
  classical
  simp only [truthTableCNF, CNFFormula.size, List.length_map, Finset.length_toList]
  exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi, SignCube, Sign])

/-- Every truth-table clause contains exactly one literal per input coordinate. -/
theorem truthTableCNF_clause_width
    (predicate : BooleanFunction r) {clause : DNFTerm r}
    (hclause : clause ∈ (truthTableCNF predicate).clauses) :
    clause.width = r := by
  classical
  simp only [truthTableCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and] at hclause
  obtain ⟨assignment, _hfalse, rfl⟩ := hclause
  exact excludingClause_width assignment

/-- The truth-table construction represents its predicate exactly. -/
theorem truthTableCNF_eval_eq_neg_one_iff
    (predicate : BooleanFunction r) (assignment : SignCube r) :
    (truthTableCNF predicate).eval assignment = -1 ↔
      predicate assignment = -1 := by
  classical
  rw [CNFFormula.eval_eq_neg_one_iff]
  constructor
  · intro hall
    rcases Int.units_eq_one_or (predicate assignment) with hfalse | htrue
    · have hmem : excludingClause assignment ∈ (truthTableCNF predicate).clauses := by
        simp only [truthTableCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨assignment, hfalse, rfl⟩
      have := hall (excludingClause assignment) hmem
      exact False.elim ((excludingClause_eval_eq_neg_one_iff assignment assignment).mp this rfl)
    · exact htrue
  · intro htrue clause hclause
    simp only [truthTableCNF, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] at hclause
    obtain ⟨excluded, hfalse, rfl⟩ := hclause
    apply (excludingClause_eval_eq_neg_one_iff excluded assignment).2
    intro heq
    subst excluded
    rw [htrue] at hfalse
    norm_num at hfalse

/-- The truth-table CNF has width at most its input dimension. -/
theorem truthTableCNF_width_le (predicate : BooleanFunction r) :
    (truthTableCNF predicate).width ≤ r := by
  rw [show (truthTableCNF predicate).width =
      (DNFFormula.mk (truthTableCNF predicate).clauses).width by rfl,
    DNFFormula.width_le_iff]
  intro clause hclause
  exact (truthTableCNF_clause_width predicate hclause).le

/-! ## Seedwise three-query CNF reductions -/

/-- Replace the absent slots of an at-most-`r`-query transcript by arbitrary bits without
changing the values in the present slots. -/
def localTranscript
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed)
    (bits : Fin r → Bool) : Fin r → Option Bool :=
  fun j ↦ (V.verifier.queries seed j).map fun _ ↦ bits j

/-- Sign-valued acceptance predicate seen at one verifier seed. -/
def localAcceptancePredicate
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) :
    BooleanFunction r :=
  fun assignment ↦
    if V.verifier.accept seed
        (localTranscript V seed fun j ↦ pcppBoolSignEquiv.symm (assignment j)) = true
    then -1 else 1

@[simp] theorem localAcceptancePredicate_eq_neg_one_iff
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed)
    (assignment : SignCube r) :
    localAcceptancePredicate V seed assignment = -1 ↔
      V.verifier.accept seed
        (localTranscript V seed fun j ↦ pcppBoolSignEquiv.symm (assignment j)) = true := by
  simp [localAcceptancePredicate]

/-- A seedwise reduction of every local acceptance predicate to a canonical nonempty CNF of width
at most three.  The final occurrence view makes exactly three queries, repeating literals only when
a canonical clause has width one or two.  The `K` auxiliary coordinates and `K` clauses are uniform
across seeds, so they can be packed into one finite PCPP proof. -/
structure SeedwiseThreeCNFReduction
    (V : PCPPSystem Bool n proofLength r) (K : ℕ) where
  /-- The local clause family is nonempty. -/
  positive : 0 < K
  /-- Exactly `K` canonical clauses over the queried bits followed by `K` proof bits.  Canonical
  clauses retain distinct indices; the final three-query view may repeat a literal occurrence. -/
  formula : V.verifier.Seed → CNFFormula (r + K)
  /-- The clause list has the uniform advertised length. -/
  size_eq : ∀ seed, (formula seed).size = K
  /-- Every canonical clause has at least one literal. -/
  clause_nonempty : ∀ seed clause, clause ∈ (formula seed).clauses → 0 < clause.width
  /-- Every canonical clause has at most three literals. -/
  clause_width_le_three : ∀ seed clause, clause ∈ (formula seed).clauses → clause.width ≤ 3
  /-- A locally accepting transcript extends to a satisfying auxiliary assignment. -/
  complete : ∀ seed bits,
    V.verifier.accept seed (localTranscript V seed bits) = true →
      ∃ auxiliaries : SignCube K,
        (formula seed).eval
          (extendCNFAssignment (fun j ↦ pcppBoolSignEquiv (bits j)) auxiliaries) = -1
  /-- A satisfying auxiliary assignment certifies that the original local predicate accepts. -/
  sound : ∀ seed bits auxiliaries,
    (formula seed).eval
        (extendCNFAssignment (fun j ↦ pcppBoolSignEquiv (bits j)) auxiliaries) = -1 →
      V.verifier.accept seed (localTranscript V seed bits) = true

/-! ## Padding canonical exact-three CNFs -/

/-- Embed an original-plus-local-auxiliary coordinate range into the prefix of a larger uniform
auxiliary block. -/
def localPrefixEmbedding {a K : ℕ} (haK : a ≤ K) :
    Fin (r + a) ↪ Fin (r + K) :=
  finSumFinEquiv.symm.toEmbedding |>.trans
    ((Function.Embedding.refl (Fin r)).sumMap (Fin.castLEEmb haK)) |>.trans
      finSumFinEquiv.toEmbedding

@[simp] theorem localPrefixEmbedding_castAdd {a K : ℕ} (haK : a ≤ K)
    (i : Fin r) :
    localPrefixEmbedding haK (Fin.castAdd a i) = Fin.castAdd K i := by
  simp [localPrefixEmbedding]

@[simp] theorem localPrefixEmbedding_natAdd {a K : ℕ} (haK : a ≤ K)
    (i : Fin a) :
    localPrefixEmbedding haK (Fin.natAdd r i) =
      Fin.natAdd r (Fin.castLE haK i) := by
  simp [localPrefixEmbedding]

/-- Lift a literal along the prefix embedding of its auxiliary variables. -/
def liftLocalLiteral {a K : ℕ} (haK : a ≤ K)
    (literal : Literal (r + a)) : Literal (r + K) where
  index := localPrefixEmbedding haK literal.index
  required := literal.required

/-- Lift a canonical clause along an injective coordinate embedding. -/
def liftLocalClause {a K : ℕ} (haK : a ≤ K)
    (clause : DNFTerm (r + a)) : DNFTerm (r + K) where
  literals := clause.literals.map (liftLocalLiteral haK)
  nodupIndices := by
    simpa [List.map_map, Function.comp_def, liftLocalLiteral] using
      clause.nodupIndices.map (localPrefixEmbedding haK).injective

@[simp] theorem liftLocalClause_width {a K : ℕ} (haK : a ≤ K)
    (clause : DNFTerm (r + a)) :
    (liftLocalClause haK clause).width = clause.width := by
  simp [liftLocalClause, DNFTerm.width]

/-- Restrict a uniform local assignment to the coordinates used before padding. -/
def restrictLocalAssignment {a K : ℕ} (haK : a ≤ K)
    (assignment : SignCube (r + K)) : SignCube (r + a) :=
  fun i ↦ assignment (localPrefixEmbedding haK i)

/-- Lifting a clause preserves its evaluation after restriction. -/
theorem liftLocalClause_eval_eq_neg_one_iff {a K : ℕ} (haK : a ≤ K)
    (clause : DNFTerm (r + a)) (assignment : SignCube (r + K)) :
    CNFFormula.clauseEval (liftLocalClause haK clause) assignment = -1 ↔
      CNFFormula.clauseEval clause (restrictLocalAssignment haK assignment) = -1 := by
  rw [CNFFormula.clauseEval_eq_neg_one_iff,
    CNFFormula.clauseEval_eq_neg_one_iff]
  constructor
  · rintro ⟨literal, hliteral, hliteralValue⟩
    simp only [liftLocalClause, List.mem_map] at hliteral
    obtain ⟨original, horiginal, rfl⟩ := hliteral
    exact ⟨original, horiginal, hliteralValue⟩
  · rintro ⟨literal, hliteral, hliteralValue⟩
    exact ⟨liftLocalLiteral haK literal, List.mem_map_of_mem hliteral, hliteralValue⟩

/-- Three fresh auxiliary coordinates immediately following a used prefix. -/
def fillerAuxiliaryIndex {a K : ℕ} (hgap : a + 3 ≤ K) (j : Fin 3) :
    Fin (r + K) :=
  Fin.natAdd r ⟨a + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 a) hgap⟩

theorem fillerAuxiliaryIndex_injective {a K : ℕ} (hgap : a + 3 ≤ K) :
    Function.Injective (fillerAuxiliaryIndex (r := r) hgap) := by
  intro first second heq
  have haux := Fin.natAdd_injective K r heq
  have hval : a + first.1 = a + second.1 := congrArg Fin.val haux
  apply Fin.ext
  exact Nat.add_left_cancel hval

/-- A genuine exactly-three-literal filler clause on fresh auxiliary coordinates. -/
def fillerClause {a K : ℕ} (hgap : a + 3 ≤ K) : DNFTerm (r + K) :=
  DNFTerm.ofThree
    { index := fillerAuxiliaryIndex (r := r) hgap 0, required := -1 }
    { index := fillerAuxiliaryIndex (r := r) hgap 1, required := -1 }
    { index := fillerAuxiliaryIndex (r := r) hgap 2, required := -1 }
    (fun heq ↦ (by decide : (0 : Fin 3) ≠ 1)
      (fillerAuxiliaryIndex_injective hgap heq))
    (fun heq ↦ (by decide : (0 : Fin 3) ≠ 2)
      (fillerAuxiliaryIndex_injective hgap heq))
    (fun heq ↦ (by decide : (1 : Fin 3) ≠ 2)
      (fillerAuxiliaryIndex_injective hgap heq))

@[simp] theorem fillerClause_width {a K : ℕ} (hgap : a + 3 ≤ K) :
    (fillerClause (r := r) hgap).width = 3 := rfl

/-- Pad a canonical exact-three CNF to exactly `K` clauses and `K` auxiliary coordinates.
Indices beyond the original clause list select a fixed satisfiable exactly-three-literal clause. -/
def padThreeCNF {a K : ℕ} (formula : CNFFormula (r + a))
    (_hsize : formula.size ≤ K) (hgap : a + 3 ≤ K) :
    CNFFormula (r + K) where
  clauses := List.ofFn fun q : Fin K ↦
    if hq : q.1 < formula.size then
      liftLocalClause (r := r) (Nat.le_trans (Nat.le_add_right a 3) hgap)
        (formula.clauseAt ⟨q.1, hq⟩)
    else fillerClause (r := r) hgap

@[simp] theorem padThreeCNF_size {a K : ℕ} (formula : CNFFormula (r + a))
    (hsize : formula.size ≤ K) (hgap : a + 3 ≤ K) :
    (padThreeCNF formula hsize hgap).size = K := by
  simp [padThreeCNF, CNFFormula.size]

/-- Padding preserves the exact-three-literal property. -/
theorem padThreeCNF_clause_width_eq_three {a K : ℕ}
    (formula : CNFFormula (r + a))
    (hthree : ∀ clause ∈ formula.clauses, clause.width = 3)
    (hsize : formula.size ≤ K) (hgap : a + 3 ≤ K)
    {clause : DNFTerm (r + K)}
    (hclause : clause ∈ (padThreeCNF formula hsize hgap).clauses) :
    clause.width = 3 := by
  simp only [padThreeCNF, List.mem_ofFn] at hclause
  obtain ⟨q, rfl⟩ := hclause
  split_ifs with hq
  · rw [liftLocalClause_width]
    exact hthree _ (formula.clauseAt_mem ⟨q.1, hq⟩)
  · exact fillerClause_width hgap

/-- Extend a local auxiliary assignment to the uniform block, filling every unused coordinate
with sign `-1` so that the filler clauses are satisfied. -/
def padAuxiliaryAssignment {a K : ℕ} (_haK : a ≤ K)
    (auxiliaries : SignCube a) : SignCube K :=
  fun i ↦ if hi : i.1 < a then auxiliaries ⟨i.1, hi⟩ else -1

@[simp] theorem padAuxiliaryAssignment_castLE {a K : ℕ} (haK : a ≤ K)
    (auxiliaries : SignCube a) (i : Fin a) :
    padAuxiliaryAssignment haK auxiliaries (Fin.castLE haK i) = auxiliaries i := by
  simp [padAuxiliaryAssignment, i.2]

@[simp] theorem padAuxiliaryAssignment_filler {a K : ℕ} (haK : a ≤ K)
    (hgap : a + 3 ≤ K) (auxiliaries : SignCube a) (j : Fin 3) :
    padAuxiliaryAssignment haK auxiliaries
        ⟨a + j.1, lt_of_lt_of_le (Nat.add_lt_add_left j.2 a) hgap⟩ = -1 := by
  simp [padAuxiliaryAssignment]

/-- Read the used prefix of a uniform auxiliary assignment. -/
def prefixAuxiliaryAssignment {a K : ℕ} (haK : a ≤ K)
    (auxiliaries : SignCube K) : SignCube a :=
  fun i ↦ auxiliaries (Fin.castLE haK i)

@[simp] theorem restrictLocalAssignment_extend_pad {a K : ℕ} (haK : a ≤ K)
    (original : SignCube r) (auxiliaries : SignCube a) :
    restrictLocalAssignment haK
        (extendCNFAssignment original (padAuxiliaryAssignment haK auxiliaries)) =
      extendCNFAssignment original auxiliaries := by
  funext i
  obtain ⟨coordinate, rfl⟩ := finSumFinEquiv.surjective i
  cases coordinate with
  | inl originalIndex => simp [restrictLocalAssignment]
  | inr auxiliaryIndex => simp [restrictLocalAssignment]

@[simp] theorem restrictLocalAssignment_extend_prefix {a K : ℕ} (haK : a ≤ K)
    (original : SignCube r) (auxiliaries : SignCube K) :
    restrictLocalAssignment haK (extendCNFAssignment original auxiliaries) =
      extendCNFAssignment original (prefixAuxiliaryAssignment haK auxiliaries) := by
  funext i
  obtain ⟨coordinate, rfl⟩ := finSumFinEquiv.surjective i
  cases coordinate with
  | inl originalIndex => simp [restrictLocalAssignment]
  | inr auxiliaryIndex => simp [restrictLocalAssignment, prefixAuxiliaryAssignment]

/-- A satisfying assignment of the unpadded formula extends to the uniform padded formula. -/
theorem padThreeCNF_complete {a K : ℕ} (formula : CNFFormula (r + a))
    (hsize : formula.size ≤ K) (hgap : a + 3 ≤ K)
    (original : SignCube r) (auxiliaries : SignCube a)
    (hformula : formula.eval (extendCNFAssignment original auxiliaries) = -1) :
    (padThreeCNF formula hsize hgap).eval
        (extendCNFAssignment original
          (padAuxiliaryAssignment
            (Nat.le_trans (Nat.le_add_right a 3) hgap) auxiliaries)) = -1 := by
  rw [CNFFormula.eval_eq_neg_one_iff] at hformula ⊢
  intro clause hclause
  simp only [padThreeCNF, List.mem_ofFn] at hclause
  obtain ⟨q, rfl⟩ := hclause
  split_ifs with hq
  · apply (liftLocalClause_eval_eq_neg_one_iff _ _ _).2
    rw [restrictLocalAssignment_extend_pad]
    exact hformula _ (formula.clauseAt_mem ⟨q.1, hq⟩)
  · rw [CNFFormula.clauseEval_eq_neg_one_iff]
    refine ⟨{ index := fillerAuxiliaryIndex (r := r) hgap 0, required := -1 }, ?_, ?_⟩
    · simp [fillerClause, DNFTerm.ofThree]
    · rw [show fillerAuxiliaryIndex (r := r) hgap 0 =
          Fin.natAdd r
            ⟨a + (0 : Fin 3).1,
              lt_of_lt_of_le (Nat.add_lt_add_left (0 : Fin 3).2 a) hgap⟩ by rfl,
        extendCNFAssignment_natAdd]
      exact padAuxiliaryAssignment_filler
        (Nat.le_trans (Nat.le_add_right a 3) hgap) hgap auxiliaries 0

/-- Satisfaction of the uniform padded formula implies satisfaction of its unpadded prefix. -/
theorem padThreeCNF_sound {a K : ℕ} (formula : CNFFormula (r + a))
    (hsize : formula.size ≤ K) (hgap : a + 3 ≤ K)
    (original : SignCube r) (auxiliaries : SignCube K)
    (hpadded : (padThreeCNF formula hsize hgap).eval
      (extendCNFAssignment original auxiliaries) = -1) :
    formula.eval
        (extendCNFAssignment original
          (prefixAuxiliaryAssignment
            (Nat.le_trans (Nat.le_add_right a 3) hgap) auxiliaries)) = -1 := by
  rw [CNFFormula.eval_eq_neg_one_iff] at hpadded ⊢
  intro clause hclause
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hclause
  let clauseIndex : Fin formula.size := ⟨i.1, i.2⟩
  let paddedIndex : Fin K := Fin.castLE hsize clauseIndex
  have hindex : paddedIndex.1 < formula.size := clauseIndex.2
  have hclauseAt : formula.clauseAt clauseIndex = clause := by
    simpa [CNFFormula.clauseAt, clauseIndex] using hi
  have hpaddedIndex :
      (⟨paddedIndex.1, hindex⟩ : Fin formula.size) = clauseIndex := by
    apply Fin.ext
    rfl
  have hlifted :
      CNFFormula.clauseEval
          (liftLocalClause (r := r)
            (Nat.le_trans (Nat.le_add_right a 3) hgap) clause)
          (extendCNFAssignment original auxiliaries) = -1 := by
    apply hpadded
    simp only [padThreeCNF, List.mem_ofFn]
    refine ⟨paddedIndex, ?_⟩
    rw [dif_pos hindex, hpaddedIndex, hclauseAt]
  apply (liftLocalClause_eval_eq_neg_one_iff _ _ _).1 at hlifted
  rw [restrictLocalAssignment_extend_prefix] at hlifted
  exact hlifted

/-! ## The canonical Exercise 7.12 local reduction -/

/-- If a Tseitin chain starts with exactly three more literals than auxiliary variables, every
clause in the chain contains exactly three literals. -/
theorem tseitinClauseChain_clause_length_eq_three {N : ℕ} :
    ∀ (literals auxiliaries : List (Literal N)),
      literals.length = auxiliaries.length + 3 →
        ∀ clause ∈ tseitinClauseChain literals auxiliaries, clause.length = 3
  | first :: second :: third :: fourth :: rest, auxiliary :: remaining,
      hlength, clause, hclause => by
      simp only [tseitinClauseChain, List.mem_cons] at hclause
      rcases hclause with rfl | hclause
      · rfl
      · apply tseitinClauseChain_clause_length_eq_three
          (auxiliary.negate :: third :: fourth :: rest) remaining
        · simp only [List.length_cons] at hlength ⊢
          omega
        · exact hclause
  | first :: second :: third :: fourth :: rest, [], hlength, clause, hclause => by
      simp only [List.length_cons, List.length_nil] at hlength
      omega
  | [], auxiliaries, hlength, clause, hclause => by
      simp at hlength
  | [first], auxiliaries, hlength, clause, hclause => by
      simp at hlength
  | [first, second], auxiliaries, hlength, clause, hclause => by
      simp at hlength
  | [first, second, third], _auxiliaries, hlength, clause, hclause => by
      have hclauseEq : clause = [first, second, third] := by
        simpa [tseitinClauseChain] using hclause
      subst clause
      rfl
termination_by literals _ => literals.length

/-- The exact per-seed clause and proof budget in Exercise 7.12. -/
def threeQueryBudget (r : ℕ) : ℕ :=
  r * 2 ^ r

/-- Truth-table CNF of one seed's local acceptance predicate. -/
noncomputable def seedAcceptanceCNF
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) :
    CNFFormula r :=
  truthTableCNF (localAcceptancePredicate V seed)

/-- Exercise 7.11's clause chain applied to one seed's acceptance truth table. -/
noncomputable def seedWidthThreeCNF
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) :
    CNFFormula (r + (r - 3) * (seedAcceptanceCNF V seed).size) :=
  widthThreeTseitin (seedAcceptanceCNF V seed) r

theorem seedAcceptanceCNF_size_le
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) :
    (seedAcceptanceCNF V seed).size ≤ 2 ^ r :=
  truthTableCNF_size_le _

theorem seedAcceptanceCNF_width_le
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) :
    (seedAcceptanceCNF V seed).width ≤ r :=
  truthTableCNF_width_le _

/-- The unpadded seed CNF uses at most `r * 2 ^ r` clauses. -/
theorem seedWidthThreeCNF_size_le
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed)
    (hr : 3 ≤ r) :
    (seedWidthThreeCNF V seed).size ≤ threeQueryBudget r := by
  apply (widthThreeTseitin_size_le (seedAcceptanceCNF V seed) hr
    (seedAcceptanceCNF_width_le V seed)).trans
  unfold threeQueryBudget
  exact (Nat.mul_le_mul_left (r - 2) (seedAcceptanceCNF_size_le V seed)).trans
    (Nat.mul_le_mul_right (2 ^ r) (Nat.sub_le r 2))

/-- The local Tseitin auxiliaries leave room for the three fresh filler coordinates. -/
theorem seedWidthThreeCNF_auxiliary_add_three_le
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed)
    (hr : 3 ≤ r) :
    (r - 3) * (seedAcceptanceCNF V seed).size + 3 ≤ threeQueryBudget r := by
  have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  calc
    (r - 3) * (seedAcceptanceCNF V seed).size + 3 ≤
        (r - 3) * 2 ^ r + 3 :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left (r - 3) (seedAcceptanceCNF_size_le V seed)) 3
    _ ≤ (r - 3) * 2 ^ r + 3 * 2 ^ r :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 3 hpow) _
    _ = ((r - 3) + 3) * 2 ^ r := by rw [Nat.add_mul]
    _ = threeQueryBudget r := by rw [Nat.sub_add_cancel hr]; rfl

/-- Every clause produced from a full width-`r` truth-table clause has exactly three literals. -/
theorem seedWidthThreeCNF_clause_width_eq_three
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed)
    (hr : 3 ≤ r) {clause : DNFTerm
      (r + (r - 3) * (seedAcceptanceCNF V seed).size)}
    (hclause : clause ∈ (seedWidthThreeCNF V seed).clauses) :
    clause.width = 3 := by
  simp only [seedWidthThreeCNF, widthThreeTseitin, List.mem_flatten,
    List.mem_ofFn] at hclause
  obtain ⟨block, ⟨i, rfl⟩, hclause⟩ := hclause
  rw [widthThreeTseitinClauseBlock, tseitinClauseTerms, List.mem_pmap] at hclause
  obtain ⟨rawClause, hrawClause, rfl⟩ := hclause
  change rawClause.length = 3
  apply tseitinClauseChain_clause_length_eq_three _ _ _ rawClause hrawClause
  rw [length_tseitinLiftLiterals, length_tseitinAuxiliaryLiterals]
  have hwidth := truthTableCNF_clause_width (localAcceptancePredicate V seed)
    ((seedAcceptanceCNF V seed).clauseAt_mem i)
  change ((seedAcceptanceCNF V seed).clauseAt i).literals.length = r at hwidth
  simpa [hwidth, Nat.sub_add_cancel hr]

/-- The canonical seedwise exact-three reduction used by the composed verifier. -/
noncomputable def canonicalSeedwiseThreeCNFReduction
    (V : PCPPSystem Bool n proofLength r) (hr : 3 ≤ r) :
    SeedwiseThreeCNFReduction V (threeQueryBudget r) where
  positive := by
    unfold threeQueryBudget
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    exact Nat.mul_pos (lt_of_lt_of_le (by decide) hr) (Nat.zero_lt_of_lt hpow)
  formula seed :=
    padThreeCNF (seedWidthThreeCNF V seed)
      (seedWidthThreeCNF_size_le V seed hr)
      (seedWidthThreeCNF_auxiliary_add_three_le V seed hr)
  size_eq seed := padThreeCNF_size _ _ _
  clause_nonempty seed clause hclause := by
    have hwidth := padThreeCNF_clause_width_eq_three (seedWidthThreeCNF V seed)
      (fun localClause hlocal ↦
        seedWidthThreeCNF_clause_width_eq_three V seed hr hlocal)
      _ _ hclause
    omega
  clause_width_le_three seed clause hclause :=
    (padThreeCNF_clause_width_eq_three (seedWidthThreeCNF V seed)
      (fun localClause hlocal ↦
        seedWidthThreeCNF_clause_width_eq_three V seed hr hlocal)
      _ _ hclause).le
  complete seed bits haccept := by
    let assignment : SignCube r := fun j ↦ pcppBoolSignEquiv (bits j)
    have htruth : (seedAcceptanceCNF V seed).eval assignment = -1 := by
      apply (truthTableCNF_eval_eq_neg_one_iff _ assignment).2
      apply (localAcceptancePredicate_eq_neg_one_iff V seed assignment).2
      simpa [assignment, localTranscript] using haccept
    obtain ⟨chainProof, hchain⟩ :=
      widthThreeTseitin_complete (seedAcceptanceCNF V seed) r assignment htruth
    refine ⟨padAuxiliaryAssignment
      (Nat.le_trans (Nat.le_add_right
        ((r - 3) * (seedAcceptanceCNF V seed).size) 3)
        (seedWidthThreeCNF_auxiliary_add_three_le V seed hr)) chainProof, ?_⟩
    exact padThreeCNF_complete (seedWidthThreeCNF V seed)
      (seedWidthThreeCNF_size_le V seed hr)
      (seedWidthThreeCNF_auxiliary_add_three_le V seed hr)
      assignment chainProof hchain
  sound seed bits auxiliaries hpadded := by
    let assignment : SignCube r := fun j ↦ pcppBoolSignEquiv (bits j)
    have hchain := padThreeCNF_sound (seedWidthThreeCNF V seed)
      (seedWidthThreeCNF_size_le V seed hr)
      (seedWidthThreeCNF_auxiliary_add_three_le V seed hr)
      assignment auxiliaries hpadded
    have htruth := widthThreeTseitin_sound (seedAcceptanceCNF V seed) r _ hchain
    have htruth' : (seedAcceptanceCNF V seed).eval assignment = -1 := by
      simpa [restrictCNFAssignment] using htruth
    have hpredicate :=
      (truthTableCNF_eval_eq_neg_one_iff (localAcceptancePredicate V seed) assignment).1 htruth'
    simpa [assignment, localTranscript] using
      (localAcceptancePredicate_eq_neg_one_iff V seed assignment).1 hpredicate

/-! ## One- and two-query endpoints -/

theorem truthTableCNF_size_le_threeQueryBudget (hr : 0 < r)
    (predicate : BooleanFunction r) :
    (truthTableCNF predicate).size ≤ threeQueryBudget r := by
  unfold threeQueryBudget
  exact (truthTableCNF_size_le predicate).trans
    (Nat.le_mul_of_pos_left (2 ^ r) hr)

/-- A unit filler clause on the first auxiliary bit.  It is used only when a local acceptance
predicate is tautological and hence has no truth-table clauses. -/
def smallQueryFillerClause (r K : ℕ) (hK : 0 < K) : DNFTerm (r + K) :=
  DNFTerm.ofOne
    { index := Fin.natAdd r ⟨0, hK⟩
      required := -1 }

@[simp] theorem smallQueryFillerClause_width (r K : ℕ) (hK : 0 < K) :
    (smallQueryFillerClause r K hK).width = 1 := rfl

/-- At query counts one and two, no Tseitin variables are needed.  Canonical clauses stay
duplicate-free; selecting a clause past the truth-table list repeats its first clause. -/
noncomputable def smallQuerySeedCNF
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r)
    (seed : V.verifier.Seed) : CNFFormula (r + threeQueryBudget r) where
  clauses := List.ofFn fun q : Fin (threeQueryBudget r) ↦
    if hq : q.1 < (seedAcceptanceCNF V seed).size then
      liftLocalClause (r := r) (a := 0) (Nat.zero_le _) <|
        (seedAcceptanceCNF V seed).clauseAt ⟨q.1, hq⟩
    else if hnonempty : 0 < (seedAcceptanceCNF V seed).size then
      liftLocalClause (r := r) (a := 0) (Nat.zero_le _) <|
        (seedAcceptanceCNF V seed).clauseAt ⟨0, hnonempty⟩
    else
      smallQueryFillerClause r (threeQueryBudget r) <| by
        unfold threeQueryBudget
        exact Nat.mul_pos hr (pow_pos (by decide) _)

@[simp] theorem smallQuerySeedCNF_size
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r)
    (seed : V.verifier.Seed) :
    (smallQuerySeedCNF V hr seed).size = threeQueryBudget r := by
  simp [smallQuerySeedCNF, CNFFormula.size]

/-- Lifting a clause from the original queried coordinates into a uniform auxiliary suffix
preserves its value. -/
theorem liftOriginalClause_eval_eq_neg_one_iff {K : ℕ}
    (clause : DNFTerm r) (original : SignCube r) (auxiliaries : SignCube K) :
    CNFFormula.clauseEval
        (liftLocalClause (r := r) (a := 0) (Nat.zero_le K) clause)
        (extendCNFAssignment original auxiliaries) = -1 ↔
      CNFFormula.clauseEval clause original = -1 := by
  rw [liftLocalClause_eval_eq_neg_one_iff]
  have hrestrict : restrictLocalAssignment (r := r) (a := 0) (Nat.zero_le K)
      (extendCNFAssignment original auxiliaries) = original := by
    funext i
    obtain ⟨summand, rfl⟩ := finSumFinEquiv.surjective i
    cases summand with
    | inl originalIndex =>
        have hsum : finSumFinEquiv (m := r) (n := 0) (Sum.inl originalIndex) =
            Fin.castAdd 0 originalIndex := rfl
        rw [hsum]
        change extendCNFAssignment original auxiliaries
            (localPrefixEmbedding (r := r) (a := 0) (Nat.zero_le K)
              (Fin.castAdd 0 originalIndex)) = original originalIndex
        rw [localPrefixEmbedding_castAdd, extendCNFAssignment_castAdd]
    | inr impossible => exact Fin.elim0 impossible
  rw [hrestrict]

theorem smallQuerySeedCNF_clause_nonempty
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r)
    (seed : V.verifier.Seed) {clause : DNFTerm (r + threeQueryBudget r)}
    (hclause : clause ∈ (smallQuerySeedCNF V hr seed).clauses) :
    0 < clause.width := by
  simp only [smallQuerySeedCNF, List.mem_ofFn] at hclause
  obtain ⟨q, rfl⟩ := hclause
  split_ifs with hq hnonempty
  · rw [liftLocalClause_width,
      truthTableCNF_clause_width (localAcceptancePredicate V seed)
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨q.1, hq⟩)]
    exact hr
  · rw [liftLocalClause_width,
      truthTableCNF_clause_width (localAcceptancePredicate V seed)
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨0, hnonempty⟩)]
    exact hr
  · simp

theorem smallQuerySeedCNF_clause_width_le_three
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r) (hsmall : r < 3)
    (seed : V.verifier.Seed) {clause : DNFTerm (r + threeQueryBudget r)}
    (hclause : clause ∈ (smallQuerySeedCNF V hr seed).clauses) :
    clause.width ≤ 3 := by
  simp only [smallQuerySeedCNF, List.mem_ofFn] at hclause
  obtain ⟨q, rfl⟩ := hclause
  split_ifs with hq hnonempty
  · rw [liftLocalClause_width,
      truthTableCNF_clause_width (localAcceptancePredicate V seed)
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨q.1, hq⟩)]
    exact hsmall.le
  · rw [liftLocalClause_width,
      truthTableCNF_clause_width (localAcceptancePredicate V seed)
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨0, hnonempty⟩)]
    exact hsmall.le
  · simp

/-- Seedwise three-literal occurrence reduction for the one- and two-query endpoints. -/
noncomputable def smallQuerySeedwiseThreeCNFReduction
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r) (hsmall : r < 3) :
    SeedwiseThreeCNFReduction V (threeQueryBudget r) where
  positive := by
    unfold threeQueryBudget
    exact Nat.mul_pos hr (pow_pos (by decide) _)
  formula seed := smallQuerySeedCNF V hr seed
  size_eq seed := smallQuerySeedCNF_size V hr seed
  clause_nonempty seed clause hclause :=
    smallQuerySeedCNF_clause_nonempty V hr seed hclause
  clause_width_le_three seed clause hclause :=
    smallQuerySeedCNF_clause_width_le_three V hr hsmall seed hclause
  complete seed bits haccept := by
    let assignment : SignCube r := fun j ↦ pcppBoolSignEquiv (bits j)
    have htruth : (seedAcceptanceCNF V seed).eval assignment = -1 := by
      apply (truthTableCNF_eval_eq_neg_one_iff _ assignment).2
      apply (localAcceptancePredicate_eq_neg_one_iff V seed assignment).2
      simpa [assignment, localTranscript] using haccept
    refine ⟨fun _ ↦ -1, ?_⟩
    rw [CNFFormula.eval_eq_neg_one_iff]
    intro clause hclause
    simp only [smallQuerySeedCNF, List.mem_ofFn] at hclause
    obtain ⟨q, rfl⟩ := hclause
    split_ifs with hq hnonempty
    · apply (liftOriginalClause_eval_eq_neg_one_iff _ assignment _).2
      exact (CNFFormula.eval_eq_neg_one_iff _ _).1 htruth _
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨q.1, hq⟩)
    · apply (liftOriginalClause_eval_eq_neg_one_iff _ assignment _).2
      exact (CNFFormula.eval_eq_neg_one_iff _ _).1 htruth _
        ((seedAcceptanceCNF V seed).clauseAt_mem ⟨0, hnonempty⟩)
    · rw [CNFFormula.clauseEval_eq_neg_one_iff]
      let hK : 0 < threeQueryBudget r := by
        unfold threeQueryBudget
        exact Nat.mul_pos hr (pow_pos (by decide) _)
      let fillerLiteral : Literal (r + threeQueryBudget r) :=
        { index := Fin.natAdd r ⟨0, hK⟩
          required := -1 }
      refine ⟨fillerLiteral, ?_, ?_⟩
      · simp [smallQueryFillerClause, DNFTerm.ofOne, fillerLiteral]
      · rw [show fillerLiteral.index = Fin.natAdd r ⟨0, hK⟩ by rfl,
          show fillerLiteral.required = -1 by rfl,
          extendCNFAssignment_natAdd]
  sound seed bits auxiliaries hpadded := by
    let assignment : SignCube r := fun j ↦ pcppBoolSignEquiv (bits j)
    have htruth : (seedAcceptanceCNF V seed).eval assignment = -1 := by
      rw [CNFFormula.eval_eq_neg_one_iff]
      intro clause hclause
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hclause
      let clauseIndex : Fin (seedAcceptanceCNF V seed).size := ⟨i.1, i.2⟩
      let q : Fin (threeQueryBudget r) :=
        Fin.castLE (truthTableCNF_size_le_threeQueryBudget hr
          (localAcceptancePredicate V seed)) clauseIndex
      have hq : q.1 < (seedAcceptanceCNF V seed).size := clauseIndex.2
      have hclauseAt : (seedAcceptanceCNF V seed).clauseAt clauseIndex = clause := by
        simpa [CNFFormula.clauseAt, clauseIndex] using hi
      have hlifted : CNFFormula.clauseEval
          (liftLocalClause (r := r) (a := 0) (Nat.zero_le _) clause)
          (extendCNFAssignment assignment auxiliaries) = -1 := by
        have hall := (CNFFormula.eval_eq_neg_one_iff _ _).1 hpadded
        apply hall
        simp only [smallQuerySeedCNF, List.mem_ofFn]
        refine ⟨q, ?_⟩
        have hqIndex : (⟨q.1, hq⟩ : Fin (seedAcceptanceCNF V seed).size) =
            clauseIndex := by
          apply Fin.ext
          rfl
        rw [dif_pos hq, hqIndex, hclauseAt]
      exact (liftOriginalClause_eval_eq_neg_one_iff clause assignment auxiliaries).1 hlifted
    have hpredicate :=
      (truthTableCNF_eval_eq_neg_one_iff (localAcceptancePredicate V seed) assignment).1 htruth
    simpa [assignment, localTranscript] using
      (localAcceptancePredicate_eq_neg_one_iff V seed assignment).1 hpredicate

/-- The canonical positive-query-count local reduction, dispatching to the literal-occurrence
endpoint construction at widths one and two and to Tseitin chains from width three onward. -/
noncomputable def positiveSeedwiseThreeCNFReduction
    (V : PCPPSystem Bool n proofLength r) (hr : 0 < r) :
    SeedwiseThreeCNFReduction V (threeQueryBudget r) := by
  by_cases hthree : 3 ≤ r
  · exact canonicalSeedwiseThreeCNFReduction V hthree
  · exact smallQuerySeedwiseThreeCNFReduction V hr (Nat.lt_of_not_ge hthree)

/-! ## Composing the outer verifier with the seedwise CNFs -/

/-- The finite description size used in Exercise 7.12: one local predicate for every outer
verifier seed. -/
def PCPPSystem.descriptionSize (V : PCPPSystem Bool n proofLength r) : ℕ :=
  Fintype.card V.verifier.Seed

/-- The exact proof length after allocating `K` local proof bits for every seed. -/
def threeQueryProofLength (V : PCPPSystem Bool n proofLength r) (K : ℕ) : ℕ :=
  proofLength + K * V.descriptionSize

/-- Canonical enumeration of the finite outer seed space. -/
noncomputable def PCPPSystem.seedIndexEquiv
    (V : PCPPSystem Bool n proofLength r) :
    V.verifier.Seed ≃ Fin V.descriptionSize :=
  Fintype.equivFin V.verifier.Seed

/-- Use the first input coordinate when an at-most-`r` tester leaves one query slot unused. -/
def outerQueryAddress [NeZero n]
    (V : PCPPSystem Bool n proofLength r) (seed : V.verifier.Seed) (j : Fin r) :
    Sum (Fin n) (Fin proofLength) :=
  (V.verifier.queries seed j).getD (Sum.inl ⟨0, NeZero.pos n⟩)

/-- Embed an old input/proof address into the enlarged proof address space. -/
def liftOuterAddress (K seedCount : ℕ) :
    Sum (Fin n) (Fin proofLength) →
      Sum (Fin n) (Fin (proofLength + K * seedCount))
  | Sum.inl input => Sum.inl input
  | Sum.inr proof => Sum.inr (Fin.castAdd (K * seedCount) proof)

/-- Clause selected by one outer seed and one of the `K` uniformly sampled constraint slots. -/
def SeedwiseThreeCNFReduction.clause
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) : DNFTerm (r + K) :=
  (reduction.formula seed).clauseAt
    ⟨q.1, by simp [reduction.size_eq seed]⟩

theorem SeedwiseThreeCNFReduction.clause_mem
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) :
    reduction.clause seed q ∈ (reduction.formula seed).clauses :=
  (reduction.formula seed).clauseAt_mem _

theorem SeedwiseThreeCNFReduction.clause_nonempty'
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) :
    0 < (reduction.clause seed q).width :=
  reduction.clause_nonempty seed _ (reduction.clause_mem seed q)

theorem SeedwiseThreeCNFReduction.clause_width_le
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) :
    (reduction.clause seed q).width ≤ 3 :=
  reduction.clause_width_le_three seed _ (reduction.clause_mem seed q)

/-- Literal queried at one of the three positions of a selected canonical clause. -/
def SeedwiseThreeCNFReduction.literal
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) (j : Fin 3) : Literal (r + K) :=
  (reduction.clause seed q).literals.get
    ⟨j.1 % (reduction.clause seed q).width,
      Nat.mod_lt _ (reduction.clause_nonempty' seed q)⟩

theorem SeedwiseThreeCNFReduction.mem_clause_iff_exists_literal
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) (literal : Literal (r + K)) :
    literal ∈ (reduction.clause seed q).literals ↔
      ∃ j : Fin 3, reduction.literal seed q j = literal := by
  constructor
  · intro hliteral
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hliteral
    have hiBound : i.1 < 3 := by
      have hiWidth : i.1 < (reduction.clause seed q).width := i.2
      exact hiWidth.trans_le (reduction.clause_width_le seed q)
    refine ⟨⟨i.1, hiBound⟩, ?_⟩
    have hiWidth : i.1 < (reduction.clause seed q).width := i.2
    let repeatedIndex : Fin (reduction.clause seed q).literals.length :=
      ⟨i.1 % (reduction.clause seed q).width,
        Nat.mod_lt _ (reduction.clause_nonempty' seed q)⟩
    change (reduction.clause seed q).literals.get repeatedIndex = literal
    have hindex : repeatedIndex = i := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hiWidth
    rw [hindex]
    exact hi
  · rintro ⟨j, rfl⟩
    exact List.get_mem _ _

/-- Interpret a local queried-bit or auxiliary coordinate as a global address. -/
noncomputable def compositionAddress [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (_reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (coordinate : Fin (r + K)) :
    Sum (Fin n) (Fin (threeQueryProofLength V K)) :=
  match finSumFinEquiv.symm coordinate with
  | Sum.inl j =>
      liftOuterAddress K V.descriptionSize (outerQueryAddress V seed j)
  | Sum.inr auxiliary =>
      Sum.inr (Fin.natAdd proofLength
        (finProdFinEquiv (auxiliary, V.seedIndexEquiv seed)))

/-- Global address queried for one literal occurrence of one local clause. -/
noncomputable def compositionLiteralAddress [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) (j : Fin 3) :
    Sum (Fin n) (Fin (threeQueryProofLength V K)) :=
  compositionAddress reduction seed (reduction.literal seed q j).index

/-- Uniform law on the `K` local constraints, with nonemptiness obtained from the reduction
certificate rather than a global instance. -/
noncomputable def SeedwiseThreeCNFReduction.clauseDistribution
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K) : PMF (Fin K) := by
  letI : Nonempty (Fin K) := ⟨⟨0, reduction.positive⟩⟩
  exact uniformPMF (Fin K)

/-- The composed three-query verifier.  Its random seed first follows the outer verifier's law
and then selects one of the `K` canonical clauses uniformly. -/
noncomputable def composeThreeQueryVerifier [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K) :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (threeQueryProofLength V K))) Bool 3 := by
  letI : Nonempty (Fin K) := ⟨⟨0, reduction.positive⟩⟩
  letI : Fintype V.verifier.Seed := V.verifier.seedFintype
  exact
    { Seed := V.verifier.Seed × Fin K
      seedFintype := inferInstance
      distribution := V.verifier.distribution.bind fun seed ↦
        reduction.clauseDistribution.map fun q ↦ (seed, q)
      queries := fun seed j ↦
        some (compositionLiteralAddress reduction seed.1 seed.2 j)
      accept := fun seed values ↦ decide (∃ j : Fin 3,
        (values j).map pcppBoolSignEquiv =
          some (reduction.literal seed.1 seed.2 j).required) }

/-- The PCPP system carried by the composed verifier. -/
noncomputable def composeThreeQuerySystem [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K) :
    PCPPSystem Bool n (threeQueryProofLength V K) 3 where
  verifier := composeThreeQueryVerifier reduction

/-- Constructor exposing the otherwise implementation-hidden product seed of the composed
verifier. -/
def composedVerifierSeed [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (seed : V.verifier.Seed) (q : Fin K) :
    (composeThreeQueryVerifier reduction).Seed :=
  (seed, q)

/-- The composed seed distribution is the outer law followed by a uniform local-clause choice. -/
theorem composeThreeQueryVerifier_distribution [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K) :
    (composeThreeQueryVerifier reduction).distribution =
      V.verifier.distribution.bind fun seed ↦
        reduction.clauseDistribution.map fun q ↦
          composedVerifierSeed reduction seed q := rfl

/-- Local sign assignment read by a composed verifier seed from a global input/proof word. -/
noncomputable def compositionLocalAssignment [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (word : Sum (Fin n) (Fin (threeQueryProofLength V K)) → Bool)
    (seed : V.verifier.Seed) : SignCube (r + K) :=
  fun coordinate ↦ pcppBoolSignEquiv (word (compositionAddress reduction seed coordinate))

/-- One composed verifier seed accepts exactly when its selected canonical clause is true. -/
theorem composeThreeQueryVerifier_accepts_iff [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (word : Sum (Fin n) (Fin (threeQueryProofLength V K)) → Bool)
    (seed : (composeThreeQueryVerifier reduction).Seed) :
    (composeThreeQueryVerifier reduction).accepts word seed ↔
      CNFFormula.clauseEval (reduction.clause seed.1 seed.2)
        (compositionLocalAssignment reduction word seed.1) = -1 := by
  rw [NonadaptiveFunctionTester.accepts,
    CNFFormula.clauseEval_eq_neg_one_iff]
  simp only [composeThreeQueryVerifier, NonadaptiveFunctionTester.transcript_apply,
    Option.map_some, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨reduction.literal seed.1 seed.2 j,
      (reduction.mem_clause_iff_exists_literal seed.1 seed.2 _).2 ⟨j, rfl⟩, ?_⟩
    simpa [compositionLiteralAddress, compositionLocalAssignment] using Option.some.inj hj
  · rintro ⟨literal, hliteral, hliteralValue⟩
    obtain ⟨j, rfl⟩ :=
      (reduction.mem_clause_iff_exists_literal seed.1 seed.2 literal).1 hliteral
    refine ⟨j, Option.some.inj ?_⟩
    simpa [compositionLiteralAddress, compositionLocalAssignment] using hliteralValue

/-! ## Packing the local proofs -/

/-- Bits read by the outer verifier at one fixed seed, with unused slots assigned the default
queried bit. -/
def outerLocalBits [NeZero n]
    (V : PCPPSystem Bool n proofLength r) (w : Fin n → Bool)
    (proof : Fin proofLength → Bool) (seed : V.verifier.Seed) : Fin r → Bool :=
  fun j ↦ inputProofWord w proof (outerQueryAddress V seed j)

/-- Filling unused slots does not change the actual outer transcript. -/
theorem localTranscript_outerLocalBits [NeZero n]
    (V : PCPPSystem Bool n proofLength r) (w : Fin n → Bool)
    (proof : Fin proofLength → Bool) (seed : V.verifier.Seed) :
    localTranscript V seed (outerLocalBits V w proof seed) =
      V.verifier.transcript (inputProofWord w proof) seed := by
  funext j
  simp only [localTranscript, NonadaptiveFunctionTester.transcript_apply]
  cases hquery : V.verifier.queries seed j with
  | none => simp
  | some address => simp [hquery, outerLocalBits, outerQueryAddress]

/-- Choose the local CNF witness when the outer predicate accepts, and an arbitrary total
assignment otherwise. -/
noncomputable def localAuxiliaryWitness [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (seed : V.verifier.Seed) : SignCube K := by
  classical
  by_cases haccept :
      V.verifier.accept seed
        (localTranscript V seed (outerLocalBits V w proof seed)) = true
  · exact Classical.choose
      (reduction.complete seed (outerLocalBits V w proof seed) haccept)
  · exact fun _ ↦ -1

/-- The chosen local witness satisfies its seed CNF whenever the outer verifier accepts. -/
theorem localAuxiliaryWitness_satisfies [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (seed : V.verifier.Seed)
    (haccept : V.verifier.accept seed
      (localTranscript V seed (outerLocalBits V w proof seed)) = true) :
    (reduction.formula seed).eval
        (extendCNFAssignment
          (fun j ↦ pcppBoolSignEquiv (outerLocalBits V w proof seed j))
          (localAuxiliaryWitness reduction w proof seed)) = -1 := by
  classical
  simpa only [localAuxiliaryWitness, dif_pos haccept] using
    Classical.choose_spec
      (reduction.complete seed (outerLocalBits V w proof seed) haccept)

/-- Pack the old proof and one `K`-bit local CNF proof for every finite outer seed. -/
noncomputable def composeThreeQueryProof [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool) :
    Fin (threeQueryProofLength V K) → Bool :=
  fun index ↦
    match finSumFinEquiv.symm index with
    | Sum.inl oldIndex => proof oldIndex
    | Sum.inr packedIndex =>
        let positionSeed := finProdFinEquiv.symm packedIndex
        pcppBoolSignEquiv.symm
          (localAuxiliaryWitness reduction w proof
            (V.seedIndexEquiv.symm positionSeed.2) positionSeed.1)

@[simp] theorem composeThreeQueryProof_castAdd [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (i : Fin proofLength) :
    composeThreeQueryProof reduction w proof
        (Fin.castAdd (K * V.descriptionSize) i) = proof i := by
  simp [composeThreeQueryProof]

@[simp] theorem composeThreeQueryProof_natAdd [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (seed : V.verifier.Seed) (position : Fin K) :
    composeThreeQueryProof reduction w proof
        (Fin.natAdd proofLength
          (finProdFinEquiv (position, V.seedIndexEquiv seed))) =
      pcppBoolSignEquiv.symm (localAuxiliaryWitness reduction w proof seed position) := by
  simp [composeThreeQueryProof]

/-- The enlarged word agrees with the outer word on every old input/proof address. -/
theorem inputProofWord_composeThreeQueryProof_liftOuterAddress [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (address : Sum (Fin n) (Fin proofLength)) :
    inputProofWord w (composeThreeQueryProof reduction w proof)
        (liftOuterAddress K V.descriptionSize address) =
      inputProofWord w proof address := by
  cases address with
  | inl input => rfl
  | inr oldProof =>
      change composeThreeQueryProof reduction w proof
          (Fin.castAdd (K * V.descriptionSize) oldProof) = proof oldProof
      exact composeThreeQueryProof_castAdd reduction w proof oldProof

/-- At each outer seed, the packed global proof induces exactly the selected local CNF witness. -/
theorem compositionLocalAssignment_composeThreeQueryProof [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (seed : V.verifier.Seed) :
    compositionLocalAssignment reduction
        (inputProofWord w (composeThreeQueryProof reduction w proof)) seed =
      extendCNFAssignment
        (fun j ↦ pcppBoolSignEquiv (outerLocalBits V w proof seed j))
        (localAuxiliaryWitness reduction w proof seed) := by
  funext coordinate
  obtain ⟨summand, rfl⟩ := finSumFinEquiv.surjective coordinate
  cases summand with
  | inl j =>
      simp [compositionLocalAssignment, compositionAddress, outerLocalBits,
        inputProofWord_composeThreeQueryProof_liftOuterAddress]
  | inr auxiliary =>
      simp [compositionLocalAssignment, compositionAddress, inputProofWord]

private theorem acceptanceProbability_eq_one_iff_accepts_on_support
    {Domain Alphabet : Type*} {queryCount : ℕ}
    (T : NonadaptiveFunctionTester Domain Alphabet queryCount)
    (word : Domain → Alphabet) :
    T.acceptanceProbability word = 1 ↔
      ∀ seed ∈ T.distribution.support, T.accepts word seed := by
  classical
  letI : Fintype T.Seed := T.seedFintype
  constructor
  · intro hprob seed hseed
    by_contra hreject
    have hreject' : T.accept seed (T.transcript word seed) ≠ true := by
      simpa [NonadaptiveFunctionTester.accepts] using hreject
    have hweight : 0 < (T.distribution seed).toReal :=
      ENNReal.toReal_pos hseed (T.distribution.apply_ne_top seed)
    have hlt : T.acceptanceProbability word < 1 := by
      rw [NonadaptiveFunctionTester.acceptanceProbability]
      calc
        pmfExpectation T.distribution (fun seed ↦
            if T.accept seed (T.transcript word seed) = true then 1 else 0) <
            pmfExpectation T.distribution (fun _ ↦ 1) := by
          unfold pmfExpectation
          apply Finset.sum_lt_sum
          · intro x _
            change (T.distribution x).toReal *
                (if T.accept x (T.transcript word x) = true then 1 else 0) ≤
              (T.distribution x).toReal * 1
            by_cases hx : T.accept x (T.transcript word x) = true <;>
              simp [hx, ENNReal.toReal_nonneg]
          · exact ⟨seed, Finset.mem_univ seed, by simp [hreject', hweight]⟩
        _ = 1 := pmfExpectation_const_one T.distribution
    linarith
  · intro hsupport
    rw [NonadaptiveFunctionTester.acceptanceProbability]
    calc
      pmfExpectation T.distribution (fun seed ↦
          if T.accept seed (T.transcript word seed) = true then 1 else 0) =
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

/-- Perfect completeness of the outer verifier is preserved by the three-query composition. -/
theorem composeThreeQuerySystem_acceptanceProbability_eq_one [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin proofLength → Bool)
    (houter : V.acceptanceProbability w proof = 1) :
    (composeThreeQuerySystem reduction).acceptanceProbability w
        (composeThreeQueryProof reduction w proof) = 1 := by
  letI : Nonempty (Fin K) := ⟨⟨0, reduction.positive⟩⟩
  letI : Fintype V.verifier.Seed := V.verifier.seedFintype
  let combinedWord := inputProofWord w (composeThreeQueryProof reduction w proof)
  change pmfExpectation
      (V.verifier.distribution.bind fun seed ↦
        (uniformPMF (Fin K)).map fun q ↦ (seed, q))
      (fun seed ↦ if (composeThreeQueryVerifier reduction).accept seed
        ((composeThreeQueryVerifier reduction).transcript combinedWord seed) = true
        then 1 else 0) = 1
  rw [pmfExpectation_bind]
  simp_rw [pmfExpectation_map]
  calc
    pmfExpectation V.verifier.distribution (fun seed ↦
        pmfExpectation (uniformPMF (Fin K))
          ((fun selectedSeed ↦
            if (composeThreeQueryVerifier reduction).accept selectedSeed
              ((composeThreeQueryVerifier reduction).transcript combinedWord selectedSeed) = true
            then 1 else 0) ∘ fun q ↦ (seed, q))) =
      pmfExpectation V.verifier.distribution (fun _ ↦ 1) := by
        unfold pmfExpectation
        apply Finset.sum_congr rfl
        intro seed _
        by_cases hseed : seed ∈ V.verifier.distribution.support
        · have houterAccepts :
              V.verifier.accepts (inputProofWord w proof) seed :=
            (acceptanceProbability_eq_one_iff_accepts_on_support V.verifier
              (inputProofWord w proof)).1 houter seed hseed
          have hlocalAccept : V.verifier.accept seed
              (localTranscript V seed (outerLocalBits V w proof seed)) = true := by
            rw [localTranscript_outerLocalBits]
            exact houterAccepts
          have hformula :=
            localAuxiliaryWitness_satisfies reduction w proof seed hlocalAccept
          have hallClauses :=
            (CNFFormula.eval_eq_neg_one_iff (reduction.formula seed) _).1 hformula
          have hall (q : Fin K) :
              (composeThreeQueryVerifier reduction).accepts combinedWord (seed, q) := by
            apply (composeThreeQueryVerifier_accepts_iff reduction combinedWord (seed, q)).2
            rw [compositionLocalAssignment_composeThreeQueryProof]
            exact hallClauses (reduction.clause seed q) (reduction.clause_mem seed q)
          congr 1
          calc
            pmfExpectation (uniformPMF (Fin K))
                ((fun selectedSeed ↦
                  if (composeThreeQueryVerifier reduction).accept selectedSeed
                    ((composeThreeQueryVerifier reduction).transcript combinedWord selectedSeed) =
                      true
                  then 1 else 0) ∘ fun q ↦ (seed, q)) =
                pmfExpectation (uniformPMF (Fin K)) (fun _ ↦ 1) := by
                  apply congrArg (pmfExpectation (uniformPMF (Fin K)))
                  funext q
                  simp only [Function.comp_apply]
                  rw [if_pos]
                  exact hall q
            _ = 1 := pmfExpectation_const_one _
        · have hzero : V.verifier.distribution seed = 0 :=
            (V.verifier.distribution.apply_eq_zero_iff seed).2 hseed
          simp [hzero]
    _ = 1 := pmfExpectation_const_one _

/-! ## Soundness and the Markov/counting loss -/

/-- Restrict an arbitrary composed proof to its old outer-proof prefix. -/
def restrictOuterProof
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (proof : Fin (threeQueryProofLength V K) → Bool) : Fin proofLength → Bool :=
  fun i ↦ proof (Fin.castAdd (K * V.descriptionSize) i)

/-- Read one seed's local auxiliary block from an arbitrary composed proof. -/
noncomputable def extractLocalAuxiliaries
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (proof : Fin (threeQueryProofLength V K) → Bool)
    (seed : V.verifier.Seed) : SignCube K :=
  fun position ↦ pcppBoolSignEquiv
    (proof (Fin.natAdd proofLength
      (finProdFinEquiv (position, V.seedIndexEquiv seed))))

/-- An arbitrary enlarged word agrees on old addresses with the word formed from its restricted
outer-proof prefix. -/
theorem inputProofWord_restrictOuterProof_liftOuterAddress
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (w : Fin n → Bool) (proof : Fin (threeQueryProofLength V K) → Bool)
    (address : Sum (Fin n) (Fin proofLength)) :
    inputProofWord w proof (liftOuterAddress K V.descriptionSize address) =
      inputProofWord w (restrictOuterProof proof) address := by
  cases address with
  | inl input => rfl
  | inr oldProof => rfl

/-- Every arbitrary composed proof induces the expected queried-bit assignment and the extracted
local auxiliary assignment at each seed. -/
theorem compositionLocalAssignment_eq_extracted [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin (threeQueryProofLength V K) → Bool)
    (seed : V.verifier.Seed) :
    compositionLocalAssignment reduction (inputProofWord w proof) seed =
      extendCNFAssignment
        (fun j ↦ pcppBoolSignEquiv
          (outerLocalBits V w (restrictOuterProof proof) seed j))
        (extractLocalAuxiliaries proof seed) := by
  funext coordinate
  obtain ⟨summand, rfl⟩ := finSumFinEquiv.surjective coordinate
  cases summand with
  | inl j =>
      simp [compositionLocalAssignment, compositionAddress, outerLocalBits,
        inputProofWord_restrictOuterProof_liftOuterAddress]
  | inr auxiliary =>
      simp [compositionLocalAssignment, compositionAddress, inputProofWord,
        extractLocalAuxiliaries]

/-- If the outer predicate rejects at one seed, at least one of that seed's `K` local clauses
rejects every alleged local proof. -/
theorem exists_rejecting_composed_clause [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin (threeQueryProofLength V K) → Bool)
    (seed : V.verifier.Seed)
    (hreject : ¬V.verifier.accepts
      (inputProofWord w (restrictOuterProof proof)) seed) :
    ∃ q : Fin K,
      ¬(composeThreeQueryVerifier reduction).accepts
        (inputProofWord w proof) (seed, q) := by
  by_contra hnone
  have hall : ∀ q : Fin K,
      (composeThreeQueryVerifier reduction).accepts
        (inputProofWord w proof) (seed, q) := by
    intro q
    exact not_not.mp (not_exists.mp hnone q)
  have hformula : (reduction.formula seed).eval
      (extendCNFAssignment
        (fun j ↦ pcppBoolSignEquiv
          (outerLocalBits V w (restrictOuterProof proof) seed j))
        (extractLocalAuxiliaries proof seed)) = -1 := by
    rw [CNFFormula.eval_eq_neg_one_iff]
    intro clause hclause
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hclause
    let clauseIndex : Fin (reduction.formula seed).size := ⟨i.1, i.2⟩
    let q : Fin K :=
      ⟨clauseIndex.1, by simpa [reduction.size_eq seed] using clauseIndex.2⟩
    have hclauseAt : reduction.clause seed q = clause := by
      simpa [SeedwiseThreeCNFReduction.clause, CNFFormula.clauseAt,
        clauseIndex, q] using hi
    rw [← hclauseAt]
    have hselected :=
      (composeThreeQueryVerifier_accepts_iff reduction
        (inputProofWord w proof) (seed, q)).1 (hall q)
    rw [compositionLocalAssignment_eq_extracted] at hselected
    exact hselected
  have houterAccept := reduction.sound seed
    (outerLocalBits V w (restrictOuterProof proof) seed)
    (extractLocalAuxiliaries proof seed) hformula
  apply hreject
  rw [NonadaptiveFunctionTester.accepts, ← localTranscript_outerLocalBits]
  exact houterAccept

/-- Zero-one rejection indicator for a finite tester seed. -/
def testerRejectionIndicator
    {Domain Alphabet : Type*} {queryCount : ℕ}
    (T : NonadaptiveFunctionTester Domain Alphabet queryCount)
    (word : Domain → Alphabet) (seed : T.Seed) : ℝ :=
  if T.accept seed (T.transcript word seed) = true then 0 else 1

/-- Rejection probability is the expectation of the zero-one rejection indicator. -/
theorem rejectionProbability_eq_indicatorExpectation
    {Domain Alphabet : Type*} {queryCount : ℕ}
    (T : NonadaptiveFunctionTester Domain Alphabet queryCount)
    (word : Domain → Alphabet) :
    T.rejectionProbability word =
      pmfExpectation T.distribution (testerRejectionIndicator T word) := by
  letI : Fintype T.Seed := T.seedFintype
  have hsum : T.acceptanceProbability word +
      pmfExpectation T.distribution (testerRejectionIndicator T word) = 1 := by
    rw [NonadaptiveFunctionTester.acceptanceProbability,
      ← pmfExpectation_add]
    calc
      pmfExpectation T.distribution (fun seed ↦
          (if T.accept seed (T.transcript word seed) = true then 1 else 0) +
            testerRejectionIndicator T word seed) =
          pmfExpectation T.distribution (fun _ ↦ 1) := by
            apply congrArg (pmfExpectation T.distribution)
            funext seed
            by_cases haccept : T.accept seed (T.transcript word seed) = true <;>
              simp [testerRejectionIndicator, haccept]
      _ = 1 := pmfExpectation_const_one _
  rw [NonadaptiveFunctionTester.rejectionProbability]
  linarith

/-- Conditional on an outer rejection, uniform selection of the `K` clauses rejects with
probability at least `1 / K`. -/
theorem one_div_le_local_composed_rejection [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin (threeQueryProofLength V K) → Bool)
    (seed : V.verifier.Seed)
    (hreject : ¬V.verifier.accepts
      (inputProofWord w (restrictOuterProof proof)) seed) :
    (1 : ℝ) / K ≤ pmfExpectation reduction.clauseDistribution
      (fun q ↦ testerRejectionIndicator (composeThreeQueryVerifier reduction)
        (inputProofWord w proof) (composedVerifierSeed reduction seed q)) := by
  letI : Nonempty (Fin K) := ⟨⟨0, reduction.positive⟩⟩
  obtain ⟨rejectingClause, hrejectedClause⟩ :=
    exists_rejecting_composed_clause reduction w proof seed hreject
  change (1 : ℝ) / K ≤ pmfExpectation (uniformPMF (Fin K)) _
  rw [pmfExpectation_uniformPMF_eq_expect,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hKReal : (0 : ℝ) < K := by
    exact_mod_cast reduction.positive
  apply (div_le_div_iff_of_pos_right hKReal).2
  calc
    (1 : ℝ) = testerRejectionIndicator (composeThreeQueryVerifier reduction)
        (inputProofWord w proof)
          (composedVerifierSeed reduction seed rejectingClause) := by
      have hrawFalse : (composeThreeQueryVerifier reduction).accept
          (composedVerifierSeed reduction seed rejectingClause)
          ((composeThreeQueryVerifier reduction).transcript
            (inputProofWord w proof)
            (composedVerifierSeed reduction seed rejectingClause)) = false := by
        cases hvalue : (composeThreeQueryVerifier reduction).accept
            (composedVerifierSeed reduction seed rejectingClause)
            ((composeThreeQueryVerifier reduction).transcript
              (inputProofWord w proof)
              (composedVerifierSeed reduction seed rejectingClause)) with
        | false => rfl
        | true =>
            exact (hrejectedClause (by
              rw [NonadaptiveFunctionTester.accepts]
              exact hvalue)).elim
      simp [testerRejectionIndicator, hrawFalse]
    _ ≤ ∑ q : Fin K, testerRejectionIndicator (composeThreeQueryVerifier reduction)
        (inputProofWord w proof) (composedVerifierSeed reduction seed q) := by
      apply Finset.single_le_sum (s := Finset.univ) (a := rejectingClause)
      · intro q _
        by_cases haccept : (composeThreeQueryVerifier reduction).accept
            (composedVerifierSeed reduction seed q)
            ((composeThreeQueryVerifier reduction).transcript
              (inputProofWord w proof) (composedVerifierSeed reduction seed q)) = true <;>
          simp [testerRejectionIndicator, haccept]
      · exact Finset.mem_univ rejectingClause

/-- The composed rejection probability is at least the outer rejection probability divided by
the number `K` of local clauses. -/
theorem outer_rejection_div_le_composed_rejection [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    (w : Fin n → Bool) (proof : Fin (threeQueryProofLength V K) → Bool) :
    V.rejectionProbability w (restrictOuterProof proof) / K ≤
      (composeThreeQuerySystem reduction).rejectionProbability w proof := by
  letI : Nonempty (Fin K) := ⟨⟨0, reduction.positive⟩⟩
  letI : Fintype V.verifier.Seed := V.verifier.seedFintype
  rw [PCPPSystem.rejectionProbability, PCPPSystem.rejectionProbability]
  change V.verifier.rejectionProbability
      (inputProofWord w (restrictOuterProof proof)) / K ≤
    (composeThreeQueryVerifier reduction).rejectionProbability (inputProofWord w proof)
  rw [rejectionProbability_eq_indicatorExpectation,
    rejectionProbability_eq_indicatorExpectation]
  let outerWord := inputProofWord w (restrictOuterProof proof)
  let composedWord := inputProofWord w proof
  calc
    pmfExpectation V.verifier.distribution
        (testerRejectionIndicator V.verifier outerWord) / K =
      pmfExpectation V.verifier.distribution (fun seed ↦
        (1 / (K : ℝ)) * testerRejectionIndicator V.verifier outerWord seed) := by
          rw [pmfExpectation_const_mul]
          ring
    _ ≤ pmfExpectation V.verifier.distribution (fun seed ↦
        pmfExpectation reduction.clauseDistribution (fun q ↦
          testerRejectionIndicator (composeThreeQueryVerifier reduction)
            composedWord (composedVerifierSeed reduction seed q))) := by
      apply pmfExpectation_mono
      intro seed
      by_cases haccept : V.verifier.accepts outerWord seed
      · have hnonneg := pmfExpectation_nonneg reduction.clauseDistribution
          (f := fun q ↦ testerRejectionIndicator (composeThreeQueryVerifier reduction)
            composedWord (composedVerifierSeed reduction seed q)) (fun q ↦ by
              by_cases hlocal : (composeThreeQueryVerifier reduction).accept
                  (composedVerifierSeed reduction seed q)
                  ((composeThreeQueryVerifier reduction).transcript
                    composedWord (composedVerifierSeed reduction seed q)) = true <;>
                simp [testerRejectionIndicator, hlocal])
        have hacceptRaw : V.verifier.accept seed (V.verifier.transcript outerWord seed) = true :=
          haccept
        simpa [testerRejectionIndicator, hacceptRaw] using hnonneg
      · have hacceptRaw :
            V.verifier.accept seed (V.verifier.transcript outerWord seed) ≠ true := by
          simpa [NonadaptiveFunctionTester.accepts] using haccept
        simpa [testerRejectionIndicator, hacceptRaw, outerWord, composedWord] using
          one_div_le_local_composed_rejection reduction w proof seed haccept
    _ = pmfExpectation
        ((composeThreeQueryVerifier reduction).distribution)
        (testerRejectionIndicator (composeThreeQueryVerifier reduction) composedWord) := by
      rw [composeThreeQueryVerifier_distribution, pmfExpectation_bind]
      simp_rw [pmfExpectation_map]
      rfl

/-! ## Exercise 7.12 -/

/-- Generic three-query composition theorem.  Perfect completeness is preserved and soundness
loses only the factor `K` coming from uniform selection of one local clause. -/
theorem SeedwiseThreeCNFReduction.isPCPP [NeZero n]
    {V : PCPPSystem Bool n proofLength r} {K : ℕ}
    (reduction : SeedwiseThreeCNFReduction V K)
    {P : (Fin n → Bool) → Prop} {rate : ℝ}
    (hV : IsPCPP V P rate) :
    IsPCPP (composeThreeQuerySystem reduction) P (rate / K) := by
  have hKReal : (0 : ℝ) < K := by
    exact_mod_cast reduction.positive
  refine ⟨div_pos hV.1 hKReal, ?_, ?_⟩
  · intro w hw
    obtain ⟨proof, hproof⟩ := hV.2.1 w hw
    exact ⟨composeThreeQueryProof reduction w proof,
      composeThreeQuerySystem_acceptanceProbability_eq_one reduction w proof hproof⟩
  · intro ε hε w hfar proof
    have houter := hV.2.2 ε hε w hfar (restrictOuterProof proof)
    have hcomparison :=
      outer_rejection_div_le_composed_rejection reduction w proof
    calc
      (rate / K) * ε = (rate * ε) / K := by ring
      _ < V.rejectionProbability w (restrictOuterProof proof) / K :=
        (div_lt_div_iff_of_pos_right hKReal).2 houter
      _ ≤ (composeThreeQuerySystem reduction).rejectionProbability w proof :=
        hcomparison

/-- O'Donnell, Exercise 7.12: convert a positive-`r`-query PCPP description to a three-query
description whose predicates are ORs of exactly three literal occurrences.  Positivity is the
explicit endpoint convention required by the book's denominator `r * 2 ^ r`; at widths one and
two, repeated query occurrences leave the canonical distinct-index CNF semantics unchanged. -/
noncomputable def threeQueryPCPPDescription [NeZero n]
    {P : (Fin n → Bool) → Prop} (description : PCPPDescription n P)
    (hqueries : 0 < description.queryCount) : PCPPDescription n P where
  proofLength := threeQueryProofLength description.system
    (threeQueryBudget description.queryCount)
  queryCount := 3
  system := composeThreeQuerySystem
    (positiveSeedwiseThreeCNFReduction description.system hqueries)
  rejectionRate := description.rejectionRate /
    threeQueryBudget description.queryCount
  isPCPP := (positiveSeedwiseThreeCNFReduction description.system hqueries).isPCPP
    description.isPCPP

/-- Exercise 7.12's exact finite proof-length accounting:
`p₁ + r * 2 ^ r * m`, where `m` is the number of local predicates in the finite outer
description. -/
theorem threeQueryPCPPDescription_proofLength [NeZero n]
    {P : (Fin n → Bool) → Prop} (description : PCPPDescription n P)
    (hqueries : 0 < description.queryCount) :
    (threeQueryPCPPDescription description hqueries).proofLength =
      description.proofLength +
        description.queryCount * 2 ^ description.queryCount *
          description.system.descriptionSize := by
  rfl

/-- The reduced description makes exactly three queries. -/
@[simp] theorem threeQueryPCPPDescription_queryCount [NeZero n]
    {P : (Fin n → Bool) → Prop} (description : PCPPDescription n P)
    (hqueries : 0 < description.queryCount) :
    (threeQueryPCPPDescription description hqueries).queryCount = 3 := rfl

/-- Exercise 7.12's rejection-rate transfer. -/
@[simp] theorem threeQueryPCPPDescription_rejectionRate [NeZero n]
    {P : (Fin n → Bool) → Prop} (description : PCPPDescription n P)
    (hqueries : 0 < description.queryCount) :
    (threeQueryPCPPDescription description hqueries).rejectionRate =
      description.rejectionRate /
        (description.queryCount * 2 ^ description.queryCount) := by
  simp [threeQueryPCPPDescription, threeQueryBudget, Nat.cast_mul, Nat.cast_pow]

/-- Every local predicate output by the canonical Exercise 7.12 reduction is queried as a logical
OR of exactly three literal occurrences.  Repeated occurrences are retained at widths one and two,
matching the book while leaving canonical CNF clauses duplicate-free. -/
theorem canonicalThreeQueryPredicate_occurrenceCount [NeZero n]
    {V : PCPPSystem Bool n proofLength r} (hr : 0 < r)
    (seed : V.verifier.Seed) (q : Fin (threeQueryBudget r)) :
    (List.ofFn fun j : Fin 3 ↦
      (positiveSeedwiseThreeCNFReduction V hr).literal seed q j).length = 3 := by
  simp

/-- The pure semantic transformation of an entire PCPP reduction.  This declaration does not
claim a machine runtime: an encoded implementation belongs to `OutputSensitivePCPPReduction`,
and ordinary polynomial time additionally requires `ProofLengthPolynomiallyBounded`. -/
noncomputable def semanticPCPPReductionToThreeQueries
    (reduction : SemanticPCPPReduction)
    (hqueries : ∀ {n : ℕ} [NeZero n] (C : BooleanCircuit n),
      0 < (reduction C).queryCount) : SemanticPCPPReduction :=
  fun C ↦ threeQueryPCPPDescription (reduction C) (hqueries C)

/-- The semantic reduction transformation retains the exact Exercise 7.12 proof-length formula. -/
theorem semanticPCPPReductionToThreeQueries_proofLength
    (reduction : SemanticPCPPReduction)
    (hqueries : ∀ {n : ℕ} [NeZero n] (C : BooleanCircuit n),
      0 < (reduction C).queryCount)
    {n : ℕ} [NeZero n] (C : BooleanCircuit n) :
    (semanticPCPPReductionToThreeQueries reduction hqueries C).proofLength =
      (reduction C).proofLength +
        (reduction C).queryCount * 2 ^ (reduction C).queryCount *
          (reduction C).system.descriptionSize :=
  threeQueryPCPPDescription_proofLength (reduction C) (hqueries C)

/-! ## Existing machine boundary -/

/-- The narrow injected encoding boundary for Exercise 7.12.  A value of this structure must
provide a real `OutputSensitivePCPPReduction` whose semantic output is the finite transformation
proved above; no encoder or Turing machine is synthesized from noncomputable finite data. -/
structure ThreeQueryOutputSensitiveAdapter
    (circuitEncoding : BooleanCircuitEncoding)
    (reduction : SemanticPCPPReduction)
    (hqueries : ∀ {n : ℕ} [NeZero n] (C : BooleanCircuit n),
      0 < (reduction C).queryCount) where
  /-- Actual CSLib-certified output-sensitive implementation. -/
  outputSensitive : OutputSensitivePCPPReduction circuitEncoding
  /-- Its pure result is the canonical three-query transformation. -/
  semantic_eq : ∀ {n : ℕ} [NeZero n] (C : BooleanCircuit n),
    outputSensitive.semantic C =
      threeQueryPCPPDescription (reduction C) (hqueries C)

/-- An encoded Exercise 7.12 transformer is an ordinary CSLib polynomial-time map only when its
transformed proof length is polynomially bounded.  This is exactly the existing
`OutputSensitivePCPPReduction` adapter; computability alone is not substituted for polynomial
time. -/
noncomputable def ThreeQueryOutputSensitiveAdapter.toPolytimeMap
    {circuitEncoding : BooleanCircuitEncoding}
    {reduction : SemanticPCPPReduction}
    {hqueries : ∀ {n : ℕ} [NeZero n] (C : BooleanCircuit n),
      0 < (reduction C).queryCount}
    (adapter : ThreeQueryOutputSensitiveAdapter circuitEncoding reduction hqueries)
    (hproof : ProofLengthPolynomiallyBounded adapter.outputSensitive) : PolytimeMap :=
  adapter.outputSensitive.toPolytimeMap hproof

end FABL
