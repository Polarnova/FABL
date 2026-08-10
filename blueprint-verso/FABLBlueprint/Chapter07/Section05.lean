/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter07
import FABL.Chapter07.Complexity
import FABL.Chapter07.CNFReductions
import FABL.Chapter07.UniqueGamesReduction

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Exercises and notes" =>

:::lemma_ "support-exercise-7.1" (parent := "fabl-chapter-7") (lean := "FABL.repeatAllTranscriptAccept, FABL.repeatAndFunctionTester, FABL.repeatAndFunctionTester_acceptanceProbability, FABL.amplificationRepetitions, FABL.amplificationRepetitions_queryBound, FABL.repeatAndFunctionTester_amplifies") (uses := "definition-7.2") (tags := "section-7-5, support, fidelity-asymptotic-query-bound")
*Exercise 7.1.* From an $`r`-query local tester with rejection rate
$`\lambda`, construct, for $`0<\epsilon,\delta\le1/2`, a nonadaptive
tester making
$$`
 O\!\left(\frac{r\log(1/\delta)}{\lambda\epsilon}\right)
`
queries which accepts every member of the property and accepts every
$`\epsilon`-far input with probability at most $`\delta`.
:::

:::lemma_ "support-exercise-7.2" (parent := "fabl-chapter-7") (lean := "FABL.equalityPairIndex, FABL.IsEqualPairString, FABL.equalityPairStringTester, FABL.equalityPairStringTester_rejectionProbability, FABL.equalityPairRepair, FABL.two_mul_relativeHammingDist_equalityPairRepair, FABL.equalityPairStringTester_isLocalTester") (uses := "definition-7.11") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.2.* The equality property
$$`
 \mathcal M=\{(x,y)\in\{0,1\}^{2n}:x=y\}
`
has a $`2`-query local tester with rejection rate $`1`.
:::

:::lemma_ "support-exercise-7.3" (parent := "fabl-chapter-7") (lean := "FABL.extendProofWithFinalTrue, FABL.omitFinalTrueProofQuery, FABL.restoreFinalTrueProofValue, FABL.oddWeightShortProofPCPPSystem, FABL.oddWeightShortProofPCPPSystem_acceptanceProbability, FABL.oddWeightShortProofPCPPSystem_rejectionProbability, FABL.oddWeightShortProofPCPPSystem_isPCPP") (uses := "example-7.15") (tags := "section-7-5, support, fidelity-explicit-endpoint-domains")
*Exercise 7.3.* For $`n\ge2`, reduce the proof length in Example 7.15 from
$`n-1` to $`n-2`, retaining three queries and a positive universal
rejection rate.  The dimensions $`n<2` are treated separately.
:::

:::lemma_ "support-exercise-7.4" (parent := "fabl-chapter-7") (lean := "FABL.allEqualStringDistance, FABL.allEqualStringTester_rejectionProbability_eq_distanceFormula, FABL.allEqualStringDistance_le_rejectionProbability") (uses := "example-7.12") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.4.* If a Boolean string has relative distance $`\epsilon` from
$`\{0^n,1^n\}`, prove that the tester which compares two independent
uniform coordinates rejects with probability
$$`
 \frac12-\frac12(1-2\epsilon)^2\ge\epsilon.
`
:::

:::lemma_ "support-exercise-7.5" (parent := "fabl-chapter-7") (lean := "FABL.oddWeightString_no_localTester_of_queries_lt") (uses := "example-7.12, definition-7.10") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.5.* If an $`(n-1)`-query tester accepts every odd-weight
Boolean string with probability $`1`, then it accepts every Boolean string
with probability $`1`.  Consequently any local tester for the odd-weight
property with perfect completeness must query all $`n` bits.
:::

:::lemma_ "support-exercise-7.6" (parent := "fabl-chapter-7") (lean := "FABL.embeddedMajority, FABL.twoQueryTester_accepts_embeddedOddMajority") (uses := "dictator-property-7.1, definition-7.1") (tags := "section-7-5, support, fidelity-explicit-embedding")
*Exercise 7.6.* Any $`2`-query tester which accepts every dictator with
probability $`1` also accepts, with probability $`1`, every odd-arity
majority $`\operatorname{Maj}_{n'}` with odd $`n'\le n`, embedded by
ignoring the remaining coordinates.  Thus no $`2`-query dictatorship local
tester exists when $`n>2`.
:::

:::lemma_ "support-exercise-7.7" (parent := "fabl-chapter-7") (lean := "FABL.e3LinCheckSignedValue, FABL.no_maxE3Lin_dictatorVsNoNotables_of_perfectCompleteness") (uses := "definition-7.37") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.7.* For every $`\alpha<1`, there is no
$`(\alpha,1)` Dictator-vs.-No-Notables test using only Max-E3-Lin
predicates.
:::

:::lemma_ "support-exercise-7.8" (parent := "fabl-chapter-7") (lean := "FABL.signAnd, FABL.signCubeAnd, FABL.signAndTranscriptAccept, FABL.signAndFunctionTester, FABL.signAndFunctionTester_acceptanceProbability, FABL.parityAndAcceptanceProbability, FABL.signAndFunctionTester_parity_acceptanceProbability, FABL.pcppBoolCubeSignEquiv, FABL.boolCubeAnd, FABL.pcppBoolSignEquiv_boolAnd, FABL.pcppBoolCubeSignEquiv_boolCubeAnd, FABL.boolParityFunction, FABL.boolAndTranscriptAccept, FABL.boolAndFunctionTester, FABL.boolAndFunctionTester_acceptanceProbability, FABL.boolAndFunctionTester_parity_acceptanceProbability, FABL.parityAndAcceptanceProbability_zero, FABL.parityAndAcceptanceProbability_one, FABL.parityAndAcceptanceProbability_le_twoPowInv, FABL.oddBLREquationTranscriptAccept, FABL.oddBLREquationFunctionTester, FABL.oddBLREquationFunctionTester_acceptanceProbability, FABL.oddBLREquationFunctionTester_eq_oddBLRAcceptanceProbability, FABL.oddBLRAcceptanceProbability_eq_one_iff_oddParity, FABL.oddBLRAndAndFunctionTester, FABL.oddBLRAndAndFunctionTester_acceptanceProbability_eq_one_iff, FABL.nonDictatorBooleanFunctions, FABL.nonDictatorBooleanFunctions_nonempty, FABL.oddBLRAndAndRejectionValues, FABL.oddBLRAndAndRejectionValues_nonempty, FABL.oddBLRAndAndRejectionGap, FABL.oddBLRAndAndRejectionGap_pos, FABL.oddBLRAndAnd_isLocalTester") (uses := "and-test-7.1, odd-blr-test-7.4, proposition-7.46") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.8.*

(a) If $`\chi_S` is a parity on $`k=|S|` coordinates, its AND-Test
acceptance probability is
$$`
 p_k=\frac12+
 \left(\frac34-\frac14(-1)^k\right)2^{-k}.
`
Hence $`p_0=p_1=1` and $`p_k\le1/2+2^{-k}` for $`k\ge2`.

(b) A suitable mixture of the Odd BLR Test and the AND Test is a
$`3`-query local tester for dictatorship with a positive universal
rejection rate.
:::

:::lemma_ "support-exercise-7.9" (parent := "fabl-chapter-7") (uses := "theorem-7.7") (tags := "section-7-5, support, statement-only, open-ended-exercise")
*Exercise 7.9.* Optimize the explicit rejection rate in Theorem 7.7,
allowing the BLR and NAE branches to be mixed with unequal probabilities.
The book poses an open-ended optimization rather than a unique numerical
target, so this node records the task without manufacturing a canonical
answer.
:::

:::lemma_ "support-exercise-7.10" (parent := "fabl-chapter-7") (lean := "FABL.PolytimeMap.IsThresholdApproximation.distinguishesGap, FABL.EncodedMaximizationProblem.exactOnePromise, FABL.OneOneRestrictionSearch, FABL.OneOneRestrictionSearch.approximationOfDistinguisher") (uses := "definition-7.28, definition-7.31") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-machine-witness, fidelity-explicit-encoded-self-reduction")
*Exercise 7.10.*

(a) An $`(\alpha,\beta)`-distinguisher for Max-CSP outputs YES on every
instance of value at least $`\beta` and NO on every instance of value
strictly below $`\alpha`.  Convert any efficient
$`(\alpha,\beta)`-approximation algorithm into an efficient
$`(\alpha,\beta)`-distinguisher.

(b) Suppose $`\Psi` is closed under restricting predicates to
nonconstant predicates.  Convert an efficient $`(1,1)`-distinguisher for
Max-CSP$`(\Psi)` into an efficient $`(1,1)`-approximation algorithm.

The finite restriction search and its value guarantee are proved.  Its
encoded efficiency endpoint remains conditional on a supplied
polynomial-time threshold-test implementation.
:::

:::lemma_ "support-exercise-7.11" (parent := "fabl-chapter-7") (lean := "FABL.tseitinClauseChain, FABL.tseitinClauseChain_nodupIndices, FABL.widthThreeTseitinAuxiliaryCount, FABL.widthThreeTseitin, FABL.widthThreeTseitin_size_le, FABL.widthThreeTseitin_auxiliaryCount_eq, FABL.widthThreeTseitin_width_le, FABL.widthThreeTseitin_sound, FABL.widthThreeTseitin_complete, FABL.widthThreeTseitin_eval_iff_exists, FABL.exactlyThreeCNF, FABL.exactlyThreeCNF_clause_width_eq_three, FABL.exactlyThreeCNF_size_le, FABL.exactlyThreeCNF_eval_iff, FABL.exactlyThreeTseitin, FABL.exactlyThreeTseitin_clause_width_eq_three, FABL.exactlyThreeTseitin_size_le, FABL.exactlyThreeTseitin_eval_iff_exists") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.11.*

(a) A width-$`w\ge3`, size-$`s` CNF formula $`\phi` can be transformed to
a width-at-most-three CNF $`\phi'` using at most $`(w-3)s` auxiliary
variables and at most $`(w-2)s` clauses, so that
$$`
 \phi(x)=\mathrm{True}
 \Longrightarrow
 \exists\Pi,\ \phi'(x,\Pi)=\mathrm{True},
`
$$`
 \phi(x)=\mathrm{False}
 \Longrightarrow
 \forall\Pi,\ \phi'(x,\Pi)=\mathrm{False}.
`

(b) The clauses can all be made to have width exactly three with only
$`O(s)` further clauses.
:::

:::lemma_ "support-exercise-7.12" (parent := "fabl-chapter-7") (lean := "FABL.excludingClause, FABL.excludingClause_eval_eq_neg_one_iff, FABL.truthTableCNF, FABL.truthTableCNF_size_le, FABL.truthTableCNF_eval_eq_neg_one_iff, FABL.localAcceptancePredicate, FABL.SeedwiseThreeCNFReduction, FABL.threeQueryBudget, FABL.positiveSeedwiseThreeCNFReduction, FABL.PCPPSystem.descriptionSize, FABL.threeQueryProofLength, FABL.composeThreeQueryVerifier, FABL.composeThreeQuerySystem, FABL.composeThreeQueryProof, FABL.composeThreeQuerySystem_acceptanceProbability_eq_one, FABL.outer_rejection_div_le_composed_rejection, FABL.SeedwiseThreeCNFReduction.isPCPP, FABL.threeQueryPCPPDescription, FABL.threeQueryPCPPDescription_proofLength, FABL.threeQueryPCPPDescription_queryCount, FABL.threeQueryPCPPDescription_rejectionRate, FABL.canonicalThreeQueryPredicate_occurrenceCount, FABL.semanticPCPPReductionToThreeQueries, FABL.semanticPCPPReductionToThreeQueries_proofLength, FABL.ThreeQueryOutputSensitiveAdapter, FABL.ThreeQueryOutputSensitiveAdapter.toPolytimeMap") (uses := "definition-7.17, support-exercise-7.11") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-output-sensitive-machine-witness, fidelity-explicit-positive-query-and-literal-occurrences, fidelity-explicit-tabular-description-size")
*Exercise 7.12.* From an $`r`-query PCPP reduction $`\mathcal R_1` with
rejection rate $`\lambda`, construct a $`3`-query reduction
$`\mathcal R_2` whose rejection rate is at least
$$`
 \frac{\lambda}{r2^r}
`
and whose proof length is at most
$$`
 r2^r m+\ell_1,
`
where $`m` is the description length output by $`\mathcal R_1`.  Every
acceptance predicate of the new verifier is an OR of exactly three
literals.

The denominator presupposes the book's positive-query convention.  The
formal transformation therefore assumes $`r>0`.  At widths one and two it
retains a duplicate-free canonical CNF internally but queries three literal
occurrences, repeating an occurrence when necessary; this is exactly the
book's logical-OR semantics without weakening the stated $`r2^r` bound.

The finite semantic representation is the explicit verifier table with one
local predicate record per seed, so its formal description size is the seed
cardinality.  The separate machine adapter requires a concrete codec and a
CSLib-certified output implementation; no bit-level running-time conclusion
is inferred from finite noncomputable enumeration alone.
:::

:::lemma_ "support-exercise-7.13" (parent := "fabl-chapter-7") (lean := "FABL.BooleanCircuit.inputCoordinate, FABL.BooleanCircuit.gateCoordinate, FABL.BooleanCircuit.previousGateIndex, FABL.BooleanCircuit.gateClauses, FABL.BooleanCircuit.gateRelation, FABL.BooleanCircuit.gateClauses_eval_iff, FABL.BooleanCircuit.outputClause, FABL.BooleanCircuit.toWidthThreeCNF, FABL.BooleanCircuit.toWidthThreeCNF_size_le, FABL.BooleanCircuit.toWidthThreeCNF_width_le, FABL.BooleanCircuit.cnfAssignment, FABL.BooleanCircuit.toWidthThreeCNF_complete, FABL.BooleanCircuit.acceptedProperty_of_toWidthThreeCNF_eval, FABL.BooleanCircuit.toWidthThreeCNF_eval_iff_exists, FABL.BooleanCircuit.satisfiable_iff_toWidthThreeCNF_satisfiable, FABL.BooleanCircuit.toExactlyThreeCNF, FABL.BooleanCircuit.toExactlyThreeCNF_clause_width_eq_three, FABL.BooleanCircuit.toExactlyThreeCNF_size_le, FABL.BooleanCircuit.satisfiable_iff_toExactlyThreeCNF_satisfiable, FABL.EncodedBooleanCircuit, FABL.EncodedThreeCNF, FABL.circuitToThreeCNF, FABL.encodedCircuitSatLanguage, FABL.encodedThreeCNFSatLanguage, FABL.CircuitThreeCNFPolytimeAdapter, FABL.CircuitThreeCNFPolytimeAdapter.karpReducible, FABL.CircuitThreeCNFPolytimeAdapter.circuitSatKarpReducibleToMaxE3Sat, FABL.CircuitThreeCNFPolytimeAdapter.promiseKarpReducible, FABL.EncodedMaxThreeSatModel, FABL.EncodedMaxThreeSatModel.distinguishesThreeCNFSat, FABL.EncodedMaxThreeSatModel.circuitSatDistinguisherOfOneOneApproximation") (uses := "circuit-sat-7.3, support-exercise-7.11") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-external-coloring")
*Exercise 7.13.*

(a) Construct a polynomial-time, satisfiability-preserving reduction from
Boolean circuits to width-three CNF formulas.

(b) Deduce that a polynomial-time $`(1,1)`-distinguisher, and hence a
$`(1,1)`-approximation algorithm, for Max-3-Sat would decide Circuit-Sat in
polynomial time.

(c) Deduce the Max-E3-Sat clause of Theorem 7.33.  The book gives no
corresponding Max-3-Coloring reduction, so that separate clause remains an
external statement.
:::

:::lemma_ "support-exercise-7.14" (parent := "fabl-chapter-7") (lean := "FABL.maxCutSatisfyingAssignment, FABL.maxCutSatisfyingAssignment_fullySatisfied, FABL.encodedMaxCutProblem, FABL.MaxCutPolytimeSearch, FABL.MaxCutPolytimeSearch.isThresholdApproximation") (uses := "definition-7.31, remark-7.25") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-machine-witness, fidelity-explicit-encoded-search-certificate")
*Exercise 7.14.* Give an efficient $`(1,1)`-approximation for Max-Cut: when
the instance is satisfiable, find a bipartition which cuts every edge.

The finite all-cut assignment and its correctness are proved.  The generic
encoded endpoint requires a supplied polynomial-time search implementation
agreeing with that assignment.
:::

:::lemma_ "support-exercise-7.15" (parent := "fabl-chapter-7") (lean := "FABL.IsPerpendicularCharacter, FABL.isSplitCharacter_iff_isPerpendicularCharacter, FABL.perpendicularCharacterFunctionTester_isLocalTester, FABL.IsAffineFrequencyCharacter, FABL.affineCharacterFunctionTester, FABL.affineCharacterFunctionTester_isLocalTester") (uses := "definition-7.2, theorem-1.30") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.15.* Let $`H\le\mathbb F_2^n` and
$$`
 \mathcal H=
 \{\chi_\gamma:\mathbb F_2^n\to\{-1,1\}:\gamma\in H^\perp\}.
`

(a) Construct a $`3`-query local tester for $`\mathcal H` with rejection
rate $`1`.

(b) Extend the construction from linear subspaces $`H` to affine
subspaces.
:::

:::lemma_ "support-exercise-7.16" (parent := "fabl-chapter-7") (lean := "FABL.IsBoolAffineSubspace, FABL.affineSubspacePCPPDescription, FABL.affineSubspacePCPPSystem_isPCPP, FABL.isBoolAffineSubspace_zero, FABL.affineSubspacePCPPDescription_or_zero") (uses := "support-exercise-7.15, proposition-1.31, definition-7.13") (tags := "section-7-5, support, fidelity-explicit-zero-dimensional-endpoint")
*Exercise 7.16.* Every affine subspace
$`A\subseteq\mathbb F_2^n` has a $`3`-query PCPP of proof length $`2^n`
and positive universal rejection rate.  Regard the proof as the truth table
of a character $`\chi_w`, test membership in the character family from
Exercise 7.15, and compare local corrections at random coordinate vectors
with the alleged input.

For $`n>0` the formal description has proof length exactly $`2^n` and
rejection rate $`1/8`.  When $`n=0`, relative distance has a zero-cardinality
denominator and the affine property is universal; the formalization records
this endpoint separately and provides an umbrella theorem covering both cases.
:::

:::lemma_ "support-exercise-7.17" (parent := "fabl-chapter-7") (lean := "FABL.IsInnerProductModTwoOne, FABL.innerProductLinearPCPPDescription, FABL.innerProductLinearPCPPSystem_isPCPP, FABL.innerProductLinearPCPPDescription_proofLength_le_twice_inputLength, FABL.not_isInnerProductModTwoOne_zero, FABL.innerProductLinearPCPPDescription_or_zero, FABL.IsCompleteQuadraticOne, FABL.completeQuadraticLinearPCPPDescription, FABL.completeQuadraticLinearPCPPSystem_isPCPP, FABL.completeQuadraticLinearPCPPDescription_proofLength_le_five_mul, FABL.not_isCompleteQuadraticOne_zero, FABL.completeQuadraticLinearPCPPDescription_or_zero") (uses := "definition-7.13, support-exercise-1.1g-inner-product-mod-two, example-6.19") (tags := "section-7-5, support, fidelity-asymptotic-proof-length, fidelity-explicit-endpoints")
*Exercise 7.17.*

(a) For even $`n`, construct a $`3`-query, length-$`O(n)` PCPP for
$$`
 \{w\in\mathbb F_2^n:\operatorname{IP}_n(w)=1\}.
`

(b) Construct a PCPP with the same asymptotic parameters for the
complete-quadratic predicate $`\operatorname{CQ}_n`.

For positive $`m`, the inner-product construction has proof length $`2m+1`
for input length $`2m` and rejection rate $`1/4`; at $`m=0` the target
property is empty and is recorded by the zero-dimensional umbrella theorem.
The complete-quadratic construction has proof length $`3n+2\le5n` for
positive $`n` and rejection rate $`1/12`; the dimensions $`n=0` and $`n=1`
are handled explicitly rather than hidden behind a nonempty-domain
convention.
:::

:::lemma_ "support-exercise-7.18" (parent := "fabl-chapter-7") (lean := "FABL.matrixBilinearNonzeroProbability, FABL.one_fourth_le_matrixBilinearNonzeroProbability, FABL.rankOneSelfMatrix, FABL.matrixRankOnePairing, FABL.rankOneConsistencyProbability, FABL.rankOneConsistencyProbability_eq_one, FABL.rankOneConsistencyProbability_le_three_fourths, FABL.QuadraticCharacterAddress, FABL.quadraticCharacterOracle, FABL.quadraticCharacterPairTester, FABL.IsQuadraticCharacterPair, FABL.quadraticCharacterPairTester_complete, FABL.quadraticCharacterPairRejectionRate, FABL.quadraticCharacterPairTester_close_of_acceptanceProbability_ge, FABL.HomogeneousQuadraticEquation, FABL.HomogeneousQuadraticEquation.SatisfiedBy, FABL.HomogeneousQuadraticSystem, FABL.SatisfiesHomogeneousQuadraticSystem, FABL.IsBoolHomogeneousQuadraticSystem, FABL.homogeneousQuadraticPCPPSystem, FABL.homogeneousQuadraticPCPPRejectionRate, FABL.homogeneousQuadraticPCPPSystem_isPCPP, FABL.homogeneousQuadraticPCPPDescription, FABL.homogeneousQuadraticPCPPDescription_or_zero, FABL.BooleanCircuit.circuitQuadraticSystem, FABL.BooleanCircuit.acceptedProperty_iff_exists_satisfyingQuadraticExtension, FABL.BooleanCircuit.satisfiable_iff_exists_satisfiesCircuitQuadraticSystem, FABL.BooleanCircuit.circuitQuadraticSystemDenseSize_le_cube, FABL.BooleanCircuit.circuitQuadraticFourQueryPCPPSystem_isPCPP, FABL.BooleanCircuit.circuitQuadraticPCPPProofLength_le_three_mul_two_pow_square, FABL.BooleanCircuit.zeroInput_satisfiable_iff, FABL.BooleanCircuit.circuitQuadraticFourQueryPCPPDescription_or_zero") (uses := "theorem-1.30, proposition-1.31, support-exercise-7.12, support-exercise-7.15, support-exercise-7.16") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-output-sensitive-machine-witness, fidelity-corrected-book-typo")
*Exercise 7.18.*

(a) If $`D\in\mathbb F_2^{n\times n}` is nonzero and $`x,y` are
independent and uniform, prove
$$`
 \Pr[y^\mathsf T D x\ne0]\ge\frac14.
`

(b) For $`\gamma\in\mathbb F_2^n` and
$`\Gamma\in\mathbb F_2^{n\times n}`, prove that
$$`
 \Pr[(\gamma^\mathsf Tx)(\gamma^\mathsf Ty)
      =\Gamma\mathbin\bullet(xy^\mathsf T)]
`
equals $`1` when $`\Gamma=\gamma\gamma^\mathsf T` and is at most $`3/4`
otherwise.

(c) Given query access to
$`\ell:\mathbb F_2^n\to\mathbb F_2` and
$`q:\mathbb F_2^{n\times n}\to\mathbb F_2`, construct a $`4`-query test
with perfect completeness for pairs
$`(\chi_\gamma,\chi_{\gamma\gamma^\mathsf T})` and positive linear
soundness.  The soundness threshold is $`1-\lambda\epsilon`; the book's
$`1-\gamma\epsilon` is a typographical collision with the vector
$`\gamma`.

(d) For any system $`L` of homogeneous quadratic equations
$$`
 \sum_{i,j}c_{ij}w_iw_j=b,
`
construct a $`4`-query PCPP of proof length $`2^n+2^{n^2}`.

(e) Encode a circuit's gate values by homogeneous quadratic equations,
add the two truth tables and consistency tests above, and apply Exercise
7.12 to obtain Theorem 7.19 with proof length exponential in a polynomial
of the circuit size.

The finite reduction, all PCPP parameters, and the exponential proof-length
bound are proved.  The output-sensitive machine implementing the generic
binary codec remains an explicit witness at Definition 7.17's boundary.
:::

:::lemma_ "support-exercise-7.19" (parent := "fabl-chapter-7") (lean := "FABL.PCPPSystem.optimalInputProof, FABL.PCPPSystem.optimumAcceptance, FABL.PCPPSystem.acceptanceProbability_le_optimumAcceptance, FABL.PCPPSystem.optimumAcceptance_le_one, FABL.PCPPSystem.rejectionProbability_gt_rate_of_property_empty, FABL.BooleanCircuit.Satisfiable, FABL.BooleanCircuit.Unsatisfiable, FABL.BooleanCircuit.not_satisfiable_iff_unsatisfiable, FABL.PCPPDescription.optimumAcceptance_eq_one_of_satisfiable, FABL.PCPPDescription.optimumAcceptance_lt_one_sub_rate_of_unsatisfiable") (uses := "definition-7.13, equation-7.2, support-exercise-7.12") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-output-sensitive-machine-witness, fidelity-explicit-verifier-optimum")
*Exercise 7.19.* In the PCPP-to-Max-E3-Sat reduction used for Theorem 7.35,
prove
$$`
 C\text{ satisfiable}\Longrightarrow\operatorname{Opt}(P)=1,
`
$$`
 C\text{ unsatisfiable}\Longrightarrow
 \operatorname{Opt}(P)<1-\delta_0.
`
For an unsatisfiable circuit the accepted string property is empty, so
every alleged input has distance $`1` from it.

The associated declarations prove the exact conditional gap for the finite verifier optimum,
defined as the maximum acceptance probability over all input/proof pairs.  The additional
identification with the Max-E3-Sat instance uses the uniform tester--CSP and three-query OR
transformations recorded in the cited dependencies; no external PCPP or hardness assumption is
introduced into Lean.  The finite gap is unconditional; the encoded
PCPP-to-Max-E3-Sat implementation remains subject to Exercise 7.12's
explicit output-sensitive machine witness.
:::

:::lemma_ "support-exercise-7.20" (parent := "fabl-chapter-7") (lean := "FABL.FiniteRandomizedAssignment, FABL.FiniteRandomizedAssignment.sampleLaw, FABL.FiniteRandomizedAssignment.expectedPayoff, FABL.FiniteRandomizedAssignment.expectedPayoff_sample, FABL.uniformRandomizedAssignment, FABL.expect_e3LinPredicate, FABL.expect_satisfiedIndicator_maxE3Lin, FABL.expect_value_maxE3Lin, FABL.uniformRandomizedAssignment_expectedValue_maxE3Sat, FABL.uniformRandomizedAssignment_expectedValue_maxE3Lin, FABL.expect_maxLinearPredicate, FABL.expect_satisfiedIndicator_maxLinear, FABL.expect_value_maxLinear, FABL.uniformRandomizedAssignment_expectedValue_maxLinear, FABL.half_le_optimum_maxLinear, FABL.SignPredicate.indicator, FABL.SignPredicate.multilinearExtension, FABL.SignPredicate.randomizedValue_eq_multilinearExtension, FABL.BoundedCubeFunction.zero, FABL.SignPredicate.multilinearExtension_zero, FABL.predicateFamilyBaseline, FABL.predicateFamilyBaseline_le_multilinearExtension_zero, FABL.predicateFamilyBaseline_le_zeroAssignmentExpectation") (uses := "definition-7.26, definition-7.31, proposition-7.36") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-efficient-sampling-witness, fidelity-exact-finite-expectations")
*Exercise 7.20.* A randomized assignment sends each variable to a
probability distribution on $`\Omega`; a constraint is evaluated after
sampling its variable labels independently.

(a) Convert a deterministic algorithm which outputs such a randomized
assignment into a randomized algorithm which outputs an ordinary assignment
of the same expected value.

(b) The uniform Boolean randomized assignment is a
$`(7/8,\beta)`-approximation for Max-E3-Sat and a
$`(1/2,\beta)`-approximation for Max-3-Lin.  Here Max-3-Lin permits every
positive arity at most three; the formal proof treats arbitrary positive
arity rather than only the exactly-three-variable subfamily.

(c) For the sign domain, identify a distribution with its mean
$`f(v)\in[-1,1]`.  The expected value of a constraint is the multilinear
extension $`\psi(f(v_1),\ldots,f(v_r))`.

(d) If $`\nu=\min_{\psi\in\Psi}\widehat\psi(\emptyset)`, then the
randomized assignment $`f\equiv0` is a $`(\nu,\beta)`-approximation.

The finite sampling laws, expected values, and deterministic optimum bounds
are proved exactly.  For arbitrary `PMF` data, an efficient bit-level
sampler and encoding are not inferred from those finite semantics.
:::

:::lemma_ "support-exercise-7.21" (parent := "fabl-chapter-7") (lean := "FABL.orderedProductPMF, FABL.finiteMaximizer, FABL.le_finiteMaximizer, FABL.conditionalExpectationAssignment, FABL.pmfExpectation_le_conditionalExpectationAssignment, FABL.FiniteRandomizedCSPInput, FABL.CSPConstraint.localExpectedIndicator, FABL.CSPConstraint.localTableWork, FABL.CSPInstance.localExpectedValue, FABL.CSPInstance.expectedPayoff_eq_localExpectedValue, FABL.CSPInstance.affectedConditionalCount, FABL.CSPInstance.bestLocalLabel, FABL.CSPInstance.localExpectedValue_le_replace_bestLocalLabel, FABL.LocalConditionalExpectationState, FABL.CSPInstance.localConditionalStepWork, FABL.CSPInstance.localConditionalStep, FABL.CSPInstance.runLocalConditionalSteps, FABL.CSPInstance.runLocalConditionalSteps_work, FABL.CSPInstance.localExpectedValue_le_runLocalConditionalSteps, FABL.CSPInstance.runLocalConditionalSteps_law_eq_pure_assignment, FABL.FiniteRandomizedCSPInput.expectedValue, FABL.FiniteRandomizedCSPInput.expectedValue_eq_localExpectedValue, FABL.FiniteRandomizedCSPInput.localController, FABL.FiniteRandomizedCSPInput.conditionalExpectationWork, FABL.FiniteRandomizedCSPInput.localController_work_eq_conditionalExpectationWork, FABL.FiniteRandomizedCSPInput.conditionalExpectationWorkPolynomial, FABL.FiniteRandomizedCSPInput.conditionalExpectationWork_le_polynomial, FABL.FiniteRandomizedCSPInput.ConditionalExpectationPlan, FABL.FiniteRandomizedCSPInput.conditionalExpectationPlan, FABL.FiniteRandomizedCSPInput.expectedValue_le_conditionalExpectationPlan, FABL.FiniteRandomizedCSPInput.conditionalExpectationPlan_work_le_polynomial, FABL.PackedFiniteAssignment, FABL.ConditionalExpectationPolytimeAdapter, FABL.ConditionalExpectationPolytimeAdapter.decode_algorithm, FABL.ConditionalExpectationPolytimeAdapter.decoded_output_value_ge_expected, FABL.ConditionalExpectationPolytimeAdapter.decoded_output_correct_and_work_le_polynomial") (uses := "support-exercise-7.20") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-machine-witness, fidelity-explicit-finite-work-and-codec")
*Exercise 7.21 (method of conditional expectations).* From a finite
randomized assignment of value $`\alpha`, efficiently construct an ordinary
assignment of value at least $`\alpha` by fixing its variables one at a
time without decreasing the conditional expected value.

The pure controller visits each variable once.  At a variable $`v`, it
enumerates every label and only the constraints whose scopes contain $`v`,
charging
$$`
 |D|\sum_{c\ni v}\bigl(|D|^{\operatorname{arity}(c)}+1\bigr).
`
The recursive trace stores exactly the sum of these charges, and for every
fixed finite domain and predicate template this work is bounded by an
explicit quadratic polynomial in the number of variables and constraints.
The canonical global `PMF` payoff is proved equal to the sum of these local
constraint tables before the monotonicity argument is applied.  The CSLib
boundary accepts only genuinely encoded input families and certifies exact
agreement with that controller; it does not invent a binary serialization
or bit-runtime model for arbitrary real-valued `PMF` data.
:::

:::lemma_ "support-exercise-7.22" (parent := "fabl-chapter-7") (lean := "FABL.hastadAcceptanceProbability_eq_fourierSum_randomizedSigns, FABL.hastad_fullRandomizedAssignment_dictatorVsNoNotables") (uses := "definition-7.37, equation-7.4, support-exercise-7.20") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.22.* Extend a Boolean tester to
$`f:\{-1,1\}^n\to[-1,1]` by returning, independently at each query, a
random sign of mean $`f(x)`.  Prove that Equation (7.4) remains valid and
deduce that the Håstad$`_\delta` Test is a
$`(1/2,1-\delta)` Dictator-vs.-No-Notables test in the full sense of
Definition 7.37.
:::

:::lemma_ "support-exercise-7.23" (parent := "fabl-chapter-7") (lean := "FABL.SignPredicate.negateInputs, FABL.IsClosedUnderInputNegations, FABL.SignQueryCheck.negateQueries, FABL.SignQueryCheck.negateQueries_mem, FABL.oddPart, FABL.BoundedCubeFunction.oddPart, FABL.odd_oddPart, FABL.BoundedCubeFunction.oddPart_ofBoolean_dictator, FABL.SignQueryCheck.oddSymmetrizedValue, FABL.SignQueryCheck.oddSymmetrizedValue_eq_oddPart, FABL.SignTester.oddSymmetrizedAcceptanceProbability, FABL.SignTester.oddSymmetrizedAcceptanceProbability_eq_oddPart, FABL.stableInfluence_oddPart_le, FABL.SignTester.oddSymmetrization_preserves_parameters") (uses := "definition-7.37") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.23.* Suppose $`\Psi` is closed under negating an input
variable.

(a) Independently replace each query $`f(x)` by either $`f(x)` or
$`-f(-x)`.  The resulting test has the same acceptance probability as the
original test applied to
$$`
 f^{\mathrm{odd}}(x)=\frac{f(x)-f(-x)}2.
`

(b) This symmetrization preserves the
$`(\alpha,\beta)` Dictator-vs.-No-Notables parameters.  Thus one may assume
without loss that the tested function is odd.
:::

:::lemma_ "support-exercise-7.24" (parent := "fabl-chapter-7") (lean := "FABL.BoundedCubeFunction.noise, FABL.SignQueryCheck.noisePreprocessedValue, FABL.SignQueryCheck.noisePreprocessedValue_eq_noiseOperator, FABL.SignTester.noisePreprocessedAcceptanceProbability, FABL.SignTester.noisePreprocessedAcceptanceProbability_eq_noiseOperator, FABL.SignTester.noisePreprocessed, FABL.SignTester.noisePreprocessed_acceptanceProbability, FABL.SignTester.noisePreprocessed_usesPredicates, FABL.SignTester.noisePreprocessedAcceptanceProbability_dictator_ge, FABL.SignTester.noisePreprocessing_preserves_parameters") (uses := "definition-7.37, proposition-2.47") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.24.* Suppose a test's soundness analysis applies only to
functions of the form $`T_{1-\delta}h`.  Add independent
$`\delta`-noise before each query.

(a) The new test on $`h` has the old test's acceptance probability on
$`T_{1-\delta}h`.

(b) If the arity is $`r`, the new test has parameters
$`(\alpha,\beta-r\delta/2)`.
:::

:::lemma_ "support-exercise-7.25" (parent := "fabl-chapter-7") (lean := "FABL.originalBLRTester, FABL.originalBLRTester_acceptanceProbability_eq_fourierSum, FABL.originalBLRTester_oddSymmetrizedAcceptanceProbability_eq_oddBLR, FABL.oddBLRQueryNoiseRate, FABL.oddBLRQueryNoiseCutoff, FABL.oddBLRQueryNoiseSoundnessError, FABL.oddBLRQueryNoiseTestFamily, FABL.oddBLRQueryNoise_parameter_bounds, FABL.hastad_dictatorVsNoNotables_via_oddBLR_and_queryNoise") (uses := "theorem-1.30, support-exercise-7.23, support-exercise-7.24, definition-6.11, parseval") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.25.* Give a second proof of Theorem 7.42 using the original BLR
analysis together with the odd symmetrization of Exercise 7.23 and the
query-noising transformation of Exercise 7.24.

The independent construction noises each of the three Odd-BLR queries at
rate $`2\delta/3`, giving completeness $`1-\delta`.  Its soundness uses the
positive cutoff $`1-(1-2\delta/3)^2` and is proved from the original BLR
cube formula and Parseval, without invoking Theorem 7.42 or Equation (7.6).
:::

:::lemma_ "support-exercise-7.26" (parent := "fabl-chapter-7") (lean := "FABL.stableInfluence_le_influence, FABL.HasSmallInfluences.hasSmallStableInfluences, FABL.IsDictatorVsNoInfluentialsTest, FABL.IsDictatorVsNoNotablesTest.toNoInfluentials, FABL.RegularUniqueGame.excess_mul_epsilon_div_eight_mul_q_sq_le_optimum_of_noInfluentials, FABL.RegularUniqueGame.globallyFilteredLongCodeCSP_optimum_le_of_noInfluentials, FABL.EncodedRegularUniqueGamesFamily.longCodeFiniteTransform_reducesGap_of_noInfluentials, FABL.EncodedRegularUniqueGamesFamily.conditional_uniqueGames_hardness_of_noInfluentials") (uses := "theorem-7.40, proposition-2.47, definition-6.11") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-explicit-machine-and-refinement-witnesses")
*Exercise 7.26.* Theorem 7.40 remains true if the no-notables hypothesis
uses ordinary influences $`\operatorname{Inf}_i[f]` instead of stable
influences $`\operatorname{Inf}^{(1-\epsilon)}_i[f]`; a
Dictators-vs.-No-Influentials test is sufficient.

The direction from no-notables to no-influentials testers uses
$`\operatorname{Inf}^{(1-\epsilon)}_i[f]\le
\operatorname{Inf}_i[f]`.  The converse is not asserted.  A separate
ordinary-influence long-code decoding proves the quantitative bound
$`\tau\epsilon/(8q^2)` and feeds the same globally filtered finite CSP
pipeline as Theorem 7.40.  Its final complexity endpoint has the same
explicit machine, codec, uniform-refinement, and external gap witnesses as
that theorem.
:::

:::definition "support-exercise-7.27" (parent := "fabl-chapter-7") (lean := "FABL.FiniteUniqueGame, FABL.FiniteUniqueGame.satisfiable_iff_exists_component_labels, FABL.FiniteUniqueGame.card_validComponentRootLabels_le, FABL.FiniteUniqueGame.propagationAssignment_fullySatisfied, FABL.FiniteUniqueGame.propagationAssignment_one_one, FABL.EncodedUniqueGamesFamily.propagationSearchMachine_isThresholdApproximation") (uses := "definition-7.22, definition-7.31") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-explicit-machine-witness")
*Exercise 7.27.* Unique-Games$`(q)` is the arity-two CSP over $`[q]` whose
allowed predicates are all bijective constraints
$$`
 \psi(i,j)=1\quad\Longleftrightarrow\quad\pi(j)=i
`
for permutations $`\pi` of $`[q]`.  Construct a polynomial-time
$`(1,1)`-approximation: whenever every constraint can be satisfied,
try the $`q` possible root labels in each connected component, propagate
each choice through that component, and retain a satisfying choice.  A
single arbitrary root label is not sufficient when cycle permutations have
only a proper subset of fixed labels.

The finite propagation construction and its $`(1,1)` correctness are
proved.  At the encoded boundary, the compiled theorem is conditional on a
caller-supplied CSLib polynomial-time output map satisfying the canonical
encoding equation; no executable graph codec is fabricated for the generic
finite types.
:::

:::theorem "unique-games-conjecture-7.5" (parent := "fabl-chapter-7") (uses := "support-exercise-7.27") (tags := "section-7-5, open-conjecture, statement-only")
*Unique Games Conjecture.* For every $`\delta>0`, there is $`q>0` such that
$`(\delta,1-\delta)`-approximating Unique-Games$`(q)` is NP-hard.

This is an open conjecture and supplies no assumption to the production
library.
:::

:::lemma_ "support-exercise-7.28" (parent := "fabl-chapter-7") (lean := "FABL.evenBooleanTriple, FABL.e3LinClauseNegation, FABL.sum_e3LinReplacementClauses, FABL.e3LinConstraintToE3Sat, FABL.e3LinConstraintClauses, FABL.e3LinConstraintsToE3Sat, FABL.e3LinToE3Sat, FABL.boolAssignmentToF₂, FABL.f₂AssignmentToBool, FABL.value_e3LinToE3Sat, FABL.optimum_e3LinToE3Sat, FABL.half_add_delta_le_e3LinValue_of_sevenEighths_add_delta_le, FABL.one_sub_delta_le_e3SatOptimum_of_e3Lin, FABL.e3LinAlgorithmOfE3Sat, FABL.e3LinAlgorithmOfE3Sat_isApproximation, FABL.E3LinE3SatPolytimeAdapter, FABL.E3LinE3SatPolytimeAdapter.transferApproximation, FABL.evenSignTriple, FABL.e3LinFalsifyingSign, FABL.e3SatSignClause, FABL.maxE3SatSignPredicates, FABL.sum_e3SatSignReplacementClauses, FABL.expect_e3SatSignClause_randomizedValue, FABL.E3LinSignTester, FABL.E3LinSignTester.toSignTester, FABL.E3LinSignTester.toE3SatTester, FABL.E3LinSignTester.acceptanceProbability_toE3SatTester, FABL.e3SatReplacementError, FABL.e3LinDictatorTest_to_e3Sat_affine, FABL.e3LinDictatorTest_to_e3Sat") (uses := "definition-7.22, definition-7.31, definition-7.37") (tags := "section-7-5, support, complexity-boundary, fidelity-partial-machine-witness, fidelity-explicit-nontrivial-target-gap")
*Exercise 7.28.*

(a) Replace a three-variable $`\mathbb F_2`-linear equation by four
three-literal clauses so that a satisfying assignment satisfies all four
and a falsifying assignment satisfies exactly three.

(b) An $`(7/8+\delta,1-\delta)`-approximation for Max-E3-Sat yields an
$`(1/2+\delta,1-\delta)`-approximation for Max-E3-Lin.

(c) An $`(\alpha,\beta)` E3-Lin Dictator-vs.-No-Notables test yields an
E3-Sat test with the exact affine parameters
$`(3/4+\alpha/4,3/4+\beta/4)`.  Consequently it may be stated with the
book's completeness parameter $`\beta` whenever
$`3/4+\alpha/4<\beta`; this is the nontrivial-gap condition implicit in
the notation, and it holds in the application to Theorem 7.41 where
$`\beta=1`.

The four-clause value and optimum identities, threshold transfer, and
tester-parameter transfer are proved.  The generic encoded polynomial-time
map used by part (b) remains a supplied CSLib witness.
:::

:::lemma_ "support-exercise-7.29" (parent := "fabl-chapter-7") (lean := "FABL.OXRSignTester, FABL.OXRSignTester.toSignTester, FABL.OXRSignTester.toE3SatTester, FABL.OXRSignTester.acceptanceProbability_toE3SatTester, FABL.oxrDictatorTest_to_e3Sat_affine, FABL.oxrPredicate, FABL.maxOXRPredicates, FABL.oxrParityTriple, FABL.oxrPairTriple, FABL.oxrCoordinateTriplePMF, FABL.oxrTripleCubePMF, FABL.oxrQueryPoint, FABL.oxrOddSignTester, FABL.oxrOddSignTester_acceptanceProbability, FABL.oxrAcceptanceProbability, FABL.oxrAcceptanceProbability_eq_equationSevenSeven, FABL.oxrAcceptanceProbability_dictator, FABL.oxrRandomSubsetFourierAverage, FABL.oxrRandomSubsetAbsFourierAverage, FABL.pmfExpectation_oxrTripleCubePMF_tripleProduct_eq_randomSubsetAverage, FABL.fourierCoeff_even_eq_zero_of_odd, FABL.oxrAcceptanceProbability_le_exerciseSevenTwentyNine, FABL.hastadThreeSatDegree, FABL.hastadThreeSatDegree_tail_lt, FABL.hastadThreeSatOXRError, FABL.hastadThreeSatOXRError_mem_Icc, FABL.hastadThreeSatOXRError_tendsto_zero, FABL.hastadOXRTestFamily, FABL.hastadOXR_dictatorVsNoNotables") (uses := "support-exercise-7.23, definition-6.11") (tags := "section-7-5, support, fidelity-exact")
*Exercise 7.29.*

(a) Convert a $`(3/4+\delta/4,1)` Dictator-vs.-No-Notables test using the
OXR predicate into a $`(7/8+\delta/8,1)` test using E3-Sat predicates.

(b) For odd $`f`, independently generate each coordinate triple by using,
with probability $`1-\delta`, a uniform triple conditioned on
$`x_iy_iz_i=-1` and, with probability $`\delta`, a uniform triple
conditioned on $`y_iz_i=-1`.  Prove that the OXR acceptance probability is
$$`
 \frac34-\frac14\operatorname{Stab}_{-\delta}[f]
 -\frac14\sum_{S\subseteq[n]}\widehat f(S)^2
   \mathbb E_{J\subseteq_{1-\delta}S}
   [(-1)^{|J|}\widehat f(J)].
 \tag{7.7}
`
Dictators are accepted with probability $`1`.

(c) Bound this expression by
$$`
 \frac34+\frac\delta4+\frac14\sqrt{(1-\delta)^t}
 +\frac14\sum_{|S|\le t}\widehat f(S)^2
   \mathbb E_{J\subseteq_{1-\delta}S}[|\widehat f(J)|].
`

(d) Choose the parameters to prove Theorem 7.41.
:::

:::lemma_ "support-exercise-7.30" (parent := "fabl-chapter-7") (lean := "FABL.WeightedConstraintExperiment.value_mem_Icc, FABL.RegularUniqueGame.longCodeExperimentValue_optimalDictator_ge, FABL.RegularUniqueGame.beta_sub_edgeError_sub_collision_le_globallyFilteredLongCodeCSP_optimum, FABL.RegularUniqueGame.longCodeExperimentValue, FABL.RegularUniqueGame.longCode_value_identity, FABL.RegularUniqueGame.longCodeWeightedExperiment_value, FABL.RegularUniqueGame.error_le_neighborNotableVertexFraction, FABL.RegularUniqueGame.stableInfluence_averagedNeighborFunction_le, FABL.RegularUniqueGame.half_epsilon_le_notableNeighborProbability, FABL.RegularUniqueGame.card_decodingCandidates_le, FABL.RegularUniqueGame.error_mul_epsilon_pow_five_div_eighteen_le_optimum, FABL.RegularUniqueGame.excess_mul_epsilon_pow_five_div_eighteen_le_optimum, FABL.RegularUniqueGame.globallyFilteredLongCodeCSP_optimum_le_alpha_add_error_add_excess_add_collision") (uses := "definition-7.37, support-exercise-7.20, support-exercise-7.27, support-exercise-2.48") (tags := "section-7-5, support, complexity-boundary, fidelity-exact-finite-analysis, fidelity-partial-machine-boundary, fidelity-corrected-book-typos")
*Exercise 7.30.* Let $`G` be a regular Unique-Games$`(q)` instance and
$`T` an $`(\alpha,\beta)` Dictator-vs.-No-Notables test.  Construct the CSP
on variables $`V\times\{-1,1\}^q` by sampling a vertex $`u`, a random
constraint
$`\psi(f(x^{(1)}),\ldots,f(x^{(r)}))` of $`T`, independent random neighbors
$`v_1,\ldots,v_r` of $`u`, and the edge permutations
$`\pi_1,\ldots,\pi_r`, and emitting
$$`
 \psi\bigl(f_{v_1}^{\pi_1}(x^{(1)}),\ldots,
           f_{v_r}^{\pi_r}(x^{(r)})\bigr).
`

(a) If $`\operatorname{Opt}(G)\ge1-\delta`, a dictator assignment gives
value at least $`\beta-O(\delta)`.

(b) With $`g_u(x)=\mathbb E_v[f_v^\pi(x)]`, prove
$`\operatorname{Val}_P(F)=\mathbb E_u[\operatorname{Val}_T(g_u)]`.

(c) If $`\operatorname{Val}_P(F)\ge\alpha+2\lambda(\epsilon)`, then a
positive fraction of vertices $`u` have a nonempty neighbor-notable set.
This corrects the book's undefined symbol $`s`.

(d) By convexity of nonnegative Fourier-square functionals,
$$`
 \mathbb E_v[
 \operatorname{Inf}^{(1-\epsilon)}_{\pi^{-1}(i)}[f_v]]
 \ge
 \operatorname{Inf}^{(1-\epsilon)}_i[g_u].
`

(e) A notable coordinate matches across a random incident edge with
probability at least $`\epsilon/2`.

(f) Each union of the notable and neighbor-notable sets has cardinality
$`O(1/\epsilon^2)`.

(g) Uniformly labelling from this union yields a randomized assignment to
$`G` of value $`\Omega(\lambda(\epsilon)\epsilon^5)`.

(h) Under the Unique Games Conjecture, conclude Theorem 7.40.

Parts (a)--(g) are formalized for the operational weighted experiment,
including independent neighbor samples at every query position and one
global randomized decoding to a Unique-Games labeling.  The globally
filtered unweighted CSP output and the conditional encoded complexity
boundary are recorded in Exercise 7.31 and Theorem 7.40 respectively.
:::

:::lemma_ "support-exercise-7.31" (parent := "fabl-chapter-7") (lean := "FABL.WeightedConstraintExperiment.exercise7_31a_repeatedScope_counterexample, FABL.WeightedConstraintExperiment.clone_value_eq_randomizedCloneMean, FABL.WeightedConstraintExperiment.clone_value_constantCloneAssignment, FABL.WeightedConstraintExperiment.cloneCollisionProbability_le, FABL.RegularUniqueGame.clonedLongCode_value_eq_boundedLongCodeValue, FABL.WeightedConstraintExperiment.UniformRefinement.abs_paddedCloneOptimum_sub_globallyFilteredCloneRawCSP_optimum_le, FABL.WeightedConstraintExperiment.UniformRefinement.globallyFilteredCloneCSP_optimum") (uses := "support-exercise-7.30, definition-7.24, remark-7.38") (tags := "section-7-5, support, erratum, fidelity-partial-uniform-refinement-witness, fidelity-corrected-false-book-claim, fidelity-explicit-uniform-refinement")
*Exercise 7.31.* Repair repeated query scopes in Exercise 7.30 by replacing
the variable set by
$`V\times[M]\times\{-1,1\}^q` and choosing an independent uniform clone for
each query.

(a) The book claims that the cloned instance has the same Boolean optimum as
the original construction.  This is false when a check repeats a query:
take one Boolean variable and the binary not-equal predicate with both query
positions pointing to that variable.  The original optimum is $`0`, whereas
two oppositely labelled clones give cloned value $`1/2`.

The corrected identity averages an arbitrary clone assignment over its clone
coordinate, producing a function with values in $`[-1,1]`.  The cloned value
is exactly the original weighted experiment evaluated using the independent
randomized-answer semantics of Remark 7.38.  This is the representation
needed by the no-notables soundness theorem and does not assert the false
Boolean-optimum equality.

(b) Removing all constraints with a repeated variable changes the optimum
by at most $`r^2/M`.

(c) After also deleting variables which occur in no remaining constraint,
the result is a valid Max-CSP$`(\Psi)` instance.  Taking $`M` sufficiently
large makes the loss arbitrarily small.

The literal unweighted-multiset statements in (b)--(c) are formalized from
an explicit uniform refinement of the weighted experiment.  Such a witness
is automatic for a tester implemented with finitely many uniform random
bits, but not for the deliberately more general `PMF` interface, whose
weights may be irrational.  The hardness adapter must therefore supply the
refinement together with its encoding; arbitrary `PMF` weights are never
silently denominator-cleared.
:::

:::theorem "max-3sat-seven-eighths-algorithm-note-7.5" (parent := "fabl-chapter-7") (uses := "proposition-7.36") (tags := "section-7-5, external-dependency, statement-only")
The notes cite an efficient deterministic $`(7/8,1)`-approximation for
Max-3-Sat, matching the value of the uniform random assignment.  The
algorithmic theorem is external and supplies no assumption to the
production library.
:::

:::theorem "mod-p-e3lin-hardness-note-7.5" (parent := "fabl-chapter-7") (uses := "hastad-3lin-hardness-7.4") (tags := "section-7-5, external-dependency, statement-only")
For every prime $`p` and every constant $`\delta>0`, the notes cite
NP-hardness of
$$`
 (1/p+\delta,1-\delta)
 \text{-approximating Max-E3-Lin modulo }p.
`
This extension is external to the book's proofs.
:::

:::theorem "nae4-hardness-note-7.5" (parent := "fabl-chapter-7") (uses := "definition-7.31") (tags := "section-7-5, external-dependency, statement-only")
The notes cite NP-hardness of a $`(7/8,1)`-approximation for
Max-CSP$`(\{\operatorname{NAE}_4\})`.  The result is external and supplies
no assumption to the production library.
:::

:::theorem "max-cut-gap-hardness-note-7.5" (parent := "fabl-chapter-7") (uses := "definition-7.31, theorem-7.30") (tags := "section-7-5, external-dependency, statement-only")
For every $`\delta>0`, the notes cite NP-hardness of
$`(11/16+\delta,3/4)`-approximating Max-Cut.  This gap theorem is external
to the book's proofs.
:::

:::theorem "unique-games-known-hardness-note-7.5" (parent := "fabl-chapter-7") (uses := "support-exercise-7.27") (tags := "section-7-5, external-dependency, statement-only")
For alphabet size $`q`, the notes cite the known NP-hardness gap
$$`
 (3/8+q^{-\Theta(1)},1/2)
`
for Unique Games.  This result is external and does not supply the Unique
Games Conjecture.
:::

:::lemma_ "raghavendra-note-7.5" (parent := "fabl-chapter-7") (uses := "theorem-7.40") (tags := "section-7-5, statement-only, non-dependency")
The notes describe Raghavendra's result as an essentially complete
characterization, assuming the Unique Games Conjecture, of the best
polynomial-time approximation ratios for finite CSPs.  The book does not
give a standalone quantified theorem here, so this bibliographic remark is
not used as a formal dependency.
:::

:::theorem "p-ne-np-note-7.5" (parent := "fabl-chapter-7") (uses := "circuit-sat-7.3") (tags := "section-7-5, open-conjecture, statement-only")
The chapter records the open conjecture $`\mathsf P\ne\mathsf{NP}`.  It
supplies no assumption to the production library.
:::

:::theorem "circuit-sat-subexponential-note-7.5" (parent := "fabl-chapter-7") (uses := "circuit-sat-7.3") (tags := "section-7-5, open-conjecture, statement-only")
The chapter records the stronger belief that Circuit-Sat on $`n`-bit
encodings has no algorithm of running time $`2^{o(n)}`.  This unproved
complexity hypothesis supplies no assumption to the production library.
:::

:::lemma_ "historical-notes-7.5" (parent := "fabl-chapter-7") (tags := "section-7-5, statement-only, non-dependency")
The remaining notes record historical attributions for property testing,
PCPPs, PCPs, approximation resistance, and the use of locally checkable
proofs for spot-checking formal computations.  These bibliographic remarks
state no additional mathematical assumption and have no production
declaration association.
:::
