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

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "CSPs and computational complexity" =>

:::lemma_ "example-7.21" (parent := "fabl-chapter-7") (lean := "FABL.maxCutTemplate, FABL.maxThreeColoringTemplate, FABL.maxE3LinTemplate, FABL.e3SatPredicate, FABL.maxE3SatTemplate, FABL.MaxThreeSatPredicate, FABL.maxThreeSatPredicateEval, FABL.maxThreeSatTemplate") (tags := "section-7-3, fidelity-exact")
*Example 7.21.* The optimization problems used in this chapter are:

* Max-3-Sat: maximize the number of satisfied clauses in a CNF whose
  clauses have width at most $`3`;
* Max-Cut: maximize the number of graph edges crossing a bipartition;
* Max-E3-Lin: maximize the number of satisfied $`\mathbb F_2`-linear
  equations, each involving exactly three variables;
* Max-3-Coloring: maximize the number of bichromatic edges under a
  three-color assignment.
:::

:::definition "definition-7.22" (parent := "fabl-chapter-7") (lean := "FABL.CSPTemplate, FABL.CSPTemplate.maxArity, FABL.CSPTemplate.maxArity_eq_of_forall_arity_eq") (uses := "example-7.21") (tags := "section-7-3, fidelity-explicit-finite-domain")
*Definition 7.22.* A finite-domain CSP is specified by a finite set
$`\Psi` of predicates.  A predicate may have its own arity,
$$`
 \psi:\Omega^r\to\{0,1\},
`
and the arity of the CSP is the maximum such $`r`.

For Max-3-Sat, $`\Psi` consists of the eight signed three-literal ORs,
four signed two-literal ORs, and two signed one-literal ORs.  Max-Cut and
Max-3-Coloring use inequality on the sign and three-color domains,
respectively.  Max-E3-Lin uses the two predicates
$`x_1+x_2+x_3` and $`x_1+x_2+x_3+1` over $`\mathbb F_2`.
:::

:::lemma_ "remark-7.23" (parent := "fabl-chapter-7") (uses := "definition-7.22") (tags := "section-7-3, statement-only, non-dependency")
*Remark 7.23.* A Boolean CSP has domain $`\{0,1\}` (or signs).
Max-$`\psi` means that the allowed predicate set is the singleton
$`\{\psi\}`.  The prefix E3 requires exactly three variables per
constraint, whereas 3-Lin and 3-Sat permit arities at most three unless E3
is written explicitly.
:::

:::definition "definition-7.24" (parent := "fabl-chapter-7") (lean := "FABL.CSPConstraint, FABL.CSPTemplate.unsatisfiedCost, FABL.CSPTemplate.toValuedCSP, FABL.CSPConstraint.toValuedTerm, FABL.CSPConstraint.evalSolution_toValuedTerm, FABL.CSPInstance, FABL.CSPInstance.toValuedInstance") (uses := "definition-7.22") (tags := "section-7-3, fidelity-partial-encoding-size, fidelity-explicit-nonempty-instance")
*Definition 7.24.* An instance $`P` of Max-CSP$`(\Psi)` is a nonempty
finite multiset of constraints $`C=(S,\psi)`.  If $`\psi` has arity $`r`,
then $`S=(v_1,\ldots,v_r)` is an injective tuple of variables.  Every
variable occurs in at least one scope.  With domain, predicate set, and
arity fixed as constants and $`n=|V|`, the encoded input size lies between
$`n` and $`O(|P|\log n)`.

The finite instance, injective scopes, nonempty multiset, participation
invariant, and Mathlib `ValuedCSP` bridge are formalized.  The displayed
bit-encoding size estimate remains a representation-level claim until a
concrete variable-name and constraint codec is supplied.
:::

:::lemma_ "remark-7.25" (parent := "fabl-chapter-7") (lean := "FABL.maxCutConstraintScope, FABL.maxCutConstraint_scope_ne, FABL.maxCutInstance_exists_incident_constraint, FABL.twoVertexMaxCutConstraint, FABL.parallelEdgeMaxCutInstance, FABL.parallelEdgeMaxCutInstance_card") (uses := "definition-7.24") (tags := "section-7-3, fidelity-exact")
*Remark 7.25.* The Max-Cut convention permits parallel edges but forbids
self-loops and isolated vertices; the graph need not be connected.
:::

:::definition "definition-7.26" (parent := "fabl-chapter-7") (lean := "FABL.CSPConstraint.Satisfied, FABL.CSPConstraint.satisfiedIndicator, FABL.CSPConstraint.unsatisfiedIndicator, FABL.CSPInstance.satisfiedCount, FABL.CSPInstance.unsatisfiedCost, FABL.CSPInstance.satisfiedCount_add_unsatisfiedCost, FABL.CSPInstance.value, FABL.CSPInstance.value_eq_one_sub_unsatisfiedCost_div, FABL.CSPInstance.optimalAssignment, FABL.CSPInstance.optimum, FABL.CSPInstance.optimum_nonneg, FABL.CSPInstance.value_le_optimum, FABL.CSPInstance.Satisfiable, FABL.CSPInstance.satisfiable_iff_exists_fullySatisfied") (uses := "definition-7.24") (tags := "section-7-3, fidelity-exact")
*Definition 7.26.* An assignment is a map $`F:V\to\Omega`.  A constraint
$`(S,\psi)` is satisfied exactly when $`\psi(F(S))=1`.  Its value and the
instance optimum are
$$`
 \operatorname{Val}_P(F)
 =\mathbb E_{(S,\psi)\sim P}[\psi(F(S))],
 \tag{7.3}
`
$$`
 \operatorname{Opt}(P)=\max_{F:V\to\Omega}\operatorname{Val}_P(F).
`
The instance is satisfiable when $`\operatorname{Opt}(P)=1`.
:::

:::lemma_ "remark-7.27" (parent := "fabl-chapter-7") (uses := "definition-7.26") (tags := "section-7-3, statement-only, non-dependency")
*Remark 7.27.* Variable names and their assigned values are distinct
objects.  Thus a constraint is evaluated using $`F(x_i)`, not by silently
identifying $`x_i` with a domain element.
:::

:::definition "definition-7.28" (parent := "fabl-chapter-7") (lean := "FABL.EncodedMaximizationProblem") (uses := "definition-7.26") (tags := "section-7-3, complexity-boundary, fidelity-exact")
*Definition 7.28.* Max-CSP$`(\Psi)` is the optimization task which, on
input a valid instance $`P`, outputs an assignment having as large a value
$`\operatorname{Val}_P` as possible.
:::

:::theorem "csp-string-tester-equivalence-7.3" (parent := "fabl-chapter-7") (lean := "FABL.UniformStringTester, FABL.UniformStringTester.constraint, FABL.UniformStringTester.toCSPInstance, FABL.UniformStringTester.acceptance, FABL.UniformStringTester.acceptance_eq_value") (uses := "definition-7.10, definition-7.24, definition-7.26") (tags := "section-7-3, fidelity-explicit-uniform-randomness")
Finite CSPs and finite uniformly randomized string testers are equivalent.
Sampling a uniform constraint of an arity-$`r` CSP and checking its
predicate gives an $`r`-query tester satisfying
$$`
 \Pr[T\text{ accepts }F]=\operatorname{Val}_P(F).
`
Conversely, enumerating every random seed of a tester whose seed space is
finite and uniform and whose query tuple is injective gives a CSP instance
with the same acceptance value.  General real-valued seed probabilities and
repeated query positions require, respectively, weighted constraints and
the duplicate-scope repair of Exercise 7.31; they are not silently coerced
to an unweighted CSP.
:::

:::lemma_ "example-7.29" (parent := "fabl-chapter-7") (lean := "FABL.MaxThreeLinPredicate, FABL.maxAtMostThreeLinTemplate, FABL.maxArity_maxAtMostThreeLinTemplate, FABL.OddWeightPartialSumVariable, FABL.oddWeightPartialSumCSPPredicate, FABL.oddWeightPartialSumCSPScope, FABL.oddWeightPartialSumUniformStringTester, FABL.oddWeightPartialSumCSPAssignment, FABL.oddWeightPartialSumCSPPredicate_eval, FABL.card_oddWeightPartialSumVariable, FABL.oddWeightPartialSumUniformStringTester_acceptance_eq_value, FABL.oddWeightPartialSumUniformStringTester_acceptance_eq_expect, FABL.blrQueryTriple, FABL.BLRQueriesCollide, FABL.blrCSPConstraint, FABL.blrCSPPredicate, FABL.blrCSPScope, FABL.blrCSPPredicate_eval, FABL.blrUniformStringTester, FABL.card_blrTruthTableVariables, FABL.blrUniformStringTester_acceptance_eq_value, FABL.blrUniformStringTester_acceptance_eq_expect") (uses := "example-7.15, theorem-1.30, csp-string-tester-equivalence-7.3") (tags := "section-7-3, fidelity-explicit-distinct-scopes-and-small-dimension-endpoint")
*Example 7.29.* The PCPP of Example 7.15 is a Max-3-Lin instance on
$`2n-1` variables.  The BLR tester is a Max-3-Lin instance on the $`2^n`
truth-table variables, with equations
$$`
 F(x)+F(y)+F(x+y)=0.
`
When a displayed equation repeats a variable, equal variables are first
cancelled over $`\mathbb F_2`, producing an equivalent constraint of arity
at most three with an injective scope.

The compiled BLR instance retains all $`2^n` truth-table variables for
$`n\ge2`.  In dimensions zero and one, cancellation makes nonzero
truth-table coordinates isolated, so they must be removed before imposing
Definition 7.24's participation invariant; this endpoint is recorded rather
than represented by a false coverage proof.
:::

:::definition "circuit-sat-7.3" (parent := "fabl-chapter-7") (lean := "FABL.PolytimeMap, FABL.PolytimeMap.id, FABL.PolytimeMap.comp, FABL.KarpReducible, FABL.KarpReducible.refl, FABL.KarpReducible.trans") (uses := "equation-7.2") (tags := "section-7-3, complexity-boundary, fidelity-explicit-reduction-model")
Circuit-Sat is the decision problem which, given a finite encoding of a
Boolean circuit $`C`, asks whether there is an input $`w` satisfying
$`C(w)=1`.  A problem is NP-hard in this chapter when Circuit-Sat admits a
polynomial-time many-one reduction to it; ordinary computable many-one
reducibility is not sufficient.
:::

:::theorem "theorem-7.30" (parent := "fabl-chapter-7") (uses := "definition-7.28, circuit-sat-7.3") (tags := "section-7-3, external-dependency, statement-only")
*Theorem 7.30.* Computing a maximum cut in a finite graph is NP-hard.

The reduction is quoted rather than proved in the book and supplies no
assumption to the production library.
:::

:::definition "definition-7.31" (parent := "fabl-chapter-7") (lean := "FABL.PolytimeMap.IsThresholdApproximation, FABL.PolytimeMap.IsThresholdApproximation.weaken, FABL.PolytimeMap.IsThresholdApproximation.value_le_optimum, FABL.BinaryPromiseProblem, FABL.PromiseKarpReducible, FABL.PromiseKarpReducible.refl, FABL.PromiseKarpReducible.trans, FABL.PolytimeMap.DistinguishesPromise, FABL.HasPolytimeDistinguisher, FABL.PromiseKarpReducible.hasPolytimeDistinguisher, FABL.PolytimeMap.ValueThresholdTest, FABL.EncodedMaximizationProblem.gapPromise, FABL.EncodedMaximizationProblem.gapPromiseReal, FABL.EncodedMaximizationProblem.gapPromiseReal_reducible_of_thresholds") (uses := "definition-7.28") (tags := "section-7-3, complexity-boundary, fidelity-partial-randomized-algorithm-boundary, fidelity-explicit-real-threshold-bridge")
*Definition 7.31.* For $`0\le\alpha\le\beta\le1`, an algorithm $`A` is an
$`(\alpha,\beta)`-approximation for Max-CSP$`(\Psi)` when every input
instance satisfying
$`\operatorname{Opt}(P)\ge\beta` is mapped to an assignment of value at
least $`\alpha`.  For a randomized algorithm, the expected value of the
output assignment must be at least $`\alpha`.

Encoded objectives are rational, while the analytic constants used by the
long-code reduction may be arbitrary real numbers.  The formal promise
boundary therefore compares the rational optimum after coercion to real
thresholds; it does not require those thresholds to be rational.
The associated `IsThresholdApproximation` is deterministic; the book's
randomized expected-output variant still requires an explicit randomized
machine semantics and is not inferred from `PolytimeMap`.
:::

:::lemma_ "example-7.32" (parent := "fabl-chapter-7") (lean := "FABL.e3LinConstantAssignment, FABL.satisfiedIndicator_e3LinConstantAssignment, FABL.satisfiedIndicator_zero_add_one_e3Lin, FABL.satisfiedCount_zero_add_one_e3Lin, FABL.exists_constantAssignment_value_ge_half_e3Lin, FABL.betterE3LinConstantLabel, FABL.betterE3LinConstantAssignment, FABL.betterE3LinConstantAssignment_value_ge_half, FABL.half_le_optimum_maxE3Lin, FABL.MaxLinearPredicate, FABL.maxLinearTemplate, FABL.CSPConstraint.toF₂LinearEquation, FABL.CSPConstraint.eval_toF₂LinearEquation, FABL.CSPConstraint.isSatisfied_toF₂LinearEquation_iff, FABL.CSPInstance.linearRows, FABL.CSPInstance.satisfiesRows_linearRows_iff, FABL.CSPInstance.gaussianAssignment, FABL.CSPInstance.gaussianAssignment_fullySatisfied_of_satisfiable, FABL.CSPInstance.gaussianAssignment_value_eq_one_of_satisfiable, FABL.CSPInstance.gaussianEliminationWork, FABL.CSPInstance.gaussianEliminationWork_le") (uses := "definition-7.31, support-exercise-6.30, remark-6.36-matrix-exponent") (tags := "section-7-3, complexity-boundary, fidelity-partial-encoded-machine-witness, fidelity-explicit-finite-work-model")
*Example 7.32.* For Max-E3-Lin, output the better of the two constant
assignments $`F\equiv0` and $`F\equiv1`.  Every equation is satisfied by
exactly one of these assignments, so the better one has value at least
$`1/2`; this is a $`(1/2,\beta)`-approximation for every $`\beta`.
Gaussian elimination gives a $`(1,1)`-approximation for Max-$`r`-Lin.

The associated declarations verify the exact finite comparison of the two constant assignments.
For general Max-$`r`-Lin they transport every scoped constraint to Chapter 6's executable
$`\mathbb F_2` row representation, reuse its forward elimination and back substitution, and prove
both the returned assignment's correctness and the cubic charged-operation bound.  Turning this
finite algorithm into a CSLib machine remains explicitly conditional on a chosen binary encoding;
no encoding-independent polynomial-time claim is manufactured.
:::

:::theorem "goemans-williamson-7.3" (parent := "fabl-chapter-7") (uses := "definition-7.31") (tags := "section-7-3, external-dependency, statement-only")
For every $`\beta`, the Goemans--Williamson semidefinite algorithm is an
efficient randomized $`(.878\beta,\beta)`-approximation for Max-Cut.

This external approximation theorem is cited by the book and supplies no
assumption to the production library.
:::

:::theorem "theorem-7.33" (parent := "fabl-chapter-7") (uses := "definition-7.31, circuit-sat-7.3, support-exercise-7.13") (tags := "section-7-3, external-dependency, statement-only")
*Theorem 7.33.* A $`(1,1)`-approximation for Max-E3-Sat is NP-hard, and so
is a $`(1,1)`-approximation for Max-3-Coloring.  Exercise 7.13 supplies the
Max-E3-Sat reduction; the Max-3-Coloring reduction is external to the
chapter.
:::

:::theorem "theorem-7.34" (parent := "fabl-chapter-7") (uses := "definition-7.31, circuit-sat-7.3") (tags := "section-7-3, external-dependency, statement-only")
*Theorem 7.34.* For every fixed $`\beta\in(1/2,1)`, an
$`(\beta,\beta)`-approximation for Max-E3-Lin is NP-hard, and so is an
$`(\beta,\beta)`-approximation for Max-Cut.

These textbook hardness theorems are quoted without proof.
:::

:::theorem "theorem-7.35" (parent := "fabl-chapter-7") (uses := "pcpp-theorem-7.2, support-exercise-7.12, support-exercise-7.19, definition-7.31") (tags := "section-7-3, external-dependency, statement-only")
*Theorem 7.35.* There is a universal constant $`\delta_0>0` such that an
$`(1-\delta_0,1)`-approximation for Max-E3-Sat is NP-hard.

The book sketches the implication from the external PCPP Theorem and the
finite reductions in Exercises 7.12 and 7.19.  Since the PCPP theorem itself
is not proved here, the unconditional hardness claim remains statement-only
and supplies no assumption to the production library.
:::
