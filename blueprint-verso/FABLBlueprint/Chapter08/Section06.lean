/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter08

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Randomized decision tree complexity" =>

:::definition "definition-8.61" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree, FABL.FiniteAlphabetDecisionTree, FABL.FiniteDecisionTree.eval, FABL.FiniteDecisionTree.queryTrace, FABL.FiniteDecisionTree.querySet, FABL.FiniteDecisionTree.queryCount, FABL.FiniteDecisionTree.leafCount, FABL.FiniteDecisionTree.depth, FABL.FiniteDecisionTree.Computes, FABL.FiniteDecisionTree.ofF₂DecisionTree, FABL.FiniteDecisionTree.completeTree, FABL.RandomizedDecisionTree, FABL.RandomizedDecisionTree.inputCost, FABL.RandomizedDecisionTree.worstCaseCost, FABL.RandomizedDecisionTree.complexity") (uses := "definition-3.13") (tags := "section-8-6, fidelity-exact-finite-presentation")
*Definition 8.61.* A zero-error randomized decision tree computing
$`f:\{-1,1\}^n\to\mathbb R` is a probability distribution over
deterministic decision trees that compute $`f`.  Its cost on $`x` is the
expected number of queried coordinates, its cost is the maximum of this
quantity over $`x`, and $`\operatorname{RDT}(f)` is the minimum cost over all
such randomized trees.
:::

:::definition "definition-8.62" (parent := "fabl-chapter-8") (lean := "FABL.RandomizedDecisionTree.queryProbabilityOnInput, FABL.RandomizedDecisionTree.queryProbability, FABL.RandomizedDecisionTree.averageCost, FABL.RandomizedDecisionTree.sum_queryProbabilityOnInput_eq_inputCost, FABL.RandomizedDecisionTree.sum_queryProbability_eq_averageCost, FABL.RandomizedDecisionTree.averageCost_le_worstCaseCost, FABL.RandomizedDecisionTree.averageComplexity") (uses := "definition-8.61") (tags := "section-8-6, fidelity-exact")
*Definition 8.62.* For a randomized tree $`T`, define
$$`
 \delta_i(T)=
 \Pr_{x\text{ uniform},\,T}[T\text{ queries coordinate }i],
`
$$`
 \Delta(T)=\sum_i\delta_i(T)
 =\mathbb E_{x,T}[\#\text{ queried coordinates}].
`
Let $`\Delta(f)` be the minimum over randomized trees computing $`f`.
For a general finite product space define
$`\delta_i^{(\pi)}`, $`\Delta^{(\pi)}` analogously.  Then
$$`
 \Delta^{(\pi)}(f)
 \le\operatorname{RDT}(f)
 \le\operatorname{DT}(f).
`
:::

:::lemma_ "remark-8.63" (parent := "fabl-chapter-8") (lean := "FABL.RandomizedDecisionTree.deterministicAverageCost, FABL.RandomizedDecisionTree.averageCost_eq_seedExpectation, FABL.RandomizedDecisionTree.exists_deterministic_averageCost_le") (uses := "definition-8.62") (tags := "section-8-6, fidelity-exact")
*Remark 8.63.* The minimum defining $`\Delta^{(\pi)}(f)` is unchanged if
only deterministic trees are allowed: some deterministic tree in the support
of any randomized tree has average cost no greater than the mixture average.
:::

:::lemma_ "example-8.64" (parent := "fabl-chapter-8") (lean := "FABL.majorityThreePairTree, FABL.majorityThreeRandomizedTree, FABL.majorityThreeRandomizedTree_inputCost, FABL.majorityThreeRandomizedTree_worstCaseCost, FABL.majorityThreeTree01_uniform_averageCost, FABL.randomizedDecisionTreeComplexity_majority_three_le, FABL.averageDecisionTreeComplexity_majority_three_le, FABL.majorityThreeFixedOneInput, FABL.majority_majorityThreeFixedOneInput, FABL.majorityThreeFixedTwoInput, FABL.majority_majorityThreeFixedTwoInput, FABL.FiniteDecisionTree.exists_majorityThree_querySkeleton, FABL.FiniteDecisionTree.exists_majorityThree_first_second, FABL.expect_majorityThree_skeleton_disagreement, FABL.majorityThreeHardInput, FABL.expect_majorityThreeHardInput_skeleton_disagreement, FABL.RandomizedDecisionTree.averageCostUnder, FABL.RandomizedDecisionTree.deterministicAverageCostUnder, FABL.RandomizedDecisionTree.averageCostUnder_eq_seedExpectation, FABL.RandomizedDecisionTree.averageCostUnder_le_worstCaseCost, FABL.majorityThreeHardPMF, FABL.deterministicAverageCostUnder_majorityThreeHardPMF, FABL.FiniteDecisionTree.majorityThree_uniform_averageCost_ge, FABL.FiniteDecisionTree.majorityThree_hard_averageCost_ge, FABL.RandomizedDecisionTree.majorityThree_worstCaseCost_ge, FABL.randomizedDecisionTreeComplexity_majority_three, FABL.RandomizedDecisionTree.majorityThree_averageCost_ge, FABL.averageDecisionTreeComplexity_majority_three, FABL.addressRecursiveMajorityThree, FABL.recursiveMajorityThree_eq_addressRecursiveMajorityThree, FABL.splitThreeBlocksEquiv, FABL.signValue_majority_three, FABL.expect_triple_mul_separate, FABL.expect_majorityThreeParity_step, FABL.addressRecursiveMajorityThreeTopCoeff, FABL.fourierCoeff_recursiveMajorityThree_univ_eq_addressTopCoeff, FABL.addressRecursiveMajorityThreeTopCoeff_succ, FABL.addressRecursiveMajorityThreeTopCoeff_ne_zero, FABL.fourierDegree_recursiveMajority_three, FABL.FiniteDecisionTree.recursiveMajorityThree_depth_le, FABL.deterministicDepth_recursiveMajority_three, FABL.randomizedDecisionTreeComplexity_recursiveMajority_three_le, FABL.averageDecisionTreeComplexity_recursiveMajority_three_le") (uses := "definition-8.61, definition-8.62, definition-2.6") (tags := "section-8-6, fidelity-exact")
*Example 8.64.* For three-bit majority,
$$`
 \operatorname{RDT}(\operatorname{Maj}_3)\le\frac83,
 \qquad
 \Delta(\operatorname{Maj}_3)\le\frac52,
`
and both bounds are equalities.  For the depth-$`d` recursive majority on
$`n=3^d` inputs,
$$`
 \operatorname{DT}(\operatorname{Maj}_3^{\otimes d})=3^d=n,
`
$$`
 \operatorname{RDT}(\operatorname{Maj}_3^{\otimes d})
 \le(8/3)^d=n^{\log_3(8/3)},
 \qquad
 \Delta(\operatorname{Maj}_3^{\otimes d})
 \le(5/2)^d=n^{\log_3(5/2)}.
`
:::

:::lemma_ "recursive-majority-rdt-open-note-8.6" (parent := "fabl-chapter-8") (uses := "example-8.64") (tags := "section-8-6, open-question, statement-only, non-dependency")
The displayed recursive-majority bounds are not asymptotically sharp; the
optimal order of its randomized decision-tree complexity remains open.
:::

:::lemma_ "example-8.65" (parent := "fabl-chapter-8") (lean := "FABL.orAverageQueryCost, FABL.orAverageQueryCost_eq, FABL.orAverageQueryCost_succ, FABL.orAverageQueryCost_at_critical, FABL.averageComplexity_orFunction_eq, FABL.orCriticalProbability, FABL.tendsto_averageComplexity_or_at_critical") (uses := "definition-8.62, definition-8.50") (tags := "section-8-6, fidelity-exact")
*Example 8.65.* For logical OR,
$$`
 \Delta^{(p)}(\operatorname{OR}_n)
 =\frac{1-(1-p)^n}{p}.
`
At its critical probability this is asymptotic to
$`n/(2\ln2)`.
:::

:::theorem "yao-conjecture-8.6" (parent := "fabl-chapter-8") (uses := "definition-8.46, definition-8.61") (tags := "section-8-6, open-conjecture, statement-only")
*Yao's Conjecture.* Let $`f` be a nonconstant monotone graph property on
$`v` vertices and $`n=\binom v2` edge variables.  Then
$$`
 \operatorname{RDT}(f)\ge\Omega(n).
`
:::

:::theorem "theorem-8.66" (parent := "fabl-chapter-8") (lean := "FABL.RandomizedDecisionTree.averageCost_ge_critical_lowerBound, FABL.critical_lowerBound_le_averageComplexity") (uses := "definition-8.50, os-inequality-8.6, osss-inequality-8.6") (tags := "section-8-6, fidelity-exact")
*Theorem 8.66.* If $`f:\{-1,1\}^n\to\{-1,1\}` is nonconstant,
monotone, and transitive-symmetric with critical probability $`p_c`, then
$$`
 \Delta^{(p_c)}(f)
 \ge\left(\frac n{\sigma_c}\right)^{2/3}.
`
:::

:::theorem "theorem-8.67" (parent := "fabl-chapter-8") (uses := "definition-8.50, definition-8.62") (tags := "section-8-6, external-dependency, statement-only")
*Theorem 8.67 (BSW05).* There is an infinite family of monotone,
transitive-symmetric functions
$`f_n:\{-1,1\}^n\to\{-1,1\}` with
$$`
 p_c=\frac12,
 \qquad
 \Delta(f_n)\le O(n^{2/3}\log n).
`
:::

:::theorem "os-inequality-8.6" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.biasedQueryScore, FABL.FiniteDecisionTree.productMean_biasedQueryScore, FABL.FiniteDecisionTree.productSecondMoment_biasedQueryScore, FABL.FiniteDecisionTree.sum_structuralQueryProbability_eq_averageCost, FABL.FiniteDecisionTree.os_sq, FABL.RandomizedDecisionTree.os_sq, FABL.RandomizedDecisionTree.os, FABL.RandomizedDecisionTree.totalInfluence_le_sigma_mul_sqrt_averageCost") (uses := "definition-8.40, definition-8.62") (tags := "section-8-6, fidelity-exact")
*OS Inequality.* For
$`f\in L^2(\{-1,1\}^n,\pi_p^{\otimes n})`,
$$`
 \sum_{i=1}^n\widehat f(\{i\})
 \le\|f\|_2\sqrt{\Delta^{(p)}(f)}.
`
If $`f` is monotone and Boolean-valued, then
$$`
 \mathbf I[f]\le\sigma\sqrt{\Delta^{(p)}(f)}.
`
:::

:::theorem "osss-inequality-8.6" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.osss_covariance_structural, FABL.FiniteDecisionTree.osss_covariance, FABL.RandomizedDecisionTree.osss_covariance, FABL.RandomizedDecisionTree.osss") (uses := "definition-8.22, definition-8.62, definition-8.70") (tags := "section-8-6, fidelity-exact")
*OSSS Inequality.* Let
$`f\in L^2(\Omega^n,\pi^{\otimes n})` take values in $`\{-1,1\}` and let
$`T` be a randomized decision tree computing $`f`.  Then
$$`
 \operatorname{Var}[f]
 \le\sum_{i=1}^n
   \delta_i^{(\pi)}(T)\operatorname{Inf}_i[f].
`
:::

:::lemma_ "remark-8.68" (parent := "fabl-chapter-8") (lean := "FABL.maximumProductInfluence, FABL.RandomizedDecisionTree.variance_le_maxInfluence_mul_averageCost, FABL.RandomizedDecisionTree.variance_div_averageCost_le_maxInfluence, FABL.maximumProductInfluence_ge_variance_div_deterministicDepth") (uses := "osss-inequality-8.6, definition-8.32") (tags := "section-8-6, fidelity-partial-external-degree-depth")
*Remark 8.68.* The OSSS inequality implies
$$`
 \operatorname{MaxInf}[f]
 \ge\frac{\operatorname{Var}[f]}{\Delta^{(\pi)}(f)}
 \ge\frac{\operatorname{Var}[f]}{\operatorname{DT}(f)}.
`
On the binary cube, the external Midrijānis bound
$`\operatorname{DT}(f)\le\deg(f)^3` would further give
$$`
 \operatorname{MaxInf}[f]
 \ge\frac{\operatorname{Var}[f]}{\deg(f)^3}.
`
The first two inequalities are production dependencies; the final comparison
is recorded without introducing the external theorem as an assumption.
:::

:::lemma_ "lemma-8.69" (parent := "fabl-chapter-8") (lean := "FABL.independentPairExpectation, FABL.restrictionCovarianceAverage, FABL.restrictionCovarianceAverage_eq_projection_covariance, FABL.productCovariance_eq_restrictionAverage_add_laplacian") (uses := "definition-8.17, definition-8.22") (tags := "section-8-6, fidelity-exact")
*Lemma 8.69.* Fix a coordinate $`j`.  If $`f|_\omega` and $`g|_{\omega'}`
denote restrictions at independently sampled $`\omega,\omega'\sim\pi`, then
$$`
 \operatorname{Cov}[f,g]
 =\mathbb E_{\omega,\omega'}
   [\operatorname{Cov}[f|_\omega,g|_{\omega'}]]
  +\langle L_jf,L_jg\rangle.
`
:::

:::definition "definition-8.70" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.ProcessSample, FABL.FiniteDecisionTree.ProcessSample.ofInput, FABL.FiniteDecisionTree.ProcessSample.queriedSet, FABL.FiniteDecisionTree.decisionTreeProcessPMF") (uses := "definition-8.62") (tags := "section-8-6, fidelity-exact")
*Definition 8.70.* The decision-tree process follows a deterministic tree
from its root.  Whenever coordinate $`j_k` is queried, it independently
samples $`x_{j_k}\sim\pi` and follows the matching edge.  At the reached
leaf, if $`J` is the queried-coordinate set, the unqueried coordinates are
independently sampled from $`\pi^{\otimes([n]\setminus J)}`.  The resulting
full input has law $`\pi^{\otimes n}`.
:::
