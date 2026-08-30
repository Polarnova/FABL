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

#doc (Manual) "Biased analysis" =>

:::definition "definition-8.39" (parent := "fabl-chapter-8") (lean := "FABL.biasComplement, FABL.biasMean, FABL.biasVarianceScale, FABL.biasSigma, FABL.biasMean_mem_Icc, FABL.biasSigma_sq, FABL.biasSigma_pos, FABL.biasedStandardizedSign, FABL.biasedStandardizedSign_one_eq_sqrt, FABL.biasedStandardizedSign_neg_one_eq_neg_sqrt, FABL.pmfExpectation_biasedStandardizedSign, FABL.pmfExpectation_biasedStandardizedSign_sq") (uses := "definition-8.7") (tags := "section-8-4, fidelity-exact-normalization")
*Definition 8.39.* In $`p`-biased analysis put
$$`
 q=1-p,
 \qquad
 \mu=q-p=1-2p,
 \qquad
 \sigma=\sqrt{4pq}=2\sqrt{p(1-p)}.
`
For one biased sign define
$$`
 \phi(x)=\frac{x-\mu}{\sigma}.
`
Then
$$`
 \sigma^2=1-\mu^2,
 \qquad
 \phi(1)=\sqrt{p/q},
 \qquad
 \phi(-1)=-\sqrt{q/p}.
`
:::

:::definition "definition-8.40" (parent := "fabl-chapter-8") (lean := "FABL.biasedSignPMF, FABL.biasedSignPMF_apply_toReal, FABL.biasedSignPMF_hasFullSupport, FABL.pmfExpectation_biasedSignPMF_signValue, FABL.biasedSiteFourierFunction, FABL.biasedSiteFourierFunction_orthonormal, FABL.biasedSiteBasis, FABL.biasedSiteFourierBasis, FABL.subsetMultiIndex, FABL.finsetEquivBinaryMultiIndex, FABL.biasedMonomial, FABL.biasedMonomial_apply, FABL.biasedFourierCoeff, FABL.biasedFourierCoeff_eq_expect, FABL.biased_fourier_expansion") (uses := "definition-8.39, proposition-8.13, definition-8.14") (tags := "section-8-4, fidelity-exact")
*Definition 8.40.* The $`p`-biased product Fourier basis is
$$`
 \phi_S(x)=\prod_{i\in S}\phi(x_i).
`
For $`f:\{-1,1\}^n\to\mathbb R`,
$$`
 \widehat f(S)
 =\mathbb E_{x\sim\pi_p^{\otimes n}}[f(x)\phi_S(x)],
 \qquad
 f(x)=\sum_{S\subseteq[n]}\widehat f(S)\phi_S(x).
`
In general $`\phi_S\phi_T\ne\phi_{S\mathbin\triangle T}`.
:::

:::lemma_ "example-8.41" (parent := "fabl-chapter-8") (lean := "FABL.signValue_eq_biasMean_add_sigma_mul_biasedMonomial_singleton, FABL.biasedFourierCoeff_dictator, FABL.biasedFourierCoeff_dictator_empty, FABL.biasedFourierCoeff_dictator_singleton, FABL.biasedFourierCoeff_dictator_other") (uses := "definition-8.40") (tags := "section-8-4, fidelity-exact")
*Example 8.41.* The dictator satisfies
$$`
 x_i=\mu+\sigma\phi(x_i).
`
Thus its only nonzero biased Fourier coefficients are
$`\widehat{\chi_i}(\varnothing)=\mu` and
$`\widehat{\chi_i}(\{i\})=\sigma`.
:::

:::lemma_ "example-8.42" (parent := "fabl-chapter-8") (lean := "FABL.selectionFunction, FABL.selectionFunction_biased_expansion") (uses := "definition-8.40") (tags := "section-8-4, fidelity-exact")
*Example 8.42.* Let $`\operatorname{Sel}(x_1,x_2,x_3)` equal $`x_2` when
$`x_1=-1` and $`x_3` when $`x_1=1`.  Its biased expansion is
$$`
\begin{aligned}
 \operatorname{Sel}={}&\mu
 +(\tfrac12-\tfrac12\mu)\sigma\phi_2
 +(\tfrac12+\tfrac12\mu)\sigma\phi_3\\
 &-\tfrac12\sigma^2\phi_1\phi_2
 +\tfrac12\sigma^2\phi_1\phi_3.
\end{aligned}
`
:::

:::definition "notation-8.43" (parent := "fabl-chapter-8") (lean := "FABL.biasedView, FABL.biasedFourierCoeff_biasedView") (uses := "definition-8.40") (tags := "section-8-4, fidelity-exact")
*Notation 8.43.* The notation $`f^{(p)}` means that a fixed combinatorial
function $`f:\{-1,1\}^n\to\mathbb R` is regarded as an element of
$`L^2(\{-1,1\}^n,\pi_p^{\otimes n})`.
:::

:::definition "definition-8.44" (parent := "fabl-chapter-8") (lean := "FABL.biasedDiscreteDerivative, FABL.biasedDiscreteDerivative_eq_sigma_mul, FABL.biasSigma_mul_standardizedSign_difference_div_two, FABL.biasedDiscreteDerivative_biasedMonomial, FABL.biasedDiscreteDerivative_eq_fourier_sum") (uses := "definition-8.39, definition-8.40") (tags := "section-8-4, fidelity-exact")
*Definition 8.44.* The $`p`-biased discrete derivative is
$$`
 D_i f(x)
 =\sigma\frac{f(x^{i\mapsto1})-f(x^{i\mapsto-1})}{2}.
`
It acts on the biased expansion by
$$`
 D_i f
 =\sum_{S\ni i}\widehat f(S)\phi_{S\setminus\{i\}}.
`
:::

:::theorem "proposition-8.45" (parent := "fabl-chapter-8") (lean := "FABL.coordinateConditionalVariance_biasedSignPMF_toReal, FABL.biasedFlipProbability, FABL.productInfluence_biased_eq_sigma_sq_mul_flipProbability, FABL.biasedSensitivity, FABL.productTotalInfluence_biased_eq_sigma_sq_mul_expect_sensitivity, FABL.biasedFourierCoeff_singleton_eq_sigma_mul_expect_discreteDerivative, FABL.productInfluence_biased_eq_sigma_mul_singletonCoeff_of_monotone") (uses := "definition-8.22, definition-8.44") (tags := "section-8-4, fidelity-exact")
*Proposition 8.45.* If $`f` is $`\{-1,1\}`-valued, then
$$`
 \operatorname{Inf}_i[f]
 =\sigma^2\Pr_{x\sim\pi_p^{\otimes n}}
   [f(x)\ne f(x^{\oplus i})],
`
$$`
 \mathbf I[f]=\sigma^2\mathbb E[\operatorname{sens}_f(x)].
`
If $`f` is also monotone, then
$$`
 \operatorname{Inf}_i[f]=\sigma\widehat f(\{i\}).
`
:::

:::definition "definition-8.46" (parent := "fabl-chapter-8") (lean := "FABL.GraphEdge, FABL.EncodedGraph, FABL.graphEdgePermEquiv, FABL.permuteEncodedGraph, FABL.IsGraphProperty, FABL.EncodedGraphLE, FABL.IsMonotoneGraphProperty, FABL.biasedBoolPMF, FABL.erdosRenyiPMF, FABL.graphProperty_invariant") (uses := "definition-8.40") (tags := "section-8-4, fidelity-exact-finite-encoding")
*Definition 8.46.* A graph on $`v` labeled vertices is identified with a
point of $`\{\mathrm{True},\mathrm{False}\}^{\binom v2}`.  The law
$`G(v,p)` is the corresponding biased product law.  A graph property is a
Boolean function invariant under all vertex permutations; in particular it
is transitive-symmetric in the edge coordinates.
:::

:::lemma_ "example-8.47" (parent := "fabl-chapter-8") (lean := "FABL.encodedGraphEdgeCount, FABL.encodedGraphEdgeCount_permute, FABL.edgeMajorityGraphProperty, FABL.edgeMajority_isGraphProperty, FABL.edgeParityGraphProperty, FABL.edgeParity_isGraphProperty, FABL.edgeMajority_isMonotoneGraphProperty, FABL.EncodedGraphAdjacent, FABL.encodedGraphAdjacent_permute_iff, FABL.EncodedGraphConnected, FABL.encodedGraphConnected_permute_iff, FABL.EncodedGraphColorable, FABL.encodedGraphColorable_permute_iff, FABL.EncodedGraphContainsClique, FABL.encodedGraphContainsClique_permute_iff, FABL.connectivityGraphProperty, FABL.connectivity_isGraphProperty, FABL.connectivity_isMonotoneGraphProperty, FABL.threeColorableGraphProperty, FABL.threeColorable_isGraphProperty, FABL.notThreeColorableGraphProperty, FABL.notThreeColorable_isGraphProperty, FABL.notThreeColorable_isMonotoneGraphProperty, FABL.containsCliqueGraphProperty, FABL.containsClique_isGraphProperty, FABL.containsClique_isMonotoneGraphProperty") (uses := "definition-8.46") (tags := "section-8-4, fidelity-exact")
*Example 8.47.* Connectivity, $`3`-colorability, containing a $`k`-clique,
edge-majority, and edge-parity are graph properties.  Connectivity,
clique containment, edge-majority, and the negation of $`3`-colorability
are monotone.
:::

:::theorem "margulis-russo-formula-8.4" (parent := "fabl-chapter-8") (lean := "FABL.biasedExpectationPolynomial, FABL.biasedExpectationPolynomial_biasMean, FABL.hasDerivAt_biasedExpectationPolynomial, FABL.sum_productMean_biasedSignPMF_discreteDerivative, FABL.hasDerivAt_biasedExpectationPolynomial_eq_singletons, FABL.biasedMinusProbability, FABL.biasedMinusProbabilityPolynomial, FABL.hasDerivAt_biasedMinusProbabilityPolynomial, FABL.hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence") (uses := "definition-8.40, definition-8.44, proposition-8.45") (tags := "section-8-4, fidelity-exact-finite-polynomial")
*Margulis--Russo Formula.* For $`f:\{-1,1\}^n\to\mathbb R`,
$$`
 \frac{d}{d\mu}\mathbb E[f^{(p)}]
 =\frac1\sigma\sum_{i=1}^n\widehat{f^{(p)}}(\{i\}).
`
If $`f` is monotone and Boolean-valued, then
$$`
 \frac{d}{dp}\Pr_{\pi_p^{\otimes n}}[f=-1]
 =\frac{d}{d\mu}\mathbb E[f^{(p)}]
 =\frac1{\sigma^2}\mathbf I[f^{(p)}].
`
:::

:::lemma_ "remark-8.48" (parent := "fabl-chapter-8") (lean := "FABL.productVariance_biased_pos_of_nonconstant, FABL.productTotalInfluence_biased_pos_of_nonconstant, FABL.strictMonoOn_biasedMinusProbabilityPolynomial, FABL.biasedMinusProbability_strictMono") (uses := "margulis-russo-formula-8.4") (tags := "section-8-4, fidelity-exact")
*Remark 8.48.* If $`f` is a nonconstant monotone Boolean function, then
$`p\mapsto\Pr_{\pi_p^{\otimes n}}[f=\mathrm{True}]` is strictly increasing
on $`(0,1)`.
:::

:::lemma_ "example-8.49-majority" (parent := "fabl-chapter-8") (lean := "FABL.condorcetConstant, FABL.exists_condorcetMajorityThresholdBounds") (uses := "remark-8.48, definition-2.1") (tags := "section-8-4, fidelity-exact-with-explicit-constant")
*Example 8.49, majority.* For every $`\epsilon>0` there is $`C` such that
$$`
 \Pr_{\pi_{1/2-C/\sqrt n}}[\operatorname{Maj}_n=\mathrm{True}]
 \le\epsilon,
 \qquad
 \Pr_{\pi_{1/2+C/\sqrt n}}[\operatorname{Maj}_n=\mathrm{True}]
 \ge1-\epsilon.
`
:::

:::theorem "example-8.49-random-graphs" (parent := "fabl-chapter-8") (uses := "definition-8.46") (tags := "section-8-4, external-dependency, statement-only")
*Example 8.49, random graphs.* As $`v\to\infty`, a clique of size
$`\log v` in $`G(v,p)` has probability tending to $`0` for $`p<1/4` and to
$`1` for $`p>1/4`.  Connectivity has its threshold around
$$`
 p=\frac{\ln v}{v}
   \left(1\mathbin\pm\frac{\log\log v}{\log v}\right),
`
with probability tending respectively to $`0` and $`1` on the two sides.
:::

:::definition "definition-8.50" (parent := "fabl-chapter-8") (lean := "FABL.existsUnique_criticalProbability, FABL.criticalProbability, FABL.criticalProbability_mem_Ioo, FABL.biasedMinusProbability_criticalProbability, FABL.criticalComplement, FABL.criticalMean, FABL.criticalSigma, FABL.criticalProbability_majority_odd") (uses := "remark-8.48") (tags := "section-8-4, fidelity-exact")
*Definition 8.50.* For a nonconstant monotone Boolean function, the critical
probability $`p_c\in(0,1)` is the unique value such that
$$`
 \Pr_{\pi_{p_c}^{\otimes n}}[f=\mathrm{True}]=\frac12.
`
Write
$$`
 q_c=1-p_c,
 \qquad
 \mu_c=1-2p_c,
 \qquad
 \sigma_c=\sqrt{4p_cq_c}.
`
:::

:::lemma_ "sharp-threshold-principle-8.4" (parent := "fabl-chapter-8") (uses := "definition-8.50, margulis-russo-formula-8.4") (tags := "section-8-4, statement-only, informal-principle")
*Sharp-threshold principle.* Roughly speaking, a monotone function has a
sharp threshold near $`p_c` exactly when its total influence at $`p_c` is
superconstant.  Exercise 8.28 gives the precise sequential definition and
the proved coarse-threshold consequence.
:::
