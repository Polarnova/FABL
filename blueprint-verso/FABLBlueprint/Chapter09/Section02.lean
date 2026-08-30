/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter09

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Small subsets of the hypercube are noise-sensitive" =>

:::lemma_ "equation-9.4" (parent := "fabl-chapter-9") (lean := "FABL.noiseOperator_degreePart, FABL.homogeneous_twoFour_estimate") (uses := "bonami-lemma-9.1") (tags := "section-9-2, support, fidelity-exact")
For every homogeneous degree-$`k` component,
$$`
 \left\|T_{1/\sqrt3}f^{=k}\right\|_4
 =(1/\sqrt3)^k\|f^{=k}\|_4
 \le\|f^{=k}\|_2.
 \tag{9.4}
`
:::

:::theorem "two-four-hypercontractivity-9.2" (parent := "fabl-chapter-9") (lean := "FABL.twoFourNoiseRoot, FABL.twoFourHypercontractive_fourthMoment, FABL.uniformLpNorm_four_pow_eq_expect_fourth, FABL.twoFourHypercontractivity") (uses := "bonami-lemma-9.1, equation-9.4") (tags := "section-9-2, fidelity-exact")
*$(2,4)$-Hypercontractivity Theorem.* For every
$`f:\{-1,1\}^n\to\mathbb R`,
$$`
 \left\|T_{1/\sqrt3}f\right\|_4\le\|f\|_2.
`
:::

:::theorem "four-thirds-two-hypercontractivity-9.2" (parent := "fabl-chapter-9") (lean := "FABL.uniformInner_le_uniformLpNorm_fourThird_mul_four, FABL.fourThirdTwoHypercontractivity, FABL.noiseStability_oneThird_le_uniformLpNorm_fourThird_sq") (uses := "two-four-hypercontractivity-9.2, proposition-9.19") (tags := "section-9-2, fidelity-exact")
*$(4/3,2)$-Hypercontractivity Theorem.* For every
$`f:\{-1,1\}^n\to\mathbb R`,
$$`
 \left\|T_{1/\sqrt3}f\right\|_2\le\|f\|_{4/3}.
`
Equivalently,
$$`
 \operatorname{Stab}_{1/3}[f]\le\|f\|_{4/3}^2.
`
:::

:::theorem "corollary-9.8" (parent := "fabl-chapter-9") (lean := "FABL.uniformLpNorm_fourThird_sq_of_zeroOne, FABL.smallSetExpansion_oneThird, FABL.smallSetExpansion_oneThird_event, FABL.smallSetExpansion_oneThird_conditional") (uses := "four-thirds-two-hypercontractivity-9.2") (tags := "section-9-2, fidelity-exact")
*Corollary 9.8.* If $`A\subseteq\{-1,1\}^n` has volume
$`\alpha` and $`1_A` is its indicator, then
$$`
 \operatorname{Stab}_{1/3}[1_A]
 =\Pr[x\in A,\ y\in A]
 \le\alpha^{3/2}.
`
For $`\alpha>0`, equivalently,
$$`
 \Pr_{x\sim A,\,y\sim N_{1/3}(x)}[y\in A]
 \le\alpha^{1/2}.
`
:::

:::lemma_ "example-9.9" (parent := "fabl-chapter-9") (lean := "FABL.pointSubcubeIndicator, FABL.mean_pointSubcubeIndicator, FABL.pointSubcube_oneThird_stayProbability") (uses := "corollary-9.8") (tags := "section-9-2, fidelity-exact")
*Example 9.9.* If $`\alpha=2^{-k}` and $`A` is a codimension-$`k`
subcube, then one noise step remains in $`A` with probability
$$`
 (2/3)^k
 =\alpha^{\log(3/2)}
 \le\alpha^{1/2}.
`
:::

:::definition "definition-9.10" (parent := "fabl-chapter-9") (lean := "FABL.stableHypercubeEdgeWeight, FABL.noisyHypercubeEdgeWeight") (uses := "definition-2.41") (tags := "section-9-2, fidelity-exact")
*Definition 9.10.* The $`n`-dimensional $`\rho`-stable hypercube graph has
vertex set $`\{-1,1\}^n` and directed edge weight on $`(x,y)` equal to the
probability of that $`\rho`-correlated pair.  When $`\rho=1-2\delta`, it is
also called the $`\delta`-noisy hypercube.
:::

:::lemma_ "remark-9.11" (parent := "fabl-chapter-9") (lean := "FABL.stableHypercubeEdgeWeight_nonneg, FABL.stableHypercubeEdgeWeight_eq_uniform_mul_transition, FABL.sum_stableHypercubeEdgeWeight, FABL.stableHypercubeEdgeWeight_comm, FABL.stableHypercubeUndirectedEdgeWeight, FABL.stableHypercubeUndirectedEdgeWeight_eq_two_mul, FABL.sum_stableHypercubeEdgeWeight_outgoing, FABL.sum_stableHypercubeEdgeWeight_incoming, FABL.coordinateNoisePMF_noisy_apply_toReal, FABL.noiseKernel_noisy_apply_toReal, FABL.noisyHypercubeUndirectedEdgeWeight_eq_hamming, FABL.stableHypercubeContinuousTime, FABL.exp_neg_stableHypercubeContinuousTime") (uses := "definition-9.10") (tags := "section-9-2, fidelity-exact")
*Remark 9.11.* The edge weights are nonnegative and sum to $`1`; every
vertex has incoming and outgoing weight $`2^{-n}`.  The corresponding
undirected edge has weight
$$`
 2^{1-n}\delta^{\Delta(x,y)}(1-\delta)^{n-\Delta(x,y)}.
`
Thus uniform measure is stationary and the chain is reversible.  Its
continuous-time parameter is $`t=\ln(1/\rho)`.
:::

:::theorem "corollary-9.12" (parent := "fabl-chapter-9") (lean := "FABL.stableInfluence_oneThird_le_booleanInfluence_mul_sqrt, FABL.stableInfluence_oneThird_le_booleanInfluence_rpow") (uses := "corollary-9.8, definition-2.52") (tags := "section-9-2, fidelity-exact")
*Corollary 9.12.* For every Boolean-valued $`f` and coordinate $`i`,
$$`
 \operatorname{Inf}_i^{(1/3)}[f]
 \le\operatorname{Inf}_i[f]^{3/2}.
`
:::

:::lemma_ "equation-9.7" (parent := "fabl-chapter-9") (lean := "FABL.oneThird_pow_mul_fourierWeightAtMost_le_noiseStability, FABL.fourierWeightAtMost_le_three_pow_mul_rpow") (uses := "four-thirds-two-hypercontractivity-9.2") (tags := "section-9-2, support, fidelity-exact")
If $`f:\{-1,1\}^n\to\{0,1\}` has mean $`\alpha`, then for every
$`k\ge0`,
$$`
 W^{\le k}[f]\le3^k\alpha^{3/2}.
 \tag{9.7}
`
:::
