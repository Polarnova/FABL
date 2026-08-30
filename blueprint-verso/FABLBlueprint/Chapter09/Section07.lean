/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter02.FKN
import FABL.Chapter04.KKL
import FABL.Chapter09

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Exercises and notes" =>

:::lemma_ "exercise-9.1" (parent := "fabl-chapter-9") (lean := "FABL.bernoulliNegOneOrZero, FABL.exercise9_1") (uses := "definition-9.1") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.1.* For arbitrary real numbers $`1<b<B`, construct a
$`b`-reasonable random variable $`X` such that $`1+X` is not
$`B`-reasonable.
:::

:::lemma_ "exercise-9.2" (parent := "fabl-chapter-9") (lean := "FABL.reasonable_three_add_const, FABL.linearForm_threeReasonable, FABL.exercise9_2_uniformBits, FABL.exercise9_2_independent_threeReasonable") (uses := "definition-9.1, equation-9.1, equation-9.2") (tags := "section-9-7, support, fidelity-exact-finite-pmf")
*Exercise 9.2.* Suppose $`\deg(f)\le1` and its inputs are independent,
$`3`-reasonable random variables satisfying
$`\mathbb E[X_i]=\mathbb E[X_i^3]=0`.  Prove that $`f(X)` is
$`3`-reasonable.
:::

:::lemma_ "exercise-9.3" (parent := "fabl-chapter-9") (lean := "FABL.DisjointBlockChoices, FABL.DisjointBlockChoices.blocks, FABL.DisjointBlockChoices.blocks_length, FABL.DisjointBlockChoices.blocks_card, FABL.DisjointBlockChoices.blocks_subset, FABL.DisjointBlockChoices.blocks_pairwiseDisjoint, FABL.DisjointBlockChoices.ext_of_blocks_eq, FABL.SixDisjointBlockChoice, FABL.disjointBlockChoicesFintype, FABL.SixDisjointBlockChoice.block, FABL.SixDisjointBlockChoice.block_card, FABL.SixDisjointBlockChoice.block_pairwiseDisjoint, FABL.natCard_powersetCardSubtype, FABL.natCard_disjointBlockChoices, FABL.natCard_sixDisjointBlockChoice, FABL.prod_choose_sub_mul_factorials, FABL.sixBlockMultinomial, FABL.natCard_sixDisjointBlockChoice_eq_multinomial, FABL.k4EdgeEnds, FABL.k4IncidentEdges, FABL.card_k4IncidentEdges, FABL.SixDisjointBlockChoice.incidentSupport, FABL.SixDisjointBlockChoice.incidentSupport_card, FABL.SixDisjointBlockChoice.eq_of_mem_blocks, FABL.tupleSymmDiff_finFour, FABL.SixDisjointBlockChoice.tupleSymmDiff_incidentSupport, FABL.SixDisjointBlockChoice.block_eq_incidentSupport_inter, FABL.levelKPolynomial, FABL.fourierCoeff_levelKPolynomial, FABL.expect_levelKPolynomial_sq, FABL.LevelKParityTuple, FABL.SixDisjointBlockChoice.toParityTuple, FABL.SixDisjointBlockChoice.toParityTuple_injective, FABL.expect_levelKPolynomial_pow_eq_natCard_parityTuple, FABL.natCard_le_fourthMoment_levelKPolynomial_of_injective, FABL.sixBlockMultinomial_le_fourthMoment_levelKPolynomial, FABL.exercise9_3_fourthMoment_lower_bound, FABL.exercise9_3_fourthMoment_lower_bound_of_dvd, FABL.fixedShiftFactorialRatio, FABL.tendsto_fixedShiftFactorialRatio, FABL.fixedShiftFactorialRatio_eq_factorial_ratio, FABL.sixBlockMultinomial_shift_mul_factorials, FABL.choose_three_mul_shift_mul_factorials, FABL.exercise9_3_ratio_shift_eq, FABL.tendsto_exercise9_3_multinomial_ratio, FABL.factorialStirlingApprox, FABL.factorial_isEquivalent_factorialStirlingApprox, FABL.factorialStirlingApprox_three_ratio_eq, FABL.levelThreeFactorialConstant, FABL.levelThreeGrowth, FABL.levelThreeFactorialConstant_isEquivalent, FABL.levelThreeFactorialConstant_isTheta, FABL.levelThreeBookGrowth, FABL.levelThreeGrowth_eq_nine_mul_bookGrowth, FABL.levelThreeFactorialConstant_isTheta_bookGrowth, FABL.exercise9_3_uniformLpNorm_lower_bound, FABL.levelThreeBookNormGrowth, FABL.levelThreeBookGrowth_fourthRoot_eq_normGrowth, FABL.levelThreeFactorialConstant_fourthRoot_isTheta_normGrowth") (uses := "bonami-lemma-9.1") (tags := "section-9-7, support, fidelity-exact-with-stirling-asymptotics")
*Exercise 9.3.* Let $`3\mid k`, $`n\ge2k`, and
$$`
 f(x)=\sum_{|S|=k}x^S.
`
Prove
$$`
 \mathbb E[f^4]
 \ge
 \frac{\binom{n}{k/3,k/3,k/3,k/3,k/3,k/3,n-2k}}
      {\binom nk^2}
 \mathbb E[f^2]^2.
`
As $`n\to\infty`, prove the ratio is $`\Theta(k^{-2}9^k)` and hence
$$`
 \|f\|_4
 \ge\Omega(k^{-1/2})(\sqrt3)^k\|f\|_2.
`
:::

:::lemma_ "exercise-9.4" (parent := "fabl-chapter-9") (lean := "FABL.multilinearEvenCoefficients_degreeAtMost, FABL.multilinearOddCoefficients_degreeAtMost, FABL.productMultilinearPolynomial_eq_const_of_degree_zero, FABL.pmfExpectation_independentProductPMF_cons, FABL.pmfExpectation_centered_affine_sq, FABL.pmfExpectation_centered_affine_fourth, FABL.productMultilinearRandomVariable_secondMoment_cons, FABL.productMultilinearRandomVariable_fourthMoment_cons, FABL.pmfExpectation_sq_mul_sq_sq_le, FABL.reasonableProductPolynomial_fourthMoment") (uses := "corollary-9.6, equation-9.1, equation-9.2") (tags := "section-9-7, support, fidelity-exact-finite-pmf")
*Exercise 9.4.* Prove Corollary 9.6 by induction, retaining the exact
$`\max(B,9)^k` constant for independent, nonidentically distributed inputs.
:::

:::lemma_ "exercise-9.5" (parent := "fabl-chapter-9") (lean := "FABL.exercise9_5") (uses := "fkn-proof-9.1") (tags := "section-9-7, support, fidelity-exact, reused-canonical-declaration")
*Exercise 9.5.* If $`0\le\delta\le1/1600`, $`|f|=1`, and
$$`
 |\ell^2-1|>39\sqrt\delta,
`
prove
$$`
 |f-\ell|^2\ge169\delta.
`
:::

:::lemma_ "equation-9.3" (parent := "fabl-chapter-9") (lean := "FABL.one_div_144_le_uniformProbability_four_mul_sq_ge_secondMoment") (uses := "theorem-9.7, exercise-9.5") (tags := "section-9-7, support, fidelity-exact, reused-canonical-declaration")
In the Section 9.1 proof of FKN, if
$`\operatorname{Var}[\ell^2]>6400\delta`, then
$$`
 \frac1{144}
 \le\Pr[|\ell^2-(1-\delta)|>40\sqrt\delta]
 \le\Pr[|\ell^2-1|>39\sqrt\delta].
 \tag{9.3}
`
:::

:::lemma_ "exercise-9.6" (parent := "fabl-chapter-9") (lean := "FABL.pmfTensorPower, FABL.exercise9_6_tensorPower_moment, FABL.exercise9_6_scaledNoise_decomposition, FABL.exercise9_6_scaledNoise_norm_le_sum, FABL.exercise9_6_sum_le_inv_mul_norm, FABL.exercise9_6_scaledNoise_norm_le_inv, FABL.exercise9_6_twoFour_conclusion") (uses := "bonami-lemma-9.1, two-four-hypercontractivity-9.2") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.6.* Reconstruct $`(2,4)` hypercontractivity from Bonami.
First prove, for $`\delta>0`,
$$`
 \|T_{(1-\delta)/\sqrt3}f\|_4
 \le\sum_{k\ge0}(1-\delta)^k\|f^{=k}\|_2
 \le\delta^{-1}\|f\|_2.
`
For tensor powers $`g^{\oplus d}`, prove
$$`
 \|T_\rho(g^{\oplus d})\|_p=\|T_\rho g\|_p^d.
`
Let $`d\to\infty` to remove $`\delta^{-1}`, then let
$`\delta\to0^+` to obtain the sharp $`(2,4)` theorem.
:::

:::lemma_ "exercise-9.7" (parent := "fabl-chapter-9") (lean := "FABL.noiseOperator_nonneg, FABL.abs_noiseOperator_le_noiseOperator_abs, FABL.uniformLpNorm_four_mono_abs, FABL.exercise9_7_twoFour_nonnegative_reduction, FABL.uniformLpNorm_abs, FABL.exercise9_7_nonnegative_reduction") (uses := "definition-9.13") (tags := "section-9-7, support, fidelity-exact-finite-positive-exponents")
*Exercise 9.7.* To prove an inequality
$`\|T_\rho f\|_q\le\|f\|_p`, it is enough to prove it for nonnegative
functions $`f`.
:::

:::lemma_ "exercise-9.8" (parent := "fabl-chapter-9") (lean := "FABL.degreeTruncation, FABL.fourierCoeff_degreeTruncation, FABL.fourierDegree_degreeTruncation_le, FABL.degreeTruncation_selfAdjoint, FABL.uniformLpNorm_two_degreeTruncation_le, FABL.degreeTruncation_norm_le_of_two_le, FABL.degreeTruncation_norm_le_two_of_two_le, FABL.degreeTruncation_norm_le_of_one_lt_le_two") (uses := "two-q-hypercontractivity-9.0, proposition-9.19") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.8.* For every $`1<q<\infty`, prove that degree truncation is a
bounded operator.  If $`q\ge2`, prove
$$`
 \|f^{\le k}\|_q\le(\sqrt{q-1})^k\|f\|_q;
`
if $`1<q\le2`, prove
$$`
 \|f^{\le k}\|_q\le(1/\sqrt{q-1})^k\|f\|_q.
`
:::

:::lemma_ "exercise-9.9" (parent := "fabl-chapter-9") (lean := "FABL.IsHypercontractiveRandomVariable.const_mul, FABL.IsHypercontractiveRandomVariable.rho_mul_norm_le, FABL.IsHypercontractiveRandomVariable.rho_le_norm_ratio") (uses := "definition-9.13") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.9.* If $`X` is $`(p,q,\rho)`-hypercontractive, prove that
$`cX` is also $`(p,q,\rho)`-hypercontractive for every $`c\in\mathbb R`,
and prove the necessary bound
$$`
 \rho\le\frac{\|X\|_p}{\|X\|_q}.
`
:::

:::lemma_ "exercise-9.10" (parent := "fabl-chapter-9") (lean := "FABL.affineMoment, FABL.affineMomentDeriv, FABL.affineMomentDeriv2, FABL.hypercontractiveMomentGap, FABL.hypercontractiveMomentGapDeriv, FABL.IsHypercontractiveRandomVariable.mean_eq_zero, FABL.IsHypercontractiveRandomVariable.rho_sq_bound, FABL.IsHypercontractiveRandomVariable.rho_le_sqrt_ratio, FABL.zeroVariable_one_two_half_hypercontractive, FABL.exercise9_10_nonzero_hypothesis_necessary") (uses := "definition-9.13") (tags := "section-9-7, support, erratum, fidelity-corrected-nonzero-second-assertion")
*Exercise 9.10 (corrected).* If $`X` is $`(p,q,\rho)`-hypercontractive with
$`\rho>0`, then
$$`
 \mathbb E[X]=0.
`
If moreover $`X\not\equiv0`, then
$$`
 \rho\le\sqrt{\frac{p-1}{q-1}}.
`
The nonzero hypothesis is necessary for the second assertion: the identically
zero random variable is $`(1,2,1/2)`-hypercontractive but violates the printed
bound.
:::

:::lemma_ "exercise-9.11" (parent := "fabl-chapter-9") (lean := "FABL.abs_expect_le_uniformLpNorm, FABL.uniformLpNorm_add_le, FABL.meanZero_qq_hypercontractive_real, FABL.meanZero_qq_hypercontractive, FABL.IsHypercontractiveRandomVariable.mono_rho_of_meanZero") (uses := "definition-9.13") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.11.* If $`\mathbb E[X]=0`, prove that $`X` is
$`(q,q,0)`-hypercontractive and then $`(q,q,\rho)`-hypercontractive for
every $`0\le\rho<1`.  Deduce monotonicity of hypercontractivity under
decreasing $`\rho`.
:::

:::lemma_ "exercise-9.12" (parent := "fabl-chapter-9") (lean := "FABL.uniformLpNorm_two_sub_const_sq, FABL.translated_fourthMoment_le, FABL.translated_anticoncentration_normalized, FABL.translated_anticoncentration_exact, FABL.translated_anticoncentration, FABL.expect_sq_pos_of_uniformLpNorm_two_pos, FABL.translated_anticoncentration_exact_of_hypercontractive, FABL.translated_anticoncentration_of_hypercontractive") (uses := "definition-9.13, proposition-9.4, exercise-9.10") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.12.* If nonconstant $`X` is
$`(2,4,\rho)`-hypercontractive, prove for every $`\theta\in\mathbb R` and
$`0<t<1`,
$$`
 \Pr[|X-\theta|>t\|X\|_2]
 \ge(1-t^2)^2\rho^4.
`
After normalizing $`\|X\|_2=1` and putting $`Y=(X-\theta)^2`, establish
$$`
 \mathbb E[Y]=1+\theta^2,
 \qquad
 \mathbb E[Y^2]\le(\rho^{-2}+\theta^2)^2,
`
and the sharper intermediate bound
$$`
 \Pr[|X-\theta|>t]
 \ge
 \left(
  \frac{\rho^2(1-t^2)+\rho^2\theta^2}
       {1+\rho^2\theta^2}
 \right)^2.
`
:::

:::lemma_ "exercise-9.13" (parent := "fabl-chapter-9") (lean := "FABL.unbiasedLabel_collisionProbability") (uses := "small-set-expansion-9.5") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.13.* Let
$`f:\{-1,1\}^n\to[m]` be unbiased, so each output has probability
$`1/m`.  If $`(x,y)` is $`\rho`-correlated, prove
$$`
 \Pr[f(x)=f(y)]
 \le(1/m)^{(1-\rho)/(1+\rho)}.
`
:::

:::lemma_ "exercise-9.14" (parent := "fabl-chapter-9") (lean := "FABL.degreeTruncation_eq_self_of_fourierDegree_le, FABL.lowDegree_uniformLpNorm_two_le_weak, FABL.two_mul_one_sub_div_one_add_lt_neg_log, FABL.exp_two_div_sub_one_lt_inv_sqrt_sub_one") (uses := "p-two-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact-real-finite-constant-range")
*Exercise 9.14.* If $`\deg(f)\le k` and $`1\le p<2`, prove
$$`
 \|f\|_2\le(1/\sqrt{p-1})^k\|f\|_p.
`
Also prove the strict numerical comparison
$$`
 e^{2/p-1}<1/\sqrt{p-1}.
`
:::

:::lemma_ "exercise-9.15" (parent := "fabl-chapter-9") (lean := "FABL.uniformLpNorm_rpow, FABL.uniformLpNorm_abs_rpow, FABL.uniformLpNorm_two_interpolation_sq, FABL.lowDegree_two_le_interpolation_constant, FABL.interpolation_constant_le_exp") (uses := "theorem-9.22, p-two-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.15.* Complete the proof of the general $`p` form of
Theorem 9.22, retaining the factor
$`(e^{2/p-1})^k` for every $`1\le p\le2`.
:::

:::lemma_ "exercise-9.16" (parent := "fabl-chapter-9") (lean := "FABL.expect_snoc, FABL.pmfExpectation_independentProductPMF_succ, FABL.lastEvenPart, FABL.lastOddPart, FABL.lastCoordinate_reconstruct, FABL.noiseOperator_snoc, FABL.lastFiberLpNorm, FABL.uniformLpNorm_eq_lastFiberLpNorm, FABL.uniformLpNorm_le_of_abs_le, FABL.uniformLpNorm_two_lastParts_sq, FABL.uniformLpNorm_sqrt_sq, FABL.oneBit_twoQ_sharp_of_two_le, FABL.uniformLpNorm_sq, FABL.uniformLpNorm_const, FABL.twoQHypercontractivity_lastCoordinate_step, FABL.twoQHypercontractivity_by_lastCoordinate") (uses := "one-bit-two-q-9.3, two-q-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.16.* Give a direct induction on the dimension deriving the
full $`n`-bit $`(2,q)` theorem from the one-bit theorem.  For the
decomposition into the last coordinate, establish the complete iterated
$`L^q`-norm chain in the book and conclude
$$`
 \left\|T_{1/\sqrt{q-1}}f\right\|_q\le\|f\|_2.
`
:::

:::lemma_ "exercise-9.17" (parent := "fabl-chapter-9") (lean := "FABL.IsHypercontractiveRandomVariable.comp, FABL.uniformLpNorm_noiseOperator_le, FABL.uniformLpNorm_noiseOperator_mono, FABL.hypercontractivity_sharp_across_two, FABL.hypercontractivity_across_two") (uses := "noise-operator-semigroup-9.4, p-two-hypercontractivity-9.0, two-q-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact-including-endpoints")
*Exercise 9.17.* Use
$`T_\rho T_\sigma=T_{\rho\sigma}` to deduce the full Hypercontractivity
Theorem in the range $`p<2<q` from the $`(p,2)` and $`(2,q)` special
cases.
:::

:::lemma_ "exercise-9.18" (parent := "fabl-chapter-9") (lean := "FABL.rho_mul_fourierWeightAtLevel_one_le_stability_sub_mean_sq, FABL.levelOneInequality_parameterized") (uses := "small-set-expansion-9.5, level-k-inequalities-9.5") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.18.* If $`f` is $`\{0,1\}`-valued with mean $`\alpha`, prove
for $`0<\rho\le1`
$$`
 W^1[f]
 \le\rho^{-1}
   \left(\alpha^{2/(1+\rho)}-\alpha^2\right).
`
Letting $`\rho\to0^+`, deduce
$$`
 W^1[f]\le2\alpha^2\ln(1/\alpha).
`
:::

:::lemma_ "exercise-9.19" (parent := "fabl-chapter-9") (lean := "FABL.log_four_lt_seven_fifths, FABL.exercise9_19_exponent_bound, FABL.exercise9_19_quantitative, FABL.rpow_twentyone_twentieth_isLittleO, FABL.exercise9_19_uniform_littleO") (uses := "level-k-inequalities-9.5") (tags := "section-9-7, support, fidelity-exact-uniform-epsilon-delta")
*Exercise 9.19.* As $`\alpha\to0`, prove
$$`
 W^{\le k}[f]=o(\alpha)
`
uniformly whenever
$`k\le.373\ln(1/\alpha)`.
:::

:::lemma_ "exercise-9.20" (parent := "fabl-chapter-9") (lean := "FABL.kklNormalizedRademacherSum, FABL.truncateUnit, FABL.truncatedNormalizedRademacherSum, FABL.normalizedRademacherSum_secondMoment, FABL.normalizedRademacherSum_fourthMoment_le_three, FABL.mean_truncatedNormalizedRademacherSum, FABL.variance_truncatedNormalizedRademacherSum_ge, FABL.abs_truncateUnit_le_one, FABL.influence_truncatedNormalizedRademacherSum_le, FABL.truncatedNormalizedRademacherSum_violates_boolean_kkl_scale") (uses := "kkl-theorem-9.6") (tags := "section-9-7, support, fidelity-exact-counterexample-with-explicit-constants")
*Exercise 9.20.* For
$$`
 f(x)=\operatorname{trunc}_{[-1,1]}
  \left(\frac{x_1+\cdots+x_n}{\sqrt n}\right),
`
prove that $`\operatorname{Var}[f]\ge\Omega(1)` while every coordinate
influence is too small for the Boolean-valued KKL conclusion.  Thus KKL
fails for general functions with range $`[-1,1]`.
:::

:::theorem "exercise-9.21" (parent := "fabl-chapter-9") (lean := "FABL.PositiveInfluenceBound, FABL.learningConsequencesInternalError, FABL.learningConsequencesInternalError_pos, FABL.learningConsequencesDegree, FABL.learningConsequencesThreshold, FABL.learningConsequencesThreshold_pos, FABL.learningConsequencesCoordinateCap, FABL.learningConsequencesFamilyBound, FABL.learningConsequencesFamilyBound_pos, FABL.learningConsequencesTargetFamily, FABL.fourierWeightOutside_lowDegreeSubsets_influential_le_add, FABL.sqrt_learningConsequencesThreshold, FABL.spectrum_concentrated_up_to_learningConsequencesDegree, FABL.learningConsequencesTargetFamily_spectrum_concentrated, FABL.card_influentialCoordinates_learningConsequencesThreshold_le, FABL.card_learningConsequencesTargetFamily_le, FABL.boundedInfluenceQueryLearningProgram, FABL.boundedInfluenceQueryLearningProgram_failureProbability_le_one_tenth, FABL.boundedInfluenceQueryLearningProgram_queries_le, FABL.boundedInfluenceQueryLearningProgram_work_le, FABL.singletonFourierFamily, FABL.singleton_mem_singletonFourierFamily, FABL.card_singletonFourierFamily, FABL.singletonInfluenceAccuracy, FABL.singletonInfluenceAccuracy_value, FABL.singletonInfluenceAccuracy_le_quarter_threshold, FABL.singletonInfluenceConfidence, FABL.singletonInfluenceSampleCount, FABL.empiricalInfluentialCoordinatesUncapped, FABL.empiricalInfluentialCoordinates, FABL.card_empiricalInfluentialCoordinates_le, FABL.empiricalInfluentialCoordinatesFromInputs, FABL.monotoneInfluenceSelectionProgram, FABL.monotoneInfluenceSelectionProgram_cost_eq, FABL.card_lowDegreeSubsets_empiricalInfluentialCoordinates_le, FABL.card_halfThresholdInfluentialCoordinates_le, FABL.fourierCoeff_singleton_eq_booleanInfluence_of_monotone, FABL.influentialCoordinates_subset_empiricalInfluentialCoordinates_of_no_bad, FABL.monotoneSelectionBad, FABL.monotoneInfluenceSelectionProgram_failureProbability_le_one_twentieth, FABL.boundedFamilyCoefficientAccuracy, FABL.boundedFamilyCoefficientConfidence, FABL.boundedFamilySampleCount, FABL.boundedFiniteFamilyFourierEstimatorProgram, FABL.boundedFamilyCoefficientAccuracy_le_finiteFamilyCoefficientAccuracy, FABL.relativeHammingDist_boundedFiniteFamilyOutput_le_of_no_bad, FABL.boundedFiniteFamilyFourierEstimatorProgram_failureProbability_le_one_twentieth, FABL.boundedFiniteFamilyFourierEstimatorProgram_cost_eq, FABL.boundedFiniteFamilyFourierEstimatorProgram_cost_le, FABL.monotoneSelectedFourierFamily, FABL.monotoneSelectedFourierFamily_nonempty, FABL.card_monotoneSelectedFourierFamily_le, FABL.monotoneBoundedInfluenceSecondStage, FABL.monotoneBoundedInfluenceRandomExampleProgram, FABL.monotoneSelectedFourierFamily_spectrum_concentrated, FABL.monotoneBoundedInfluenceRandomExampleProgram_failureProbability_le_one_tenth, FABL.monotoneBoundedInfluenceRandomExampleBudget, FABL.monotoneBoundedInfluenceWorkBudget, FABL.monotoneBoundedInfluenceRandomExampleProgram_cost_le, FABL.FiniteDecisionTree.leafCount_mapOutput, FABL.FiniteDecisionTree.mapOutput_signValue_computes, FABL.totalInfluence_le_sqrt_logb_leafCount_of_monotone, FABL.FiniteDecisionTree.exists_computingTree_leafCount_eq_deterministicSize, FABL.totalInfluence_le_sqrt_logb_deterministicSize_of_monotone, FABL.decisionTreeSizeInfluenceBound, FABL.totalInfluence_le_decisionTreeSizeInfluenceBound, FABL.monotoneDecisionTreeSizeRandomExampleProgram, FABL.monotoneDecisionTreeSizeRandomExampleProgram_failureProbability_le_one_tenth, FABL.monotoneDecisionTreeSizeRandomExampleProgram_cost_le, FABL.LearningConsequencesSubsqrtRegime, FABL.learningConsequencesDegreeCoefficient, FABL.learningConsequencesCoordinateCoefficient, FABL.learningConsequencesFamilyExponent, FABL.nat_succ_le_two_pow, FABL.nat_self_le_two_pow, FABL.two_pow_clog_le_two_mul, FABL.learningConsequencesDegree_le_subsqrt, FABL.sqrt_add_one_sq_le_two_mul_add_one, FABL.learningConsequencesCoordinateRatio_le_two_pow, FABL.learningConsequencesCoordinateCap_add_one_le_two_pow, FABL.learningConsequencesFamilyBound_le_fixed_power, FABL.learningConsequencesFamilyConstant, FABL.learningConsequencesQueryExponent, FABL.learningConsequencesWorkExponent, FABL.learningConsequencesQueryConstant, FABL.learningConsequencesWorkConstant, FABL.learningConsequencesFamilyBound_add_one_le_fixed_power, FABL.one_div_accuracy_pow_le, FABL.kmResourceExpression_le_fixed_power, FABL.boundedInfluenceQueryBudget_le_fixed_power, FABL.boundedInfluenceWorkBudget_le_fixed_power, FABL.boundedFamilyCoefficientFailureBits_eq, FABL.boundedFamilySampleCount_cast_le, FABL.learningConsequencesSecondStageSampleConstant, FABL.learningConsequencesSecondStageSampleExponent, FABL.cubicSampleExpression_le_fixed_power, FABL.boundedFamilySampleCount_le_fixed_power, FABL.learningConsequencesSingletonExponentCoefficient, FABL.one_div_learningConsequencesThreshold_sq_le_expression, FABL.learningConsequencesSingletonExpression_le_two_pow, FABL.one_div_learningConsequencesThreshold_sq_le_two_pow, FABL.one_div_singletonInfluenceAccuracy_sq_le, FABL.singletonInfluenceFailureBits_eq, FABL.singletonInfluenceSampleCount_cast_le_subsqrt, FABL.learningConsequencesSingletonSampleConstant, FABL.learningConsequencesSingletonSampleExponent, FABL.two_pow_mul_sqrt_clog_add_one_le_fixed_power, FABL.singletonInfluenceSampleCount_le_fixed_power, FABL.learningConsequencesRandomExampleExponent, FABL.learningConsequencesRandomExampleConstant, FABL.learningConsequencesRandomExampleWorkExponent, FABL.learningConsequencesRandomExampleWorkConstant, FABL.monotoneBoundedInfluenceRandomExampleBudget_le_fixed_power, FABL.monotoneBoundedInfluenceWorkBudget_le_fixed_power, FABL.monotoneBoundedInfluenceRandomExampleProgram_cost_le_fixed_power, FABL.decisionTreeSizeInfluenceBound_subsqrtRegime, FABL.decisionTreeSizeFamilyBound_le_fixed_power, FABL.monotoneDecisionTreeSizeRandomExampleProgram_cost_le_fixed_power") (uses := "theorem-9.28, theorem-3.37, corollary-3.32, os-inequality-8.6, exercise-8.43") (tags := "section-9-7, support, fidelity-exact-with-explicit-resource-bounds")
*Exercise 9.21.* Prove the following learning consequences:

1. every Boolean class satisfying
   $`\mathbf I[f]\le O(\sqrt{\log n})` is query-learnable to a fixed
   constant error in $`\operatorname{poly}(n)` time;
2. its monotone subclass is learnable from random examples;
3. monotone functions with decision-tree size $`\operatorname{poly}(n)`
   are learnable from random examples.
:::

:::lemma_ "exercise-9.22" (parent := "fabl-chapter-9") (lean := "FABL.rpow_sq_eq_sq_rpow, FABL.noiseRpow_pow_sq, FABL.weighted_geometric_sum_le, FABL.noiseOperator_two_interpolation, FABL.noiseOperator_q_interpolation") (uses := "two-q-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.22.* If $`q\ge2`, $`0\le\lambda\le1`, and
$$`
 \rho^\lambda\le1/\sqrt{q-1},
`
prove the interpolation estimate
$$`
 \|T_\rho f\|_q
 \le\|T_\rho f\|_2^{1-\lambda}\|f\|_2^\lambda.
`
:::

:::lemma_ "exercise-9.23" (parent := "fabl-chapter-9") (lean := "FABL.one_sub_le_inv_sqrt_one_add_two_mul, FABL.abs_noiseOperator_le_one, FABL.bounded_noise_qMoment_le") (uses := "two-q-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.23.* If $`f` takes values in $`[-1,1]`,
$`0\le\epsilon\le1`, and $`q\ge2+2\epsilon`, prove
$$`
 \|T_{1-\epsilon}f\|_q^q
 \le\|T_{1/\sqrt{1+2\epsilon}}f\|_q^q
 \le(\|f\|_2^2)^{1+\epsilon}.
`
:::

:::lemma_ "exercise-9.24" (parent := "fabl-chapter-9") (lean := "FABL.positiveCorrelation, FABL.correlationResidualVariance, FABL.correlationResidualVariance_pos, FABL.correlationResidualVariance_ne_zero, FABL.correlatedGaussianDensity, FABL.correlatedGaussianDensity_nonneg, FABL.correlatedGaussianDensity_pos, FABL.integral_Ioi_centered_mul_gaussianPDFReal, FABL.correlatedGaussianDensity_formula, FABL.correlatedGaussianDensity_comm, FABL.integral_Ioi_second_centered_mul_correlatedGaussianDensity, FABL.integral_Ioi_first_centered_mul_correlatedGaussianDensity, FABL.gaussian_weighted_quadrant_integral_eq_variance_sq_mul_density, FABL.variance_sq_mul_correlatedGaussianDensity_diagonal, FABL.gaussian_weighted_quadrant_integral, FABL.gaussianQuadrantAtThreshold, FABL.gaussianQuadrantAtThreshold_eq_measure, FABL.gaussianQuadrantAtThreshold_le_tail_rpow, FABL.gaussianConditionalSlope, FABL.gaussianConditionalSlope_pos, FABL.sqrt_residual_mul_gaussianConditionalSlope, FABL.gaussianQuadrantAtThreshold_ge_rectangle, FABL.standardGaussian_measureReal_Ioo_eq_integral, FABL.standardGaussianDensity_antitone_of_nonneg, FABL.density_endpoint_div_le_standardGaussian_interval, FABL.exp_neg_three_halves_mul_density_le_shifted_density, FABL.exp_neg_three_halves_mul_density_div_le_standardGaussian_interval, FABL.gaussianConditionalSlope_sq, FABL.one_add_gaussianConditionalSlope_sq, FABL.gaussianQuadrantAtThreshold_lower_mills, FABL.standardGaussianDensity_mul_slope_density, FABL.gaussianConditionalSlope_div_large_denominator_le, FABL.gaussianQuadrantLowerConstant, FABL.gaussianQuadrantLowerConstant_pos, FABL.gaussianQuadrantAtThreshold_lower_exp_div_sq, FABL.HasSoftPowerAtZero, FABL.tendsto_log_standardGaussianUpperTail_div_sq, FABL.tendsto_log_div_sq_atTop, FABL.tendsto_const_div_sq_atTop, FABL.log_gaussianQuadrantLowerScale, FABL.tendsto_log_gaussianQuadrantLowerScale_div_tailLog, FABL.tendsto_log_gaussianQuadrantAtThreshold_div_tailLog, FABL.gaussianQuadrantProbability_hasSoftPower, FABL.normalized_mills_power_eq_exp_div_sq, FABL.gaussianQuadrantPolylogConstant, FABL.gaussianQuadrantPolylogConstant_pos, FABL.gaussianQuadrantAtThreshold_lower_tail_rpow_div_quantilePower, FABL.eventually_gaussianQuadrantProbability_polylog_bounds, FABL.gaussianBadTailAtThreshold, FABL.tendsto_shift_div_correlation_atTop, FABL.tendsto_shift_div_correlation_sq_div_sq, FABL.tendsto_log_gaussianBadTail_div_sq, FABL.tendsto_log_gaussianBadTail_div_tailLog, FABL.gaussianBadTailProbability, FABL.gaussianBadTailProbability_hasSoftPower, FABL.mainPower_lt_badTailPower, FABL.gaussianBadTailProbability_isLittleO_mainPower") (uses := "small-set-expansion-9.5, support-exercise-5.32, support-standard-gaussian-mills-ratio") (tags := "section-9-7, support, fidelity-exact-with-explicit-polylog-bounds")
*Exercise 9.24.* Fix $`0<\rho<1`.  If $`\Lambda_\rho(\mu)` is the
upper-right quadrant probability of two standard Gaussians with correlation
$`\rho` and equal threshold chosen to give one-dimensional tail $`\mu`, prove
$$`
 \Lambda_\rho(\mu)
 =\widetilde\Theta
   \left(\mu^{2/(1+\rho)}\right)
 \qquad(\mu\to0).
`
Establish the integration identity
$$`
\int_t^\infty\!\int_t^\infty
 (z_2-\rho z_1)(z_1-\rho t)\phi_\rho(z_1,z_2)
 \,dz_1dz_2
 =\frac{(1-\rho^2)^{3/2}}{2\pi}
  e^{-t^2/(1+\rho)},
 \tag{9.17}
`
and prove that
$`\Pr[z_1>(t-1)/\rho]=\widetilde\Theta(\mu^{1/\rho^2})` is asymptotically
smaller than $`\mu^{2/(1+\rho)}`.
:::

:::definition "exercise-9.25" (parent := "fabl-chapter-9") (lean := "FABL.CoalitionCanAttain, FABL.coalitionSuccessProbability, FABL.coalitionalInfluenceToward, FABL.coalitionalInfluence, FABL.coalitionCanAttain_current, FABL.uniformProbability_mono, FABL.coalitionalInfluenceToward_nonneg, FABL.coalitionalInfluence_mem_Icc, FABL.coalitionalInfluence_eq_toward_add_toward, FABL.coalitionCanAttain_one_iff_bribe_one, FABL.coalitionCanAttain_neg_one_iff_bribe_neg_one, FABL.coalitionalInfluenceToward_one_eq_mean_change, FABL.coalitionalInfluenceToward_neg_one_eq_mean_change, FABL.coalitionCanAttain_singleton_iff, FABL.coalitionCanAttain_singleton_both_iff_isPivotal, FABL.coalitionalInfluence_singleton, FABL.coalitionalInfluenceToward_singleton, FABL.exercise9_25_singleton_equalities, FABL.coalitionalInfluence_parity_univ, FABL.mean_toReal_mono, FABL.mean_bribeFunction_mono_set_one, FABL.mean_bribeFunction_mono_set_neg_one, FABL.proposition9_27_fixed_coalition, FABL.coalitionalInfluenceToward_le_complement_probability, FABL.tribesBlockEmbedding, FABL.tribesBlockCoordinates, FABL.card_tribesBlockCoordinates, FABL.mem_tribesBlockCoordinates, FABL.bribeFunction_tribes_block_neg_one, FABL.coalitionalInfluenceToward_tribes_block_neg_one, FABL.criticalTribes_towardTrue_max_exact, FABL.criticalTribes_towardTrue_excess_isBigO, FABL.criticalTribes_towardTrue_omega_iff_deficit_omega, FABL.uniformProbability_all_neg_one_on_finset, FABL.tribesRestCoordinates, FABL.mem_tribesBlockCoordinates_self, FABL.card_tribesRestCoordinates, FABL.tribesRestTrue_iff_all_neg_on_restCoordinates, FABL.uniformProbability_tribesRestTrue, FABL.bribeInput_flipCoordinate_of_not_mem, FABL.isPivotal_bribeFunction_tribes_imp_restTrue, FABL.booleanInfluence_bribeFunction_tribes_le, FABL.two_mul_inv_two_pow_eq_inv_pred_pow, FABL.mean_bribeFunction_tribes_one_sub_mean_le, FABL.coalitionalInfluenceToward_tribes_one_le_card_mul_inv_pow, FABL.coalitionalInfluenceToward_criticalTribes_one_le, FABL.tendsto_tribesCriticalPowerRelativeError_zero, FABL.eventually_inv_two_pow_le_two_mul_log_dimension_div_dimension, FABL.eventually_coalitionalInfluenceToward_criticalTribes_one_le_log_bound, FABL.coalitionalInfluence_criticalTribes_le_half_add_succ_card_mul_inv_pow, FABL.criticalTribesCoalitionConstant, FABL.criticalTribesCoalitionConstant_pos, FABL.tendsto_log_tribesCriticalDimension_div_dimension_zero, FABL.eventually_criticalTribes_coalitionalInfluence_le_fiftyOnePercent, FABL.majorityCoalitionSplitEquiv, FABL.majorityHeadEmbedding, FABL.majorityHeadCoalition, FABL.card_majorityHeadCoalition, FABL.mem_majorityHeadCoalition_left, FABL.not_mem_majorityHeadCoalition_right, FABL.mem_majorityHeadCoalition_castAdd, FABL.not_mem_majorityHeadCoalition_natAdd, FABL.expect_majorityCoalitionSplit_tail, FABL.majorityAfterHeadBribe, FABL.bribeFunction_majority_head_apply, FABL.mean_bribeFunction_majority_head, FABL.thresholdSign_nat_add_sign_sum_eq_one_iff, FABL.thresholdSign_sign_sum_sub_nat_eq_one_iff, FABL.majorityPlusBribeThreshold, FABL.majorityMinusBribeThreshold, FABL.majorityAfterHeadBribe_one_indicator, FABL.majorityAfterHeadBribe_neg_one_one_indicator, FABL.positiveBias_bribeFunction_majority_head, FABL.positiveBias_bribeFunction_majority_head_one, FABL.positiveBias_bribeFunction_majority_head_neg_one, FABL.positiveBias_majority_eq_hammingUpperTail, FABL.coalitionalInfluenceToward_one_eq_positiveBias_change, FABL.coalitionalInfluenceToward_neg_one_eq_positiveBias_change, FABL.coalitionalInfluenceToward_majority_head_one, FABL.coalitionalInfluenceToward_majority_head_neg_one, FABL.abs_expect_hammingUpperTailIndicator_dimension_le, FABL.majority_head_directed_influence_finite_error, FABL.tendsto_expect_hammingUpperTailIndicator_of_tendsto, FABL.majorityCoalitionGaussianLimit, FABL.standardGaussianUpperTail_zero, FABL.tendsto_majorityPlusBribeThreshold, FABL.tendsto_majorityMinusBribeThreshold, FABL.tendsto_majorityBaselineThreshold, FABL.tendsto_majority_head_directed_influences, FABL.tendsto_majority_head_total_coalitionalInfluence, FABL.tendsto_majority_outside_ratio_of_total_ratio, FABL.tendsto_majority_head_directed_influences_totalDimension, FABL.tendsto_majority_head_total_coalitionalInfluence_totalDimension, FABL.tendsto_majority_head_total_coalitionalInfluence_zero_of_subsqrt, FABL.tendsto_expect_hammingUpperTailIndicator_of_tail_tendsto, FABL.tendsto_majority_outside_ratio_atTop_of_total_ratio_atTop, FABL.tendsto_majority_head_total_coalitionalInfluence_one_of_omega_sqrt, FABL.coalitionTransportPerm, FABL.mem_coalitionTransportPerm_iff, FABL.bribeInput_permuteInput_coalitionTransport, FABL.mean_bribeFunction_majority_eq_of_card, FABL.coalitionalInfluenceToward_majority_eq_of_card, FABL.coalitionalInfluence_majority_eq_of_card, FABL.tendsto_majority_arbitraryCoalition_total, FABL.tendsto_majority_arbitraryCoalition_directed, FABL.tendsto_majority_arbitraryCoalition_zero_of_subsqrt, FABL.tendsto_majority_arbitraryCoalition_one_of_omega_sqrt, FABL.two_pow_sub_two_le_tribesCriticalSize, FABL.width_le_clog_tribesCriticalDimension, FABL.criticalTribes_towardTrue_max_clog_exact") (uses := "definition-2.12, proposition-4.12, proposition-9.27") (tags := "section-9-7, support, erratum, fidelity-corrected-exact-max-and-one-sided-critical-rounding")
*Exercise 9.25.* For $`J\subseteq[n]` and
$`\bar J=[n]\setminus J`, define coalitional influence by
$$`
 \widetilde{\operatorname{Inf}}_J[f]
 =\Pr_{z\sim\{-1,1\}^{\bar J}}
  [f_{\bar J\mid z}\text{ is nonconstant}],
`
and influence toward $`b\in\{-1,1\}` by
$$`
 \widetilde{\operatorname{Inf}}_J^b[f]
 =\Pr[f_{\bar J\mid z}\text{ can attain }b]-\Pr[f=b].
`
Prove:

1. for a singleton $`J=\{i\}`,
   $$`
   \operatorname{Inf}_i[f]
   =\widetilde{\operatorname{Inf}}_J[f]
   =2\widetilde{\operatorname{Inf}}_J^{+}[f]
   =2\widetilde{\operatorname{Inf}}_J^{-}[f];
   `
2. $`0\le\widetilde{\operatorname{Inf}}_J[f]\le1` and
   $`\widetilde{\operatorname{Inf}}_J
    =\widetilde{\operatorname{Inf}}_J^+
     +\widetilde{\operatorname{Inf}}_J^-`;
3. for monotone $`f`, the toward-$`b` influence is the bias change obtained
   by fixing all coordinates of $`J` to $`b`;
4. every nonempty coalition has influence $`1` on parity;
5. if $`|J|=t\sqrt n`, Majority has toward influences
   $`\Phi(t)-1/2\pm o(1)` and total influence
   $`2\Phi(t)-1\pm o(1)`;
6. for critical Tribes, write
   $`\operatorname{deficit}_w=(1-2^{-w})^{s_w}-1/2`.  For $`w\ge4` the
   book's coalition cap is represented exactly by
   $`|J|\le\operatorname{clog}_2(n_w)`; its toward-True maximum is
   $`1/2+\operatorname{deficit}_w`, attained by one complete width-$`w`
   tribe.  Moreover
   $`0\le\operatorname{deficit}_w=O(\log n_w/n_w)`; the printed matching
   $`\Theta` lower bound would require the additional condition
   $`\log n_w/n_w=O(\operatorname{deficit}_w)`, which Proposition 4.12 does
   not supply for the critical integer rounding.  The toward-False influence is at most
   $`2|J|\log n_w/n_w` eventually, and the explicit universal constant
   $`c=1/800` ensures $`|J|\le cn_w/\log n_w` gives total coalitional
   influence at most $`.51`.
:::

:::lemma_ "exercise-9.26" (parent := "fabl-chapter-9") (lean := "FABL.addressingAddressEquiv, FABL.addressingInputEquiv, FABL.addressingFunction, FABL.addressingAddressCoordinate, FABL.addressingDataCoordinate, FABL.addressingInputEquiv_addressCoordinate, FABL.addressingInputEquiv_dataCoordinate, FABL.addressingSelectedCoordinate, FABL.addressingInputEquiv_first_flip_selected, FABL.addressingSelectedCoordinate_flip, FABL.addressingFunction_flip_selected, FABL.addressingInputEquiv_first_flip_data, FABL.addressingFunction_flip_data_of_ne, FABL.addressingRelevantCoordinates, FABL.isPivotal_addressingFunction_mem_relevant, FABL.card_addressingRelevantCoordinates_le, FABL.sensitivity_addressingFunction_le, FABL.totalInfluence_addressingFunction_le, FABL.addressingFlipEquiv, FABL.addressingFlipEquiv_apply, FABL.eq_addressingFlip_of_dependsOn, FABL.addressingErrorIndicator, FABL.one_le_addressingErrorIndicator_add_flip, FABL.sum_addressingErrorIndicator_flip, FABL.two_mul_sum_addressingErrorIndicator_ge_event_card, FABL.addressingDataIndicesIn, FABL.card_addressingDataIndicesIn_le, FABL.card_addressingDataIndicesOutside_ge, FABL.uniformProbability_addressingSelectedOutside, FABL.uniformProbability_addressingSelectedOutside_ge_half, FABL.two_mul_relativeHammingDist_addressing_ge_event, FABL.relativeHammingDist_addressing_ge_quarter, FABL.not_close_addressing_of_isKJunta, FABL.exercise9_26_addressing_witness") (uses := "friedgut-junta-theorem-9.6, definition-2.4, proposition-2.28") (tags := "section-9-7, support, fidelity-exact-alternative-addressing-witness")
*Exercise 9.26.* Use the construction of Exercise 4.15 to prove that the
exponential dependence on $`\mathbf I[f]` in Friedgut's Junta Theorem is
necessary up to constants in the exponent.

The formal proof uses the equivalent addressing-function witness: on
$`m+2^m` variables it has total influence at most $`m+1`, while every
$`2^{m-1}`-junta is at least $`1/4`-far.  This proves the same exponential
necessity conclusion without importing an unformalized Exercise 4.15 lemma.
:::

:::theorem "exercise-9.27" (parent := "fabl-chapter-9") (lean := "FABL.positiveBias, FABL.positiveBias_eq_mean, FABL.positiveBias_mem_Icc, FABL.variance_eq_four_mul_positiveBias, FABL.briberyRate, FABL.briberyRate_pos, FABL.briberyRate_le_one_half, FABL.maximumInfluenceCoordinate_positiveBias_step, FABL.briberySetsTo, FABL.briberySetsTo_succ, FABL.card_briberySetsTo_le, FABL.briberySetsTo_stable, FABL.maximumInfluenceCoordinate_fresh_of_bias, FABL.card_briberySetsTo_eq_of_mean_lt, FABL.positiveBias_odds_step, FABL.briberySetsTo_odds_invariant, FABL.mean_bribeFunction_univ_one_of_positiveBias, FABL.mean_briberySetsTo_final_ge_target, FABL.mean_lt_target_of_final_card_gt, FABL.log_one_add_two_mul_briberyRate_ge, FABL.exercise9_27_positive, FABL.variance_dualBooleanFunction, FABL.exercise9_27_coalition") (uses := "proposition-9.27, exercise-9.25") (tags := "section-9-7, support, fidelity-exact-with-explicit-bound")
*Exercise 9.27.* Let $`f` be monotone with
$`\operatorname{Var}[f]\ge\delta>0` and $`0<\epsilon<1/2`.  Prove there
is $`J` with
$$`
 |J|\le
 O\left(\log\frac1{\epsilon\delta}\right)
 \frac n{\log n}
`
such that fixing $`J` to $`1` makes the expectation at least
$`1-\epsilon`.  Prove also that a coalition of the same size has total
influence at least $`1-\epsilon`.
:::

:::theorem "exercise-9.28" (parent := "fabl-chapter-9") (lean := "FABL.coordinatePolarization, FABL.coordinateExpectation_coordinatePolarization_toReal, FABL.mean_coordinatePolarization, FABL.uniformProbability_coordinatePolarization_eq, FABL.setCoordinate_comm_of_ne, FABL.isMonotoneInCoordinate_coordinatePolarization_self, FABL.isMonotoneInCoordinate_coordinatePolarization, FABL.coalitionCanAttain_coordinatePolarization_imp_of_mem, FABL.coalitionCanAttain_coordinatePolarization_one_set_one_imp, FABL.coalitionCanAttain_coordinatePolarization_one_set_neg_one_imp, FABL.coalitionCanAttain_coordinatePolarization_neg_one_set_one_imp, FABL.coalitionCanAttain_coordinatePolarization_neg_one_set_neg_one_imp, FABL.mean_le_mean_of_pointwise, FABL.indicator_pair_le_of_union_inter, FABL.indicator_pair_le_of_imp, FABL.coalitionSuccessProbability_coordinatePolarization_le, FABL.coalitionalInfluenceToward_coordinatePolarization_le, FABL.coalitionalInfluence_coordinatePolarization_le, FABL.polarizeCoordinates, FABL.mean_polarizeCoordinates, FABL.coalitionalInfluenceToward_polarizeCoordinates_le, FABL.coalitionalInfluence_polarizeCoordinates_le, FABL.isMonotoneInCoordinate_polarizeCoordinates, FABL.isMonotoneInCoordinate_polarizeCoordinates_of_mem, FABL.le_bribeInput_one_of_isMonotoneInCoordinate, FABL.monotone_of_isMonotoneInCoordinate, FABL.monotonization, FABL.mean_monotonization, FABL.isMonotoneInCoordinate_monotonization, FABL.monotone_monotonization, FABL.coalitionalInfluenceToward_monotonization_le, FABL.coalitionalInfluence_monotonization_le, FABL.variance_monotonization, FABL.exercise9_28_coalition") (uses := "exercise-9.25, exercise-9.27") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.28.* Define the monotonization $`f^*` of a Boolean function.
Prove that monotonization does not increase either toward-$`b` or total
coalitional influence.  Deduce for every Boolean $`f` the existence of a
coalition of the cardinality in Exercise 9.27 whose influence is at least
$`1-\epsilon`.
:::

:::lemma_ "exercise-9.29" (parent := "fabl-chapter-9") (uses := "kkl-edge-isoperimetric-9.6, equation-9.15, kkl-theorem") (tags := "section-9-7, support, reused-earlier-canonical-declaration")
*Exercise 9.29.* Establish the general-variance KKL Edge-Isoperimetric
Theorem.  In place of the unbiased spectral step prove
$$`
 3\sum_{|S|\ge1}(1/3)^{|S|}\widehat f(S)^2
 \ge
 3\operatorname{Var}[f]
 3^{-\mathbf I[f]/\operatorname{Var}[f]}.
`
:::

:::lemma_ "exercise-9.30" (parent := "fabl-chapter-9") (lean := "FABL.variance_mul_rho_rpow_sub_one_le_totalStableInfluence, FABL.totalStableInfluence_le_maximumInfluence_rpow_mul, FABL.exercise9_30Rho, FABL.exercise9_30Rho_mem_Ioc, FABL.exercise9_30_exponent_identity, FABL.exercise9_30_compact, FABL.exercise9_30_rho_form, FABL.exercise9_30_parameterized, FABL.exercise9_30LogRemainder, FABL.exercise9_30LogRemainder_nonneg, FABL.exercise9_30_rho_rpow_inv_lower, FABL.exercise9_30_refined, FABL.exercise9_30KKLError, FABL.exercise9_30_asymptotic_bound_of_large, FABL.tendsto_exercise9_30KKLError, FABL.eventually_exercise9_30_numeric_conditions, FABL.eventually_exercise9_30_asymptotic_kkl") (uses := "kkl-edge-isoperimetric-9.6, corollary-9.25") (tags := "section-9-7, support, fidelity-exact-with-explicit-error")
*Exercise 9.30.* For $`0<\delta<1`, prove
$$`
 \operatorname{MaxInf}[f]
 \ge
 \left(\frac{1+\delta}{1-\delta}\right)^{1/\delta}
 \left(\frac1{\widetilde I[f]}\right)^{1/\delta}
 \left(\frac{1-\delta}{1+\delta}\right)^{\widetilde I[f]/\delta}.
`
Deduce a $`\widetilde\Omega(C^{-\widetilde I[f]})` bound for every
$`C>e^2`.  Taking
$`\delta=1/(2\widetilde I[f]^{1/3})`, obtain the refined explicit bound in
the exercise and conclude
$$`
 \operatorname{MaxInf}[f]
 \ge
 \frac12\operatorname{Var}[f]
 \frac{\ln n}{n}(1-o_n(1)).
`
:::

:::lemma_ "exercise-9.31" (parent := "fabl-chapter-9") (lean := "FABL.improvedFriedgutRho_pos, FABL.improvedFriedgutRho_le_one, FABL.improvedFriedgutRho_lt_one, FABL.improvedFriedgutConstant_eq_inv_rho_sq, FABL.two_div_eta_add_one_eq_inv_improvedFriedgutRho, FABL.improvedFriedgutGeneralConstant_eq_inv_rho_rpow, FABL.lowDegreeCoordinateMass_le_inv_rho_pow_mul_stableInfluence, FABL.stableInfluence_improvedFriedgutRho_le, FABL.improvedFriedgutThreshold_pos, FABL.improvedFriedgutThreshold_rpow, FABL.lowDegreeOutsideInfluentialMass_le_improved, FABL.lowDegreeOutsideInfluentialMass_improvedThreshold_le, FABL.fourierWeightOutside_improvedFriedgutFamily, FABL.improvedFriedgutGeneralConstant_pow, FABL.improvedFriedgut_generalDenominator_identity, FABL.improvedFriedgutThreshold_lower, FABL.improvedFriedgut_bookDenominator_identity, FABL.improvedFriedgutSmallFamily, FABL.fourierWeightOutside_improvedFriedgutSmallFamily_le_add, FABL.improvedFriedgut_small_spectrum_concentrated, FABL.improvedFriedgut_coordinateJunta_close, FABL.improvedFriedgut_exists_close_junta_general, FABL.improvedFriedgut_exists_close_junta") (uses := "remark-9.29, corollary-9.25") (tags := "section-9-7, support, fidelity-exact-with-eta-range-explicit")
*Exercise 9.31.* For $`0<\eta\le1`, establish the improved
influential-coordinate cardinality claim in Remark 9.29 with
$`C(\eta)=(2/\eta+1)^2`.
:::

:::theorem "exercise-9.32" (parent := "fabl-chapter-9") (lean := "FABL.varianceFriedgutError, FABL.varianceFriedgutDegree, FABL.varianceFriedgutCoordinates, FABL.varianceFriedgutDegree_eq, FABL.card_varianceFriedgutCoordinates_le, FABL.varianceLargeCoeffFamily, FABL.three_variance_div_four_le_sum_varianceLargeCoeffFamily, FABL.exists_varianceSensitive_large_fourierCoeff") (uses := "corollary-9.32, theorem-2.39") (tags := "section-9-7, support, fidelity-exact-with-explicit-bound")
*Exercise 9.32.* If $`f` is nonconstant, prove there is
$`S\subseteq[n]` such that
$$`
 0<|S|\le O\left(\frac{\mathbf I[f]}{\operatorname{Var}[f]}\right)
`
and
$$`
 \widehat f(S)^2
 \ge
 \exp\left(
  -O\left(\frac{\mathbf I[f]^2}{\operatorname{Var}[f]^2}\right)
 \right).
`
:::

:::theorem "exercise-9.33" (parent := "fabl-chapter-9") (lean := "FABL.exists_singletonCoeff_ge_edgeKKL, FABL.exists_nonempty_singleton_fourierCoeff_sq_ge_edgeKKL_sq") (uses := "exercise-9.32, kkl-edge-isoperimetric-9.6, proposition-2.21") (tags := "section-9-7, support, fidelity-exact-with-explicit-bound")
*Exercise 9.33.* If $`f` is nonconstant and monotone, improve the preceding
bound to some nonempty $`S` satisfying
$$`
 \widehat f(S)^2
 \ge
 \exp\left(
  -O\left(\frac{\mathbf I[f]}{\operatorname{Var}[f]}\right)
 \right).
`
In fact prove that one may take $`|S|\le1`.
:::

:::lemma_ "exercise-9.34" (parent := "fabl-chapter-9") (lean := "FABL.fourierSparsity, FABL.fourier_expansion_support, FABL.sum_sq_fourierCoeff_support, FABL.sq_le_fourierSparsity_mul_secondMoment, FABL.fourthMoment_le_fourierSparsity_mul_secondMoment_sq, FABL.uniformLpNorm_four_le_fourierSparsity_rpow_mul_two") (uses := "parseval") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.34.* For every real function on the cube, prove
$$`
 \|f\|_4
 \le
 \operatorname{sparsity}(\widehat f)^{1/4}\|f\|_2.
`
:::

:::theorem "exercise-9.35" (parent := "fabl-chapter-9") (lean := "FABL.uniform_expect_prod_le_prod_uniformLpNorm, FABL.mixed_even_noise_moment_le") (uses := "two-q-hypercontractivity-9.0") (tags := "section-9-7, support, fidelity-exact")
*Exercise 9.35.* Let $`q=2r` be a positive even integer and
$`\rho=1/\sqrt{q-1}`.  For arbitrary
$`f_1,\ldots,f_r:\{-1,1\}^n\to\mathbb R`, prove
$$`
 \mathbb E\left[
  \prod_{i=1}^r(T_\rho f_i)^2
 \right]
 \le
 \prod_{i=1}^r\mathbb E[f_i^2].
`
:::

:::theorem "exercise-9.36" (parent := "fabl-chapter-9") (lean := "FABL.pmfExpectation_affine_pow, FABL.sum_range_two_mul_add_one_eq_sum_even, FABL.affine_evenMoment_le_of_momentConditions, FABL.pmfLpNorm_two_affine_centered, FABL.IsPmfTwoEvenHypercontractive, FABL.isPmfTwoEvenHypercontractive_of_momentConditions, FABL.pmfLpNorm_even_pow_eq_pmfExpectation_even, FABL.pmfExpectation_affine_evenMoment_of_oddMoments, FABL.isPmfTwoEvenHypercontractive_necessary_sq, FABL.isPmfTwoEvenHypercontractive_iff_of_momentConditions, FABL.pmfExpectation_uniformSign_evenMoment, FABL.pmfExpectation_uniformSign_oddMoment, FABL.uniformSign_twoEven_of_rho_le, FABL.pmfExpectation_uniformSign_affine_evenMoment, FABL.uniformLpNorm_even_pow_eq_expect_even, FABL.uniformSign_twoEven_necessary_sq, FABL.uniformSign_twoEven_iff, FABL.sharpEvenMomentNoise, FABL.sharpEvenMomentBound, FABL.sharpEvenMomentNoise_nonneg, FABL.sharpEvenMomentNoise_sq, FABL.sharpEvenMomentBound_one, FABL.first_evenMoment_condition_redundant, FABL.not_first_evenMoment_gt_sharp, FABL.sharp_even_coefficient_mul_bound, FABL.evenMomentCoefficientGap, FABL.evenMomentCoefficientGap_eq_zero_of_sharp, FABL.evenMomentCoefficientGap_le_zero_iff, FABL.affine_evenMoment_le_of_hypercontractive, FABL.sum_evenMomentCoefficientGap_mul_pow_le_zero, FABL.affine_evenMoment_sub_eq_coefficientGap_sum, FABL.higherEvenMomentCoefficientTail, FABL.higherEvenMomentCoefficientTail_tendsto_zero, FABL.coefficientGap_mul_pow_add_higher, FABL.higher_sum_eq_neg_pow_mul_tail, FABL.evenMoment_le_sharp_of_hypercontractive, FABL.not_isPmfTwoEvenHypercontractive_of_evenMoment_gt_sharp, FABL.exists_positive_affine_test_of_evenMoment_gt_sharp, FABL.exists_affine_test_of_evenMoment_gt_sharp") (uses := "definition-9.13, proposition-9.16") (tags := "section-9-7, support, fidelity-exact-coefficientwise-sharpness")
*Exercise 9.36.* Let $`q=2r` be a positive even integer.

1. Prove that a uniform sign is $`(2,q,\rho)`-hypercontractive if and
   only if $`\rho\le1/\sqrt{q-1}`.
2. Prove the same conclusion for every $`X` satisfying
   $`\mathbb E[X^2]=1` and, for all $`1\le j\le r`,
   $$`
   \mathbb E[X^{2j-1}]=0,
   \qquad
   \mathbb E[X^{2j}]
   \le
   (2r-1)^j\frac{\binom rj}{\binom{2r}{2j}}.
   `
3. In the finite-PMF coefficientwise interpretation, prove the sharpness of
   every even-moment condition: after all preceding even coefficients attain
   their sharp values, hypercontractivity at
   $`\rho=1/\sqrt{2r-1}` forces the next displayed bound.  A strict excess
   yields a positive affine test parameter for which hypercontractivity fails.
   The $`j=1` condition is exactly the separately assumed variance
   normalization and is therefore redundant rather than independently
   relaxable.
:::

:::theorem "exercise-9.37" (parent := "fabl-chapter-9") (lean := "FABL.listSymmDiff, FABL.tupleSymmDiff, FABL.not_mem_listSymmDiff_iff_even_countP, FABL.even_countP_of_tupleSymmDiff_eq_empty, FABL.sum_ite_eq_countP_ofFn, FABL.natCard_subtype_eq_countP_ofFn, FABL.list_prod_monomial, FABL.prod_monomial_eq_tupleSymmDiff, FABL.expect_pow_eq_sum_fourierCoeff_of_tupleSymmDiff_empty, FABL.expect_pow_le_sum_abs_fourierCoeff_of_tupleSymmDiff_empty, FABL.BookPartiteVertex, FABL.bookPartiteGraph, FABL.GraphPartitePerfectMatching, FABL.MatchingCompatibleLabeling, FABL.exists_graphPartitePerfectMatching_compatible, FABL.sum_le_inv_mul_sum_of_injective_lifts, FABL.LevelKParityTuple.enumeration, FABL.ParityTupleReordering, FABL.LevelKParityTuple.assignedVertexLabel, FABL.LevelKParityTuple.assignedVertexLabel_injective_on_part, FABL.LevelKParityTuple.assignedLabelFiberEquivPartFiber, FABL.LevelKParityTuple.assignedVertexLabel_even_fiber, FABL.LevelKParityTuple.exists_compatible_matching, FABL.matchingLabelSet, FABL.LevelKParityTuple.matchingLabelSet_assignedVertexLabel, FABL.GraphMatchingLabeling, FABL.LevelKParityTuple.chosenCompatibleMatching, FABL.LevelKParityTuple.chosenCompatibleMatching_spec, FABL.parityTupleMatchingLift, FABL.parityTupleMatchingLift_injective, FABL.card_parityTupleReordering, FABL.parityTupleFourierWeight, FABL.matchingLabelingFourierWeight, FABL.parityTupleMatchingLift_weight, FABL.parityTuple_sum_le_matchingLabeling_sum, FABL.IsFourierHomogeneous, FABL.sum_abs_fourierCoeff_tupleSymmDiff_eq_parityTuple_sum, FABL.homogeneous_evenMoment_le_matchingLabeling_sum, FABL.expect_fin_snoc, FABL.prod_eq_mul_mul_prod_erase_two, FABL.uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular, FABL.uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular_finite, FABL.matching_eq_or_adj_of_toEdge_eq, FABL.graphMatchingPartEdges, FABL.mem_graphMatchingPartEdges_iff, FABL.graphMatchingPartEdge, FABL.graphMatchingPartEdge_mem, FABL.graphMatchingPartEdge_injective, FABL.graphMatchingPartEdgeEquiv, FABL.graphMatchingPartEdges_degree_two, FABL.expect_eq_expect_subtype_of_dependsOn, FABL.LevelKSubset, FABL.InjectiveLabelTuple, FABL.InjectiveLabelTuple.image, FABL.InjectiveLabelTuple.imageEquiv, FABL.InjectiveLabelCodeTarget, FABL.InjectiveLabelTuple.code, FABL.injectiveLabelTuple_code_injective, FABL.sum_injectiveLabelCodeTarget, FABL.sum_injectiveLabelTuple_le_factorial_mul, FABL.sum_labelTuple_fourierCoeff_sq_le, FABL.expect_labelTuple_fourierCoeff_sq_le, FABL.graphMatchingEdgeLabelSet, FABL.graphMatchingEdgeFourierFactor, FABL.graphMatchingEdgeFourierFactor_nonneg, FABL.graphMatchingEdgeFourierFactor_dependsOn, FABL.graphMatchingEdgeFourierFactor_sq_dependsOn, FABL.expect_graphMatchingEdgeFourierFactor_sq_eq, FABL.expect_graphMatchingEdgeFourierFactor_sq_le, FABL.graphMatching_finner, FABL.graphMatching_fixed_expect_le, FABL.card_graphMatchingPartEdges, FABL.card_graphMatching_edgeSet, FABL.graphMatching_fixed_sum_le, FABL.graphMatchingEdgeRepresentative, FABL.graphMatchingEdgeRepresentative_spec, FABL.graphMatchingVertexLabel, FABL.graphMatchingVertexLabel_compatible, FABL.GraphMatchingEdgeAssignment, FABL.graphMatchingEdgeAssignmentToLabeling, FABL.graphMatchingLabelingToEdgeAssignment, FABL.graphMatchingEdgeAssignmentToLabeling_leftInverse, FABL.graphMatchingLabelingToEdgeAssignment_leftInverse, FABL.graphMatchingLabelingEquivEdgeAssignment, FABL.graphMatchingEdgeAssignmentToLabeling_weight, FABL.sum_matchingLabelingFourierWeight_eq_edgeAssignment, FABL.sum_matchingLabelingFourierWeight_le, FABL.homogeneous_evenMoment_le_graphMatching_count, FABL.pairEndpoints, FABL.flattenPairList, FABL.flattenPairList_decodePerfectMatchingCode_perm, FABL.flattenPairList_decodePerfectMatchingCode_nodup, FABL.pairListGraph, FABL.pairListGraph_adj_iff, FABL.pairListGraph_isPerfectMatching, FABL.decodePerfectMatchingCode_map, FABL.bookVertexFinEquiv, FABL.finVertexList, FABL.length_finVertexList, FABL.nodup_finVertexList, FABL.mem_finVertexList, FABL.map_val_finVertexList, FABL.bookVertexList, FABL.length_bookVertexList, FABL.nodup_bookVertexList, FABL.mem_bookVertexList, FABL.decodedBookPartiteEdges, FABL.bookVertexFinEquiv_val_div, FABL.decodedBookPartiteEdges_map_fin, FABL.decode_finVertexList_map_val, FABL.decodedBookPartiteEdge_parts_ne, FABL.pairListGraph_decodedBookPartiteEdges_le, FABL.partiteMatchingGraphOfCode, FABL.pairListGraph_decodePerfectMatchingCode_injective, FABL.CompletePerfectMatching, FABL.perfectMatchingPartner, FABL.perfectMatchingPartner_adj, FABL.perfectMatchingPartner_unique, FABL.perfectMatchingPartner_involutive, FABL.perfectMatchingPartner_ne, FABL.perfectMatchingPartnerPerm, FABL.perfectMatchingPartnerPerm_apply, FABL.perfectMatchingPartnerPerm_injective, FABL.PairingPerm, FABL.perfectMatchingPartnerPerm_cycleType, FABL.completePerfectMatchingToPairingPerm, FABL.completePerfectMatchingToPairingPerm_injective, FABL.card_pairingPerm, FABL.perfectMatchingGraphOfCode, FABL.perfectMatchingGraphOfCode_injective, FABL.card_completePerfectMatching, FABL.perfectMatchingGraphOfCode_bijective, FABL.perfectMatchingCodeEquivCompletePerfectMatching, FABL.partiteMatchingGraphOfCode_injective, FABL.bookVertexEvenFinEquiv, FABL.bookVertexEvenFinEquiv_val_div, FABL.relabelBookMatchingGraph, FABL.graphPartiteMatchingToCompletePerfectMatching, FABL.graphPartiteMatchingToCompletePerfectMatching_injective, FABL.decodedRangeEdge_perfectMatchingGraph_adj, FABL.IsEvenPartitePerfectMatchingCode, FABL.EvenPartitePerfectMatching, FABL.partitePerfectMatchingEvenEquiv, FABL.graphPartiteMatchingCodeRaw, FABL.graphPartiteMatchingCodeRaw_isEvenPartite, FABL.graphPartiteMatchingToEvenCode, FABL.graphPartiteMatchingToEvenCode_injective, FABL.card_graphPartitePerfectMatching_eq_partitePerfectMatching_of_pos, FABL.emptyGraphPartitePerfectMatching, FABL.card_graphPartitePerfectMatching_zero, FABL.card_partitePerfectMatching_zero, FABL.card_graphPartitePerfectMatching_eq_partitePerfectMatching, FABL.graphPartitePerfectMatchingEquivCode, FABL.homogeneous_evenMoment_le_partiteMatching_count, FABL.fourierWeightAtLevel_eq_uniformLpNorm_two_sq_of_homogeneous, FABL.homogeneous_uniformLpNorm_le_partiteMatching, FABL.exercise9_37b_printed_multiplicity_counterexample") (uses := "theorem-9.21, parseval") (tags := "section-9-7, support, erratum, fidelity-corrected-matching-multiplicity")
*Exercise 9.37.* Let $`q=2r` and let $`f=f^{=k}` be homogeneous of degree
$`k\ge1`.

1. Prove
   $$`
   \mathbb E[f^q]
   =\sum_{S_1\mathbin\triangle\cdots\mathbin\triangle S_q=\varnothing}
     \widehat f(S_1)\cdots\widehat f(S_q)
   \le
   \sum
     |\widehat f(S_1)\cdots\widehat f(S_q)|.
   \tag{9.18}
   `
2. Let $`G` be the complete $`q`-partite graph with parts
   $`V_1,\ldots,V_q` of size $`k`, and let $`\mathcal M` be its perfect
   matchings.  The book prints the last sum as equal to
   $$`
   \frac1{(k!)^q}
   \sum_{M\in\mathcal M}\sum_{\ell:M\to[n]}
   |\widehat f(T_1(M,\ell))\cdots\widehat f(T_q(M,\ell))|.
   \tag{9.19}
   `
   This equality is false because a parity tuple may admit several compatible
   perfect matchings; at $`q=4,k=1,n=1` its two sides are $`1` and $`3`.
   Prove instead the corrected upper bound with the same right-hand side.
3. Reindex that corrected matching-label sum by edge assignments (equivalently,
   by ordered matching edges and labels $`i_1,\ldots,i_{rk}\in[n]`).
4. Apply the two-regular Finner inequality, equivalently the book's
   $`rk` repeated Cauchy--Schwarz steps, to bound each matching sum by the
   $`r`th power of the sum of squared degree-$`k` coefficients.
5. Deduce
   $$`
   \|f\|_q
   \le\frac{|\mathcal M|^{1/q}}{\sqrt{k!}}\|f\|_2.
   `
:::

:::theorem "exercise-9.38" (parent := "fabl-chapter-9") (lean := "FABL.PerfectMatchingCode, FABL.perfectMatchingCodeFintype, FABL.perfectMatchingCodeDecidableEq, FABL.decodePerfectMatchingCode, FABL.decodedPerfectMatching, FABL.IsPartitePerfectMatchingCode, FABL.PartitePerfectMatching, FABL.natCard_perfectMatchingCode, FABL.natCard_partitePerfectMatching_le_code, FABL.card_partitePerfectMatching_four_two, FABL.card_partitePerfectMatching_four_one, FABL.oddDoubleFactorial_le_factorial_sq, FABL.natCard_partitePerfectMatching_le_doubleFactorial, FABL.natCard_partitePerfectMatching_le_factorial_bound, FABL.homogeneous_uniformLpNorm_le_sqrt_two_mul, FABL.multinomial_const_le_pow, FABL.factorial_mul_le_factorial_pow_mul_pow, FABL.matchingImprovementConstant, FABL.matchingImprovementConstant_le_one, FABL.remainingPartSlice, FABL.greedyLargestPart, FABL.remainingPartSlice_card_le_greedyLargestPart, FABL.sum_card_remainingPartSlice, FABL.remaining_card_le_parts_mul_largest, FABL.greedyLargestPartSlice_nonempty, FABL.greedyPivot, FABL.greedyPivot_mem, FABL.greedyPivot_part, FABL.greedyPartnerChoices, FABL.card_greedyPartnerChoices_add_largest, FABL.card_greedyPartnerChoices_le, FABL.PartitePairingTrace, FABL.partitePairingTraceFintype, FABL.partitePairingTraceSuccEquiv, FABL.card_partitePairingTrace_le, FABL.graphPartiteMatchingPartner, FABL.graphPartiteMatchingPartner_adj, FABL.graphPartiteMatchingPartner_unique, FABL.graphPartiteMatchingPartner_involutive, FABL.graphPartiteMatchingPartner_part_ne, FABL.GraphMatchingClosedOn, FABL.graphMatchingClosedOn_univ, FABL.graphMatchingClosedOn_erase_pair, FABL.graphMatchingTrace, FABL.graphMatchingTrace_partner_eq_on_remaining, FABL.graphMatchingFullTrace, FABL.graphMatchingFullTrace_injective, FABL.card_partitePerfectMatching_le_factorial_bound_strong, FABL.card_partitePerfectMatching_le_factorial_bound_printed, FABL.matching_count_root_div_sqrt_factorial, FABL.homogeneous_uniformLpNorm_le_matchingImprovement, FABL.homogeneous_uniformLpNorm_le_sqrt_two_mul_sub_one, FABL.homogeneous_uniformLpNorm_le_doubleFactorial, FABL.isFourierHomogeneous_fourierDegree_le, FABL.homogeneous_uniformLpNorm_le_sqrt_q, FABL.factorial_bound_strong_lt_printed, FABL.matchingFactorialRatio, FABL.matchingImprovementConstant_eq_rpow_factorialRatio, FABL.matchingStirlingCore, FABL.factorialStirlingApprox_matching_ratio_eq_core, FABL.matchingFactorialRatio_isEquivalent_core, FABL.matchingCoreGrowth, FABL.matchingStirlingCore_eq_constant_mul_growth, FABL.matchingStirlingCore_isTheta_growth, FABL.matchingFactorialRatio_isTheta_growth, FABL.matchingImprovementGrowth, FABL.matchingCoreGrowth_rpow_eq_improvementGrowth, FABL.matchingImprovementConstant_isTheta") (uses := "exercise-9.37") (tags := "section-9-7, support, erratum, fidelity-corrected-ordered-matching-count")
*Exercise 9.38.* Estimate the perfect matchings of Exercise 9.37.

1. For $`q=4`, $`k=2`, prove $`|\mathcal M|=60`.
2. Prove $`|\mathcal M|\le(qk-1)!!` and deduce
   $$`
   \|f\|_q\le(\sqrt q)^k\|f\|_2.
   `
3. The PDF prints the weaker ordered-history bound
   $$`
   |\mathcal M|
   \le\left(\frac{2r-1}{r}\right)^{rk}(rk)!^2
   `
   but this does not imply the following displayed $`C_{q,k}`: every
   unordered matching was counted $`(rk)!` times.  Prove the corrected strong
   bound
   $$`
   |\mathcal M|
   \le\left(\frac{2r-1}{r}\right)^{rk}(rk)!,
   `
   retain the printed squared inequality as a weak consequence, and deduce
   $$`
   \|f\|_q
   \le C_{q,k}(\sqrt{q-1})^k\|f\|_2,
   \qquad
   C_{q,k}
   =\left(\frac{(rk)!}{(k!)^r r^{rk}}\right)^{1/q}.
   `
4. Prove $`C_{q,k}\le1`, recovering Theorem 9.21.
5. Prove
   $$`
   C_{q,k}=\Theta(1)k^{-1/4+1/(2q)}.
   `
:::

:::lemma_ "exercise-9.38-open-tail" (parent := "fabl-chapter-9") (uses := "exercise-9.38") (tags := "section-9-7, open-ended-exercise, statement-only, non-dependency")
*Exercise 9.38(f).* The book asks whether one can obtain the sharper estimate
$$`
 \frac{|\mathcal M|^{1/q}}{\sqrt{k!}}
 =\Theta_q(1)k^{-1/4}(\sqrt{q-1})^k
`
by exactly counting matchings with prescribed numbers of edges between every
pair of parts and summing over the likely range.  This open-ended challenge is
recorded for completeness and supplies no assumption to the production
library.
:::

:::theorem "ajtailinial-coalition-note-9.7" (parent := "fabl-chapter-9") (uses := "proposition-9.27") (tags := "section-9-7, external-dependency, statement-only")
The external construction of Ajtai and Linial gives coalition-resistant
monotone functions showing that Proposition 9.27 is close to sharp.  It is
recorded for comparison and is not used by production proofs.
:::

:::theorem "stronger-junta-comparisons-9.7" (parent := "fabl-chapter-9") (uses := "corollary-9.30, corollary-9.31") (tags := "section-9-7, external-dependency, statement-only")
The notes compare the chapter's junta bounds with the external stronger LTF
bound of Diakonikolas--Servedio and the incomparable DNF bound of
Gopalan--Meka--Reingold.  These results supply no assumptions here.
:::

:::lemma_ "historical-notes-9.7" (parent := "fabl-chapter-9") (tags := "section-9-7, statement-only, non-dependency")
The notes record the history of Paley, Bonami, Kiener, Schreiber, Nelson,
Segal, Gross, Beckner, and later work on real, Gaussian, and complex
hypercontractivity; the origins of small-set expansion, level-$`k`
inequalities, KKL, Friedgut's theorem, and the chapter exercises; and the
known gap in the sharp KKL constant.  These bibliographic and research-status
statements supply no assumptions to the production library.
:::
