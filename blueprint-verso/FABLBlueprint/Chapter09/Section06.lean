/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter04.KKL
import FABL.Chapter09

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "The Kahn--Kalai--Linial Theorem" =>

:::definition "definition-9.26" (parent := "fabl-chapter-9") (uses := "kkl-theorem") (tags := "section-9-6, reused-earlier-canonical-declaration")
*Definition 9.26.* The maximum influence of a Boolean function is
$$`
 \operatorname{MaxInf}[f]
 =\max_{i\in[n]}\operatorname{Inf}_i[f].
`
:::

:::theorem "kkl-theorem-9.6" (parent := "fabl-chapter-9") (uses := "definition-9.26, kkl-edge-isoperimetric-9.6, kkl-theorem") (tags := "section-9-6, reused-earlier-canonical-declaration")
*Kahn--Kalai--Linial Theorem.* For every Boolean function,
$$`
 \operatorname{MaxInf}[f]
 \ge
 \operatorname{Var}[f]\cdot
 \Omega\left(\frac{\log n}{n}\right).
`
The canonical declaration is owned by Chapter 4, where the theorem is first
formally stated.
:::

:::theorem "proposition-9.27" (parent := "fabl-chapter-9") (lean := "FABL.briberySets, FABL.briberySets_succ, FABL.card_briberySets_le, FABL.briberyIncrement_nonneg, FABL.mean_briberySets_ge_initial_add_card_mul, FABL.card_briberySets_eq_of_mean_lt_target, FABL.mean_bribeFunction_univ_one, FABL.mean_briberySets_final_ge_target, FABL.proposition9_27_positive, FABL.dualBooleanFunction, FABL.briberyNegateSignCubeEquiv, FABL.monotone_dualBooleanFunction, FABL.mean_dualBooleanFunction, FABL.mean_bribeFunction_dual_one, FABL.proposition9_27_negative, FABL.proposition9_27") (uses := "kkl-theorem-9.6") (tags := "section-9-6, fidelity-exact-with-explicit-constant")
*Proposition 9.27.* If $`f` is monotone and $`\mathbb E[f]\ge-.99`, there
is $`J\subseteq[n]` with
$$`
 |J|\le O(n/\log n)
`
such that fixing all coordinates in $`J` to $`1` gives
$`\mathbb E[f_{J\gets1}]\ge.99`.  Symmetrically, if
$`\mathbb E[f]\le.99`, a set of the same size can be fixed to $`-1` to
make the expectation at most $`-.99`.
:::

:::lemma_ "equation-9.14" (parent := "fabl-chapter-9") (lean := "FABL.bribeInput, FABL.bribeFunction, FABL.bribeInput_insert, FABL.bribeFunction_insert, FABL.monotone_bribeFunction, FABL.booleanInfluence_bribeFunction_eq_zero_of_mem, FABL.mean_toReal_mem_Icc, FABL.mean_coordinateExpectation, FABL.mean_fixCoordinate_one, FABL.mean_bribeFunction_insert_one, FABL.briberyIncrement, FABL.variance_ge_of_mean_mem_bribery_window, FABL.exists_fresh_bribery_step, FABL.maximumInfluenceCoordinate, FABL.booleanInfluence_maximumInfluenceCoordinate, FABL.maximumInfluenceCoordinate_bribery_step") (uses := "kkl-theorem-9.6") (tags := "section-9-6, support, fidelity-exact")
The iterative bribery proof of Proposition 9.27 increases the conditional
expectation by a fixed amount at each step using a coordinate whose influence
is supplied by KKL, and stops before $`O(n/\log n)` steps at target
$`.99`.  The symmetric argument applies to $`-f`.
:::

:::theorem "kkl-edge-isoperimetric-9.6" (parent := "fabl-chapter-9") (uses := "corollary-9.12, equation-9.15, kkl-theorem") (tags := "section-9-6, reused-earlier-canonical-declaration")
*KKL Edge-Isoperimetric Theorem.* For a nonconstant Boolean function put
$$`
 \widetilde I[f]
 =\frac{\mathbf I[f]}{\operatorname{Var}[f]}\ge1.
`
Then
$$`
 \operatorname{MaxInf}[f]
 \ge\frac9{\widetilde I[f]^2}\,9^{-\widetilde I[f]}.
`
This is an unnumbered named theorem in the book; it is not Theorem 9.24.
:::

:::lemma_ "equation-9.15" (parent := "fabl-chapter-9") (lean := "FABL.three_mul_variance_mul_rpow_le_totalStableInfluence_one_third") (uses := "definition-9.26") (tags := "section-9-6, support, fidelity-exact")
In the unbiased case the spectral Jensen step is
$$`
 3\operatorname{Stab}_{1/3}[f]
 =3\mathbb E[3^{-|S|}]
 \ge3\cdot3^{-\mathbb E|S|}
 =3\cdot3^{-\mathbf I[f]}.
 \tag{9.15}
`
For general variance, normalize the nonconstant Fourier mass.
:::

:::theorem "theorem-9.28" (parent := "fabl-chapter-9") (lean := "FABL.theorem9_28Threshold, FABL.theorem9_28Family, FABL.theorem9_28SmallFamily, FABL.card_theorem9_28_influentialCoordinates_le, FABL.theorem9_28_spectrum_concentrated, FABL.theorem9_28_small_spectrum_concentrated, FABL.coordinateJuntaApproximation, FABL.coordinateJuntaApproximation_isKJunta, FABL.two_mul_relativeHammingDist_coordinateJuntaApproximation_le, FABL.theorem9_28_close_to_coordinateJunta, FABL.theorem9_28_exists_close_junta") (uses := "corollary-9.12") (tags := "section-9-6, fidelity-exact-with-constant-case-totalized-separately")
*Theorem 9.28.* Let $`0<\epsilon\le1`, $`k\ge0`, and
$$`
 \tau=\frac{\epsilon^2}{\mathbf I[f]^2}9^{-k},
 \qquad
 J=\{j:\operatorname{Inf}_j[f]\ge\tau\}.
`
Then
$$`
 |J|\le\frac{\mathbf I[f]^3}{\epsilon^2}9^k,
`
and the Fourier spectrum of $`f` is $`\epsilon`-concentrated on
$$`
 \mathcal F=\{S:S\subseteq J\}\cup\{S:|S|>k\}.
`
If it is also $`\epsilon`-concentrated up to degree $`k`, then it is
$`2\epsilon`-concentrated on
$$`
 \mathcal F'=\{S:S\subseteq J,\ |S|\le k\},
`
and $`f` is $`\epsilon`-close to a Boolean $`|J|`-junta.
:::

:::lemma_ "remark-9.29" (parent := "fabl-chapter-9") (lean := "FABL.improvedFriedgutRho, FABL.improvedFriedgutConstant, FABL.improvedFriedgutGeneralConstant, FABL.improvedFriedgutThreshold, FABL.improvedFriedgutFamily, FABL.improvedFriedgut_spectrum_concentrated, FABL.improvedFriedgutJuntaSizeTerm, FABL.improvedFriedgutGeneralJuntaSizeTerm, FABL.card_improvedFriedgutCoordinates_le_general, FABL.card_improvedFriedgutCoordinates_le") (uses := "theorem-9.28, corollary-9.25") (tags := "section-9-6, fidelity-exact-with-eta-range-explicit")
*Remark 9.29.* Replacing Corollary 9.12 by Corollary 9.25 improves the
bound in Theorem 9.28 to
$$`
 |J|
 \le
 \frac{\mathbf I[f]^{2+\eta}}{\epsilon^{1+\eta}}
 C(\eta)^k,
 \qquad
 C(\eta)=(2/\eta+1)^2.
`
The displayed square constant is proved for $`0<\eta\le1`, which is the
range used below.  For arbitrary $`\eta>0` the same argument gives the
fully explicit constant
$`(2/\eta+1)^{1+\eta}`.
:::

:::theorem "friedgut-junta-theorem-9.6" (parent := "fabl-chapter-9") (lean := "FABL.friedgutDegree, FABL.friedgutCoordinates, FABL.friedgutJuntaSizeBound, FABL.card_friedgutCoordinates_le, FABL.friedgut_spectrum_concentrated, FABL.friedgut_coordinateJunta_close, FABL.friedgut_junta") (uses := "theorem-9.28") (tags := "section-9-6, fidelity-exact-with-explicit-bound")
*Friedgut's Junta Theorem.* For every Boolean $`f` and
$`0<\epsilon\le1`, the function is $`\epsilon`-close to a junta on
$$`
 \exp(O(\mathbf I[f]/\epsilon))
`
coordinates.  More precisely, for some set $`J` of this size the spectrum
is $`2\epsilon`-concentrated on
$$`
 \{S\subseteq J:|S|\le\mathbf I[f]/\epsilon\}.
`
:::

:::theorem "corollary-9.30" (parent := "fabl-chapter-9") (lean := "FABL.dnfFriedgutDegree, FABL.dnfFriedgutJuntaSizeBound, FABL.dnf_spectrum_concentrated_up_to_dnfFriedgutDegree, FABL.exists_close_junta_of_hasDNFWidthLE") (uses := "friedgut-junta-theorem-9.6, theorem-4.22") (tags := "section-9-6, fidelity-exact-with-explicit-bound")
*Corollary 9.30.* Every width-$`w` DNF is $`\epsilon`-close to a
$`(1/\epsilon)^{O(w)}`-junta.
:::

:::theorem "corollary-9.31" (parent := "fabl-chapter-9") (lean := "FABL.ltfImprovedFriedgutDegree, FABL.ltf_spectrum_concentrated_up_to_improvedFriedgutDegree, FABL.ltfImprovedFriedgutJuntaSizeBound, FABL.ltf_improvedFriedgut_junta, FABL.corollary9_31_ltf_close_to_junta") (uses := "remark-9.29, peres-theorem") (tags := "section-9-6, fidelity-exact-with-explicit-bound")
*Corollary 9.31.* If $`f` is a linear threshold function and
$`0<\epsilon,\eta\le1/2`, then $`f` is $`\epsilon`-close to a junta on
$$`
 \mathbf I[f]^{2+\eta}(1/\eta)^{O(1/\epsilon^2)}
`
coordinates.
:::

:::theorem "corollary-9.32" (parent := "fabl-chapter-9") (lean := "FABL.friedgutDegree_one_eighth, FABL.card_friedgutCoordinates_one_eighth_le, FABL.lowDegreeSubsets, FABL.card_lowDegreeSubsets_eq_sum_choose, FABL.card_lowDegreeSubsets_le, FABL.corollary9_32Family, FABL.one_fourth_le_sum_corollary9_32Family, FABL.exists_large_lowDegree_fourierCoeff") (uses := "theorem-9.28") (tags := "section-9-6, fidelity-exact-with-explicit-bound")
*Corollary 9.32.* If $`\operatorname{Var}[f]\ge1/2`, then some
$`S\subseteq[n]` satisfies
$$`
 0<|S|\le O(\mathbf I[f]),
 \qquad
 \widehat f(S)^2\ge\exp(-O(\mathbf I[f]^2)).
`
:::

:::lemma_ "remark-9.33" (parent := "fabl-chapter-9") (lean := "FABL.one_half_le_fourierCoeff_empty_sq_of_variance_le") (uses := "proposition-1.13") (tags := "section-9-6, fidelity-exact")
*Remark 9.33.* If $`\operatorname{Var}[f]<1/2`, then the constant Fourier
coefficient is already large:
$$`
 \widehat f(\varnothing)^2\ge1/2.
`
:::

:::theorem "large-fourier-coefficient-open-question-9.6" (parent := "fabl-chapter-9") (uses := "corollary-9.32") (tags := "section-9-6, open-question, statement-only")
It is open whether Corollary 9.32 can always be strengthened to
$$`
 \widehat f(S)^2\ge\exp(-O(\mathbf I[f])).
`
This question supplies no assumption to the production library.
:::
