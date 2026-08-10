/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter07

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Håstad’s hardness theorems" =>

:::proposition "proposition-7.36" (parent := "fabl-chapter-7") (lean := "FABL.expect_e3SatPredicate, FABL.expect_satisfiedIndicator_maxE3Sat, FABL.expect_value_maxE3Sat, FABL.seven_eighths_le_optimum_maxE3Sat") (uses := "definition-7.31, definition-7.22") (tags := "section-7-4, fidelity-exact")
*Proposition 7.36.* A uniformly random Boolean assignment satisfies each
three-literal clause with probability $`7/8`.  Hence it is a randomized
$`(7/8,\beta)`-approximation for Max-E3-Sat for every $`\beta`.
:::

:::theorem "hastad-3sat-hardness-7.4" (parent := "fabl-chapter-7") (uses := "definition-7.31, circuit-sat-7.3") (tags := "section-7-4, external-dependency, statement-only")
*Håstad's 3-Sat Hardness Theorem.* For every constant $`\delta>0`, an
$`(7/8+\delta,1)`-approximation for Max-E3-Sat is NP-hard.

This external hardness theorem supplies no assumption to the production
library.
:::

:::theorem "hastad-3lin-hardness-7.4" (parent := "fabl-chapter-7") (uses := "definition-7.31, circuit-sat-7.3") (tags := "section-7-4, external-dependency, statement-only")
*Håstad's 3-Lin Hardness Theorem.* For every constant $`\delta>0`, an
$`(1/2+\delta,1-\delta)`-approximation for Max-E3-Lin is NP-hard.

This external hardness theorem supplies no assumption to the production
library.
:::

:::lemma_ "bgs-gap-7.4" (parent := "fabl-chapter-7") (uses := "theorem-7.35") (tags := "section-7-4, external-dependency, statement-only")
Bellare, Goldreich, and Sudan established the explicit Max-E3-Sat hardness
gap $`\delta_0=.026`.  This quoted historical bound is external and supplies
no assumption to the production library.
:::

:::definition "definition-7.37" (parent := "fabl-chapter-7") (lean := "FABL.SignPredicate, FABL.SignQueryCheck, FABL.SignTester, FABL.BoundedCubeFunction, FABL.BoundedCubeFunction.ofBoolean, FABL.signPMFOfMean, FABL.pmfExpectation_signPMFOfMean, FABL.SignPredicate.randomizedValue, FABL.SignQueryCheck.randomizedValue, FABL.SignTester.acceptanceProbability, FABL.SignTester.UsesPredicates, FABL.IsDictatorVsNoNotablesTest") (uses := "definition-7.1, definition-6.11, definition-7.22") (tags := "section-7-4, fidelity-explicit-randomized-assignment")
*Definition 7.37.* Let $`\Psi` be a finite set of Boolean predicates, let
$`0<\alpha<\beta\le1`, and let
$`\lambda:[0,1]\to[0,1]` satisfy $`\lambda(\epsilon)\to0` as
$`\epsilon\to0`.  An $`(\alpha,\beta)` Dictator-vs.-No-Notables test using
$`\Psi` is a family, for every $`n>0`, of function testers such that:

1. every dictator is accepted with probability at least $`\beta`;
2. every $`f:\{-1,1\}^n\to[-1,1]` satisfying
   $$`
   \operatorname{Inf}^{(1-\epsilon)}_i[f]\le\epsilon
   \quad\text{for every }i
   `
   is accepted with probability at most
   $`\alpha+\lambda(\epsilon)`; and
3. every acceptance predicate used by the tester belongs to $`\Psi`.

For real-valued $`f`, a query answer is an independent random sign whose
mean is the queried value of $`f`; the predicate is evaluated on those
signs.  Query positions may repeat.
:::

:::lemma_ "remark-7.38" (parent := "fabl-chapter-7") (lean := "FABL.SignPredicate.randomizedValue_mem_Icc, FABL.SignQueryCheck.randomizedValue_mem_Icc, FABL.SignTester.acceptanceProbability_mem_Icc") (uses := "definition-7.37, support-exercise-7.22") (tags := "section-7-4, fidelity-exact")
*Remark 7.38.* Soundness in Definition 7.37 must hold on the full range
$`[-1,1]`, with the randomized-answer interpretation proved in Exercise
7.22.  The tester may repeat query strings; Exercise 7.31 reconciles this
with the injective-scope convention for CSP instances.
:::

:::lemma_ "remark-7.39" (parent := "fabl-chapter-7") (lean := "FABL.hastadSoundnessError, FABL.hastadSoundnessError_mem_Icc, FABL.hastadSoundnessError_tendsto_zero") (uses := "definition-7.37") (tags := "section-7-4, fidelity-exact")
*Remark 7.39.* The error term $`\lambda(\epsilon)=o_\epsilon(1)` is uniform
in the dimension $`n`.
:::

:::theorem "theorem-7.40" (parent := "fabl-chapter-7") (lean := "FABL.EncodedRegularUniqueGamesFamily.longCodeFiniteTransform_reducesGap, FABL.EncodedRegularUniqueGamesFamily.conditional_uniqueGames_hardness") (uses := "definition-7.37, support-exercise-7.27, support-exercise-7.30, support-exercise-7.31") (tags := "section-7-4, complexity-boundary, fidelity-partial-explicit-machine-and-refinement-witnesses")
*Theorem 7.40.* If an $`(\alpha,\beta)` Dictator-vs.-No-Notables test using
$`\Psi` exists, then, for every $`\delta>0`, the promise problem of
$`(\alpha+\delta,\beta-\delta)`-approximating Max-CSP$`(\Psi)` is UG-hard.

Here UG-hardness is polynomial-time promise reducibility from sufficiently
small-gap Unique-Games instances; it is not ordinary computable
reducibility.  The production theorem proves the finite completeness and
soundness implications, real-threshold budget, predicate transport, and
promise-reduction composition.  Its machine-level endpoint is deliberately
conditional on an explicit regular-UG optimum encoding, a uniform refinement
of the tester law, a target codec with the proved optimum law, a CSLib
`PolytimeMap` satisfying the canonical output equation, and an external
source-to-UG gap witness.  None of these witnesses is manufactured as an
axiom or hidden inside the correctness conclusion.
:::

:::theorem "theorem-7.41" (parent := "fabl-chapter-7") (lean := "FABL.hastadThreeSatTesterFamily, FABL.hastadThreeSat_dictatorVsNoNotables") (uses := "definition-7.37, support-exercise-7.23, support-exercise-7.29") (tags := "section-7-4, fidelity-exact")
*Theorem 7.41.* For every $`0<\delta<1/8`, there is a
$`(7/8+\delta,1)` Dictator-vs.-No-Notables test all of whose predicates are
three-literal OR predicates.
:::

:::theorem "theorem-7.42" (parent := "fabl-chapter-7") (lean := "FABL.hastadDictatorTestFamily, FABL.hastad_dictatorVsNoNotables") (uses := "definition-7.37, hastad-test-7.4, equation-7.4, equations-7.5-7.6, support-exercise-7.22") (tags := "section-7-4, fidelity-exact")
*Theorem 7.42.* For every $`0<\delta<1/2`, there is a
$`(1/2,1-\delta)` Dictator-vs.-No-Notables test whose predicates are
three-variable linear equations over $`\mathbb F_2`.
:::

:::corollary "corollary-7.43" (parent := "fabl-chapter-7") (lean := "FABL.maxE3Sat_conditional_uniqueGames_hardness") (uses := "theorem-7.40, theorem-7.41") (tags := "section-7-4, complexity-boundary, fidelity-partial-explicit-machine-and-refinement-witnesses")
*Corollary 7.43.* For every $`\delta>0`, an
$`(7/8+\delta,1-\delta)`-approximation for Max-E3-Sat is UG-hard.

The compiled endpoint specializes the proved long-code reduction and is
conditional on the same explicit gap, refinement, codec, runtime, and
numerical-budget witnesses recorded at Theorem 7.40.
:::

:::corollary "corollary-7.44" (parent := "fabl-chapter-7") (lean := "FABL.maxE3Lin_conditional_uniqueGames_hardness") (uses := "theorem-7.40, theorem-7.42") (tags := "section-7-4, complexity-boundary, fidelity-partial-explicit-machine-and-refinement-witnesses")
*Corollary 7.44.* For every $`\delta>0`, an
$`(1/2+\delta,1-\delta)`-approximation for Max-E3-Lin is UG-hard.

The compiled endpoint specializes the proved long-code reduction and is
conditional on the same explicit gap, refinement, codec, runtime, and
numerical-budget witnesses recorded at Theorem 7.40.
:::

:::lemma_ "remark-7.45" (parent := "fabl-chapter-7") (lean := "FABL.e3LinTester_accepts_oddParity_of_accepts_dictators") (uses := "theorem-7.42, support-exercise-7.7") (tags := "section-7-4, fidelity-exact")
*Remark 7.45.* The completeness $`1-\delta` in the Max-E3-Lin test of
Theorem 7.42 cannot be replaced by $`1`: no
$`(\alpha,1)` Dictator-vs.-No-Notables test using only Max-E3-Lin
predicates exists for $`\alpha<1`.
:::

:::definition "odd-blr-test-7.4" (parent := "fabl-chapter-7") (lean := "FABL.oddBLRTester, FABL.oddBLRAcceptanceProbability") (uses := "theorem-1.30") (tags := "section-7-4, fidelity-exact")
The Odd BLR Test for $`f:\mathbb F_2^n\to\mathbb F_2` independently samples
uniform $`x,y`, samples uniform $`b\in\mathbb F_2`, sets
$$`
 z=x+y+(b,\ldots,b),
`
and accepts exactly when $`f(x)+f(y)+f(z)=b`.
:::

:::proposition "proposition-7.46" (parent := "fabl-chapter-7") (lean := "FABL.oddFourierFrequencies, FABL.oddFourierFrequencies_nonempty, FABL.oddFourierMaximum, FABL.nonnegativeOddFourierMaximum, FABL.nonnegativeOddFourierMaximum_eq_max, FABL.nonnegativeOddFourierMaximum_dimension_zero, FABL.oddBLRAcceptanceProbability_eq_fourierSum, FABL.oddBLRAcceptanceProbability_le_correctedMaximum, FABL.oddBLRBookBoundCounterexample, FABL.fourierCoeff_oddBLRBookBoundCounterexample_zero, FABL.fourierCoeff_oddBLRBookBoundCounterexample_one, FABL.oddBLRBookBoundCounterexample_acceptance, FABL.oddBLRBookBoundCounterexample_printed_rhs, FABL.oddBLRBookBoundCounterexample_refutes_printed_inequality") (uses := "odd-blr-test-7.4, parseval, proposition-1.26") (tags := "section-7-4, erratum, fidelity-corrected-false-book-claim")
*Proposition 7.46.* The Odd BLR acceptance probability is
$$`
 \frac12+
 \frac12\sum_{\substack{S\subseteq[n]\\|S|\text{ odd}}}
   \widehat f(S)^3.
`

The book additionally prints the upper bound
$$`
 \frac12+
 \frac12\max_{\substack{S\subseteq[n]\\|S|\text{ odd}}}\widehat f(S),
`
but this is false without a nonnegativity guard.  For $`n=2`, take
$`f(1,1)=-1` and $`f=1` on the other three inputs.  Both odd Fourier
coefficients are $`-1/2`, so the acceptance probability is $`3/8` while
the printed upper bound is $`1/4`.

The production theorem proves the minimal valid correction
$$`
 \Pr[\text{Odd BLR accepts }f]
 \le
 \frac12+
 \frac12\max\!\left(
   0,
   \max_{\substack{S\subseteq[n]\\|S|\text{ odd}}}\widehat f(S)
 \right),
`
with the maximum over an empty odd-frequency set interpreted as $`0`.
:::

:::definition "hastad-test-7.4" (parent := "fabl-chapter-7") (lean := "FABL.e3LinPredicate, FABL.e3LinPredicate_indicator_eq, FABL.e3LinPredicate_randomizedValue, FABL.maxE3LinPredicates, FABL.HastadSeed, FABL.hastadSeedPMF, FABL.hastadTester, FABL.hastadAcceptanceProbability, FABL.hastadAcceptanceProbability_eq_expect, FABL.hastadAcceptanceProbability_dictator") (uses := "odd-blr-test-7.4, definition-2.40") (tags := "section-7-4, fidelity-exact")
For $`0<\delta<1`, the Håstad$`_\delta` Test independently samples uniform
$`x,y\in\{-1,1\}^n` and uniform $`b\in\{-1,1\}`, sets
$`z=b(x\circ y)`, samples $`z'` from the noise distribution
$`N_{1-\delta}(z)`, and accepts exactly when
$$`
 f(x)f(y)f(z')=b.
`
For $`f` valued in $`[-1,1]`, the three queried answers are independent
random signs with the corresponding means.
:::

:::lemma_ "equation-7.4" (parent := "fabl-chapter-7") (lean := "FABL.scaledPointwiseProduct, FABL.monomial_scaledPointwiseProduct, FABL.expect_hastadCore_eq_fourierSum, FABL.hastadAcceptanceProbability_eq_fourierSum") (uses := "hastad-test-7.4, proposition-1.26, proposition-2.47") (tags := "section-7-4, support, fidelity-exact")
*Equation (7.4).* For every $`f:\{-1,1\}^n\to[-1,1]`,
$$`
 \Pr[\operatorname{Håstad}_\delta\text{ accepts }f]
 =\frac12+
  \frac12\sum_{\substack{S\subseteq[n]\\|S|\text{ odd}}}
    (1-\delta)^{|S|}\widehat f(S)^3.
 \tag{7.4}
`
:::

:::lemma_ "equations-7.5-7.6" (parent := "fabl-chapter-7") (lean := "FABL.hasSmallStableInfluences_iff_equation_7_5, FABL.BoundedCubeFunction.sum_sq_fourierCoeff_le_one, FABL.hastadAcceptanceProbability_le_half_add_half_sqrt") (uses := "equation-7.4, definition-6.11, parseval") (tags := "section-7-4, support, fidelity-exact")
*Equations (7.5)--(7.6).* Suppose $`0\le\epsilon\le\delta` and
$$`
 \operatorname{Inf}^{(1-\epsilon)}_i[f]
 =\sum_{S\ni i}(1-\epsilon)^{|S|-1}\widehat f(S)^2
 \le\epsilon
 \quad\text{for every }i.
 \tag{7.5}
`
Then
$$`
 \Pr[\operatorname{Håstad}_\delta\text{ accepts }f]
 \le\frac12+\frac12\sqrt\epsilon.
 \tag{7.6}
`
Thus one may take
$$`
 \lambda(\epsilon)=
 \begin{cases}
 \tfrac12\sqrt\epsilon,&\epsilon\le\delta,\\
 \tfrac12,&\epsilon>\delta.
 \end{cases}
`
:::
