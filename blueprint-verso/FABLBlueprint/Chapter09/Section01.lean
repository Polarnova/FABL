/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter02.FKN
import FABL.Chapter09

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Low-degree polynomials are reasonable" =>

:::theorem "hypercontractivity-theorem-9.0" (parent := "fabl-chapter-9") (tags := "section-9-1, later-proof-chapter-10, statement-only")
*The Hypercontractivity Theorem.* Let
$`f:\{-1,1\}^n\to\mathbb R` and $`1\le p\le q\le\infty`.  If
$$`
 0\le\rho\le\sqrt{\frac{p-1}{q-1}},
`
then
$$`
 \|T_\rho f\|_q\le\|f\|_p.
`
The book defers the proof to Chapter 10; this node supplies no assumption.
:::

:::theorem "bonami-lemma-9.1" (parent := "fabl-chapter-9") (lean := "FABL.bonamiLemma_fourthMoment") (uses := "definition-9.1, equation-9.1, equation-9.2") (tags := "section-9-1, fidelity-exact-fourth-moment")
*Bonami Lemma.* If $`f:\{-1,1\}^n\to\mathbb R` has degree at most $`k`,
then
$$`
 \|f\|_4\le(\sqrt3)^k\|f\|_2,
 \qquad
 \mathbb E[f^4]\le9^k\mathbb E[f^2]^2.
`
:::

:::theorem "two-q-hypercontractivity-9.0" (parent := "fabl-chapter-9") (lean := "FABL.twoQHypercontractivity_of_two_lt, FABL.twoQHypercontractivity") (uses := "one-bit-two-q-9.3, two-function-induction-9.4") (tags := "section-9-1, fidelity-exact")
*$(2,q)$-Hypercontractivity Theorem.* For $`2\le q\le\infty`,
$$`
 \left\|T_{1/\sqrt{q-1}}f\right\|_q\le\|f\|_2.
`
Consequently, if $`\deg(f)\le k`, then
$$`
 \|f\|_q\le(\sqrt{q-1})^k\|f\|_2.
`
:::

:::theorem "p-two-hypercontractivity-9.0" (parent := "fabl-chapter-9") (lean := "FABL.pTwoHypercontractivity, FABL.noiseStability_pSubOne_le_uniformLpNorm_sq") (uses := "one-bit-p-two-9.3, two-function-induction-9.4") (tags := "section-9-1, fidelity-exact")
*$(p,2)$-Hypercontractivity Theorem.* For $`1\le p\le2`,
$$`
 \|T_{\sqrt{p-1}}f\|_2\le\|f\|_p.
`
Equivalently, for $`0\le\rho\le1`,
$$`
 \operatorname{Stab}_\rho[f]\le\|f\|_{1+\rho}^2.
`
:::

:::definition "definition-9.1" (parent := "fabl-chapter-9") (lean := "FABL.IsReasonable, FABL.isReasonable_const_mul_iff") (tags := "section-9-1, fidelity-exact")
*Definition 9.1.* For $`B\ge1`, a real random variable $`X` is
$`B`-reasonable when
$$`
 \mathbb E[X^4]\le B\mathbb E[X^2]^2.
`
Equivalently,
$`\|X\|_4\le B^{1/4}\|X\|_2`.
:::

:::lemma_ "example-9.2" (parent := "fabl-chapter-9") (lean := "FABL.uniformSign_isReasonable, FABL.sparseBernoulli_isReasonable, FABL.sparseBernoulli_not_reasonable_of_lt, FABL.IsReasonableMeasure, FABL.standardGaussian_secondMoment, FABL.standardGaussian_fourthMoment, FABL.standardGaussian_isThreeReasonable, FABL.uniformIntervalMoment, FABL.uniformIntervalMeasure, FABL.integral_pow_uniformIntervalMeasure, FABL.uniformIntervalMoment_two, FABL.uniformIntervalMoment_four, FABL.uniformInterval_isNineFifthsReasonable, FABL.uniformIntervalMeasure_isNineFifthsReasonable") (uses := "definition-9.1") (tags := "section-9-1, fidelity-exact-with-continuous-measure-bridge")
*Example 9.2.* A uniform sign is $`1`-reasonable, a standard Gaussian is
$`3`-reasonable, and the uniform law on $`[-1,1]` is
$`9/5`-reasonable.  If $`Y=1` with probability $`2^{-n}` and $`Y=0`
otherwise, then $`Y` is not $`B`-reasonable unless $`B\ge2^n`.
:::

:::theorem "proposition-9.3" (parent := "fabl-chapter-9") (lean := "FABL.reasonable_tail_le") (uses := "definition-9.1") (tags := "section-9-1, fidelity-exact")
*Proposition 9.3.* If $`X\not\equiv0` is $`B`-reasonable, then for every
$`t>0`,
$$`
 \Pr[|X|\ge t\|X\|_2]\le\frac{B}{t^4}.
`
:::

:::theorem "proposition-9.4" (parent := "fabl-chapter-9") (lean := "FABL.pmfPaleyZygmund, FABL.reasonable_anticoncentration") (uses := "definition-9.1") (tags := "section-9-1, fidelity-exact")
*Proposition 9.4.* If $`X\not\equiv0` is $`B`-reasonable, then for every
$`t\in[0,1]`,
$$`
 \Pr[|X|>t\|X\|_2]
 \ge\frac{(1-t^2)^2}{B}.
`
:::

:::theorem "proposition-9.5" (parent := "fabl-chapter-9") (lean := "FABL.pmfPositiveSupport, FABL.minimumPositiveAtom, FABL.minimumPositiveAtom_pos, FABL.reasonable_of_minimumPositiveAtom") (uses := "definition-9.1") (tags := "section-9-1, fidelity-exact-finite-support")
*Proposition 9.5.* Let $`X` be a discrete random variable with finite range
and probability mass function $`\pi`.  If
$$`
 \lambda=\min_{x\in\operatorname{range}(X)}\Pr[X=x],
`
then $`X` is $`1/\lambda`-reasonable.
:::

:::lemma_ "equation-9.1" (parent := "fabl-chapter-9") (lean := "FABL.equation9_1_expect_fourth") (uses := "proposition-2.24") (tags := "section-9-1, support, fidelity-exact")
For the decomposition $`f=x_nd+e`, where $`d=D_nf` and $`e=E_nf` do not
depend on $`x_n`, independence and the sign moments give
$$`
 \mathbb E[f^4]
 =\mathbb E[d^4]+6\mathbb E[d^2e^2]+\mathbb E[e^4].
 \tag{9.1}
`
:::

:::lemma_ "equation-9.2" (parent := "fabl-chapter-9") (lean := "FABL.equation9_2_expect_sq") (uses := "proposition-2.24") (tags := "section-9-1, support, fidelity-exact")
In the same decomposition,
$$`
 \mathbb E[f^2]=\mathbb E[d^2]+\mathbb E[e^2].
 \tag{9.2}
`
:::

:::theorem "corollary-9.6" (parent := "fabl-chapter-9") (lean := "FABL.multilinearEvenCoefficients, FABL.multilinearOddCoefficients, FABL.productMultilinearPolynomial, FABL.MultilinearDegreeAtMost, FABL.productMultilinearRandomVariable, FABL.reasonableProductPolynomial_isReasonable") (uses := "bonami-lemma-9.1") (tags := "section-9-1, fidelity-exact-finite-pmf")
*Corollary 9.6.* Let $`X_1,ldots,X_n` be independent random variables
satisfying
$$`
 \mathbb E[X_i]=\mathbb E[X_i^3]=0
`
and suppose every $`X_i` is $`B`-reasonable.  If $`F` is a multilinear
polynomial of degree at most $`k`, then
$`F(X_1,ldots,X_n)` is $`\max(B,9)^k`-reasonable.
:::

:::theorem "theorem-9.7" (parent := "fabl-chapter-9") (lean := "FABL.lowDegree_anticoncentration") (uses := "bonami-lemma-9.1, proposition-9.4") (tags := "section-9-1, fidelity-exact-equivalent-natural-exponent")
*Theorem 9.7.* Let $`f:\{-1,1\}^n\to\mathbb R` be nonconstant of degree
at most $`k`, write $`\mu=\mathbb E[f]`, and let
$`\sigma^2=\operatorname{Var}[f]`.  Then
$$`
 \Pr\left[|f(x)-\mu|>\frac12\sigma\right]
 \ge\frac1{16}\,9^{-k}.
`
:::

:::theorem "fkn-proof-9.1" (parent := "fabl-chapter-9") (lean := "FABL.expect_centeredSingletonSquare_sq_le, FABL.fkn_small") (uses := "theorem-9.7, exercise-9.5, fkn-theorem") (tags := "section-9-1, fidelity-exact, proof-of-earlier-canonical-declaration")
*FKN Theorem, proof in Section 9.1.* If
$`f:\{-1,1\}^n\to\{-1,1\}` satisfies
$`W^1[f]=1-\delta`, then $`f` is $`O(\delta)`-close to
$`\pm\chi_i` for some coordinate $`i`.  This proof reuses the canonical
Chapter 2 declaration rather than creating a second public theorem.
:::
