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

#doc (Manual) "Dictator testing" =>

:::definition "definition-7.1" (parent := "fabl-chapter-7") (lean := "FABL.NonadaptiveFunctionTester, FABL.NonadaptiveFunctionTester.transcript, FABL.NonadaptiveFunctionTester.accepts, FABL.NonadaptiveFunctionTester.acceptanceProbability, FABL.NonadaptiveFunctionTester.rejectionProbability") (tags := "section-7-1, fidelity-exact")
*Definition 7.1.* Let $`f:\{0,1\}^n\to\{0,1\}`.  An $`r`-query
function-testing algorithm randomly chooses at most $`r` query points
$`x^{(1)},\ldots,x^{(r)}\in\{0,1\}^n`, reads precisely the values of $`f`
at those points, and then deterministically accepts or rejects as a function
of the returned values.  The queries are nonadaptive: their joint
distribution is chosen before any value of $`f` is read.
:::

:::definition "definition-7.2" (parent := "fabl-chapter-7") (lean := "FABL.IsLocalTester, FABL.IsLocalTester.close_of_acceptanceProbability_ge, FABL.isLocalTester_of_close_of_acceptanceProbability_ge") (uses := "definition-7.1, definition-1.29") (tags := "section-7-1, fidelity-exact")
*Definition 7.2.* Let $`\mathcal C` be a property of Boolean
functions on $`\{0,1\}^n` and let $`\lambda>0`.  A tester locally tests
$`\mathcal C` with rejection rate $`\lambda` if it accepts every
$`f\in\mathcal C` with probability $`1` and, for every
$`0\le\epsilon\le1`,
$$`
 \operatorname{dist}(f,\mathcal C)>\epsilon
 \quad\Longrightarrow\quad
 \Pr[\text{tester rejects }f]>\lambda\epsilon.
`
Equivalently, acceptance probability at least $`1-\lambda\epsilon` implies
that $`f` is $`\epsilon`-close to some member of $`\mathcal C`.
:::

:::lemma_ "example-7.3" (parent := "fabl-chapter-7") (lean := "FABL.blrFunctionTester, FABL.blrFunctionTester_acceptanceProbability, FABL.blrFunctionTester_complete, FABL.blrFunctionTester_isLocalTester") (uses := "definition-7.2, theorem-1.30") (tags := "section-7-1, fidelity-exact")
*Example 7.3.* The BLR Test is a $`3`-query local tester with rejection
rate $`1` for the property of linear functions
$`f:\mathbb F_2^n\to\mathbb F_2`.
:::

:::lemma_ "remark-7.4" (parent := "fabl-chapter-7") (uses := "definition-7.2") (tags := "section-7-1, statement-only, non-dependency")
*Remark 7.4.* In applications one has a family $`(\mathcal C_n)_n` and a
tester for each input length.  The rejection rate is required to be a
positive constant independent of $`n`.  This chapter uses nonadaptive
testers and rejection probabilities linear in the distance parameter.
:::

:::definition "dictator-property-7.1" (parent := "fabl-chapter-7") (lean := "FABL.IsDictator") (uses := "definition-2.1") (tags := "section-7-1, fidelity-exact")
The dictator property on $`n` bits is
$$`
 \mathcal D_n=
 \{f:\{0,1\}^n\to\{0,1\}:\exists i\in[n],\ f(x)=x_i\}.
`
It contains the positive dictators only, not their negations.
:::

:::definition "and-test-7.1" (parent := "fabl-chapter-7") (lean := "FABL.andFunctionTester, FABL.andFunctionTester_acceptanceProbability") (uses := "definition-7.1, dictator-property-7.1") (tags := "section-7-1, support, fidelity-exact")
The AND Test independently samples uniform $`x,y\in\{0,1\}^n`, defines
$`z_i=x_i\wedge y_i`, and accepts exactly when
$$`
 f(z)=f(x)\wedge f(y).
`
Among parity functions, the functions accepted with probability $`1` are
precisely the dictators and the constant-zero function.
:::

:::definition "nae-test-7.1" (parent := "fabl-chapter-7") (lean := "FABL.naeFunctionTester, FABL.naeFunctionTester_acceptanceProbability, FABL.naeFunctionTester_complete_signedDictator") (uses := "definition-7.1, support-exercise-1.1i") (tags := "section-7-1, fidelity-exact")
The NAE Test for $`f:\{-1,1\}^n\to\{-1,1\}` independently samples, for
each coordinate $`i`, a uniform triple
$`(x_i,y_i,z_i)` among the six sign triples satisfying
$`\operatorname{NAE}_3`, queries $`f(x),f(y),f(z)`, and accepts exactly
when
$$`
 \operatorname{NAE}_3(f(x),f(y),f(z))=1.
`
:::

:::theorem "theorem-7.5" (parent := "fabl-chapter-7") (lean := "FABL.naeTest_levelOneWeight_ge, FABL.naeTest_close_to_signedDictator") (uses := "nae-test-7.1, corollary-2.60, fkn-theorem") (tags := "section-7-1, fidelity-exact")
*Theorem 7.5.* If the NAE Test accepts a Boolean-valued $`f` with
probability $`1-\epsilon`, then
$$`
 \mathbf W^1[f]\ge1-\frac92\epsilon.
`
Consequently the FKN Theorem implies that $`f` has relative Hamming
distance $`O(\epsilon)` from a signed dictator $`\pm\chi_i`.
:::

:::theorem "theorem-7.6" (parent := "fabl-chapter-7") (lean := "FABL.fourierWeightAtLevel_one_add_coeff_sq_le_one_of_card_ne_one, FABL.exists_dictator_close_of_signBlr_and_nae_acceptance_ge, FABL.blrAndNae_isLocalTester") (uses := "theorem-1.30, theorem-7.5, dictator-property-7.1") (tags := "section-7-1, fidelity-exact")
*Theorem 7.6.* Simultaneously running the BLR Test and the NAE Test gives a
$`6`-query local tester for the dictator property with rejection rate
$`0.1`.

Indeed acceptance at least $`1-0.1\epsilon` forces
$`\mathbf W^1[f]\ge1-.45\epsilon` and a Fourier coefficient
$`\widehat f(S^*)\ge1-.2\epsilon`.  Parseval forces $`|S^*|=1`, and the
corresponding dictator is within distance $`\epsilon` of $`f`.
:::

:::definition "blr-nae-test-7.1" (parent := "fabl-chapter-7") (lean := "FABL.blrNaeFunctionTester") (uses := "theorem-1.30, nae-test-7.1") (tags := "section-7-1, fidelity-exact")
The BLR+NAE Test runs the BLR Test with probability $`1/2` and the NAE Test
with probability $`1/2`.
:::

:::theorem "theorem-7.7" (parent := "fabl-chapter-7") (lean := "FABL.blrNae_isLocalTester") (uses := "theorem-7.6, blr-nae-test-7.1") (tags := "section-7-1, fidelity-exact")
*Theorem 7.7.* The BLR+NAE Test is a $`3`-query local tester for the dictator
property with rejection rate $`0.05`.
:::

:::lemma_ "remark-7.8" (parent := "fabl-chapter-7") (lean := "FABL.uniformMixtureFunctionTester, FABL.uniformMixtureFunctionTester_acceptanceProbability, FABL.component_acceptanceProbability_ge_of_uniformMixture_ge") (uses := "definition-7.2") (tags := "section-7-1, support, fidelity-exact")
*Remark 7.8.* Suppose $`t>0` testers use respectively
$`r_1,\ldots,r_t` queries.  The tester that chooses one of them uniformly
uses at most $`\max_i r_i` queries.  If the mixture accepts with probability
at least $`1-(\lambda/t)\epsilon`, then every constituent accepts with
probability at least $`1-\lambda\epsilon`.
:::

:::theorem "theorem-7.9" (parent := "fabl-chapter-7") (lean := "FABL.IsDictatorIn, FABL.subsetIndicatorSign, FABL.subsetLocalCorrectionFunctionTester, FABL.subsetLocalCorrectionFunctionTester_dictator, FABL.subsetLocalCorrection_correctProbability_ge, FABL.subsetLocalCorrectionFunctionTester_acceptanceProbability, FABL.dictatorSubclassFunctionTester, FABL.dictatorSubclass_isLocalTester") (uses := "theorem-7.7, proposition-1.31, remark-7.8") (tags := "section-7-1, fidelity-exact")
*Theorem 7.9.* For $`S\subseteq[n]`, let
$$`
 \mathcal S=\{\chi_i:\{0,1\}^n\to\{0,1\}:i\in S\}.
`
For every $`S`, $`\mathcal S` has a $`3`-query local tester with
rejection rate $`0.01`.  It mixes the BLR+NAE Test with the BLR local
correction procedure evaluated at the indicator string $`1_S`, accepting
the second branch exactly when the corrected value is $`1`.
:::
