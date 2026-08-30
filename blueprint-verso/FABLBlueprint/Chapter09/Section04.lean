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

#doc (Manual) "Two-function hypercontractivity and induction" =>

:::lemma_ "noise-operator-semigroup-9.4" (parent := "fabl-chapter-9") (lean := "FABL.noiseOperator_comp") (uses := "definition-2.46, proposition-2.47") (tags := "section-9-4, support, fidelity-exact, reused-canonical-declaration")
For all real parameters $`\rho,\sigma`, the Boolean-cube noise operators
form a multiplicative semigroup:
$$`
 T_\rho(T_\sigma f)=T_{\rho\sigma}f.
`
:::

:::lemma_ "equation-9.12" (parent := "fabl-chapter-9") (lean := "FABL.equation9_12_oneBit, FABL.equation9_12, FABL.equation9_12_signCube") (uses := "p-two-hypercontractivity-9.0") (tags := "section-9-4, support, fidelity-exact")
If $`(x,y)` is a $`\rho`-correlated pair, then
$$`
 \mathbb E[f(x)g(y)]
 \le\|f\|_{1+\rho}\|g\|_{1+\rho}.
 \tag{9.12}
`
:::

:::theorem "weak-two-function-hypercontractivity-9.4" (parent := "fabl-chapter-9") (lean := "FABL.weakTwoFunctionHypercontractivity_oneBit, FABL.weakTwoFunctionHypercontractivity, FABL.weakTwoFunctionHypercontractivity_signCube") (uses := "one-bit-p-two-9.3, equation-9.12") (tags := "section-9-4, fidelity-exact")
*Weak Two-Function Hypercontractivity Theorem.* Let
$`f,g:\{-1,1\}^n\to\mathbb R`, $`0\le r,s\le1`, and
$$`
 0\le\rho\le\sqrt{rs}.
`
Then
$$`
 \mathbb E_{(x,y)\ \rho\text{-correlated}}[f(x)g(y)]
 \le\|f\|_{1+r}\|g\|_{1+s}.
`
:::

:::theorem "two-function-induction-9.4" (parent := "fabl-chapter-9") (lean := "FABL.pmfCouplingInner, FABL.pmfProductLaw, FABL.pmfProductCoupling, FABL.twoFunctionHypercontractivity_product, FABL.iteratedPmfLpNorm, FABL.iteratedCouplingInner, FABL.twoFunctionHypercontractivity_induction, FABL.twoFunctionHypercontractivity_product_induction") (uses := "definition-8.26") (tags := "section-9-4, fidelity-exact")
*Two-Function Hypercontractivity Induction Theorem.* Suppose that on a
probability space $`(\Omega,\pi)` one has, for every $`f,g`,
$$`
 \mathbb E_{\rho\text{-correlated}}[f(x)g(y)]
 \le\|f\|_p\|g\|_q.
`
Then the same inequality holds for every pair of functions on
$`(\Omega^n,\pi^{\otimes n})`, for every $`n`.
:::

:::lemma_ "remark-9.20" (parent := "fabl-chapter-9") (lean := "FABL.pmfExpectation_productLaw, FABL.pmfLpNorm_productLaw, FABL.iteratedPmfLpNorm_eq_productLpNorm, FABL.iteratedCouplingInner_eq_productProbabilityPMF") (uses := "two-function-induction-9.4") (tags := "section-9-4, fidelity-exact")
*Remark 9.20.* The induction is heterogeneous: if the base inequality holds
on each $`(\Omega_i,\pi_i)`, it holds on
$$`
 \prod_i\Omega_i
 \quad\text{with law}\quad
 \bigotimes_i\pi_i.
`
:::

:::theorem "product-special-hypercontractivity-9.4" (parent := "fabl-chapter-9") (lean := "FABL.productProbabilityPMF_correlatedSignPair_map, FABL.iteratedCouplingInner_correlatedSign_eq_correlatedPair, FABL.correlatedPairExpectation_eq_uniformInner_noiseOperator, FABL.productLpNorm_uniformSign_eq_uniformLpNorm") (uses := "weak-two-function-hypercontractivity-9.4, two-function-induction-9.4, proposition-9.19") (tags := "section-9-4, support, fidelity-exact")
Taking $`g=f` and $`r=s=\rho` in the two-function inequality yields the
full $`n`-bit $`(p,2)` theorem.  Self-adjoint duality then yields the
$`n`-bit $`(2,q)` theorem.
:::
