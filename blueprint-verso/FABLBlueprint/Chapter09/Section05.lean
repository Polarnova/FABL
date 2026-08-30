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

#doc (Manual) "Applications of hypercontractivity" =>

:::theorem "theorem-9.21" (parent := "fabl-chapter-9") (lean := "FABL.noiseOperator_one, FABL.uniformLpNorm_two_noiseOperator_le_pow_of_degree, FABL.lowDegree_uniformLpNorm_le") (uses := "two-q-hypercontractivity-9.0") (tags := "section-9-5, fidelity-exact")
*Theorem 9.21.* If $`f:\{-1,1\}^n\to\mathbb R` has degree at most $`k`
and $`q\ge2`, then
$$`
 \|f\|_q\le(\sqrt{q-1})^k\|f\|_2.
`
:::

:::theorem "theorem-9.22" (parent := "fabl-chapter-9") (lean := "FABL.lowDegree_two_le_expFactor_mul, FABL.lowDegree_two_le_exp_pow_mul_one") (uses := "p-two-hypercontractivity-9.0") (tags := "section-9-5, fidelity-exact")
*Theorem 9.22.* If $`\deg(f)\le k`, then
$$`
 \|f\|_2\le e^k\|f\|_1.
`
More generally, for $`1\le p\le2`,
$$`
 \|f\|_2
 \le\left(e^{2/p-1}\right)^k\|f\|_p.
`
:::

:::theorem "khintchine-inequality-9.5" (parent := "fabl-chapter-9") (lean := "FABL.fourierDegree_linearForm_le_one, FABL.khintchine_of_le_two, FABL.khintchine_of_two_le, FABL.khintchineInequality") (uses := "theorem-9.21, theorem-9.22") (tags := "section-9-5, fidelity-exact-with-explicit-constants")
*Khintchine's Inequality.* For
$`L(x)=\sum_i a_ix_i` and every $`p\in[1,\infty)`, there are constants
$`0<c_p<C_p<\infty`, depending only on $`p`, such that
$$`
 c_p\|L\|_2\le\|L\|_p\le C_p\|L\|_2.
`
:::

:::theorem "theorem-9.23" (parent := "fabl-chapter-9") (lean := "FABL.lowDegree_tail_bound_parameter, FABL.lowDegree_tail_bound") (uses := "theorem-9.21, proposition-9.3") (tags := "section-9-5, erratum, fidelity-corrected-zero-function")
*Theorem 9.23.* If $`\deg(f)\le k`, $`\|f\|_2>0`, and
$`t\ge(2e)^{k/2}`, then
$$`
 \Pr[|f(x)|\ge t\|f\|_2]
 \le\exp\left(-\frac{k}{2e}t^{2/k}\right).
`
The positive-norm condition is necessary for the printed non-strict event:
for the zero function, $`|f|\ge t\|f\|_2` is the whole cube while the
displayed upper bound is strictly below one.
:::

:::theorem "theorem-9.24" (parent := "fabl-chapter-9") (lean := "FABL.lowDegree_aboveMean_probability") (uses := "theorem-9.22, proposition-9.4") (tags := "section-9-5, fidelity-exact")
*Theorem 9.24.* If $`f` is nonconstant and $`\deg(f)\le k`, then
$$`
 \Pr[f(x)>\mathbb E f]
 \ge\frac14e^{-2k}.
`
:::

:::theorem "small-set-expansion-9.5" (parent := "fabl-chapter-9") (lean := "FABL.uniformLpNorm_zeroOne, FABL.noiseStability_le_uniformLpNorm_oneAdd_sq, FABL.smallSetExpansion, FABL.smallSetExpansion_event, FABL.smallSetExpansion_conditional") (uses := "p-two-hypercontractivity-9.0") (tags := "section-9-5, fidelity-exact")
*Small-Set Expansion Theorem.* If $`A\subseteq\{-1,1\}^n` has volume
$`\alpha`, then for $`0\le\rho\le1`,
$$`
 \operatorname{Stab}_\rho[1_A]
 \le\alpha^{2/(1+\rho)}.
`
For $`\alpha>0`, equivalently,
$$`
 \Pr_{x\sim A,\,y\sim N_\rho(x)}[y\in A]
 \le\alpha^{(1-\rho)/(1+\rho)}.
`
:::

:::theorem "corollary-9.25" (parent := "fabl-chapter-9") (lean := "FABL.stableInfluence_le_booleanInfluence_rpow") (uses := "small-set-expansion-9.5") (tags := "section-9-5, fidelity-exact")
*Corollary 9.25.* For every Boolean-valued $`f`, coordinate $`i`, and
$`0\le\rho\le1`,
$$`
 \operatorname{Inf}_i^{(\rho)}[f]
 \le\operatorname{Inf}_i[f]^{2/(1+\rho)}.
`
:::

:::theorem "level-k-inequalities-9.5" (parent := "fabl-chapter-9") (lean := "FABL.rho_pow_mul_fourierWeightAtMost_le_noiseStability, FABL.fourierWeightAtMost_le_invPow_mul_rpow, FABL.levelKInequality, FABL.levelOneInequality_sharp") (uses := "small-set-expansion-9.5") (tags := "section-9-5, fidelity-exact")
*Level-$`k` Inequalities.* Let
$`f:\{-1,1\}^n\to\{0,1\}` have mean $`\alpha`, and let
$`k\in\mathbb N^+` satisfy $`k\le2\ln(1/\alpha)`.  Then
$$`
 W^{\le k}[f]
 \le
 \left(\frac{2e}{k}\ln\frac1\alpha\right)^k\alpha^2.
`
At level one the sharp form is
$$`
 W^1[f]\le2\alpha^2\ln(1/\alpha).
`
:::
