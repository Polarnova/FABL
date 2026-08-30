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

#doc (Manual) "Single-bit hypercontractivity" =>

:::definition "definition-9.13" (parent := "fabl-chapter-9") (lean := "FABL.uniformLInfinityNorm, FABL.uniformLpNormENNReal, FABL.uniformLpNormENNReal_coe, FABL.IsHypercontractiveRandomVariable") (uses := "definition-9.1") (tags := "section-9-3, fidelity-exact")
*Definition 9.13.* Let $`1\le p\le q\le\infty` and $`0\le\rho<1`.
A real random variable $`X` with finite $`q`-norm is
$`(p,q,\rho)`-hypercontractive when, for all $`a,b\in\mathbb R`,
$$`
 \|a+\rho bX\|_q\le\|a+bX\|_p.
`
:::

:::lemma_ "remark-9.14" (parent := "fabl-chapter-9") (lean := "FABL.uniformLpNorm_const_mul, FABL.uniformLInfinityNorm_const_mul, FABL.uniformLpNormENNReal_const_mul, FABL.IsHypercontractiveRandomVariable.of_normalized") (uses := "definition-9.13, exercise-9.11") (tags := "section-9-3, fidelity-exact")
*Remark 9.14.* By homogeneity it is enough to check the defining inequality
with $`a=1` or with $`b=1`.  If it holds at $`\rho`, it also holds at every
$`0\le\rho'\le\rho`.
:::

:::theorem "proposition-9.15" (parent := "fabl-chapter-9") (uses := "definition-9.13") (tags := "section-9-3, later-proof-exercise-10.2, statement-only")
*Proposition 9.15.* If independent random variables $`X` and $`Y` are both
$`(p,q,\rho)`-hypercontractive, then $`X+Y` is
$`(p,q,\rho)`-hypercontractive.  The book defers the proof to
Exercise 10.2; this node supplies no assumption.
:::

:::theorem "proposition-9.16" (parent := "fabl-chapter-9") (lean := "FABL.oneBit_twoSix, FABL.oneBit_twoSix_necessary_sq, FABL.oneBit_twoSix_iff, FABL.uniformSign_twoSixHypercontractive") (uses := "definition-9.13") (tags := "section-9-3, fidelity-exact")
*Proposition 9.16.* For a uniform sign $`x`,
$$`
 \|a+\rho bx\|_6\le\|a+bx\|_2
 \quad\text{for all }a,b\in\mathbb R
`
if and only if
$$`
 \rho\le\frac1{\sqrt5}.
`
:::

:::theorem "one-bit-two-q-9.3" (parent := "fabl-chapter-9") (lean := "FABL.oneBit_twoQ, FABL.oneBit_twoQ_sharp, FABL.oneBit_twoTop, FABL.uniformSign_twoQHypercontractive, FABL.uniformSign_twoTopHypercontractive") (uses := "definition-9.13, proposition-9.16") (tags := "section-9-3, fidelity-exact")
*Theorem 9.17.* Let $`x` be a uniform sign and let
$`q\in(2,\infty]`.  If
$$`
 0\le\rho\le\frac1{\sqrt{q-1}},
`
then for all $`a,b\in\mathbb R`,
$$`
 \|a+\rho bx\|_q\le\|a+bx\|_2.
`
:::

:::theorem "one-bit-p-two-9.3" (parent := "fabl-chapter-9") (lean := "FABL.normalized_pTwo_affine, FABL.affine_pTwo_hanner, FABL.oneBit_pTwo, FABL.oneBit_pTwo_sharp, FABL.uniformSign_pTwoHypercontractive") (uses := "definition-9.13") (tags := "section-9-3, fidelity-exact")
*Theorem 9.18.* Let $`x` be a uniform sign and let $`1\le p<2`.  If
$$`
 0\le\rho\le\sqrt{p-1},
`
then for all $`a,b\in\mathbb R`,
$$`
 \|a+\rho bx\|_2\le\|a+bx\|_p.
`
:::

:::theorem "proposition-9.19" (parent := "fabl-chapter-9") (lean := "FABL.uniformInner_le_uniformLpNorm_mul, FABL.exists_uniformLpNorm_dual, FABL.selfAdjoint_dual_bound") (tags := "section-9-3, fidelity-exact")
*Proposition 9.19.* Let $`T` be self-adjoint on
$`L^2(\Omega,\pi)`.  Let $`p'` and $`q'` be the Hölder conjugates of
$`p` and $`q`.  If
$$`
 \|Tf\|_q\le C\|f\|_p
 \quad\text{for every }f,
`
then
$$`
 \|Tg\|_{p'}\le C\|g\|_{q'}
 \quad\text{for every }g.
`
:::
