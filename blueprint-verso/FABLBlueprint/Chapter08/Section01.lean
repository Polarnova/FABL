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

#doc (Manual) "Fourier bases for product spaces" =>

:::definition "definition-8.1" (parent := "fabl-chapter-8") (lean := "FABL.PMFHasFullSupport, FABL.productProbabilityPMF, FABL.productProbabilityPMF_apply, FABL.productProbabilityPMF_hasFullSupport, FABL.ProductL2, FABL.pmfInner, FABL.productInner") (tags := "section-8-1, fidelity-exact")
*Definition 8.1.* Let $`(\Omega,\pi)` be a finite probability space with
$`|\Omega|\ge2` and full support.  For $`n\in\mathbb N^+`,
$`L^2(\Omega^n,\pi^{\otimes n})` is the real vector space of functions
$`f:\Omega^n\to\mathbb R` with inner product
$$`
 \langle f,g\rangle
 =\mathbb E_{x\sim\pi^{\otimes n}}[f(x)g(x)].
`
The full-support assumption makes this form positive definite.
:::

:::lemma_ "example-8.2" (parent := "fabl-chapter-8") (lean := "FABL.ThreePoint, FABL.finThreePointEquiv") (uses := "definition-8.1") (tags := "section-8-1, fidelity-exact")
*Example 8.2.* Take $`\Omega=\{a,b,c\}` with
$`\pi(a)=\pi(b)=\pi(c)=1/3`, where $`a,b,c` are abstract elements.
:::

:::definition "notation-8.3" (parent := "fabl-chapter-8") (lean := "FABL.signSiteFourierFunction") (uses := "definition-8.1") (tags := "section-8-1, fidelity-exact")
*Notation 8.3.* The notation $`\pi_{1/2}` denotes the uniform law on
$`\{-1,1\}`.  Thus
$`L^2(\{-1,1\}^n,\pi_{1/2}^{\otimes n})` is abbreviated to
$`L^2(\{-1,1\}^n)`.
:::

:::definition "notation-8.4" (parent := "fabl-chapter-8") (lean := "FABL.pmfLpNorm, FABL.productLpNorm") (uses := "definition-8.1") (tags := "section-8-1, fidelity-exact")
*Notation 8.4.* For $`f:\Omega^n\to\mathbb R` and $`p\ge1`, write
$$`
 \|f\|_p
 =\left(\mathbb E_{x\sim\pi^{\otimes n}}[|f(x)|^p]\right)^{1/p}.
`
Restriction notation is extended coordinatewise to the same product domain.
:::

:::definition "definition-8.5" (parent := "fabl-chapter-8") (lean := "FABL.indicatorBasis, FABL.indicatorBasis_apply") (uses := "definition-8.1") (tags := "section-8-1, fidelity-exact")
*Definition 8.5.* If $`|\Omega|=m`, the indicator (standard) basis of
$`L^2(\Omega,\pi)` is $`(\mathbf 1_x)_{x\in\Omega}`, where
$$`
 \mathbf 1_x(y)=
 \begin{cases}1,&y=x,\\0,&y\ne x.\end{cases}
`
:::

:::lemma_ "fact-8.6" (parent := "fabl-chapter-8") (lean := "FABL.finrank_real_fun_eq_card") (uses := "definition-8.5") (tags := "section-8-1, fidelity-exact")
*Fact 8.6.* The indicator functions are nonzero, span the function space,
and are pairwise orthogonal.  Hence they form a basis and
$$`
 \dim L^2(\Omega,\pi)=m,
 \qquad
 \dim L^2(\Omega^n,\pi^{\otimes n})=m^n.
`
:::

:::definition "definition-8.7" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis, FABL.FiniteFourierBasis.pmfInner_basis") (uses := "definition-8.1, fact-8.6") (tags := "section-8-1, fidelity-exact")
*Definition 8.7.* A Fourier basis for $`L^2(\Omega,\pi)` is an orthonormal
basis $`\phi_0,\ldots,\phi_{m-1}` whose distinguished first vector is the
constant function $`\phi_0\equiv1`.
:::

:::lemma_ "example-8.8" (parent := "fabl-chapter-8") (lean := "FABL.signSiteBasis, FABL.signSiteFourierBasis, FABL.signMultiIndexSupport, FABL.signSiteFourierBasis_productFunction_eq_monomial, FABL.signSiteFourierBasis_productBasis_eq_monomial, FABL.signMultiIndexEquivFinset, FABL.signSiteFourierBasis_fourierCoeff_eq_fourierCoeff") (uses := "definition-8.7, theorem-1.5") (tags := "section-8-1, fidelity-exact")
*Example 8.8.* For every $`n\ge1`, the parity functions
$`(\chi_S)_{S\subseteq[n]}` form a Fourier basis for
$`L^2(\{-1,1\}^n)`.
:::

:::lemma_ "remark-8.9" (parent := "fabl-chapter-8") (lean := "FABL.pmfSqrtScaleLinearEquiv, FABL.inner_pmfSqrtScaleLinearEquiv, FABL.exists_finiteFourierBasis") (uses := "definition-8.7") (tags := "section-8-1, fidelity-exact")
*Remark 8.9.* A Fourier basis always exists: extend $`\{1\}` to a basis
and apply Gram--Schmidt.  It need not be unique; on one uniform bit both
$`\{1,\mathrm{id}\}` and $`\{1,-\mathrm{id}\}` are Fourier bases.
:::

:::lemma_ "example-8.10" (parent := "fabl-chapter-8") (lean := "FABL.threePointFourierFunction, FABL.threePointBasis, FABL.threePointFourierBasis") (uses := "example-8.2, definition-8.7") (tags := "section-8-1, fidelity-exact")
*Example 8.10.* On the uniform three-point space one Fourier basis is
$`\phi_0\equiv1` together with
$$`
 \phi_1(a)=\sqrt2,
 \quad \phi_1(b)=\phi_1(c)=-\frac{\sqrt2}{2},
`
$$`
 \phi_2(a)=0,
 \quad \phi_2(b)=\frac{\sqrt6}{2},
 \quad \phi_2(c)=-\frac{\sqrt6}{2}.
`
:::

:::definition "definition-8.11" (parent := "fabl-chapter-8") (lean := "FABL.MultiIndex, FABL.multiIndexSupport, FABL.multiIndexOrder, FABL.BoundedMultiIndex, FABL.boundedMultiIndexWeight") (tags := "section-8-1, fidelity-exact")
*Definition 8.11.* An $`n`-dimensional multi-index is
$`\alpha\in\mathbb N^n`.  Write
$$`
 \operatorname{supp}(\alpha)=\{i:\alpha_i\ne0\},
 \qquad
 \#\alpha=|\operatorname{supp}(\alpha)|,
 \qquad
 |\alpha|=\sum_{i=1}^n\alpha_i.
`
The notation $`\alpha\in\mathbb N^n_{<m}` means
$`0\le\alpha_i<m` for every $`i`.
:::

:::definition "definition-8.12" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.productFunction") (uses := "definition-8.11") (tags := "section-8-1, fidelity-exact")
*Definition 8.12.* Given functions
$`\phi_0,\ldots,\phi_{m-1}\in L^2(\Omega,\pi)` and
$`\alpha\in\mathbb N^n_{<m}`, define
$$`
 \phi_\alpha(x)=\prod_{i=1}^n\phi_{\alpha_i}(x_i).
`
:::

:::theorem "proposition-8.13" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.productFunction_orthonormal, FABL.FiniteFourierBasis.productFunction_linearIndependent, FABL.FiniteFourierBasis.productBasis, FABL.FiniteFourierBasis.productBasis_apply") (uses := "definition-8.7, definition-8.12, fact-8.6") (tags := "section-8-1, fidelity-exact")
*Proposition 8.13.* If $`\phi_0,\ldots,\phi_{m-1}` is a Fourier basis of
$`L^2(\Omega,\pi)`, then
$`(\phi_\alpha)_{\alpha\in\mathbb N^n_{<m}}` is a Fourier basis of
$`L^2(\Omega^n,\pi^{\otimes n})`.  The zero multi-index corresponds to the
constant function $`1`.
:::

:::definition "definition-8.14" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.fourierCoeff, FABL.FiniteFourierBasis.fourier_expansion, FABL.FiniteFourierBasis.fourier_expansion_unique") (uses := "proposition-8.13") (tags := "section-8-1, fidelity-exact")
*Definition 8.14.* Relative to a fixed product Fourier basis, every
$`f\in L^2(\Omega^n,\pi^{\otimes n})` has a unique expansion
$$`
 f=\sum_{\alpha\in\mathbb N^n_{<m}}\widehat f(\alpha)\phi_\alpha,
 \qquad
 \widehat f(\alpha)=\langle f,\phi_\alpha\rangle.
`
:::

:::lemma_ "example-8.15" (parent := "fabl-chapter-8") (lean := "FABL.threePointCIndicator, FABL.threePointCIndicatorCoeff, FABL.threePointBothCIndicator, FABL.threePointBothCIndicator_fourier_expansion") (uses := "example-8.10, definition-8.14") (tags := "section-8-1, fidelity-exact")
*Example 8.15.* With the basis of Example 8.10, let
$`f:\{a,b,c\}^2\to\{0,1\}` be $`1` exactly at $`(c,c)`.  Then
$$`
\begin{aligned}
 f={}&\frac19-\frac{\sqrt2}{18}\phi_{(1,0)}
 -\frac{\sqrt6}{18}\phi_{(2,0)}
 -\frac{\sqrt2}{18}\phi_{(0,1)}
 -\frac{\sqrt6}{18}\phi_{(0,2)}\\
 &+\frac1{18}\phi_{(1,1)}
 +\frac{\sqrt{12}}{36}\phi_{(2,1)}
 +\frac{\sqrt{12}}{36}\phi_{(1,2)}
 +\frac16\phi_{(2,2)}.
\end{aligned}
`
:::
