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

#doc (Manual) "Generalized Fourier formulas" =>

:::theorem "proposition-8.16" (parent := "fabl-chapter-8") (lean := "FABL.productMean, FABL.productSecondMoment, FABL.productVariance, FABL.productCovariance, FABL.FiniteFourierBasis.fourierCoeff_zeroMultiIndex, FABL.FiniteFourierBasis.plancherel, FABL.FiniteFourierBasis.parseval, FABL.FiniteFourierBasis.variance_eq_sum_sq_fourierCoeff, FABL.FiniteFourierBasis.covariance_eq_sum_fourierCoeff_mul, FABL.productMean_uniformSign, FABL.productSecondMoment_uniformSign, FABL.productVariance_uniformSign, FABL.productCovariance_uniformSign, FABL.productInner_uniformSign") (uses := "definition-8.14") (tags := "section-8-2, fidelity-exact")
*Proposition 8.16.* For $`f,g\in L^2(\Omega^n,\pi^{\otimes n})` and any
fixed product Fourier basis,
$$`
 \mathbb E[f]=\widehat f(0),
 \qquad
 \mathbb E[f^2]=\sum_\alpha\widehat f(\alpha)^2,
 \qquad
 \operatorname{Var}[f]=\sum_{\alpha\ne0}\widehat f(\alpha)^2,
`
$$`
 \langle f,g\rangle
 =\sum_\alpha\widehat f(\alpha)\widehat g(\alpha),
 \qquad
 \operatorname{Cov}[f,g]
 =\sum_{\alpha\ne0}\widehat f(\alpha)\widehat g(\alpha).
`
:::

:::definition "definition-8.17" (parent := "fabl-chapter-8") (lean := "FABL.mergeOnCoordinates, FABL.DependsOnlyOnCoordinates, FABL.projectOnCoordinates, FABL.projectOnCoordinates_dependsOnly, FABL.projectOnCoordinates_eq_self_of_dependsOnly") (uses := "definition-8.1") (tags := "section-8-2, fidelity-exact")
*Definition 8.17.* Let $`J\subseteq[n]` and
$`\bar J=[n]\setminus J`.  The projection of $`f` onto coordinates $`J` is
$$`
 f^{\subseteq J}(x)
 =\mathbb E_{x'\sim\pi^{\otimes\bar J}}[f(x_J,x')].
`
Equivalently, the coordinates outside $`J` are independently rerandomized.
Write $`E_{\bar J}f=f^{\subseteq J}` and $`E_i` when the rerandomized set is
the singleton $`\{i\}`.
:::

:::lemma_ "remark-8.18" (parent := "fabl-chapter-8") (lean := "FABL.projectOnCoordinates_idempotent, FABL.projectOnCoordinates_selfAdjoint, FABL.coordinateProjection_uniformSign_eq_coordinateExpectation") (uses := "definition-8.17, definition-2.23") (tags := "section-8-2, fidelity-exact")
*Remark 8.18.* This $`E_i` agrees with the coordinate-expectation operator
of Definition 2.23.  More generally $`E_J` is a linear, idempotent,
self-adjoint projection.
:::

:::theorem "proposition-8.19" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.projectOnCoordinates_productFunction, FABL.FiniteFourierBasis.projectOnCoordinates_fourier_expansion, FABL.FiniteFourierBasis.fourierCoeff_projectOnCoordinates") (uses := "definition-8.14, definition-8.17") (tags := "section-8-2, fidelity-exact")
*Proposition 8.19.* For every fixed product Fourier basis,
$$`
 f^{\subseteq J}
 =\sum_{\operatorname{supp}(\alpha)\subseteq J}
   \widehat f(\alpha)\phi_\alpha.
`
:::

:::theorem "corollary-8.20" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.fourierCoeff_eq_zero_of_dependsOnly") (uses := "proposition-8.19") (tags := "section-8-2, fidelity-exact")
*Corollary 8.20.* If $`f` depends only on the coordinates in
$`J\subseteq[n]`, then
$$`
 \operatorname{supp}(\alpha)\nsubseteq J
 \quad\Longrightarrow\quad
 \widehat f(\alpha)=0.
`
:::

:::theorem "corollary-8.21" (parent := "fabl-chapter-8") (lean := "FABL.coordinateProjection, FABL.FiniteFourierBasis.coordinateProjection_fourier_expansion") (uses := "proposition-8.19") (tags := "section-8-2, fidelity-exact")
*Corollary 8.21.* For every coordinate $`i`,
$$`
 E_i f=\sum_{\alpha:\alpha_i=0}\widehat f(\alpha)\phi_\alpha.
`
:::

:::definition "definition-8.22" (parent := "fabl-chapter-8") (lean := "FABL.productCoordinateLaplacian, FABL.productInfluence, FABL.productTotalInfluence, FABL.FiniteFourierBasis.productInner_laplacian_eq_influence, FABL.productCoordinateLaplacian_uniformSign_eq_coordinateLaplacian, FABL.productInfluence_uniformSign_eq_influence, FABL.productTotalInfluence_uniformSign_eq_totalInfluence") (uses := "definition-8.17") (tags := "section-8-2, fidelity-exact")
*Definition 8.22.* The coordinate Laplacian is
$`L_i f=f-E_i f`.  Define
$$`
 \operatorname{Inf}_i[f]
 =\langle f,L_i f\rangle
 =\langle L_i f,L_i f\rangle,
 \qquad
 \mathbf I[f]=\sum_{i=1}^n\operatorname{Inf}_i[f].
`
:::

:::theorem "proposition-8.23" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.fourierCoeff_productCoordinateLaplacian, FABL.FiniteFourierBasis.productCoordinateLaplacian_fourier_expansion, FABL.FiniteFourierBasis.productInfluence_eq_sum_sq_fourierCoeff, FABL.FiniteFourierBasis.productTotalInfluence_eq_sum_order_mul_sq_fourierCoeff") (uses := "corollary-8.21, proposition-8.16, definition-8.22") (tags := "section-8-2, fidelity-exact")
*Proposition 8.23.* For every fixed product Fourier basis,
$$`
 L_i f=\sum_{\alpha:\alpha_i\ne0}\widehat f(\alpha)\phi_\alpha,
`
$$`
 \operatorname{Inf}_i[f]
 =\sum_{\alpha:\alpha_i\ne0}\widehat f(\alpha)^2,
 \qquad
 \mathbf I[f]
 =\sum_\alpha\#\alpha\,\widehat f(\alpha)^2.
`
:::

:::theorem "proposition-8.24" (parent := "fabl-chapter-8") (lean := "FABL.coordinateConditionalVariance, FABL.HasSignRange, FABL.FiniteFourierBasis.productInfluence_eq_expect_coordinateConditionalVariance, FABL.productLaplacianL1, FABL.FiniteFourierBasis.productLaplacianL1_eq_influence_of_hasSignRange, FABL.coordinateResamplingDisagreementProbability, FABL.FiniteFourierBasis.productInfluence_eq_two_mul_resamplingDisagreement") (uses := "definition-8.22") (tags := "section-8-2, fidelity-exact")
*Proposition 8.24.* Coordinate influence is the expected conditional
variance
$$`
 \operatorname{Inf}_i[f]
 =\mathbb E_{x\sim\pi^{\otimes n}}
   \left[
    \operatorname{Var}_{x_i'\sim\pi}
    f(x_1,\ldots,x_{i-1},x_i',x_{i+1},\ldots,x_n)
   \right].
`
If $`f` takes values in $`\{-1,1\}`, then
$$`
 \operatorname{Inf}_i[f]
 =\mathbb E[|L_i f|]
 =2\Pr_{x,x_i'}
   [f(x)\ne f(x_1,\ldots,x_i',\ldots,x_n)].
`
:::

:::lemma_ "example-8.25" (parent := "fabl-chapter-8") (lean := "FABL.productInfluence_threePointBothCIndicator") (uses := "example-8.15, proposition-8.23, proposition-8.24") (tags := "section-8-2, fidelity-exact")
*Example 8.25.* For the point indicator from Example 8.15,
$$`
 \operatorname{Inf}_1[f]=\frac{2}{27}.
`
This value is obtained both from conditional variance and from the six
nonzero Fourier coefficients whose first multi-index coordinate is nonzero.
:::

:::definition "definition-8.26" (parent := "fabl-chapter-8") (lean := "FABL.productNoiseKeepPMF, FABL.productCoordinateNoisePMF, FABL.productNoiseKernel") (uses := "definition-8.1") (tags := "section-8-2, fidelity-exact")
*Definition 8.26.* For $`\rho\in[0,1]` and $`x\in\Omega^n`, draw
$`y\sim N_\rho(x)` independently by retaining $`x_i` with probability
$`\rho` and otherwise resampling $`y_i` from $`\pi`.  If
$`x\sim\pi^{\otimes n}`, the pair $`(x,y)` is a $`\rho`-correlated pair
under $`\pi^{\otimes n}`.
:::

:::definition "definition-8.27" (parent := "fabl-chapter-8") (lean := "FABL.productNoiseOperator, FABL.productNoiseStability, FABL.productNoiseKernel_uniformSign, FABL.productNoiseOperator_uniformSign_eq_noiseOperator, FABL.productNoiseStability_uniformSign_eq_noiseStability") (uses := "definition-8.26") (tags := "section-8-2, fidelity-exact")
*Definition 8.27.* The noise operator and noise stability are
$$`
 T_\rho f(x)=\mathbb E_{y\sim N_\rho(x)}[f(y)],
`
$$`
 \operatorname{Stab}_\rho[f]
 =\langle f,T_\rho f\rangle
 =\mathbb E_{(x,y)\ \rho\text{-correlated}}[f(x)f(y)].
`
:::

:::theorem "proposition-8.28" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.pmfExpectation_productNoiseKernel_productFunction, FABL.FiniteFourierBasis.productNoiseOperator_fourier_expansion, FABL.FiniteFourierBasis.fourierCoeff_productNoiseOperator, FABL.FiniteFourierBasis.productNoiseStability_eq_sum") (uses := "proposition-8.19, definition-8.27, proposition-8.16") (tags := "section-8-2, fidelity-exact")
*Proposition 8.28.* Relative to any fixed product Fourier basis,
$$`
 T_\rho f
 =\sum_\alpha\rho^{\#\alpha}\widehat f(\alpha)\phi_\alpha,
 \qquad
 \operatorname{Stab}_\rho[f]
 =\sum_\alpha\rho^{\#\alpha}\widehat f(\alpha)^2.
`
:::

:::lemma_ "remark-8.29" (parent := "fabl-chapter-8") (lean := "FABL.spectralProductNoiseOperator, FABL.spectralProductNoiseOperator_eq_productNoiseOperator") (uses := "proposition-8.28") (tags := "section-8-2, fidelity-exact")
*Remark 8.29.* The Fourier-multiplier formula in Proposition 8.28 extends
the definition of $`T_\rho` to real parameters outside $`[0,1]`, even when
there is no associated resampling kernel.
:::

:::definition "definition-8.30" (parent := "fabl-chapter-8") (lean := "FABL.productStableInfluence, FABL.productTotalStableInfluence, FABL.stableInfluencePolynomial, FABL.FiniteFourierBasis.productStableInfluence_eq_polynomial, FABL.FiniteFourierBasis.productTotalStableInfluence_eq_sum") (uses := "definition-8.22, definition-8.27, proposition-8.28") (tags := "section-8-2, fidelity-exact")
*Definition 8.30.* For $`\rho\in(0,1]`, define
$$`
 \operatorname{Inf}_i^{(\rho)}[f]
 =\rho^{-1}\operatorname{Stab}_\rho[L_i f]
 =\sum_{\alpha:\alpha_i\ne0}
   \rho^{\#\alpha-1}\widehat f(\alpha)^2,
`
and $`\mathbf I^{(\rho)}[f]=\sum_i\operatorname{Inf}_i^{(\rho)}[f]`.
:::

:::theorem "proposition-8.31" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.productTotalStableInfluence_one_sub_le_inv, FABL.FiniteFourierBasis.card_stableInfluencePolynomial_ge_le") (uses := "definition-8.30, proposition-8.16") (tags := "section-8-2, fidelity-exact")
*Proposition 8.31.* Suppose $`\operatorname{Var}[f]\le1`, let
$`0<\delta<1`, $`0<\epsilon\le1`, and set
$$`
 J=\{i:\operatorname{Inf}_i^{(1-\delta)}[f]\ge\epsilon\}.
`
Then
$$`
 |J|\le\frac1{\delta\epsilon}.
`
:::

:::definition "definition-8.32" (parent := "fabl-chapter-8") (lean := "FABL.IsSumOfJuntasAtMost, FABL.productDegree, FABL.isSumOfJuntasAtMost_productDegree, FABL.productDegree_le_of_isSumOfJuntasAtMost") (uses := "definition-2.4") (tags := "section-8-2, fidelity-exact")
*Definition 8.32.* For nonzero $`f\in L^2(\Omega^n,\pi^{\otimes n})`, the
degree $`\deg(f)` is the least $`k\in\mathbb N` for which $`f` is a finite
sum of functions depending on at most $`k` coordinates.
:::

:::theorem "proposition-8.33" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.spectralDegree, FABL.FiniteFourierBasis.spectralDegree_le_iff, FABL.FiniteFourierBasis.productDegree_eq_spectralDegree") (uses := "definition-8.32, definition-8.14, corollary-8.20") (tags := "section-8-2, fidelity-exact")
*Proposition 8.33.* For every fixed product Fourier basis and every nonzero
$`f`,
$$`
 \deg(f)=\max\{\#\alpha:\widehat f(\alpha)\ne0\}.
`
:::
