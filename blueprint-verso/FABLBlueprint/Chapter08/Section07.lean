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

#doc (Manual) "Exercises and notes" =>

:::lemma_ "exercise-8.1" (parent := "fabl-chapter-8") (uses := "definition-8.1, proposition-8.33") (tags := "section-8-7, statement-only, open-ended-exercise")
*Exercise 8.1.* Extend the definitions and results of Sections 8.1 and 8.2
to a nonhomogeneous finite product
$$`
 L^2(\Omega_1\times\cdots\times\Omega_n,
     \pi_1\otimes\cdots\otimes\pi_n).
`
The precise product-basis, projection, influence, and noise specializations
are represented by their individual production declarations; this umbrella
instruction supplies no assumption.
:::

:::lemma_ "exercise-8.2" (parent := "fabl-chapter-8") (lean := "FABL.pmfInner_symm, FABL.pmfInner_add_left, FABL.pmfInner_smul_left, FABL.pmfInner_self_nonneg, FABL.pmfInner_self_eq_zero_iff") (uses := "definition-8.1") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.2.* Verify all real inner-product axioms for the form in
Definition 8.1, and prove that full support is exactly what makes
$`\langle f,f\rangle=0` imply $`f=0`.
:::

:::lemma_ "exercise-8.3" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.fourierCoeff_eq_pmfInner, FABL.FiniteFourierBasis.fourierCoeff_eq_productBasis_repr") (uses := "definition-8.14") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.3.* From uniqueness and orthonormality of the Fourier expansion,
prove
$$`
 \widehat f(\alpha)=\langle f,\phi_\alpha\rangle.
`
:::

:::lemma_ "exercise-8.4" (parent := "fabl-chapter-8") (lean := "FABL.threePointFourierFunction_orthonormal") (uses := "example-8.10") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.4.* Verify directly that the three functions in Example 8.10
form an orthonormal basis and that $`\phi_0\equiv1`.
:::

:::lemma_ "exercise-8.5" (parent := "fabl-chapter-8") (lean := "FABL.threePointCIndicator_coefficient, FABL.threePointBothCIndicator_fourierCoeff, FABL.threePointBothCIndicator_fourierCoeff_table") (uses := "example-8.15") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.5.* Compute all nine coefficients in the expansion of
Example 8.15 and verify the displayed identity pointwise.
:::

:::lemma_ "exercise-8.6" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.fourierCoeff_centered, FABL.FiniteFourierBasis.fourierCoeff_const, FABL.FiniteFourierBasis.fourierCoeff_injective") (uses := "proposition-8.16") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.6.* Derive the expectation, Parseval, variance, and covariance
identities in Proposition 8.16 from Plancherel's identity.
:::

:::lemma_ "exercise-8.7" (parent := "fabl-chapter-8") (lean := "FABL.projectOnCoordinates_add, FABL.projectOnCoordinates_smul, FABL.projectOnCoordinates_sum, FABL.productNoiseOperator_add, FABL.productNoiseOperator_smul, FABL.productNoiseOperator_selfAdjoint") (uses := "definition-8.17") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.7.* Prove that every coordinate expectation $`E_I` is linear,
idempotent, and self-adjoint.  Deduce that the generalized noise operator
$`T_\rho` is self-adjoint.
:::

:::lemma_ "exercise-8.8" (parent := "fabl-chapter-8") (lean := "FABL.coordinateProjection_add_laplacian, FABL.FiniteFourierBasis.productInner_eq_projection_add_laplacian") (uses := "definition-8.17, definition-8.22, exercise-8.7") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.8.* Prove
$$`
 f=E_jf+L_jf
`
and the orthogonal Pythagorean identity
$$`
 \langle f,g\rangle
 =\langle E_jf,E_jg\rangle+\langle L_jf,L_jg\rangle.
`
:::

:::lemma_ "exercise-8.9" (parent := "fabl-chapter-8") (lean := "FABL.replaceCoordinate, FABL.coordinateProjection_apply, FABL.coordinateProjection_replaceCoordinate, FABL.coordinateConditionalVariance_eq_coordinateProjection_sq_laplacian, FABL.coordinateProjection_abs_laplacian_eq_coordinateConditionalVariance, FABL.coordinateProjection_resamplingDisagreement_eq_half_variance") (uses := "proposition-8.24") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.9.* Prove every identity in Proposition 8.24, including the
conditional-variance formula and both Boolean-valued specializations.
:::

:::lemma_ "exercise-8.10" (parent := "fabl-chapter-8") (lean := "FABL.coordinateConditionalAbsMoment, FABL.FiniteFourierBasis.productMean_abs_laplacian_rpow_eq_conditional, FABL.FiniteFourierBasis.productMean_abs_laplacian_rpow_le_two_rpow_influence, FABL.FiniteFourierBasis.productMean_abs_laplacian_rpow_le_influence, FABL.productLpNorm_rpow_eq_productMean_abs_rpow, FABL.FiniteFourierBasis.productLpNorm_laplacian_rpow_le_two_rpow_influence, FABL.FiniteFourierBasis.productLpNorm_laplacian_rpow_le_influence") (uses := "proposition-8.24, notation-8.4") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.10.* If $`f` is $`\{-1,1\}`-valued, then for every $`p\ge1`,
$$`
 \|L_if\|_p^p\le2^p\operatorname{Inf}_i[f].
`
For $`1\le p\le2`, prove the sharper estimate
$$`
 \|L_if\|_p^p\le\operatorname{Inf}_i[f].
`
:::

:::lemma_ "exercise-8.11" (parent := "fabl-chapter-8") (lean := "FABL.productSingleCoordinateNoiseOperator, FABL.productSingleCoordinateNoiseOperator_eq, FABL.FiniteFourierBasis.fourierCoeff_productSingleCoordinateNoiseOperator, FABL.productSingleCoordinateNoiseOperator_semigroup, FABL.productSingleCoordinateNoiseOperator_comm, FABL.anisotropicProductNoiseOperator, FABL.FiniteFourierBasis.fourierCoeff_anisotropicProductNoiseOperator, FABL.anisotropicProductNoiseOperator_const, FABL.anisotropicProductNoiseOperator_single, FABL.productNoiseOperator_semigroup, FABL.abs_pmfExpectation_rpow_le, FABL.anisotropicProductNoiseKernel, FABL.FiniteFourierBasis.pmfExpectation_anisotropicProductNoiseKernel_productFunction, FABL.FiniteFourierBasis.anisotropicProductNoiseOperator_apply_eq_pmfExpectation, FABL.FiniteFourierBasis.productMean_anisotropicProductNoiseOperator, FABL.FiniteFourierBasis.productMean_abs_anisotropicNoise_rpow_le, FABL.FiniteFourierBasis.productLpNorm_anisotropicProductNoiseOperator_le") (uses := "definition-8.17, definition-8.22, definition-8.27") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.11.* Define the one-coordinate noise operator
$$`
 T_\rho^if=\rho f+(1-\rho)E_if=E_if+\rho L_if.
`
For $`\rho\in[0,1]` identify it with resampling only coordinate $`i`.
Prove
$$`
 T_{\rho_1}^iT_{\rho_2}^i=T_{\rho_1\rho_2}^i
`
and that operators on distinct coordinates commute.  For a parameter vector
define $`T_{(\rho_1,\ldots,\rho_n)}` as their product, recover $`T_\rho`
on the diagonal, and prove for $`p\ge1`
$$`
 \|T_{(\rho_1,\ldots,\rho_n)}f\|_p\le\|f\|_p.
`
:::

:::lemma_ "exercise-8.12" (parent := "fabl-chapter-8") (lean := "FABL.uniformExtendedNoiseMass, FABL.uniformExtendedCoordinateNoisePMF, FABL.uniformExtendedNoiseMass_self, FABL.uniformExtendedNoiseMass_of_ne, FABL.uniformExtendedNoiseMass_lowerEndpoint, FABL.uniformExtendedCorrelatedPairPMF, FABL.uniformExtendedCorrelatedPairPMF_apply_swap, FABL.pmfExpectation_uniformExtendedCoordinateNoisePMF, FABL.FiniteFourierBasis.pmfExpectation_uniformExtendedCoordinateNoisePMF_basis, FABL.uniformExtendedProductNoiseKernel, FABL.FiniteFourierBasis.pmfExpectation_uniformExtendedProductNoiseKernel_productFunction, FABL.uniformExtendedProductNoiseOperator, FABL.FiniteFourierBasis.uniformExtendedProductNoiseOperator_fourier_expansion") (uses := "definition-8.26, proposition-8.28") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.12.* Suppose $`|\Omega|=m` and $`\pi` is uniform.  Show that
for the one-coordinate noise kernel
$$`
 \Pr[y_i=\omega]=
 \begin{cases}
 \rho+(1-\rho)/m,&x_i=\omega,\\
 (1-\rho)/m,&x_i\ne\omega.
 \end{cases}
`
This remains a probability law for
$`-1/(m-1)\le\rho<0`; at the left endpoint it is uniform on
$`\Omega\setminus\{x_i\}`.  Prove symmetry under exchanging $`x,y` and
extend the multiplier formula of Proposition 8.28 to this negative interval.
:::

:::lemma_ "exercise-8.13" (parent := "fabl-chapter-8") (lean := "FABL.continuous_stableInfluencePolynomial, FABL.FiniteFourierBasis.stableInfluencePolynomial_zero, FABL.FiniteFourierBasis.tendsto_stableInfluencePolynomial_zero, FABL.FiniteFourierBasis.card_stableInfluencePolynomial_zero_ge_le") (uses := "definition-8.30, proposition-8.31") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.13.* Define the zero-stable influence by
$$`
 \operatorname{Inf}_i^{(0)}[f]
 =\sum_{\substack{\#\alpha=1\\\alpha_i\ne0}}
  \widehat f(\alpha)^2,
`
and extend Proposition 8.31 to the endpoint $`\delta=1`.
:::

:::lemma_ "exercise-8.14" (parent := "fabl-chapter-8") (lean := "FABL.sum_booleanMobius_interval") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.14.* Use inclusion--exclusion in the explicit Möbius formula to
prove directly that
$$`
 \sum_{S\subseteq T}f^{=S}=f^{\subseteq T}.
`
:::

:::lemma_ "exercise-8.15" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.orthogonalComponent_add_of_uniqueness, FABL.FiniteFourierBasis.orthogonalComponent_smul_of_uniqueness") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.15.* Derive the linearity of $`f\mapsto f^{=S}` only from the
uniqueness clause of Theorem 8.35, without using its explicit formula.
:::

:::lemma_ "exercise-8.16" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.projectOnCoordinates_orthogonalComponent") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.16.* Prove
$$`
 (f^{=S})^{\subseteq T}
 =\begin{cases}f^{=S},&S\subseteq T,\\0,&S\nsubseteq T.\end{cases}
`
:::

:::lemma_ "exercise-8.17" (parent := "fabl-chapter-8") (lean := "FABL.firstCoordinates, FABL.FiniteFourierBasis.orthogonalDoobMartingale, FABL.FiniteFourierBasis.project_orthogonalDoobMartingale, FABL.FiniteFourierBasis.orthogonalDoobDifference, FABL.FiniteFourierBasis.project_orthogonalDoobDifference_eq_zero, FABL.FiniteFourierBasis.orthogonalDoobDifference_eq_sum_components") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.17.* If $`x\sim\pi^{\otimes n}`, prove that
$`(f^{\subseteq[t]}(x))_{t=0}^n` is a martingale.  Define its difference
sequence by
$$`
 d_tf=f^{\subseteq[t]}-f^{\subseteq[t-1]}
 =\sum_{\max S=t}f^{=S},
`
and prove that every $`d_tf` has conditional mean zero given the first
$`t-1` coordinates.
:::

:::lemma_ "exercise-8.18" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.productInner_eq_sum_orthogonalComponents, FABL.FiniteFourierBasis.productInfluence_eq_sum_orthogonalComponent, FABL.FiniteFourierBasis.productTotalInfluence_eq_sum_degree_mul_weight, FABL.FiniteFourierBasis.productNoiseOperator_orthogonalComponent, FABL.FiniteFourierBasis.orthogonalComponent_productNoiseOperator, FABL.FiniteFourierBasis.productNoiseStability_eq_sum_degree_weight") (uses := "theorem-8.35, definition-8.38, definition-8.22, definition-8.27") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.18.* Derive directly from the orthogonal decomposition
$$`
 \langle f,g\rangle
 =\sum_S\langle f^{=S},g^{=S}\rangle,
`
$$`
 \operatorname{Inf}_i[f]
 =\sum_{S\ni i}\|f^{=S}\|_2^2,
 \qquad
 \mathbf I[f]=\sum_{k=0}^n kW^k[f],
`
$$`
 T_\rho(f^{=S})=(T_\rho f)^{=S}=\rho^{|S|}f^{=S},
 \qquad
 \operatorname{Stab}_\rho[f]=\sum_{k=0}^n\rho^kW^k[f].
`
:::

:::lemma_ "exercise-8.19" (parent := "fabl-chapter-8") (lean := "FABL.productSupNorm, FABL.abs_le_productSupNorm, FABL.abs_projectOnCoordinates_le_productSupNorm, FABL.FiniteFourierBasis.abs_orthogonalComponent_le, FABL.FiniteFourierBasis.productSupNorm_orthogonalComponent_le") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.19.* Prove the uniform-norm bound
$$`
 \|f^{=S}\|_\infty\le2^{|S|}\|f\|_\infty.
`
:::

:::lemma_ "exercise-8.20" (parent := "fabl-chapter-8") (lean := "FABL.projectOnCoordinates_threePointBothCIndicator, FABL.threePointBothCIndicator_orthogonalComponent_fourier") (uses := "example-8.15, example-8.37, proposition-8.36") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.20.* Verify Proposition 8.36 explicitly for the Fourier and
orthogonal decompositions in Examples 8.15 and 8.37.
:::

:::lemma_ "exercise-8.21" (parent := "fabl-chapter-8") (lean := "FABL.restrictProductCoordinate, FABL.restrictProductCoordinate_dependsOnly, FABL.coordinateProjection_restrictProductCoordinate, FABL.FiniteFourierBasis.coordinateProjection_orthogonalComponent_eq_zero, FABL.FiniteFourierBasis.restrictProductCoordinate_orthogonalComponent_eq, FABL.FiniteFourierBasis.productMean_restrict_orthogonalComponent_eq_zero") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.21.* Let $`i\in S` and fix coordinate $`i` of $`f^{=S}` to a
value $`\omega_i`, obtaining $`g`.  Prove
$$`
 g=g^{=S\setminus\{i\}}.
`
If $`|S|\ge2`, also prove $`\mathbb E[g]=0`.
:::

:::lemma_ "exercise-8.22" (parent := "fabl-chapter-8") (lean := "FABL.permuteProductInput, FABL.permuteProductFunction, FABL.productProbabilityPMF_permuteProductInput, FABL.productInner_permuteProductFunction, FABL.IsProductSymmetric, FABL.FiniteFourierBasis.orthogonalComponent_energy_eq_of_symmetric_of_card_eq, FABL.FiniteFourierBasis.orthogonalComponentEnergy, FABL.FiniteFourierBasis.productVariance_projectOnCoordinates_eq_sum_energy, FABL.FiniteFourierBasis.symmetricLevelEnergy, FABL.FiniteFourierBasis.sum_energy_powerset_eq_sum_choose_levelEnergy, FABL.mul_choose_le_mul_choose_of_le, FABL.FiniteFourierBasis.normalized_projectedVariance_mono_of_symmetric") (uses := "theorem-8.35") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.22.* If $`f` is symmetric and
$`1\le|S|\le|T|\le n`, prove
$$`
 \frac1{|S|}\operatorname{Var}[f^{\subseteq S}]
 \le
 \frac1{|T|}\operatorname{Var}[f^{\subseteq T}].
`
:::

:::lemma_ "exercise-8.23" (parent := "fabl-chapter-8") (lean := "FABL.biasedSignAverage, FABL.measure_abs_biasedSignAverage_sub_mean_ge_le, FABL.biasedMinusProbability_majority_lower_le_two_mul_exp, FABL.one_sub_two_mul_exp_le_biasedMinusProbability_majority_upper") (uses := "example-8.49-majority") (tags := "section-8-7, support, fidelity-exact-with-explicit-constant")
*Exercise 8.23 (Condorcet Jury Theorem).* Prove the two majority threshold
bounds in Example 8.49, for every fixed $`\epsilon>0`, using a quantitative
concentration bound for the biased sum of independent signs.
:::

:::lemma_ "exercise-8.24" (parent := "fabl-chapter-8") (lean := "FABL.heterogeneousBiasedSignPMF, FABL.heterogeneousBiasedInfluence, FABL.heterogeneousBiasedFlipProbability, FABL.heterogeneousBiasedInfluence_eq_sigma_sq_mul_flipProbability, FABL.heterogeneousBiasedInfluence_eq_sigma_mul_singletonCoeff_of_monotone") (uses := "proposition-8.45") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.24.* For independent biased coordinates with
$`p_i\in(0,1)`, $`\mu_i=1-2p_i`, and
$`\sigma_i=2\sqrt{p_i(1-p_i)}`, prove
$$`
 \operatorname{Inf}_i[f]
 =\sigma_i^2\Pr[f(x)\ne f(x^{\oplus i})].
`
For monotone Boolean $`f`, prove
$$`
 \operatorname{Inf}_i[f]=\sigma_i\widehat f(\{i\}).
`
:::

:::lemma_ "exercise-8.25" (parent := "fabl-chapter-8") (lean := "FABL.heterogeneousBiasedMonomial, FABL.heterogeneousBiasedFourierCoeff, FABL.cubePartialDerivativeAt, FABL.heterogeneousBasisPartialDerivativeAt, FABL.heterogeneousBasisPartialDerivativeAt_eq_prod_sigma_mul, FABL.heterogeneousBiasedFourierCoeff_eq_prod_sigma_mul_partialDerivative, FABL.abs_heterogeneousBiasedFourierCoeff_le") (uses := "exercise-8.24, definition-8.44") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.25.* For $`S=\{i_1,ldots,i_k\}` in the nonhomogeneous biased
cube, prove
$$`
 D_{\phi_S}=\left(\prod_{i\in S}\sigma_i\right)D_{x_S},
`
$$`
 \widehat{f^{(p)}}(S)
 =\left(\prod_{i\in S}\sigma_i\right)
  D_{x_S}f(\mu_1,ldots,\mu_n),
`
and the pointwise coefficient bound
$$`
 |\widehat{f^{(p)}}(S)|
 \le\left(\prod_{i\in S}\sigma_i\right)\|f\|_\infty.
`
:::

:::lemma_ "exercise-8.26" (parent := "fabl-chapter-8") (lean := "FABL.IsOutputPivotal, FABL.biasedOutputPivotalProbability, FABL.sigma_sq_mul_biasedOutputPivotalProbability_eq_mass_mul_influence_of_monotone, FABL.printed_outputPivotal_probability_formula_false, FABL.outputPivotalCount, FABL.productTotalInfluence_le_four_mul_of_hasDNFWidthLE_of_monotone, FABL.productTotalInfluence_le_four_mul_of_hasCNFWidthLE_of_monotone") (uses := "proposition-8.45, definition-4.1") (tags := "section-8-7, support, erratum, fidelity-corrected-false-printed-formula")
*Exercise 8.26.* The printed part (a) claims, for every Boolean $`f`,
$$`
 \Pr[i\text{ is }b\text{-pivotal}]
 =\pi_p(b)\operatorname{Inf}_i[f].
`
This is false when $`p\ne1/2`: a dictator gives left side $`\pi_p(b)` and
right side $`\pi_p(b)\sigma^2`.  The exact general identity is
$$`
 \Pr[i\text{ is }(+1)\text{-pivotal}]
 +\Pr[i\text{ is }(-1)\text{-pivotal}]
 =\frac{\operatorname{Inf}_i[f]}{\sigma^2}.
`
If $`f` is monotone, the two directions further satisfy the corrected formula
$$`
 \Pr[i\text{ is }b\text{-pivotal}]
 =\pi_p(b)\frac{\operatorname{Inf}_i[f]}{\sigma^2}.
`

For part (b), if $`\operatorname{DNFwidth}(f)\le w`, prove
$`\mathbf I[f^{(p)}]\le4qw\le4w`; if
$`\operatorname{CNFwidth}(f)\le w`, prove
$`\mathbf I[f^{(p)}]\le4pw\le4w`.
:::

:::lemma_ "exercise-8.27" (parent := "fabl-chapter-8") (lean := "FABL.existsUnique_biasedMinusProbabilityPolynomial_eq") (uses := "remark-8.48") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.27.* For every $`\alpha\in(0,1)` and every nonconstant monotone
Boolean $`f`, prove there is a unique $`p\in(0,1)` such that
$$`
 \Pr_{\pi_p^{\otimes n}}[f=\mathrm{True}]=\alpha.
`
:::

:::definition "exercise-8.28" (parent := "fabl-chapter-8") (lean := "FABL.biasedProbabilityLevel, FABL.thresholdLowerParameter, FABL.thresholdUpperParameter, FABL.thresholdWidth, FABL.normalizedThresholdWidth, FABL.HasSharpThreshold, FABL.HasCoarseThreshold, FABL.exists_thresholdInterval_influence_eq, FABL.exists_thresholdInterval_probability_and_influence_le, FABL.exists_pos_le_along_strictMono_of_nonneg_of_not_tendsto_zero, FABL.HasCoarseThreshold.exists_boundedInfluence_subsequence") (uses := "definition-8.50, margulis-russo-formula-8.4") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.28.* Fix $`0<\epsilon<1/2`.  Let $`p_0,p_c,p_1` be the unique
parameters at which a monotone Boolean function has true-probability
$`\epsilon,1/2,1-\epsilon`, respectively.  Put
$`\sigma_c^2=4p_c(1-p_c)` and $`\delta=p_1-p_0`.  A sequence $`(f_n)` has a
sharp threshold when
$$`
 \frac{\delta(n)}{\sigma_c^2(n)}\longrightarrow0;
`
otherwise it has a coarse threshold.  Prove that in the coarse case there
are $`C<\infty`, an infinite subsequence $`n_i`, and parameters $`p(n_i)`
such that
$$`
 \epsilon<\Pr[f_{n_i}=\mathrm{True}]<1-\epsilon,
 \qquad
 \mathbf I[f_{n_i}^{(p(n_i))}]\le C.
`
:::

:::lemma_ "exercise-8.29" (parent := "fabl-chapter-8") (lean := "FABL.deriv_biasedMinusProbabilityPolynomial_ge_logistic, FABL.deriv_biasedMinusProbabilityPolynomial_ge_div_two_mul, FABL.deriv_log_biasedMinusProbabilityPolynomial_ge, FABL.weakThresholdLogRatio, FABL.weakThresholdLogRatio_monotoneOn, FABL.biasedMinusProbabilityPolynomial_le_half_mul_sqrt_div_critical, FABL.biasedMinusProbabilityPolynomial_le_epsilon_of_le_sq_mul_critical, FABL.deriv_neg_log_one_sub_biasedMinusProbabilityPolynomial_ge, FABL.weakUpperThresholdLogRatio, FABL.weakUpperThresholdLogRatio_monotoneOn, FABL.one_sub_biasedMinusProbabilityPolynomial_le_half_mul_sqrt_critical_div, FABL.one_sub_biasedMinusProbabilityPolynomial_le_epsilon, FABL.one_sub_biasedMinusProbabilityPolynomial_one_half_le_sqrt_critical_div_two, FABL.refinedThresholdLevel, FABL.refinedThresholdConstant, FABL.refinedThresholdCutoff, FABL.biasedMinusProbabilityPolynomial_le_refined_rpow, FABL.biasedMinusProbabilityPolynomial_le_epsilon_refined, FABL.deriv_neg_log_one_sub_probability_ge_endpoint, FABL.endpointThresholdLogRatio, FABL.endpointThresholdLogRatio_monotoneOn, FABL.biasedMinusProbabilityPolynomial_one_sub_ge_one_sub_sqrt") (uses := "margulis-russo-formula-8.4, theorem-2.39") (tags := "section-8-7, support, fidelity-exact-with-explicit-refined-constant")
*Exercise 8.29.* Let
$`F(p)=\Pr_{\pi_p^{\otimes n}}[f=-1]`, with $`F(p_c)=1/2` and
$`p_c\le1/2`.  Prove
$$`
 F'(p)\ge\frac{F(p)(1-F(p))}{p(1-p)}.
`
For $`p\le p_c`, deduce
$`F'(p)\ge F(p)/(2p)` and
$`(\ln F(p))'\ge1/(2p)`.  Hence for $`0\le p_0\le p_c`,
$$`
 F(p_0)\le\frac12\sqrt{p_0/p_c},
`
and $`p_0\le(2\epsilon)^2p_c` implies $`F(p_0)\le\epsilon`.  Prove the
stated $`\Theta(\tau)\epsilon^{1+\tau}` refinement, the symmetric upper
side conclusion at $`p_1=(1/(2\epsilon))^2p_c` when $`p_1\le1/2`, and
$$`
 F(1/2)\ge1-\sqrt{p_c/2},
 \qquad
 F(1-\delta)\ge1-\sqrt{\delta/2}
`
in the remaining endpoint cases.
:::

:::lemma_ "exercise-8.30" (parent := "fabl-chapter-8") (lean := "FABL.majorityThreeValue, FABL.composedMajoritySplit, FABL.composedMajority, FABL.composedMajority_monotone, FABL.composedMajority_isNonconstant, FABL.composedMajority_probability_formula, FABL.tendsto_composedMajority_probability_of_lt_half, FABL.tendsto_composedMajority_probability_of_half_lt, FABL.composedMajority_probability_one_half, FABL.criticalProbability_composedMajority, FABL.totalInfluence_composedMajority, FABL.composedMajorityInfluenceError, FABL.composedMajorityInfluenceError_eq, FABL.composedMajorityInfluenceError_mem_Icc, FABL.totalInfluence_composedMajority_eq_main_add_error, FABL.totalInfluence_composedMajority_lower, FABL.totalInfluence_composedMajority_upper, FABL.totalInfluence_composedMajority_isTheta_sqrt_dimension, FABL.composedMajorityArity, FABL.composedMajorityFamily, FABL.composedMajorityFamily_monotone, FABL.composedMajorityFamily_isNonconstant, FABL.normalizedThresholdWidth_composedMajority_eq_thresholdWidth, FABL.composedMajorityThresholdProbe, FABL.composedMajorityThresholdProbe_mem_Ioo, FABL.one_sub_composedMajorityThresholdProbe_mem_Ioo, FABL.epsilon_lt_composedMajorityThresholdProbe_sq, FABL.one_sub_two_mul_composedMajorityThresholdProbe, FABL.epsilon_mem_Ioo_half_of_mem_Ioo_quarter, FABL.eventually_composedMajority_normalizedThresholdWidth_gt, FABL.composedMajority_normalizedThresholdWidth_not_tendsto_zero, FABL.composedMajority_hasCoarseThreshold") (uses := "definition-8.50, example-8.49-majority") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.30.* For odd $`n\ge3`, set
$$`
 f_n(x)=\operatorname{Maj}_3
  (x_1,x_2,\operatorname{Maj}_{n-2}(x_3,\ldots,x_n)).
`
Prove that $`f_n` is monotone with $`p_c=1/2`, determine its limiting
true-probability curve, show
$`\mathbf I[f_n]=\Theta(\sqrt n)`, and prove that for
$`\epsilon<1/4` the family nevertheless has a coarse threshold.
:::

:::lemma_ "exercise-8.31" (parent := "fabl-chapter-8") (lean := "FABL.shapleySubsetPMF, FABL.shapleyF₂PMF, FABL.shapleySubsetPMF_apply_toReal, FABL.shapleyExpectation, FABL.shapleyExpectation_eq_uniform_cardinality_then_subset, FABL.shapleyValue, FABL.shapleyValue_eq_sum_pointIndicators, FABL.sum_shapleyValue, FABL.integral_bernoulliSubsetMass_eq_shapleyLayerWeight, FABL.bernoulliSubsetExpectation, FABL.integral_bernoulliSubsetExpectation_eq_shapleyExpectation, FABL.bernoulliMarginalContribution, FABL.shapleyValue_eq_integral_bernoulliMarginalContribution, FABL.bernoulliSubsetInfluence, FABL.bernoulliMarginalContribution_eq_influence_div, FABL.shapleyValue_eq_integral_normalizedInfluence, FABL.printed_shapley_four_integral_formula_false, FABL.maximalPathPrefix, FABL.maximalPathLayerPMF, FABL.uniformMaximalPathPointPMF, FABL.maximalPathLayerPMF_eq_uniformLayer, FABL.uniformMaximalPathPointPMF_eq_shapleySubsetPMF, FABL.shapleySubsetPMFOn, FABL.shapleySubsetMarginalPMF, FABL.shapleySubsetMarginalPMF_eq_shapleySubsetPMFOn, FABL.shapleySubsetMarginal_reindex_eq") (uses := "definition-8.40") (tags := "section-8-7, support, erratum, fidelity-corrected-false-printed-integral")
*Exercise 8.31.* Define $`\nu_n` on $`\mathbb F_2^n` equivalently by:
uniformly choosing a Hamming weight and then a string of that weight;
choosing a uniform maximal path and a uniform point on it; or choosing
$`p` uniformly from $`[0,1]` and then sampling from $`\pi_p^{\otimes n}`.
Prove the three laws agree and that nonempty marginals satisfy
$`x_J\sim\nu_J`.  Define
$$`
 \operatorname{Shap}_i[f]
 =\mathbb E_{x\sim\nu_n}
  [f(x^{i\mapsto1})-f(x^{i\mapsto0})].
`
Prove
$$`
 \sum_i\operatorname{Shap}_i[f]
 =f(1,\ldots,1)-f(0,\ldots,0),
`
and, for monotone $`f:\mathbb F_2^n\to\{0,1\}`, identify the continuous
marginal-contribution mixture
$$`
 \operatorname{Shap}_i[f]
 =\int_0^1
   \frac{\operatorname{Inf}_i[f^{(p)}]}{p(1-p)}\,dp,
`
where the integrand at the endpoints is represented by its continuous
marginal-contribution extension.  The printed formula
$`4\int_0^1\operatorname{Inf}_i[f^{(p)}],dp` is false: for a dictator it
equals $`2/3` while the Shapley value is $`1`.
:::

:::lemma_ "exercise-8.32" (parent := "fabl-chapter-8") (lean := "FABL.pmfComplexInner, FABL.pmfComplexMean, FABL.ComplexFourierSystem, FABL.ComplexFourierSystem.expansion, FABL.ComplexFourierSystem.coeff_eq_inner, FABL.ComplexFourierSystem.plancherel, FABL.ComplexFourierSystem.parseval, FABL.ComplexFourierSystem.mean_eq_coeff_zero, FABL.ComplexFourierSystem.covariance_eq_sum_coeff, FABL.ComplexFourierSystem.variance_eq_sum_coeff, FABL.abelian_plancherel, FABL.abelian_parseval, FABL.complexCovariance_eq_sum_fourierCoeff, FABL.complexVariance_eq_sum_fourierCoeff") (uses := "proposition-8.16") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.32.* Extend Sections 8.1 and 8.2 to complex-valued functions
with Hermitian inner product.  Prove
$$`
 \mathbb E[f]=\widehat f(0),
 \quad
 \mathbb E[|f|^2]=\sum_\alpha|\widehat f(\alpha)|^2,
 \quad
 \operatorname{Var}[f]=\sum_{\alpha\ne0}|\widehat f(\alpha)|^2,
`
$$`
 \langle f,g\rangle
 =\sum_\alpha\widehat f(\alpha)\overline{\widehat g(\alpha)},
 \quad
 \operatorname{Cov}[f,g]
 =\sum_{\alpha\ne0}
   \widehat f(\alpha)\overline{\widehat g(\alpha)}.
`
:::

:::lemma_ "exercise-8.33" (parent := "fabl-chapter-8") (lean := "FABL.pmfVectorExpectation, FABL.FiniteFourierBasis.vectorFourierCoeff, FABL.FiniteFourierBasis.vector_fourier_expansion, FABL.productVectorInner, FABL.FiniteFourierBasis.vector_parseval, FABL.vectorProductNoiseOperator, FABL.FiniteFourierBasis.vectorFourierCoeff_vectorProductNoiseOperator, FABL.productVectorNoiseStability, FABL.FiniteFourierBasis.productVectorNoiseStability_eq_sum, FABL.probabilitySimplexEmbedding, FABL.productNoiseAgreementProbability, FABL.simplexVectorNoiseStability, FABL.simplexVectorNoiseStability_eq_productVectorNoiseStability, FABL.simplexVectorNoiseStability_eq_agreementProbability") (uses := "proposition-8.16, proposition-8.28") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.33.* Let $`V` be a real inner-product space and
$`f,g:\Omega^n\to V`.  Define vector-valued Fourier coefficients and prove
$$`
 \langle f,g\rangle
 =\sum_\alpha
  \langle\widehat f(\alpha),\widehat g(\alpha)\rangle_V.
`
Embed a finite alphabet $`\Sigma` in its probability simplex.  For
$`f:\Omega^n\to\Sigma`, prove that the resulting vector-valued noise
stability is
$$`
 \operatorname{Stab}_\rho[f]
 =\Pr[f(x)=f(y)].
`
:::

:::lemma_ "exercise-8.34" (parent := "fabl-chapter-8") (lean := "FABL.IsProductLinearThreshold, FABL.selectProductInput, FABL.selectedScore_eq_midpoint_add_difference, FABL.isLinearThreshold_selectProductInput, FABL.printedSelectorAgreementAtZero, FABL.productBoolAgreementAtZero, FABL.printed_product_selector_coupling_false, FABL.selectorRetention, FABL.selectorRetention_mem_Icc, FABL.retentionCorrelation, FABL.retentionCorrelation_mem_Icc, FABL.selectorCoordinatePairPMF, FABL.productRetentionCoordinatePairPMF, FABL.selectorCoordinatePairPMF_eq_productRetention, FABL.productSelectorPairPMF, FABL.productRetentionPairPMF, FABL.productRetentionPairPMF_eq_coordinateProduct, FABL.productSelectorPairPMF_eq_productRetention, FABL.productSelectorPairPMF_retentionCorrelation, FABL.literalProductSelectorPairPMF, FABL.literalProductSelectorPairPMF_eq_productSelectorPairPMF, FABL.literalProductSelectorPairPMF_eq_productRetention, FABL.productResamplingNoiseSensitivity, FABL.productResamplingNoiseSensitivity_le_peres, FABL.productResamplingNoiseSensitivity_zero, FABL.productResamplingNoiseSensitivity_le_sqrt_two, FABL.productResamplingNoiseSensitivity_le_sqrt_two_full") (uses := "definition-8.26, peres-theorem") (tags := "section-8-7, support, erratum, fidelity-corrected-coupling")
*Exercise 8.34.* Define a linear threshold function on a general product
space as $`f=\operatorname{sgn}(\ell)` with $`\deg(\ell)\le1`.  Given two
independent samples $`\omega^{(+1)},\omega^{(-1)}\sim\pi^{\otimes n}`,
prove that $`x\mapsto f(\omega^{(x)})` is an ordinary binary LTF.

The printed coupling assertion with the same correlation parameter on both
sides is false under Definition 8.26.  A binary pair of correlation
$`\theta` uses the same selected sample with probability $`(1+\theta)/2`,
so the corrected product retention parameter is $`(1+\theta)/2`, not
$`\theta`.  Already for one uniform Boolean coordinate at $`\theta=0`, the
printed selector has agreement probability $`3/4` whereas the product pair
at retention zero has agreement probability $`1/2`.  After formalizing the
corrected coupling bridge, derive the corresponding reparameterized Peres
bound; the intended qualitative conclusion is
$$`
 \operatorname{NS}_\delta[f]\le O(\sqrt\delta),
 \qquad 0<\delta\le\frac12,
`
with a constant independent of $`n,f,\Omega,\pi`.
The corrected formal statement gives the explicit constant
$`\sqrt{3/2}` on this range and, by a universal probability bound, the
uniform estimate $`\operatorname{NS}_\delta[f]\le\sqrt2\sqrt\delta` for
the full interval $`0\le\delta\le1`.
:::

:::lemma_ "exercise-8.35" (parent := "fabl-chapter-8") (lean := "FABL.circleCharacterMulEquiv, FABL.circleCharacterAddEquiv, FABL.abelianDualAddEquiv, FABL.abelianDoubleDualAddEquiv") (uses := "definition-8.52, proposition-8.55, definition-8.56") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.35.* If
$`G\cong\mathbb Z_{m_1}\times\cdots\times\mathbb Z_{m_n}`, define
$$`
 \chi_\alpha(x)
 =\prod_{j=1}^n\exp(2\pi i\alpha_jx_j/m_j).
`
Prove these characters are distinct, form a Fourier basis of $`L^2(G)`, and
under pointwise multiplication form the dual group
$`\widehat G\cong G`.
:::

:::lemma_ "exercise-8.36" (parent := "fabl-chapter-8") (lean := "FABL.abelianConvolution_comm, FABL.abelianConvolution_assoc") (uses := "definition-8.59, theorem-8.60") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.36.* Prove that normalized convolution on a finite abelian group
is associative and commutative, and prove the convolution identity
$$`
 \widehat{f*g}(\alpha)=\widehat f(\alpha)\widehat g(\alpha).
`
:::

:::lemma_ "exercise-8.37" (parent := "fabl-chapter-8") (lean := "FABL.RandomizedDecisionTree.revealment, FABL.RandomizedDecisionTree.HasEqualQueryProbabilities, FABL.RandomizedDecisionTree.revealment_eq_averageCost_div, FABL.RandomizedDecisionTree.functionRevealment, FABL.FiniteDecisionTree.permuteCoordinatesAux, FABL.FiniteDecisionTree.permuteCoordinates, FABL.FiniteDecisionTree.queries_permuteCoordinates_iff, FABL.FiniteDecisionTree.computes_permuteCoordinates, FABL.FiniteDecisionTree.deterministicQueryProbability_permuteCoordinates, FABL.FiniteDecisionTree.deterministicAverageCost_permuteCoordinates, FABL.booleanFunctionSymmetryGroup, FABL.exists_booleanFunctionSymmetry_apply_eq, FABL.RandomizedDecisionTree.symmetrizedSeedLaw, FABL.RandomizedDecisionTree.pmfExpectation_symmetrizedSeedLaw, FABL.RandomizedDecisionTree.symmetrization, FABL.RandomizedDecisionTree.queryProbability_eq_seed_deterministicQueryProbability, FABL.RandomizedDecisionTree.symmetrization_averageCost, FABL.RandomizedDecisionTree.symmetrization_queryProbability, FABL.RandomizedDecisionTree.symmetryAverage_queryProbability_eq, FABL.RandomizedDecisionTree.symmetrization_hasEqualQueryProbabilities, FABL.RandomizedDecisionTree.symmetrization_queryProbability_eq_averageCost_div, FABL.RandomizedDecisionTree.symmetrization_revealment_eq_averageCost_div, FABL.RandomizedDecisionTree.revealment_nonneg, FABL.RandomizedDecisionTree.averageCost_zero_dimension, FABL.RandomizedDecisionTree.revealment_zero_dimension, FABL.RandomizedDecisionTree.averageComplexity_le_averageCost, FABL.RandomizedDecisionTree.functionRevealment_le_revealment, FABL.RandomizedDecisionTree.functionRevealment_nonneg, FABL.RandomizedDecisionTree.averageComplexity_zero_dimension, FABL.RandomizedDecisionTree.functionRevealment_zero_dimension, FABL.RandomizedDecisionTree.functionRevealment_eq_averageComplexity_div") (uses := "definition-8.62") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.37.* If $`f` is transitive-symmetric, symmetrize every randomized
tree computing it to obtain $`T'` with
$$`
 \Delta^{(\pi)}(T')=\Delta^{(\pi)}(T),
 \qquad
 \delta_i^{(\pi)}(T')=\Delta^{(\pi)}(f)/n.
`
Define revealment by
$`\delta^{(\pi)}(T)=\max_i\delta_i^{(\pi)}(T)` and minimize over trees
computing $`f`.  Prove for transitive-symmetric $`f`
$$`
 \delta^{(\pi)}(f)=\Delta^{(\pi)}(f)/n.
`
:::

:::lemma_ "exercise-8.38" (parent := "fabl-chapter-8") (lean := "FABL.recursiveMajorityRandomizedCostBound, FABL.recursiveMajorityAverageCostBound, FABL.recursiveMajorityRandomizedCostBound_succ, FABL.recursiveMajorityAverageCostBound_succ, FABL.recursiveMajorityThreeBlockEmbedding, FABL.recursiveMajorityThreeBlockCoordinates, FABL.recursiveMajorityThreeBlockCoordinates_disjoint, FABL.recursiveMajorityThreeBlockCoordinates_union, FABL.majorityThreePairValue, FABL.majorityThreePairValue_eq_majority, FABL.majorityThreePairValue_swap_second_third, FABL.majorityThreePairValue_rotate, FABL.majorityThreePairValue_permutation, FABL.majorityThreeContinuationTree, FABL.queryCount_majorityThreeContinuationTree, FABL.orderedMajorityThreeTree, FABL.queryCount_orderedMajorityThreeTree, FABL.recursiveMajorityThreeTreeInBlock, FABL.queryCount_recursiveMajorityThreeTreeInBlock, FABL.recursiveMajorityThreeTree, FABL.recursiveMajorityThreeTree_computes, FABL.queryCount_recursiveMajorityThreeTree_succ, FABL.recursiveMajorityThreeSeedLaw, FABL.recursiveMajorityThreeRandomizedTree, FABL.recursiveMajorityThreeRandomizedTree_inputCost_succ, FABL.recursiveMajorityThreeRandomizedTree_inputCost_le, FABL.recursiveMajorityThreeRandomizedTree_worstCaseCost_le, FABL.recursiveMajorityThreeBlocksEquiv, FABL.expect_recursiveMajorityThree_toReal_eq_zero, FABL.expect_recursiveMajorityThree_disagreement, FABL.recursiveMajorityThreeRandomizedTree_averageCost_eq_expect, FABL.expect_recursiveMajorityThree_pairCost, FABL.recursiveMajorityThreeRandomizedTree_averageCost_succ, FABL.recursiveMajorityThreeRandomizedTree_averageCost, FABL.majorityThreeCyclicFirst, FABL.majorityThreeCyclicSecond, FABL.majorityThreeCyclicThird, FABL.majorityThreeCyclicSecond_ne_first, FABL.majorityThreeCyclicThird_ne_first, FABL.majorityThreeCyclicThird_ne_second, FABL.majorityThreeCyclicTree, FABL.majorityThreeCyclicTree_computes, FABL.majorityThreeCyclicCompletionTree, FABL.depthTwoFinishDifferent, FABL.depthTwoFinishEqual, FABL.FiniteDecisionTree.queryCount_mapOutput, FABL.queryCount_depthTwoFinishDifferent, FABL.queryCount_depthTwoFinishEqual, FABL.depthTwoInitialCoordinate, FABL.depthTwoInitialCoordinates, FABL.depthTwoRemainingCoordinates, FABL.depthTwoInitial_union_remaining, FABL.depthTwoInitial_remaining_disjoint, FABL.depthTwoInitial_subset_block, FABL.depthTwoRemaining_subset_block, FABL.depthTwoInitialTree, FABL.depthTwoCompletionTree, FABL.depthTwoEvaluationTree, FABL.eval_depthTwoCompletionTree_known_initial, FABL.recursiveMajorityThree_one_block, FABL.recursiveMajorityThreeBlockCoordinates_union_ordered, FABL.depthTwoInterleavedTreeOrdered, FABL.depthTwoInterleavedTreeOrdered_computes, FABL.depthTwoTopFirst, FABL.depthTwoTopSecond, FABL.depthTwoTopThird, FABL.depthTwoTopFirst_ne_second, FABL.depthTwoTopFirst_ne_third, FABL.depthTwoTopSecond_ne_third, FABL.depthTwoLeafSeed, FABL.DepthTwoInterleavedSeed, FABL.depthTwoInterleavedTreeBySeed, FABL.depthTwoInterleavedTreeBySeed_computes, FABL.depthTwoInterleavedRandomizedTree, FABL.depthTwoCompletionModelCost, FABL.depthTwoEvaluationModelCost, FABL.queryCount_depthTwoCompletionTree, FABL.queryCount_depthTwoEvaluationTree, FABL.depthTwoBlockModelValue, FABL.depthTwoBlockModelValue_eq_majority, FABL.depthTwoInterleavedModelCostOrdered, FABL.queryCount_depthTwoInterleavedTreeOrdered, FABL.depthTwoInterleavedModelCost, FABL.queryCount_depthTwoInterleavedTreeBySeed, FABL.depthTwoInterleavedModelCostSum, FABL.depthTwoInterleavedModelCostSum_le_of_first_eq_one, FABL.depthTwoInterleavedModelCostSum_le_of_first_eq_neg_one, FABL.depthTwoInterleavedModelCostSum_le, FABL.card_depthTwoInterleavedSeed, FABL.depthTwoInterleavedRandomizedTree_inputCost, FABL.depthTwoInterleavedRandomizedTree_inputCost_le, FABL.depthTwoInterleavedRandomizedTree_worstCaseCost_le, FABL.randomizedDecisionTreeComplexity_recursiveMajority_three_two_le, FABL.five_seventy_one_div_eighty_one_lt_recursiveMajorityRandomizedCostBound_two, FABL.randomizedDecisionTreeComplexity_recursiveMajority_three_two_lt") (uses := "example-8.64") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.38.* Prove for recursive majority
$$`
 \operatorname{DT}(\operatorname{Maj}_3^{\otimes d})=3^d,
 \quad
 \operatorname{RDT}(\operatorname{Maj}_3^{\otimes d})\le(8/3)^d,
 \quad
 \Delta(\operatorname{Maj}_3^{\otimes d})\le(5/2)^d.
`
Also construct a randomized tree proving
$$`
 \operatorname{RDT}(\operatorname{Maj}_3^{\otimes2})<(8/3)^2.
`
:::

:::lemma_ "exercise-8.38-open-tail" (parent := "fabl-chapter-8") (uses := "exercise-8.38") (tags := "section-8-7, open-ended-exercise, statement-only, non-dependency")
The further request to optimize the numerical upper bound in Exercise 8.38
is open-ended and supplies no production assumption.
:::

:::lemma_ "exercise-8.39" (parent := "fabl-chapter-8") (lean := "FABL.orOnCoordinates, FABL.sequentialOrTree, FABL.sequentialOrTree_computes, FABL.sequentialOrTree_averageCost, FABL.FiniteDecisionTree.orAverageQueryCost_le_auxiliaryAverageCost, FABL.RandomizedDecisionTree.orAverageQueryCost_le_averageCost, FABL.one_sub_orCriticalProbability_pow, FABL.tendsto_nat_mul_orCriticalProbability") (uses := "example-8.65") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.39.* For every deterministic tree computing OR, prove
$$`
 \Delta^{(p)}(T)
 =p\cdot1+(1-p)p\cdot2+\cdots+(1-p)^{n-1}n
 =\frac{1-(1-p)^n}{p}.
`
Deduce the same minimum for $`\operatorname{OR}_n` and prove at criticality
$$`
 \Delta^{(p_c)}(\operatorname{OR}_n)
 \sim\frac{n}{2\ln2}.
`
:::

:::lemma_ "exercise-8.40" (parent := "fabl-chapter-8") (lean := "FABL.nandFunction, FABL.nandTree01, FABL.nandTree10, FABL.nandRandomizedTree, FABL.nandRandomizedTree_inputCost, FABL.nandRandomizedTree_inputCost_of_eq_one, FABL.nandRandomizedTree_inputCost_of_eq_neg_one, FABL.RandomizedDecisionTree.inputCost_nandAllTrue_eq_two, FABL.randomizedDecisionTreeComplexity_nand, FABL.recursiveNAND, FABL.deterministicDepth_recursiveNAND_le, FABL.recursiveNand_costs_one, FABL.recursiveNand_costs_two, FABL.nandGrowthRate, FABL.recursiveNand_conditionalCost_bounds, FABL.recursiveNand_maxCost_le, FABL.recursiveNandTree, FABL.recursiveNandRandomizedTree, FABL.recursiveNandTree_computes, FABL.recursiveNandFalseOutputCost, FABL.recursiveNandTrueOutputCost, FABL.recursiveNandFalseOutputCost_succ_le, FABL.recursiveNandTrueOutputCost_succ_le, FABL.recursiveNandRandomizedTree_worstCaseCost_le_growth, FABL.randomizedDecisionTreeComplexity_recursiveNAND_le, FABL.exercise8_40d_printed_false_label_is_wrong, FABL.exercise8_40g_coefficient_one_fails_at_depth_one, FABL.fourierDegree_recursiveNAND, FABL.deterministicDepth_recursiveNAND, FABL.iteratedTribesTwoTwo, FABL.recursiveNandEvenTribesCoordinateEquiv, FABL.recursiveNAND_even_eq_iteratedTribesTwoTwo") (uses := "definition-8.61") (tags := "section-8-7, support, erratum, fidelity-corrected-two-false-printed-claims")
*Exercise 8.40.* For recursive NAND prove, for even $`d`, the identity
$`\operatorname{NAND}^{\otimes d}=\operatorname{Tribes}_{2,2}^{\otimes d/2}`
and $`\operatorname{DT}(\operatorname{NAND}^{\otimes d})=2^d`.  Show
$`\operatorname{RDT}(\operatorname{NAND})=2`.  The printed part (d)
interchanges the truth labels: the unique false-output input necessarily
costs $`2`, while the random-order tree has true-output cost at most $`3/2`.
With this correction, deduce
$`\operatorname{RDT}(\operatorname{NAND}^{\otimes2})\le3`.  Construct
$`T_d` satisfying
$$`
 R_F(T_d)\le2R_T(T_{d-1}),
 \qquad
 R_T(T_d)\le R_F(T_{d-1})+\tfrac12R_T(T_{d-1}),
`
and hence, for $`n=2^d`, with
$`\lambda=(1+\sqrt{33})/4`, the valid explicit bound
$$`
 \operatorname{RDT}(\operatorname{NAND}^{\otimes d})
 \le\frac2\lambda\lambda^d
 \approx n^{0.754}.
`
The coefficient-one inequality printed in part (g) is already false at
$`d=1`, since $`\operatorname{RDT}(\operatorname{NAND})=2>\lambda`.
:::

:::theorem "exercise-8.41" (parent := "fabl-chapter-8") (lean := "FABL.totalInfluence_le_sqrt_deterministicDepth_of_monotone, FABL.monotoneDecisionTreeLearningDegree, FABL.lowDegreeFourierEstimatorProgram_of_monotone_deterministicDepth_failure_le_one_tenth") (uses := "os-inequality-8.6, corollary-3.32") (tags := "section-8-7, support, fidelity-exact-with-explicit-degree-cutoff")
*Exercise 8.41.* The class of monotone Boolean functions satisfying
$`\operatorname{DT}(f)\le k` is learnable from random examples to error
$`\epsilon` in time
$$`
 n^{O(\sqrt{k}/\epsilon)}.
`
:::

:::lemma_ "exercise-8.42" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.decisionTreeProcessPMF_map_input") (uses := "definition-8.70") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.42.* Prove that the completed input produced by the process in
Definition 8.70 has exactly the product law $`\pi^{\otimes n}`.
:::

:::lemma_ "exercise-8.43" (parent := "fabl-chapter-8") (lean := "FABL.one_add_average_logb_two_le_logb_two_add, FABL.FiniteDecisionTree.auxiliaryAverageCost_uniform_le_log_leafCount, FABL.FiniteDecisionTree.deterministicAverageCost_le_log_leafCount") (uses := "definition-8.62") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.43.* If a deterministic decision tree has $`s` leaves, prove
the average-query bound
$$`
 \Delta(T)\le\log_2s.
`
:::

:::lemma_ "exercise-8.44" (parent := "fabl-chapter-8") (lean := "FABL.maximumProductInfluence_ge_variance_div_averageComplexity, FABL.productTotalInfluence_ge_variance_div_functionRevealment") (uses := "osss-inequality-8.6, exercise-8.37") (tags := "section-8-7, support, fidelity-partial-external-degree-depth")
*Exercise 8.44.* Prove
$$`
 \operatorname{MaxInf}[f]
 \ge\frac{\operatorname{Var}[f]}{\Delta^{(\pi)}(f)},
 \qquad
 \mathbf I[f]
 \ge\frac{\operatorname{Var}[f]}{\delta^{(\pi)}(f)}.
`
On the binary cube, the further conclusion
$$`
 \operatorname{MaxInf}[f]
 \ge\frac{\operatorname{Var}[f]}{\deg(f)^3}
`
depends on the external Midrijānis theorem
$`\operatorname{DT}(f)\le\deg(f)^3`; the external prerequisite is recorded
without becoming an assumption of the production library.
:::

:::lemma_ "exercise-8.45" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.influence_le_structuralQueryProbability, FABL.RandomizedDecisionTree.influence_le_queryProbability, FABL.productInfluence_biased_eq_of_transitiveSymmetric_monotone, FABL.RandomizedDecisionTree.averageCost_ge_sqrt_variance_mul_card") (uses := "definition-8.62, osss-inequality-8.6") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.45.* For every randomized decision tree $`T` computing $`f`,
prove
$$`
 \operatorname{Inf}_i[f]\le\delta_i^{(\pi)}(T).
`
If $`f` is transitive-symmetric, deduce
$$`
 \Delta^{(\pi)}(f)\ge\sqrt{\operatorname{Var}[f]\,n}.
`
:::

:::lemma_ "exercise-8.46" (parent := "fabl-chapter-8") (lean := "FABL.FiniteDecisionTree.errorProbability, FABL.minimumSignProbability, FABL.FiniteDecisionTree.expected_child_error_le, FABL.FiniteDecisionTree.minimumSignProbability_le_error_leaf, FABL.FiniteDecisionTree.half_weightedInfluence_ge_minProbability_sub_error, FABL.PossiblyErroneousRandomizedTree, FABL.PossiblyErroneousRandomizedTree.errorProbability, FABL.PossiblyErroneousRandomizedTree.queryProbability, FABL.PossiblyErroneousRandomizedTree.half_weightedInfluence_ge_minProbability_sub_error, FABL.PossiblyErroneousRandomizedTree.minimumSignProbability_le_error_of_depth_zero, FABL.RandomizedDecisionTree.osss_up_to_two_from_error_induction, FABL.RandomizedDecisionTree.osss_of_variance_eq_one") (uses := "definition-8.70, osss-inequality-8.6") (tags := "section-8-7, support, fidelity-exact")
*Exercise 8.46.* Let
$`\operatorname{err}(T)=\Pr[T(x)\ne f(x)]`.  If a depth-$`k` tree queries
$`i` at its root and a random $`\pi`-edge is followed, producing a
distribution $`\mathcal T` of depth-at-most-$`k-1` trees, prove
$$`
 \operatorname{err}(\mathcal T)
 \le\operatorname{err}(T)+\frac12\operatorname{Inf}_i[f].
`
At depth zero prove
$$`
 \operatorname{err}(T)
 \ge\min\{\Pr[f=1],\Pr[f=-1]\}.
`
Deduce for every randomized tree
$$`
 \frac12\sum_i\delta_i^{(\pi)}(T)\operatorname{Inf}_i[f]
 \ge
 \min\{\Pr[f=1],\Pr[f=-1]\}-\operatorname{err}(T).
`
This gives exact OSSS for balanced $`f` and loses at most a factor $`2` in
general.
:::

:::lemma_ "exercise-8.47" (parent := "fabl-chapter-8") (lean := "FABL.osssCounterexampleAt, FABL.osssCounterexampleTree, FABL.osssCounterexampleRandomizedTreeAt, FABL.variance_osssCounterexampleAt, FABL.influence_osssCounterexampleAt_zero, FABL.influence_osssCounterexampleAt_one, FABL.influence_osssCounterexampleAt_two, FABL.osssCounterexample, FABL.osssCounterexample_violates_real_valued_extension, FABL.osssBookCounterexample, FABL.osssBookCounterexample_exact_ratio, FABL.osssCounterexample_exact_ratio, FABL.osssCounterexample_ratio_strictly_larger_than_book") (uses := "osss-inequality-8.6") (tags := "section-8-7, support, fidelity-exact-counterexample")
*Exercise 8.47.* Construct an explicit real-valued
$`f:\{-1,1\}^n\to\mathbb R` for which the Boolean-valued OSSS inequality
fails.  Refine the construction so that the ratio of its two sides is
$$`
 \sqrt{\frac{130+20\sqrt3}{157}}.
`
:::

:::lemma_ "exercise-8.47-open-tail" (parent := "fabl-chapter-8") (uses := "exercise-8.47") (tags := "section-8-7, open-question, statement-only, non-dependency")
Whether the ratio in Exercise 8.47 can be made still larger is an open-ended
question and supplies no production assumption.
:::

:::theorem "aaronson-ambainis-conjecture-8.7" (parent := "fabl-chapter-8") (uses := "definition-8.32") (tags := "section-8-7, open-conjecture, statement-only")
*Aaronson--Ambainis Conjecture (Aar08, AA11).* If
$`f:\{-1,1\}^n\to[-1,1]`, then
$$`
 \operatorname{MaxInf}[f]
 \ge \operatorname{poly}
   \left(\frac{\operatorname{Var}[f]}{\deg(f)}\right).
`
:::

:::theorem "randomized-decision-tree-square-root-note-8.7" (parent := "fabl-chapter-8") (uses := "definition-8.61") (tags := "section-8-7, external-dependency, statement-only")
The external results of Ben-Or--Linial and Tardos give
$$`
 \operatorname{RDT}(f)\ge\sqrt{\operatorname{DT}(f)}.
`
This bibliographic comparison is not used by any production proof.
:::

:::lemma_ "historical-notes-8.7" (parent := "fabl-chapter-8") (tags := "section-8-7, statement-only, non-dependency")
The notes record the historical development of product-space Fourier
analysis, biased threshold theory, finite-group harmonic analysis, randomized
decision trees, OS/OSSS, and the best known recursive-majority and
low-degree influence bounds.  These attributions and research-status remarks
supply no assumptions to the production library.
:::
