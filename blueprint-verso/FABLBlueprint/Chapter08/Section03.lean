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

#doc (Manual) "Orthogonal decomposition" =>

:::lemma_ "lemma-8.34" (parent := "fabl-chapter-8") (lean := "FABL.productInner_eq_project_inter_of_dependsOnly, FABL.projectOnCoordinates_projectOnCoordinates") (uses := "definition-8.17, remark-8.18") (tags := "section-8-3, fidelity-exact")
*Lemma 8.34.* Suppose $`f` depends only on coordinates $`I` and $`g`
depends only on coordinates $`J`.  Then
$$`
 \langle f,g\rangle
 =\left\langle
   f^{\subseteq I\cap J},
   g^{\subseteq I\cap J}
  \right\rangle.
`
:::

:::theorem "theorem-8.35" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.orthogonalComponent, FABL.FiniteFourierBasis.orthogonalComponent_dependsOnly, FABL.FiniteFourierBasis.sum_orthogonalComponent, FABL.FiniteFourierBasis.productInner_orthogonalComponent_eq_zero_of_not_subset, FABL.FiniteFourierBasis.productInner_orthogonalComponent_eq_zero_of_ssubset, FABL.FiniteFourierBasis.orthogonalComponent_pairwise_orthogonal, FABL.FiniteFourierBasis.sum_orthogonalComponent_subset, FABL.FiniteFourierBasis.orthogonalComponent_add, FABL.FiniteFourierBasis.orthogonalComponent_smul, FABL.IsOrthogonalDecomposition, FABL.FiniteFourierBasis.isOrthogonalDecomposition, FABL.FiniteFourierBasis.orthogonalDecomposition_unique, FABL.FiniteFourierBasis.orthogonalComponent_eq_mobius, FABL.orthogonalComponent_basis_independent") (uses := "definition-8.17, lemma-8.34") (tags := "section-8-3, fidelity-exact")
*Theorem 8.35.* Every $`f\in L^2(\Omega^n,\pi^{\otimes n})` has a unique
orthogonal decomposition
$$`
 f=\sum_{S\subseteq[n]}f^{=S}
`
such that $`f^{=S}` depends only on $`S` and is orthogonal to every function
depending on a proper subset of $`S`.  More precisely:

* if $`S\nsubseteq T` and $`g` depends only on $`T`, then
  $`\langle f^{=S},g\rangle=0`;
* $`S\ne T` implies $`\langle f^{=S},f^{=T}\rangle=0`;
* $`\sum_{S\subseteq T}f^{=S}=f^{\subseteq T}`;
* for fixed $`S`, the map $`f\mapsto f^{=S}` is linear;
* the explicit Möbius formula is
  $$`
   f^{=S}=\sum_{J\subseteq S}(-1)^{|S|-|J|}f^{\subseteq J}.
  `
:::

:::theorem "proposition-8.36" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.orthogonalComponent_eq_fourierComponentAtSupport, FABL.FiniteFourierBasis.fourierCoeff_orthogonalComponent") (uses := "theorem-8.35, proposition-8.19") (tags := "section-8-3, fidelity-exact")
*Proposition 8.36.* Relative to every product Fourier basis,
$$`
 f^{=S}
 =\sum_{\operatorname{supp}(\alpha)=S}
   \widehat f(\alpha)\phi_\alpha.
`
:::

:::lemma_ "example-8.37" (parent := "fabl-chapter-8") (lean := "FABL.threePointSingletonOrthogonalValue, FABL.threePointPairOrthogonalValue, FABL.threePointBothCIndicator_orthogonalComponent_empty, FABL.threePointBothCIndicator_orthogonalComponent_singleton, FABL.threePointBothCIndicator_orthogonalComponent_pair") (uses := "example-8.15, theorem-8.35") (tags := "section-8-3, fidelity-exact")
*Example 8.37.* For the point indicator of Example 8.15,
$`f^{=\varnothing}=1/9`.  For $`i\in\{1,2\}`,
$$`
 f^{=\{i\}}(x)=
 \begin{cases}2/9,&x_i=c,\\-1/9,&x_i\ne c,\end{cases}
`
and
$$`
 f^{=\{1,2\}}(x)=
 \begin{cases}
 4/9,&x_1=x_2=c,\\
 -2/9,&\text{exactly one coordinate is }c,\\
 1/9,&x_1,x_2\ne c.
 \end{cases}
`
:::

:::definition "definition-8.38" (parent := "fabl-chapter-8") (lean := "FABL.FiniteFourierBasis.orthogonalDegreePart, FABL.FiniteFourierBasis.orthogonalWeightAtDegree, FABL.FiniteFourierBasis.orthogonalLowDegreePart, FABL.FiniteFourierBasis.orthogonalWeightAboveDegree, FABL.FiniteFourierBasis.fourierCoeff_orthogonalDegreePart, FABL.FiniteFourierBasis.orthogonalWeightAtDegree_eq_sum_sq_fourierCoeff") (uses := "theorem-8.35") (tags := "section-8-3, fidelity-exact")
*Definition 8.38.* Define the degree layers and weights by
$$`
 f^{=k}=\sum_{|S|=k}f^{=S},
 \qquad
 W^k[f]=\|f^{=k}\|_2^2.
`
Also set
$$`
 f^{\le k}=\sum_{|S|\le k}f^{=S},
 \qquad
 W^{>k}[f]=\sum_{|S|>k}\|f^{=S}\|_2^2.
`
:::
