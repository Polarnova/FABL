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

#doc (Manual) "Abelian groups" =>

:::definition "definition-8.51" (parent := "fabl-chapter-8") (lean := "FABL.AbelianL2, FABL.complexUniformInner, FABL.complexMean, FABL.complexCovariance, FABL.complexVariance, FABL.complexUniformInner_eq_expect, FABL.complexUniformInner_self_eq_expect_absSq") (tags := "section-8-5, fidelity-exact")
*Definition 8.51.* Let $`G` be a finite abelian group.  The complex function
space $`L^2(G^n)` uses the uniform law and Hermitian inner product
$$`
 \langle f,g\rangle
 =\mathbb E_{x\sim G^n}[f(x)\overline{g(x)}].
`
:::

:::definition "definition-8.52" (parent := "fabl-chapter-8") (lean := "FABL.AbelianCharacter, FABL.AbelianDual") (uses := "definition-8.51") (tags := "section-8-5, fidelity-exact")
*Definition 8.52.* A character is a homomorphism
$`\chi:G\to\mathbb C^\times`, so
$$`
 \chi(x+y)=\chi(x)\chi(y).
`
Since $`G` is finite, every value is a root of unity and
$`|\chi(x)|=1`.
:::

:::lemma_ "fact-8.53" (parent := "fabl-chapter-8") (lean := "FABL.characterConj, FABL.characterMulConj") (uses := "definition-8.52") (tags := "section-8-5, fidelity-exact")
*Fact 8.53.* If $`\chi` and $`\phi` are characters, then
$`\overline\chi` and the pointwise product $`\phi\chi` are characters.
:::

:::theorem "proposition-8.54" (parent := "fabl-chapter-8") (lean := "FABL.character_eq_zero_or_expect_eq_zero, FABL.expect_character_eq_ite") (uses := "definition-8.52") (tags := "section-8-5, fidelity-exact")
*Proposition 8.54.* Every character $`\chi` is either identically $`1` or
satisfies
$$`
 \mathbb E_{x\sim G}[\chi(x)]=0.
`
:::

:::theorem "proposition-8.55" (parent := "fabl-chapter-8") (lean := "FABL.characters_orthonormal, FABL.card_abelianCharacter_le, FABL.card_abelianCharacter, FABL.abelianFourierBasis") (uses := "fact-8.53, proposition-8.54") (tags := "section-8-5, fidelity-exact")
*Proposition 8.55.* All characters of $`G` are orthonormal.  Consequently
there are at most $`|G|=\dim L^2(G)` characters.
:::

:::definition "definition-8.56" (parent := "fabl-chapter-8") (lean := "FABL.zmodCharacter, FABL.zmodCharacter_injective, FABL.zmodCharacter_intCast, FABL.zmodFourierBasis") (uses := "proposition-8.55") (tags := "section-8-5, fidelity-exact")
*Definition 8.56.* Fix $`m\ge2` and
$`\omega=\exp(2\pi i/m)`.  For $`0\le j<m`, define a character of
$`\mathbb Z_m` by
$$`
 \chi_j(x)=\omega^{jx}.
`
These $`m` characters are distinct and form a Fourier basis of
$`L^2(\mathbb Z_m)`.
:::

:::definition "definition-8.57" (parent := "fabl-chapter-8") (lean := "FABL.zmodProductCharacter, FABL.zmodProductCharacterHom, FABL.zmodProductCharacter_apply_single, FABL.zmodProductCharacter_injective, FABL.zmodProductCharacter_bijective, FABL.zmodProductFourierBasis") (uses := "definition-8.56, proposition-8.13") (tags := "section-8-5, fidelity-exact")
*Definition 8.57.* For $`\alpha\in\mathbb N^n_{<m}`, define
$$`
 \chi_\alpha(x)=\prod_{j=1}^n\chi_{\alpha_j}(x_j).
`
These are all the characters of $`\mathbb Z_m^n` and form its complex
Fourier basis.
:::

:::lemma_ "fact-8.58" (parent := "fabl-chapter-8") (lean := "FABL.zmodProductCharacter_add, FABL.zmodProductCharacter_neg, FABL.zmodProductCharacterAddEquiv") (uses := "definition-8.57") (tags := "section-8-5, fidelity-exact")
*Fact 8.58.* The characters form the dual group under pointwise
multiplication:
$$`
 \chi_\alpha\chi_\beta=\chi_{\alpha+\beta},
 \qquad
 \chi_\alpha^{-1}=\overline{\chi_\alpha}=\chi_{-\alpha}.
`
:::

:::definition "definition-8.59" (parent := "fabl-chapter-8") (lean := "FABL.abelianConvolution, FABL.abelianConvolution_apply, FABL.abelianConvolution_apply_swap") (uses := "definition-8.51") (tags := "section-8-5, fidelity-exact")
*Definition 8.59.* For $`f,g\in L^2(G)`, normalized convolution is
$$`
 (f*g)(x)
 =\mathbb E_{y\sim G}[f(y)g(x-y)]
 =\mathbb E_{y\sim G}[f(x-y)g(y)].
`
:::

:::theorem "theorem-8.60" (parent := "fabl-chapter-8") (lean := "FABL.abelianFourierCoeff_convolution") (uses := "definition-8.52, definition-8.59") (tags := "section-8-5, fidelity-exact")
*Theorem 8.60.* Fourier transformation diagonalizes normalized convolution:
$$`
 \widehat{f*g}(\alpha)
 =\widehat f(\alpha)\widehat g(\alpha).
`
:::
