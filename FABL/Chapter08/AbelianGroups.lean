/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Fourier analysis on finite abelian groups

Book items: Definitions 8.51--8.52, Fact 8.53, Propositions 8.54--8.55,
Definitions 8.56--8.59, Theorem 8.60, and Exercises 8.32, 8.35, and 8.36.

The character basis, its cardinality, and finite-abelian duality are Mathlib's.  This module adds
only the book-facing normalized expectation, Fourier-coefficient, and convolution interfaces.
-/

open Complex Finset Function
open scoped BigOperators ComplexConjugate

@[expose] public section

namespace FABL

/-! ## Complex finite probability spaces -/

/-- O'Donnell, Definition 8.51: the complex function space on the `n`-fold power of a finite
abelian group.  Allowing `n = 0` is a harmless generalization. -/
abbrev AbelianL2 (G : Type*) (n : ℕ) := (Fin n → G) → ℂ

/-- The normalized complex inner product `⟨f,g⟩ = ᵓ[conj f · g]` on a finite type. -/
noncomputable def complexUniformInner {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) : ℂ :=
  RCLike.wInner RCLike.cWeight f g

/-- The uniform complex expectation. -/
noncomputable def complexMean {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) : ℂ :=
  Finset.univ.expect f

/-- Complex covariance with conjugation in the first argument. -/
noncomputable def complexCovariance {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) : ℂ :=
  complexUniformInner (fun x ↦ f x - complexMean f) (fun x ↦ g x - complexMean g)

/-- Complex variance, represented in the scalar field as `⟨f-ᵓf,f-ᵓf⟩`. -/
noncomputable def complexVariance {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) : ℂ :=
  complexCovariance f f

theorem complexUniformInner_eq_expect {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) :
    complexUniformInner f g = Finset.univ.expect (fun x ↦ conj (f x) * g x) := by
  rw [complexUniformInner, RCLike.wInner_cWeight_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp [RCLike.inner_apply, mul_comm]

/-- Exercise 8.32: `⟨f,f⟩` is the uniform second moment `𝔼[|f|²]`. -/
theorem complexUniformInner_self_eq_expect_absSq
    {Ω : Type*} [Fintype Ω] (f : Ω → ℂ) :
    complexUniformInner f f =
      Finset.univ.expect (fun x ↦ conj (f x) * f x) :=
  complexUniformInner_eq_expect f f

/-! ### Exercise 8.32 for an arbitrary finite probability space -/

/-- The complex `L²` inner product for a finite probability mass function. -/
noncomputable def pmfComplexInner {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (f g : Ω → ℂ) : ℂ :=
  ∑ x, (p x).toReal * (conj (f x) * g x)

/-- Expectation under a finite probability mass function. -/
noncomputable def pmfComplexMean {Ω : Type*} [Fintype Ω]
    (p : PMF Ω) (f : Ω → ℂ) : ℂ :=
  ∑ x, (p x).toReal * f x

/-- A finite complex Fourier system: a full-support law, an orthonormal basis, and a distinguished
constant basis vector.  Taking `Ω` to be a finite product and `p` its product law gives exactly the
setting of Exercise 8.32. -/
structure ComplexFourierSystem (Ω ι : Type*) [Fintype Ω] [Fintype ι] [DecidableEq ι] where
  /-- Probability law on the finite space. -/
  law : PMF Ω
  /-- The book assumes full support. -/
  fullSupport : ∀ x, law x ≠ 0
  /-- Chosen Fourier basis. -/
  basis : Module.Basis ι ℂ (Ω → ℂ)
  /-- Index of the constant basis vector. -/
  zeroIndex : ι
  /-- The distinguished vector is the constant-one function. -/
  basis_zero : basis zeroIndex = 1
  /-- Orthonormality for the probability-weighted inner product. -/
  orthonormal : ∀ i j, pmfComplexInner law (basis i) (basis j) =
    if i = j then 1 else 0

namespace ComplexFourierSystem

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- Fourier coefficients of a finite complex Fourier system. -/
noncomputable def coeff (F : ComplexFourierSystem Ω ι)
    (f : Ω → ℂ) (i : ι) : ℂ :=
  F.basis.repr f i

/-- Fourier expansion for a finite complex Fourier system. -/
theorem expansion (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) (x : Ω) :
    f x = ∑ i, F.coeff f i * F.basis i x := by
  have h := congrFun (F.basis.sum_repr f) x
  simpa [coeff, smul_eq_mul] using h.symm

omit [DecidableEq ι] in
private theorem pmfComplexInner_sum_right (p : PMF Ω) (f : Ω → ℂ)
    (a : ι → ℂ) (g : ι → Ω → ℂ) :
    pmfComplexInner p f (fun x ↦ ∑ i, a i * g i x) =
      ∑ i, a i * pmfComplexInner p f (g i) := by
  unfold pmfComplexInner
  calc
    (∑ x, (p x).toReal * (conj (f x) * ∑ i, a i * g i x)) =
        ∑ x, ∑ i, a i * ((p x).toReal * (conj (f x) * g i x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ x, a i * ((p x).toReal * (conj (f x) * g i x)) :=
      Finset.sum_comm
    _ = ∑ i, a i * ∑ x, (p x).toReal * (conj (f x) * g i x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

/-- Exercise 8.32: the algebraic basis coordinates are the weighted inner products with the
basis vectors. -/
theorem coeff_eq_inner (F : ComplexFourierSystem Ω ι)
    (f : Ω → ℂ) (i : ι) :
    F.coeff f i = pmfComplexInner F.law (F.basis i) f := by
  classical
  have hfun : f = fun x ↦ ∑ j, F.coeff f j * F.basis j x := by
    funext x
    exact F.expansion f x
  calc
    F.coeff f i = ∑ j, F.coeff f j * (if i = j then 1 else 0) := by simp
    _ = ∑ j, F.coeff f j * pmfComplexInner F.law (F.basis i) (F.basis j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [F.orthonormal]
    _ = pmfComplexInner F.law (F.basis i)
          (fun x ↦ ∑ j, F.coeff f j * F.basis j x) := by
      rw [pmfComplexInner_sum_right]
    _ = pmfComplexInner F.law (F.basis i) f := by rw [← hfun]

omit [DecidableEq ι] in
/-- Conjugate symmetry of the finite probability-weighted inner product. -/
theorem pmfComplexInner_conj_symm (p : PMF Ω) (f g : Ω → ℂ) :
    conj (pmfComplexInner p f g) = pmfComplexInner p g f := by
  unfold pmfComplexInner
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

omit [DecidableEq ι] in
private theorem pmfComplexInner_smul_right (p : PMF Ω) (f g : Ω → ℂ) (c : ℂ) :
    pmfComplexInner p f (c • g) = c * pmfComplexInner p f g := by
  unfold pmfComplexInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The reverse inner product with a basis vector is the conjugate Fourier coefficient. -/
theorem inner_basis_right (F : ComplexFourierSystem Ω ι)
    (f : Ω → ℂ) (i : ι) :
    pmfComplexInner F.law f (F.basis i) = conj (F.coeff f i) := by
  rw [F.coeff_eq_inner]
  exact (pmfComplexInner_conj_symm F.law (F.basis i) f).symm

/-- Exercise 8.32, Plancherel in full finite-probability generality. -/
theorem plancherel (F : ComplexFourierSystem Ω ι) (f g : Ω → ℂ) :
    pmfComplexInner F.law f g =
      ∑ i, conj (F.coeff f i) * F.coeff g i := by
  classical
  have hfun : g = fun x ↦ ∑ i, F.coeff g i * F.basis i x := by
    funext x
    exact F.expansion g x
  calc
    pmfComplexInner F.law f g =
        pmfComplexInner F.law f
          (fun x ↦ ∑ i, F.coeff g i * F.basis i x) := by rw [← hfun]
    _ = ∑ i, F.coeff g i * pmfComplexInner F.law f (F.basis i) := by
      rw [pmfComplexInner_sum_right]
    _ = ∑ i, conj (F.coeff f i) * F.coeff g i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [F.inner_basis_right]
      ring

/-- Exercise 8.32, Parseval/second moment in full finite-probability generality. -/
theorem parseval (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) :
    pmfComplexInner F.law f f =
      ∑ i, conj (F.coeff f i) * F.coeff f i :=
  F.plancherel f f

/-- Mean in a finite complex Fourier system. -/
noncomputable def mean (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) : ℂ :=
  pmfComplexMean F.law f

/-- Exercise 8.32: the mean is the coefficient of the constant basis vector. -/
theorem mean_eq_coeff_zero (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) :
    F.mean f = F.coeff f F.zeroIndex := by
  rw [F.coeff_eq_inner, F.basis_zero]
  unfold mean pmfComplexMean pmfComplexInner
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Fourier coefficients preserve subtraction in any complex Fourier system. -/
theorem coeff_sub (F : ComplexFourierSystem Ω ι)
    (f g : Ω → ℂ) (i : ι) :
    F.coeff (f - g) i = F.coeff f i - F.coeff g i := by
  simp [coeff]

/-- A constant has only the distinguished Fourier coefficient. -/
theorem coeff_const (F : ComplexFourierSystem Ω ι) (c : ℂ) (i : ι) :
    F.coeff (fun _ : Ω ↦ c) i = if i = F.zeroIndex then c else 0 := by
  rw [F.coeff_eq_inner]
  have hconst : (fun _ : Ω ↦ c) = c • F.basis F.zeroIndex := by
    funext x
    rw [F.basis_zero]
    simp
  rw [hconst, pmfComplexInner_smul_right, F.orthonormal]
  by_cases hi : i = F.zeroIndex <;> simp [hi]

/-- Centering deletes precisely the distinguished coefficient. -/
theorem coeff_centered (F : ComplexFourierSystem Ω ι)
    (f : Ω → ℂ) (i : ι) :
    F.coeff (fun x ↦ f x - F.mean f) i =
      if i = F.zeroIndex then 0 else F.coeff f i := by
  change F.coeff (f - fun _ ↦ F.mean f) i = _
  rw [F.coeff_sub, F.coeff_const]
  by_cases hi : i = F.zeroIndex
  · subst i
    simp [← F.mean_eq_coeff_zero]
  · simp [hi]

/-- Complex covariance in a finite Fourier system. -/
noncomputable def covariance (F : ComplexFourierSystem Ω ι)
    (f g : Ω → ℂ) : ℂ :=
  pmfComplexInner F.law (fun x ↦ f x - F.mean f) (fun x ↦ g x - F.mean g)

/-- Complex variance in a finite Fourier system. -/
noncomputable def variance (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) : ℂ :=
  F.covariance f f

/-- Exercise 8.32: covariance is the nonconstant part of the coefficient inner product. -/
theorem covariance_eq_sum_coeff (F : ComplexFourierSystem Ω ι)
    (f g : Ω → ℂ) :
    F.covariance f g =
      ∑ i with i ≠ F.zeroIndex, conj (F.coeff f i) * F.coeff g i := by
  classical
  rw [covariance, F.plancherel]
  simp_rw [F.coeff_centered]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = F.zeroIndex <;> simp [hi]

/-- Exercise 8.32: variance is the sum of squared magnitudes of nonconstant coefficients. -/
theorem variance_eq_sum_coeff (F : ComplexFourierSystem Ω ι) (f : Ω → ℂ) :
    F.variance f =
      ∑ i with i ≠ F.zeroIndex, conj (F.coeff f i) * F.coeff f i :=
  F.covariance_eq_sum_coeff f f

end ComplexFourierSystem

/-! ## Characters and their Fourier basis -/

/-- O'Donnell, Definition 8.52: a complex character of a finite abelian group. -/
abbrev AbelianCharacter (G : Type*) [AddCommGroup G] := AddChar G ℂ

/-- The dual group of a finite abelian group. -/
abbrev AbelianDual (G : Type*) [AddCommGroup G] := AddChar G ℂ

/-- O'Donnell, Fact 8.53: complex conjugation of a character is its inverse character. -/
def characterConj {G : Type*} [AddCommGroup G] (χ : AbelianCharacter G) :
    AbelianCharacter G :=
  χ⁻¹

@[simp] theorem characterConj_apply {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AbelianCharacter G) (x : G) :
    characterConj χ x = conj (χ x) := by
  rw [characterConj, AddChar.inv_apply', AddChar.inv_apply_eq_conj]

/-- O'Donnell, Fact 8.53: the pointwise product of a character with a conjugate character is a
character. -/
def characterMulConj {G : Type*} [AddCommGroup G]
    (φ χ : AbelianCharacter G) : AbelianCharacter G :=
  φ * characterConj χ

@[simp] theorem characterMulConj_apply {G : Type*} [AddCommGroup G] [Finite G]
    (φ χ : AbelianCharacter G) (x : G) :
    characterMulConj φ χ x = φ x * conj (χ x) := by
  rw [characterMulConj, AddChar.mul_apply, characterConj_apply]

/-- O'Donnell, Proposition 8.54: a character is trivial or has uniform expectation zero. -/
theorem character_eq_zero_or_expect_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AbelianCharacter G) :
    χ = 0 ∨ Finset.univ.expect (fun x ↦ χ x) = 0 := by
  by_cases hχ : χ = 0
  · exact Or.inl hχ
  · exact Or.inr (AddChar.expect_eq_zero_iff_ne_zero.2 hχ)

/-- The exact expectation formula strengthening Proposition 8.54. -/
theorem expect_character_eq_ite {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AbelianCharacter G) :
    Finset.univ.expect (fun x ↦ χ x) = if χ = 0 then 1 else 0 :=
  AddChar.expect_eq_ite χ

/-- O'Donnell, Proposition 8.55: all complex characters are orthonormal. -/
theorem characters_orthonormal {G : Type*} [AddCommGroup G] [Fintype G]
    (φ χ : AbelianCharacter G) :
    complexUniformInner φ χ = if φ = χ then 1 else 0 := by
  exact AddChar.wInner_cWeight_eq_boole φ χ

/-- The consequence in Proposition 8.55: there are at most `|G|` characters. -/
theorem card_abelianCharacter_le {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype.card (AbelianCharacter G) ≤ Fintype.card G :=
  AddChar.card_addChar_le G ℂ

/-- Exercise 8.35(a), in Mathlib's stronger classification-free form: a finite abelian group has
exactly `|G|` complex characters. -/
theorem card_abelianCharacter {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype.card (AbelianCharacter G) = Fintype.card G :=
  AddChar.card_eq

/-- The canonical character-indexed Fourier basis of `L²(G)`. -/
noncomputable def abelianFourierBasis (G : Type*) [AddCommGroup G] [Finite G] :
    Module.Basis (AbelianCharacter G) ℂ (G → ℂ) :=
  AddChar.complexBasis G

@[simp] theorem abelianFourierBasis_apply {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AbelianCharacter G) :
    abelianFourierBasis G χ = χ :=
  AddChar.complexBasis_apply χ

/-- The Fourier coefficient `f̂(χ) = ⟨χ,f⟩`. -/
noncomputable def abelianFourierCoeff {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AbelianCharacter G) : ℂ :=
  complexUniformInner χ f

/-- Coordinates in Mathlib's character basis are the normalized complex Fourier coefficients. -/
theorem abelianFourierBasis_repr_eq_fourierCoeff
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AbelianCharacter G) :
    (abelianFourierBasis G).repr f χ = abelianFourierCoeff f χ := by
  classical
  have hexp (x : G) :
      f x = ∑ ψ : AbelianCharacter G,
        (abelianFourierBasis G).repr f ψ * ψ x := by
    have h := congrFun ((abelianFourierBasis G).sum_repr f) x
    simpa [smul_eq_mul] using h.symm
  rw [abelianFourierCoeff, complexUniformInner_eq_expect]
  calc
    (abelianFourierBasis G).repr f χ =
        ∑ ψ : AbelianCharacter G,
          (abelianFourierBasis G).repr f ψ *
            (if χ = ψ then 1 else 0) := by simp
    _ = ∑ ψ : AbelianCharacter G,
          (abelianFourierBasis G).repr f ψ * complexUniformInner χ ψ := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [characters_orthonormal]
    _ = ∑ ψ : AbelianCharacter G,
          Finset.univ.expect (fun x ↦
            (abelianFourierBasis G).repr f ψ * (conj (χ x) * ψ x)) := by
      apply Finset.sum_congr rfl
      intro ψ _
      rw [complexUniformInner_eq_expect, Finset.mul_expect]
    _ = Finset.univ.expect (fun x ↦
          ∑ ψ : AbelianCharacter G,
            (abelianFourierBasis G).repr f ψ * (conj (χ x) * ψ x)) := by
      rw [Finset.expect_sum_comm]
    _ = Finset.univ.expect (fun x ↦ conj (χ x) * f x) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [hexp]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ψ _
      ring

/-- Complex Fourier expansion on a finite abelian group. -/
theorem abelian_fourier_expansion {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (x : G) :
    f x = ∑ χ : AbelianCharacter G, abelianFourierCoeff f χ * χ x := by
  classical
  calc
    f x = ∑ χ : AbelianCharacter G,
        (abelianFourierBasis G).repr f χ * χ x := by
      have h := congrFun ((abelianFourierBasis G).sum_repr f) x
      simpa [smul_eq_mul] using h.symm
    _ = ∑ χ : AbelianCharacter G, abelianFourierCoeff f χ * χ x := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [abelianFourierBasis_repr_eq_fourierCoeff]

/-- Exercise 8.32, Plancherel: the complex inner product is the coefficient-space inner
product, with conjugation in the first coefficient. -/
theorem abelian_plancherel {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    complexUniformInner f g =
      ∑ χ : AbelianCharacter G, conj (abelianFourierCoeff f χ) *
        abelianFourierCoeff g χ := by
  classical
  rw [complexUniformInner_eq_expect]
  calc
    Finset.univ.expect (fun x ↦ conj (f x) * g x) =
        Finset.univ.expect (fun x ↦
          conj (∑ χ : AbelianCharacter G, abelianFourierCoeff f χ * χ x) * g x) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [← abelian_fourier_expansion f x]
    _ = Finset.univ.expect (fun x ↦
          ∑ χ : AbelianCharacter G,
            conj (abelianFourierCoeff f χ) * (conj (χ x) * g x)) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro χ _
      rw [map_mul]
      ring
    _ = ∑ χ : AbelianCharacter G,
          Finset.univ.expect (fun x ↦
            conj (abelianFourierCoeff f χ) * (conj (χ x) * g x)) := by
      rw [Finset.expect_sum_comm]
    _ = ∑ χ : AbelianCharacter G,
          conj (abelianFourierCoeff f χ) * abelianFourierCoeff g χ := by
      apply Finset.sum_congr rfl
      intro χ _
      rw [← Finset.mul_expect]
      congr 1
      exact (complexUniformInner_eq_expect χ g).symm

/-- Fourier coefficients preserve subtraction. -/
theorem abelianFourierCoeff_sub {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (χ : AbelianCharacter G) :
    abelianFourierCoeff (f - g) χ =
      abelianFourierCoeff f χ - abelianFourierCoeff g χ := by
  rw [abelianFourierCoeff, abelianFourierCoeff, abelianFourierCoeff,
    complexUniformInner_eq_expect, complexUniformInner_eq_expect,
    complexUniformInner_eq_expect]
  change Finset.univ.expect (fun x ↦ conj (χ x) * (f x - g x)) = _
  rw [show (fun x ↦ conj (χ x) * (f x - g x)) =
      fun x ↦ conj (χ x) * f x - conj (χ x) * g x by
    funext x
    ring]
  rw [Finset.expect_sub_distrib]

/-- The Fourier coefficient of a constant is supported only on the trivial character. -/
theorem abelianFourierCoeff_const {G : Type*} [AddCommGroup G] [Fintype G]
    (c : ℂ) (χ : AbelianCharacter G) :
    abelianFourierCoeff (fun _ : G ↦ c) χ = if χ = 0 then c else 0 := by
  classical
  by_cases hχ : χ = 0
  · subst χ
    simp [abelianFourierCoeff, complexUniformInner_eq_expect]
  · have hortho : complexUniformInner χ (0 : AbelianCharacter G) = 0 := by
      rw [characters_orthonormal, if_neg hχ]
    rw [abelianFourierCoeff, complexUniformInner_eq_expect, if_neg hχ]
    calc
      Finset.univ.expect (fun x ↦ conj (χ x) * c) =
          Finset.univ.expect (fun x ↦ c * conj (χ x)) := by
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = c * Finset.univ.expect (fun x ↦ conj (χ x)) :=
        (Finset.mul_expect Finset.univ (fun x ↦ conj (χ x)) c).symm
      _ = c * complexUniformInner χ (0 : AbelianCharacter G) := by
        congr 1
        rw [complexUniformInner_eq_expect]
        apply Finset.expect_congr rfl
        intro x _
        simp
      _ = 0 := by rw [hortho, mul_zero]

/-- Exercise 8.32: the mean is the Fourier coefficient of the trivial character. -/
theorem complexMean_eq_abelianFourierCoeff_zero
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℂ) :
    complexMean f = abelianFourierCoeff f 0 := by
  rw [abelianFourierCoeff, complexUniformInner_eq_expect, complexMean]
  apply Finset.expect_congr rfl
  intro x _
  simp

/-- Centering deletes exactly the trivial Fourier coefficient. -/
theorem abelianFourierCoeff_centered
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AbelianCharacter G) :
    abelianFourierCoeff (fun x ↦ f x - complexMean f) χ =
      if χ = 0 then 0 else abelianFourierCoeff f χ := by
  classical
  change abelianFourierCoeff (f - fun _ ↦ complexMean f) χ = _
  rw [abelianFourierCoeff_sub, abelianFourierCoeff_const]
  by_cases hχ : χ = 0
  · subst χ
    simp [← complexMean_eq_abelianFourierCoeff_zero]
  · simp [hχ]

/-- Exercise 8.32, Parseval and the complex second-moment identity. -/
theorem abelian_parseval {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    complexUniformInner f f =
      ∑ χ : AbelianCharacter G,
        conj (abelianFourierCoeff f χ) * abelianFourierCoeff f χ := by
  exact abelian_plancherel f f

/-- Exercise 8.32: covariance is the nontrivial part of the coefficient inner product. -/
theorem complexCovariance_eq_sum_fourierCoeff
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    complexCovariance f g =
      ∑ χ : AbelianCharacter G with χ ≠ 0,
        conj (abelianFourierCoeff f χ) * abelianFourierCoeff g χ := by
  classical
  rw [complexCovariance, abelian_plancherel]
  simp_rw [abelianFourierCoeff_centered]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro χ _
  by_cases hχ : χ = 0 <;> simp [hχ]

/-- Exercise 8.32: variance is the sum of squared magnitudes of nontrivial coefficients. -/
theorem complexVariance_eq_sum_fourierCoeff
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    complexVariance f =
      ∑ χ : AbelianCharacter G with χ ≠ 0,
        conj (abelianFourierCoeff f χ) * abelianFourierCoeff f χ := by
  exact complexCovariance_eq_sum_fourierCoeff f f

/-! ## Cyclic groups and product characters -/

/-- O'Donnell, Definition 8.56: the standard character of `ZMod m` indexed by `j`.
Mathlib's `zmodAddEquiv` packages the root-of-unity construction and its injectivity. -/
noncomputable def zmodCharacter (m : ℕ) [NeZero m] (j : ZMod m) :
    AbelianCharacter (ZMod m) :=
  AddChar.zmodAddEquiv j

/-- Definition 8.56: distinct cyclic indices give distinct characters. -/
theorem zmodCharacter_injective (m : ℕ) [NeZero m] :
    Function.Injective (zmodCharacter m) :=
  AddChar.zmodAddEquiv.injective

/-- Definition 8.56 in exponential form on integer representatives. -/
theorem zmodCharacter_intCast (m : ℕ) [NeZero m] (j x : ℤ) :
    zmodCharacter m (j : ZMod m) (x : ZMod m) =
      Complex.exp ((2 * Real.pi * ((j : ℝ) * (x : ℝ) / (m : ℝ))) * Complex.I) := by
  rw [zmodCharacter, AddChar.zmodAddEquiv_apply]
  change ((AddChar.zmod m (j : ZMod m) (x : ZMod m) : Circle) : ℂ) = _
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The cyclic characters, indexed by `ZMod m`, form the Fourier basis of `L²(ZMod m)`. -/
noncomputable def zmodFourierBasis (m : ℕ) [NeZero m] :
    Module.Basis (ZMod m) ℂ (ZMod m → ℂ) :=
  (abelianFourierBasis (ZMod m)).reindex AddChar.zmodAddEquiv.symm.toEquiv

@[simp] theorem zmodFourierBasis_apply (m : ℕ) [NeZero m] (j : ZMod m) :
    zmodFourierBasis m j = zmodCharacter m j := by
  simp [zmodFourierBasis, zmodCharacter]

/-- O'Donnell, Definition 8.57: the product character of `(ZMod m)ⁿ` indexed by `α`. -/
noncomputable def zmodProductCharacter (m n : ℕ) [NeZero m]
    (α : Fin n → ZMod m) : AbelianCharacter (Fin n → ZMod m) where
  toFun x := ∏ i, zmodCharacter m (α i) (x i)
  map_zero_eq_one' := by
    simp only [Pi.zero_apply, AddChar.map_zero_eq_one, Finset.prod_const_one]
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul]
    exact Finset.prod_mul_distrib

@[simp] theorem zmodProductCharacter_apply (m n : ℕ) [NeZero m]
    (α : Fin n → ZMod m) (x : Fin n → ZMod m) :
    zmodProductCharacter m n α x = ∏ i, zmodCharacter m (α i) (x i) :=
  rfl

@[simp] theorem zmodProductCharacter_zero (m n : ℕ) [NeZero m] :
    zmodProductCharacter m n 0 = 0 := by
  ext x
  change (∏ i, zmodCharacter m (0 : ZMod m) (x i)) = (0 : AbelianCharacter (Fin n → ZMod m)) x
  have hzero : zmodCharacter m (0 : ZMod m) = 0 :=
    (AddChar.zmodAddEquiv (n := m)).map_zero
  simp only [hzero, AddChar.zero_apply, Finset.prod_const_one]

/-- The product-character indexing is an additive homomorphism; addition in the character group
is pointwise multiplication. -/
noncomputable def zmodProductCharacterHom (m n : ℕ) [NeZero m] :
    (Fin n → ZMod m) →+ AbelianCharacter (Fin n → ZMod m) where
  toFun := zmodProductCharacter m n
  map_zero' := zmodProductCharacter_zero m n
  map_add' α β := by
    ext x
    change (∏ i, zmodCharacter m (α i + β i) (x i)) =
      (∏ i, zmodCharacter m (α i) (x i)) *
        ∏ i, zmodCharacter m (β i) (x i)
    have hadd (i : Fin n) :
      zmodCharacter m (α i + β i) =
          zmodCharacter m (α i) + zmodCharacter m (β i) :=
      (AddChar.zmodAddEquiv (n := m)).map_add (α i) (β i)
    simp_rw [hadd, AddChar.add_apply]
    exact Finset.prod_mul_distrib

/-- Evaluation on a one-coordinate vector recovers the corresponding cyclic character. -/
theorem zmodProductCharacter_apply_single (m n : ℕ) [NeZero m]
    (α : Fin n → ZMod m) (i : Fin n) (y : ZMod m) :
    zmodProductCharacter m n α (Pi.single i y) = zmodCharacter m (α i) y := by
  classical
  rw [zmodProductCharacter_apply]
  simp only [Pi.single_apply]
  have hfactor (j : Fin n) :
      zmodCharacter m (α j) (if j = i then y else 0) =
        if j = i then zmodCharacter m (α j) y else 1 := by
    split_ifs <;> simp
  simp_rw [hfactor]
  exact Fintype.prod_ite_eq' i (fun j ↦ zmodCharacter m (α j) y)

/-- Definition 8.57: distinct multi-indices give distinct product characters. -/
theorem zmodProductCharacter_injective (m n : ℕ) [NeZero m] :
    Function.Injective (zmodProductCharacter m n) := by
  classical
  intro α β hαβ
  funext i
  apply zmodCharacter_injective m
  ext y
  have h := DFunLike.congr_fun hαβ (Pi.single i y)
  rw [zmodProductCharacter_apply_single, zmodProductCharacter_apply_single] at h
  exact h

/-- Every character of `(ZMod m)ⁿ` is a unique product character. -/
theorem zmodProductCharacter_bijective (m n : ℕ) [NeZero m] :
    Function.Bijective (zmodProductCharacter m n) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodProductCharacter_injective m n, ?_⟩
  exact AddChar.card_eq.symm

/-- Exercise 8.35 and Fact 8.58 for `(ZMod m)ⁿ`: product characters identify the group with its
dual group. -/
noncomputable def zmodProductCharacterAddEquiv (m n : ℕ) [NeZero m] :
    (Fin n → ZMod m) ≃+ AbelianDual (Fin n → ZMod m) :=
  AddEquiv.ofBijective (zmodProductCharacterHom m n) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, AddChar.card_eq.symm⟩
    intro α β h
    apply zmodProductCharacter_injective m n
    exact h)

/-- O'Donnell, Fact 8.58: multiplication of product characters adds their indices. -/
theorem zmodProductCharacter_add (m n : ℕ) [NeZero m]
    (α β : Fin n → ZMod m) :
    zmodProductCharacter m n (α + β) =
      zmodProductCharacter m n α * zmodProductCharacter m n β := by
  ext x
  change (∏ i, zmodCharacter m (α i + β i) (x i)) =
    (∏ i, zmodCharacter m (α i) (x i)) *
      ∏ i, zmodCharacter m (β i) (x i)
  have hadd (i : Fin n) :
      zmodCharacter m (α i + β i) =
        zmodCharacter m (α i) + zmodCharacter m (β i) :=
    (AddChar.zmodAddEquiv (n := m)).map_add (α i) (β i)
  simp_rw [hadd, AddChar.add_apply]
  exact Finset.prod_mul_distrib

/-- O'Donnell, Fact 8.58: conjugation/inversion negates a product-character index. -/
theorem zmodProductCharacter_neg (m n : ℕ) [NeZero m]
    (α : Fin n → ZMod m) :
    zmodProductCharacter m n (-α) = (zmodProductCharacter m n α)⁻¹ := by
  have h := (zmodProductCharacterHom m n).map_neg α
  change zmodProductCharacter m n (-α) = -(zmodProductCharacter m n α) at h
  exact h.trans (by
    ext x
    rfl)

/-- Definition 8.57: the product characters form the Fourier basis of `L²((ZMod m)ⁿ)`. -/
noncomputable def zmodProductFourierBasis (m n : ℕ) [NeZero m] :
    Module.Basis (Fin n → ZMod m) ℂ ((Fin n → ZMod m) → ℂ) :=
  (abelianFourierBasis (Fin n → ZMod m)).reindex
    (zmodProductCharacterAddEquiv m n).symm.toEquiv

@[simp] theorem zmodProductFourierBasis_apply (m n : ℕ) [NeZero m]
    (α : Fin n → ZMod m) :
    zmodProductFourierBasis m n α = zmodProductCharacter m n α := by
  rw [zmodProductFourierBasis, Module.Basis.reindex_apply,
    abelianFourierBasis_apply]
  rfl

/-! ## The dual of an arbitrary finite abelian group -/

/-- Mathlib's finite-abelian classification and roots-of-unity theorem identify the circle-valued
character group with the original group.  This is the classification step in Exercise 8.35. -/
noncomputable def circleCharacterMulEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    AddChar G Circle ≃* Multiplicative G := by
  let e₁ : AddChar G Circle ≃* (Multiplicative G →* Circle) :=
    AddChar.toMonoidHomMulEquiv
  let e₂ : (Multiplicative G →* Circle) ≃* (Multiplicative G →* Circleˣ) :=
    MonoidHom.toHomUnitsMulEquiv
  let e₃ : (Multiplicative G →* Circleˣ) ≃* Multiplicative G :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity
      (Multiplicative G) Circle).some
  exact e₁.trans (e₂.trans e₃)

/-- Exercise 8.35(b): the circle-valued dual group is noncanonically additively isomorphic to
`G`; addition of `AddChar`s is pointwise multiplication. -/
noncomputable def circleCharacterAddEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    AddChar G Circle ≃+ G where
  toFun χ := (circleCharacterMulEquiv G χ).toAdd
  invFun g := (circleCharacterMulEquiv G).symm (Multiplicative.ofAdd g)
  left_inv χ := by
    apply (circleCharacterMulEquiv G).injective
    simp
  right_inv g := by simp
  map_add' χ φ := by
    rw [← AddChar.mul_eq_add]
    exact congrArg Multiplicative.toAdd ((circleCharacterMulEquiv G).map_mul χ φ)

/-- Exercise 8.35(b): the complex character group `Ĝ` is noncanonically isomorphic to `G`.
Mathlib supplies the classification theorem; no finite-abelian classification is repeated here. -/
noncomputable def abelianDualAddEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    AbelianDual G ≃+ G :=
  AddChar.circleEquivComplex.symm.trans (circleCharacterAddEquiv G)

/-- The canonical finite Pontryagin double-dual equivalence. -/
noncomputable def abelianDoubleDualAddEquiv (G : Type*) [AddCommGroup G] [Finite G] :
    G ≃+ AbelianDual (AbelianDual G) :=
  AddChar.doubleDualEquiv

/-! ## Normalized convolution -/

/-- O'Donnell, Definition 8.59: normalized convolution on a finite abelian group.
The unnormalized sum is Mathlib's `DiscreteConvolution.addConvolution`. -/
noncomputable def abelianConvolution {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) : G → ℂ :=
  fun x ↦ (Fintype.card G : ℂ)⁻¹ *
    DiscreteConvolution.addConvolution (LinearMap.mul ℂ ℂ) f g x

/-- The expectation formula in Definition 8.59. -/
theorem abelianConvolution_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (x : G) :
    abelianConvolution f g x =
      Finset.univ.expect (fun y ↦ f y * g (x - y)) := by
  let e : G ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y ↦ ⟨(y, x - y), DiscreteConvolution.mem_addFiber.2 (by simp)⟩
      invFun := fun ab ↦ ab.1.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        intro ab
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact sub_eq_iff_eq_add'.2 (DiscreteConvolution.mem_addFiber.1 ab.2).symm }
  rw [abelianConvolution, Fintype.expect_eq_sum_div_card]
  change (Fintype.card G : ℂ)⁻¹ *
      (∑' ab : DiscreteConvolution.addFiber x, f ab.1.1 * g ab.1.2) =
    (∑ y, f y * g (x - y)) / Fintype.card G
  have hsum :
      (∑' ab : DiscreteConvolution.addFiber x, f ab.1.1 * g ab.1.2) =
        ∑ y, f y * g (x - y) := by
    rw [← e.tsum_eq, tsum_fintype]
    rfl
  rw [hsum, div_eq_inv_mul]

/-- Exercise 8.36: normalized convolution is commutative. -/
theorem abelianConvolution_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) :
    abelianConvolution f g = abelianConvolution g f := by
  unfold abelianConvolution
  rw [DiscreteConvolution.addConvolution_comm]
  intro x y
  exact mul_comm x y

/-- The second expectation formula in Definition 8.59. -/
theorem abelianConvolution_apply_swap {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (x : G) :
    abelianConvolution f g x =
      Finset.univ.expect (fun y ↦ f (x - y) * g y) := by
  calc
    abelianConvolution f g x = abelianConvolution g f x :=
      congrFun (abelianConvolution_comm f g) x
    _ = Finset.univ.expect (fun y ↦ g y * f (x - y)) :=
      abelianConvolution_apply g f x
    _ = Finset.univ.expect (fun y ↦ f (x - y) * g y) := by
      apply Finset.expect_congr rfl
      intro y _
      ring

/-- Exercise 8.36: normalized convolution is associative. -/
theorem abelianConvolution_assoc {G : Type*} [AddCommGroup G] [Fintype G]
    (f g h : G → ℂ) :
    abelianConvolution (abelianConvolution f g) h =
      abelianConvolution f (abelianConvolution g h) := by
  funext x
  rw [abelianConvolution_apply, abelianConvolution_apply]
  simp_rw [abelianConvolution_apply, Finset.expect_mul, Finset.mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  exact Fintype.expect_equiv (Equiv.subRight z)
    (fun y ↦ (f z * g (y - z)) * h (x - y))
    (fun w ↦ f z * (g w * h (x - z - w))) (by
      intro y
      change (f z * g (y - z)) * h (x - y) =
        f z * (g (y - z) * h (x - z - (y - z)))
      have hx : x - z - (y - z) = x - y := by abel
      rw [hx]
      ring)

/-- O'Donnell, Theorem 8.60 and Exercise 8.36: normalized convolution becomes pointwise
multiplication under the finite-abelian Fourier transform. -/
theorem abelianFourierCoeff_convolution
    {G : Type*} [AddCommGroup G] [Fintype G]
    (f g : G → ℂ) (χ : AbelianCharacter G) :
    abelianFourierCoeff (abelianConvolution f g) χ =
      abelianFourierCoeff f χ * abelianFourierCoeff g χ := by
  rw [abelianFourierCoeff, complexUniformInner_eq_expect]
  simp_rw [abelianConvolution_apply, Finset.mul_expect]
  rw [Finset.expect_comm]
  calc
    Finset.univ.expect (fun y ↦
        Finset.univ.expect (fun x ↦ conj (χ x) * (f y * g (x - y)))) =
      Finset.univ.expect (fun y ↦
        (conj (χ y) * f y) *
          Finset.univ.expect (fun z ↦ conj (χ z) * g z)) := by
      apply Finset.expect_congr rfl
      intro y _
      rw [Finset.mul_expect]
      exact Fintype.expect_equiv (Equiv.subRight y)
        (fun x ↦ conj (χ x) * (f y * g (x - y)))
        (fun z ↦ (conj (χ y) * f y) * (conj (χ z) * g z)) (by
          intro x
          change conj (χ x) * (f y * g (x - y)) =
            (conj (χ y) * f y) * (conj (χ (x - y)) * g (x - y))
          have hχ : χ x = χ y * χ (x - y) := by
            rw [← AddChar.map_add_eq_mul]
            congr 1
            abel
          rw [hχ, map_mul]
          ring)
    _ = Finset.univ.expect (fun y ↦ conj (χ y) * f y) *
        Finset.univ.expect (fun z ↦ conj (χ z) * g z) := by
      rw [Finset.expect_mul]
    _ = abelianFourierCoeff f χ * abelianFourierCoeff g χ := by
      rw [abelianFourierCoeff, abelianFourierCoeff,
        complexUniformInner_eq_expect, complexUniformInner_eq_expect]

end FABL
