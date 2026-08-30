/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.GeneralizedFourierFormulas
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Orthogonal decomposition on finite product spaces

Book items: Lemma 8.34, Theorem 8.35, Proposition 8.36, Example 8.37,
Definition 8.38, and Exercises 8.14--8.22.

The book's basis-free orthogonal component is implemented through the exact-support component
already constructed for an arbitrary finite Fourier basis.  The Möbius formula below proves that
this representation is independent of the chosen basis: it is the alternating sum of the
probabilistic coordinate projections.
-/

open Finset
open scoped BigOperators

@[expose] public section

namespace FABL

/-! ## Exact-support orthogonal components -/

/-- O'Donnell's `f^{=S}`.  Proposition 8.36 identifies this exact-support Fourier sum with the
basis-free component characterized in Theorem 8.35. -/
noncomputable def FiniteFourierBasis.orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) : ProductL2 Ω n :=
  B.fourierComponentAtSupport f S

/-- Proposition 8.36: an orthogonal component is exactly the sum of the product-Fourier terms
whose multi-index has support `S`. -/
theorem FiniteFourierBasis.orthogonalComponent_eq_fourierComponentAtSupport
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent f S =
      ∑ a with multiIndexSupport B.zeroIndex a = S,
        B.fourierCoeff f a • B.productFunction a := by
  rfl

/-- The Fourier coefficient of `f^{=S}` is the coefficient of `f` exactly on support `S`. -/
theorem FiniteFourierBasis.fourierCoeff_orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) (a : MultiIndex n ι) :
    B.fourierCoeff (B.orthogonalComponent f S) a =
      if multiIndexSupport B.zeroIndex a = S then B.fourierCoeff f a else 0 := by
  exact B.fourierCoeff_fourierComponentAtSupport f S a

/-- Theorem 8.35(1): `f^{=S}` depends only on the coordinates in `S`. -/
theorem FiniteFourierBasis.orthogonalComponent_dependsOnly
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    DependsOnlyOnCoordinates (B.orthogonalComponent f S) S := by
  exact B.fourierComponentAtSupport_dependsOnly f S

/-- Theorem 8.35's decomposition equation. -/
theorem FiniteFourierBasis.sum_orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    ∑ S, B.orthogonalComponent f S = f := by
  exact B.sum_fourierComponentAtSupport f

/-! ## Intersections of coordinate projections -/

/-- Lemma 8.34: the inner product of an `I`-junta and a `J`-junta is already determined by
their projections onto `I ∩ J`. -/
theorem productInner_eq_project_inter_of_dependsOnly
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f g : ProductL2 Ω n} {I J : Finset (Fin n)}
    (hf : DependsOnlyOnCoordinates f I)
    (hg : DependsOnlyOnCoordinates g J) :
    productInner π n f g =
      productInner π n (projectOnCoordinates π (I ∩ J) f)
        (projectOnCoordinates π (I ∩ J) g) := by
  classical
  rw [B.plancherel, B.plancherel]
  apply Finset.sum_congr rfl
  intro a _
  rw [B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates]
  by_cases hI : multiIndexSupport B.zeroIndex a ⊆ I
  · by_cases hJ : multiIndexSupport B.zeroIndex a ⊆ J
    · have hIJ : multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
        intro i hi
        exact Finset.mem_inter.mpr ⟨hI hi, hJ hi⟩
      simp [hIJ]
    · have hzero : B.fourierCoeff g a = 0 :=
        B.fourierCoeff_eq_zero_of_dependsOnly hg hJ
      have hIJ : ¬multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
        intro h
        exact hJ (fun i hi ↦ (Finset.mem_inter.mp (h hi)).2)
      simp [hzero, hIJ]
  · have hzero : B.fourierCoeff f a = 0 :=
      B.fourierCoeff_eq_zero_of_dependsOnly hf hI
    have hIJ : ¬multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
      intro h
      exact hI (fun i hi ↦ (Finset.mem_inter.mp (h hi)).1)
    simp [hzero, hIJ]

/-- Nested coordinate projections satisfy the tower law. -/
theorem projectOnCoordinates_projectOnCoordinates
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (I J : Finset (Fin n)) (f : ProductL2 Ω n) :
    projectOnCoordinates π I (projectOnCoordinates π J f) =
      projectOnCoordinates π (I ∩ J) f := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates]
  by_cases hI : multiIndexSupport B.zeroIndex a ⊆ I
  · by_cases hJ : multiIndexSupport B.zeroIndex a ⊆ J
    · have hIJ : multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
        intro i hi
        exact Finset.mem_inter.mpr ⟨hI hi, hJ hi⟩
      simp [hI, hJ, hIJ]
    · have hIJ : ¬multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
        intro h
        exact hJ (fun i hi ↦ (Finset.mem_inter.mp (h hi)).2)
      simp [hI, hJ, hIJ]
  · have hIJ : ¬multiIndexSupport B.zeroIndex a ⊆ I ∩ J := by
      intro h
      exact hI (fun i hi ↦ (Finset.mem_inter.mp (h hi)).1)
    simp [hI, hIJ]

/-! ## The six properties and uniqueness -/

/-- Theorem 8.35(3), in its stronger useful form: `f^{=S}` is orthogonal to every function
depending on `T` whenever `S ⊈ T`. -/
theorem FiniteFourierBasis.productInner_orthogonalComponent_eq_zero_of_not_subset
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {S T : Finset (Fin n)}
    {g : ProductL2 Ω n} (hg : DependsOnlyOnCoordinates g T)
    (hST : ¬S ⊆ T) :
    productInner π n (B.orthogonalComponent f S) g = 0 := by
  classical
  rw [B.plancherel]
  apply Finset.sum_eq_zero
  intro a _
  rw [B.fourierCoeff_orthogonalComponent]
  by_cases ha : multiIndexSupport B.zeroIndex a = S
  · have haT : ¬multiIndexSupport B.zeroIndex a ⊆ T := by
      simpa [ha] using hST
    rw [if_pos ha, B.fourierCoeff_eq_zero_of_dependsOnly hg haT, mul_zero]
  · rw [if_neg ha, zero_mul]

/-- Theorem 8.35(2): strict lower-coordinate functions are orthogonal to `f^{=S}`. -/
theorem FiniteFourierBasis.productInner_orthogonalComponent_eq_zero_of_ssubset
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {S T : Finset (Fin n)}
    {g : ProductL2 Ω n} (hg : DependsOnlyOnCoordinates g T)
    (hTS : T ⊂ S) :
    productInner π n (B.orthogonalComponent f S) g = 0 :=
  B.productInner_orthogonalComponent_eq_zero_of_not_subset f hg
    (fun h ↦ hTS.ne (Finset.Subset.antisymm hTS.subset h))

/-- Theorem 8.35(4): distinct exact-support components are orthogonal. -/
theorem FiniteFourierBasis.orthogonalComponent_pairwise_orthogonal
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) {S T : Finset (Fin n)} (hST : S ≠ T) :
    productInner π n (B.orthogonalComponent f S)
      (B.orthogonalComponent g T) = 0 := by
  classical
  rw [B.plancherel]
  apply Finset.sum_eq_zero
  intro a _
  rw [B.fourierCoeff_orthogonalComponent,
    B.fourierCoeff_orthogonalComponent]
  by_cases haS : multiIndexSupport B.zeroIndex a = S
  · by_cases haT : multiIndexSupport B.zeroIndex a = T
    · exact (hST (haS.symm.trans haT)).elim
    · rw [if_pos haS, if_neg haT, mul_zero]
  · rw [if_neg haS, zero_mul]

/-- Fourier coefficients commute with a sum over an arbitrary finite index set. -/
theorem FiniteFourierBasis.fourierCoeff_finset_sum
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {κ : Type*} (s : Finset κ)
    (f : κ → ProductL2 Ω n) (a : MultiIndex n ι) :
    B.fourierCoeff (∑ k ∈ s, f k) a =
      ∑ k ∈ s, B.fourierCoeff (f k) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, B.fourierCoeff_add, ih]

/-- Exercise 8.14 / Theorem 8.35(5): the projection onto `T` is the sum of all exact-support
components indexed below `T`. -/
theorem FiniteFourierBasis.sum_orthogonalComponent_subset
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (T : Finset (Fin n)) :
    ∑ S ∈ T.powerset, B.orthogonalComponent f S =
      projectOnCoordinates π T f := by
  classical
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_projectOnCoordinates]
  rw [B.fourierCoeff_finset_sum]
  simp_rw [B.fourierCoeff_orthogonalComponent]
  by_cases ha : multiIndexSupport B.zeroIndex a ⊆ T
  · rw [if_pos ha]
    rw [Finset.sum_eq_single (multiIndexSupport B.zeroIndex a)]
    · simp
    · intro S hS hne
      simp [hne.symm]
    · simp [ha]
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro S hS
    have hne : multiIndexSupport B.zeroIndex a ≠ S := by
      intro h
      apply ha
      simpa [h] using (Finset.mem_powerset.mp hS)
    simp [hne]

/-- Theorem 8.35(6): exact-support decomposition is additive. -/
theorem FiniteFourierBasis.orthogonalComponent_add
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent (f + g) S =
      B.orthogonalComponent f S + B.orthogonalComponent g S := by
  apply B.fourierCoeff_injective
  funext a
  simp only [B.fourierCoeff_orthogonalComponent, B.fourierCoeff_add]
  split_ifs <;> simp

/-- Theorem 8.35(6): exact-support decomposition respects real scalars. -/
theorem FiniteFourierBasis.orthogonalComponent_smul
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (c : ℝ) (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent (c • f) S =
      c • B.orthogonalComponent f S := by
  apply B.fourierCoeff_injective
  funext a
  simp only [B.fourierCoeff_orthogonalComponent, B.fourierCoeff_smul]
  split_ifs <;> simp

/-- A family satisfies the two defining conditions in Theorem 8.35. -/
def IsOrthogonalDecomposition
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n)
    (component : Finset (Fin n) → ProductL2 Ω n) : Prop :=
  (∑ S, component S = f) ∧
    (∀ S, DependsOnlyOnCoordinates (component S) S) ∧
    ∀ S T, T ⊂ S → ∀ g,
      DependsOnlyOnCoordinates g T →
        productInner π n (component S) g = 0

/-- The canonical exact-support family satisfies the defining conditions of Theorem 8.35. -/
theorem FiniteFourierBasis.isOrthogonalDecomposition
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    IsOrthogonalDecomposition π f (B.orthogonalComponent f) := by
  refine ⟨B.sum_orthogonalComponent f, B.orthogonalComponent_dependsOnly f, ?_⟩
  intro S T hTS g hg
  exact B.productInner_orthogonalComponent_eq_zero_of_ssubset f hg hTS

/-- Theorem 8.35, uniqueness: every family satisfying the two defining conditions is the
exact-support family. -/
theorem FiniteFourierBasis.orthogonalDecomposition_unique
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n}
    {component : Finset (Fin n) → ProductL2 Ω n}
    (hcomponent : IsOrthogonalDecomposition π f component) :
    component = B.orthogonalComponent f := by
  classical
  have hsupport (T : Finset (Fin n)) (a : MultiIndex n ι)
      (haT : multiIndexSupport B.zeroIndex a ≠ T) :
      B.fourierCoeff (component T) a = 0 := by
    by_cases hsubset : multiIndexSupport B.zeroIndex a ⊆ T
    · have hstrict : multiIndexSupport B.zeroIndex a ⊂ T :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, haT⟩
      have horth := hcomponent.2.2
        T (multiIndexSupport B.zeroIndex a) hstrict
        (B.productFunction a) (B.productFunction_dependsOnly_support a)
      simpa [FiniteFourierBasis.fourierCoeff, productInner, pmfInner] using horth
    · exact B.fourierCoeff_eq_zero_of_dependsOnly (hcomponent.2.1 T) hsubset
  have hsum (a : MultiIndex n ι) :
      ∑ T, B.fourierCoeff (component T) a = B.fourierCoeff f a := by
    have h := congrArg (fun h : ProductL2 Ω n ↦ B.fourierCoeff h a)
      hcomponent.1
    simpa only [B.fourierCoeff_sum] using h
  funext S
  apply B.fourierCoeff_injective
  funext a
  by_cases ha : multiIndexSupport B.zeroIndex a = S
  · have hone : B.fourierCoeff (component S) a = B.fourierCoeff f a := by
      calc
        B.fourierCoeff (component S) a =
            ∑ T, B.fourierCoeff (component T) a := by
          symm
          apply Finset.sum_eq_single S
          · intro T _ hTS
            apply hsupport T a
            simpa [ha] using Ne.symm hTS
          · simp
        _ = B.fourierCoeff f a := hsum a
    rw [B.fourierCoeff_orthogonalComponent, if_pos ha]
    exact hone
  · rw [B.fourierCoeff_orthogonalComponent, if_neg ha]
    exact hsupport S a ha

/-! ## Boolean-lattice Möbius inversion -/

/-- The alternating coefficient on the Boolean interval `[A,S]` is one at the top and zero
otherwise.  This is the finite Boolean-lattice Möbius identity used in Theorem 8.35. -/
theorem sum_booleanMobius_interval
    {α : Type*} [DecidableEq α] (A S : Finset α) (hAS : A ⊆ S) :
    (∑ J ∈ S.powerset with A ⊆ J,
      (-1 : ℝ) ^ (S.card - J.card)) = if A = S then 1 else 0 := by
  classical
  have hbij :
      (∑ J ∈ S.powerset.filter (A ⊆ ·),
          (-1 : ℝ) ^ (S.card - J.card)) =
        ∑ U ∈ (S \ A).powerset, (-1 : ℝ) ^ U.card := by
    refine Finset.sum_bij (fun J _ ↦ S \ J) ?_ ?_ ?_ ?_
    · intro J hJ
      have hJ' := Finset.mem_filter.mp hJ
      apply Finset.mem_powerset.mpr
      intro x hx
      have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
      have hxJ : x ∉ J := (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_sdiff.mpr ⟨hxS, fun hxA ↦ hxJ (hJ'.2 hxA)⟩
    · intro J₁ hJ₁ J₂ hJ₂ hEq
      have hJ₁S : J₁ ⊆ S :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₁).1
      have hJ₂S : J₂ ⊆ S :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₂).1
      ext x
      by_cases hxS : x ∈ S
      · have hxEq : (x ∈ S \ J₁) ↔ (x ∈ S \ J₂) := by rw [hEq]
        simpa [hxS] using not_congr hxEq
      · exact iff_of_false (fun hx ↦ hxS (hJ₁S hx))
          (fun hx ↦ hxS (hJ₂S hx))
    · intro U hU
      have hUSub : U ⊆ S \ A := Finset.mem_powerset.mp hU
      have hUS : U ⊆ S := hUSub.trans Finset.sdiff_subset
      refine ⟨S \ U, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro x hxA
        exact Finset.mem_sdiff.mpr ⟨hAS hxA, fun hxU ↦
          (Finset.mem_sdiff.mp (hUSub hxU)).2 hxA⟩
      · ext x
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hxS, hxnot⟩
          by_contra hxU
          exact hxnot ⟨hxS, hxU⟩
        · intro hxU
          exact ⟨hUS hxU, fun hx ↦ hx.2 hxU⟩
    · intro J hJ
      have hJS : J ⊆ S :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1
      rw [Finset.card_sdiff_of_subset hJS]
  rw [hbij]
  have hz := Finset.sum_powerset_neg_one_pow_card
    (x := S \ A)
  have hr :
      (∑ U ∈ (S \ A).powerset, (-1 : ℝ) ^ U.card) =
        if S \ A = ∅ then 1 else 0 := by
    exact_mod_cast hz
  rw [hr]
  by_cases hEq : A = S
  · subst A
    simp
  · rw [if_neg hEq]
    have hne : S \ A ≠ ∅ := by
      intro h
      have hSA : S ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp h
      exact hEq (Finset.Subset.antisymm hAS hSA)
    rw [if_neg hne]

/-- The explicit inclusion-exclusion formula in the proof of Theorem 8.35:
`f^{=S} = ∑_{J ⊆ S} (-1)^{|S|-|J|} f^{⊆J}`. -/
theorem FiniteFourierBasis.orthogonalComponent_eq_mobius
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent f S =
      ∑ J ∈ S.powerset,
        ((-1 : ℝ) ^ (S.card - J.card)) • projectOnCoordinates π J f := by
  classical
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_orthogonalComponent,
    B.fourierCoeff_finset_sum]
  simp_rw [B.fourierCoeff_smul, B.fourierCoeff_projectOnCoordinates]
  let A := multiIndexSupport B.zeroIndex a
  by_cases hAS : A ⊆ S
  · have hinterval := sum_booleanMobius_interval A S hAS
    calc
      (if A = S then B.fourierCoeff f a else 0) =
          (if A = S then 1 else 0) * B.fourierCoeff f a := by
        split_ifs <;> simp
      _ = (∑ J ∈ S.powerset with A ⊆ J,
          (-1 : ℝ) ^ (S.card - J.card)) * B.fourierCoeff f a := by
        rw [hinterval]
      _ = ∑ J ∈ S.powerset with A ⊆ J,
          (-1 : ℝ) ^ (S.card - J.card) * B.fourierCoeff f a := by
        rw [Finset.sum_mul]
      _ = ∑ J ∈ S.powerset,
          (-1 : ℝ) ^ (S.card - J.card) *
            (if A ⊆ J then B.fourierCoeff f a else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro J _
        by_cases hAJ : A ⊆ J <;> simp [hAJ]
  · have hne : A ≠ S := fun h ↦ hAS (by simp [h])
    rw [if_neg hne]
    symm
    apply Finset.sum_eq_zero
    intro J hJ
    have hAJ : ¬A ⊆ J := by
      intro h
      exact hAS (h.trans (Finset.mem_powerset.mp hJ))
    simp [A, hAJ]

/-- The Möbius formula makes the orthogonal component independent of the auxiliary Fourier
basis used to construct the exact-support sum. -/
theorem orthogonalComponent_basis_independent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (B : FiniteFourierBasis Ω π ι) (C : FiniteFourierBasis Ω π κ)
    {n : ℕ} (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent f S = C.orthogonalComponent f S := by
  rw [B.orthogonalComponent_eq_mobius, C.orthogonalComponent_eq_mobius]

/-- Exercise 8.15: additivity also follows from uniqueness of the defining decomposition. -/
theorem FiniteFourierBasis.orthogonalComponent_add_of_uniqueness
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent (f + g) S =
      B.orthogonalComponent f S + B.orthogonalComponent g S := by
  let component : Finset (Fin n) → ProductL2 Ω n := fun T ↦
    B.orthogonalComponent f T + B.orthogonalComponent g T
  have hdecomp : IsOrthogonalDecomposition π (f + g) component := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [component, Finset.sum_add_distrib,
        B.sum_orthogonalComponent]
    · intro T x y hxy
      simp only [component, Pi.add_apply]
      rw [B.orthogonalComponent_dependsOnly f T hxy,
        B.orthogonalComponent_dependsOnly g T hxy]
    · intro T U hUT h hdepends
      change productInner π n
        (B.orthogonalComponent f T + B.orthogonalComponent g T) h = 0
      rw [show productInner π n
          (B.orthogonalComponent f T + B.orthogonalComponent g T) h =
          productInner π n (B.orthogonalComponent f T) h +
            productInner π n (B.orthogonalComponent g T) h by
        exact pmfInner_add_left _ _ _ _,
        B.productInner_orthogonalComponent_eq_zero_of_ssubset f hdepends hUT,
        B.productInner_orthogonalComponent_eq_zero_of_ssubset g hdepends hUT,
        zero_add]
  have hunique := B.orthogonalDecomposition_unique hdecomp
  exact (congrFun hunique S).symm

/-- Exercise 8.15: homogeneity also follows from uniqueness of the defining decomposition. -/
theorem FiniteFourierBasis.orthogonalComponent_smul_of_uniqueness
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (c : ℝ) (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent (c • f) S =
      c • B.orthogonalComponent f S := by
  let component : Finset (Fin n) → ProductL2 Ω n := fun T ↦
    c • B.orthogonalComponent f T
  have hdecomp : IsOrthogonalDecomposition π (c • f) component := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [component, ← Finset.smul_sum, B.sum_orthogonalComponent]
    · intro T x y hxy
      simp only [component, Pi.smul_apply]
      rw [B.orthogonalComponent_dependsOnly f T hxy]
    · intro T U hUT h hdepends
      change productInner π n (c • B.orthogonalComponent f T) h = 0
      rw [show productInner π n (c • B.orthogonalComponent f T) h =
          c * productInner π n (B.orthogonalComponent f T) h by
        exact pmfInner_smul_left _ _ _ _,
        B.productInner_orthogonalComponent_eq_zero_of_ssubset f hdepends hUT,
        mul_zero]
  have hunique := B.orthogonalDecomposition_unique hdecomp
  exact (congrFun hunique S).symm

/-! ## Projection, martingale, and degree consequences -/

/-- Exercise 8.16: projecting one exact-support component keeps it precisely when all of its
coordinates are retained. -/
theorem FiniteFourierBasis.projectOnCoordinates_orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S T : Finset (Fin n)) :
    projectOnCoordinates π T (B.orthogonalComponent f S) =
      if S ⊆ T then B.orthogonalComponent f S else 0 := by
  classical
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_orthogonalComponent, B.fourierCoeff_ite,
    B.fourierCoeff_zero]
  by_cases hsupport : multiIndexSupport B.zeroIndex a = S
  · by_cases hST : S ⊆ T
    · have haT : multiIndexSupport B.zeroIndex a ⊆ T := by simpa [hsupport]
      rw [if_pos haT, if_pos hsupport, if_pos hST,
        B.fourierCoeff_orthogonalComponent, if_pos hsupport]
    · have haT : ¬multiIndexSupport B.zeroIndex a ⊆ T := by simpa [hsupport]
      rw [if_neg haT, if_neg hST]
  · rw [if_neg hsupport]
    by_cases hST : S ⊆ T
    · rw [if_pos hST, B.fourierCoeff_orthogonalComponent, if_neg hsupport]
      simp
    · rw [if_neg hST]
      simp

/-- The first `t` coordinates, indexed as `{0, ..., t-1}`. -/
def firstCoordinates (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ i.val < t

@[simp] theorem firstCoordinates_zero (n : ℕ) : firstCoordinates n 0 = ∅ := by
  ext i
  simp [firstCoordinates]

@[simp] theorem firstCoordinates_dimension (n : ℕ) :
    firstCoordinates n n = Finset.univ := by
  ext i
  simp [firstCoordinates]

theorem firstCoordinates_mono {n s t : ℕ} (hst : s ≤ t) :
    firstCoordinates n s ⊆ firstCoordinates n t := by
  intro i hi
  simp only [firstCoordinates, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le hst

/-- Exercise 8.17(a): the finite Doob martingale obtained by revealing the first `t`
coordinates. -/
noncomputable def FiniteFourierBasis.orthogonalDoobMartingale
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (_B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (t : ℕ) : ProductL2 Ω n :=
  projectOnCoordinates π (firstCoordinates n t) f

/-- Exercise 8.17(a), conditional-expectation form: conditioning the time-`t` value on all
information available at an earlier time `s` returns the time-`s` value. -/
theorem FiniteFourierBasis.project_orthogonalDoobMartingale
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {s t : ℕ} (hst : s ≤ t) :
    projectOnCoordinates π (firstCoordinates n s)
        (B.orthogonalDoobMartingale f t) =
      B.orthogonalDoobMartingale f s := by
  rw [FiniteFourierBasis.orthogonalDoobMartingale,
    FiniteFourierBasis.orthogonalDoobMartingale,
    projectOnCoordinates_projectOnCoordinates B]
  congr 2
  exact Finset.inter_eq_left.mpr (firstCoordinates_mono hst)

/-- Exercise 8.17(b): the martingale difference when coordinate `t` is revealed. -/
noncomputable def FiniteFourierBasis.orthogonalDoobDifference
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (t : Fin n) : ProductL2 Ω n :=
  B.orthogonalDoobMartingale f (t.val + 1) -
    B.orthogonalDoobMartingale f t.val

/-- Exercise 8.17(b): a martingale difference has conditional mean zero given all previously
revealed coordinates. -/
theorem FiniteFourierBasis.project_orthogonalDoobDifference_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (t : Fin n) :
    projectOnCoordinates π (firstCoordinates n t.val)
      (B.orthogonalDoobDifference f t) = 0 := by
  rw [FiniteFourierBasis.orthogonalDoobDifference,
    show B.orthogonalDoobMartingale f (t.val + 1) -
        B.orthogonalDoobMartingale f t.val =
      B.orthogonalDoobMartingale f (t.val + 1) +
        (-1 : ℝ) • B.orthogonalDoobMartingale f t.val by
      module]
  rw [projectOnCoordinates_add, projectOnCoordinates_smul,
    B.project_orthogonalDoobMartingale f (Nat.le_succ t.val),
    B.project_orthogonalDoobMartingale f (le_refl t.val)]
  module

/-- Exercise 8.17(b): the martingale difference is the sum of precisely those components newly
revealed at time `t`. -/
theorem FiniteFourierBasis.orthogonalDoobDifference_eq_sum_components
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (t : Fin n) :
    B.orthogonalDoobDifference f t =
      ∑ S ∈ (firstCoordinates n (t.val + 1)).powerset with
        ¬S ⊆ firstCoordinates n t.val, B.orthogonalComponent f S := by
  classical
  apply B.fourierCoeff_injective
  funext a
  rw [FiniteFourierBasis.orthogonalDoobDifference,
    B.fourierCoeff_sub,
    FiniteFourierBasis.orthogonalDoobMartingale,
    FiniteFourierBasis.orthogonalDoobMartingale,
    B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_projectOnCoordinates,
    B.fourierCoeff_finset_sum]
  simp_rw [B.fourierCoeff_orthogonalComponent]
  let A := multiIndexSupport B.zeroIndex a
  let R := (firstCoordinates n (t.val + 1)).powerset.filter
    (fun S ↦ ¬S ⊆ firstCoordinates n t.val)
  have hmem_iff : A ∈ R ↔
      A ⊆ firstCoordinates n (t.val + 1) ∧
        ¬A ⊆ firstCoordinates n t.val := by
    simp [R]
  by_cases hmem : A ∈ R
  · have hnew := hmem_iff.mp hmem
    rw [if_pos hnew.1, if_neg hnew.2]
    simp only [sub_zero]
    rw [Finset.sum_eq_single A]
    · simp [A]
    · intro S hS hSA
      simp [A, Ne.symm hSA]
    · intro hnot
      exact (hnot hmem).elim
  · have hnew : ¬(A ⊆ firstCoordinates n (t.val + 1) ∧
        ¬A ⊆ firstCoordinates n t.val) := by
      simpa [hmem_iff] using hmem
    have hsumzero :
        (∑ S ∈ (firstCoordinates n (t.val + 1)).powerset with
          ¬S ⊆ firstCoordinates n t.val,
            if multiIndexSupport B.zeroIndex a = S then B.fourierCoeff f a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hSA : A ≠ S := by
        intro h
        apply hmem
        have hm := Finset.mem_filter.mp hS
        apply hmem_iff.mpr
        simpa [h] using ⟨Finset.mem_powerset.mp hm.1, hm.2⟩
      simp [A, hSA]
    rw [hsumzero]
    by_cases hlarge : A ⊆ firstCoordinates n (t.val + 1)
    · have hold : A ⊆ firstCoordinates n t.val := by
        by_contra h
        exact hnew ⟨hlarge, h⟩
      rw [if_pos hlarge, if_pos hold, sub_self]
    · have hold : ¬A ⊆ firstCoordinates n t.val := by
        intro h
        exact hlarge (h.trans (firstCoordinates_mono (Nat.le_succ t.val)))
      rw [if_neg hlarge, if_neg hold, sub_zero]

/-! ## Definition 8.38 and the direct formulas of Exercise 8.18 -/

/-- Definition 8.38: the degree-`k` part `f^{=k}`. -/
noncomputable def FiniteFourierBasis.orthogonalDegreePart
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) : ProductL2 Ω n :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card = k),
    B.orthogonalComponent f S

/-- Definition 8.38: the degree-`k` orthogonal weight. -/
noncomputable def FiniteFourierBasis.orthogonalWeightAtDegree
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) : ℝ :=
  productInner π n (B.orthogonalDegreePart f k) (B.orthogonalDegreePart f k)

/-- Definition 8.38: the part of degree at most `k`. -/
noncomputable def FiniteFourierBasis.orthogonalLowDegreePart
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) : ProductL2 Ω n :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ S.card ≤ k),
    B.orthogonalComponent f S

/-- Definition 8.38: the orthogonal weight strictly above degree `k`. -/
noncomputable def FiniteFourierBasis.orthogonalWeightAboveDegree
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ k < S.card),
    productInner π n (B.orthogonalComponent f S) (B.orthogonalComponent f S)

/-- The coefficient of the degree-`k` part is retained exactly at support order `k`. -/
theorem FiniteFourierBasis.fourierCoeff_orthogonalDegreePart
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) (a : MultiIndex n ι) :
    B.fourierCoeff (B.orthogonalDegreePart f k) a =
      if multiIndexOrder B.zeroIndex a = k then B.fourierCoeff f a else 0 := by
  classical
  rw [FiniteFourierBasis.orthogonalDegreePart, B.fourierCoeff_finset_sum]
  simp_rw [B.fourierCoeff_orthogonalComponent]
  let A := multiIndexSupport B.zeroIndex a
  by_cases horder : multiIndexOrder B.zeroIndex a = k
  · have hmem : A ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S ↦ S.card = k) := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ A, ?_⟩
      simpa [multiIndexOrder, A] using horder
    rw [if_pos horder, Finset.sum_eq_single A]
    · simp [A]
    · intro S hS hSA
      simp [A, Ne.symm hSA]
    · intro hnot
      exact (hnot hmem).elim
  · rw [if_neg horder]
    apply Finset.sum_eq_zero
    intro S hS
    have hSA : A ≠ S := by
      intro h
      apply horder
      have hcard := (Finset.mem_filter.mp hS).2
      simpa [multiIndexOrder, A, h] using hcard
    simp [A, hSA]

/-- Definition 8.38 in spectral form. -/
theorem FiniteFourierBasis.orthogonalWeightAtDegree_eq_sum_sq_fourierCoeff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) :
    B.orthogonalWeightAtDegree f k =
      ∑ a with multiIndexOrder B.zeroIndex a = k, B.fourierCoeff f a ^ 2 := by
  classical
  rw [FiniteFourierBasis.orthogonalWeightAtDegree, B.plancherel]
  simp_rw [B.fourierCoeff_orthogonalDegreePart]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : multiIndexOrder B.zeroIndex a = k <;> simp [ha, pow_two]

/-- Exercise 8.18, Plancherel grouped by exact supports. -/
theorem FiniteFourierBasis.productInner_eq_sum_orthogonalComponents
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f g : ProductL2 Ω n) :
    productInner π n f g =
      ∑ S, productInner π n (B.orthogonalComponent f S)
        (B.orthogonalComponent g S) := by
  classical
  rw [B.plancherel]
  simp_rw [B.plancherel, B.fourierCoeff_orthogonalComponent]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (multiIndexSupport B.zeroIndex a)]
  · simp
  · intro S _ hS
    simp [Ne.symm hS]
  · simp

/-- Exercise 8.18, influence as the energy of all components containing coordinate `i`. -/
theorem FiniteFourierBasis.productInfluence_eq_sum_orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (i : Fin n) :
    productInfluence π f i =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (i ∈ ·),
        productInner π n (B.orthogonalComponent f S)
          (B.orthogonalComponent f S) := by
  classical
  rw [B.productInfluence_eq_sum_sq_fourierCoeff]
  simp_rw [B.plancherel, B.fourierCoeff_orthogonalComponent]
  rw [Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hai : a i = B.zeroIndex
  · have hiSupport : i ∉ multiIndexSupport B.zeroIndex a := by
      simp [multiIndexSupport, hai]
    rw [if_neg (fun hne ↦ hne hai)]
    symm
    apply Finset.sum_eq_zero
    intro S hS
    have hmem : i ∈ S := (Finset.mem_filter.mp hS).2
    have hne : multiIndexSupport B.zeroIndex a ≠ S := fun h ↦
      hiSupport (h.symm ▸ hmem)
    simp [hne]
  · have hiSupport : i ∈ multiIndexSupport B.zeroIndex a := by
      simp [multiIndexSupport, hai]
    rw [if_pos hai]
    rw [Finset.sum_eq_single (multiIndexSupport B.zeroIndex a)]
    · simp [pow_two]
    · intro S hS hne
      simp [Ne.symm hne]
    · simp [hiSupport]

/-- Exercise 8.18, total influence grouped by degree. -/
theorem FiniteFourierBasis.productTotalInfluence_eq_sum_degree_mul_weight
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) :
    productTotalInfluence π f =
      ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * B.orthogonalWeightAtDegree f k := by
  classical
  rw [B.productTotalInfluence_eq_sum_order_mul_sq_fourierCoeff]
  simp_rw [B.orthogonalWeightAtDegree_eq_sum_sq_fourierCoeff,
    Finset.mul_sum]
  symm
  calc
    (∑ k ∈ Finset.range (n + 1),
        ∑ a with multiIndexOrder B.zeroIndex a = k,
          (k : ℝ) * B.fourierCoeff f a ^ 2) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ (Finset.univ : Finset (MultiIndex n ι)) with
            multiIndexOrder B.zeroIndex a = k,
              (multiIndexOrder B.zeroIndex a : ℝ) *
                B.fourierCoeff f a ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro a ha
      have horder := (Finset.mem_filter.mp ha).2
      rw [horder]
    _ = ∑ a ∈ (Finset.univ : Finset (MultiIndex n ι)),
          (multiIndexOrder B.zeroIndex a : ℝ) *
            B.fourierCoeff f a ^ 2 := by
      apply Finset.sum_fiberwise_of_maps_to
      intro a _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa [multiIndexOrder] using
        Finset.card_le_univ (multiIndexSupport B.zeroIndex a)
    _ = ∑ a, (multiIndexOrder B.zeroIndex a : ℝ) *
          B.fourierCoeff f a ^ 2 := by simp

/-- Exercise 8.18: product noise scales each exact-support component by `ρ^|S|`. -/
theorem FiniteFourierBasis.productNoiseOperator_orthogonalComponent
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    productNoiseOperator π ρ hρ (B.orthogonalComponent f S) =
      ρ ^ S.card • B.orthogonalComponent f S := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_productNoiseOperator,
    B.fourierCoeff_orthogonalComponent, B.fourierCoeff_smul]
  by_cases ha : multiIndexSupport B.zeroIndex a = S
  · rw [if_pos ha, B.fourierCoeff_orthogonalComponent, if_pos ha]
    congr 1
    simp [multiIndexOrder, ha]
  · rw [if_neg ha, B.fourierCoeff_orthogonalComponent, if_neg ha]
    simp

/-- Exercise 8.18: taking an exact-support component commutes with product noise. -/
theorem FiniteFourierBasis.orthogonalComponent_productNoiseOperator
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    B.orthogonalComponent (productNoiseOperator π ρ hρ f) S =
      ρ ^ S.card • B.orthogonalComponent f S := by
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_orthogonalComponent,
    B.fourierCoeff_productNoiseOperator,
    B.fourierCoeff_smul, B.fourierCoeff_orthogonalComponent]
  by_cases ha : multiIndexSupport B.zeroIndex a = S
  · simp [ha, multiIndexOrder]
  · simp [ha]

/-- Exercise 8.18, noise stability grouped by orthogonal degree weights. -/
theorem FiniteFourierBasis.productNoiseStability_eq_sum_degree_weight
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (f : ProductL2 Ω n) :
    productNoiseStability π ρ hρ f =
      ∑ k ∈ Finset.range (n + 1),
        ρ ^ k * B.orthogonalWeightAtDegree f k := by
  classical
  rw [B.productNoiseStability_eq_sum]
  simp_rw [B.orthogonalWeightAtDegree_eq_sum_sq_fourierCoeff,
    Finset.mul_sum]
  symm
  calc
    (∑ k ∈ Finset.range (n + 1),
        ∑ a with multiIndexOrder B.zeroIndex a = k,
          ρ ^ k * B.fourierCoeff f a ^ 2) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ a ∈ (Finset.univ : Finset (MultiIndex n ι)) with
            multiIndexOrder B.zeroIndex a = k,
              ρ ^ multiIndexOrder B.zeroIndex a *
                B.fourierCoeff f a ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro a ha
      have horder := (Finset.mem_filter.mp ha).2
      rw [horder]
    _ = ∑ a ∈ (Finset.univ : Finset (MultiIndex n ι)),
          ρ ^ multiIndexOrder B.zeroIndex a *
            B.fourierCoeff f a ^ 2 := by
      apply Finset.sum_fiberwise_of_maps_to
      intro a _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      simpa [multiIndexOrder] using
        Finset.card_le_univ (multiIndexSupport B.zeroIndex a)
    _ = ∑ a, ρ ^ multiIndexOrder B.zeroIndex a *
          B.fourierCoeff f a ^ 2 := by simp

/-! ## The `L∞` estimate of Exercise 8.19 -/

/-- The finite-product `L∞` norm used in Exercise 8.19. -/
noncomputable def productSupNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (f : ProductL2 Ω n) : ℝ :=
  (Finset.univ : Finset (Fin n → Ω)).sup' Finset.univ_nonempty fun x ↦ |f x|

/-- Every point evaluation is bounded by the finite-product supremum norm. -/
theorem abs_le_productSupNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (f : ProductL2 Ω n) (x : Fin n → Ω) :
    |f x| ≤ productSupNorm f := by
  exact Finset.le_sup' (fun y ↦ |f y|) (Finset.mem_univ x)

/-- Coordinate projection is a contraction for the finite-product supremum norm, pointwise. -/
theorem abs_projectOnCoordinates_le_productSupNorm
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (π : PMF Ω) {n : ℕ}
    (J : Finset (Fin n)) (f : ProductL2 Ω n) (x : Fin n → Ω) :
    |projectOnCoordinates π J f x| ≤ productSupNorm f := by
  unfold projectOnCoordinates
  apply abs_le.mpr
  constructor
  · calc
      -productSupNorm f =
          pmfExpectation (productProbabilityPMF π n)
            (fun _ ↦ -productSupNorm f) :=
        (pmfExpectation_const _ _).symm
      _ ≤ pmfExpectation (productProbabilityPMF π n)
          (fun y ↦ f (mergeOnCoordinates J x y)) := by
        apply pmfExpectation_mono
        intro y
        exact neg_le_of_abs_le
          (abs_le_productSupNorm f (mergeOnCoordinates J x y))
  · calc
      pmfExpectation (productProbabilityPMF π n)
          (fun y ↦ f (mergeOnCoordinates J x y)) ≤
          pmfExpectation (productProbabilityPMF π n)
            (fun _ ↦ productSupNorm f) := by
        apply pmfExpectation_mono
        intro y
        exact le_of_abs_le
          (abs_le_productSupNorm f (mergeOnCoordinates J x y))
      _ = productSupNorm f := pmfExpectation_const _ _

/-- Exercise 8.19, pointwise form: `|f^{=S}(x)| ≤ 2^|S| ‖f‖∞`. -/
theorem FiniteFourierBasis.abs_orthogonalComponent_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) (x : Fin n → Ω) :
    |B.orthogonalComponent f S x| ≤
      (2 : ℝ) ^ S.card * productSupNorm f := by
  rw [B.orthogonalComponent_eq_mobius]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    |∑ J ∈ S.powerset,
        (-1 : ℝ) ^ (S.card - J.card) * projectOnCoordinates π J f x| ≤
        ∑ J ∈ S.powerset,
          |(-1 : ℝ) ^ (S.card - J.card) *
            projectOnCoordinates π J f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ S.powerset, productSupNorm f := by
      apply Finset.sum_le_sum
      intro J hJ
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_projectOnCoordinates_le_productSupNorm π J f x
    _ = (2 : ℝ) ^ S.card * productSupNorm f := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
      norm_num

/-- Exercise 8.19 in norm form. -/
theorem FiniteFourierBasis.productSupNorm_orthogonalComponent_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    productSupNorm (B.orthogonalComponent f S) ≤
      (2 : ℝ) ^ S.card * productSupNorm f := by
  unfold productSupNorm
  apply Finset.sup'_le
  intro x _
  exact B.abs_orthogonalComponent_le f S x

/-! ## Restricting an exact-support component (Exercise 8.21) -/

/-- Fix coordinate `i` to `ω`, retaining the original coordinate type with `i` now dummy. -/
def restrictProductCoordinate
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) (i : Fin n) (ω : Ω) :
    ProductL2 Ω n :=
  fun x ↦ f (replaceCoordinate x i ω)

/-- Restricting a coordinate removes that coordinate from every possible dependency set. -/
theorem restrictProductCoordinate_dependsOnly
    {Ω : Type*} {n : ℕ} {f : ProductL2 Ω n}
    {S : Finset (Fin n)} (hf : DependsOnlyOnCoordinates f S)
    {i : Fin n} (ω : Ω) :
    DependsOnlyOnCoordinates (restrictProductCoordinate f i ω) (S.erase i) := by
  intro x y hxy
  apply hf
  intro j hjS
  by_cases hji : j = i
  · subst j
    simp [replaceCoordinate]
  · rw [replaceCoordinate, replaceCoordinate,
      Function.update_of_ne hji, Function.update_of_ne hji]
    exact hxy j (Finset.mem_erase.mpr ⟨hji, hjS⟩)

/-- Restriction at `i` commutes with rerandomizing a distinct coordinate `j`. -/
theorem coordinateProjection_restrictProductCoordinate
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : ProductL2 Ω n) {i j : Fin n} (hij : i ≠ j) (ω : Ω) :
    coordinateProjection π j (restrictProductCoordinate f i ω) =
      restrictProductCoordinate (coordinateProjection π j f) i ω := by
  funext x
  unfold coordinateProjection projectOnCoordinates restrictProductCoordinate
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext y
  congr 1
  funext k
  by_cases hki : k = i
  · subst k
    simp [replaceCoordinate, mergeOnCoordinates, hij]
  · by_cases hkj : k = j
    · subst k
      simp [replaceCoordinate, mergeOnCoordinates, hki]
    · simp [replaceCoordinate, mergeOnCoordinates, hki, hkj]

/-- Rerandomizing any coordinate in the exact support annihilates that component. -/
theorem FiniteFourierBasis.coordinateProjection_orthogonalComponent_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {S : Finset (Fin n)} {i : Fin n} (hiS : i ∈ S) :
    coordinateProjection π i (B.orthogonalComponent f S) = 0 := by
  rw [coordinateProjection, B.projectOnCoordinates_orthogonalComponent]
  rw [if_neg]
  intro hsubset
  exact (Finset.mem_erase.mp (hsubset hiS)).1 rfl

/-- Exercise 8.21: after fixing coordinate `i ∈ S`, the restriction of `f^{=S}` is itself the
exact-support component indexed by `S \ {i}`. -/
theorem FiniteFourierBasis.restrictProductCoordinate_orthogonalComponent_eq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {S : Finset (Fin n)} {i : Fin n}
    (_hiS : i ∈ S) (ω : Ω) :
    B.orthogonalComponent
        (restrictProductCoordinate (B.orthogonalComponent f S) i ω) (S.erase i) =
      restrictProductCoordinate (B.orthogonalComponent f S) i ω := by
  classical
  let g := restrictProductCoordinate (B.orthogonalComponent f S) i ω
  have hgdepends : DependsOnlyOnCoordinates g (S.erase i) :=
    restrictProductCoordinate_dependsOnly
      (B.orthogonalComponent_dependsOnly f S) ω
  have hcoordinate (j : Fin n) (hj : j ∈ S.erase i) :
      coordinateProjection π j g = 0 := by
    have hji : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
    rw [show g = restrictProductCoordinate (B.orthogonalComponent f S) i ω by rfl,
      coordinateProjection_restrictProductCoordinate π _ hji,
      B.coordinateProjection_orthogonalComponent_eq_zero f
        (Finset.mem_of_mem_erase hj)]
    rfl
  apply B.fourierCoeff_injective
  funext a
  rw [B.fourierCoeff_orthogonalComponent]
  by_cases ha : multiIndexSupport B.zeroIndex a = S.erase i
  · rw [if_pos ha]
  · rw [if_neg ha]
    by_cases hsubset : multiIndexSupport B.zeroIndex a ⊆ S.erase i
    · have hstrict : multiIndexSupport B.zeroIndex a ⊂ S.erase i :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, ha⟩
      have hnot : ¬S.erase i ⊆ multiIndexSupport B.zeroIndex a :=
        hstrict.not_subset
      obtain ⟨j, hjS, hjnot⟩ := Finset.not_subset.mp hnot
      have haj : a j = B.zeroIndex := by
        by_contra hne
        exact hjnot (by simp [multiIndexSupport, hne])
      have hzero := congrArg
        (fun h : ProductL2 Ω n ↦ B.fourierCoeff h a)
        (hcoordinate j hjS)
      rw [B.fourierCoeff_coordinateProjection, if_pos haj,
        B.fourierCoeff_zero] at hzero
      simpa [g] using hzero.symm
    · simpa [g] using
        (B.fourierCoeff_eq_zero_of_dependsOnly hgdepends hsubset).symm

/-- Exercise 8.21, mean-zero consequence: after restricting one coordinate of a component of
order at least two, the resulting function still has mean zero. -/
theorem FiniteFourierBasis.productMean_restrict_orthogonalComponent_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) {S : Finset (Fin n)} {i : Fin n}
    (hiS : i ∈ S) (hcard : 2 ≤ S.card) (ω : Ω) :
    productMean π
      (restrictProductCoordinate (B.orthogonalComponent f S) i ω) = 0 := by
  let g := restrictProductCoordinate (B.orthogonalComponent f S) i ω
  have hcomponent := B.restrictProductCoordinate_orthogonalComponent_eq f hiS ω
  have hnonempty : (S.erase i).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hcardErase : (S.erase i).card = S.card - 1 :=
      Finset.card_erase_of_mem hiS
    rw [h, Finset.card_empty] at hcardErase
    omega
  rw [← B.fourierCoeff_zeroMultiIndex]
  rw [← hcomponent, B.fourierCoeff_orthogonalComponent]
  have hsupport : multiIndexSupport B.zeroIndex (B.zeroMultiIndex n) = ∅ := by
    ext j
    simp [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex]
  rw [if_neg]
  simpa [hsupport] using Ne.symm hnonempty.ne_empty

/-! ## Coordinate symmetry -/

/-- Permute the coordinates of a product-space input. -/
def permuteProductInput
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    Fin n → Ω :=
  fun i ↦ x (σ i)

/-- Coordinate permutation is an equivalence of the product input space. -/
def permuteProductInputEquiv
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Ω) ≃ (Fin n → Ω) where
  toFun := permuteProductInput σ
  invFun := permuteProductInput σ.symm
  left_inv x := by
    funext i
    simp [permuteProductInput]
  right_inv x := by
    funext i
    simp [permuteProductInput]

/-- Pull a product-space function back along a coordinate permutation. -/
def permuteProductFunction
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ProductL2 Ω n) :
    ProductL2 Ω n :=
  fun x ↦ f (permuteProductInput σ x)

@[simp] theorem permuteProductFunction_symm_apply
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : ProductL2 Ω n) :
    permuteProductFunction σ (permuteProductFunction σ.symm f) = f := by
  funext x
  apply congrArg f
  funext i
  simp [permuteProductInput]

@[simp] theorem permuteProductFunction_apply_symm
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : ProductL2 Ω n) :
    permuteProductFunction σ.symm (permuteProductFunction σ f) = f := by
  funext x
  apply congrArg f
  funext i
  simp [permuteProductInput]

/-- The product probability mass is invariant under coordinate permutations. -/
theorem productProbabilityPMF_permuteProductInput
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (x : Fin n → Ω) :
    productProbabilityPMF π n (permuteProductInput σ x) =
      productProbabilityPMF π n x := by
  simp only [productProbabilityPMF_apply, permuteProductInput]
  exact σ.prod_comp Finset.univ (fun i ↦ π (x i)) (by simp)

/-- The weighted product inner product is invariant under simultaneously permuting both
functions' coordinates. -/
theorem productInner_permuteProductFunction
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f g : ProductL2 Ω n) :
    productInner π n (permuteProductFunction σ f) (permuteProductFunction σ g) =
      productInner π n f g := by
  classical
  unfold productInner pmfInner pmfExpectation permuteProductFunction
  apply Fintype.sum_equiv (permuteProductInputEquiv σ)
  intro x
  change ((productProbabilityPMF π n) x).toReal *
      (f (permuteProductInput σ x) * g (permuteProductInput σ x)) =
    ((productProbabilityPMF π n) (permuteProductInput σ x)).toReal *
      (f (permuteProductInput σ x) * g (permuteProductInput σ x))
  rw [productProbabilityPMF_permuteProductInput]

/-- Coordinate permutation transports dependence on `S` to dependence on `σ(S)`. -/
theorem permuteProductFunction_dependsOnly
    {Ω : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    {f : ProductL2 Ω n} {S : Finset (Fin n)}
    (hf : DependsOnlyOnCoordinates f S) :
    DependsOnlyOnCoordinates (permuteProductFunction σ f)
      (S.map σ.toEmbedding) := by
  intro x y hxy
  apply hf
  intro i hiS
  exact hxy (σ i) (Finset.mem_map.mpr ⟨i, hiS, rfl⟩)

/-- A function on a product space is symmetric when every coordinate permutation fixes it. -/
def IsProductSymmetric
    {Ω : Type*} {n : ℕ} (f : ProductL2 Ω n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permuteProductFunction σ f = f

/-- For a symmetric function, coordinate permutation transports its exact-support component
from `S` to `σ(S)`. -/
theorem FiniteFourierBasis.permuteProductFunction_orthogonalComponent_of_symmetric
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : IsProductSymmetric f)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    permuteProductFunction σ (B.orthogonalComponent f S) =
      B.orthogonalComponent f (S.map σ.toEmbedding) := by
  classical
  let component : Finset (Fin n) → ProductL2 Ω n := fun T ↦
    permuteProductFunction σ
      (B.orthogonalComponent f (σ.symm.finsetCongr T))
  have hdecomp : IsOrthogonalDecomposition π f component := by
    refine ⟨?_, ?_, ?_⟩
    · funext x
      simp only [component, Finset.sum_apply, permuteProductFunction]
      calc
        (∑ T, B.orthogonalComponent f (σ.symm.finsetCongr T)
            (permuteProductInput σ x)) =
            ∑ U, B.orthogonalComponent f U (permuteProductInput σ x) := by
          apply Fintype.sum_equiv σ.symm.finsetCongr
          intro T
          rfl
        _ = f (permuteProductInput σ x) :=
          by
            simpa only [Finset.sum_apply] using
              congrFun (B.sum_orthogonalComponent f) (permuteProductInput σ x)
        _ = f x := congrFun (hf σ) x
    · intro T
      have hdepends := permuteProductFunction_dependsOnly σ
        (B.orthogonalComponent_dependsOnly f (σ.symm.finsetCongr T))
      convert hdepends using 1
      ext i
      simp [Equiv.finsetCongr_apply]
    · intro T U hUT g hg
      let pulled := permuteProductFunction σ.symm g
      have hpulled : DependsOnlyOnCoordinates pulled
          (σ.symm.finsetCongr U) := by
        have h := permuteProductFunction_dependsOnly σ.symm hg
        simpa [pulled, Equiv.finsetCongr_apply] using h
      have hstrict : σ.symm.finsetCongr U ⊂ σ.symm.finsetCongr T := by
        simpa [Equiv.finsetCongr_apply] using
          (Finset.map_ssubset_map (f := σ.symm.toEmbedding)).2 hUT
      have horth :=
        B.productInner_orthogonalComponent_eq_zero_of_ssubset f hpulled hstrict
      have hinvariant := productInner_permuteProductFunction π σ
        (B.orthogonalComponent f (σ.symm.finsetCongr T)) pulled
      rw [permuteProductFunction_symm_apply, horth] at hinvariant
      exact hinvariant
  have hunique := B.orthogonalDecomposition_unique hdecomp
  have hvalue := congrFun hunique (S.map σ.toEmbedding)
  simpa [component, Equiv.finsetCongr_apply, Finset.map_map] using hvalue

/-- Equal-cardinality exact-support components of a symmetric function have equal squared
`L²` norm. -/
theorem FiniteFourierBasis.orthogonalComponent_energy_eq_of_symmetric_of_card_eq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : IsProductSymmetric f)
    {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    productInner π n (B.orthogonalComponent f S) (B.orthogonalComponent f S) =
      productInner π n (B.orthogonalComponent f T) (B.orthogonalComponent f T) := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq S T hcard
  have hinvariant := productInner_permuteProductFunction π σ
    (B.orthogonalComponent f S) (B.orthogonalComponent f S)
  rw [B.permuteProductFunction_orthogonalComponent_of_symmetric hf σ S,
    hσ] at hinvariant
  exact hinvariant.symm

/-- A multi-index has empty support exactly when it is the distinguished zero multi-index. -/
theorem FiniteFourierBasis.multiIndexSupport_eq_empty_iff
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ} (a : MultiIndex n ι) :
    multiIndexSupport B.zeroIndex a = ∅ ↔ a = B.zeroMultiIndex n := by
  constructor
  · intro h
    funext i
    change a i = B.zeroIndex
    by_contra hai
    have hi : i ∈ multiIndexSupport B.zeroIndex a := by
      simp [multiIndexSupport, hai]
    rw [h] at hi
    simp at hi
  · rintro rfl
    ext i
    simp [multiIndexSupport, FiniteFourierBasis.zeroMultiIndex]

/-- The squared `L²` energy of one exact-support component. -/
noncomputable def FiniteFourierBasis.orthogonalComponentEnergy
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) : ℝ :=
  productInner π n (B.orthogonalComponent f S) (B.orthogonalComponent f S)

theorem FiniteFourierBasis.orthogonalComponentEnergy_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    0 ≤ B.orthogonalComponentEnergy f S :=
  pmfInner_self_nonneg _ _

/-- The variance of a coordinate projection is the total energy of its nonempty exact-support
components. -/
theorem FiniteFourierBasis.productVariance_projectOnCoordinates_eq_sum_energy
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (S : Finset (Fin n)) :
    productVariance π (projectOnCoordinates π S f) =
      ∑ U ∈ S.powerset with U.Nonempty, B.orthogonalComponentEnergy f U := by
  classical
  rw [B.variance_eq_sum_sq_fourierCoeff]
  simp_rw [B.fourierCoeff_projectOnCoordinates]
  rw [Finset.sum_filter]
  unfold FiniteFourierBasis.orthogonalComponentEnergy
  simp_rw [B.plancherel, B.fourierCoeff_orthogonalComponent]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let A := multiIndexSupport B.zeroIndex a
  have hzero : a = B.zeroMultiIndex n ↔ A = ∅ := by
    simpa [A, eq_comm] using (B.multiIndexSupport_eq_empty_iff a).symm
  by_cases hAS : A ⊆ S
  · by_cases hA0 : A = ∅
    · have ha0 : a = B.zeroMultiIndex n := hzero.mpr hA0
      rw [if_neg (fun h ↦ h ha0)]
      symm
      apply Finset.sum_eq_zero
      intro U hU
      have hUne : U.Nonempty := (Finset.mem_filter.mp hU).2
      have hAU : A ≠ U := by simpa [hA0] using Ne.symm hUne.ne_empty
      simp [A, hAU]
    · have ha0 : a ≠ B.zeroMultiIndex n := fun h ↦ hA0 (hzero.mp h)
      rw [if_pos ha0, if_pos hAS]
      have hmem : A ∈ S.powerset.filter Finset.Nonempty := by
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hAS, Finset.nonempty_iff_ne_empty.mpr hA0⟩
      rw [Finset.sum_eq_single A]
      · simp [A, pow_two]
      · intro U hU hUA
        simp [A, Ne.symm hUA]
      · intro hnot
        exact (hnot hmem).elim
  · have hsumzero :
        (∑ U ∈ S.powerset with U.Nonempty,
          (if multiIndexSupport B.zeroIndex a = U then B.fourierCoeff f a else 0) *
            if multiIndexSupport B.zeroIndex a = U then B.fourierCoeff f a else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro U hU
      have hAU : A ≠ U := by
        intro h
        exact hAS (h.symm ▸ Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
      simp [A, hAU]
    rw [hsumzero]
    by_cases ha0 : a = B.zeroMultiIndex n
    · rw [if_neg (fun h ↦ h ha0)]
    · rw [if_pos ha0, if_neg hAS]
      norm_num

/-- The first `k` coordinates have cardinality `k` whenever `k ≤ n`. -/
theorem card_firstCoordinates {n k : ℕ} (hk : k ≤ n) :
    (firstCoordinates n k).card = k := by
  simp [firstCoordinates, Fin.card_filter_val_lt, Nat.min_eq_right hk]

/-- The common level energy used to count components of a symmetric function.  The zero level is
set to zero because variance omits the empty component. -/
noncomputable def FiniteFourierBasis.symmetricLevelEnergy
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) : ℝ :=
  if k = 0 then 0 else B.orthogonalComponentEnergy f (firstCoordinates n k)

theorem FiniteFourierBasis.symmetricLevelEnergy_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    (f : ProductL2 Ω n) (k : ℕ) :
    0 ≤ B.symmetricLevelEnergy f k := by
  unfold FiniteFourierBasis.symmetricLevelEnergy
  split_ifs
  · exact le_rfl
  · exact B.orthogonalComponentEnergy_nonneg f _

/-- For a symmetric function, the nonempty component-energy sum below `S` is the binomially
weighted sum of the common level energies. -/
theorem FiniteFourierBasis.sum_energy_powerset_eq_sum_choose_levelEnergy
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : IsProductSymmetric f)
    (S : Finset (Fin n)) :
    (∑ U ∈ S.powerset with U.Nonempty, B.orthogonalComponentEnergy f U) =
      ∑ k ∈ Finset.range (S.card + 1),
        (S.card.choose k : ℝ) * B.symmetricLevelEnergy f k := by
  classical
  calc
    (∑ U ∈ S.powerset with U.Nonempty, B.orthogonalComponentEnergy f U) =
        ∑ U ∈ S.powerset,
          if U.Nonempty then B.orthogonalComponentEnergy f U else 0 := by
      rw [Finset.sum_filter]
    _ = ∑ k ∈ Finset.range (S.card + 1),
        ∑ U ∈ S.powersetCard k,
          if U.Nonempty then B.orthogonalComponentEnergy f U else 0 := by
      rw [Finset.sum_powerset]
    _ = ∑ k ∈ Finset.range (S.card + 1),
        (S.card.choose k : ℝ) * B.symmetricLevelEnergy f k := by
      apply Finset.sum_congr rfl
      intro k hkRange
      have hkS : k ≤ S.card := by
        simpa [Finset.mem_range, Nat.lt_succ_iff] using hkRange
      have hcardSN : S.card ≤ n := by
        simpa using Finset.card_le_univ S
      have hkN : k ≤ n := hkS.trans hcardSN
      by_cases hk0 : k = 0
      · subst k
        simp [FiniteFourierBasis.symmetricLevelEnergy]
      · have hrepresentative : (firstCoordinates n k).card = k :=
          card_firstCoordinates hkN
        calc
          (∑ U ∈ S.powersetCard k,
              if U.Nonempty then B.orthogonalComponentEnergy f U else 0) =
              ∑ _U ∈ S.powersetCard k,
                B.orthogonalComponentEnergy f (firstCoordinates n k) := by
            apply Finset.sum_congr rfl
            intro U hU
            have hcardU : U.card = k := (Finset.mem_powersetCard.mp hU).2
            have hUne : U.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro h
              rw [h, Finset.card_empty] at hcardU
              exact hk0 hcardU.symm
            rw [if_pos hUne]
            exact B.orthogonalComponent_energy_eq_of_symmetric_of_card_eq hf
              (hcardU.trans hrepresentative.symm)
          _ = (S.card.choose k : ℝ) *
              B.orthogonalComponentEnergy f (firstCoordinates n k) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
          _ = (S.card.choose k : ℝ) * B.symmetricLevelEnergy f k := by
            rw [FiniteFourierBasis.symmetricLevelEnergy, if_neg hk0]

/-- The elementary binomial inequality behind Exercise 8.22. -/
theorem mul_choose_le_mul_choose_of_le
    {s t k : ℕ} (hst : s ≤ t) (hk : 0 < k) :
    t * s.choose k ≤ s * t.choose k := by
  by_cases hks : k ≤ s
  · have hs : 0 < s := hk.trans_le hks
    have ht : 0 < t := hs.trans_le hst
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hst' : s' ≤ t' := by omega
    have hchoose : s'.choose k' ≤ t'.choose k' :=
      Nat.choose_le_choose k' hst'
    apply Nat.le_of_mul_le_mul_right (c := k' + 1) ?_ (Nat.succ_pos k')
    calc
      (((t' + 1) * (s' + 1).choose (k' + 1)) * (k' + 1)) =
          (t' + 1) * ((s' + 1) * s'.choose k') := by
        rw [Nat.add_one_mul_choose_eq]
        ac_rfl
      _ ≤ (t' + 1) * ((s' + 1) * t'.choose k') :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose)
      _ = ((s' + 1) * (t' + 1).choose (k' + 1)) * (k' + 1) := by
        calc
          (t' + 1) * ((s' + 1) * t'.choose k') =
              (s' + 1) * ((t' + 1) * t'.choose k') := by ac_rfl
          _ = (s' + 1) *
              ((t' + 1).choose (k' + 1) * (k' + 1)) := by
            rw [Nat.add_one_mul_choose_eq]
          _ = ((s' + 1) * (t' + 1).choose (k' + 1)) * (k' + 1) := by
            ac_rfl
  · have hlt : s < k := Nat.lt_of_not_ge hks
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Exercise 8.22: for a symmetric function, normalized projected variance is monotone with
the size of the revealed coordinate set. -/
theorem FiniteFourierBasis.normalized_projectedVariance_mono_of_symmetric
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {π : PMF Ω}
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : FiniteFourierBasis Ω π ι) {n : ℕ}
    {f : ProductL2 Ω n} (hf : IsProductSymmetric f)
    {S T : Finset (Fin n)} (hS : 1 ≤ S.card) (hST : S.card ≤ T.card) :
    productVariance π (projectOnCoordinates π S f) / (S.card : ℝ) ≤
      productVariance π (projectOnCoordinates π T f) / (T.card : ℝ) := by
  classical
  have hT : 0 < T.card := lt_of_lt_of_le (by omega) hST
  rw [B.productVariance_projectOnCoordinates_eq_sum_energy,
    B.productVariance_projectOnCoordinates_eq_sum_energy,
    B.sum_energy_powerset_eq_sum_choose_levelEnergy hf,
    B.sum_energy_powerset_eq_sum_choose_levelEnergy hf]
  apply (div_le_div_iff₀ (by exact_mod_cast hS) (by exact_mod_cast hT)).2
  rw [Finset.sum_mul, Finset.sum_mul]
  have hrange : Finset.range (S.card + 1) ⊆ Finset.range (T.card + 1) :=
    Finset.range_mono (Nat.succ_le_succ hST)
  calc
    (∑ k ∈ Finset.range (S.card + 1),
        (S.card.choose k : ℝ) * B.symmetricLevelEnergy f k * (T.card : ℝ)) ≤
        ∑ k ∈ Finset.range (T.card + 1),
          (S.card.choose k : ℝ) * B.symmetricLevelEnergy f k * (T.card : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hrange
      intro k hkT hkS
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (B.symmetricLevelEnergy_nonneg f k))
        (Nat.cast_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (T.card + 1),
        ((T.card.choose k : ℝ) * B.symmetricLevelEnergy f k) *
          (S.card : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        simp [FiniteFourierBasis.symmetricLevelEnergy]
      · have hchooseNat := mul_choose_le_mul_choose_of_le hST (Nat.pos_of_ne_zero hk0)
        have hchooseReal :
            (T.card : ℝ) * (S.card.choose k : ℝ) ≤
              (S.card : ℝ) * (T.card.choose k : ℝ) := by
          exact_mod_cast hchooseNat
        have henergy := B.symmetricLevelEnergy_nonneg f k
        nlinarith

/-! ## The uniform three-point example -/

/-- The uniform mean of the indicator of `c`. -/
theorem pmfExpectation_threePointCIndicator :
    pmfExpectation (uniformPMF ThreePoint) threePointCIndicator = 1 / 3 := by
  have h := threePointCIndicator_coefficient (0 : Fin 3)
  simpa [threePointBasis, threePointFourierFunction,
    threePointCIndicatorCoeff] using h

/-- Every coordinate projection of Example 8.15's product indicator factorizes explicitly. -/
theorem projectOnCoordinates_threePointBothCIndicator
    (J : Finset (Fin 2)) (x : Fin 2 → ThreePoint) :
    projectOnCoordinates (uniformPMF ThreePoint) J
        threePointBothCIndicator x =
      ∏ i, if i ∈ J then threePointCIndicator (x i) else (1 / 3 : ℝ) := by
  classical
  unfold projectOnCoordinates productProbabilityPMF
  rw [show (fun y ↦ threePointBothCIndicator (mergeOnCoordinates J x y)) =
      (fun y ↦ ∏ i,
        if i ∈ J then threePointCIndicator (x i)
        else threePointCIndicator (y i)) by
    funext y
    unfold threePointBothCIndicator
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [mergeOnCoordinates, hi]]
  rw [pmfExpectation_independentProductPMF_prod
    (fun _ : Fin 2 ↦ uniformPMF ThreePoint)
    (fun i y ↦ if i ∈ J then threePointCIndicator (x i)
      else threePointCIndicator y)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [hi, pmfExpectation_const]
  · simp [hi, pmfExpectation_threePointCIndicator]

/-- Example 8.37's singleton component. -/
noncomputable def threePointSingletonOrthogonalValue
    (i : Fin 2) (x : Fin 2 → ThreePoint) : ℝ :=
  if x i = .c then 2 / 9 else -(1 / 9)

/-- Example 8.37's two-coordinate component. -/
noncomputable def threePointPairOrthogonalValue (x : Fin 2 → ThreePoint) : ℝ :=
  if x 0 = .c ∧ x 1 = .c then 4 / 9
  else if x 0 = .c ∨ x 1 = .c then -(2 / 9)
  else 1 / 9

/-- Example 8.37: the empty component is the constant mean `1/9`. -/
theorem threePointBothCIndicator_orthogonalComponent_empty :
    threePointFourierBasis.orthogonalComponent threePointBothCIndicator ∅ =
      fun _ ↦ (1 / 9 : ℝ) := by
  funext x
  rw [threePointFourierBasis.orthogonalComponent_eq_mobius]
  simp [projectOnCoordinates_threePointBothCIndicator, Fin.prod_univ_two]
  norm_num

private theorem powerset_singleton_eq
    {α : Type*} [DecidableEq α] (i : α) :
    ({i} : Finset α).powerset = {∅, {i}} := by
  ext U
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    by_cases hi : i ∈ U
    · right
      apply Finset.Subset.antisymm h
      simp [hi]
    · left
      ext j
      constructor
      · intro hj
        have hji : j = i := by simpa using h hj
        subst j
        exact (hi hj).elim
      · simp
  · rintro (rfl | rfl) <;> simp

private theorem univ_finset_finset_finTwo :
    (Finset.univ : Finset (Finset (Fin 2))) =
      {∅, {0}, {1}, (Finset.univ : Finset (Fin 2))} := by
  decide

private theorem sum_finset_finTwo (F : Finset (Fin 2) → ℝ) :
    (∑ U : Finset (Fin 2), F U) =
      F ∅ + F {0} + F {1} + F Finset.univ := by
  rw [univ_finset_finset_finTwo,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Example 8.37: each singleton component is `2/9` at `c` and `-1/9` elsewhere. -/
theorem threePointBothCIndicator_orthogonalComponent_singleton (i : Fin 2) :
    threePointFourierBasis.orthogonalComponent threePointBothCIndicator {i} =
      threePointSingletonOrthogonalValue i := by
  funext x
  rw [threePointFourierBasis.orthogonalComponent_eq_mobius]
  rw [powerset_singleton_eq]
  fin_cases i <;>
    simp [projectOnCoordinates_threePointBothCIndicator,
      threePointSingletonOrthogonalValue, Fin.prod_univ_two,
      threePointCIndicator] <;>
    split_ifs <;> norm_num

/-- Example 8.37: the top component has values `4/9`, `-2/9`, and `1/9` in the three
displayed cases. -/
theorem threePointBothCIndicator_orthogonalComponent_pair :
    threePointFourierBasis.orthogonalComponent threePointBothCIndicator
        (Finset.univ : Finset (Fin 2)) =
      threePointPairOrthogonalValue := by
  funext x
  rw [threePointFourierBasis.orthogonalComponent_eq_mobius]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.powerset_univ, sum_finset_finTwo]
  by_cases h0 : x 0 = .c <;> by_cases h1 : x 1 = .c <;>
    simp [projectOnCoordinates_threePointBothCIndicator,
      threePointPairOrthogonalValue,
      threePointCIndicator, Fin.prod_univ_two,
      h0, h1] <;>
    norm_num

/-- Exercise 8.20: Proposition 8.36 specialized to the explicit Fourier expansion from
Example 8.15. -/
theorem threePointBothCIndicator_orthogonalComponent_fourier (S : Finset (Fin 2)) :
    threePointFourierBasis.orthogonalComponent threePointBothCIndicator S =
      ∑ a with multiIndexSupport threePointFourierBasis.zeroIndex a = S,
        (threePointCIndicatorCoeff (a 0) * threePointCIndicatorCoeff (a 1)) •
          threePointFourierBasis.productFunction a := by
  rw [threePointFourierBasis.orthogonalComponent_eq_fourierComponentAtSupport]
  apply Finset.sum_congr rfl
  intro a _
  rw [congrFun threePointBothCIndicator_fourierCoeff_table a]

end FABL
