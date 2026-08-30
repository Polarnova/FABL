/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.SmallSetExpansion
public import FABL.Chapter04.DNFFormulas
public import FABL.Chapter04.DNFFourier
public import FABL.Chapter08.OrthogonalDecomposition

/-!
# Influential coordinates and junta concentration

Book support: the influential-coordinate cardinal estimate and the
low-degree mass bound used in Theorem 9.28.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- Coordinates whose ordinary Boolean influence is at least `τ`. -/
noncomputable def influentialCoordinates
    (f : BooleanFunction n) (τ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ τ ≤ booleanInfluence f i

@[simp] theorem mem_influentialCoordinates
    (f : BooleanFunction n) (τ : ℝ) (i : Fin n) :
    i ∈ influentialCoordinates f τ ↔ τ ≤ booleanInfluence f i := by
  simp [influentialCoordinates]

theorem not_mem_influentialCoordinates
    (f : BooleanFunction n) (τ : ℝ) (i : Fin n) :
    i ∉ influentialCoordinates f τ ↔ booleanInfluence f i < τ := by
  simp [influentialCoordinates]

/-- The threshold times the number of influential coordinates is at most total influence. -/
theorem card_influentialCoordinates_mul_le_totalInfluence
    (f : BooleanFunction n) (τ : ℝ) :
    ((influentialCoordinates f τ).card : ℝ) * τ ≤ totalInfluence f.toReal := by
  rw [totalInfluence]
  calc
    ((influentialCoordinates f τ).card : ℝ) * τ =
        ∑ i ∈ influentialCoordinates f τ, τ := by simp [mul_comm]
    _ ≤ ∑ i ∈ influentialCoordinates f τ, influence f.toReal i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← booleanInfluence_eq_influence_toReal]
      exact (mem_influentialCoordinates f τ i).mp hi
    _ ≤ ∑ i, influence f.toReal i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        (fun i _ _ ↦ influence_nonneg f.toReal i)

/-- Theorem 9.28's cardinal bound in the algebraic threshold form used by its proof. -/
theorem card_influentialCoordinates_le_div
    (f : BooleanFunction n) {τ : ℝ} (hτ : 0 < τ) :
    ((influentialCoordinates f τ).card : ℝ) ≤ totalInfluence f.toReal / τ := by
  exact (le_div_iff₀ hτ).2 (card_influentialCoordinates_mul_le_totalInfluence f τ)

/-- Low-degree Fourier mass containing a fixed coordinate. -/
noncomputable def lowDegreeCoordinateMass
    (f : BooleanFunction n) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∈ S ∧ S.card ≤ k),
    fourierCoeff f.toReal S ^ 2

/-- A low-degree coordinate mass is controlled by one-third stable influence. -/
theorem lowDegreeCoordinateMass_le_three_pow_mul_stableInfluence
    (f : BooleanFunction n) (i : Fin n) (k : ℕ) :
    lowDegreeCoordinateMass f i k ≤
      (3 : ℝ) ^ k * stableInfluence (1 / 3 : ℝ) f.toReal i := by
  classical
  unfold lowDegreeCoordinateMass stableInfluence
  simp only [Finset.sum_filter]
  calc
    (∑ S, if i ∈ S ∧ S.card ≤ k then fourierCoeff f.toReal S ^ 2 else 0) ≤
        ∑ S, (3 : ℝ) ^ k *
          (if i ∈ S then (1 / 3 : ℝ) ^ (S.card - 1) *
            fourierCoeff f.toReal S ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hS : i ∈ S ∧ S.card ≤ k
      · rw [if_pos hS, if_pos hS.1]
        have hcardPos : 0 < S.card := Finset.card_pos.mpr ⟨i, hS.1⟩
        have hpow :
            1 ≤ (3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (S.card - 1) := by
          have hexp : S.card - 1 ≤ k := by omega
          rw [show (1 / 3 : ℝ) ^ (S.card - 1) =
              ((3 : ℝ) ^ (S.card - 1))⁻¹ by
            rw [one_div, inv_pow]]
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ (pow_pos (by norm_num) _)).2 <| by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3)
              hexp
        calc
          fourierCoeff f.toReal S ^ 2 =
              1 * fourierCoeff f.toReal S ^ 2 := by ring
          _ ≤ ((3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (S.card - 1)) *
              fourierCoeff f.toReal S ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = (3 : ℝ) ^ k * ((1 / 3 : ℝ) ^ (S.card - 1) *
              fourierCoeff f.toReal S ^ 2) := by ring
      · rw [if_neg hS]
        positivity
    _ = (3 : ℝ) ^ k *
        ∑ S, if i ∈ S then (1 / 3 : ℝ) ^ (S.card - 1) *
          fourierCoeff f.toReal S ^ 2 else 0 := by rw [Finset.mul_sum]

/-- The low-degree Fourier weight on sets not contained in the influential coordinates. -/
noncomputable def lowDegreeOutsideInfluentialMass
    (f : BooleanFunction n) (τ : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦
      S.card ≤ k ∧ ¬S ⊆ influentialCoordinates f τ),
    fourierCoeff f.toReal S ^ 2

/-- Every bad Fourier set can be charged to at least one noninfluential coordinate it contains. -/
theorem lowDegreeOutsideInfluentialMass_le_sum_coordinateMass
    (f : BooleanFunction n) (τ : ℝ) (k : ℕ) :
    lowDegreeOutsideInfluentialMass f τ k ≤
      ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∉ influentialCoordinates f τ),
        lowDegreeCoordinateMass f i k := by
  classical
  unfold lowDegreeOutsideInfluentialMass lowDegreeCoordinateMass
  let bad := Finset.univ.filter fun S : Finset (Fin n) ↦
    S.card ≤ k ∧ ¬S ⊆ influentialCoordinates f τ
  calc
    (∑ S ∈ bad, fourierCoeff f.toReal S ^ 2) ≤
        ∑ S ∈ bad, ∑ i : Fin n,
          if i ∉ influentialCoordinates f τ ∧ i ∈ S
          then fourierCoeff f.toReal S ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro S hS
      have hbad := (Finset.mem_filter.mp hS).2.2
      obtain ⟨i, hiS, hiJ⟩ := Set.not_subset.mp hbad
      have hi : i ∉ influentialCoordinates f τ ∧ i ∈ S := ⟨hiJ, hiS⟩
      have hilt : booleanInfluence f i < τ :=
        (not_mem_influentialCoordinates f τ i).mp hiJ
      calc
        fourierCoeff f.toReal S ^ 2 ≤
            ∑ j ∈ ({i} : Finset (Fin n)),
              if j ∉ influentialCoordinates f τ ∧ j ∈ S
              then fourierCoeff f.toReal S ^ 2 else 0 := by
          rw [Finset.sum_singleton, if_pos hi]
        _ ≤ ∑ j : Fin n,
              if j ∉ influentialCoordinates f τ ∧ j ∈ S
              then fourierCoeff f.toReal S ^ 2 else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
          intro j _ _
          split_ifs <;> positivity
    _ ≤ ∑ S : Finset (Fin n), ∑ i : Fin n,
          if i ∉ influentialCoordinates f τ ∧ i ∈ S ∧ S.card ≤ k
          then fourierCoeff f.toReal S ^ 2 else 0 := by
      dsimp [bad]
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro S _
      by_cases hS : S.card ≤ k ∧ ¬S ⊆ influentialCoordinates f τ
      · rw [if_pos hS]
        apply Finset.sum_le_sum
        intro i _
        by_cases hcond : booleanInfluence f i < τ ∧ i ∈ S
        · simp [hcond, hS.1]
        · have hcondOrig :
              ¬(i ∉ influentialCoordinates f τ ∧ i ∈ S) := by
            intro h
            exact hcond ⟨(not_mem_influentialCoordinates f τ i).mp h.1, h.2⟩
          have hrfalseOrig :
              ¬(i ∉ influentialCoordinates f τ ∧ i ∈ S ∧ S.card ≤ k) := by
            intro h
            exact hcondOrig ⟨h.1, h.2.1⟩
          rw [if_neg hcondOrig, if_neg hrfalseOrig]
      · rw [if_neg hS]
        positivity
    _ = ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦
          i ∉ influentialCoordinates f τ),
        ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ i ∈ S ∧ S.card ≤ k),
          fourierCoeff f.toReal S ^ 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∉ influentialCoordinates f τ
      · rw [if_pos hi]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : i ∈ S ∧ S.card ≤ k <;> simp [hi, hS]
      · rw [if_neg hi]
        have hnotlt : ¬booleanInfluence f i < τ := by
          intro hlt
          exact hi ((not_mem_influentialCoordinates f τ i).2 hlt)
        simp [hnotlt]

/-- A noninfluential coordinate has little low-degree Fourier mass. -/
theorem lowDegreeCoordinateMass_le_three_pow_mul_sqrt_threshold_mul_influence
    (f : BooleanFunction n) {τ : ℝ} (k : ℕ)
    {i : Fin n} (hi : i ∉ influentialCoordinates f τ) :
    lowDegreeCoordinateMass f i k ≤
      (3 : ℝ) ^ k * Real.sqrt τ * booleanInfluence f i := by
  have hinf : booleanInfluence f i < τ :=
    (not_mem_influentialCoordinates f τ i).mp hi
  have hinf0 : 0 ≤ booleanInfluence f i := by
    rw [booleanInfluence_eq_influence_toReal]
    exact influence_nonneg f.toReal i
  calc
    lowDegreeCoordinateMass f i k ≤
        (3 : ℝ) ^ k * stableInfluence (1 / 3 : ℝ) f.toReal i :=
      lowDegreeCoordinateMass_le_three_pow_mul_stableInfluence f i k
    _ ≤ (3 : ℝ) ^ k *
        (booleanInfluence f i * Real.sqrt (booleanInfluence f i)) := by
      gcongr
      exact stableInfluence_oneThird_le_booleanInfluence_mul_sqrt f i
    _ ≤ (3 : ℝ) ^ k * (booleanInfluence f i * Real.sqrt τ) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_lt hinf)) hinf0
    _ = (3 : ℝ) ^ k * Real.sqrt τ * booleanInfluence f i := by ring

/-- The core estimate in Theorem 9.28. -/
theorem lowDegreeOutsideInfluentialMass_le
    (f : BooleanFunction n) (τ : ℝ) (k : ℕ) :
    lowDegreeOutsideInfluentialMass f τ k ≤
      (3 : ℝ) ^ k * Real.sqrt τ * totalInfluence f.toReal := by
  calc
    lowDegreeOutsideInfluentialMass f τ k ≤
        ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∉ influentialCoordinates f τ),
          lowDegreeCoordinateMass f i k :=
      lowDegreeOutsideInfluentialMass_le_sum_coordinateMass f τ k
    _ ≤ ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ i ∉ influentialCoordinates f τ),
          (3 : ℝ) ^ k * Real.sqrt τ * booleanInfluence f i := by
      apply Finset.sum_le_sum
      intro i hi
      exact lowDegreeCoordinateMass_le_three_pow_mul_sqrt_threshold_mul_influence
        f k (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, (3 : ℝ) ^ k * Real.sqrt τ * booleanInfluence f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      intro i _ _
      exact mul_nonneg
        (mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) <| by
          rw [booleanInfluence_eq_influence_toReal]
          exact influence_nonneg f.toReal i
    _ = (3 : ℝ) ^ k * Real.sqrt τ * totalInfluence f.toReal := by
      rw [totalInfluence]
      simp_rw [← booleanInfluence_eq_influence_toReal]
      rw [← Finset.mul_sum]

/-- The threshold chosen in Theorem 9.28. -/
noncomputable def theorem9_28Threshold
    (f : BooleanFunction n) (ε : ℝ) (k : ℕ) : ℝ :=
  ε ^ 2 / totalInfluence f.toReal ^ 2 * ((9 : ℝ)⁻¹) ^ k

/-- The Fourier family in the first conclusion of Theorem 9.28. -/
def theorem9_28Family
    (f : BooleanFunction n) (ε : ℝ) (k : ℕ) : Set (Finset (Fin n)) :=
  {S | S ⊆ influentialCoordinates f (theorem9_28Threshold f ε k)} ∪
    {S | k < S.card}

theorem theorem9_28Threshold_pos
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    0 < theorem9_28Threshold f ε k := by
  unfold theorem9_28Threshold
  positivity

theorem sqrt_theorem9_28Threshold
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    Real.sqrt (theorem9_28Threshold f ε k) =
      ε / totalInfluence f.toReal * (1 / 3 : ℝ) ^ k := by
  let r := ε / totalInfluence f.toReal * (1 / 3 : ℝ) ^ k
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hthreshold : theorem9_28Threshold f ε k = r ^ 2 := by
    dsimp [theorem9_28Threshold, r]
    have hthird : ((9 : ℝ)⁻¹) ^ k = ((1 / 3 : ℝ) ^ k) ^ 2 := by
      rw [sq, ← mul_pow]
      norm_num
    rw [hthird, mul_pow, div_pow]
    ring
  rw [hthreshold, Real.sqrt_sq_eq_abs, abs_of_nonneg hr]

theorem card_theorem9_28_influentialCoordinates_le
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    ((influentialCoordinates f (theorem9_28Threshold f ε k)).card : ℝ) ≤
      totalInfluence f.toReal ^ 3 / ε ^ 2 * (9 : ℝ) ^ k := by
  have hτ := theorem9_28Threshold_pos f hε k hI
  calc
    ((influentialCoordinates f (theorem9_28Threshold f ε k)).card : ℝ) ≤
        totalInfluence f.toReal / theorem9_28Threshold f ε k :=
      card_influentialCoordinates_le_div f hτ
    _ = totalInfluence f.toReal ^ 3 / ε ^ 2 * (9 : ℝ) ^ k := by
      unfold theorem9_28Threshold
      have hε0 : ε ≠ 0 := ne_of_gt hε
      have hI0 : totalInfluence f.toReal ≠ 0 := ne_of_gt hI
      field_simp [hε0, hI0]
      rw [← mul_pow]
      norm_num

theorem fourierWeightOutside_theorem9_28Family
    (f : BooleanFunction n) (ε : ℝ) (k : ℕ) :
    fourierWeightOutside f.toReal (theorem9_28Family f ε k) =
      lowDegreeOutsideInfluentialMass f (theorem9_28Threshold f ε k) k := by
  classical
  unfold fourierWeightOutside lowDegreeOutsideInfluentialMass theorem9_28Family fourierWeight
  congr 1
  ext S
  simp [not_lt, and_comm]

/-- The first spectral-concentration conclusion of Theorem 9.28. -/
theorem theorem9_28_spectrum_concentrated
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    IsFourierSpectrumConcentratedOn f.toReal ε (theorem9_28Family f ε k) := by
  unfold IsFourierSpectrumConcentratedOn
  rw [fourierWeightOutside_theorem9_28Family]
  calc
    lowDegreeOutsideInfluentialMass f (theorem9_28Threshold f ε k) k ≤
        (3 : ℝ) ^ k * Real.sqrt (theorem9_28Threshold f ε k) *
          totalInfluence f.toReal :=
      lowDegreeOutsideInfluentialMass_le f (theorem9_28Threshold f ε k) k
    _ = ε := by
      rw [sqrt_theorem9_28Threshold f hε k hI]
      have hI0 : totalInfluence f.toReal ≠ 0 := ne_of_gt hI
      field_simp [hI0]
      rw [← mul_pow]
      norm_num

/-- The low-degree Fourier family supported on Theorem 9.28's influential coordinates. -/
def theorem9_28SmallFamily
    (f : BooleanFunction n) (ε : ℝ) (k : ℕ) : Set (Finset (Fin n)) :=
  {S | S ⊆ influentialCoordinates f (theorem9_28Threshold f ε k) ∧ S.card ≤ k}

/-- The complement of Theorem 9.28's small family is covered by the complement of its first
family and the high-degree tail. -/
theorem fourierWeightOutside_theorem9_28SmallFamily_le_add
    (f : BooleanFunction n) (ε : ℝ) (k : ℕ) :
    fourierWeightOutside f.toReal (theorem9_28SmallFamily f ε k) ≤
      fourierWeightOutside f.toReal (theorem9_28Family f ε k) +
        fourierWeightAbove k f.toReal := by
  classical
  unfold fourierWeightOutside theorem9_28SmallFamily theorem9_28Family fourierWeightAbove
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hJ : S ⊆ influentialCoordinates f (theorem9_28Threshold f ε k)
  · by_cases hk : S.card ≤ k
    · have hngt : ¬k < S.card := Nat.not_lt_of_ge hk
      simp [hJ, hk, hngt]
    · have hgt : k < S.card := Nat.lt_of_not_ge hk
      simp [hJ, hk, hgt]
  · by_cases hk : S.card ≤ k
    · have hngt : ¬k < S.card := Nat.not_lt_of_ge hk
      simp [hJ, hk, hngt]
    · have hgt : k < S.card := Nat.lt_of_not_ge hk
      simp [hJ, hk, hgt]

/-- The second spectral-concentration conclusion of Theorem 9.28. -/
theorem theorem9_28_small_spectrum_concentrated
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal ε k) :
    IsFourierSpectrumConcentratedOn f.toReal (2 * ε)
      (theorem9_28SmallFamily f ε k) := by
  have hfirst := theorem9_28_spectrum_concentrated f hε k hI
  unfold IsFourierSpectrumConcentratedOn at hfirst ⊢
  have htail : fourierWeightAbove k f.toReal ≤ ε := by
    simpa [IsFourierSpectrumConcentratedUpTo, fourierWeightAboveReal_natCast] using hdegree
  exact (fourierWeightOutside_theorem9_28SmallFamily_le_add f ε k).trans <| by
    linarith

/-! ## Boolean rounding of a coordinate projection -/

/-- The conditional expectation of a Boolean function after retaining the coordinates in `J`. -/
noncomputable def booleanCoordinateProjection
    (f : BooleanFunction n) (J : Finset (Fin n)) : {−1,1}^[n] → ℝ :=
  projectOnCoordinates (uniformPMF Sign) J f.toReal

/-- Round the conditional expectation on `J` back to a Boolean `J`-junta. -/
noncomputable def coordinateJuntaApproximation
    (f : BooleanFunction n) (J : Finset (Fin n)) : BooleanFunction n :=
  fun x ↦ thresholdSign (booleanCoordinateProjection f J x)

/-- The coordinate projection has the expected Walsh coefficient filter. -/
theorem fourierCoeff_booleanCoordinateProjection
    (f : BooleanFunction n) (J : Finset (Fin n)) (T : Finset (Fin n)) :
    fourierCoeff (booleanCoordinateProjection f J) T =
      if T ⊆ J then fourierCoeff f.toReal T else 0 := by
  let a : MultiIndex n (Fin 2) := (signMultiIndexEquivFinset n).symm T
  have ha : signMultiIndexSupport a = T := (signMultiIndexEquivFinset n).apply_symm_apply T
  have h := signSiteFourierBasis.fourierCoeff_projectOnCoordinates J f.toReal a
  rw [signSiteFourierBasis_fourierCoeff_eq_fourierCoeff,
    signSiteFourierBasis_fourierCoeff_eq_fourierCoeff] at h
  change fourierCoeff (projectOnCoordinates (uniformPMF Sign) J f.toReal)
      (signMultiIndexSupport a) =
    if signMultiIndexSupport a ⊆ J then
      fourierCoeff f.toReal (signMultiIndexSupport a) else 0 at h
  simpa [booleanCoordinateProjection, ha] using h

/-- A Boolean function has uniform supremum norm one. -/
theorem productSupNorm_toReal_eq_one (f : BooleanFunction n) :
    productSupNorm f.toReal = 1 := by
  apply le_antisymm
  · unfold productSupNorm
    apply Finset.sup'_le
    intro x _
    rcases Int.units_eq_one_or (f x) with hx | hx <;>
      simp [BooleanFunction.toReal, hx]
  · let x : {−1,1}^[n] := fun _ ↦ 1
    calc
      (1 : ℝ) = |f.toReal x| := by
        rcases Int.units_eq_one_or (f x) with hx | hx <;>
          simp [BooleanFunction.toReal, hx]
      _ ≤ productSupNorm f.toReal := abs_le_productSupNorm f.toReal x

/-- Conditional expectations of Boolean functions stay in the interval `[-1,1]`. -/
theorem abs_booleanCoordinateProjection_le_one
    (f : BooleanFunction n) (J : Finset (Fin n)) (x : {−1,1}^[n]) :
    |booleanCoordinateProjection f J x| ≤ 1 := by
  rw [← productSupNorm_toReal_eq_one f]
  exact abs_projectOnCoordinates_le_productSupNorm
    (uniformPMF Sign) J f.toReal x

/-- The rounded conditional expectation depends only on the retained coordinates. -/
theorem coordinateJuntaApproximation_dependsOnly
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    DependsOnlyOnCoordinates (coordinateJuntaApproximation f J).toReal J := by
  intro x y hxy
  simp only [coordinateJuntaApproximation, BooleanFunction.toReal]
  apply congrArg signValue
  apply congrArg thresholdSign
  simpa [booleanCoordinateProjection] using
    (projectOnCoordinates_dependsOnly (uniformPMF Sign) J f.toReal hxy)

/-- The rounded conditional expectation is a junta on at most `|J|` coordinates. -/
theorem coordinateJuntaApproximation_isKJunta
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    IsKJunta (coordinateJuntaApproximation f J) J.card := by
  refine ⟨J, le_rfl, ?_⟩
  intro x y hxy
  unfold coordinateJuntaApproximation
  congr 1
  exact projectOnCoordinates_dependsOnly (uniformPMF Sign) J f.toReal hxy

/-- Projection energy is one minus the Boolean Fourier mass outside subsets of `J`. -/
theorem uniformInner_booleanCoordinateProjection_self
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    ⟪booleanCoordinateProjection f J, booleanCoordinateProjection f J⟫ᵤ =
      1 - fourierWeightOutside f.toReal {S | S ⊆ J} := by
  classical
  let inside := Finset.univ.filter fun S : Finset (Fin n) ↦ S ⊆ J
  let outside := Finset.univ.filter fun S : Finset (Fin n) ↦ ¬S ⊆ J
  have hinner :
      ⟪booleanCoordinateProjection f J, booleanCoordinateProjection f J⟫ᵤ =
        ∑ S ∈ inside, fourierCoeff f.toReal S ^ 2 := by
    rw [plancherel]
    simp_rw [fourierCoeff_booleanCoordinateProjection]
    dsimp [inside]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S ⊆ J <;> simp [hS, pow_two]
  have hsplit :
      (∑ S ∈ inside, fourierCoeff f.toReal S ^ 2) +
          ∑ S ∈ outside, fourierCoeff f.toReal S ^ 2 = 1 := by
    have hpartition := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset (Fin n)))
      (fun S : Finset (Fin n) ↦ S ⊆ J)
      (fun S ↦ fourierCoeff f.toReal S ^ 2)
    rw [sum_sq_fourierCoeff_eq_one] at hpartition
    simpa [inside, outside] using hpartition
  rw [hinner]
  have houtside :
      fourierWeightOutside f.toReal {S | S ⊆ J} =
        ∑ S ∈ outside, fourierCoeff f.toReal S ^ 2 := by
    simp [fourierWeightOutside, fourierWeight, outside]
  rw [houtside]
  linarith

/-- Self-adjointness of conditional expectation moves a `J`-junta from one side of the inner
product to the other. -/
theorem uniformInner_coordinateJuntaApproximation
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    ⟪f.toReal, (coordinateJuntaApproximation f J).toReal⟫ᵤ =
      ⟪booleanCoordinateProjection f J,
        (coordinateJuntaApproximation f J).toReal⟫ᵤ := by
  have hdepends := coordinateJuntaApproximation_dependsOnly f J
  have hfixed := projectOnCoordinates_eq_self_of_dependsOnly
    (uniformPMF Sign) hdepends
  have hadjoint := projectOnCoordinates_selfAdjoint signSiteFourierBasis J
    f.toReal (coordinateJuntaApproximation f J).toReal
  rw [hfixed, productInner_uniformSign, productInner_uniformSign] at hadjoint
  simpa [booleanCoordinateProjection] using hadjoint

/-- The rounded projection correlates with the projection by its expected absolute value. -/
theorem uniformInner_projection_rounding_eq_expect_abs
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    ⟪booleanCoordinateProjection f J,
        (coordinateJuntaApproximation f J).toReal⟫ᵤ =
      𝔼 x, |booleanCoordinateProjection f J x| := by
  rw [uniformInner, RCLike.wInner_cWeight_eq_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial,
    coordinateJuntaApproximation, BooleanFunction.toReal,
    signValue_thresholdSign]
  by_cases hx : 0 ≤ booleanCoordinateProjection f J x
  · simp [hx, abs_of_nonneg hx]
  · have hx' : booleanCoordinateProjection f J x < 0 := lt_of_not_ge hx
    simp [hx, abs_of_neg hx']

/-- Expected absolute projection dominates its squared `L²` energy for Boolean inputs. -/
theorem uniformInner_projection_self_le_expect_abs
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    ⟪booleanCoordinateProjection f J, booleanCoordinateProjection f J⟫ᵤ ≤
      𝔼 x, |booleanCoordinateProjection f J x| := by
  rw [uniformInner, RCLike.wInner_cWeight_eq_expect]
  apply Finset.expect_le_expect
  intro x _
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have habs := abs_booleanCoordinateProjection_le_one f J x
  have habs0 := abs_nonneg (booleanCoordinateProjection f J x)
  nlinarith [sq_abs (booleanCoordinateProjection f J x)]

/-- Exercise 3.34's rounding principle in the exact form used by Theorem 9.28: the nearest
Boolean `J`-junta has error at most half the Fourier weight outside subsets of `J`. -/
theorem two_mul_relativeHammingDist_coordinateJuntaApproximation_le
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    2 * relativeHammingDist f (coordinateJuntaApproximation f J) ≤
      fourierWeightOutside f.toReal {S | S ⊆ J} := by
  have hcorrelation :=
    uniformInner_eq_one_sub_two_mul_relativeHammingDist f
      (coordinateJuntaApproximation f J)
  have hmove := uniformInner_coordinateJuntaApproximation f J
  have habs := uniformInner_projection_rounding_eq_expect_abs f J
  have henergy := uniformInner_projection_self_le_expect_abs f J
  have houtside := uniformInner_booleanCoordinateProjection_self f J
  linarith

/-- Fourier weight outside a family is antitone in the family. -/
theorem fourierWeightOutside_antitone
    (f : {−1,1}^[n] → ℝ) {A B : Set (Finset (Fin n))}
    (hAB : A ⊆ B) :
    fourierWeightOutside f B ≤ fourierWeightOutside f A := by
  classical
  unfold fourierWeightOutside
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro hSA
    exact hS (hAB hSA)
  · intro S _ _
    exact sq_nonneg (fourierCoeff f S)

/-- The Boolean rounding conclusion of Theorem 9.28, with the book's factor-two spectral
concentration converted to `ε` Hamming error. -/
theorem theorem9_28_close_to_coordinateJunta
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal ε k) :
    relativeHammingDist f
      (coordinateJuntaApproximation f
        (influentialCoordinates f (theorem9_28Threshold f ε k))) ≤ ε := by
  let J := influentialCoordinates f (theorem9_28Threshold f ε k)
  have hsmall := theorem9_28_small_spectrum_concentrated f hε k hI hdegree
  have hfamilies : theorem9_28SmallFamily f ε k ⊆ {S | S ⊆ J} := by
    intro S hS
    exact hS.1
  have hsubsetMass :
      fourierWeightOutside f.toReal {S | S ⊆ J} ≤ 2 * ε :=
    (fourierWeightOutside_antitone f.toReal hfamilies).trans hsmall
  have hround := two_mul_relativeHammingDist_coordinateJuntaApproximation_le f J
  dsimp [J] at hround ⊢
  nlinarith

/-- The full junta-existence conclusion of Theorem 9.28 for its specified influential set. -/
theorem theorem9_28_exists_close_junta
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal ε k) :
    ∃ g : BooleanFunction n,
      IsKJunta g
        (influentialCoordinates f (theorem9_28Threshold f ε k)).card ∧
      relativeHammingDist f g ≤ ε := by
  let J := influentialCoordinates f (theorem9_28Threshold f ε k)
  exact ⟨coordinateJuntaApproximation f J,
    coordinateJuntaApproximation_isKJunta f J,
    theorem9_28_close_to_coordinateJunta f hε k hI hdegree⟩

/-- Vanishing total influence kills every nonconstant Walsh coefficient. -/
theorem fourierCoeff_eq_zero_of_totalInfluence_eq_zero
    (f : {−1,1}^[n] → ℝ) (hI : totalInfluence f = 0)
    {S : Finset (Fin n)} (hS : S ≠ ∅) :
    fourierCoeff f S = 0 := by
  have hsum :
      (∑ T : Finset (Fin n), (T.card : ℝ) * fourierCoeff f T ^ 2) = 0 := by
    rw [← totalInfluence_eq_sum_card_mul_sq_fourierCoeff]
    exact hI
  have hterm : (S.card : ℝ) * fourierCoeff f S ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun T _ ↦
      mul_nonneg (Nat.cast_nonneg T.card) (sq_nonneg (fourierCoeff f T))).mp
        hsum S (Finset.mem_univ S)
  have hcard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hcardne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard
  have hsquare : fourierCoeff f S ^ 2 = 0 :=
    (mul_eq_zero.mp hterm).resolve_left hcardne
  exact sq_eq_zero_iff.mp hsquare

/-- A Boolean function of total influence zero is constant. -/
theorem eq_of_totalInfluence_toReal_eq_zero
    (f : BooleanFunction n) (hI : totalInfluence f.toReal = 0)
    (x y : {−1,1}^[n]) :
    f x = f y := by
  apply signValue_injective
  change f.toReal x = f.toReal y
  rw [fourier_expansion f.toReal x, fourier_expansion f.toReal y]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S = ∅
  · subst S
    simp [monomial]
  · rw [fourierCoeff_eq_zero_of_totalInfluence_eq_zero f.toReal hI hS]
    simp

/-- A zero-influence Boolean function is a `0`-junta. -/
theorem isKJunta_zero_of_totalInfluence_eq_zero
    (f : BooleanFunction n) (hI : totalInfluence f.toReal = 0) :
    IsKJunta f 0 := by
  refine ⟨∅, by simp, ?_⟩
  intro x y _
  exact eq_of_totalInfluence_toReal_eq_zero f hI x y

/-- A zero-influence Boolean function has all its spectrum on the empty character. -/
theorem spectrum_concentrated_on_empty_of_totalInfluence_eq_zero
    (f : BooleanFunction n) (hI : totalInfluence f.toReal = 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsFourierSpectrumConcentratedOn f.toReal ε {S | S ⊆ (∅ : Finset (Fin n))} := by
  unfold IsFourierSpectrumConcentratedOn
  have hzero :
      fourierWeightOutside f.toReal {S | S ⊆ (∅ : Finset (Fin n))} = 0 := by
    classical
    unfold fourierWeightOutside
    rw [Finset.sum_filter]
    apply Finset.sum_eq_zero
    intro S _
    by_cases hS : S = ∅
    · simp [hS]
    · simp [hS, fourierWeight,
        fourierCoeff_eq_zero_of_totalInfluence_eq_zero f.toReal hI hS]
  rw [hzero]
  exact hε

/-- The integral degree cutoff used in Friedgut's Junta Theorem. -/
noncomputable def friedgutDegree (f : BooleanFunction n) (ε : ℝ) : ℕ :=
  ⌈totalInfluence f.toReal / ε⌉₊

/-- Proposition 3.2 supplies Friedgut's low-degree concentration premise at the integral cutoff. -/
theorem spectrum_concentrated_up_to_friedgutDegree
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) :
    IsFourierSpectrumConcentratedUpTo f.toReal ε (friedgutDegree f ε) := by
  apply (isFourierSpectrumConcentratedUpTo_totalInfluence_div f.toReal hε).mono_cutoff
  exact Nat.le_ceil _

/-- Friedgut's influential coordinate set at the Markov degree cutoff. -/
noncomputable def friedgutCoordinates
    (f : BooleanFunction n) (ε : ℝ) : Finset (Fin n) :=
  influentialCoordinates f
    (theorem9_28Threshold f ε (friedgutDegree f ε))

/-- The explicit finite bound underlying the book's `exp(O(I[f] / ε))` notation. The leading
one totalizes the bound for constant functions. -/
noncomputable def friedgutJuntaSizeBound
    (f : BooleanFunction n) (ε : ℝ) : ℝ :=
  1 + totalInfluence f.toReal ^ 3 / ε ^ 2 *
    (9 : ℝ) ^ friedgutDegree f ε

/-- The explicit cardinality bound for Friedgut's coordinates in the nonconstant case. -/
theorem card_friedgutCoordinates_le
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε)
    (hI : 0 < totalInfluence f.toReal) :
    ((friedgutCoordinates f ε).card : ℝ) ≤
      totalInfluence f.toReal ^ 3 / ε ^ 2 *
        (9 : ℝ) ^ friedgutDegree f ε := by
  simpa [friedgutCoordinates] using
    card_theorem9_28_influentialCoordinates_le
      f hε (friedgutDegree f ε) hI

/-- Friedgut's spectrum is concentrated on low-degree characters from its influential set. -/
theorem friedgut_spectrum_concentrated
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε)
    (hI : 0 < totalInfluence f.toReal) :
    IsFourierSpectrumConcentratedOn f.toReal (2 * ε)
      {S | S ⊆ friedgutCoordinates f ε ∧ S.card ≤ friedgutDegree f ε} := by
  simpa [friedgutCoordinates, theorem9_28SmallFamily] using
    theorem9_28_small_spectrum_concentrated f hε (friedgutDegree f ε) hI
      (spectrum_concentrated_up_to_friedgutDegree f hε)

/-- The explicit rounded function in Friedgut's theorem is `ε`-close and depends only on the
influential coordinate set. -/
theorem friedgut_coordinateJunta_close
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε)
    (hI : 0 < totalInfluence f.toReal) :
    relativeHammingDist f
      (coordinateJuntaApproximation f (friedgutCoordinates f ε)) ≤ ε := by
  let k := friedgutDegree f ε
  let J := influentialCoordinates f (theorem9_28Threshold f ε k)
  have hsmall := theorem9_28_small_spectrum_concentrated f hε k hI
    (spectrum_concentrated_up_to_friedgutDegree f hε)
  have hfamilies : theorem9_28SmallFamily f ε k ⊆ {S | S ⊆ J} := by
    intro S hS
    exact hS.1
  have hsubsetMass :
      fourierWeightOutside f.toReal {S | S ⊆ J} ≤ 2 * ε :=
    (fourierWeightOutside_antitone f.toReal hfamilies).trans hsmall
  have hround := two_mul_relativeHammingDist_coordinateJuntaApproximation_le f J
  dsimp [friedgutCoordinates, k, J] at hround ⊢
  nlinarith

/-- Friedgut's Junta Theorem, with the asymptotic junta size represented by the stronger explicit
bound obtained in Theorem 9.28. -/
theorem friedgut_junta
    (f : BooleanFunction n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ friedgutJuntaSizeBound f ε ∧
      IsFourierSpectrumConcentratedOn f.toReal (2 * ε)
        {S | S ⊆ J ∧ S.card ≤ friedgutDegree f ε} ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ ε := by
  by_cases hIz : totalInfluence f.toReal = 0
  · refine ⟨∅, f, ?_, ?_, isKJunta_zero_of_totalInfluence_eq_zero f hIz, ?_⟩
    · simp [friedgutJuntaSizeBound, hIz]
    · have hfamily :
          {S : Finset (Fin n) | S ⊆ (∅ : Finset (Fin n))} =
            {S | S ⊆ (∅ : Finset (Fin n)) ∧ S.card ≤ friedgutDegree f ε} := by
          ext S
          simp only [Set.mem_setOf_eq, Finset.subset_empty]
          constructor
          · intro hS
            subst S
            simp
          · exact fun hS ↦ hS.1
      rw [← hfamily]
      exact spectrum_concentrated_on_empty_of_totalInfluence_eq_zero
        f hIz (show 0 ≤ 2 * ε by positivity)
    · simp [relativeHammingDist, hammingDist, hε.le]
  · have hI : 0 < totalInfluence f.toReal :=
      lt_of_le_of_ne (totalInfluence_nonneg f.toReal) (Ne.symm hIz)
    let J := friedgutCoordinates f ε
    let g := coordinateJuntaApproximation f J
    refine ⟨J, g, ?_, ?_, ?_, ?_⟩
    · have hcard := card_friedgutCoordinates_le f hε hI
      dsimp [J, friedgutJuntaSizeBound]
      linarith
    · simpa [J] using friedgut_spectrum_concentrated f hε hI
    · exact coordinateJuntaApproximation_isKJunta f J
    · simpa [J, g] using friedgut_coordinateJunta_close f hε hI

/-! ## Width-DNF specialization -/

/-- The natural degree cutoff obtained from Theorem 4.22 for a width-`w` DNF. -/
noncomputable def dnfFriedgutDegree (w : ℕ) (ε : ℝ) : ℕ :=
  ⌈30 * (w : ℝ) * dnfSwitchingDepth ε⌉₊

/-- Theorem 4.22 at the integral cutoff used by Corollary 9.30. -/
theorem dnf_spectrum_concentrated_up_to_dnfFriedgutDegree
    (f : BooleanFunction n) {w : ℕ} (hf : HasDNFWidthLE f w)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    IsFourierSpectrumConcentratedUpTo f.toReal ε (dnfFriedgutDegree w ε) := by
  apply (theorem4_22 f hf hε hεone).mono_cutoff
  exact Nat.le_ceil _

/-- The explicit form of the book's `(1 / ε) ^ O(w)` junta-size bound. -/
noncomputable def dnfFriedgutJuntaSizeBound (w : ℕ) (ε : ℝ) : ℝ :=
  1 + (2 * (w : ℝ)) ^ 3 / ε ^ 2 * (9 : ℝ) ^ dnfFriedgutDegree w ε

/-- Corollary 9.30: every width-`w` DNF is close to a junta, with the asymptotic bound replaced
by the stronger explicit expression coming from Theorems 4.22 and 9.28. -/
theorem exists_close_junta_of_hasDNFWidthLE
    (f : BooleanFunction n) {w : ℕ} (hf : HasDNFWidthLE f w)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ dnfFriedgutJuntaSizeBound w ε ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ ε := by
  by_cases hIz : totalInfluence f.toReal = 0
  · refine ⟨∅, f, ?_, isKJunta_zero_of_totalInfluence_eq_zero f hIz, ?_⟩
    · dsimp [dnfFriedgutJuntaSizeBound]
      norm_num only [Finset.card_empty, Nat.cast_zero]
      positivity
    · simp [relativeHammingDist, hammingDist, hε.le]
  · have hI : 0 < totalInfluence f.toReal :=
      lt_of_le_of_ne (totalInfluence_nonneg f.toReal) (Ne.symm hIz)
    let k := dnfFriedgutDegree w ε
    let J := influentialCoordinates f (theorem9_28Threshold f ε k)
    let g := coordinateJuntaApproximation f J
    refine ⟨J, g, ?_, coordinateJuntaApproximation_isKJunta f J, ?_⟩
    · have hcard := card_theorem9_28_influentialCoordinates_le f hε k hI
      have hIle : totalInfluence f.toReal ≤ 2 * (w : ℝ) :=
        totalInfluence_le_two_mul_of_hasDNFWidthLE hf
      have hcube : totalInfluence f.toReal ^ 3 ≤ (2 * (w : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (totalInfluence_nonneg f.toReal) hIle 3
      have hscaled :
          totalInfluence f.toReal ^ 3 / ε ^ 2 * (9 : ℝ) ^ k ≤
            (2 * (w : ℝ)) ^ 3 / ε ^ 2 * (9 : ℝ) ^ k := by
        gcongr
      dsimp [J, dnfFriedgutJuntaSizeBound]
      exact hcard.trans (hscaled.trans (le_add_of_nonneg_left (by norm_num)))
    · exact theorem9_28_close_to_coordinateJunta f hε k hI
        (dnf_spectrum_concentrated_up_to_dnfFriedgutDegree f hf hε hεone)

end FABL
