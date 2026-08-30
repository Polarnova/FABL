/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.LargeFourierCoefficient
public import FABL.Chapter08.DecisionTreeInequalities

/-!
# Variance-sensitive large Fourier coefficients

Book item: Exercise 9.32.  All asymptotic constants are exposed through the finite family used by
the pigeonhole argument.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

noncomputable def varianceFriedgutError (f : BooleanFunction n) : ℝ :=
  variance f.toReal / 8

noncomputable def varianceFriedgutDegree (f : BooleanFunction n) : ℕ :=
  friedgutDegree f (varianceFriedgutError f)

noncomputable def varianceFriedgutCoordinates
    (f : BooleanFunction n) : Finset (Fin n) :=
  friedgutCoordinates f (varianceFriedgutError f)

theorem varianceFriedgutDegree_eq
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal) :
    varianceFriedgutDegree f =
      ⌈8 * totalInfluence f.toReal / variance f.toReal⌉₊ := by
  unfold varianceFriedgutDegree friedgutDegree varianceFriedgutError
  congr 1
  field_simp [hvar.ne']

theorem card_varianceFriedgutCoordinates_le
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal) :
    ((varianceFriedgutCoordinates f).card : ℝ) ≤
      64 * totalInfluence f.toReal ^ 3 / variance f.toReal ^ 2 *
        (9 : ℝ) ^ varianceFriedgutDegree f := by
  have hI : 0 < totalInfluence f.toReal :=
    hvar.trans_le (variance_le_totalInfluence f.toReal)
  have h := card_friedgutCoordinates_le f
    (show 0 < varianceFriedgutError f by
      unfold varianceFriedgutError
      positivity) hI
  dsimp [varianceFriedgutCoordinates, varianceFriedgutDegree,
    varianceFriedgutError] at h ⊢
  convert h using 1
  field_simp [hvar.ne']
  ring

noncomputable def varianceLargeCoeffFamily
    (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  (lowDegreeSubsets (varianceFriedgutCoordinates f)
    (varianceFriedgutDegree f)).erase ∅

@[simp] theorem mem_varianceLargeCoeffFamily
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    S ∈ varianceLargeCoeffFamily f ↔
      S ⊆ varianceFriedgutCoordinates f ∧
      S.card ≤ varianceFriedgutDegree f ∧ S ≠ ∅ := by
  classical
  simp only [varianceLargeCoeffFamily, Finset.mem_erase, mem_lowDegreeSubsets]
  aesop

theorem three_variance_div_four_le_sum_varianceLargeCoeffFamily
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal) :
    3 * variance f.toReal / 4 ≤
      ∑ S ∈ varianceLargeCoeffFamily f, fourierCoeff f.toReal S ^ 2 := by
  let epsilon := varianceFriedgutError f
  let J := varianceFriedgutCoordinates f
  let k := varianceFriedgutDegree f
  have hI : 0 < totalInfluence f.toReal :=
    hvar.trans_le (variance_le_totalInfluence f.toReal)
  have hconcentration := friedgut_spectrum_concentrated f
    (show 0 < epsilon by dsimp [epsilon, varianceFriedgutError]; positivity) hI
  have houtside :
      fourierWeightOutside f.toReal {S | S ⊆ J ∧ S.card ≤ k} ≤
        variance f.toReal / 4 := by
    change fourierWeightOutside f.toReal
      {S | S ⊆ friedgutCoordinates f (variance f.toReal / 8) ∧
        S.card ≤ friedgutDegree f (variance f.toReal / 8)} ≤
      variance f.toReal / 4
    change IsFourierSpectrumConcentratedOn f.toReal
      (2 * (variance f.toReal / 8))
      {S | S ⊆ friedgutCoordinates f (variance f.toReal / 8) ∧
        S.card ≤ friedgutDegree f (variance f.toReal / 8)} at hconcentration
    unfold IsFourierSpectrumConcentratedOn at hconcentration
    simpa only [show 2 * (variance f.toReal / 8) =
      variance f.toReal / 4 by ring] using hconcentration
  have hpartition := sum_fourierWeight_mem_add_outside_eq_one f
    (lowDegreeSubsets J k)
  have hfamilySet :
      (↑(lowDegreeSubsets J k) : Set (Finset (Fin n))) =
        {S | S ⊆ J ∧ S.card ≤ k} := by
    ext S
    simp
  rw [hfamilySet] at hpartition
  have hempty : fourierCoeff f.toReal ∅ ^ 2 = 1 - variance f.toReal := by
    have hv := (variance_eq_four_mul_probabilities f).1
    rw [mean_eq_fourierCoeff_empty] at hv
    linarith
  have hemptyMem : ∅ ∈ lowDegreeSubsets J k := by simp
  have herase := Finset.sum_erase_add
    (s := lowDegreeSubsets J k)
    (f := fun S ↦ fourierCoeff f.toReal S ^ 2) hemptyMem
  change 3 * variance f.toReal / 4 ≤
    ∑ S ∈ (lowDegreeSubsets J k).erase ∅, fourierCoeff f.toReal S ^ 2
  linarith

/-- Exercise 9.32 with explicit degree and coefficient bounds. -/
theorem exists_varianceSensitive_large_fourierCoeff
    (f : BooleanFunction n) (hnonconst : IsNonconstantCubeFunction f) :
    ∃ S : Finset (Fin n),
      S ≠ ∅ ∧
      S.card ≤ varianceFriedgutDegree f ∧
      variance f.toReal /
          (2 * (((varianceFriedgutDegree f + 1) *
            ((varianceFriedgutCoordinates f).card + 1) ^
              varianceFriedgutDegree f : ℕ) : ℝ)) ≤
        fourierCoeff f.toReal S ^ 2 := by
  have hnonReal : IsNonconstantProductFunction f.toReal := by
    obtain ⟨x, y, hxy⟩ := hnonconst
    refine ⟨x, y, ?_⟩
    intro h
    exact hxy (signValue_injective h)
  have hfull : PMFHasFullSupport (uniformPMF Sign) := by
    intro x
    simp [uniformPMF, PMF.uniformOfFintype_apply]
  have hvarProduct : 0 < productVariance (uniformPMF Sign) f.toReal :=
    productVariance_pos_of_nonconstant hfull hnonReal
  have hvar : 0 < variance f.toReal := by
    simpa [productVariance_uniformSign] using hvarProduct
  let F := varianceLargeCoeffFamily f
  let M : ℕ := (varianceFriedgutDegree f + 1) *
    ((varianceFriedgutCoordinates f).card + 1) ^ varianceFriedgutDegree f
  have hmass : 3 * variance f.toReal / 4 ≤
      ∑ S ∈ F, fourierCoeff f.toReal S ^ 2 := by
    simpa [F] using three_variance_div_four_le_sum_varianceLargeCoeffFamily f hvar
  have hcard : F.card ≤ M := by
    dsimp [F, M, varianceLargeCoeffFamily]
    exact Finset.card_erase_le.trans
      (card_lowDegreeSubsets_le
        (varianceFriedgutCoordinates f) (varianceFriedgutDegree f))
  have hMposNat : 0 < M := by dsimp [M]; positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hMposNat
  have hFnonempty : F.Nonempty := by
    by_contra hF
    rw [Finset.not_nonempty_iff_eq_empty.mp hF] at hmass
    simp at hmass
    linarith
  have hcardReal : (F.card : ℝ) ≤ M := by exact_mod_cast hcard
  let c : ℝ := variance f.toReal / (2 * M)
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hconst : (∑ _S ∈ F, c) ≤ variance f.toReal / 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    dsimp [c]
    calc
      (F.card : ℝ) * (variance f.toReal / (2 * M)) ≤
          (M : ℝ) * (variance f.toReal / (2 * M)) := by
        gcongr
      _ = variance f.toReal / 2 := by field_simp
  have hexists : ∃ S ∈ F, c ≤ fourierCoeff f.toReal S ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hsumlt :
        (∑ S ∈ F, fourierCoeff f.toReal S ^ 2) < ∑ _S ∈ F, c :=
      Finset.sum_lt_sum_of_nonempty hFnonempty fun S hS ↦ hnone S hS
    have : (∑ S ∈ F, fourierCoeff f.toReal S ^ 2) < variance f.toReal / 2 :=
      hsumlt.trans_le hconst
    linarith
  obtain ⟨S, hSF, hcoeff⟩ := hexists
  have hSmem := (mem_varianceLargeCoeffFamily f S).mp hSF
  exact ⟨S, hSmem.2.2, hSmem.2.1, by simpa [c, M] using hcoeff⟩

end FABL
