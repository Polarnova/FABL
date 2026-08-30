/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter09.Friedgut

/-!
# A large low-degree Fourier coefficient

Book items: Corollary 9.32 and Remark 9.33.  The asymptotic notation in Corollary 9.32 is
represented by the stronger explicit finite-family lower bound produced by the proof.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- At the parameter used in Corollary 9.32, Friedgut's integral cutoff is literally
`ceil(8 I[f])`. -/
theorem friedgutDegree_one_eighth (f : BooleanFunction n) :
    friedgutDegree f (1 / 8 : ℝ) = ⌈8 * totalInfluence f.toReal⌉₊ := by
  unfold friedgutDegree
  congr 1
  norm_num
  ring

/-- The explicit influential-coordinate bound at `ε = 1/8`. -/
theorem card_friedgutCoordinates_one_eighth_le
    (f : BooleanFunction n) (hI : 0 < totalInfluence f.toReal) :
    ((friedgutCoordinates f (1 / 8 : ℝ)).card : ℝ) ≤
      64 * totalInfluence f.toReal ^ 3 *
        (9 : ℝ) ^ ⌈8 * totalInfluence f.toReal⌉₊ := by
  have h := card_friedgutCoordinates_le f (by norm_num : (0 : ℝ) < 1 / 8) hI
  rw [friedgutDegree_one_eighth] at h
  norm_num at h ⊢
  nlinarith

/-- All subsets of `J` having cardinality at most `k`. -/
noncomputable def lowDegreeSubsets
    (J : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.range (k + 1)).biUnion fun j ↦ J.powersetCard j

@[simp] theorem mem_lowDegreeSubsets
    (J : Finset (Fin n)) (k : ℕ) (S : Finset (Fin n)) :
    S ∈ lowDegreeSubsets J k ↔ S ⊆ J ∧ S.card ≤ k := by
  classical
  simp [lowDegreeSubsets, and_comm]

/-- The number of low-degree subsets of `J` is the corresponding partial binomial sum. -/
theorem card_lowDegreeSubsets_eq_sum_choose
    (J : Finset (Fin n)) (k : ℕ) :
    (lowDegreeSubsets J k).card =
      ∑ j ∈ Finset.range (k + 1), Nat.choose J.card j := by
  classical
  have hdisjoint :
      ((Finset.range (k + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j ↦ J.powersetCard j) := by
    intro i hi j hj hij
    change Disjoint (J.powersetCard i) (J.powersetCard j)
    rw [Finset.disjoint_left]
    intro S hSi hSj
    have hiCard := (Finset.mem_powersetCard.mp hSi).2
    have hjCard := (Finset.mem_powersetCard.mp hSj).2
    exact hij (hiCard.symm.trans hjCard)
  rw [lowDegreeSubsets, Finset.card_biUnion hdisjoint]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.card_powersetCard j J

/-- A uniform elementary bound for the number of low-degree subsets of a finite coordinate set. -/
theorem card_lowDegreeSubsets_le
    (J : Finset (Fin n)) (k : ℕ) :
    (lowDegreeSubsets J k).card ≤
      (k + 1) * (J.card + 1) ^ k := by
  rw [card_lowDegreeSubsets_eq_sum_choose]
  calc
    (∑ j ∈ Finset.range (k + 1), Nat.choose J.card j) ≤
        ∑ _j ∈ Finset.range (k + 1), (J.card + 1) ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := by simpa using hj
      exact (Nat.choose_le_pow J.card j).trans
        ((Nat.pow_le_pow_left (Nat.le_succ J.card) j).trans
          (Nat.pow_le_pow_right (Nat.succ_pos J.card) hjk))
    _ = (k + 1) * (J.card + 1) ^ k := by simp

/-- The Fourier mass inside a family plus the mass outside it is one for a Boolean function. -/
theorem sum_fourierWeight_mem_add_outside_eq_one
    (f : BooleanFunction n) (𝓤 : Finset (Finset (Fin n))) :
    (∑ S ∈ 𝓤, fourierCoeff f.toReal S ^ 2) +
      fourierWeightOutside f.toReal (↑𝓤 : Set (Finset (Fin n))) = 1 := by
  classical
  unfold fourierWeightOutside fourierWeight
  have hpartition := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin n)))
    (fun S : Finset (Fin n) ↦ S ∈ 𝓤)
    (fun S ↦ fourierCoeff f.toReal S ^ 2)
  rw [sum_sq_fourierCoeff_eq_one] at hpartition
  have hfilter :
      (Finset.univ.filter fun S : Finset (Fin n) ↦ S ∈ 𝓤) = 𝓤 := by
    ext S
    simp
  rw [hfilter] at hpartition
  simpa using hpartition

/-- The nonempty low-degree family used in Corollary 9.32. -/
noncomputable def corollary9_32Family
    (f : BooleanFunction n) : Finset (Finset (Fin n)) :=
  (lowDegreeSubsets (friedgutCoordinates f (1 / 8 : ℝ))
    (friedgutDegree f (1 / 8 : ℝ))).erase ∅

@[simp] theorem mem_corollary9_32Family
    (f : BooleanFunction n) (S : Finset (Fin n)) :
    S ∈ corollary9_32Family f ↔
      S ⊆ friedgutCoordinates f (1 / 8 : ℝ) ∧
      S.card ≤ friedgutDegree f (1 / 8 : ℝ) ∧ S ≠ ∅ := by
  classical
  simp only [corollary9_32Family, Finset.mem_erase, mem_lowDegreeSubsets]
  aesop

/-- At least one quarter of the Fourier mass lies on the nonempty family used in
Corollary 9.32. -/
theorem one_fourth_le_sum_corollary9_32Family
    (f : BooleanFunction n) (hvar : (1 / 2 : ℝ) ≤ variance f.toReal) :
    (1 / 4 : ℝ) ≤
      ∑ S ∈ corollary9_32Family f, fourierCoeff f.toReal S ^ 2 := by
  let ε : ℝ := 1 / 8
  let J := friedgutCoordinates f ε
  let k := friedgutDegree f ε
  have hI : 0 < totalInfluence f.toReal := by
    have hpoincare := variance_le_totalInfluence f.toReal
    linarith
  have hconcentration := friedgut_spectrum_concentrated f
    (show 0 < ε by norm_num [ε]) hI
  have houtside :
      fourierWeightOutside f.toReal {S | S ⊆ J ∧ S.card ≤ k} ≤ 1 / 4 := by
    change fourierWeightOutside f.toReal
      {S | S ⊆ friedgutCoordinates f (1 / 8 : ℝ) ∧
        S.card ≤ friedgutDegree f (1 / 8 : ℝ)} ≤ 1 / 4
    change fourierWeightOutside f.toReal
      {S | S ⊆ friedgutCoordinates f (1 / 8 : ℝ) ∧
        S.card ≤ friedgutDegree f (1 / 8 : ℝ)} ≤ 2 * (1 / 8 : ℝ)
      at hconcentration
    norm_num at hconcentration ⊢
    exact hconcentration
  have hpartition := sum_fourierWeight_mem_add_outside_eq_one f
    (lowDegreeSubsets J k)
  have hins :
      (3 / 4 : ℝ) ≤
        ∑ S ∈ lowDegreeSubsets J k, fourierCoeff f.toReal S ^ 2 := by
    have hfamilySet :
        (↑(lowDegreeSubsets J k) : Set (Finset (Fin n))) =
          {S | S ⊆ J ∧ S.card ≤ k} := by
      ext S
      simp
    rw [hfamilySet] at hpartition
    linarith
  have hempty : fourierCoeff f.toReal ∅ ^ 2 ≤ 1 / 2 := by
    have hvariance := (variance_eq_four_mul_probabilities f).1
    rw [mean_eq_fourierCoeff_empty] at hvariance
    linarith
  have hemptyMem : ∅ ∈ lowDegreeSubsets J k := by simp
  have herase := Finset.sum_erase_add
    (s := lowDegreeSubsets J k)
    (f := fun S ↦ fourierCoeff f.toReal S ^ 2) hemptyMem
  change (1 / 4 : ℝ) ≤
    ∑ S ∈ (lowDegreeSubsets J k).erase ∅, fourierCoeff f.toReal S ^ 2
  linarith [herase]

/-- Corollary 9.32 with all hidden constants exposed: a nonempty coefficient of degree at most
`ceil(8 I[f])` has at least the reciprocal of four times the displayed family-size bound. -/
theorem exists_large_lowDegree_fourierCoeff
    (f : BooleanFunction n) (hvar : (1 / 2 : ℝ) ≤ variance f.toReal) :
    ∃ S : Finset (Fin n),
      S ≠ ∅ ∧
      S.card ≤ friedgutDegree f (1 / 8 : ℝ) ∧
      1 / (4 * (((friedgutDegree f (1 / 8 : ℝ) + 1) *
        ((friedgutCoordinates f (1 / 8 : ℝ)).card + 1) ^
          friedgutDegree f (1 / 8 : ℝ) : ℕ) : ℝ)) ≤
        fourierCoeff f.toReal S ^ 2 := by
  let F := corollary9_32Family f
  let M : ℕ := (friedgutDegree f (1 / 8 : ℝ) + 1) *
    ((friedgutCoordinates f (1 / 8 : ℝ)).card + 1) ^
      friedgutDegree f (1 / 8 : ℝ)
  have hmass : (1 / 4 : ℝ) ≤
      ∑ S ∈ F, fourierCoeff f.toReal S ^ 2 := by
    simpa [F] using one_fourth_le_sum_corollary9_32Family f hvar
  have hcard : F.card ≤ M := by
    dsimp [F, M, corollary9_32Family]
    exact Finset.card_erase_le.trans
      (card_lowDegreeSubsets_le
        (friedgutCoordinates f (1 / 8 : ℝ))
        (friedgutDegree f (1 / 8 : ℝ)))
  have hMposNat : 0 < M := by
    dsimp [M]
    positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hMposNat
  have hFnonempty : F.Nonempty := by
    by_contra hF
    rw [Finset.not_nonempty_iff_eq_empty.mp hF] at hmass
    norm_num at hmass
  have hcardReal : (F.card : ℝ) ≤ M := by exact_mod_cast hcard
  have hconst :
      (∑ _S ∈ F, (1 / (4 * (M : ℝ)))) ≤ 1 / 4 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hden : 0 ≤ 1 / (4 * (M : ℝ)) := by positivity
    calc
      (F.card : ℝ) * (1 / (4 * (M : ℝ))) ≤
          (M : ℝ) * (1 / (4 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardReal hden
      _ = (1 / 4 : ℝ) := by field_simp
  have hexists : ∃ S ∈ F,
      1 / (4 * (M : ℝ)) ≤ fourierCoeff f.toReal S ^ 2 := by
    by_contra hnone
    push Not at hnone
    have hsumlt :
        (∑ S ∈ F, fourierCoeff f.toReal S ^ 2) <
          ∑ _S ∈ F, (1 / (4 * (M : ℝ))) := by
      exact Finset.sum_lt_sum_of_nonempty hFnonempty fun S hS ↦ hnone S hS
    exact (not_lt_of_ge hmass) (hsumlt.trans_le hconst)
  obtain ⟨S, hSF, hcoeff⟩ := hexists
  have hSmem := (mem_corollary9_32Family f S).mp hSF
  exact ⟨S, hSmem.2.2, hSmem.2.1, by simpa [M] using hcoeff⟩

/-- Remark 9.33: below variance one half, the empty Fourier coefficient is already large. -/
theorem one_half_le_fourierCoeff_empty_sq_of_variance_le
    (f : BooleanFunction n) (hvar : variance f.toReal ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ fourierCoeff f.toReal ∅ ^ 2 := by
  have hvariance := (variance_eq_four_mul_probabilities f).1
  rw [mean_eq_fourierCoeff_empty] at hvariance
  linarith

end FABL
