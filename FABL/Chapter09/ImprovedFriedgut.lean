/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.Friedgut
import FABL.Chapter09.HypercontractiveApplications
import FABL.Chapter05.LTFNoiseSensitivityDerivative

/-!
# Improved Friedgut bounds and the LTF specialization

Book items: Remark 9.29, Corollary 9.31, and Exercise 9.31.

The module replaces the one-third stable-influence estimate in Theorem 9.28 by Corollary 9.25.
For the book-relevant range `0 < eta <= 1`, this gives the displayed constant
`C(eta) = (2 / eta + 1)^2`.  The LTF corollary uses the stated range
`0 < epsilon, eta <= 1/2` and an explicit integral `O(1 / epsilon^2)` cutoff.

The external stronger junta theorem mentioned after Corollary 9.31 is not used or represented
as a production assumption.
-/

open Finset Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Exercise 9.31 / Remark 9.29 -/

/-- The correlation parameter `eta / (2 + eta)` used with Corollary 9.25. -/
noncomputable def improvedFriedgutRho (eta : ℝ) : ℝ :=
  eta / (2 + eta)

/-- Remark 9.29's explicit constant `C(eta)`. -/
noncomputable def improvedFriedgutConstant (eta : ℝ) : ℝ :=
  (2 / eta + 1) ^ 2

theorem improvedFriedgutRho_pos {eta : ℝ} (heta : 0 < eta) :
    0 < improvedFriedgutRho eta := by
  unfold improvedFriedgutRho
  positivity

theorem improvedFriedgutRho_le_one {eta : ℝ} (heta : 0 < eta) :
    improvedFriedgutRho eta ≤ 1 := by
  unfold improvedFriedgutRho
  apply (div_le_one (by linarith)).2
  linarith

theorem improvedFriedgutRho_lt_one {eta : ℝ} (heta : 0 < eta) :
    improvedFriedgutRho eta < 1 := by
  unfold improvedFriedgutRho
  rw [div_lt_one (by linarith)]
  linarith

theorem improvedFriedgutConstant_eq_inv_rho_sq
    {eta : ℝ} (heta : 0 < eta) :
    improvedFriedgutConstant eta = (improvedFriedgutRho eta)⁻¹ ^ 2 := by
  unfold improvedFriedgutConstant improvedFriedgutRho
  have heta0 : eta ≠ 0 := ne_of_gt heta
  have hsum0 : 2 + eta ≠ 0 := ne_of_gt (by linarith)
  field_simp [heta0, hsum0]

theorem two_div_eta_add_one_eq_inv_improvedFriedgutRho
    {eta : ℝ} (heta : 0 < eta) :
    2 / eta + 1 = (improvedFriedgutRho eta)⁻¹ := by
  unfold improvedFriedgutRho
  have heta0 : eta ≠ 0 := ne_of_gt heta
  have hsum0 : 2 + eta ≠ 0 := ne_of_gt (by linarith)
  field_simp [heta0, hsum0]

/-- The all-positive-`eta` constant furnished directly by the parameterized proof. -/
noncomputable def improvedFriedgutGeneralConstant (eta : ℝ) : ℝ :=
  (2 / eta + 1) ^ (1 + eta : ℝ)

theorem improvedFriedgutGeneralConstant_eq_inv_rho_rpow
    {eta : ℝ} (heta : 0 < eta) :
    improvedFriedgutGeneralConstant eta =
      (improvedFriedgutRho eta)⁻¹ ^ (1 + eta : ℝ) := by
  unfold improvedFriedgutGeneralConstant
  rw [two_div_eta_add_one_eq_inv_improvedFriedgutRho heta]

/-- Low-degree coordinate mass controlled by stable influence at an arbitrary positive
correlation.  This is the parameterized version of the first estimate in Theorem 9.28. -/
theorem lowDegreeCoordinateMass_le_inv_rho_pow_mul_stableInfluence
    (f : BooleanFunction n) (i : Fin n) (k : ℕ)
    {rho : ℝ} (hrhoPos : 0 < rho) (hrhoOne : rho ≤ 1) :
    lowDegreeCoordinateMass f i k ≤
      rho⁻¹ ^ k * stableInfluence rho f.toReal i := by
  classical
  unfold lowDegreeCoordinateMass stableInfluence
  simp only [Finset.sum_filter]
  calc
    (∑ S, if i ∈ S ∧ S.card ≤ k then fourierCoeff f.toReal S ^ 2 else 0) ≤
        ∑ S, rho⁻¹ ^ k *
          (if i ∈ S then rho ^ (S.card - 1) * fourierCoeff f.toReal S ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hS : i ∈ S ∧ S.card ≤ k
      · rw [if_pos hS, if_pos hS.1]
        have hcardPos : 0 < S.card := Finset.card_pos.mpr ⟨i, hS.1⟩
        have hexp : S.card - 1 ≤ k := by omega
        have hpowBase : rho ^ k ≤ rho ^ (S.card - 1) :=
          pow_le_pow_of_le_one hrhoPos.le hrhoOne hexp
        have hinvNonneg : 0 ≤ rho⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hrhoPos.le) _
        have hpow : 1 ≤ rho⁻¹ ^ k * rho ^ (S.card - 1) := by
          have hscaled := mul_le_mul_of_nonneg_left hpowBase hinvNonneg
          have hcancel : rho⁻¹ ^ k * rho ^ k = 1 := by
            rw [← mul_pow]
            field_simp
            simp
          rw [hcancel] at hscaled
          exact hscaled
        calc
          fourierCoeff f.toReal S ^ 2 =
              1 * fourierCoeff f.toReal S ^ 2 := by ring
          _ ≤ (rho⁻¹ ^ k * rho ^ (S.card - 1)) *
              fourierCoeff f.toReal S ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = rho⁻¹ ^ k *
              (rho ^ (S.card - 1) * fourierCoeff f.toReal S ^ 2) := by ring
      · rw [if_neg hS]
        positivity
    _ = rho⁻¹ ^ k *
        ∑ S, if i ∈ S then rho ^ (S.card - 1) *
          fourierCoeff f.toReal S ^ 2 else 0 := by
      rw [Finset.mul_sum]

/-- Corollary 9.25 at the parameter of Remark 9.29, charged against a coordinate threshold. -/
theorem stableInfluence_improvedFriedgutRho_le
    (f : BooleanFunction n) (i : Fin n)
    {eta tau : ℝ} (heta : 0 < eta) (_htau : 0 < tau)
    (hi : booleanInfluence f i < tau) :
    stableInfluence (improvedFriedgutRho eta) f.toReal i ≤
      tau ^ (1 / (1 + eta) : ℝ) * booleanInfluence f i := by
  let rho := improvedFriedgutRho eta
  let b : ℝ := 1 / (1 + eta)
  have hrho : rho ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(improvedFriedgutRho_pos heta).le, improvedFriedgutRho_le_one heta⟩
  have hb : 0 < b := by dsimp only [b]; positivity
  have hq : (2 / (1 + rho) : ℝ) = 1 + b := by
    dsimp only [rho, b, improvedFriedgutRho]
    field_simp [ne_of_gt heta, ne_of_gt (by linarith : 0 < 2 + eta),
      ne_of_gt (by linarith : 0 < 1 + eta)]
    ring
  have hinf0 : 0 ≤ booleanInfluence f i := by
    rw [booleanInfluence_eq_influence_toReal]
    exact influence_nonneg f.toReal i
  have hbase := stableInfluence_le_booleanInfluence_rpow f i rho hrho
  rw [hq] at hbase
  by_cases hinf : booleanInfluence f i = 0
  · rw [hinf, Real.zero_rpow (by linarith : (1 + b) ≠ 0)] at hbase
    simpa [hinf] using hbase
  · have hinfPos : 0 < booleanInfluence f i := lt_of_le_of_ne hinf0 (Ne.symm hinf)
    have hrpow := Real.rpow_le_rpow hinf0 (le_of_lt hi) hb.le
    rw [Real.rpow_add hinfPos, Real.rpow_one] at hbase
    calc
      stableInfluence rho f.toReal i ≤
          booleanInfluence f i * booleanInfluence f i ^ b := hbase
      _ ≤ booleanInfluence f i * tau ^ b :=
        mul_le_mul_of_nonneg_left hrpow hinf0
      _ = tau ^ b * booleanInfluence f i := by ring

/-- The improved influential-coordinate threshold. -/
noncomputable def improvedFriedgutThreshold
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) : ℝ :=
  (epsilon / totalInfluence f.toReal * improvedFriedgutRho eta ^ k) ^
    (1 + eta : ℝ)

theorem improvedFriedgutThreshold_pos
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    0 < improvedFriedgutThreshold f epsilon eta k := by
  unfold improvedFriedgutThreshold
  apply Real.rpow_pos_of_pos
  exact mul_pos (div_pos hepsilon hI) (pow_pos (improvedFriedgutRho_pos heta) k)

/-- Taking the `1 / (1 + eta)` power of the improved threshold recovers the quantity
which cancels the low-degree stable-influence estimate. -/
theorem improvedFriedgutThreshold_rpow
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    improvedFriedgutThreshold f epsilon eta k ^ (1 / (1 + eta) : ℝ) =
      epsilon / totalInfluence f.toReal * improvedFriedgutRho eta ^ k := by
  let base := epsilon / totalInfluence f.toReal * improvedFriedgutRho eta ^ k
  have hbase : 0 < base := by
    dsimp only [base]
    exact mul_pos (div_pos hepsilon hI) (pow_pos (improvedFriedgutRho_pos heta) k)
  unfold improvedFriedgutThreshold
  change (base ^ (1 + eta : ℝ)) ^ (1 / (1 + eta) : ℝ) = base
  rw [← Real.rpow_mul hbase.le]
  have hone : (1 + eta) * (1 / (1 + eta)) = (1 : ℝ) := by
    field_simp [ne_of_gt (by linarith : 0 < 1 + eta)]
  rw [hone, Real.rpow_one]

/-- The improved low-degree mass bound obtained by summing Corollary 9.25 only over
noninfluential coordinates. -/
theorem lowDegreeOutsideInfluentialMass_le_improved
    (f : BooleanFunction n) {eta tau : ℝ}
    (heta : 0 < eta) (htau : 0 < tau) (k : ℕ) :
    lowDegreeOutsideInfluentialMass f tau k ≤
      (improvedFriedgutRho eta)⁻¹ ^ k * tau ^ (1 / (1 + eta) : ℝ) *
        totalInfluence f.toReal := by
  let rho := improvedFriedgutRho eta
  let b : ℝ := 1 / (1 + eta)
  have hrhoPos : 0 < rho := improvedFriedgutRho_pos heta
  have hrhoOne : rho ≤ 1 := improvedFriedgutRho_le_one heta
  calc
    lowDegreeOutsideInfluentialMass f tau k ≤
        ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦
          i ∉ influentialCoordinates f tau), lowDegreeCoordinateMass f i k :=
      lowDegreeOutsideInfluentialMass_le_sum_coordinateMass f tau k
    _ ≤ ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦
          i ∉ influentialCoordinates f tau),
        rho⁻¹ ^ k * tau ^ b * booleanInfluence f i := by
      apply Finset.sum_le_sum
      intro i hi
      have hiJ := (Finset.mem_filter.mp hi).2
      have hstable := stableInfluence_improvedFriedgutRho_le
        f i heta htau ((not_mem_influentialCoordinates f tau i).mp hiJ)
      calc
        lowDegreeCoordinateMass f i k ≤
            rho⁻¹ ^ k * stableInfluence rho f.toReal i :=
          lowDegreeCoordinateMass_le_inv_rho_pow_mul_stableInfluence
            f i k hrhoPos hrhoOne
        _ ≤ rho⁻¹ ^ k * (tau ^ b * booleanInfluence f i) :=
          mul_le_mul_of_nonneg_left hstable
            (pow_nonneg (inv_nonneg.mpr hrhoPos.le) _)
        _ = rho⁻¹ ^ k * tau ^ b * booleanInfluence f i := by ring
    _ ≤ ∑ i : Fin n,
        rho⁻¹ ^ k * tau ^ b * booleanInfluence f i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      intro i _ _
      exact mul_nonneg
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr hrhoPos.le) _)
          (Real.rpow_nonneg htau.le _)) (by
            rw [booleanInfluence_eq_influence_toReal]
            exact influence_nonneg f.toReal i)
    _ = rho⁻¹ ^ k * tau ^ b * totalInfluence f.toReal := by
      rw [totalInfluence]
      simp_rw [← booleanInfluence_eq_influence_toReal]
      rw [← Finset.mul_sum]

/-- At the improved threshold, the low-degree Fourier mass outside the influential set is at
most `epsilon`. -/
theorem lowDegreeOutsideInfluentialMass_improvedThreshold_le
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    lowDegreeOutsideInfluentialMass f
        (improvedFriedgutThreshold f epsilon eta k) k ≤ epsilon := by
  have htau := improvedFriedgutThreshold_pos f hepsilon heta k hI
  have hbase := lowDegreeOutsideInfluentialMass_le_improved
    f heta htau k
  calc
    lowDegreeOutsideInfluentialMass f
        (improvedFriedgutThreshold f epsilon eta k) k ≤
      (improvedFriedgutRho eta)⁻¹ ^ k *
          improvedFriedgutThreshold f epsilon eta k ^
            (1 / (1 + eta) : ℝ) * totalInfluence f.toReal := hbase
    _ = epsilon := by
      rw [improvedFriedgutThreshold_rpow f hepsilon heta k hI]
      have hrho0 : improvedFriedgutRho eta ≠ 0 :=
        ne_of_gt (improvedFriedgutRho_pos heta)
      have hI0 : totalInfluence f.toReal ≠ 0 := ne_of_gt hI
      have hcancel : (improvedFriedgutRho eta)⁻¹ ^ k *
          improvedFriedgutRho eta ^ k = 1 := by
        rw [← mul_pow]
        field_simp [hrho0]
        simp
      calc
        (improvedFriedgutRho eta)⁻¹ ^ k *
              (epsilon / totalInfluence f.toReal * improvedFriedgutRho eta ^ k) *
            totalInfluence f.toReal =
            epsilon / totalInfluence f.toReal *
              ((improvedFriedgutRho eta)⁻¹ ^ k *
                improvedFriedgutRho eta ^ k) * totalInfluence f.toReal := by ring
        _ = epsilon := by rw [hcancel]; field_simp [hI0]

/-- The Fourier family in the improved form of Theorem 9.28. -/
def improvedFriedgutFamily
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) : Set (Finset (Fin n)) :=
  {S | S ⊆ influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k)} ∪
    {S | k < S.card}

theorem fourierWeightOutside_improvedFriedgutFamily
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) :
    fourierWeightOutside f.toReal (improvedFriedgutFamily f epsilon eta k) =
      lowDegreeOutsideInfluentialMass f
        (improvedFriedgutThreshold f epsilon eta k) k := by
  classical
  unfold fourierWeightOutside lowDegreeOutsideInfluentialMass
    improvedFriedgutFamily fourierWeight
  congr 1
  ext S
  simp [not_lt, and_comm]

/-- Remark 9.29's first spectral-concentration conclusion. -/
theorem improvedFriedgut_spectrum_concentrated
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    IsFourierSpectrumConcentratedOn f.toReal epsilon
      (improvedFriedgutFamily f epsilon eta k) := by
  unfold IsFourierSpectrumConcentratedOn
  rw [fourierWeightOutside_improvedFriedgutFamily]
  exact lowDegreeOutsideInfluentialMass_improvedThreshold_le
    f hepsilon heta k hI

/-- Remark 9.29's explicit influential-coordinate upper bound. -/
noncomputable def improvedFriedgutJuntaSizeTerm
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) : ℝ :=
  totalInfluence f.toReal ^ (2 + eta : ℝ) /
      epsilon ^ (1 + eta : ℝ) * improvedFriedgutConstant eta ^ k

/-- The direct all-`eta > 0` coordinate bound.  For `eta <= 1`, the following results sharpen
this to Remark 9.29's square constant. -/
noncomputable def improvedFriedgutGeneralJuntaSizeTerm
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) : ℝ :=
  totalInfluence f.toReal ^ (2 + eta : ℝ) /
      epsilon ^ (1 + eta : ℝ) * improvedFriedgutGeneralConstant eta ^ k

/-- Commuting the natural and real powers in the all-`eta` constant. -/
theorem improvedFriedgutGeneralConstant_pow
    {eta : ℝ} (heta : 0 < eta) (k : ℕ) :
    improvedFriedgutGeneralConstant eta ^ k =
      ((improvedFriedgutRho eta)⁻¹ ^ k) ^ (1 + eta : ℝ) := by
  let rho := improvedFriedgutRho eta
  let a : ℝ := 1 + eta
  have hrhoInv : 0 ≤ rho⁻¹ := inv_nonneg.mpr (improvedFriedgutRho_pos heta).le
  rw [improvedFriedgutGeneralConstant_eq_inv_rho_rpow heta]
  change (rho⁻¹ ^ a) ^ k = (rho⁻¹ ^ k) ^ a
  rw [← Real.rpow_natCast (rho⁻¹ ^ a) k,
    ← Real.rpow_mul hrhoInv a (k : ℝ),
    ← Real.rpow_natCast rho⁻¹ k,
    ← Real.rpow_mul hrhoInv (k : ℝ) a]
  congr 1
  ring

/-- Exact cardinal-quotient identity for every `eta > 0`. -/
theorem improvedFriedgut_generalDenominator_identity
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    totalInfluence f.toReal /
        improvedFriedgutThreshold f epsilon eta k =
      improvedFriedgutGeneralJuntaSizeTerm f epsilon eta k := by
  let I := totalInfluence f.toReal
  let rho := improvedFriedgutRho eta
  let a : ℝ := 1 + eta
  have hI' : 0 < I := hI
  have hrho : 0 < rho := improvedFriedgutRho_pos heta
  have hbase : 0 < epsilon / I * rho ^ k :=
    mul_pos (div_pos hepsilon hI') (pow_pos hrho _)
  have hepsilonPow : epsilon ^ a ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hepsilon a)
  have hIPow : I ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hI' a)
  have hrhoPow : rho ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hrho)
  have hbaseCancel : rho⁻¹ ^ k * rho ^ k = 1 := by
    rw [← mul_pow]
    field_simp [ne_of_gt hrho]
    simp
  have hcancel :
      improvedFriedgutGeneralConstant eta ^ k * (rho ^ k) ^ a = 1 := by
    rw [improvedFriedgutGeneralConstant_pow heta]
    rw [← Real.mul_rpow
      (pow_nonneg (inv_nonneg.mpr hrho.le) _)
      (pow_nonneg hrho.le _), hbaseCancel, Real.one_rpow]
  have hIpowAdd : I ^ (2 + eta : ℝ) = I * I ^ a := by
    rw [show (2 + eta : ℝ) = 1 + a by dsimp only [a]; ring,
      Real.rpow_add hI', Real.rpow_one]
  unfold improvedFriedgutThreshold
  change I / (epsilon / I * rho ^ k) ^ a = _
  apply (div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hbase a))).2
  unfold improvedFriedgutGeneralJuntaSizeTerm
  dsimp only [I, rho, a] at hepsilonPow hIPow hcancel hIpowAdd ⊢
  rw [Real.mul_rpow (div_nonneg hepsilon.le hI.le) (pow_nonneg hrho.le _),
    Real.div_rpow hepsilon.le hI.le, hIpowAdd]
  field_simp [hepsilonPow, hIPow]
  nlinarith [hcancel]

/-- The improved coordinate bound valid for every positive `eta`, with the direct
`(2/eta+1)^(1+eta)` constant. -/
theorem card_improvedFriedgutCoordinates_le_general
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta)
    (k : ℕ) (hI : 0 < totalInfluence f.toReal) :
    ((influentialCoordinates f
        (improvedFriedgutThreshold f epsilon eta k)).card : ℝ) ≤
      improvedFriedgutGeneralJuntaSizeTerm f epsilon eta k := by
  have htau := improvedFriedgutThreshold_pos f hepsilon heta k hI
  calc
    ((influentialCoordinates f
        (improvedFriedgutThreshold f epsilon eta k)).card : ℝ) ≤
        totalInfluence f.toReal /
          improvedFriedgutThreshold f epsilon eta k :=
      card_influentialCoordinates_le_div f htau
    _ = improvedFriedgutGeneralJuntaSizeTerm f epsilon eta k :=
      improvedFriedgut_generalDenominator_identity f hepsilon heta k hI

/-- In the book-relevant range `eta <= 1`, the improved threshold is bounded below by the
quantity whose reciprocal produces `C(eta)^k`. -/
theorem improvedFriedgutThreshold_lower
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (hetaOne : eta ≤ 1)
    (k : ℕ) (hI : 0 < totalInfluence f.toReal) :
    (epsilon / totalInfluence f.toReal) ^ (1 + eta : ℝ) *
        (improvedFriedgutRho eta ^ k) ^ 2 ≤
      improvedFriedgutThreshold f epsilon eta k := by
  have hrhoPos := improvedFriedgutRho_pos heta
  have hrhoOne := improvedFriedgutRho_le_one heta
  have hrhoPowPos : 0 < improvedFriedgutRho eta ^ k := pow_pos hrhoPos _
  have hrhoPowOne : improvedFriedgutRho eta ^ k ≤ 1 :=
    pow_le_one₀ hrhoPos.le hrhoOne
  have hpow : (improvedFriedgutRho eta ^ k) ^ (2 : ℝ) ≤
      (improvedFriedgutRho eta ^ k) ^ (1 + eta : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hrhoPowPos hrhoPowOne (by linarith)
  have hpowNat : (improvedFriedgutRho eta ^ k) ^ (2 : ℕ) ≤
      (improvedFriedgutRho eta ^ k) ^ (1 + eta : ℝ) := by
    rw [← Real.rpow_natCast (improvedFriedgutRho eta ^ k) 2]
    exact hpow
  unfold improvedFriedgutThreshold
  rw [Real.mul_rpow (div_nonneg hepsilon.le hI.le) (pow_nonneg hrhoPos.le _)]
  exact mul_le_mul_of_nonneg_left hpowNat
    (Real.rpow_nonneg (div_nonneg hepsilon.le hI.le) _)

/-- The algebraic reciprocal identity behind the displayed size in Remark 9.29. -/
theorem improvedFriedgut_bookDenominator_identity
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal) :
    totalInfluence f.toReal /
        ((epsilon / totalInfluence f.toReal) ^ (1 + eta : ℝ) *
          (improvedFriedgutRho eta ^ k) ^ 2) =
      improvedFriedgutJuntaSizeTerm f epsilon eta k := by
  let I := totalInfluence f.toReal
  let rho := improvedFriedgutRho eta
  let a : ℝ := 1 + eta
  have hI' : 0 < I := hI
  have hrho : 0 < rho := improvedFriedgutRho_pos heta
  have hepsilonPow : epsilon ^ a ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hepsilon a)
  have hIPow : I ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hI' a)
  have hrhoPow : rho ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hrho)
  have hcancel : (1 / rho ^ 2) ^ k * (rho ^ k) ^ 2 = 1 := by
    have hpowers : (rho ^ k) ^ 2 = (rho ^ 2) ^ k := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [hpowers, one_div_pow]
    field_simp [ne_of_gt hrho]
  have hIpowAdd : I ^ (2 + eta : ℝ) = I * I ^ a := by
    rw [show (2 + eta : ℝ) = 1 + a by dsimp only [a]; ring,
      Real.rpow_add hI', Real.rpow_one]
  have hdenPos : 0 < (epsilon / I) ^ a * (rho ^ k) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hepsilon hI') a) (sq_pos_of_ne_zero hrhoPow)
  apply (div_eq_iff (ne_of_gt hdenPos)).2
  unfold improvedFriedgutJuntaSizeTerm
  dsimp only [I, rho, a] at hIpowAdd hepsilonPow hIPow hrhoPow hcancel hdenPos ⊢
  rw [improvedFriedgutConstant_eq_inv_rho_sq heta,
    Real.div_rpow hepsilon.le hI.le, hIpowAdd]
  field_simp [hepsilonPow, hIPow]
  nlinarith [hcancel]

/-- Remark 9.29's improved coordinate-cardinality estimate. -/
theorem card_improvedFriedgutCoordinates_le
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (hetaOne : eta ≤ 1)
    (k : ℕ) (hI : 0 < totalInfluence f.toReal) :
    ((influentialCoordinates f
        (improvedFriedgutThreshold f epsilon eta k)).card : ℝ) ≤
      improvedFriedgutJuntaSizeTerm f epsilon eta k := by
  have htau := improvedFriedgutThreshold_pos f hepsilon heta k hI
  have hthreshold := improvedFriedgutThreshold_lower
    f hepsilon heta hetaOne k hI
  have hlowerPos : 0 <
      (epsilon / totalInfluence f.toReal) ^ (1 + eta : ℝ) *
        (improvedFriedgutRho eta ^ k) ^ 2 := by
    exact mul_pos
      (Real.rpow_pos_of_pos (div_pos hepsilon hI) (1 + eta))
      (sq_pos_of_ne_zero (pow_ne_zero _ (ne_of_gt (improvedFriedgutRho_pos heta))))
  calc
    ((influentialCoordinates f
        (improvedFriedgutThreshold f epsilon eta k)).card : ℝ) ≤
        totalInfluence f.toReal /
          improvedFriedgutThreshold f epsilon eta k :=
      card_influentialCoordinates_le_div f htau
    _ ≤ totalInfluence f.toReal /
        ((epsilon / totalInfluence f.toReal) ^ (1 + eta : ℝ) *
          (improvedFriedgutRho eta ^ k) ^ 2) := by
      exact div_le_div_of_nonneg_left (totalInfluence_nonneg f.toReal)
        hlowerPos hthreshold
    _ = improvedFriedgutJuntaSizeTerm f epsilon eta k :=
      improvedFriedgut_bookDenominator_identity f hepsilon heta k hI

/-- The low-degree family supported on the improved influential-coordinate set. -/
def improvedFriedgutSmallFamily
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) : Set (Finset (Fin n)) :=
  {S | S ⊆ influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k) ∧
    S.card ≤ k}

theorem fourierWeightOutside_improvedFriedgutSmallFamily_le_add
    (f : BooleanFunction n) (epsilon eta : ℝ) (k : ℕ) :
    fourierWeightOutside f.toReal (improvedFriedgutSmallFamily f epsilon eta k) ≤
      fourierWeightOutside f.toReal (improvedFriedgutFamily f epsilon eta k) +
        fourierWeightAbove k f.toReal := by
  classical
  unfold fourierWeightOutside improvedFriedgutSmallFamily improvedFriedgutFamily
    fourierWeightAbove
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hJ : S ⊆
      influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k)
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

/-- Remark 9.29's two-sided concentration conclusion after adding a degree-`k` tail bound. -/
theorem improvedFriedgut_small_spectrum_concentrated
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal epsilon k) :
    IsFourierSpectrumConcentratedOn f.toReal (2 * epsilon)
      (improvedFriedgutSmallFamily f epsilon eta k) := by
  have hfirst := improvedFriedgut_spectrum_concentrated f hepsilon heta k hI
  unfold IsFourierSpectrumConcentratedOn at hfirst ⊢
  have htail : fourierWeightAbove k f.toReal ≤ epsilon := by
    simpa [IsFourierSpectrumConcentratedUpTo, fourierWeightAboveReal_natCast] using hdegree
  exact (fourierWeightOutside_improvedFriedgutSmallFamily_le_add
    f epsilon eta k).trans (by linarith)

/-- The rounded conditional expectation at the improved coordinate threshold is
`epsilon`-close to the original Boolean function. -/
theorem improvedFriedgut_coordinateJunta_close
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (k : ℕ)
    (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal epsilon k) :
    relativeHammingDist f
      (coordinateJuntaApproximation f
        (influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k))) ≤
      epsilon := by
  let J := influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k)
  have hsmall := improvedFriedgut_small_spectrum_concentrated
    f hepsilon heta k hI hdegree
  have hfamilies : improvedFriedgutSmallFamily f epsilon eta k ⊆
      {S | S ⊆ J} := by
    intro S hS
    exact hS.1
  have hsubsetMass : fourierWeightOutside f.toReal {S | S ⊆ J} ≤ 2 * epsilon :=
    (fourierWeightOutside_antitone f.toReal hfamilies).trans hsmall
  have hround := two_mul_relativeHammingDist_coordinateJuntaApproximation_le f J
  dsimp only [J] at hround ⊢
  nlinarith

/-- The all-positive-`eta` junta conclusion with the direct
`(2 / eta + 1)^(1 + eta)` constant. -/
theorem improvedFriedgut_exists_close_junta_general
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta)
    (k : ℕ) (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal epsilon k) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ improvedFriedgutGeneralJuntaSizeTerm f epsilon eta k ∧
      IsFourierSpectrumConcentratedOn f.toReal (2 * epsilon)
        {S | S ⊆ J ∧ S.card ≤ k} ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ epsilon := by
  let J := influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k)
  let g := coordinateJuntaApproximation f J
  refine ⟨J, g, ?_, ?_, coordinateJuntaApproximation_isKJunta f J, ?_⟩
  · exact card_improvedFriedgutCoordinates_le_general f hepsilon heta k hI
  · simpa [J, improvedFriedgutSmallFamily] using
      improvedFriedgut_small_spectrum_concentrated f hepsilon heta k hI hdegree
  · simpa [J, g] using
      improvedFriedgut_coordinateJunta_close f hepsilon heta k hI hdegree

/-- Exercise 9.31 / Remark 9.29: the improved explicit junta conclusion. -/
theorem improvedFriedgut_exists_close_junta
    (f : BooleanFunction n) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (heta : 0 < eta) (hetaOne : eta ≤ 1)
    (k : ℕ) (hI : 0 < totalInfluence f.toReal)
    (hdegree : IsFourierSpectrumConcentratedUpTo f.toReal epsilon k) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ improvedFriedgutJuntaSizeTerm f epsilon eta k ∧
      IsFourierSpectrumConcentratedOn f.toReal (2 * epsilon)
        {S | S ⊆ J ∧ S.card ≤ k} ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ epsilon := by
  let J := influentialCoordinates f (improvedFriedgutThreshold f epsilon eta k)
  let g := coordinateJuntaApproximation f J
  refine ⟨J, g, ?_, ?_, coordinateJuntaApproximation_isKJunta f J, ?_⟩
  · exact card_improvedFriedgutCoordinates_le f hepsilon heta hetaOne k hI
  · simpa [J, improvedFriedgutSmallFamily] using
      improvedFriedgut_small_spectrum_concentrated f hepsilon heta k hI hdegree
  · simpa [J, g] using
      improvedFriedgut_coordinateJunta_close f hepsilon heta k hI hdegree

/-! ## Corollary 9.31: linear threshold functions -/

/-- An explicit integral realization of the LTF cutoff `O(1 / epsilon^2)`. -/
noncomputable def ltfImprovedFriedgutDegree (epsilon : ℝ) : ℕ :=
  ⌈16 / epsilon ^ 2⌉₊

/-- Peres's theorem gives `epsilon` Fourier concentration through the explicit LTF cutoff. -/
theorem ltf_spectrum_concentrated_up_to_improvedFriedgutDegree
    (f : BooleanFunction n) (hf : IsLinearThreshold f)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsFourierSpectrumConcentratedUpTo f.toReal epsilon
      (ltfImprovedFriedgutDegree epsilon) := by
  let d := ltfImprovedFriedgutDegree epsilon
  have hdCast : 16 / epsilon ^ 2 ≤ (d : ℝ) := by
    dsimp only [d, ltfImprovedFriedgutDegree]
    exact Nat.le_ceil _
  have hsq : (4 / epsilon) ^ 2 ≤ ((d + 1 : ℕ) : ℝ) := by
    calc
      (4 / epsilon) ^ 2 = 16 / epsilon ^ 2 := by ring
      _ ≤ (d : ℝ) := hdCast
      _ ≤ ((d + 1 : ℕ) : ℝ) := by norm_num
  have hsqrtLower : 4 / epsilon ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (div_nonneg (by norm_num) hepsilon.le) (by positivity)]
    exact hsq
  have hsqrtPos : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (by positivity)
  have hfour : 4 / Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ epsilon := by
    apply (div_le_iff₀ hsqrtPos).2
    have hmul := (div_le_iff₀ hepsilon).1 hsqrtLower
    nlinarith
  have htail := fourierWeightAbove_pred_le_four_div_sqrt_of_isLinearThreshold
    f hf (d + 1) (by omega)
  unfold IsFourierSpectrumConcentratedUpTo
  rw [fourierWeightAboveReal_natCast]
  simpa only [Nat.add_sub_cancel] using htail.trans hfour

/-- The explicit size used for Corollary 9.31.  Substituting
`ltfImprovedFriedgutDegree epsilon = ceil(16 / epsilon^2)` into Remark 9.29 gives the
book's `I[f]^(2+eta) * (1/eta)^(O(1/epsilon^2))` form.  The leading `1` totalizes the
constant-function case. -/
noncomputable def ltfImprovedFriedgutJuntaSizeBound
    (f : BooleanFunction n) (epsilon eta : ℝ) : ℝ :=
  1 + improvedFriedgutJuntaSizeTerm f epsilon eta
    (ltfImprovedFriedgutDegree epsilon)

/-- Corollary 9.31 with the spectral conclusion retained and all asymptotic constants made
explicit. -/
theorem ltf_improvedFriedgut_junta
    (f : BooleanFunction n) (hf : IsLinearThreshold f)
    {epsilon eta : ℝ}
    (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heta : eta ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ ltfImprovedFriedgutJuntaSizeBound f epsilon eta ∧
      IsFourierSpectrumConcentratedOn f.toReal (2 * epsilon)
        {S | S ⊆ J ∧ S.card ≤ ltfImprovedFriedgutDegree epsilon} ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ epsilon := by
  by_cases hIz : totalInfluence f.toReal = 0
  · refine ⟨∅, f, ?_, ?_, isKJunta_zero_of_totalInfluence_eq_zero f hIz, ?_⟩
    · dsimp [ltfImprovedFriedgutJuntaSizeBound, improvedFriedgutJuntaSizeTerm]
      norm_num only [Finset.card_empty, Nat.cast_zero]
      rw [hIz, Real.zero_rpow (by linarith [heta.1] : (2 + eta : ℝ) ≠ 0)]
      norm_num
    · have hfamily :
          {S : Finset (Fin n) | S ⊆ (∅ : Finset (Fin n))} =
            {S | S ⊆ (∅ : Finset (Fin n)) ∧
              S.card ≤ ltfImprovedFriedgutDegree epsilon} := by
          ext S
          simp only [Set.mem_setOf_eq, Finset.subset_empty]
          constructor
          · intro hS
            subst S
            simp
          · exact fun hS ↦ hS.1
      rw [← hfamily]
      exact spectrum_concentrated_on_empty_of_totalInfluence_eq_zero
        f hIz (mul_nonneg (by norm_num) hepsilon.1.le)
    · simp [relativeHammingDist, hammingDist, hepsilon.1.le]
  · have hI : 0 < totalInfluence f.toReal :=
      lt_of_le_of_ne (totalInfluence_nonneg f.toReal) (Ne.symm hIz)
    let k := ltfImprovedFriedgutDegree epsilon
    obtain ⟨J, g, hcard, hspectrum, hjunta, hclose⟩ :=
      improvedFriedgut_exists_close_junta f hepsilon.1 heta.1
        ((heta.2.trans (by norm_num : (1 / 2 : ℝ) < 1)).le) k hI
        (ltf_spectrum_concentrated_up_to_improvedFriedgutDegree f hf hepsilon.1)
    refine ⟨J, g, ?_, ?_, hjunta, hclose⟩
    · dsimp only [ltfImprovedFriedgutJuntaSizeBound]
      exact hcard.trans (le_add_of_nonneg_left (by norm_num))
    · simpa only [k] using hspectrum

/-- Corollary 9.31 in its book-facing existence form. -/
theorem corollary9_31_ltf_close_to_junta
    (f : BooleanFunction n) (hf : IsLinearThreshold f)
    {epsilon eta : ℝ}
    (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (heta : eta ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ (J : Finset (Fin n)) (g : BooleanFunction n),
      (J.card : ℝ) ≤ ltfImprovedFriedgutJuntaSizeBound f epsilon eta ∧
      IsKJunta g J.card ∧ relativeHammingDist f g ≤ epsilon := by
  obtain ⟨J, g, hcard, _hspectrum, hjunta, hclose⟩ :=
    ltf_improvedFriedgut_junta f hf hepsilon heta
  exact ⟨J, g, hcard, hjunta, hclose⟩

end FABL
