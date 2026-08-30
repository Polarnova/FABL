/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.HypercontractiveApplications
import FABL.Chapter04.KKL

/-!
# Improved KKL constants

Book item: Exercise 9.30(a)--(c).

The fixed one-third argument from Chapter 4 is parameterized by
`rho = (1-delta)/(1+delta)`.  Corollary 9.25 then gives the sharp
`delta`-power upper bound on total stable influence, yielding the displayed parameterized
edge-isoperimetric estimate and the refined choice
`delta = 1/(2 * (I/Var)^(1/3))`.  The final argument distinguishes the two ranges of normalized
total influence and obtains the sharp asymptotic KKL constant with the explicit error
`1 / sqrt (log n)`.
-/

open Finset Set
open scoped BigOperators BooleanCube Real

@[expose] public section

namespace FABL

variable {n : ℕ}

/-- The general spectral Jensen lower bound used in Exercise 9.30. -/
theorem variance_mul_rho_rpow_sub_one_le_totalStableInfluence
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal)
    (rho : ℝ) (hrho : rho ∈ Set.Ioc (0 : ℝ) 1) :
    variance f.toReal *
        rho ^ (totalInfluence f.toReal / variance f.toReal - 1) ≤
      totalStableInfluence rho f.toReal := by
  let V := variance f.toReal
  let I := totalInfluence f.toReal
  let frequencies := Finset.univ.filter fun S : Finset (Fin n) ↦ S ≠ ∅
  let weight := fun S : Finset (Fin n) ↦ fourierCoeff f.toReal S ^ 2 / V
  have hV : 0 < V := hvar
  have hweight : ∀ S ∈ frequencies, 0 ≤ weight S := by
    intro S _
    exact div_nonneg (sq_nonneg _) hV.le
  have hweightSum : ∑ S ∈ frequencies, weight S = 1 := by
    calc
      (∑ S ∈ frequencies, weight S) =
          (∑ S ∈ frequencies, fourierCoeff f.toReal S ^ 2) / V := by
        simp only [weight, Finset.sum_div]
      _ = V / V := by
        rw [show (∑ S ∈ frequencies, fourierCoeff f.toReal S ^ 2) = V by
          simpa [frequencies, V] using
            (variance_eq_sum_sq_fourierCoeff f.toReal).2.symm]
      _ = 1 := div_self hV.ne'
  have hweightedCard :
      (∑ S ∈ frequencies, weight S * (S.card : ℝ)) = I / V := by
    calc
      (∑ S ∈ frequencies, weight S * (S.card : ℝ)) =
          (∑ S ∈ frequencies, (S.card : ℝ) * fourierCoeff f.toReal S ^ 2) / V := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro S _
        dsimp [weight]
        ring
      _ = (∑ S, (S.card : ℝ) * fourierCoeff f.toReal S ^ 2) / V := by
        congr 1
        rw [show frequencies = Finset.univ.filter
          (fun S : Finset (Fin n) ↦ S ≠ ∅) by rfl, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        by_cases hS : S = ∅ <;> simp [hS]
      _ = I / V := by rw [← totalInfluence_eq_sum_card_mul_sq_fourierCoeff]
  have hjensen :
      rho ^ (I / V) ≤
        ∑ S ∈ frequencies, weight S * rho ^ (S.card : ℝ) := by
    rw [← hweightedCard]
    convert
      (convexOn_rpow_left hrho.1).map_sum_le
        hweight hweightSum (fun _ _ ↦ Set.mem_univ _) using 1 <;> try rfl
  rw [totalStableInfluence_eq_sum_card_mul_rho_pow_mul_sq_fourierCoeff]
  calc
    variance f.toReal * rho ^
          (totalInfluence f.toReal / variance f.toReal - 1) =
        rho⁻¹ * V * rho ^ (I / V) := by
      change V * rho ^ (I / V - 1) =
        rho⁻¹ * V * rho ^ (I / V)
      have hrpowSub : rho ^ (I / V - 1) =
          rho ^ (I / V) / rho := by
        simpa only [Real.rpow_one] using Real.rpow_sub hrho.1 (I / V) 1
      rw [hrpowSub]
      field_simp [hrho.1.ne']
    _ ≤ rho⁻¹ * V * (∑ S ∈ frequencies,
          weight S * rho ^ (S.card : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hjensen
        (mul_nonneg (inv_nonneg.mpr hrho.1.le) hV.le)
    _ = ∑ S ∈ frequencies,
          rho⁻¹ * rho ^ S.card * fourierCoeff f.toReal S ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      dsimp [weight]
      rw [Real.rpow_natCast]
      field_simp
    _ ≤ ∑ S ∈ frequencies,
          (S.card : ℝ) * rho ^ (S.card - 1) *
            fourierCoeff f.toReal S ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      have hSne : S ≠ ∅ := (Finset.mem_filter.mp hS).2
      have hcard : 1 ≤ S.card := Finset.one_le_card.mpr
        (Finset.nonempty_iff_ne_empty.mpr hSne)
      have hpow : rho ^ S.card = rho ^ (S.card - 1) * rho := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hpow]
      have hrhoInv : rho⁻¹ * (rho ^ (S.card - 1) * rho) =
          rho ^ (S.card - 1) := by
        field_simp [hrho.1.ne']
      rw [hrhoInv]
      have hcardReal : (1 : ℝ) ≤ S.card := by exact_mod_cast hcard
      have htermNonneg : 0 ≤ rho ^ (S.card - 1) *
          fourierCoeff f.toReal S ^ 2 :=
        mul_nonneg (pow_nonneg hrho.1.le _) (sq_nonneg _)
      nlinarith
    _ = ∑ S,
          (S.card : ℝ) * rho ^ (S.card - 1) *
            fourierCoeff f.toReal S ^ 2 := by
      rw [show frequencies = Finset.univ.filter
        (fun S : Finset (Fin n) ↦ S ≠ ∅) by rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S = ∅ <;> simp [hS]

/-- Corollary 9.25 summed over coordinates and bounded by maximum influence. -/
theorem totalStableInfluence_le_maximumInfluence_rpow_mul
    (f : BooleanFunction n) (delta rho : ℝ)
    (hdelta : 0 ≤ delta) (hrho : rho ∈ Set.Icc (0 : ℝ) 1)
    (hexponent : 2 / (1 + rho) = 1 + delta) :
    totalStableInfluence rho f.toReal ≤
      (maximumInfluence f) ^ delta * totalInfluence f.toReal := by
  unfold totalStableInfluence totalInfluence
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hstable := stableInfluence_le_booleanInfluence_rpow f i rho hrho
  rw [hexponent] at hstable
  have hi0 : 0 ≤ booleanInfluence f i := by
    rw [booleanInfluence_eq_influence_toReal]
    exact influence_nonneg f.toReal i
  have hiM : booleanInfluence f i ≤ maximumInfluence f :=
    booleanInfluence_le_maximumInfluence f i
  have hM0 : 0 ≤ maximumInfluence f := maximumInfluence_nonneg f
  have hpower : (booleanInfluence f i) ^ (1 + delta) ≤
      (maximumInfluence f) ^ delta * influence f.toReal i := by
    rw [← booleanInfluence_eq_influence_toReal]
    by_cases hi : booleanInfluence f i = 0
    · rw [hi, Real.zero_rpow (by linarith : 1 + delta ≠ 0)]
      simp
    · have hiPos : 0 < booleanInfluence f i := lt_of_le_of_ne hi0 (Ne.symm hi)
      rw [Real.rpow_add hiPos, Real.rpow_one]
      have hrpow := Real.rpow_le_rpow hi0 hiM hdelta
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hrpow hi0
  exact hstable.trans hpower

/-- The correlation parameter `rho = (1-delta)/(1+delta)` from Exercise 9.30. -/
noncomputable def exercise9_30Rho (delta : ℝ) : ℝ :=
  (1 - delta) / (1 + delta)

/-- The Exercise 9.30 correlation lies in `(0,1]`. -/
theorem exercise9_30Rho_mem_Ioc
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    exercise9_30Rho delta ∈ Set.Ioc (0 : ℝ) 1 := by
  unfold exercise9_30Rho
  have hnum : 0 < 1 - delta := by linarith [hdelta.2]
  have hden : 0 < 1 + delta := by linarith [hdelta.1]
  constructor
  · exact div_pos hnum hden
  · apply (div_le_one hden).2
    linarith [hdelta.1]

/-- The chosen correlation makes the stable-influence exponent exactly `1+delta`. -/
theorem exercise9_30_exponent_identity
    {delta : ℝ} (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    2 / (1 + exercise9_30Rho delta) = 1 + delta := by
  unfold exercise9_30Rho
  have hden : 1 + delta ≠ 0 := by linarith [hdelta.1]
  field_simp [hden]
  ring

/-- Exercise 9.30(a) in compact normalized form. -/
theorem exercise9_30_compact
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    ((exercise9_30Rho delta ^
        (totalInfluence f.toReal / variance f.toReal - 1) /
      (totalInfluence f.toReal / variance f.toReal)) ^ delta⁻¹) ≤
      maximumInfluence f := by
  let V := variance f.toReal
  let I := totalInfluence f.toReal
  let K := I / V
  let M := maximumInfluence f
  let rho := exercise9_30Rho delta
  have hV : 0 < V := hvar
  have hK : 1 ≤ K := by
    dsimp [K, I, V]
    exact (le_div_iff₀ hvar).2 (by
      simpa using variance_le_totalInfluence f.toReal)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hrho : rho ∈ Set.Ioc (0 : ℝ) 1 := exercise9_30Rho_mem_Ioc hdelta
  have hI : I = K * V := by
    dsimp [K]
    field_simp
  have hlower := variance_mul_rho_rpow_sub_one_le_totalStableInfluence
    f hvar rho hrho
  have hupper := totalStableInfluence_le_maximumInfluence_rpow_mul
    f delta rho hdelta.1.le ⟨hrho.1.le, hrho.2⟩
      (by simpa [rho] using exercise9_30_exponent_identity hdelta)
  have hchain : V * rho ^ (K - 1) ≤ M ^ delta * I := by
    exact hlower.trans hupper
  have hcancel : rho ^ (K - 1) ≤ M ^ delta * K := by
    have hchain' : rho ^ (K - 1) * V ≤ (M ^ delta * K) * V := by
      simpa [hI, mul_assoc, mul_comm, mul_left_comm] using hchain
    exact le_of_mul_le_mul_right hchain' hV
  have hdiv : rho ^ (K - 1) / K ≤ M ^ delta := by
    exact (div_le_iff₀ hKpos).2 (by simpa [mul_comm] using hcancel)
  have hbase0 : 0 ≤ rho ^ (K - 1) / K :=
    div_nonneg (Real.rpow_nonneg hrho.1.le _) hKpos.le
  have hMpos : 0 < M := by
    have hedge := edgeKKL f hvar
    have hpowPos : 0 < Real.rpow 9 (-K) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hleftPos : 0 < 9 * Real.rpow 9 (-K) / K ^ 2 :=
      div_pos (mul_pos (by norm_num) hpowPos) (sq_pos_of_pos hKpos)
    exact hleftPos.trans_le (by simpa [K, M] using hedge)
  have hraised := Real.rpow_le_rpow hbase0 hdiv (inv_nonneg.mpr hdelta.1.le)
  have hright : (M ^ delta) ^ delta⁻¹ = M := by
    rw [← Real.rpow_mul hMpos.le, mul_inv_cancel₀ hdelta.1.ne', Real.rpow_one]
  rw [hright] at hraised
  simpa [V, I, K, M, rho] using hraised

/-- Exercise 9.30(a) with the three normalized factors separated. -/
theorem exercise9_30_rho_form
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    (exercise9_30Rho delta)⁻¹ ^ delta⁻¹ *
        (totalInfluence f.toReal / variance f.toReal)⁻¹ ^ delta⁻¹ *
        exercise9_30Rho delta ^
          ((totalInfluence f.toReal / variance f.toReal) / delta) ≤
      maximumInfluence f := by
  let K := totalInfluence f.toReal / variance f.toReal
  let rho := exercise9_30Rho delta
  have hK : 1 ≤ K := by
    dsimp [K]
    exact (le_div_iff₀ hvar).2 (by
      simpa using variance_le_totalInfluence f.toReal)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hrho : 0 < rho := (exercise9_30Rho_mem_Ioc hdelta).1
  have hdeltaNe : delta ≠ 0 := hdelta.1.ne'
  have hcompact := exercise9_30_compact f hvar delta hdelta
  have heq :
      rho⁻¹ ^ delta⁻¹ * K⁻¹ ^ delta⁻¹ * rho ^ (K / delta) =
        (rho ^ (K - 1) / K) ^ delta⁻¹ := by
    rw [← Real.rpow_neg_eq_inv_rpow rho delta⁻¹]
    rw [show K / delta = K * delta⁻¹ by ring]
    rw [show rho ^ (-delta⁻¹) * K⁻¹ ^ delta⁻¹ *
        rho ^ (K * delta⁻¹) =
      (rho ^ (-delta⁻¹) * rho ^ (K * delta⁻¹)) *
        K⁻¹ ^ delta⁻¹ by ring]
    rw [← Real.rpow_add hrho]
    have hexp : -delta⁻¹ + K * delta⁻¹ = (K - 1) * delta⁻¹ := by ring
    rw [hexp]
    rw [Real.rpow_mul hrho.le]
    rw [div_eq_mul_inv, Real.mul_rpow
      (Real.rpow_nonneg hrho.le (K - 1)) (inv_nonneg.mpr hKpos.le)]
  rw [heq]
  simpa [K, rho] using hcompact

/-- Exercise 9.30(a), exactly in the displayed book parameterization. -/
theorem exercise9_30_parameterized
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal)
    (delta : ℝ) (hdelta : delta ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 + delta) / (1 - delta)) ^ (1 / delta) *
        (1 / (totalInfluence f.toReal / variance f.toReal)) ^ (1 / delta) *
        ((1 - delta) / (1 + delta)) ^
          ((totalInfluence f.toReal / variance f.toReal) / delta) ≤
      maximumInfluence f := by
  have h := exercise9_30_rho_form f hvar delta hdelta
  have hnum : 1 - delta ≠ 0 := by linarith [hdelta.2]
  have hden : 1 + delta ≠ 0 := by linarith [hdelta.1]
  have hinv : ((1 - delta) / (1 + delta))⁻¹ =
      (1 + delta) / (1 - delta) := by
    field_simp [hnum, hden]
  rw [show (1 / delta) = delta⁻¹ by rw [one_div],
    show (1 / (totalInfluence f.toReal / variance f.toReal)) =
      (totalInfluence f.toReal / variance f.toReal)⁻¹ by rw [one_div]]
  rw [← hinv]
  simpa [exercise9_30Rho] using h

/-- The logarithmic remainder in the elementary estimate used by Exercise 9.30(b). -/
noncomputable def exercise9_30LogRemainder (delta : ℝ) : ℝ :=
  Real.log (1 - delta) - Real.log (1 + delta) + 2 * delta + delta ^ 3

/-- The logarithmic remainder is nonnegative on `[0,1/2]`. -/
theorem exercise9_30LogRemainder_nonneg
    {delta : ℝ} (hdelta : delta ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ exercise9_30LogRemainder delta := by
  have hmono : MonotoneOn exercise9_30LogRemainder
      (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (1 / 2 : ℝ))
    · apply ContinuousOn.add
      · apply ContinuousOn.add
        · apply ContinuousOn.sub
          · exact Real.continuousOn_log.comp
              (continuousOn_const.sub continuousOn_id) (by
                intro x hx
                exact ne_of_gt (by linarith [hx.2]))
          · exact Real.continuousOn_log.comp
              (continuousOn_const.add continuousOn_id) (by
                intro x hx
                exact ne_of_gt (by linarith [hx.1]))
        · fun_prop
      · fun_prop
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
        simpa [interior_Icc] using hx
      have hminus : 1 - x ≠ 0 := by linarith [hx'.2]
      have hplus : 1 + x ≠ 0 := by linarith [hx'.1]
      unfold exercise9_30LogRemainder
      fun_prop
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
        simpa [interior_Icc] using hx
      have hminus : 1 - x ≠ 0 := by linarith [hx'.2]
      have hplus : 1 + x ≠ 0 := by linarith [hx'.1]
      have hdm : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y))
          (-(1 - x)⁻¹) x := by
        have hraw := (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).log hminus)
        have hfun : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y))
            ((0 - 1) / (1 - x)) x :=
          hraw.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ rfl
        exact hfun.congr_deriv (by field_simp [hminus]; norm_num)
      have hdp : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y))
          ((1 + x)⁻¹) x := by
        have hraw := (((hasDerivAt_const x 1).add (hasDerivAt_id x)).log hplus)
        have hfun : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y))
            ((0 + 1) / (1 + x)) x :=
          hraw.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ rfl
        exact hfun.congr_deriv (by field_simp [hplus]; norm_num)
      have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hcub : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
        have hraw := (hasDerivAt_id x).pow 3
        have hfunc : HasDerivAt (fun y : ℝ ↦ y ^ 3)
            ((3 : ℝ) * x ^ (3 - 1) * 1) x :=
          hraw.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ rfl
        exact hfunc.congr_deriv (by norm_num)
      have hderiv : HasDerivAt exercise9_30LogRemainder
          (-(1 - x)⁻¹ - (1 + x)⁻¹ + 2 + 3 * x ^ 2) x := by
        unfold exercise9_30LogRemainder
        exact ((hdm.sub hdp).add hlin).add hcub
      rw [hderiv.deriv]
      have hden : 0 < (1 - x) * (1 + x) :=
        mul_pos (by linarith [hx'.2]) (by linarith [hx'.1])
      have hxSq : x ^ 2 ≤ 1 / 4 := by
        nlinarith [mul_nonneg hx'.1.le (sub_nonneg.mpr hx'.2.le)]
      rw [show -(1 - x)⁻¹ - (1 + x)⁻¹ + 2 + 3 * x ^ 2 =
          x ^ 2 * (1 - 3 * x ^ 2) / ((1 - x) * (1 + x)) by
        field_simp [hminus, hplus]
        ring]
      exact div_nonneg
        (mul_nonneg (sq_nonneg x) (by nlinarith [hxSq])) hden.le
  have hzero : exercise9_30LogRemainder 0 = 0 := by
    simp [exercise9_30LogRemainder]
  rw [← hzero]
  exact hmono (by norm_num) hdelta hdelta.1

/-- Exercise 9.30(b)'s hinted estimate
`exp (-2-delta^2) ≤ ((1-delta)/(1+delta))^(1/delta)`. -/
theorem exercise9_30_rho_rpow_inv_lower
    {delta : ℝ} (hdelta : delta ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 - delta ^ 2) ≤ exercise9_30Rho delta ^ delta⁻¹ := by
  have hclosed : delta ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hdelta.1.le, hdelta.2⟩
  have hrem := exercise9_30LogRemainder_nonneg hclosed
  have hnum : 0 < 1 - delta := by linarith [hdelta.2]
  have hden : 0 < 1 + delta := by linarith [hdelta.1]
  have hrho : 0 < exercise9_30Rho delta :=
    div_pos hnum hden
  have hlog : Real.log (exercise9_30Rho delta) =
      Real.log (1 - delta) - Real.log (1 + delta) := by
    rw [exercise9_30Rho, Real.log_div hnum.ne' hden.ne']
  have hexponent : -2 - delta ^ 2 ≤
      Real.log (exercise9_30Rho delta) * delta⁻¹ := by
    rw [hlog]
    unfold exercise9_30LogRemainder at hrem
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hdelta.1).2
    nlinarith
  rw [Real.rpow_def_of_pos hrho]
  exact Real.exp_le_exp.mpr hexponent

/-- Exercise 9.30(b)'s refined explicit maximum-influence lower bound. -/
theorem exercise9_30_refined
    (f : BooleanFunction n) (hvar : 0 < variance f.toReal) :
    let K := totalInfluence f.toReal / variance f.toReal
    Real.exp (-2 * K) * Real.exp 2 *
        K⁻¹ ^ (2 * K ^ (1 / 3 : ℝ)) *
        Real.exp (-(1 / 4 : ℝ) * K ^ (1 / 3 : ℝ)) ≤
      maximumInfluence f := by
  dsimp only
  let K := totalInfluence f.toReal / variance f.toReal
  let R := K ^ (1 / 3 : ℝ)
  let delta := 1 / (2 * R)
  let rho := exercise9_30Rho delta
  have hK : 1 ≤ K := by
    dsimp [K]
    exact (le_div_iff₀ hvar).2 (by
      simpa using variance_le_totalInfluence f.toReal)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hRpos : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos hKpos _
  have hRone : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_rpow hK (by norm_num)
  have hRpow : R ^ 3 = K := by
    dsimp [R]
    simpa [one_div] using
      (Real.rpow_inv_natCast_pow hKpos.le (by norm_num : (3 : ℕ) ≠ 0))
  have hdeltaPos : 0 < delta := by
    dsimp [delta]
    positivity
  have hdeltaLe : delta ≤ 1 / 2 := by
    dsimp [delta]
    rw [div_le_iff₀ (by positivity : 0 < 2 * R)]
    nlinarith
  have hdelta : delta ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hdeltaPos, hdeltaLe⟩
  have hdeltaIoo : delta ∈ Set.Ioo (0 : ℝ) 1 := ⟨hdeltaPos, hdeltaLe.trans_lt (by norm_num)⟩
  have hdeltaInv : delta⁻¹ = 2 * R := by
    dsimp [delta]
    field_simp [hRpos.ne']
  have hdeltaSq : delta ^ 2 * (K - 1) ≤ (1 / 4 : ℝ) * R := by
    dsimp [delta]
    field_simp [hRpos.ne']
    nlinarith [hRpow]
  have hrhoPos : 0 < rho := by
    exact (exercise9_30Rho_mem_Ioc hdeltaIoo).1
  have hbase := exercise9_30_rho_rpow_inv_lower hdelta
  rw [hdeltaInv] at hbase
  have hbasePow := Real.rpow_le_rpow
    (Real.exp_pos _).le hbase (sub_nonneg.mpr hK)
  have hbasePowRight : (rho ^ (2 * R)) ^ (K - 1) =
      rho ^ ((K - 1) * (2 * R)) := by
    rw [← Real.rpow_mul hrhoPos.le]
    congr 1
    ring
  rw [hbasePowRight] at hbasePow
  have hbasePowLeft : (Real.exp (-2 - delta ^ 2)) ^ (K - 1) =
      Real.exp ((-2 - delta ^ 2) * (K - 1)) := by
    rw [← Real.exp_mul]
  rw [hbasePowLeft] at hbasePow
  have hexpCompare :
      Real.exp (-2 * K + 2 - (1 / 4 : ℝ) * R) ≤
        Real.exp ((-2 - delta ^ 2) * (K - 1)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hrhoLower :
      Real.exp (-2 * K + 2 - (1 / 4 : ℝ) * R) ≤
        rho ^ ((K - 1) * (2 * R)) :=
    hexpCompare.trans hbasePow
  have hfactor0 : 0 ≤ K⁻¹ ^ (2 * R) := Real.rpow_nonneg (inv_nonneg.mpr hKpos.le) _
  have hmul := mul_le_mul_of_nonneg_right hrhoLower hfactor0
  have hcompact := exercise9_30_compact f hvar delta hdeltaIoo
  rw [hdeltaInv] at hcompact
  have hcompactEq :
      (rho ^ (K - 1) / K) ^ (2 * R) =
        rho ^ ((K - 1) * (2 * R)) * K⁻¹ ^ (2 * R) := by
    rw [div_eq_mul_inv, Real.mul_rpow
      (Real.rpow_nonneg hrhoPos.le (K - 1)) (inv_nonneg.mpr hKpos.le)]
    rw [← Real.rpow_mul hrhoPos.le]
  rw [hcompactEq] at hcompact
  have hbookExp :
      Real.exp (-2 * K) * Real.exp 2 * Real.exp (-(1 / 4 : ℝ) * R) =
        Real.exp (-2 * K + 2 - (1 / 4 : ℝ) * R) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [show Real.exp (-2 * K) * Real.exp 2 * K⁻¹ ^ (2 * R) *
      Real.exp (-(1 / 4 : ℝ) * R) =
        (Real.exp (-2 * K) * Real.exp 2 *
          Real.exp (-(1 / 4 : ℝ) * R)) * K⁻¹ ^ (2 * R) by ring,
    hbookExp]
  exact hmul.trans hcompact

/-- The explicit error term used for Exercise 9.30(c). -/
noncomputable def exercise9_30KKLError (n : ℕ) : ℝ :=
  (Real.sqrt (Real.log (n : ℝ)))⁻¹

/-- Exercise 9.30(c) under three purely numerical large-dimension conditions.  These conditions
are independent of the Boolean function and are discharged asymptotically below. -/
theorem exercise9_30_asymptotic_bound_of_large
    (n : ℕ)
    (hlog : 1 < Real.log (n : ℝ))
    (hpower : 96 * Real.log (n : ℝ) ^ (5 / 12 : ℝ) ≤
      Real.sqrt (Real.log (n : ℝ)))
    (hexp : Real.log (n : ℝ) / 2 ≤
      Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2))
    (f : BooleanFunction n) :
    (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) / (n : ℝ) *
        (1 - exercise9_30KKLError n) ≤ maximumInfluence f := by
  let V := variance f.toReal
  let I := totalInfluence f.toReal
  let K := I / V
  let M := maximumInfluence f
  let L := Real.log (n : ℝ)
  let R := K ^ (1 / 3 : ℝ)
  have hL : 1 < L := hlog
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hnReal : 0 < (n : ℝ) := by
    by_contra hn
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg n)
    rw [hn0, Real.log_zero] at hlog
    norm_num at hlog
  have hn : 0 < n := by exact_mod_cast hnReal
  by_cases hvar : variance f.toReal = 0
  · simpa [hvar] using maximumInfluence_nonneg f
  have hV0 : 0 ≤ V := (variance_eq_four_mul_probabilities f).2.2.1
  have hV : 0 < V := lt_of_le_of_ne hV0 (by simpa [V] using Ne.symm hvar)
  have hVle : V ≤ 1 := (variance_eq_four_mul_probabilities f).2.2.2
  have hK : 1 ≤ K := by
    dsimp [K, I, V]
    exact (le_div_iff₀ hV).2 (by
      simpa using variance_le_totalInfluence f.toReal)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hRpos : 0 < R := Real.rpow_pos_of_pos hKpos _
  have hSqrt : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hSqrtSq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have herror : exercise9_30KKLError n = (Real.sqrt L)⁻¹ := rfl
  have herror0 : 0 ≤ exercise9_30KKLError n := by
    rw [herror]
    positivity
  have herrorLe : exercise9_30KKLError n ≤ 1 := by
    rw [herror]
    have hSqrtOne : 1 ≤ Real.sqrt L := by
      nlinarith [hSqrtSq, Real.sqrt_nonneg L]
    exact (inv_le_one₀ hSqrt).2 hSqrtOne
  by_cases hKlarge : (1 / 2 : ℝ) * (L - Real.sqrt L) ≤ K
  · have hI : I = K * V := by
      dsimp [K]
      field_simp
    have hIM : I / (n : ℝ) ≤ M := by
      exact (div_le_iff₀ hnReal).2 (by
        simpa [I, M, mul_comm] using totalInfluence_le_natCast_mul_maximumInfluence f)
    have hidentity : L * (1 - exercise9_30KKLError n) =
        L - Real.sqrt L := by
      rw [herror]
      field_simp [hSqrt.ne']
      nlinarith [hSqrtSq]
    calc
      (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) / (n : ℝ) *
          (1 - exercise9_30KKLError n) =
          ((1 / 2 : ℝ) * (L - Real.sqrt L) * V) / (n : ℝ) := by
        rw [show (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) /
            (n : ℝ) * (1 - exercise9_30KKLError n) =
          ((1 / 2 : ℝ) * V *
            (L * (1 - exercise9_30KKLError n))) / (n : ℝ) by
          dsimp [V, L]
          ring,
          hidentity]
        ring
      _ ≤ (K * V) / (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hnReal.le
        exact mul_le_mul_of_nonneg_right hKlarge hV.le
      _ = I / (n : ℝ) := by rw [hI]
      _ ≤ M := hIM
  · have hKsmall : K < (1 / 2 : ℝ) * (L - Real.sqrt L) := lt_of_not_ge hKlarge
    have hKLeL : K ≤ L := by
      nlinarith [Real.sqrt_nonneg L]
    have hRle : R ≤ L ^ (1 / 3 : ℝ) := by
      exact Real.rpow_le_rpow hKpos.le hKLeL (by norm_num)
    have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK
    have hlogKle : Real.log K ≤ Real.log L := Real.log_le_log hKpos hKLeL
    have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL.le
    have hlogLBound : Real.log L ≤ 12 * L ^ (1 / 12 : ℝ) := by
      have h := Real.log_le_rpow_div hLpos.le (by norm_num : (0 : ℝ) < 1 / 12)
      convert h using 1
      ring
    have hprod : 2 * R * Real.log K ≤ 24 * L ^ (5 / 12 : ℝ) := by
      calc
        2 * R * Real.log K ≤ 2 * (L ^ (1 / 3 : ℝ)) * Real.log L := by
          gcongr
        _ ≤ 2 * (L ^ (1 / 3 : ℝ)) * (12 * L ^ (1 / 12 : ℝ)) := by
          gcongr
        _ = 24 * L ^ (5 / 12 : ℝ) := by
          rw [show 2 * L ^ (1 / 3 : ℝ) * (12 * L ^ (1 / 12 : ℝ)) =
            24 * (L ^ (1 / 3 : ℝ) * L ^ (1 / 12 : ℝ)) by ring,
            ← Real.rpow_add hLpos]
          congr 2
          ring
    have hprodQuarter : 2 * R * Real.log K ≤ Real.sqrt L / 4 := by
      exact hprod.trans (by nlinarith [hpower])
    have hRleSqrt : R ≤ Real.sqrt L := by
      calc
        R ≤ L ^ (1 / 3 : ℝ) := hRle
        _ ≤ L ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num)
        _ = Real.sqrt L := by rw [Real.sqrt_eq_rpow]
    have hcorrection : 2 * R * Real.log K + (1 / 4 : ℝ) * R ≤
        Real.sqrt L / 2 := by
      nlinarith [hprodQuarter, hRleSqrt]
    have hrefined := exercise9_30_refined f hV
    change Real.exp (-2 * K) * Real.exp 2 * K⁻¹ ^ (2 * R) *
        Real.exp (-(1 / 4 : ℝ) * R) ≤ M at hrefined
    have hKfactor : K⁻¹ ^ (2 * R) = Real.exp (-2 * R * Real.log K) := by
      rw [Real.rpow_def_of_pos (inv_pos.mpr hKpos), Real.log_inv]
      congr 1
      ring
    rw [hKfactor] at hrefined
    have hrefinedExp :
        Real.exp (-2 * K + 2 - 2 * R * Real.log K - (1 / 4 : ℝ) * R) ≤ M := by
      calc
        Real.exp (-2 * K + 2 - 2 * R * Real.log K - (1 / 4 : ℝ) * R) =
            Real.exp (-2 * K) * Real.exp 2 *
              Real.exp (-2 * R * Real.log K) *
                Real.exp (-(1 / 4 : ℝ) * R) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        _ ≤ M := hrefined
    have hexponentLow : -L + Real.sqrt L / 2 ≤
        -2 * K + 2 - 2 * R * Real.log K - (1 / 4 : ℝ) * R := by
      nlinarith
    have hlow : Real.exp (-L + Real.sqrt L / 2) ≤ M :=
      (Real.exp_le_exp.mpr hexponentLow).trans hrefinedExp
    have hexpIdentity : Real.exp (-L + Real.sqrt L / 2) =
        Real.exp (Real.sqrt L / 2) / (n : ℝ) := by
      rw [Real.exp_add, Real.exp_neg, show Real.exp L = (n : ℝ) by
        dsimp [L]
        exact Real.exp_log hnReal]
      ring
    have hhalf : L / (2 * (n : ℝ)) ≤ M := by
      rw [hexpIdentity] at hlow
      have hquot : L / 2 / (n : ℝ) ≤
          Real.exp (Real.sqrt L / 2) / (n : ℝ) :=
        (div_le_div_iff_of_pos_right hnReal).2 hexp
      have hquot' : L / (2 * (n : ℝ)) ≤
          Real.exp (Real.sqrt L / 2) / (n : ℝ) := by
        convert hquot using 1
        field_simp [hnReal.ne']
      exact hquot'.trans hlow
    calc
      (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) / (n : ℝ) *
          (1 - exercise9_30KKLError n) ≤ L / (2 * (n : ℝ)) := by
        have hone : 0 ≤ 1 - exercise9_30KKLError n := sub_nonneg.mpr herrorLe
        let A : ℝ := (1 / 2 : ℝ) * variance f.toReal *
          Real.log (n : ℝ) / (n : ℝ)
        have hA0 : 0 ≤ A := by dsimp [A]; positivity
        calc
          (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) / (n : ℝ) *
              (1 - exercise9_30KKLError n) =
              A * (1 - exercise9_30KKLError n) := rfl
          _ ≤ A * 1 := mul_le_mul_of_nonneg_left
            (by linarith [herror0]) hA0
          _ = variance f.toReal * (L / (2 * (n : ℝ))) := by
            dsimp [A, L]
            ring
          _ ≤ 1 * (L / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hVle (by positivity)
          _ = L / (2 * (n : ℝ)) := one_mul _
      _ ≤ M := hhalf

/-- The explicit error in Exercise 9.30(c) tends to zero. -/
theorem tendsto_exercise9_30KKLError :
    Filter.Tendsto exercise9_30KKLError Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp hlog
  exact tendsto_inv_atTop_zero.comp hsqrt

/-- The numerical hypotheses of `exercise9_30_asymptotic_bound_of_large` hold eventually. -/
theorem eventually_exercise9_30_numeric_conditions :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 < Real.log (n : ℝ) ∧
      96 * Real.log (n : ℝ) ^ (5 / 12 : ℝ) ≤
        Real.sqrt (Real.log (n : ℝ)) ∧
      Real.log (n : ℝ) / 2 ≤
        Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp hlog
  have htwelfth : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) ^ (1 / 12 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hlog
  have hscale : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / 2)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) hsqrt
  have hlittle :
      (fun x : ℝ ↦ x ^ 2) =o[Filter.atTop] Real.exp :=
    Real.isLittleO_pow_exp_atTop
  have hlittleN := (hlittle.comp_tendsto hscale).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlog.eventually_gt_atTop 1,
    htwelfth.eventually_ge_atTop 96, hlittleN] with n hL h12 hExp
  have hLpos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL
  have hpow : 96 * Real.log (n : ℝ) ^ (5 / 12 : ℝ) ≤
      Real.sqrt (Real.log (n : ℝ)) := by
    calc
      96 * Real.log (n : ℝ) ^ (5 / 12 : ℝ) ≤
          Real.log (n : ℝ) ^ (1 / 12 : ℝ) *
            Real.log (n : ℝ) ^ (5 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hLpos.le _)
      _ = Real.log (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
      _ = Real.sqrt (Real.log (n : ℝ)) := by rw [Real.sqrt_eq_rpow]
  have hs : 0 ≤ Real.sqrt (Real.log (n : ℝ)) / 2 := by positivity
  have hExp' : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 ≤
      (1 / 2 : ℝ) * Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) := by
    have h := hExp
    change ‖(Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2‖ ≤
      (1 / 2 : ℝ) * ‖Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2)‖ at h
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at h
    norm_num at h
    exact h
  have hsquare : (Real.sqrt (Real.log (n : ℝ)) / 2) ^ 2 =
      Real.log (n : ℝ) / 4 := by
    rw [div_pow, Real.sq_sqrt hLpos.le]
    norm_num
  have hfinal : Real.log (n : ℝ) / 2 ≤
      Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) := by
    rw [hsquare] at hExp'
    nlinarith
  exact ⟨hL, hpow, hfinal⟩

/-- Exercise 9.30(c): the sharp asymptotic KKL constant with an explicit `o(1)` error. -/
theorem eventually_exercise9_30_asymptotic_kkl :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : BooleanFunction n,
      (1 / 2 : ℝ) * variance f.toReal * Real.log (n : ℝ) / (n : ℝ) *
          (1 - exercise9_30KKLError n) ≤ maximumInfluence f := by
  filter_upwards [eventually_exercise9_30_numeric_conditions] with n hn
  intro f
  exact exercise9_30_asymptotic_bound_of_large n hn.1 hn.2.1 hn.2.2 f

end FABL
