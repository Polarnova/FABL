/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.KKLBribery
import FABL.Chapter05.HammingBallLimit
import FABL.Chapter04.Tribes

/-!
# Coalitional-influence asymptotics

Book item: Exercise 9.25(f)--(g).

This module gives finite Berry--Esseen interfaces for Majority coalitions and exact critical-Tribes
coalition bounds.  All coalition statements use the definitions from `KKLBribery`.
-/

open Filter Finset Function ProbabilityTheory Set
open scoped Asymptotics BigOperators BooleanCube Topology

namespace FABL

/-! ## General directed-influence bounds -/

theorem coalitionalInfluenceToward_le_complement_probability
    {n : ℕ} (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) :
    coalitionalInfluenceToward f J b ≤
      1 - uniformProbability (fun x ↦ f x = b) := by
  unfold coalitionalInfluenceToward
  exact sub_le_sub_right (uniformProbability_le_one _) _

/-! ## Critical Tribes -/

/-- Embedding of one width-`w` tribe into the flat `s*w` coordinate set. -/
def tribesBlockEmbedding (w s : ℕ) (i : Fin s) : Fin w ↪ Fin (s * w) where
  toFun o := finProdFinEquiv (i, o)
  inj' := fun _ _ h ↦ by
    have h' := finProdFinEquiv.injective h
    exact congrArg Prod.snd h'

/-- The coordinate set of one tribe. -/
def tribesBlockCoordinates (w s : ℕ) (i : Fin s) : Finset (Fin (s * w)) :=
  Finset.univ.map (tribesBlockEmbedding w s i)

@[simp] theorem card_tribesBlockCoordinates
    (w s : ℕ) (i : Fin s) :
    (tribesBlockCoordinates w s i).card = w := by
  simp [tribesBlockCoordinates]

@[simp] theorem mem_tribesBlockCoordinates
    (w s : ℕ) (i : Fin s) (o : Fin w) :
    finProdFinEquiv (i, o) ∈ tribesBlockCoordinates w s i := by
  simp [tribesBlockCoordinates, tribesBlockEmbedding]

theorem bribeFunction_tribes_block_neg_one
    (w s : ℕ) (i : Fin s) :
    bribeFunction (tribes w s) (tribesBlockCoordinates w s i) (-1) =
      fun _ ↦ (-1 : Sign) := by
  funext x
  unfold bribeFunction tribes
  have hblock : inputBlock
      (bribeInput (tribesBlockCoordinates w s i) (-1) x) i =
      fun _ ↦ (-1 : Sign) := by
    funext o
    simp [inputBlock, bribeInput]
  have hand : andFunction w
      (inputBlock (bribeInput (tribesBlockCoordinates w s i) (-1) x) i) = -1 := by
    rw [hblock]
    simp [andFunction]
  unfold orFunction
  rw [if_neg]
  intro hall
  have := hall i
  change andFunction w
      (inputBlock (bribeInput (tribesBlockCoordinates w s i) (-1) x) i) = 1 at this
  rw [hand] at this
  norm_num at this

theorem coalitionalInfluenceToward_tribes_block_neg_one
    (w s : ℕ) (i : Fin s) :
    coalitionalInfluenceToward (tribes w s)
        (tribesBlockCoordinates w s i) (-1) =
      (1 - ((2 : ℝ) ^ w)⁻¹) ^ s := by
  rw [coalitionalInfluenceToward_neg_one_eq_mean_change
    (tribes w s) (tribes_monotone w s)]
  rw [bribeFunction_tribes_block_neg_one]
  have hmeanConst : mean (BooleanFunction.toReal
      ((fun _ : SignCube (s * w) ↦ (-1 : Sign)) : BooleanFunction (s * w))) = -1 := by
    simp [mean, BooleanFunction.toReal]
  have hmean : mean (tribes w s).toReal =
      2 * (1 - ((2 : ℝ) ^ w)⁻¹) ^ s - 1 := by
    rw [mean_eq_fourierCoeff_empty, fourierCoeff_tribes_empty]
  rw [hmeanConst]
  rw [hmean]
  ring

/-- Exact maximal toward-True (`-1`) influence for critical Tribes among coalitions of at most one
full tribe. -/
theorem criticalTribes_towardTrue_max_exact
    (w : ℕ) (hw : 0 < w) :
    (∀ J : Finset (Fin (tribesCriticalDimension w)), J.card ≤ w →
      coalitionalInfluenceToward (tribesCritical w) J (-1) ≤
        1 / 2 + tribesCriticalProbabilityDeficit w) ∧
    ∃ J : Finset (Fin (tribesCriticalDimension w)), J.card = w ∧
      coalitionalInfluenceToward (tribesCritical w) J (-1) =
        1 / 2 + tribesCriticalProbabilityDeficit w := by
  constructor
  · intro J _
    have hbound := coalitionalInfluenceToward_le_complement_probability
      (tribesCritical w) J (-1)
    rw [tribesCritical_neg_one_probability_eq_half_sub_deficit] at hbound
    linarith
  · let i : Fin (tribesCriticalSize w) :=
      ⟨0, tribesCriticalSize_pos w hw⟩
    let J : Finset (Fin (tribesCriticalDimension w)) :=
      tribesBlockCoordinates w (tribesCriticalSize w) i
    refine ⟨J, ?_, ?_⟩
    · change (tribesBlockCoordinates w (tribesCriticalSize w) i).card = w
      exact card_tribesBlockCoordinates w (tribesCriticalSize w) i
    change coalitionalInfluenceToward (tribes w (tribesCriticalSize w)) J (-1) = _
    rw [show J = tribesBlockCoordinates w (tribesCriticalSize w) i by rfl,
      coalitionalInfluenceToward_tribes_block_neg_one,
      tribesCriticalProbabilityDeficit_eq_pow]
    ring

/-- For every sufficiently large critical-Tribes width, the critical size is already at least
`2^(w-2)`.  This narrow finite bound is enough to compare the book's logarithmic coalition cap
with one complete tribe. -/
theorem two_pow_sub_two_le_tribesCriticalSize
    (w : ℕ) (hw : 4 ≤ w) :
    2 ^ (w - 2) ≤ tribesCriticalSize w := by
  have hwpos : 0 < w := by omega
  have herr := (tribesCriticalSizeError_mem_Icc w hwpos).2
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpowNonneg : 0 ≤ (2 : ℝ) ^ w := by positivity
  have hmain : (1 / 2 : ℝ) * (2 : ℝ) ^ w ≤
      Real.log 2 * (2 : ℝ) ^ w :=
    mul_le_mul_of_nonneg_right hlog hpowNonneg
  have hpowEqNat : 2 ^ w = 4 * 2 ^ (w - 2) := by
    calc
      2 ^ w = 2 ^ ((w - 2) + 2) :=
        congrArg (fun exponent : ℕ ↦ 2 ^ exponent) (by omega)
      _ = 4 * 2 ^ (w - 2) := by rw [pow_add]; ring
  have hpowEq : (2 : ℝ) ^ w = 4 * (2 : ℝ) ^ (w - 2) := by
    exact_mod_cast hpowEqNat
  have hpowGeNat : 2 ≤ 2 ^ (w - 2) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpowGe : (2 : ℝ) ≤ (2 : ℝ) ^ (w - 2) := by
    exact_mod_cast hpowGeNat
  have hsizeR : ((2 ^ (w - 2) : ℕ) : ℝ) ≤ tribesCriticalSize w := by
    rw [tribesCriticalSize_eq_main_sub_error]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hpowEq] at hmain
    nlinarith
  exact_mod_cast hsizeR

/-- A full critical tribe fits within the book's base-two logarithmic coalition cap. -/
theorem width_le_clog_tribesCriticalDimension
    (w : ℕ) (hw : 4 ≤ w) :
    w ≤ Nat.clog 2 (tribesCriticalDimension w) := by
  have hsize := two_pow_sub_two_le_tribesCriticalSize w hw
  have hpowEqNat : 2 ^ w = 4 * 2 ^ (w - 2) := by
    calc
      2 ^ w = 2 ^ ((w - 2) + 2) :=
        congrArg (fun exponent : ℕ ↦ 2 ^ exponent) (by omega)
      _ = 4 * 2 ^ (w - 2) := by rw [pow_add]; ring
  have hdimension : 2 ^ w ≤ tribesCriticalDimension w := by
    unfold tribesCriticalDimension
    calc
      2 ^ w = 4 * 2 ^ (w - 2) := hpowEqNat
      _ ≤ w * tribesCriticalSize w := Nat.mul_le_mul hw hsize
      _ = tribesCriticalSize w * w := Nat.mul_comm _ _
  calc
    w = Nat.clog 2 (2 ^ w) := (Nat.clog_pow 2 w (by norm_num)).symm
    _ ≤ Nat.clog 2 (tribesCriticalDimension w) :=
      Nat.clog_mono_right 2 hdimension

/-- Exercise 9.25(g), literal logarithmic-cap form: the exact maximum toward True is attained
by one full tribe, and every coalition below `clog₂ n_w` obeys the same universal upper bound. -/
theorem criticalTribes_towardTrue_max_clog_exact
    (w : ℕ) (hw : 4 ≤ w) :
    (∀ J : Finset (Fin (tribesCriticalDimension w)),
      J.card ≤ Nat.clog 2 (tribesCriticalDimension w) →
      coalitionalInfluenceToward (tribesCritical w) J (-1) ≤
        1 / 2 + tribesCriticalProbabilityDeficit w) ∧
    ∃ J : Finset (Fin (tribesCriticalDimension w)),
      J.card = w ∧ J.card ≤ Nat.clog 2 (tribesCriticalDimension w) ∧
      coalitionalInfluenceToward (tribesCritical w) J (-1) =
        1 / 2 + tribesCriticalProbabilityDeficit w := by
  have hwpos : 0 < w := by omega
  constructor
  · intro J _
    have hbound := coalitionalInfluenceToward_le_complement_probability
      (tribesCritical w) J (-1)
    rw [tribesCritical_neg_one_probability_eq_half_sub_deficit] at hbound
    linarith
  · obtain ⟨J, hcard, hexact⟩ := (criticalTribes_towardTrue_max_exact w hwpos).2
    exact ⟨J, hcard, hcard.le.trans (width_le_clog_tribesCriticalDimension w hw), hexact⟩

/-- The exact critical-Tribes maximum is `1/2` plus a nonnegative
`O(log n_w / n_w)` correction. -/
theorem criticalTribes_towardTrue_excess_isBigO :
    (fun w : ℕ ↦
      (1 / 2 + tribesCriticalProbabilityDeficit w) - 1 / 2) =O[atTop]
      (fun w ↦ Real.log (tribesCriticalDimension w) /
        tribesCriticalDimension w) := by
  simpa only [add_sub_cancel_left] using
    tribesCriticalProbabilityDeficit_isBigO_log_dimension_div_dimension

/-- The missing reverse `Ω` claim in the printed `Θ` assertion is exactly an `Ω` lower bound on
the rounding deficit.  Proposition 4.12 supplies no such lower bound, so this equivalence records
the precise extra arithmetic condition without making it an assumption. -/
theorem criticalTribes_towardTrue_omega_iff_deficit_omega :
    (fun w : ℕ ↦ Real.log (tribesCriticalDimension w) /
        tribesCriticalDimension w) =O[atTop]
      (fun w ↦ (1 / 2 + tribesCriticalProbabilityDeficit w) - 1 / 2) ↔
    (fun w : ℕ ↦ Real.log (tribesCriticalDimension w) /
        tribesCriticalDimension w) =O[atTop]
      tribesCriticalProbabilityDeficit := by
  simp only [add_sub_cancel_left]

/-- Uniform probability that every coordinate in `J` is `-1`. -/
theorem uniformProbability_all_neg_one_on_finset
    {n : ℕ} (J : Finset (Fin n)) :
    uniformProbability (fun x : SignCube n ↦ ∀ i ∈ J, x i = -1) =
      ((2 : ℝ) ^ J.card)⁻¹ := by
  classical
  unfold uniformProbability
  have hsplit :
      (𝔼 x : SignCube n, if ∀ i ∈ J, x i = -1 then (1 : ℝ) else 0) =
        𝔼 p : FreeSignCube J × FixedSignCube J,
          if ∀ i : J, p.1 i = -1 then (1 : ℝ) else 0 := by
    apply Fintype.expect_equiv (signCubeSplitEquiv J)
    intro x
    congr 1
    apply propext
    constructor
    · intro h i
      exact h i i.2
    · intro h i hi
      exact h ⟨i, hi⟩
  rw [hsplit]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [show (fun y : FreeSignCube J ↦
      𝔼 _z : FixedSignCube J,
        if ∀ i : J, y i = -1 then (1 : ℝ) else 0) =
      fun y ↦ if ∀ i : J, y i = -1 then (1 : ℝ) else 0 by
    funext y
    exact Fintype.expect_const _]
  rw [Fintype.expect_eq_sum_div_card]
  have hsum :
      (∑ y : FreeSignCube J,
        if ∀ i : J, y i = -1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (fun _ ↦ (-1 : Sign))]
    · simp
    · intro y _ hy
      rw [if_neg]
      intro hall
      apply hy
      funext i
      exact hall i
    · simp
  rw [hsum]
  have hcard : (Fintype.card (FreeSignCube J) : ℝ) = (2 : ℝ) ^ J.card := by
    simp [FreeSignCube, Fintype.card_pi, Sign]
  rw [hcard]
  simp

/-- All coordinates of `i`'s tribe except `i`. -/
def tribesRestCoordinates (w s : ℕ) (i : Fin (s * w)) : Finset (Fin (s * w)) :=
  (tribesBlockCoordinates w s (tribesCoord w s i).1).erase i

noncomputable instance tribesRestTrueDecidable
    (w s : ℕ) (i : Fin (s * w)) (x : SignCube (s * w)) :
    Decidable (TribesRestTrue w s i x) := Classical.propDecidable _

noncomputable instance pivotalBribedTribesDecidable
    (w s : ℕ) (J : Finset (Fin (s * w))) (i : Fin (s * w))
    (x : SignCube (s * w)) :
    Decidable (IsPivotal (bribeFunction (tribes w s) J 1) i x) :=
  Classical.propDecidable _

theorem mem_tribesBlockCoordinates_self (w s : ℕ) (i : Fin (s * w)) :
    i ∈ tribesBlockCoordinates w s (tribesCoord w s i).1 := by
  have h := mem_tribesBlockCoordinates w s (tribesCoord w s i).1
    (tribesCoord w s i).2
  simpa using h

theorem card_tribesRestCoordinates
    (w s : ℕ) (i : Fin (s * w)) :
    (tribesRestCoordinates w s i).card = w - 1 := by
  unfold tribesRestCoordinates
  rw [Finset.card_erase_of_mem (mem_tribesBlockCoordinates_self w s i),
    card_tribesBlockCoordinates]

theorem tribesRestTrue_iff_all_neg_on_restCoordinates
    (w s : ℕ) (i : Fin (s * w)) (x : SignCube (s * w)) :
    TribesRestTrue w s i x ↔
      ∀ j ∈ tribesRestCoordinates w s i, x j = -1 := by
  classical
  constructor
  · intro h j hj
    rw [tribesRestCoordinates, Finset.mem_erase] at hj
    simp only [tribesBlockCoordinates, Finset.mem_map] at hj
    obtain ⟨o, _, rfl⟩ := hj.2
    apply h o
    intro ho
    apply hj.1
    rw [ho]
    exact finProdFinEquiv_tribesCoord w s i
  · intro h o ho
    apply h (finProdFinEquiv ((tribesCoord w s i).1, o))
    rw [tribesRestCoordinates, Finset.mem_erase]
    constructor
    · intro heq
      have hpair := finProdFinEquiv.injective
        (heq.trans (finProdFinEquiv_tribesCoord w s i).symm)
      exact ho (congrArg Prod.snd hpair)
    · exact mem_tribesBlockCoordinates w s (tribesCoord w s i).1 o

set_option maxHeartbeats 800000 in
-- Rewriting a dependent `DecidablePred` through the subtype split is elaboration-intensive.
theorem uniformProbability_tribesRestTrue
    (w s : ℕ) (i : Fin (s * w)) :
    uniformProbability (TribesRestTrue w s i) =
      ((2 : ℝ) ^ (w - 1))⁻¹ := by
  calc
    uniformProbability (TribesRestTrue w s i) =
        uniformProbability
          (fun x : SignCube (s * w) ↦
            ∀ j ∈ tribesRestCoordinates w s i, x j = -1) := by
      unfold uniformProbability
      apply Finset.expect_congr rfl
      intro x _
      exact if_congr
        (tribesRestTrue_iff_all_neg_on_restCoordinates w s i x) rfl rfl
    _ = ((2 : ℝ) ^ (tribesRestCoordinates w s i).card)⁻¹ :=
      uniformProbability_all_neg_one_on_finset
        (n := s * w) (tribesRestCoordinates w s i)
    _ = ((2 : ℝ) ^ (w - 1))⁻¹ := by rw [card_tribesRestCoordinates]

theorem bribeInput_flipCoordinate_of_not_mem
    {n : ℕ} (J : Finset (Fin n)) (i : Fin n) (b : Sign)
    (hi : i ∉ J) (x : SignCube n) :
    bribeInput J b (flipCoordinate x i) =
      flipCoordinate (bribeInput J b x) i := by
  funext j
  by_cases hj : j ∈ J
  · have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [bribeInput, flipCoordinate, hj, hji]
  · by_cases hji : j = i
    · subst j
      simp [bribeInput, flipCoordinate, hi]
    · simp [bribeInput, flipCoordinate, hj, hji]

theorem isPivotal_bribeFunction_tribes_imp_restTrue
    (w s : ℕ) (J : Finset (Fin (s * w))) (i : Fin (s * w))
    (hi : i ∉ J) (x : SignCube (s * w)) :
    IsPivotal (bribeFunction (tribes w s) J 1) i x →
      TribesRestTrue w s i x := by
  intro hp
  have hp' : IsPivotal (tribes w s) i (bribeInput J 1 x) := by
    unfold IsPivotal at hp ⊢
    change tribes w s (bribeInput J 1 x) ≠
      tribes w s (bribeInput J 1 (flipCoordinate x i)) at hp
    rw [← bribeInput_flipCoordinate_of_not_mem J i 1 hi x]
    exact hp
  have hrest := (isPivotal_tribes_iff w s i (bribeInput J 1 x)).mp hp' |>.1
  intro o ho
  let j := finProdFinEquiv ((tribesCoord w s i).1, o)
  have hjne : j ≠ i := by
    intro hji
    have hpair := finProdFinEquiv.injective
      (hji.trans (finProdFinEquiv_tribesCoord w s i).symm)
    exact ho (congrArg Prod.snd hpair)
  have heff := hrest o ho
  change bribeInput J 1 x j = -1 at heff
  by_cases hj : j ∈ J
  · simp [bribeInput, hj] at heff
  · change x j = -1
    simpa [bribeInput, hj] using heff

theorem booleanInfluence_bribeFunction_tribes_le
    (w s : ℕ) (J : Finset (Fin (s * w))) (i : Fin (s * w)) :
    booleanInfluence (bribeFunction (tribes w s) J 1) i ≤
      ((2 : ℝ) ^ (w - 1))⁻¹ := by
  by_cases hi : i ∈ J
  · rw [booleanInfluence_bribeFunction_eq_zero_of_mem (tribes w s) J 1 hi]
    positivity
  · unfold booleanInfluence
    calc
      uniformProbability (IsPivotal (bribeFunction (tribes w s) J 1) i) ≤
          uniformProbability (TribesRestTrue w s i) :=
        uniformProbability_mono _ _
          (isPivotal_bribeFunction_tribes_imp_restTrue w s J i hi)
      _ = ((2 : ℝ) ^ (w - 1))⁻¹ :=
        uniformProbability_tribesRestTrue w s i

theorem two_mul_inv_two_pow_eq_inv_pred_pow
    {w : ℕ} (hw : 0 < w) :
    2 * ((2 : ℝ) ^ w)⁻¹ = ((2 : ℝ) ^ (w - 1))⁻¹ := by
  have hpow : (2 : ℝ) ^ w = 2 * (2 : ℝ) ^ (w - 1) := by
    calc
      (2 : ℝ) ^ w = (2 : ℝ) ^ (w - 1 + 1) := by rw [Nat.sub_add_cancel hw]
      _ = (2 : ℝ) ^ (w - 1) * 2 := pow_succ _ _
      _ = 2 * (2 : ℝ) ^ (w - 1) := by ring
  rw [hpow]
  field_simp

theorem mean_bribeFunction_tribes_one_sub_mean_le
    (w s : ℕ) (hw : 0 < w) (J : Finset (Fin (s * w))) :
    mean (bribeFunction (tribes w s) J 1).toReal - mean (tribes w s).toReal ≤
      2 * (J.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ := by
  induction J using Finset.induction_on with
  | empty => simp [bribeFunction_empty]
  | @insert i J hi ih =>
      rw [mean_bribeFunction_insert_one (tribes w s) (tribes_monotone w s)]
      have hinf := booleanInfluence_bribeFunction_tribes_le w s J i
      have hpred : ((2 : ℝ) ^ (w - 1))⁻¹ =
          2 * ((2 : ℝ) ^ w)⁻¹ := (two_mul_inv_two_pow_eq_inv_pred_pow hw).symm
      rw [hpred] at hinf
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      nlinarith

/-- Exercise 9.25(6), toward-False (`+1`) bound for every finite coalition. -/
theorem coalitionalInfluenceToward_tribes_one_le_card_mul_inv_pow
    (w s : ℕ) (hw : 0 < w) (J : Finset (Fin (s * w))) :
    coalitionalInfluenceToward (tribes w s) J 1 ≤
      (J.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ := by
  rw [coalitionalInfluenceToward_one_eq_mean_change
    (tribes w s) (tribes_monotone w s)]
  have h := mean_bribeFunction_tribes_one_sub_mean_le w s hw J
  linarith

/-- Book-facing `|J|≤k` specialization of the toward-False bound. -/
theorem coalitionalInfluenceToward_criticalTribes_one_le
    (w k : ℕ) (hw : 0 < w)
    (J : Finset (Fin (tribesCriticalDimension w))) (hJ : J.card ≤ k) :
    coalitionalInfluenceToward (tribesCritical w) J 1 ≤
      (k : ℝ) * ((2 : ℝ) ^ w)⁻¹ := by
  have h := coalitionalInfluenceToward_tribes_one_le_card_mul_inv_pow
    w (tribesCriticalSize w) hw J
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity))

theorem tendsto_tribesCriticalPowerRelativeError_zero :
    Tendsto tribesCriticalPowerRelativeError atTop (𝓝 0) := by
  rw [← Asymptotics.isLittleO_one_iff ℝ]
  exact tribesCriticalPowerRelativeError_isLittleO_one

/-- The critical inverse block size is eventually at most twice `log n_w / n_w`. -/
theorem eventually_inv_two_pow_le_two_mul_log_dimension_div_dimension :
    ∀ᶠ w : ℕ in atTop,
      ((2 : ℝ) ^ w)⁻¹ ≤
        2 * Real.log (tribesCriticalDimension w) / tribesCriticalDimension w := by
  filter_upwards
    [eventually_two_pow_eq_dimension_div_log_mul_one_add_error,
      tendsto_tribesCriticalPowerRelativeError_zero.eventually
        (Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
          (show (0 : ℝ) < 1 / 2 by norm_num)),
      tendsto_tribesCriticalDimension_atTop.eventually
        (eventually_gt_atTop (1 : ℝ))] with w hpow herr hD
  have hDpos : 0 < (tribesCriticalDimension w : ℝ) := by positivity
  have hlog : 0 < Real.log (tribesCriticalDimension w) := Real.log_pos hD
  have honeErr : 1 / 2 < 1 + tribesCriticalPowerRelativeError w := by linarith [herr.1]
  rw [hpow]
  have hden : 0 <
      (tribesCriticalDimension w : ℝ) / Real.log (tribesCriticalDimension w) *
        (1 + tribesCriticalPowerRelativeError w) := by positivity
  rw [inv_le_iff_one_le_mul₀ hden]
  field_simp [hDpos.ne', hlog.ne']
  nlinarith

/-- Exercise 9.25(6): the toward-False bound has the claimed
`k * O(log n_w / n_w)` form. -/
theorem eventually_coalitionalInfluenceToward_criticalTribes_one_le_log_bound :
    ∀ᶠ w : ℕ in atTop, ∀ (k : ℕ)
      (J : Finset (Fin (tribesCriticalDimension w))), J.card ≤ k →
      coalitionalInfluenceToward (tribesCritical w) J 1 ≤
        2 * (k : ℝ) * Real.log (tribesCriticalDimension w) /
          tribesCriticalDimension w := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_inv_two_pow_le_two_mul_log_dimension_div_dimension] with w hw hinv
  intro k J hJ
  calc
    coalitionalInfluenceToward (tribesCritical w) J 1 ≤
        (k : ℝ) * ((2 : ℝ) ^ w)⁻¹ :=
      coalitionalInfluenceToward_criticalTribes_one_le w k hw J hJ
    _ ≤ (k : ℝ) *
        (2 * Real.log (tribesCriticalDimension w) /
          tribesCriticalDimension w) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 2 * (k : ℝ) * Real.log (tribesCriticalDimension w) /
        tribesCriticalDimension w := by ring

theorem coalitionalInfluence_criticalTribes_le_half_add_succ_card_mul_inv_pow
    (w : ℕ) (hw : 0 < w)
    (J : Finset (Fin (tribesCriticalDimension w))) :
    coalitionalInfluence (tribesCritical w) J ≤
      1 / 2 + ((J.card : ℝ) + 1) * ((2 : ℝ) ^ w)⁻¹ := by
  rw [coalitionalInfluence_eq_toward_add_toward]
  have hplus := coalitionalInfluenceToward_criticalTribes_one_le
    w J.card hw J le_rfl
  have hminus := coalitionalInfluenceToward_le_complement_probability
    (tribesCritical w) J (-1)
  rw [tribesCritical_neg_one_probability_eq_half_sub_deficit] at hminus
  have hdef := (tribesCriticalProbabilityDeficit_mem_Icc w hw).2
  nlinarith

/-- Explicit universal constant used in Exercise 9.25(6). -/
noncomputable def criticalTribesCoalitionConstant : ℝ := 1 / 800

theorem criticalTribesCoalitionConstant_pos :
    0 < criticalTribesCoalitionConstant := by
  norm_num [criticalTribesCoalitionConstant]

theorem tendsto_log_tribesCriticalDimension_div_dimension_zero :
    Tendsto (fun w : ℕ ↦
      Real.log (tribesCriticalDimension w) / tribesCriticalDimension w)
      atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hbase.comp tendsto_tribesCriticalDimension_atTop

/-- Exercise 9.25(6), final `.51` consequence with the explicit constant `1/800`. -/
theorem eventually_criticalTribes_coalitionalInfluence_le_fiftyOnePercent :
    ∀ᶠ w : ℕ in atTop, ∀ J : Finset (Fin (tribesCriticalDimension w)),
      (J.card : ℝ) ≤ criticalTribesCoalitionConstant *
        tribesCriticalDimension w / Real.log (tribesCriticalDimension w) →
      coalitionalInfluence (tribesCritical w) J ≤ 51 / 100 := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_inv_two_pow_le_two_mul_log_dimension_div_dimension,
    tendsto_log_tribesCriticalDimension_div_dimension_zero.eventually
      (Iic_mem_nhds (show (0 : ℝ) < 1 / 800 by norm_num)),
    tendsto_tribesCriticalDimension_atTop.eventually
      (eventually_gt_atTop (1 : ℝ))] with w hw hinv hlogSmall hD
  intro J hJ
  have hDpos : 0 < (tribesCriticalDimension w : ℝ) := by positivity
  have hlogPos : 0 < Real.log (tribesCriticalDimension w) := Real.log_pos hD
  have hinvSmall : ((2 : ℝ) ^ w)⁻¹ ≤ 1 / 400 := by
    calc
      ((2 : ℝ) ^ w)⁻¹ ≤
          2 * Real.log (tribesCriticalDimension w) /
            tribesCriticalDimension w := hinv
      _ = 2 * (Real.log (tribesCriticalDimension w) /
          tribesCriticalDimension w) := by ring
      _ ≤ 1 / 400 := by nlinarith
  have hcardTerm : (J.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ ≤ 1 / 400 := by
    calc
      (J.card : ℝ) * ((2 : ℝ) ^ w)⁻¹ ≤
          (criticalTribesCoalitionConstant * tribesCriticalDimension w /
              Real.log (tribesCriticalDimension w)) *
            (2 * Real.log (tribesCriticalDimension w) /
              tribesCriticalDimension w) :=
        mul_le_mul hJ hinv (by positivity) (by
          exact div_nonneg
            (mul_nonneg criticalTribesCoalitionConstant_pos.le hDpos.le)
            hlogPos.le)
      _ = 1 / 400 := by
        unfold criticalTribesCoalitionConstant
        field_simp [hDpos.ne', hlogPos.ne']
        ring
  have htotal :=
    coalitionalInfluence_criticalTribes_le_half_add_succ_card_mul_inv_pow w hw J
  nlinarith

/-! ## Majority coalitions -/

/-- Canonical splitting of a `(k+m)`-cube into coalition and outside coordinates. -/
def majorityCoalitionSplitEquiv (k m : ℕ) :
    SignCube (k + m) ≃ SignCube k × SignCube m where
  toFun x :=
    ⟨fun i ↦ x (finSumFinEquiv (Sum.inl i)),
      fun j ↦ x (finSumFinEquiv (Sum.inr j))⟩
  invFun x := fun i ↦ Sum.elim x.1 x.2 (finSumFinEquiv.symm i)
  left_inv x := by
    funext i
    have hi := finSumFinEquiv.apply_symm_apply i
    generalize hs : finSumFinEquiv.symm i = s at hi ⊢
    cases s with
    | inl a => subst i; simp
    | inr a => subst i; simp
  right_inv x := by
    ext i <;> simp

def majorityHeadEmbedding (k m : ℕ) : Fin k ↪ Fin (k + m) where
  toFun i := finSumFinEquiv (Sum.inl i)
  inj' := fun _ _ h ↦ by
    have h' := finSumFinEquiv.injective h
    exact Sum.inl.inj h'

/-- The first `k` coordinates, used as the canonical size-`k` coalition. -/
def majorityHeadCoalition (k m : ℕ) : Finset (Fin (k + m)) :=
  Finset.univ.map (majorityHeadEmbedding k m)

@[simp] theorem card_majorityHeadCoalition (k m : ℕ) :
    (majorityHeadCoalition k m).card = k := by
  simp [majorityHeadCoalition]

@[simp] theorem mem_majorityHeadCoalition_left
    (k m : ℕ) (i : Fin k) :
    finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin m) ∈ majorityHeadCoalition k m := by
  simp [majorityHeadCoalition, majorityHeadEmbedding]

@[simp] theorem not_mem_majorityHeadCoalition_right
    (k m : ℕ) (j : Fin m) :
    finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin m) ∉ majorityHeadCoalition k m := by
  intro h
  simp only [majorityHeadCoalition, Finset.mem_map] at h
  obtain ⟨i, _, hi⟩ := h
  have := finSumFinEquiv.injective hi
  simp at this

@[simp] theorem mem_majorityHeadCoalition_castAdd
    (k m : ℕ) (i : Fin k) :
    Fin.castAdd m i ∈ majorityHeadCoalition k m := by
  rw [← finSumFinEquiv_apply_left]
  exact mem_majorityHeadCoalition_left k m i

@[simp] theorem not_mem_majorityHeadCoalition_natAdd
    (k m : ℕ) (j : Fin m) :
    Fin.natAdd k j ∉ majorityHeadCoalition k m := by
  rw [← finSumFinEquiv_apply_right]
  exact not_mem_majorityHeadCoalition_right k m j

theorem expect_majorityCoalitionSplit_tail
    (k m : ℕ) (g : SignCube m → ℝ) :
    (𝔼 x : SignCube (k + m), g (majorityCoalitionSplitEquiv k m x).2) =
      𝔼 y : SignCube m, g y := by
  have hsplit :
      (𝔼 x : SignCube (k + m), g (majorityCoalitionSplitEquiv k m x).2) =
        𝔼 p : SignCube k × SignCube m, g p.2 := by
    apply Fintype.expect_equiv (majorityCoalitionSplitEquiv k m)
    intro x
    rfl
  rw [hsplit, ← Finset.univ_product_univ, Finset.expect_product]
  rw [show (fun _x : SignCube k ↦ 𝔼 y : SignCube m, g y) =
      fun _ ↦ (𝔼 y : SignCube m, g y) by rfl,
    Fintype.expect_const]

/-- Majority after fixing the canonical coalition to `b`, expressed only through the outside
coordinates. -/
noncomputable def majorityAfterHeadBribe
    (k m : ℕ) (b : Sign) : BooleanFunction m :=
  fun y ↦ thresholdSign
    ((k : ℝ) * signValue b + ∑ j, signValue (y j))

theorem bribeFunction_majority_head_apply
    (k m : ℕ) (b : Sign) (x : SignCube (k + m)) :
    bribeFunction (majority (k + m)) (majorityHeadCoalition k m) b x =
      majorityAfterHeadBribe k m b (majorityCoalitionSplitEquiv k m x).2 := by
  unfold bribeFunction majority majorityAfterHeadBribe
  congr 1
  rw [← Equiv.sum_comp finSumFinEquiv
    (fun i : Fin (k + m) ↦ signValue (bribeInput
      (majorityHeadCoalition k m) b x i))]
  rw [Fintype.sum_sum_type]
  congr 1
  · simp [bribeInput]
  · apply Finset.sum_congr rfl
    intro j _
    simp [bribeInput, majorityCoalitionSplitEquiv]

theorem mean_bribeFunction_majority_head
    (k m : ℕ) (b : Sign) :
    mean (bribeFunction (majority (k + m)) (majorityHeadCoalition k m) b).toReal =
      mean (majorityAfterHeadBribe k m b).toReal := by
  unfold mean
  rw [show (fun x : SignCube (k + m) ↦
      (bribeFunction (majority (k + m)) (majorityHeadCoalition k m) b).toReal x) =
      fun x ↦ (majorityAfterHeadBribe k m b).toReal
        (majorityCoalitionSplitEquiv k m x).2 by
    funext x
    simp only [BooleanFunction.toReal]
    rw [bribeFunction_majority_head_apply]]
  exact expect_majorityCoalitionSplit_tail k m _

theorem thresholdSign_nat_add_sign_sum_eq_one_iff
    (k m : ℕ) (y : SignCube m) :
    thresholdSign ((k : ℝ) + ∑ j, signValue (y j)) = 1 ↔
      -((k : ℤ) + 1) < ∑ j, (y j : ℤ) := by
  have hsum : (∑ j, signValue (y j)) = ((∑ j, (y j : ℤ) : ℤ) : ℝ) := by
    simp [signValue]
  rw [hsum]
  by_cases hnonneg : 0 ≤ (k : ℝ) + ((∑ j, (y j : ℤ) : ℤ) : ℝ)
  · rw [thresholdSign_of_nonneg hnonneg]
    simp only [true_iff]
    have hnonnegInt : 0 ≤ (k : ℤ) + ∑ j, (y j : ℤ) := by exact_mod_cast hnonneg
    omega
  · have hneg : (k : ℝ) + ((∑ j, (y j : ℤ) : ℤ) : ℝ) < 0 := lt_of_not_ge hnonneg
    rw [thresholdSign_of_neg hneg]
    simp only [show (-1 : Sign) ≠ 1 by norm_num, false_iff, not_lt]
    have hnegInt : (k : ℤ) + ∑ j, (y j : ℤ) < 0 := by exact_mod_cast hneg
    omega

theorem thresholdSign_sign_sum_sub_nat_eq_one_iff
    (k m : ℕ) (y : SignCube m) :
    thresholdSign (-(k : ℝ) + ∑ j, signValue (y j)) = 1 ↔
      (k : ℤ) - 1 < ∑ j, (y j : ℤ) := by
  have hsum : (∑ j, signValue (y j)) = ((∑ j, (y j : ℤ) : ℤ) : ℝ) := by
    simp [signValue]
  rw [hsum]
  by_cases hnonneg : 0 ≤ -(k : ℝ) + ((∑ j, (y j : ℤ) : ℤ) : ℝ)
  · rw [thresholdSign_of_nonneg hnonneg]
    simp only [true_iff]
    have hnonnegInt : 0 ≤ -(k : ℤ) + ∑ j, (y j : ℤ) := by exact_mod_cast hnonneg
    omega
  · have hneg : -(k : ℝ) + ((∑ j, (y j : ℤ) : ℤ) : ℝ) < 0 := lt_of_not_ge hnonneg
    rw [thresholdSign_of_neg hneg]
    simp only [show (-1 : Sign) ≠ 1 by norm_num, false_iff, not_lt]
    have hnegInt : -(k : ℤ) + ∑ j, (y j : ℤ) < 0 := by exact_mod_cast hneg
    omega

noncomputable def majorityPlusBribeThreshold (k m : ℕ) : ℝ :=
  -((k : ℝ) + 1) / Real.sqrt m

noncomputable def majorityMinusBribeThreshold (k m : ℕ) : ℝ :=
  ((k : ℝ) - 1) / Real.sqrt m

theorem majorityAfterHeadBribe_one_indicator
    (k m : ℕ) (hm : 0 < m) (y : SignCube m) :
    (if majorityAfterHeadBribe k m 1 y = 1 then (1 : ℝ) else 0) =
      hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y := by
  unfold majorityAfterHeadBribe majorityPlusBribeThreshold hammingUpperTailIndicator
  simp only [signValue_one, mul_one]
  rw [if_congr (thresholdSign_nat_add_sign_sum_eq_one_iff k m y) rfl rfl]
  apply if_congr _ rfl rfl
  unfold normalizedRademacherSum linearForm
  simp only
  rw [← Finset.mul_sum]
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsum : (∑ j, signValue (y j)) = ((∑ j, (y j : ℤ) : ℤ) : ℝ) := by
    simp [signValue]
  rw [hsum]
  rw [show (Real.sqrt (m : ℝ))⁻¹ * ((∑ j, (y j : ℤ) : ℤ) : ℝ) =
      ((∑ j, (y j : ℤ) : ℤ) : ℝ) / Real.sqrt m by ring,
    div_lt_div_iff_of_pos_right hsqrt]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

theorem majorityAfterHeadBribe_neg_one_one_indicator
    (k m : ℕ) (hm : 0 < m) (y : SignCube m) :
    (if majorityAfterHeadBribe k m (-1) y = 1 then (1 : ℝ) else 0) =
      hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y := by
  unfold majorityAfterHeadBribe majorityMinusBribeThreshold hammingUpperTailIndicator
  simp only [signValue_neg_one, mul_neg, mul_one]
  rw [if_congr (thresholdSign_sign_sum_sub_nat_eq_one_iff k m y) rfl rfl]
  apply if_congr _ rfl rfl
  unfold normalizedRademacherSum linearForm
  simp only
  rw [← Finset.mul_sum]
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hsum : (∑ j, signValue (y j)) = ((∑ j, (y j : ℤ) : ℤ) : ℝ) := by
    simp [signValue]
  rw [hsum]
  rw [show (Real.sqrt (m : ℝ))⁻¹ * ((∑ j, (y j : ℤ) : ℤ) : ℝ) =
      ((∑ j, (y j : ℤ) : ℤ) : ℝ) / Real.sqrt m by ring,
    div_lt_div_iff_of_pos_right hsqrt]
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

theorem positiveBias_bribeFunction_majority_head
    (k m : ℕ) (b : Sign) :
    positiveBias (bribeFunction (majority (k + m)) (majorityHeadCoalition k m) b) =
      uniformProbability (fun y : SignCube m ↦ majorityAfterHeadBribe k m b y = 1) := by
  unfold positiveBias uniformProbability
  rw [show (fun x : SignCube (k + m) ↦
      if bribeFunction (majority (k + m)) (majorityHeadCoalition k m) b x = 1
      then (1 : ℝ) else 0) =
      fun x ↦ if majorityAfterHeadBribe k m b
        (majorityCoalitionSplitEquiv k m x).2 = 1 then 1 else 0 by
    funext x
    rw [bribeFunction_majority_head_apply]]
  simpa only using (expect_majorityCoalitionSplit_tail k m
    (fun y ↦ if majorityAfterHeadBribe k m b y = 1 then (1 : ℝ) else 0))

theorem positiveBias_bribeFunction_majority_head_one
    (k m : ℕ) (hm : 0 < m) :
    positiveBias (bribeFunction (majority (k + m)) (majorityHeadCoalition k m) 1) =
      𝔼 y : SignCube m,
        hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y := by
  rw [positiveBias_bribeFunction_majority_head]
  unfold uniformProbability
  apply Finset.expect_congr rfl
  intro y _
  exact majorityAfterHeadBribe_one_indicator k m hm y

theorem positiveBias_bribeFunction_majority_head_neg_one
    (k m : ℕ) (hm : 0 < m) :
    positiveBias (bribeFunction (majority (k + m)) (majorityHeadCoalition k m) (-1)) =
      𝔼 y : SignCube m,
        hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y := by
  rw [positiveBias_bribeFunction_majority_head]
  unfold uniformProbability
  apply Finset.expect_congr rfl
  intro y _
  exact majorityAfterHeadBribe_neg_one_one_indicator k m hm y

theorem positiveBias_majority_eq_hammingUpperTail
    (n : ℕ) (hn : 0 < n) :
    positiveBias (majority n) =
      𝔼 y : SignCube n,
        hammingUpperTailIndicator (-1 / Real.sqrt n) n y := by
  unfold positiveBias uniformProbability
  apply Finset.expect_congr rfl
  intro y _
  have h := majorityAfterHeadBribe_one_indicator 0 n hn y
  simp only [majorityAfterHeadBribe, majorityPlusBribeThreshold,
    Nat.cast_zero, signValue_one, zero_mul, zero_add] at h
  exact h

theorem coalitionalInfluenceToward_one_eq_positiveBias_change
    {n : ℕ} (f : BooleanFunction n) (hf : Monotone f) (J : Finset (Fin n)) :
    coalitionalInfluenceToward f J 1 =
      positiveBias (bribeFunction f J 1) - positiveBias f := by
  rw [coalitionalInfluenceToward_one_eq_mean_change f hf,
    positiveBias_eq_mean, positiveBias_eq_mean]
  ring

theorem coalitionalInfluenceToward_neg_one_eq_positiveBias_change
    {n : ℕ} (f : BooleanFunction n) (hf : Monotone f) (J : Finset (Fin n)) :
    coalitionalInfluenceToward f J (-1) =
      positiveBias f - positiveBias (bribeFunction f J (-1)) := by
  rw [coalitionalInfluenceToward_neg_one_eq_mean_change f hf,
    positiveBias_eq_mean, positiveBias_eq_mean]
  ring

/-- Exact finite formula for the canonical Majority coalition's toward-`+1` influence. -/
theorem coalitionalInfluenceToward_majority_head_one
    (k m : ℕ) (hm : 0 < m) :
    coalitionalInfluenceToward (majority (k + m)) (majorityHeadCoalition k m) 1 =
      (𝔼 y : SignCube m,
          hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y) -
        (𝔼 x : SignCube (k + m),
          hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) := by
  rw [coalitionalInfluenceToward_one_eq_positiveBias_change
    (majority (k + m)) (majority_monotone _),
    positiveBias_bribeFunction_majority_head_one k m hm,
    positiveBias_majority_eq_hammingUpperTail (k + m) (by omega)]
  simp only [Nat.cast_add]

/-- Exact finite formula for the canonical Majority coalition's toward-`-1` influence. -/
theorem coalitionalInfluenceToward_majority_head_neg_one
    (k m : ℕ) (hm : 0 < m) :
    coalitionalInfluenceToward (majority (k + m)) (majorityHeadCoalition k m) (-1) =
      (𝔼 x : SignCube (k + m),
          hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
        (𝔼 y : SignCube m,
          hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y) := by
  rw [coalitionalInfluenceToward_neg_one_eq_positiveBias_change
    (majority (k + m)) (majority_monotone _),
    positiveBias_bribeFunction_majority_head_neg_one k m hm,
    positiveBias_majority_eq_hammingUpperTail (k + m) (by omega)]
  simp only [Nat.cast_add]

/-- Uniform Berry--Esseen estimate at an arbitrary threshold and every positive dimension. -/
theorem abs_expect_hammingUpperTailIndicator_dimension_le
    (u : ℝ) (n : ℕ) (hn : 0 < n) :
    |(𝔼 x : SignCube n, hammingUpperTailIndicator u n x) -
        standardGaussianUpperTail u| ≤
      2 * thirdMomentBerryEsseenConstant * (Real.sqrt n)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.succ_eq_add_one] using
    abs_expect_hammingUpperTailIndicator_sub_standardGaussianUpperTail_le u m

/-- Explicit finite Berry--Esseen errors for both directed Majority coalitional influences. -/
theorem majority_head_directed_influence_finite_error
    (k m : ℕ) (hm : 0 < m) :
    |coalitionalInfluenceToward (majority (k + m))
          (majorityHeadCoalition k m) 1 -
        (standardGaussianUpperTail (majorityPlusBribeThreshold k m) -
          standardGaussianUpperTail (-1 / Real.sqrt (k + m)))| ≤
      2 * thirdMomentBerryEsseenConstant *
        ((Real.sqrt m)⁻¹ + (Real.sqrt (k + m))⁻¹) ∧
    |coalitionalInfluenceToward (majority (k + m))
          (majorityHeadCoalition k m) (-1) -
        (standardGaussianUpperTail (-1 / Real.sqrt (k + m)) -
          standardGaussianUpperTail (majorityMinusBribeThreshold k m))| ≤
      2 * thirdMomentBerryEsseenConstant *
        ((Real.sqrt m)⁻¹ + (Real.sqrt (k + m))⁻¹) := by
  have hmErr := abs_expect_hammingUpperTailIndicator_dimension_le
    (majorityPlusBribeThreshold k m) m hm
  have hmNegErr := abs_expect_hammingUpperTailIndicator_dimension_le
    (majorityMinusBribeThreshold k m) m hm
  have hnErr := abs_expect_hammingUpperTailIndicator_dimension_le
    (-1 / Real.sqrt (k + m)) (k + m) (by omega)
  rw [Nat.cast_add] at hnErr
  constructor
  · rw [coalitionalInfluenceToward_majority_head_one k m hm]
    calc
      |((𝔼 y : SignCube m,
            hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y) -
          (𝔼 x : SignCube (k + m),
            hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x)) -
          (standardGaussianUpperTail (majorityPlusBribeThreshold k m) -
            standardGaussianUpperTail (-1 / Real.sqrt (k + m)))| =
          |((𝔼 y : SignCube m,
              hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y) -
              standardGaussianUpperTail (majorityPlusBribeThreshold k m)) -
            ((𝔼 x : SignCube (k + m),
              hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
              standardGaussianUpperTail (-1 / Real.sqrt (k + m)))| := by
        congr 1
        ring
      _ ≤ |(𝔼 y : SignCube m,
              hammingUpperTailIndicator (majorityPlusBribeThreshold k m) m y) -
              standardGaussianUpperTail (majorityPlusBribeThreshold k m)| +
            |(𝔼 x : SignCube (k + m),
              hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
              standardGaussianUpperTail (-1 / Real.sqrt (k + m))| := abs_sub _ _
      _ ≤ 2 * thirdMomentBerryEsseenConstant *
          ((Real.sqrt m)⁻¹ + (Real.sqrt (k + m))⁻¹) := by
        rw [mul_add]
        exact add_le_add hmErr hnErr
  · rw [coalitionalInfluenceToward_majority_head_neg_one k m hm]
    calc
      |((𝔼 x : SignCube (k + m),
            hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
          (𝔼 y : SignCube m,
            hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y)) -
          (standardGaussianUpperTail (-1 / Real.sqrt (k + m)) -
            standardGaussianUpperTail (majorityMinusBribeThreshold k m))| =
          |((𝔼 x : SignCube (k + m),
              hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
              standardGaussianUpperTail (-1 / Real.sqrt (k + m))) -
            ((𝔼 y : SignCube m,
              hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y) -
              standardGaussianUpperTail (majorityMinusBribeThreshold k m))| := by
        congr 1
        ring
      _ ≤ |(𝔼 x : SignCube (k + m),
              hammingUpperTailIndicator (-1 / Real.sqrt (k + m)) (k + m) x) -
              standardGaussianUpperTail (-1 / Real.sqrt (k + m))| +
            |(𝔼 y : SignCube m,
              hammingUpperTailIndicator (majorityMinusBribeThreshold k m) m y) -
              standardGaussianUpperTail (majorityMinusBribeThreshold k m)| := abs_sub _ _
      _ ≤ 2 * thirdMomentBerryEsseenConstant *
          ((Real.sqrt m)⁻¹ + (Real.sqrt (k + m))⁻¹) := by
        rw [mul_add]
        simpa only [add_comm] using add_le_add hnErr hmNegErr

/-- Moving-threshold CLT with the explicit uniform Berry--Esseen error. -/
theorem tendsto_expect_hammingUpperTailIndicator_of_tendsto
    (d : ℕ → ℕ) (u : ℕ → ℝ) (a : ℝ)
    (hd : Tendsto d atTop atTop) (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun q ↦
      𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x)
      atTop (𝓝 (standardGaussianUpperTail a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (g := fun q ↦
    2 * thirdMomentBerryEsseenConstant * (Real.sqrt (d q))⁻¹ +
      |standardGaussianUpperTail (u q) - standardGaussianUpperTail a|)
  · exact Eventually.of_forall fun q ↦ dist_nonneg
  · filter_upwards [hd.eventually (eventually_ge_atTop 1)] with q hdq
    rw [Real.dist_eq]
    calc
      |(𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x) -
          standardGaussianUpperTail a| ≤
          |(𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x) -
            standardGaussianUpperTail (u q)| +
          |standardGaussianUpperTail (u q) - standardGaussianUpperTail a| := by
        exact abs_sub_le _ _ _
      _ ≤ 2 * thirdMomentBerryEsseenConstant * (Real.sqrt (d q))⁻¹ +
          |standardGaussianUpperTail (u q) - standardGaussianUpperTail a| := by
        gcongr
        exact abs_expect_hammingUpperTailIndicator_dimension_le (u q) (d q) hdq
  · have hsqrt : Tendsto (fun q ↦ (Real.sqrt (d q : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd))
    have herror := hsqrt.const_mul
      (2 * ProbabilityTheory.thirdMomentBerryEsseenConstant)
    have htail := (continuous_standardGaussianUpperTail.tendsto a).comp hu
    have htailError : Tendsto (fun q ↦
        |standardGaussianUpperTail (u q) - standardGaussianUpperTail a|)
        atTop (𝓝 0) := by
      simpa using (htail.sub
        (tendsto_const_nhds (x := standardGaussianUpperTail a))).abs
    simpa using herror.add htailError

/-- The common Gaussian limit for each directed Majority coalitional influence. -/
noncomputable def majorityCoalitionGaussianLimit (t : ℝ) : ℝ :=
  1 / 2 - standardGaussianUpperTail t

theorem standardGaussianUpperTail_zero :
    standardGaussianUpperTail 0 = 1 / 2 := by
  have h := standardGaussianUpperTail_neg 0
  norm_num at h ⊢
  linarith

theorem tendsto_majorityPlusBribeThreshold
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkm : Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ majorityPlusBribeThreshold (k q) (m q))
      atTop (𝓝 (-t)) := by
  have hinv : Tendsto (fun q ↦ (Real.sqrt (m q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hlim := hkm.neg.sub hinv
  have hlim' : Tendsto (fun q ↦
      -((k q : ℝ) / Real.sqrt (m q)) - (Real.sqrt (m q : ℝ))⁻¹)
      atTop (𝓝 (-t)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
  unfold majorityPlusBribeThreshold
  have hsqrt : Real.sqrt (m q : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt]
  ring

theorem tendsto_majorityMinusBribeThreshold
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkm : Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ majorityMinusBribeThreshold (k q) (m q))
      atTop (𝓝 t) := by
  have hinv : Tendsto (fun q ↦ (Real.sqrt (m q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hlim := hkm.sub hinv
  have hlim' : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (m q) - (Real.sqrt (m q : ℝ))⁻¹)
      atTop (𝓝 t) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
  unfold majorityMinusBribeThreshold
  have hsqrt : Real.sqrt (m q : ℝ) ≠ 0 := by positivity
  field_simp [hsqrt]

theorem tendsto_majorityBaselineThreshold
    (k m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun q ↦ -1 / Real.sqrt (k q + m q : ℝ)) atTop (𝓝 0) := by
  have hdim : Tendsto (fun q ↦ k q + m q) atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun q ↦ by omega) hm
  have hsqrt := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hdim)
  have h := (tendsto_inv_atTop_zero.comp hsqrt).neg
  have h' : Tendsto (fun q ↦ -(Real.sqrt (k q + m q : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Nat.cast_add, neg_zero] using h
  apply h'.congr'
  exact Eventually.of_forall fun q ↦ by ring

/-- Exercise 9.25(5): both directed influences of the canonical size-`k_q` Majority coalition
converge to `Φ(t)-1/2`, represented as `1/2 - upperTail(t)`. -/
theorem tendsto_majority_head_directed_influences
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkm : Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) 1)
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) ∧
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) (-1))
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) := by
  have hdim : Tendsto (fun q ↦ k q + m q) atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun q ↦ by omega) hm
  have hplusThreshold := tendsto_majorityPlusBribeThreshold k m t hm hkm
  have hminusThreshold := tendsto_majorityMinusBribeThreshold k m t hm hkm
  have hbaseThreshold := tendsto_majorityBaselineThreshold k m hm
  have hplusExpectation := tendsto_expect_hammingUpperTailIndicator_of_tendsto
    m (fun q ↦ majorityPlusBribeThreshold (k q) (m q)) (-t) hm hplusThreshold
  have hminusExpectation := tendsto_expect_hammingUpperTailIndicator_of_tendsto
    m (fun q ↦ majorityMinusBribeThreshold (k q) (m q)) t hm hminusThreshold
  have hbaseExpectation := tendsto_expect_hammingUpperTailIndicator_of_tendsto
    (fun q ↦ k q + m q) (fun q ↦ -1 / Real.sqrt (k q + m q : ℝ)) 0
    hdim hbaseThreshold
  have hplusDiff := hplusExpectation.sub hbaseExpectation
  have hminusDiff := hbaseExpectation.sub hminusExpectation
  have hplusLimit : standardGaussianUpperTail (-t) -
      standardGaussianUpperTail 0 = majorityCoalitionGaussianLimit t := by
    rw [standardGaussianUpperTail_neg, standardGaussianUpperTail_zero]
    unfold majorityCoalitionGaussianLimit
    ring
  have hminusLimit : standardGaussianUpperTail 0 -
      standardGaussianUpperTail t = majorityCoalitionGaussianLimit t := by
    rw [standardGaussianUpperTail_zero]
    rfl
  rw [hplusLimit] at hplusDiff
  rw [hminusLimit] at hminusDiff
  constructor
  · apply hplusDiff.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
    exact (coalitionalInfluenceToward_majority_head_one (k q) (m q) hmq).symm
  · apply hminusDiff.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
    exact (coalitionalInfluenceToward_majority_head_neg_one (k q) (m q) hmq).symm

/-- Exercise 9.25(5): total Majority coalitional influence has limit
`2 Φ(t) - 1`. -/
theorem tendsto_majority_head_total_coalitionalInfluence
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkm : Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluence
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)))
      atTop (𝓝 (2 * majorityCoalitionGaussianLimit t)) := by
  obtain ⟨hplus, hminus⟩ :=
    tendsto_majority_head_directed_influences k m t hm hkm
  have hsum := hplus.add hminus
  have hsum' : Tendsto (fun q ↦
      coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) 1 +
        coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) (-1))
      atTop (𝓝 (2 * majorityCoalitionGaussianLimit t)) := by
    simpa only [two_mul] using hsum
  apply hsum'.congr'
  filter_upwards [] with q
  rw [coalitionalInfluence_eq_toward_add_toward]

/-- Parameter bridge from the book's total dimension `n=k+m` to the outside-coordinate
normalization used by the Berry--Esseen reduction. -/
theorem tendsto_majority_outside_ratio_of_total_ratio
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop (𝓝 t) := by
  let n : ℕ → ℕ := fun q ↦ k q + m q
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun q ↦ by
      dsimp [n]
      omega) hm
  have hinvSqrtN : Tendsto (fun q ↦ (Real.sqrt (n q : ℝ))⁻¹)
      atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hkOverNRaw := hkn.mul hinvSqrtN
  have hkOverN : Tendsto (fun q ↦ (k q : ℝ) / n q) atTop (𝓝 0) := by
    have hkOverNRaw' : Tendsto (fun q ↦
        (k q : ℝ) / Real.sqrt (k q + m q) *
          (Real.sqrt (n q : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using hkOverNRaw
    apply hkOverNRaw'.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with q hnq
    have hnpos : 0 < (n q : ℝ) := by positivity
    have hsqrt : Real.sqrt (n q : ℝ) ^ 2 = n q := Real.sq_sqrt hnpos.le
    dsimp [n] at hsqrt ⊢
    rw [Nat.cast_add] at hsqrt ⊢
    field_simp [Real.sqrt_ne_zero'.mpr hnpos]
    rw [hsqrt]
  have hmOverN : Tendsto (fun q ↦ (m q : ℝ) / n q) atTop (𝓝 1) := by
    have hsub := (tendsto_const_nhds : Tendsto (fun _q : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      hkOverN
    have hsub' : Tendsto (fun q ↦ 1 - (k q : ℝ) / n q)
        atTop (𝓝 1) := by simpa using hsub
    apply hsub'.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with q hnq
    dsimp [n]
    rw [Nat.cast_add]
    have hsumNat : 0 < k q + m q := by
      dsimp [n] at hnq
      omega
    have hsum : (k q : ℝ) + m q ≠ 0 := by exact_mod_cast hsumNat.ne'
    field_simp [hsum]
    ring
  have hsqrtQuot : Tendsto (fun q ↦
      Real.sqrt (m q : ℝ) / Real.sqrt (n q : ℝ)) atTop (𝓝 1) := by
    have hsqrt : Tendsto (fun q ↦ Real.sqrt ((m q : ℝ) / n q))
        atTop (𝓝 1) := by simpa using hmOverN.sqrt
    apply hsqrt.congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with q hnq
    rw [← Real.sqrt_div (by positivity : 0 ≤ (m q : ℝ))]
  have hdiv := hkn.div hsqrtQuot one_ne_zero
  change Tendsto (fun q ↦
      ((k q : ℝ) / Real.sqrt (k q + m q)) /
        (Real.sqrt (m q : ℝ) / Real.sqrt (n q : ℝ)))
      atTop (𝓝 (t / 1)) at hdiv
  have hdiv' : Tendsto (fun q ↦
      ((k q : ℝ) / Real.sqrt (k q + m q)) /
        (Real.sqrt (m q : ℝ) / Real.sqrt (n q : ℝ)))
      atTop (𝓝 t) := by simpa using hdiv
  apply hdiv'.congr'
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hn.eventually (eventually_ge_atTop 1)] with q hmq hnq
  have hmpos : 0 < Real.sqrt (m q : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hnpos : 0 < Real.sqrt (n q : ℝ) := Real.sqrt_pos.2 (by positivity)
  dsimp [n]
  rw [Nat.cast_add]
  field_simp [hmpos.ne', hnpos.ne']

/-- Exercise 9.25(5) with the book's normalization `|J_q|/sqrt(k_q+m_q) → t`. -/
theorem tendsto_majority_head_directed_influences_totalDimension
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) 1)
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) ∧
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) (-1))
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) :=
  tendsto_majority_head_directed_influences k m t hm
    (tendsto_majority_outside_ratio_of_total_ratio k m t hm hkn)

/-- Exercise 9.25(5), total influence with the book's total-dimension normalization. -/
theorem tendsto_majority_head_total_coalitionalInfluence_totalDimension
    (k m : ℕ → ℕ) (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluence
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)))
      atTop (𝓝 (2 * majorityCoalitionGaussianLimit t)) :=
  tendsto_majority_head_total_coalitionalInfluence k m t hm
    (tendsto_majority_outside_ratio_of_total_ratio k m t hm hkn)

/-- Exercise 9.25(5), `o(sqrt n)` corollary. -/
theorem tendsto_majority_head_total_coalitionalInfluence_zero_of_subsqrt
    (k m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 0)) :
    Tendsto (fun q ↦ coalitionalInfluence
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)))
      atTop (𝓝 0) := by
  have h := tendsto_majority_head_total_coalitionalInfluence_totalDimension
    k m 0 hm hkn
  simpa [majorityCoalitionGaussianLimit, standardGaussianUpperTail_zero] using h

theorem tendsto_expect_hammingUpperTailIndicator_of_tail_tendsto
    (d : ℕ → ℕ) (u : ℕ → ℝ) (L : ℝ)
    (hd : Tendsto d atTop atTop)
    (htail : Tendsto (fun q ↦ standardGaussianUpperTail (u q)) atTop (𝓝 L)) :
    Tendsto (fun q ↦
      𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x)
      atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (g := fun q ↦
    2 * thirdMomentBerryEsseenConstant * (Real.sqrt (d q))⁻¹ +
      |standardGaussianUpperTail (u q) - L|)
  · exact Eventually.of_forall fun _ ↦ dist_nonneg
  · filter_upwards [hd.eventually (eventually_ge_atTop 1)] with q hdq
    rw [Real.dist_eq]
    calc
      |(𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x) - L| ≤
          |(𝔼 x : SignCube (d q), hammingUpperTailIndicator (u q) (d q) x) -
            standardGaussianUpperTail (u q)| +
          |standardGaussianUpperTail (u q) - L| := abs_sub_le _ _ _
      _ ≤ 2 * thirdMomentBerryEsseenConstant * (Real.sqrt (d q))⁻¹ +
          |standardGaussianUpperTail (u q) - L| := by
        gcongr
        exact abs_expect_hammingUpperTailIndicator_dimension_le (u q) (d q) hdq
  · have hsqrt : Tendsto (fun q ↦ (Real.sqrt (d q : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd))
    have herror := hsqrt.const_mul (2 * thirdMomentBerryEsseenConstant)
    have htailError : Tendsto (fun q ↦ |standardGaussianUpperTail (u q) - L|)
        atTop (𝓝 0) := by
      simpa using (htail.sub (tendsto_const_nhds (x := L))).abs
    simpa using herror.add htailError

theorem tendsto_majority_outside_ratio_atTop_of_total_ratio_atTop
    (k m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop atTop) :
    Tendsto (fun q ↦ (k q : ℝ) / Real.sqrt (m q)) atTop atTop := by
  apply tendsto_atTop_mono' atTop ?_ hkn
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
  have hmpos : 0 < (m q : ℝ) := by positivity
  have hmn : (m q : ℝ) ≤ k q + m q := by exact_mod_cast (Nat.le_add_left (m q) (k q))
  have hsqrt : Real.sqrt (m q : ℝ) ≤ Real.sqrt (k q + m q : ℝ) :=
    Real.sqrt_le_sqrt hmn
  exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hmpos) hsqrt

/-- Exercise 9.25(5), `ω(sqrt n)` corollary. -/
theorem tendsto_majority_head_total_coalitionalInfluence_one_of_omega_sqrt
    (k m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop atTop) :
    Tendsto (fun q ↦ coalitionalInfluence
        (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)))
      atTop (𝓝 1) := by
  have hout := tendsto_majority_outside_ratio_atTop_of_total_ratio_atTop k m hm hkn
  have hinv : Tendsto (fun q ↦ (Real.sqrt (m q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  have hplusThreshold : Tendsto (fun q ↦
      majorityPlusBribeThreshold (k q) (m q)) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hout
    have hadd := hinv.neg.add_atBot hneg
    apply hadd.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
    unfold majorityPlusBribeThreshold
    have hsqrt : Real.sqrt (m q : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp [hsqrt]
    ring
  have hminusThreshold : Tendsto (fun q ↦
      majorityMinusBribeThreshold (k q) (m q)) atTop atTop := by
    have hadd := hinv.neg.add_atTop hout
    apply hadd.congr'
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
    unfold majorityMinusBribeThreshold
    have hsqrt : Real.sqrt (m q : ℝ) ≠ 0 := by positivity
    field_simp [hsqrt]
    ring
  have hdim : Tendsto (fun q ↦ k q + m q) atTop atTop := by
    apply tendsto_atTop_mono' atTop (Eventually.of_forall fun q ↦ by omega) hm
  have hbaseThreshold := tendsto_majorityBaselineThreshold k m hm
  have hplusExpectation := tendsto_expect_hammingUpperTailIndicator_of_tail_tendsto
    m (fun q ↦ majorityPlusBribeThreshold (k q) (m q)) 1 hm
    (tendsto_standardGaussianUpperTail_atBot.comp hplusThreshold)
  have hminusExpectation := tendsto_expect_hammingUpperTailIndicator_of_tail_tendsto
    m (fun q ↦ majorityMinusBribeThreshold (k q) (m q)) 0 hm
    (tendsto_standardGaussianUpperTail_atTop.comp hminusThreshold)
  have hbaseExpectation := tendsto_expect_hammingUpperTailIndicator_of_tendsto
    (fun q ↦ k q + m q) (fun q ↦ -1 / Real.sqrt (k q + m q : ℝ)) 0
    hdim hbaseThreshold
  have hplusDiff : Tendsto (fun q ↦
      (𝔼 y : SignCube (m q), hammingUpperTailIndicator
          (majorityPlusBribeThreshold (k q) (m q)) (m q) y) -
        (𝔼 x : SignCube (k q + m q), hammingUpperTailIndicator
          (-1 / Real.sqrt (k q + m q : ℝ)) (k q + m q) x))
      atTop (𝓝 (1 / 2)) := by
    have h := hplusExpectation.sub hbaseExpectation
    norm_num [standardGaussianUpperTail_zero] at h
    exact h
  have hminusDiff : Tendsto (fun q ↦
      (𝔼 x : SignCube (k q + m q), hammingUpperTailIndicator
          (-1 / Real.sqrt (k q + m q : ℝ)) (k q + m q) x) -
        (𝔼 y : SignCube (m q), hammingUpperTailIndicator
          (majorityMinusBribeThreshold (k q) (m q)) (m q) y))
      atTop (𝓝 (1 / 2)) := by
    have h := hbaseExpectation.sub hminusExpectation
    norm_num [standardGaussianUpperTail_zero] at h
    exact h
  have hdirected :
      Tendsto (fun q ↦ coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) 1)
        atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun q ↦ coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) (-1))
        atTop (𝓝 (1 / 2)) := by
    constructor
    · apply hplusDiff.congr'
      filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
      exact (coalitionalInfluenceToward_majority_head_one (k q) (m q) hmq).symm
    · apply hminusDiff.congr'
      filter_upwards [hm.eventually (eventually_ge_atTop 1)] with q hmq
      exact (coalitionalInfluenceToward_majority_head_neg_one (k q) (m q) hmq).symm
  have hsum := hdirected.1.add hdirected.2
  have hsum' : Tendsto (fun q ↦
      coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) 1 +
        coalitionalInfluenceToward
          (majority (k q + m q)) (majorityHeadCoalition (k q) (m q)) (-1))
      atTop (𝓝 1) := by norm_num at hsum ⊢; exact hsum
  apply hsum'.congr'
  filter_upwards [] with q
  rw [coalitionalInfluence_eq_toward_add_toward]

/-! ### Transport from the canonical coalition to an arbitrary coalition -/

/-- A coordinate permutation carrying `A` onto `B`. -/
noncomputable def coalitionTransportPerm
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) :
    Equiv.Perm (Fin n) :=
  let e : {i // i ∈ A} ≃ {i // i ∈ B} :=
    Fintype.equivOfCardEq (by simpa using hcard)
  Equiv.extendSubtype e

theorem mem_coalitionTransportPerm_iff
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) (i : Fin n) :
    coalitionTransportPerm A B hcard i ∈ B ↔ i ∈ A := by
  classical
  let e : {j // j ∈ A} ≃ {j // j ∈ B} :=
    Fintype.equivOfCardEq (by simpa using hcard)
  by_cases hi : i ∈ A
  · rw [coalitionTransportPerm, Equiv.extendSubtype_apply_of_mem e i hi]
    simp [hi]
  · constructor
    · intro hB
      exact False.elim ((Equiv.extendSubtype_not_mem e i hi) hB)
    · exact fun hA ↦ (hi hA).elim

theorem bribeInput_permuteInput_coalitionTransport
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (b : Sign) (x : SignCube n) :
    bribeInput A b (permuteInput (coalitionTransportPerm A B hcard) x) =
      permuteInput (coalitionTransportPerm A B hcard) (bribeInput B b x) := by
  funext i
  by_cases hi : i ∈ A
  · have hmap : coalitionTransportPerm A B hcard i ∈ B :=
      (mem_coalitionTransportPerm_iff A B hcard i).2 hi
    simp [bribeInput, permuteInput, hi, hmap]
  · have hmap : coalitionTransportPerm A B hcard i ∉ B := by
      intro h
      exact hi ((mem_coalitionTransportPerm_iff A B hcard i).1 h)
    simp [bribeInput, permuteInput, hi, hmap]

theorem mean_bribeFunction_majority_eq_of_card
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) (b : Sign) :
    mean (bribeFunction (majority n) A b).toReal =
      mean (bribeFunction (majority n) B b).toReal := by
  let τ := coalitionTransportPerm A B hcard
  unfold mean
  apply Fintype.expect_equiv (permuteInputEquiv τ).symm
  intro x
  simp only [BooleanFunction.toReal]
  unfold bribeFunction
  change signValue (majority n (bribeInput A b x)) =
    signValue (majority n (bribeInput B b (permuteInput τ.symm x)))
  have hrel := bribeInput_permuteInput_coalitionTransport
    A B hcard b (permuteInput τ.symm x)
  have hcancel : permuteInput τ (permuteInput τ.symm x) = x := by
    funext i
    simp [permuteInput]
  rw [hcancel] at hrel
  rw [hrel, majority_symmetric n τ]

theorem coalitionalInfluenceToward_majority_eq_of_card
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) (b : Sign) :
    coalitionalInfluenceToward (majority n) A b =
      coalitionalInfluenceToward (majority n) B b := by
  rcases Int.units_eq_one_or b with rfl | rfl
  · rw [coalitionalInfluenceToward_one_eq_mean_change
      (majority n) (majority_monotone n),
      coalitionalInfluenceToward_one_eq_mean_change
      (majority n) (majority_monotone n),
      mean_bribeFunction_majority_eq_of_card A B hcard]
  · rw [coalitionalInfluenceToward_neg_one_eq_mean_change
      (majority n) (majority_monotone n),
      coalitionalInfluenceToward_neg_one_eq_mean_change
      (majority n) (majority_monotone n),
      mean_bribeFunction_majority_eq_of_card A B hcard]

theorem coalitionalInfluence_majority_eq_of_card
    {n : ℕ} (A B : Finset (Fin n)) (hcard : A.card = B.card) :
    coalitionalInfluence (majority n) A = coalitionalInfluence (majority n) B := by
  rw [coalitionalInfluence_eq_toward_add_toward,
    coalitionalInfluence_eq_toward_add_toward,
    coalitionalInfluenceToward_majority_eq_of_card A B hcard,
    coalitionalInfluenceToward_majority_eq_of_card A B hcard]

/-- Book-parameter corollary for arbitrary coalition sequences. -/
theorem tendsto_majority_arbitraryCoalition_total
    (k m : ℕ → ℕ)
    (J : (q : ℕ) → Finset (Fin (k q + m q)))
    (hcard : ∀ q, (J q).card = k q)
    (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluence (majority (k q + m q)) (J q))
      atTop (𝓝 (2 * majorityCoalitionGaussianLimit t)) := by
  have hcanonical :=
    tendsto_majority_head_total_coalitionalInfluence_totalDimension k m t hm hkn
  apply hcanonical.congr'
  exact Eventually.of_forall fun q ↦
    coalitionalInfluence_majority_eq_of_card (majorityHeadCoalition (k q) (m q))
      (J q) (by simpa using (hcard q).symm)

/-- Directed version of the arbitrary-coalition limit. -/
theorem tendsto_majority_arbitraryCoalition_directed
    (k m : ℕ → ℕ)
    (J : (q : ℕ) → Finset (Fin (k q + m q)))
    (hcard : ∀ q, (J q).card = k q)
    (t : ℝ) (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 t)) :
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (J q) 1)
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) ∧
    Tendsto (fun q ↦ coalitionalInfluenceToward
        (majority (k q + m q)) (J q) (-1))
      atTop (𝓝 (majorityCoalitionGaussianLimit t)) := by
  obtain ⟨hplus, hminus⟩ :=
    tendsto_majority_head_directed_influences_totalDimension k m t hm hkn
  constructor
  · apply hplus.congr'
    exact Eventually.of_forall fun q ↦
      coalitionalInfluenceToward_majority_eq_of_card
        (majorityHeadCoalition (k q) (m q)) (J q)
        (by simpa using (hcard q).symm) 1
  · apply hminus.congr'
    exact Eventually.of_forall fun q ↦
      coalitionalInfluenceToward_majority_eq_of_card
        (majorityHeadCoalition (k q) (m q)) (J q)
        (by simpa using (hcard q).symm) (-1)

theorem tendsto_majority_arbitraryCoalition_zero_of_subsqrt
    (k m : ℕ → ℕ)
    (J : (q : ℕ) → Finset (Fin (k q + m q)))
    (hcard : ∀ q, (J q).card = k q)
    (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop (𝓝 0)) :
    Tendsto (fun q ↦ coalitionalInfluence (majority (k q + m q)) (J q))
      atTop (𝓝 0) := by
  have h := tendsto_majority_head_total_coalitionalInfluence_zero_of_subsqrt
    k m hm hkn
  apply h.congr'
  exact Eventually.of_forall fun q ↦
    coalitionalInfluence_majority_eq_of_card (majorityHeadCoalition (k q) (m q))
      (J q) (by simpa using (hcard q).symm)

theorem tendsto_majority_arbitraryCoalition_one_of_omega_sqrt
    (k m : ℕ → ℕ)
    (J : (q : ℕ) → Finset (Fin (k q + m q)))
    (hcard : ∀ q, (J q).card = k q)
    (hm : Tendsto m atTop atTop)
    (hkn : Tendsto (fun q ↦
      (k q : ℝ) / Real.sqrt (k q + m q)) atTop atTop) :
    Tendsto (fun q ↦ coalitionalInfluence (majority (k q + m q)) (J q))
      atTop (𝓝 1) := by
  have h := tendsto_majority_head_total_coalitionalInfluence_one_of_omega_sqrt
    k m hm hkn
  apply h.congr'
  exact Eventually.of_forall fun q ↦
    coalitionalInfluence_majority_eq_of_card (majorityHeadCoalition (k q) (m q))
      (J q) (by simpa using (hcard q).symm)

end FABL
