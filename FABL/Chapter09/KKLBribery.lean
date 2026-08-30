/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter04.KKL
public import FABL.Chapter04.Parity
public import FABL.Chapter05.UnateFunctions
public import FABL.Chapter09.Friedgut

/-!
# KKL bribery and coalitions

Book items: Proposition 9.27, Equation (9.14), and the finite core of Exercises 9.25, 9.27,
and 9.28.

This module keeps the bribery process on the original cube: bribed coordinates are overwritten,
so their influences are zero, while KKL continues to use the original dimension.  This makes the
book's iterative argument and its `O(n / log n)` bound explicit.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Bribing a coordinate set -/

/-- Overwrite all coordinates in `J` by the sign `b`. -/
def bribeInput (J : Finset (Fin n)) (b : Sign) (x : SignCube n) : SignCube n :=
  fun i ↦ if i ∈ J then b else x i

/-- The Boolean function obtained by bribing every coordinate in `J` toward `b`. -/
def bribeFunction (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) :
    BooleanFunction n :=
  fun x ↦ f (bribeInput J b x)

@[simp] theorem bribeFunction_empty (f : BooleanFunction n) (b : Sign) :
    bribeFunction f ∅ b = f := by
  funext x
  apply congrArg f
  funext i
  simp [bribeInput]

theorem bribeInput_insert (J : Finset (Fin n)) (i : Fin n) (b : Sign)
    (x : SignCube n) :
    bribeInput (insert i J) b x = bribeInput J b (setCoordinate x i b) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [bribeInput]
  · simp [bribeInput, hji, setCoordinate_apply_of_ne]

theorem bribeFunction_insert (f : BooleanFunction n) (J : Finset (Fin n))
    (i : Fin n) (b : Sign) :
    bribeFunction f (insert i J) b =
      fun x ↦ bribeFunction f J b (setCoordinate x i b) := by
  funext x
  rw [bribeFunction, bribeFunction, bribeInput_insert]

theorem monotone_bribeFunction (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (b : Sign) :
    Monotone (bribeFunction f J b) := by
  intro x y hxy
  apply hf
  intro i
  by_cases hi : i ∈ J
  · simp [bribeInput, hi]
  · simpa [bribeInput, hi] using hxy i

theorem booleanInfluence_bribeFunction_eq_zero_of_mem
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign)
    {i : Fin n} (hi : i ∈ J) :
    booleanInfluence (bribeFunction f J b) i = 0 := by
  unfold booleanInfluence uniformProbability
  apply Finset.expect_eq_zero
  intro x _
  rw [if_neg]
  unfold IsPivotal bribeFunction bribeInput flipCoordinate
  intro hpiv
  apply hpiv
  apply congrArg f
  funext j
  by_cases hj : j ∈ J
  · simp [hj]
  · by_cases hji : j = i
    · subst j
      exact (hj hi).elim
    · simp [hj, hji]

/-- The mean of a Boolean function lies in `[-1,1]`. -/
theorem mean_toReal_mem_Icc (f : BooleanFunction n) :
    mean f.toReal ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · unfold mean
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (0 : ℝ) < Fintype.card (SignCube n) := by positivity
    apply (le_div_iff₀ hcard).2
    calc
      (-1 : ℝ) * Fintype.card (SignCube n) =
          ∑ _x : SignCube n, (-1 : ℝ) := by simp
      _ ≤ ∑ x : SignCube n, f.toReal x := by
        apply Finset.sum_le_sum
        intro x _
        rcases Int.units_eq_one_or (f x) with h | h <;>
          simp [BooleanFunction.toReal, h]
  · unfold mean
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (0 : ℝ) < Fintype.card (SignCube n) := by positivity
    apply (div_le_iff₀ hcard).2
    calc
      (∑ x : SignCube n, f.toReal x) ≤ ∑ _x : SignCube n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        rcases Int.units_eq_one_or (f x) with h | h <;>
          simp [BooleanFunction.toReal, h]
      _ = (1 : ℝ) * Fintype.card (SignCube n) := by simp

/-! ## Mean increment from one bribed coordinate -/

theorem mean_coordinateExpectation (f : SignCube n → ℝ) (i : Fin n) :
    mean (coordinateExpectation i f) = mean f := by
  have hlap : mean (coordinateLaplacian i f) = 0 := by
    rw [mean_eq_fourierCoeff_empty, fourierCoeff_coordinateLaplacian]
    simp
  unfold coordinateLaplacian at hlap
  change mean (f - coordinateExpectation i f) = 0 at hlap
  unfold mean at hlap ⊢
  rw [show (f - coordinateExpectation i f) =
      fun x ↦ f x - coordinateExpectation i f x by rfl,
    Finset.expect_sub_distrib] at hlap
  linarith

theorem mean_fixCoordinate_one (f : SignCube n → ℝ) (i : Fin n) :
    mean (fun x ↦ f (setCoordinate x i 1)) =
      mean f + fourierCoeff f {i} := by
  rw [← mean_discreteDerivative_eq_fourierCoeff_singleton]
  have hfun : (fun x ↦ f (setCoordinate x i 1)) =
      coordinateExpectation i f + discreteDerivative i f := by
    funext x
    simp only [Pi.add_apply, coordinateExpectation_apply, discreteDerivative_apply]
    ring
  rw [hfun]
  unfold mean
  simp only [Pi.add_apply]
  rw [Finset.expect_add_distrib]
  rw [← mean, mean_coordinateExpectation]
  rfl

/-- Equation (9.14), exact one-coordinate identity: bribing a monotone function toward `+1`
raises its mean by that coordinate's influence. -/
theorem mean_bribeFunction_insert_one
    (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (i : Fin n) :
    mean (bribeFunction f (insert i J) 1).toReal =
      mean (bribeFunction f J 1).toReal +
        booleanInfluence (bribeFunction f J 1) i := by
  rw [bribeFunction_insert]
  change mean (fun x ↦ (bribeFunction f J 1).toReal (setCoordinate x i 1)) = _
  rw [mean_fixCoordinate_one,
    ← influence_eq_fourierCoeff_singleton_of_monotone
      (bribeFunction f J 1) (monotone_bribeFunction f hf J 1) i,
    ← booleanInfluence_eq_influence_toReal]

/-! ## Equation (9.14): the quantitative KKL step -/

/-- Explicit per-step increment supplied by the project's `1/100` KKL constant while the mean
remains in `[-.99,.99]`. -/
noncomputable def briberyIncrement (n : ℕ) : ℝ :=
  199 * Real.log (n : ℝ) / (1000000 * (n : ℝ))

theorem variance_ge_of_mean_mem_bribery_window
    (f : BooleanFunction n)
    (hlower : -(99 : ℝ) / 100 ≤ mean f.toReal)
    (hupper : mean f.toReal ≤ (99 : ℝ) / 100) :
    (199 : ℝ) / 10000 ≤ variance f.toReal := by
  rw [(variance_eq_four_mul_probabilities f).1]
  have hsquare : mean f.toReal ^ 2 ≤ ((99 : ℝ) / 100) ^ 2 := by
    nlinarith [sq_nonneg (mean f.toReal + (99 : ℝ) / 100),
      sq_nonneg ((99 : ℝ) / 100 - mean f.toReal)]
  nlinarith

/-- Equation (9.14), quantitative form.  Unless the target mean has already been reached, KKL
provides a fresh coordinate whose bribery raises the mean by at least `briberyIncrement n`. -/
theorem exists_fresh_bribery_step
    (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (hn : 2 ≤ n)
    (hlower : -(99 : ℝ) / 100 ≤ mean (bribeFunction f J 1).toReal)
    (hupper : mean (bribeFunction f J 1).toReal < (99 : ℝ) / 100) :
    ∃ i : Fin n, i ∉ J ∧
      mean (bribeFunction f (insert i J) 1).toReal ≥
        mean (bribeFunction f J 1).toReal + briberyIncrement n := by
  let g := bribeFunction f J 1
  have hvarLower : (199 : ℝ) / 10000 ≤ variance g.toReal :=
    variance_ge_of_mean_mem_bribery_window g hlower hupper.le
  have hvarPos : 0 < variance g.toReal := lt_of_lt_of_le (by norm_num) hvarLower
  have hkkl := kkl g
  have hnpos : (0 : ℝ) < n := by positivity
  have hlogpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast hn)
  have hincrement : briberyIncrement n ≤ maximumInfluence g := by
    calc
      briberyIncrement n =
          ((199 : ℝ) / 10000) * Real.log (n : ℝ) / (100 * (n : ℝ)) := by
        unfold briberyIncrement
        ring
      _ ≤ variance g.toReal * Real.log (n : ℝ) / (100 * (n : ℝ)) := by
        gcongr
      _ ≤ maximumInfluence g := hkkl
  obtain ⟨i, hiMax⟩ := exists_booleanInfluence_eq_maximumInfluence g (by omega)
  have hmaxPos : 0 < maximumInfluence g := lt_of_lt_of_le
    (by unfold briberyIncrement at hincrement ⊢; positivity) hincrement
  have hiFresh : i ∉ J := by
    intro hiJ
    have hzero := booleanInfluence_bribeFunction_eq_zero_of_mem f J 1 hiJ
    change booleanInfluence g i = 0 at hzero
    have hmaxZero : maximumInfluence g = 0 := hiMax.symm.trans hzero
    rw [hmaxZero] at hmaxPos
    exact (lt_irrefl 0 hmaxPos).elim
  refine ⟨i, hiFresh, ?_⟩
  rw [mean_bribeFunction_insert_one f hf J i, hiMax]
  linarith

/-! ## The finite greedy bribery process -/

/-- A coordinate attaining maximum influence, in positive dimension. -/
noncomputable def maximumInfluenceCoordinate
    (f : BooleanFunction n) (hn : 0 < n) : Fin n :=
  Classical.choose (exists_booleanInfluence_eq_maximumInfluence f hn)

theorem booleanInfluence_maximumInfluenceCoordinate
    (f : BooleanFunction n) (hn : 0 < n) :
    booleanInfluence f (maximumInfluenceCoordinate f hn) = maximumInfluence f :=
  Classical.choose_spec (exists_booleanInfluence_eq_maximumInfluence f hn)

/-- The maximum-influence coordinate realizes the fresh KKL bribery step. -/
theorem maximumInfluenceCoordinate_bribery_step
    (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (hn : 2 ≤ n)
    (hlower : -(99 : ℝ) / 100 ≤ mean (bribeFunction f J 1).toReal)
    (hupper : mean (bribeFunction f J 1).toReal < (99 : ℝ) / 100) :
    let i := maximumInfluenceCoordinate (bribeFunction f J 1) (by omega)
    i ∉ J ∧
      mean (bribeFunction f (insert i J) 1).toReal ≥
        mean (bribeFunction f J 1).toReal + briberyIncrement n := by
  obtain ⟨j, hjFresh, hjStep⟩ :=
    exists_fresh_bribery_step f hf J hn hlower hupper
  let g := bribeFunction f J 1
  let i := maximumInfluenceCoordinate g (by omega)
  have hjInf : briberyIncrement n ≤ booleanInfluence g j := by
    rw [mean_bribeFunction_insert_one f hf J j] at hjStep
    linarith
  have hiMax : booleanInfluence g i = maximumInfluence g :=
    booleanInfluence_maximumInfluenceCoordinate g (by omega)
  have hiInf : briberyIncrement n ≤ booleanInfluence g i := by
    rw [hiMax]
    exact hjInf.trans (booleanInfluence_le_maximumInfluence g j)
  have hincPos : 0 < briberyIncrement n := by
    unfold briberyIncrement
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    positivity
  have hiFresh : i ∉ J := by
    intro hiJ
    have hzero := booleanInfluence_bribeFunction_eq_zero_of_mem f J 1 hiJ
    change booleanInfluence g i = 0 at hzero
    rw [hzero] at hiInf
    linarith
  refine ⟨hiFresh, ?_⟩
  rw [mean_bribeFunction_insert_one f hf J i]
  simpa [add_comm] using add_le_add_left hiInf (mean g.toReal)

/-- Greedy bribery sets; after reaching target mean `.99`, the process stays fixed. -/
noncomputable def briberySets
    (f : BooleanFunction n) (hn : 0 < n) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t + 1 =>
      let J := briberySets f hn t
      if mean (bribeFunction f J 1).toReal < (99 : ℝ) / 100 then
        insert (maximumInfluenceCoordinate (bribeFunction f J 1) hn) J
      else J

@[simp] theorem briberySets_zero (f : BooleanFunction n) (hn : 0 < n) :
    briberySets f hn 0 = ∅ := rfl

theorem briberySets_succ (f : BooleanFunction n) (hn : 0 < n) (t : ℕ) :
    briberySets f hn (t + 1) =
      if mean (bribeFunction f (briberySets f hn t) 1).toReal < (99 : ℝ) / 100 then
        insert (maximumInfluenceCoordinate
          (bribeFunction f (briberySets f hn t) 1) hn) (briberySets f hn t)
      else briberySets f hn t := rfl

theorem card_briberySets_le (f : BooleanFunction n) (hn : 0 < n) (t : ℕ) :
    (briberySets f hn t).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [briberySets_succ]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
      · exact ih.trans (Nat.le_succ t)

theorem briberyIncrement_nonneg (n : ℕ) : 0 ≤ briberyIncrement n := by
  unfold briberyIncrement
  by_cases hn : n = 0
  · subst n
    simp
  · have hnreal : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    positivity

/-- The mean dominates the initial mean plus one fixed KKL increment per genuinely bribed
coordinate. -/
theorem mean_briberySets_ge_initial_add_card_mul
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hmean : -(99 : ℝ) / 100 ≤ mean f.toReal) (t : ℕ) :
    mean (bribeFunction f (briberySets f (by omega) t) 1).toReal ≥
      mean f.toReal + (briberySets f (by omega) t).card * briberyIncrement n := by
  let hnpos : 0 < n := by omega
  induction t with
  | zero => simp
  | succ t ih =>
      rw [briberySets_succ]
      split_ifs with hbelow
      · have hlower : -(99 : ℝ) / 100 ≤
            mean (bribeFunction f (briberySets f hnpos t) 1).toReal := by
          have hinc := briberyIncrement_nonneg n
          have hcard : 0 ≤ ((briberySets f hnpos t).card : ℝ) := by positivity
          nlinarith
        have hstep := maximumInfluenceCoordinate_bribery_step
          f hf (briberySets f hnpos t) hn hlower hbelow
        have hfresh := hstep.1
        rw [show (insert (maximumInfluenceCoordinate
          (bribeFunction f (briberySets f hnpos t) 1) hnpos)
            (briberySets f hnpos t)).card =
          (briberySets f hnpos t).card + 1 by simp [hfresh]]
        push_cast
        nlinarith [hstep.2]
      · exact ih

/-- If the process is still below target after `t` rounds, every round has inserted a fresh
coordinate and the current set has cardinality `t`. -/
theorem card_briberySets_eq_of_mean_lt_target
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hmean : -(99 : ℝ) / 100 ≤ mean f.toReal) {t : ℕ}
    (ht : t ≤ n)
    (hbelow : mean (bribeFunction f (briberySets f (by omega) t) 1).toReal <
      (99 : ℝ) / 100) :
    (briberySets f (by omega) t).card = t := by
  let hnpos : 0 < n := by omega
  induction t with
  | zero => simp
  | succ t ih =>
      have hprev : mean (bribeFunction f (briberySets f hnpos t) 1).toReal <
          (99 : ℝ) / 100 := by
        by_contra hnot
        rw [briberySets_succ, if_neg hnot] at hbelow
        exact hnot hbelow
      have hprevCard := ih (Nat.le_of_succ_le ht) hprev
      have hlower : -(99 : ℝ) / 100 ≤
          mean (bribeFunction f (briberySets f hnpos t) 1).toReal := by
        have hinv := mean_briberySets_ge_initial_add_card_mul f hf hn hmean t
        have hinc := briberyIncrement_nonneg n
        have hcard : 0 ≤ ((briberySets f hnpos t).card : ℝ) := by positivity
        nlinarith
      have hfresh := (maximumInfluenceCoordinate_bribery_step
        f hf (briberySets f hnpos t) hn hlower hprev).1
      rw [briberySets_succ, if_pos hprev,
        show (insert (maximumInfluenceCoordinate
          (bribeFunction f (briberySets f hnpos t) 1) hnpos)
            (briberySets f hnpos t)).card =
          (briberySets f hnpos t).card + 1 by simp [hfresh], hprevCard]

/-- Bribing every coordinate toward `+1` has mean `+1` under the proposition's lower-mean
hypothesis. -/
theorem mean_bribeFunction_univ_one
    (f : BooleanFunction n) (hf : Monotone f)
    (hmean : -(99 : ℝ) / 100 ≤ mean f.toReal) :
    mean (bribeFunction f Finset.univ 1).toReal = 1 := by
  have hall : f (fun _ ↦ (1 : Sign)) = 1 := by
    rcases Int.units_eq_one_or (f (fun _ ↦ (1 : Sign))) with h | h
    · exact h
    · have hconst : f = fun _ ↦ (-1 : Sign) := by
        funext x
        have hx : f x ≤ f (fun _ ↦ (1 : Sign)) := by
          apply hf
          intro i
          exact sign_le_one (x i)
        rw [h] at hx
        exact le_antisymm hx (neg_one_le_sign (f x))
      rw [hconst] at hmean
      simp [mean, BooleanFunction.toReal] at hmean
      exfalso
      norm_num at hmean
  rw [show bribeFunction f Finset.univ 1 = fun _ ↦ (1 : Sign) by
    funext x
    change f (bribeInput Finset.univ 1 x) = 1
    rw [show bribeInput (Finset.univ : Finset (Fin n)) 1 x =
      (fun _ ↦ (1 : Sign)) by funext i; simp [bribeInput], hall]]
  simp [mean, BooleanFunction.toReal]

/-- The `n`-round greedy process reaches target `.99`. -/
theorem mean_briberySets_final_ge_target
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hmean : -(99 : ℝ) / 100 ≤ mean f.toReal) :
    (99 : ℝ) / 100 ≤
      mean (bribeFunction f (briberySets f (by omega) n) 1).toReal := by
  by_contra hnot
  have hbelow : mean (bribeFunction f (briberySets f (by omega) n) 1).toReal <
      (99 : ℝ) / 100 := lt_of_not_ge hnot
  have hcard := card_briberySets_eq_of_mean_lt_target f hf hn hmean
    (t := n) (by rfl) hbelow
  have huniv : briberySets f (by omega) n = (Finset.univ : Finset (Fin n)) := by
    apply Finset.eq_univ_of_card
    simpa using hcard
  rw [huniv, mean_bribeFunction_univ_one f hf hmean] at hbelow
  norm_num at hbelow

/-- Explicit-size positive half of Proposition 9.27. -/
theorem proposition9_27_positive
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hmean : -(99 : ℝ) / 100 ≤ mean f.toReal) :
    ∃ J : Finset (Fin n),
      (99 : ℝ) / 100 ≤ mean (bribeFunction f J 1).toReal ∧
      (J.card : ℝ) ≤ 10000 * (n : ℝ) / Real.log (n : ℝ) := by
  let J := briberySets f (by omega) n
  refine ⟨J, mean_briberySets_final_ge_target f hf hn hmean, ?_⟩
  have hinv := mean_briberySets_ge_initial_add_card_mul f hf hn hmean n
  have hupper := (mean_toReal_mem_Icc (bribeFunction f J 1)).2
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hnreal : (0 : ℝ) < n := by positivity
  change (J.card : ℝ) ≤ _
  unfold briberyIncrement at hinv
  have hprod : (J.card : ℝ) * (199 * Real.log (n : ℝ) /
      (1000000 * (n : ℝ))) ≤ (199 : ℝ) / 100 := by
    nlinarith
  apply (le_div_iff₀ hlog).2
  have hdenpos : (0 : ℝ) < 1000000 * (n : ℝ) := mul_pos (by norm_num) hnreal
  have hscaled := mul_le_mul_of_nonneg_right hprod hdenpos.le
  have hleft : ((J.card : ℝ) * (199 * Real.log (n : ℝ) /
      (1000000 * (n : ℝ)))) * (1000000 * (n : ℝ)) =
      (J.card : ℝ) * 199 * Real.log (n : ℝ) := by
    field_simp [ne_of_gt hnreal]
  have hright : ((199 : ℝ) / 100) * (1000000 * (n : ℝ)) =
      199 * (10000 * (n : ℝ)) := by ring
  rw [hleft, hright] at hscaled
  nlinarith

/-! ## The symmetric bribery direction -/

/-- Negate both the input signs and the output sign. -/
def dualBooleanFunction (f : BooleanFunction n) : BooleanFunction n :=
  fun x ↦ -f (fun i ↦ -x i)

def briberyNegateSignCubeEquiv (n : ℕ) : SignCube n ≃ SignCube n where
  toFun x i := -x i
  invFun x i := -x i
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem monotone_dualBooleanFunction
    (f : BooleanFunction n) (hf : Monotone f) :
    Monotone (dualBooleanFunction f) := by
  intro x y hxy
  unfold dualBooleanFunction
  have hnegInput : (fun i ↦ -y i) ≤ fun i ↦ -x i := by
    intro i
    rcases Int.units_eq_one_or (x i) with hx | hx
    · rcases Int.units_eq_one_or (y i) with hy | hy
      · simp [hx, hy]
      · have hi := hxy i
        rw [hx, hy] at hi
        exact False.elim ((by decide : ¬((1 : Sign) ≤ -1)) hi)
    · rcases Int.units_eq_one_or (y i) with hy | hy
      · change -y i ≤ -x i
        rw [hx, hy]
        exact neg_one_le_sign 1
      · simp [hx, hy]
  have hvalues := hf hnegInput
  rcases Int.units_eq_one_or (f (fun i ↦ -x i)) with hx | hx
  · rcases Int.units_eq_one_or (f (fun i ↦ -y i)) with hy | hy
    · simp [hx, hy]
    · rw [hx, hy]
      exact neg_one_le_sign 1
  · rcases Int.units_eq_one_or (f (fun i ↦ -y i)) with hy | hy
    · rw [hx, hy] at hvalues
      exact False.elim ((by decide : ¬((1 : Sign) ≤ -1)) hvalues)
    · simp [hx, hy]

theorem mean_dualBooleanFunction (f : BooleanFunction n) :
    mean (dualBooleanFunction f).toReal = -mean f.toReal := by
  unfold mean BooleanFunction.toReal dualBooleanFunction
  rw [show (fun x : SignCube n ↦ signValue (-f fun i ↦ -x i)) =
      fun x ↦ -signValue (f fun i ↦ -x i) by
    funext x
    simp]
  rw [Finset.expect_neg_distrib]
  congr 1
  apply Fintype.expect_equiv (briberyNegateSignCubeEquiv n)
  intro x
  rfl

theorem mean_bribeFunction_dual_one (f : BooleanFunction n)
    (J : Finset (Fin n)) :
    mean (bribeFunction (dualBooleanFunction f) J 1).toReal =
      -mean (bribeFunction f J (-1)).toReal := by
  unfold mean BooleanFunction.toReal bribeFunction dualBooleanFunction
  rw [show (fun x : SignCube n ↦
      signValue (-f (fun i ↦ -bribeInput J 1 x i))) =
      fun x ↦ -signValue (f (bribeInput J (-1) (fun i ↦ -x i))) by
    funext x
    have hinput : (fun i ↦ -bribeInput J 1 x i) =
        bribeInput J (-1) (fun i ↦ -x i) := by
      funext i
      by_cases hi : i ∈ J <;> simp [bribeInput, hi]
    rw [hinput]
    simp]
  rw [Finset.expect_neg_distrib]
  congr 1
  apply Fintype.expect_equiv (briberyNegateSignCubeEquiv n)
  intro x
  rfl

/-- Explicit-size negative half of Proposition 9.27. -/
theorem proposition9_27_negative
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hmean : mean f.toReal ≤ (99 : ℝ) / 100) :
    ∃ J : Finset (Fin n),
      mean (bribeFunction f J (-1)).toReal ≤ -(99 : ℝ) / 100 ∧
      (J.card : ℝ) ≤ 10000 * (n : ℝ) / Real.log (n : ℝ) := by
  let g := dualBooleanFunction f
  have hg : Monotone g := monotone_dualBooleanFunction f hf
  have hgmean : -(99 : ℝ) / 100 ≤ mean g.toReal := by
    rw [mean_dualBooleanFunction]
    linarith
  obtain ⟨J, hJmean, hJcard⟩ := proposition9_27_positive g hg hn hgmean
  refine ⟨J, ?_, hJcard⟩
  rw [mean_bribeFunction_dual_one] at hJmean
  linarith

/-- Proposition 9.27, both symmetric directions, with explicit constant `10000`. -/
theorem proposition9_27
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n) :
    (-(99 : ℝ) / 100 ≤ mean f.toReal →
      ∃ J : Finset (Fin n),
        (99 : ℝ) / 100 ≤ mean (bribeFunction f J 1).toReal ∧
        (J.card : ℝ) ≤ 10000 * (n : ℝ) / Real.log (n : ℝ)) ∧
    (mean f.toReal ≤ (99 : ℝ) / 100 →
      ∃ J : Finset (Fin n),
        mean (bribeFunction f J (-1)).toReal ≤ -(99 : ℝ) / 100 ∧
        (J.card : ℝ) ≤ 10000 * (n : ℝ) / Real.log (n : ℝ)) := by
  exact ⟨proposition9_27_positive f hf hn, proposition9_27_negative f hf hn⟩

/-! ## Exercise 9.25: coalitional influence -/

/-- With the coordinates outside `J` fixed as in `x`, the coalition can attain output `b`.  The
event ignores the sampled values on `J`, so uniform sampling on the full cube is the normalized
duplicate of the book's sampling on the complement of `J`. -/
def CoalitionCanAttain (f : BooleanFunction n) (J : Finset (Fin n))
    (b : Sign) (x : SignCube n) : Prop :=
  ∃ y : SignCube n, (∀ i, i ∉ J → y i = x i) ∧ f y = b

noncomputable instance coalitionCanAttainDecidable (f : BooleanFunction n)
    (J : Finset (Fin n)) (b : Sign) (x : SignCube n) :
    Decidable (CoalitionCanAttain f J b x) := Classical.propDecidable _

/-- Probability that coalition `J` can force output `b`. -/
noncomputable def coalitionSuccessProbability
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) : ℝ :=
  uniformProbability (CoalitionCanAttain f J b)

/-- Exercise 9.25's influence toward `b`. -/
noncomputable def coalitionalInfluenceToward
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) : ℝ :=
  coalitionSuccessProbability f J b - uniformProbability (fun x ↦ f x = b)

/-- Exercise 9.25's total coalitional influence: probability that the restricted function on
the coalition is nonconstant. -/
noncomputable def coalitionalInfluence
    (f : BooleanFunction n) (J : Finset (Fin n)) : ℝ :=
  uniformProbability fun x ↦
    CoalitionCanAttain f J 1 x ∧ CoalitionCanAttain f J (-1) x

theorem coalitionCanAttain_current (f : BooleanFunction n)
    (J : Finset (Fin n)) (x : SignCube n) :
    CoalitionCanAttain f J (f x) x := by
  exact ⟨x, fun _ _ ↦ rfl, rfl⟩

theorem uniformProbability_mono
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P Q : Ω → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q x) :
    uniformProbability P ≤ uniformProbability Q := by
  unfold uniformProbability
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  gcongr
  by_cases hP : P i
  · rw [if_pos hP, if_pos (hPQ i hP)]
  · rw [if_neg hP]
    split <;> norm_num

theorem coalitionalInfluenceToward_nonneg
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) :
    0 ≤ coalitionalInfluenceToward f J b := by
  unfold coalitionalInfluenceToward coalitionSuccessProbability
  have hmono := uniformProbability_mono
    (fun x ↦ f x = b) (CoalitionCanAttain f J b)
    (fun x hx ↦ hx ▸ coalitionCanAttain_current f J x)
  linarith

theorem coalitionalInfluence_mem_Icc
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    coalitionalInfluence f J ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coalitionalInfluence uniformProbability
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (SignCube n) := by positivity
  constructor
  · positivity
  · apply (div_le_iff₀ hcard).2
    calc
      (∑ x : SignCube n,
          if CoalitionCanAttain f J 1 x ∧ CoalitionCanAttain f J (-1) x
          then (1 : ℝ) else 0) ≤ ∑ _x : SignCube n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs <;> norm_num
      _ = (1 : ℝ) * Fintype.card (SignCube n) := by simp

/-- Exercise 9.25(2): total influence is the sum of the two directed influences. -/
theorem coalitionalInfluence_eq_toward_add_toward
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    coalitionalInfluence f J =
      coalitionalInfluenceToward f J 1 +
        coalitionalInfluenceToward f J (-1) := by
  have hsuccess : coalitionSuccessProbability f J 1 +
      coalitionSuccessProbability f J (-1) = 1 + coalitionalInfluence f J := by
    unfold coalitionSuccessProbability coalitionalInfluence uniformProbability
    rw [← Finset.expect_add_distrib]
    calc
      Finset.univ.expect (fun x : SignCube n ↦
          (if CoalitionCanAttain f J 1 x then (1 : ℝ) else 0) +
            (if CoalitionCanAttain f J (-1) x then (1 : ℝ) else 0)) =
          Finset.univ.expect (fun x : SignCube n ↦
            1 + if CoalitionCanAttain f J 1 x ∧
              CoalitionCanAttain f J (-1) x then (1 : ℝ) else 0) := by
        apply Finset.expect_congr rfl
        intro x _
        by_cases hp : CoalitionCanAttain f J 1 x <;>
          by_cases hm : CoalitionCanAttain f J (-1) x
        · simp [hp, hm]
        · simp [hp, hm]
        · simp [hp, hm]
        · have hcurrent := coalitionCanAttain_current f J x
          rcases Int.units_eq_one_or (f x) with hx | hx
          · exact (hp (hx ▸ hcurrent)).elim
          · exact (hm (hx ▸ hcurrent)).elim
      _ = 1 + Finset.univ.expect (fun x : SignCube n ↦
          if CoalitionCanAttain f J 1 x ∧ CoalitionCanAttain f J (-1) x
          then (1 : ℝ) else 0) := by
        rw [show (fun x : SignCube n ↦ 1 +
            if CoalitionCanAttain f J 1 x ∧ CoalitionCanAttain f J (-1) x
            then (1 : ℝ) else 0) =
            (fun _ ↦ (1 : ℝ)) + (fun x ↦
              if CoalitionCanAttain f J 1 x ∧ CoalitionCanAttain f J (-1) x
              then (1 : ℝ) else 0) by rfl]
        change Finset.univ.expect (fun x : SignCube n ↦
          (1 : ℝ) + if CoalitionCanAttain f J 1 x ∧
            CoalitionCanAttain f J (-1) x then 1 else 0) = _
        rw [Finset.expect_add_distrib,
          show (𝔼 _x : SignCube n, (1 : ℝ)) = 1 by exact Fintype.expect_const 1]
  have houtputs := uniformProbability_one_add_neg_one_eq_one f
  unfold coalitionalInfluenceToward
  linarith

/-- For monotone functions, the ability to force `+1` is detected by bribing all coalition
coordinates to `+1`. -/
theorem coalitionCanAttain_one_iff_bribe_one
    (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (x : SignCube n) :
    CoalitionCanAttain f J 1 x ↔ bribeFunction f J 1 x = 1 := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    have hle : y ≤ bribeInput J 1 x := by
      intro i
      by_cases hi : i ∈ J
      · simp [bribeInput, hi, sign_le_one]
      · rw [bribeInput, if_neg hi, ← hy i hi]
    have := hf hle
    rw [hfy] at this
    exact le_antisymm (sign_le_one _) this
  · intro hx
    refine ⟨bribeInput J 1 x, ?_, hx⟩
    intro i hi
    simp [bribeInput, hi]

theorem coalitionCanAttain_neg_one_iff_bribe_neg_one
    (f : BooleanFunction n) (hf : Monotone f)
    (J : Finset (Fin n)) (x : SignCube n) :
    CoalitionCanAttain f J (-1) x ↔ bribeFunction f J (-1) x = -1 := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    have hle : bribeInput J (-1) x ≤ y := by
      intro i
      by_cases hi : i ∈ J
      · simp [bribeInput, hi, neg_one_le_sign]
      · rw [bribeInput, if_neg hi, hy i hi]
    have := hf hle
    rw [hfy] at this
    exact le_antisymm this (neg_one_le_sign _)
  · intro hx
    refine ⟨bribeInput J (-1) x, ?_, hx⟩
    intro i hi
    simp [bribeInput, hi]

/-- Exercise 9.25(3), `+1` direction: directed coalitional influence is exactly the increase in
positive bias, equivalently half the mean increase. -/
theorem coalitionalInfluenceToward_one_eq_mean_change
    (f : BooleanFunction n) (hf : Monotone f) (J : Finset (Fin n)) :
    coalitionalInfluenceToward f J 1 =
      (mean (bribeFunction f J 1).toReal - mean f.toReal) / 2 := by
  unfold coalitionalInfluenceToward coalitionSuccessProbability
  have hsuccess : uniformProbability (CoalitionCanAttain f J 1) =
      uniformProbability (fun x ↦ bribeFunction f J 1 x = 1) := by
    unfold uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    by_cases h : CoalitionCanAttain f J 1 x
    · rw [if_pos h, if_pos ((coalitionCanAttain_one_iff_bribe_one f hf J x).mp h)]
    · rw [if_neg h, if_neg (fun hb ↦ h
        ((coalitionCanAttain_one_iff_bribe_one f hf J x).mpr hb))]
  rw [hsuccess]
  have hbribe := mean_eq_probability_one_sub_probability_neg_one
    (bribeFunction f J 1)
  have hbribeTotal := uniformProbability_one_add_neg_one_eq_one
    (bribeFunction f J 1)
  have hfmean := mean_eq_probability_one_sub_probability_neg_one f
  have hftotal := uniformProbability_one_add_neg_one_eq_one f
  linarith

theorem coalitionalInfluenceToward_neg_one_eq_mean_change
    (f : BooleanFunction n) (hf : Monotone f) (J : Finset (Fin n)) :
    coalitionalInfluenceToward f J (-1) =
      (mean f.toReal - mean (bribeFunction f J (-1)).toReal) / 2 := by
  unfold coalitionalInfluenceToward coalitionSuccessProbability
  have hsuccess : uniformProbability (CoalitionCanAttain f J (-1)) =
      uniformProbability (fun x ↦ bribeFunction f J (-1) x = -1) := by
    unfold uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    by_cases h : CoalitionCanAttain f J (-1) x
    · rw [if_pos h,
        if_pos ((coalitionCanAttain_neg_one_iff_bribe_neg_one f hf J x).mp h)]
    · rw [if_neg h, if_neg (fun hb ↦ h
        ((coalitionCanAttain_neg_one_iff_bribe_neg_one f hf J x).mpr hb))]
  rw [hsuccess]
  have hbribe := mean_eq_probability_one_sub_probability_neg_one
    (bribeFunction f J (-1))
  have hbribeTotal := uniformProbability_one_add_neg_one_eq_one
    (bribeFunction f J (-1))
  have hfmean := mean_eq_probability_one_sub_probability_neg_one f
  have hftotal := uniformProbability_one_add_neg_one_eq_one f
  linarith

/-! ### Singleton coalitions and parity -/

theorem coalitionCanAttain_singleton_iff
    (f : BooleanFunction n) (i : Fin n) (b : Sign) (x : SignCube n) :
    CoalitionCanAttain f {i} b x ↔
      f (setCoordinate x i 1) = b ∨ f (setCoordinate x i (-1)) = b := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    have hyrepr : y = setCoordinate x i (y i) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · rw [setCoordinate_apply_of_ne x hji]
        exact hy j (by simp [hji])
    rcases Int.units_eq_one_or (y i) with hi | hi
    · left
      rw [← hi, ← hyrepr]
      exact hfy
    · right
      rw [← hi, ← hyrepr]
      exact hfy
  · rintro (hplus | hminus)
    · refine ⟨setCoordinate x i 1, ?_, hplus⟩
      intro j hj
      have hji : j ≠ i := by simpa using hj
      rw [setCoordinate_apply_of_ne x hji]
    · refine ⟨setCoordinate x i (-1), ?_, hminus⟩
      intro j hj
      have hji : j ≠ i := by simpa using hj
      rw [setCoordinate_apply_of_ne x hji]

theorem coalitionCanAttain_singleton_both_iff_isPivotal
    (f : BooleanFunction n) (i : Fin n) (x : SignCube n) :
    (CoalitionCanAttain f {i} 1 x ∧ CoalitionCanAttain f {i} (-1) x) ↔
      IsPivotal f i x := by
  rw [coalitionCanAttain_singleton_iff, coalitionCanAttain_singleton_iff,
    isPivotal_iff_setCoordinate_ne]
  rcases Int.units_eq_one_or (f (setCoordinate x i 1)) with hp | hp <;>
    rcases Int.units_eq_one_or (f (setCoordinate x i (-1))) with hm | hm <;>
      simp [hp, hm]

/-- Exercise 9.25(1), first equality. -/
theorem coalitionalInfluence_singleton
    (f : BooleanFunction n) (i : Fin n) :
    coalitionalInfluence f {i} = booleanInfluence f i := by
  classical
  unfold coalitionalInfluence booleanInfluence uniformProbability
  apply Finset.expect_congr rfl
  intro x _
  by_cases h : CoalitionCanAttain f {i} 1 x ∧ CoalitionCanAttain f {i} (-1) x
  · rw [if_pos h,
      if_pos ((coalitionCanAttain_singleton_both_iff_isPivotal f i x).mp h)]
  · rw [if_neg h, if_neg (fun hp ↦ h
      ((coalitionCanAttain_singleton_both_iff_isPivotal f i x).mpr hp))]

theorem coalitionalInfluenceToward_singleton
    (f : BooleanFunction n) (i : Fin n) (b : Sign) :
    coalitionalInfluenceToward f {i} b = booleanInfluence f i / 2 := by
  classical
  unfold coalitionalInfluenceToward coalitionSuccessProbability
  have hsuccess : uniformProbability (CoalitionCanAttain f {i} b) =
      uniformProbability (fun x ↦
        f (setCoordinate x i 1) = b ∨ f (setCoordinate x i (-1)) = b) := by
    unfold uniformProbability
    apply Finset.expect_congr rfl
    intro x _
    rw [if_congr (coalitionCanAttain_singleton_iff f i b x) rfl rfl]
  rw [hsuccess]
  let indicator : SignCube n → ℝ := fun x ↦ if f x = b then 1 else 0
  have hbaseline : uniformProbability (fun x ↦ f x = b) =
      𝔼 x : SignCube n,
        (indicator (setCoordinate x i 1) +
          indicator (setCoordinate x i (-1))) / 2 := by
    change mean indicator = _
    rw [← mean_coordinateExpectation indicator i]
    unfold mean
    apply Finset.expect_congr rfl
    intro x _
    rw [coordinateExpectation_apply]
  have hpoint (x : SignCube n) :
      (if f (setCoordinate x i 1) = b ∨ f (setCoordinate x i (-1)) = b
        then (1 : ℝ) else 0) =
      (indicator (setCoordinate x i 1) + indicator (setCoordinate x i (-1)) +
        (if IsPivotal f i x then (1 : ℝ) else 0)) / 2 := by
    rw [isPivotal_iff_setCoordinate_ne]
    rcases Int.units_eq_one_or (f (setCoordinate x i 1)) with hp | hp <;>
      rcases Int.units_eq_one_or (f (setCoordinate x i (-1))) with hm | hm <;>
        rcases Int.units_eq_one_or b with hb | hb <;>
          norm_num [indicator, hp, hm, hb]
  rw [hbaseline]
  unfold booleanInfluence uniformProbability
  rw [show (fun x ↦ if f (setCoordinate x i 1) = b ∨
      f (setCoordinate x i (-1)) = b then (1 : ℝ) else 0) =
      fun x ↦ (indicator (setCoordinate x i 1) +
        indicator (setCoordinate x i (-1)) +
          (if IsPivotal f i x then (1 : ℝ) else 0)) / 2 by
    funext x
    exact hpoint x]
  rw [show (fun x ↦ (indicator (setCoordinate x i 1) +
      indicator (setCoordinate x i (-1)) +
        (if IsPivotal f i x then (1 : ℝ) else 0)) / 2) =
      fun x ↦ (indicator (setCoordinate x i 1) +
        indicator (setCoordinate x i (-1))) / 2 +
          (if IsPivotal f i x then (1 : ℝ) else 0) / 2 by
    funext x
    ring,
    Finset.expect_add_distrib]
  rw [show (fun x ↦ (if IsPivotal f i x then (1 : ℝ) else 0) / 2) =
      fun x ↦ (1 / 2 : ℝ) * (if IsPivotal f i x then 1 else 0) by
    funext x
    ring,
    ← Finset.mul_expect]
  ring

/-- Exercise 9.25(1), all four quantities. -/
theorem exercise9_25_singleton_equalities
    (f : BooleanFunction n) (i : Fin n) :
    booleanInfluence f i = coalitionalInfluence f {i} ∧
      coalitionalInfluence f {i} = 2 * coalitionalInfluenceToward f {i} 1 ∧
      coalitionalInfluence f {i} = 2 * coalitionalInfluenceToward f {i} (-1) := by
  rw [coalitionalInfluence_singleton,
    coalitionalInfluenceToward_singleton,
    coalitionalInfluenceToward_singleton]
  constructor
  · rfl
  · constructor <;> ring

/-- Exercise 9.25(4): every nonempty coalition has full influence on parity. -/
theorem coalitionalInfluence_parity_univ
    (J : Finset (Fin n)) (hJ : J.Nonempty) :
    coalitionalInfluence (parityFunction (Finset.univ : Finset (Fin n))) J = 1 := by
  obtain ⟨i, hi⟩ := hJ
  unfold coalitionalInfluence uniformProbability
  rw [show (fun x ↦ if
      CoalitionCanAttain (parityFunction (Finset.univ : Finset (Fin n))) J 1 x ∧
        CoalitionCanAttain (parityFunction (Finset.univ : Finset (Fin n))) J (-1) x
      then (1 : ℝ) else 0) = fun _ ↦ (1 : ℝ) by
    funext x
    have hflipAgree : ∀ j, j ∉ J → flipCoordinate x i j = x j := by
      intro j hj
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [flipCoordinate, setCoordinate_apply_of_ne x hji]
    have hflip := parityFunction_univ_flipCoordinate x i
    rcases Int.units_eq_one_or
        (parityFunction (Finset.univ : Finset (Fin n)) x) with hx | hx
    · have hplus : CoalitionCanAttain
          (parityFunction (Finset.univ : Finset (Fin n))) J 1 x :=
        ⟨x, fun _ _ ↦ rfl, hx⟩
      have hminus : CoalitionCanAttain
          (parityFunction (Finset.univ : Finset (Fin n))) J (-1) x := by
        refine ⟨flipCoordinate x i, hflipAgree, ?_⟩
        rw [hflip, hx]
      simp [hplus, hminus]
    · have hminus : CoalitionCanAttain
          (parityFunction (Finset.univ : Finset (Fin n))) J (-1) x :=
        ⟨x, fun _ _ ↦ rfl, hx⟩
      have hplus : CoalitionCanAttain
          (parityFunction (Finset.univ : Finset (Fin n))) J 1 x := by
        refine ⟨flipCoordinate x i, hflipAgree, ?_⟩
        rw [hflip, hx]
        norm_num
      simp [hplus, hminus]]
  exact Fintype.expect_const 1

/-! ### Fixed-constant coalition consequence -/

theorem mean_toReal_mono
    (f g : BooleanFunction n) (hfg : ∀ x, f x ≤ g x) :
    mean f.toReal ≤ mean g.toReal := by
  unfold mean
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  gcongr
  have h := hfg i
  exact monotone_signValue h

theorem mean_bribeFunction_mono_set_one
    (f : BooleanFunction n) (hf : Monotone f)
    {J K : Finset (Fin n)} (hJK : J ⊆ K) :
    mean (bribeFunction f J 1).toReal ≤ mean (bribeFunction f K 1).toReal := by
  apply mean_toReal_mono
  intro x
  apply hf
  intro i
  by_cases hiJ : i ∈ J
  · have hiK := hJK hiJ
    simp [bribeInput, hiJ, hiK]
  · by_cases hiK : i ∈ K
    · simp [bribeInput, hiJ, hiK, sign_le_one]
    · simp [bribeInput, hiJ, hiK]

theorem mean_bribeFunction_mono_set_neg_one
    (f : BooleanFunction n) (hf : Monotone f)
    {J K : Finset (Fin n)} (hJK : J ⊆ K) :
    mean (bribeFunction f K (-1)).toReal ≤ mean (bribeFunction f J (-1)).toReal := by
  apply mean_toReal_mono
  intro x
  apply hf
  intro i
  by_cases hiJ : i ∈ J
  · have hiK := hJK hiJ
    simp [bribeInput, hiJ, hiK]
  · by_cases hiK : i ∈ K
    · simp [bribeInput, hiJ, hiK, neg_one_le_sign]
    · simp [bribeInput, hiJ, hiK]

/-- The fixed `.99` instance of Exercise 9.27(b): taking the union of the positive and negative
bribery sets gives coalitional influence at least `.99`. -/
theorem proposition9_27_fixed_coalition
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hlower : -(99 : ℝ) / 100 ≤ mean f.toReal)
    (hupper : mean f.toReal ≤ (99 : ℝ) / 100) :
    ∃ J : Finset (Fin n),
      (99 : ℝ) / 100 ≤ coalitionalInfluence f J ∧
      (J.card : ℝ) ≤ 20000 * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨Jplus, hplus, hplusCard⟩ := proposition9_27_positive f hf hn hlower
  obtain ⟨Jminus, hminus, hminusCard⟩ := proposition9_27_negative f hf hn hupper
  let J := Jplus ∪ Jminus
  have hplusJ : mean (bribeFunction f Jplus 1).toReal ≤
      mean (bribeFunction f J 1).toReal :=
    mean_bribeFunction_mono_set_one f hf Finset.subset_union_left
  have hminusJ : mean (bribeFunction f J (-1)).toReal ≤
      mean (bribeFunction f Jminus (-1)).toReal :=
    mean_bribeFunction_mono_set_neg_one f hf Finset.subset_union_right
  have hinfluence : coalitionalInfluence f J =
      (mean (bribeFunction f J 1).toReal -
        mean (bribeFunction f J (-1)).toReal) / 2 := by
    rw [coalitionalInfluence_eq_toward_add_toward,
      coalitionalInfluenceToward_one_eq_mean_change f hf,
      coalitionalInfluenceToward_neg_one_eq_mean_change f hf]
    ring
  refine ⟨J, ?_, ?_⟩
  · rw [hinfluence]
    nlinarith
  · have hcard := Finset.card_union_le Jplus Jminus
    have hcast : ((Jplus ∪ Jminus).card : ℝ) ≤ Jplus.card + Jminus.card := by
      exact_mod_cast hcard
    change ((Jplus ∪ Jminus).card : ℝ) ≤ _
    calc
      ((Jplus ∪ Jminus).card : ℝ) ≤ (Jplus.card : ℝ) + Jminus.card := hcast
      _ ≤ 10000 * (n : ℝ) / Real.log (n : ℝ) +
          10000 * (n : ℝ) / Real.log (n : ℝ) :=
        add_le_add hplusCard hminusCard
      _ = 2 * (10000 * (n : ℝ) / Real.log (n : ℝ)) := by ring
      _ = 20000 * (n : ℝ) / Real.log (n : ℝ) := by ring

/-! ## Exercise 9.27: general `δ, ε` parameters -/

/-- Positive-output bias. -/
noncomputable def positiveBias (f : BooleanFunction n) : ℝ :=
  uniformProbability fun x ↦ f x = 1

theorem positiveBias_eq_mean (f : BooleanFunction n) :
    positiveBias f = (1 + mean f.toReal) / 2 := by
  have hmean := mean_eq_probability_one_sub_probability_neg_one f
  have htotal := uniformProbability_one_add_neg_one_eq_one f
  unfold positiveBias
  linarith

theorem positiveBias_mem_Icc (f : BooleanFunction n) :
    positiveBias f ∈ Set.Icc (0 : ℝ) 1 := by
  rw [positiveBias_eq_mean]
  have hmean := mean_toReal_mem_Icc f
  constructor <;> linarith [hmean.1, hmean.2]

theorem variance_eq_four_mul_positiveBias
    (f : BooleanFunction n) :
    variance f.toReal = 4 * positiveBias f * (1 - positiveBias f) := by
  rw [(variance_eq_four_mul_probabilities f).2.1]
  have htotal := uniformProbability_one_add_neg_one_eq_one f
  unfold positiveBias
  congr 1
  linarith

/-- Dimension-dependent KKL rate. -/
noncomputable def briberyRate (n : ℕ) : ℝ :=
  Real.log (n : ℝ) / (100 * (n : ℝ))

theorem briberyRate_pos (hn : 2 ≤ n) : 0 < briberyRate n := by
  unfold briberyRate
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  positivity

theorem briberyRate_le_one_half (hn : 2 ≤ n) : briberyRate n ≤ 1 / 2 := by
  have hnreal : (0 : ℝ) < n := by positivity
  have hlog := Real.log_le_sub_one_of_pos hnreal
  unfold briberyRate
  apply (div_le_iff₀ (mul_pos (by norm_num) hnreal)).2
  nlinarith

/-- General KKL step in positive-bias form. -/
theorem maximumInfluenceCoordinate_positiveBias_step
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hp : 0 < positiveBias f) (hq : positiveBias f < 1) :
    let i := maximumInfluenceCoordinate f (by omega)
    positiveBias f + 2 * positiveBias f * (1 - positiveBias f) * briberyRate n ≤
      positiveBias (fun x ↦ f (setCoordinate x i 1)) := by
  let i := maximumInfluenceCoordinate f (by omega)
  have hvar : 0 < variance f.toReal := by
    rw [variance_eq_four_mul_positiveBias]
    positivity
  have hkkl := kkl f
  have hiMax := booleanInfluence_maximumInfluenceCoordinate f (by omega)
  have hmean := mean_fixCoordinate_one f.toReal i
  have hmonoCoeff := influence_eq_fourierCoeff_singleton_of_monotone f hf i
  have hstepMean : mean (fun x ↦ f.toReal (setCoordinate x i 1)) =
      mean f.toReal + booleanInfluence f i := by
    rw [hmean, ← hmonoCoeff, ← booleanInfluence_eq_influence_toReal]
  have hstepBias : positiveBias (fun x ↦ f (setCoordinate x i 1)) =
      positiveBias f + booleanInfluence f i / 2 := by
    rw [positiveBias_eq_mean, positiveBias_eq_mean]
    change (1 + mean (fun x ↦ f.toReal (setCoordinate x i 1))) / 2 = _
    rw [hstepMean]
    ring
  dsimp only
  rw [hstepBias, hiMax]
  rw [variance_eq_four_mul_positiveBias] at hkkl
  have hkkl' : 4 * positiveBias f * (1 - positiveBias f) * briberyRate n ≤
      maximumInfluence f := by
    calc
      4 * positiveBias f * (1 - positiveBias f) * briberyRate n =
          4 * positiveBias f * (1 - positiveBias f) * Real.log (n : ℝ) /
            (100 * (n : ℝ)) := by
        unfold briberyRate
        ring
      _ ≤ maximumInfluence f := hkkl
  nlinarith

/-- Greedy bribery sets for an arbitrary target mean. -/
noncomputable def briberySetsTo
    (f : BooleanFunction n) (hn : 0 < n) (target : ℝ) : ℕ → Finset (Fin n)
  | 0 => ∅
  | t + 1 =>
      let J := briberySetsTo f hn target t
      if mean (bribeFunction f J 1).toReal < target then
        insert (maximumInfluenceCoordinate (bribeFunction f J 1) hn) J
      else J

theorem briberySetsTo_succ
    (f : BooleanFunction n) (hn : 0 < n) (target : ℝ) (t : ℕ) :
    briberySetsTo f hn target (t + 1) =
      if mean (bribeFunction f (briberySetsTo f hn target t) 1).toReal < target then
        insert (maximumInfluenceCoordinate
          (bribeFunction f (briberySetsTo f hn target t) 1) hn)
          (briberySetsTo f hn target t)
      else briberySetsTo f hn target t := rfl

theorem card_briberySetsTo_le
    (f : BooleanFunction n) (hn : 0 < n) (target : ℝ) (t : ℕ) :
    (briberySetsTo f hn target t).card ≤ t := by
  induction t with
  | zero => simp [briberySetsTo]
  | succ t ih =>
      rw [briberySetsTo_succ]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
      · exact ih.trans (Nat.le_succ t)

theorem briberySetsTo_stable
    (f : BooleanFunction n) (hn : 0 < n) (target : ℝ) {t : ℕ}
    (htarget : target ≤ mean (bribeFunction f (briberySetsTo f hn target t) 1).toReal) :
    ∀ s, briberySetsTo f hn target (t + s) = briberySetsTo f hn target t := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ, briberySetsTo_succ, ih,
        if_neg (not_lt.mpr htarget)]

theorem maximumInfluenceCoordinate_fresh_of_bias
    (f : BooleanFunction n) (J : Finset (Fin n)) (hn : 2 ≤ n)
    (hp : 0 < positiveBias (bribeFunction f J 1))
    (hq : positiveBias (bribeFunction f J 1) < 1) :
    maximumInfluenceCoordinate (bribeFunction f J 1) (by omega) ∉ J := by
  let g := bribeFunction f J 1
  let i := maximumInfluenceCoordinate g (by omega)
  have hvar : 0 < variance g.toReal := by
    rw [variance_eq_four_mul_positiveBias]
    positivity
  have hkkl := kkl g
  have hiMax := booleanInfluence_maximumInfluenceCoordinate g (by omega)
  have hmaxPos : 0 < maximumInfluence g := by
    have hrate := briberyRate_pos (n := n) hn
    have hkkl' : variance g.toReal * briberyRate n ≤ maximumInfluence g := by
      calc
        variance g.toReal * briberyRate n =
            variance g.toReal * Real.log (n : ℝ) / (100 * (n : ℝ)) := by
          unfold briberyRate
          ring
        _ ≤ maximumInfluence g := hkkl
    exact lt_of_lt_of_le (mul_pos hvar hrate) hkkl'
  intro hiJ
  have hzero := booleanInfluence_bribeFunction_eq_zero_of_mem f J 1 hiJ
  change booleanInfluence g i = 0 at hzero
  have : maximumInfluence g = 0 := hiMax.symm.trans hzero
  linarith

theorem card_briberySetsTo_eq_of_mean_lt
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (target : ℝ) (htarget : target < 1)
    (hp0 : 0 < positiveBias f) {t : ℕ} (ht : t ≤ n)
    (hbelow : mean (bribeFunction f (briberySetsTo f (by omega) target t) 1).toReal <
      target) :
    (briberySetsTo f (by omega) target t).card = t := by
  let hnpos : 0 < n := by omega
  induction t with
  | zero => simp [briberySetsTo]
  | succ t ih =>
      have hprev : mean (bribeFunction f (briberySetsTo f hnpos target t) 1).toReal <
          target := by
        by_contra hnot
        rw [briberySetsTo_succ, if_neg hnot] at hbelow
        exact hnot hbelow
      have hprevCard := ih (Nat.le_of_succ_le ht) hprev
      have hpPrev : 0 < positiveBias
          (bribeFunction f (briberySetsTo f hnpos target t) 1) := by
        have hmeanMono := mean_bribeFunction_mono_set_one f hf
          (show (∅ : Finset (Fin n)) ⊆ briberySetsTo f hnpos target t by simp)
        rw [bribeFunction_empty] at hmeanMono
        rw [positiveBias_eq_mean] at hp0
        rw [positiveBias_eq_mean]
        nlinarith
      have hqPrev : positiveBias
          (bribeFunction f (briberySetsTo f hnpos target t) 1) < 1 := by
        rw [positiveBias_eq_mean]
        linarith
      have hfresh := maximumInfluenceCoordinate_fresh_of_bias
        f (briberySetsTo f hnpos target t) hn hpPrev hqPrev
      rw [briberySetsTo_succ, if_pos hprev,
        show (insert (maximumInfluenceCoordinate
          (bribeFunction f (briberySetsTo f hnpos target t) 1) hnpos)
            (briberySetsTo f hnpos target t)).card =
          (briberySetsTo f hnpos target t).card + 1 by simp [hfresh], hprevCard]

/-- Cross-multiplied one-step odds growth. -/
theorem positiveBias_odds_step
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (hp : 0 < positiveBias f) (hq : positiveBias f < 1) :
    let i := maximumInfluenceCoordinate f (by omega)
    let p' := positiveBias (fun x ↦ f (setCoordinate x i 1))
    (1 + 2 * briberyRate n) * positiveBias f * (1 - p') ≤
      p' * (1 - positiveBias f) := by
  let i := maximumInfluenceCoordinate f (by omega)
  let p := positiveBias f
  let p' := positiveBias (fun x ↦ f (setCoordinate x i 1))
  have hstep := maximumInfluenceCoordinate_positiveBias_step f hf hn hp hq
  have hpNonneg : 0 ≤ p := hp.le
  have hp'Nonneg : 0 ≤ p' := (positiveBias_mem_Icc _).1
  have hp'le : p' ≤ 1 := (positiveBias_mem_Icc _).2
  have hrNonneg : 0 ≤ briberyRate n := (briberyRate_pos (n := n) hn).le
  dsimp [i, p, p'] at hstep ⊢
  have hppge : positiveBias f ≤
      positiveBias (fun x ↦ f (setCoordinate x
        (maximumInfluenceCoordinate f (by omega)) 1)) := by
    have hterm : 0 ≤ 2 * positiveBias f * (1 - positiveBias f) * briberyRate n := by
      positivity
    linarith
  have hqle : 1 - positiveBias (fun x ↦ f (setCoordinate x
      (maximumInfluenceCoordinate f (by omega)) 1)) ≤ 1 - positiveBias f :=
    sub_le_sub_left hppge 1
  have hcoef : 0 ≤ 2 * briberyRate n * positiveBias f := by positivity
  have hmul := mul_le_mul_of_nonneg_left hqle hcoef
  nlinarith

theorem briberySetsTo_odds_invariant
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (target : ℝ) (htarget : target < 1)
    (hp0 : 0 < positiveBias f) (t : ℕ) :
    (1 + 2 * briberyRate n) ^ (briberySetsTo f (by omega) target t).card *
        positiveBias f *
        (1 - positiveBias (bribeFunction f (briberySetsTo f (by omega) target t) 1)) ≤
      positiveBias (bribeFunction f (briberySetsTo f (by omega) target t) 1) *
        (1 - positiveBias f) := by
  let hnpos : 0 < n := by omega
  let R := 1 + 2 * briberyRate n
  induction t with
  | zero =>
      simp [briberySetsTo]
  | succ t ih =>
      rw [briberySetsTo_succ]
      split_ifs with hbelow
      · let J := briberySetsTo f hnpos target t
        let g := bribeFunction f J 1
        let i := maximumInfluenceCoordinate g hnpos
        have hp : 0 < positiveBias g := by
          have hmeanMono := mean_bribeFunction_mono_set_one f hf
            (show (∅ : Finset (Fin n)) ⊆ J by simp)
          rw [bribeFunction_empty] at hmeanMono
          rw [positiveBias_eq_mean] at hp0 ⊢
          nlinarith
        have hq : positiveBias g < 1 := by
          rw [positiveBias_eq_mean]
          nlinarith [hbelow, htarget]
        have hfresh := maximumInfluenceCoordinate_fresh_of_bias f J hn hp hq
        have hcard : (insert i J).card = J.card + 1 := by simp [i, g, hfresh]
        rw [hcard, pow_succ]
        have hstep := positiveBias_odds_step g (monotone_bribeFunction f hf J 1) hn hp hq
        dsimp only at hstep
        have hnext : (fun x ↦ g (setCoordinate x i 1)) =
            bribeFunction f (insert i J) 1 := by
          rw [bribeFunction_insert]
        rw [hnext] at hstep
        have hRnonneg : 0 ≤ R := by
          dsimp [R]
          have := briberyRate_pos (n := n) hn
          positivity
        have hp0nonneg : 0 ≤ positiveBias f := hp0.le
        have hp'nonneg : 0 ≤ positiveBias (bribeFunction f (insert i J) 1) :=
          (positiveBias_mem_Icc _).1
        have hfirst := mul_le_mul_of_nonneg_left ih hp'nonneg
        have hscale : 0 ≤ R ^ J.card * positiveBias f :=
          mul_nonneg (pow_nonneg hRnonneg _) hp0nonneg
        have hsecond := mul_le_mul_of_nonneg_left hstep hscale
        have hcombined :
            (R ^ (J.card + 1) * positiveBias f *
                (1 - positiveBias (bribeFunction f (insert i J) 1))) *
                positiveBias g ≤
              (positiveBias (bribeFunction f (insert i J) 1) *
                (1 - positiveBias f)) * positiveBias g := by
          calc
            _ = (R ^ J.card * positiveBias f) *
                (R * positiveBias g *
                  (1 - positiveBias (bribeFunction f (insert i J) 1))) := by ring
            _ ≤ (R ^ J.card * positiveBias f) *
                (positiveBias (bribeFunction f (insert i J) 1) *
                  (1 - positiveBias g)) := hsecond
            _ ≤ _ := by
              calc
                _ = positiveBias (bribeFunction f (insert i J) 1) *
                    (R ^ J.card * positiveBias f * (1 - positiveBias g)) := by ring
                _ ≤ positiveBias (bribeFunction f (insert i J) 1) *
                    (positiveBias g * (1 - positiveBias f)) := hfirst
                _ = _ := by ring
        exact le_of_mul_le_mul_right hcombined hp
      · exact ih

theorem mean_bribeFunction_univ_one_of_positiveBias
    (f : BooleanFunction n) (hf : Monotone f) (hp : 0 < positiveBias f) :
    mean (bribeFunction f Finset.univ 1).toReal = 1 := by
  have hall : f (fun _ ↦ (1 : Sign)) = 1 := by
    rcases Int.units_eq_one_or (f (fun _ ↦ (1 : Sign))) with h | h
    · exact h
    · have hconst : f = fun _ ↦ (-1 : Sign) := by
        funext x
        have hx : f x ≤ f (fun _ ↦ (1 : Sign)) := by
          apply hf
          intro i
          exact sign_le_one (x i)
        rw [h] at hx
        exact le_antisymm hx (neg_one_le_sign (f x))
      rw [hconst] at hp
      simp [positiveBias, uniformProbability] at hp
  rw [show bribeFunction f Finset.univ 1 = fun _ ↦ (1 : Sign) by
    funext x
    change f (bribeInput Finset.univ 1 x) = 1
    rw [show bribeInput (Finset.univ : Finset (Fin n)) 1 x =
      (fun _ ↦ (1 : Sign)) by funext i; simp [bribeInput], hall]]
  simp [mean, BooleanFunction.toReal]

theorem mean_briberySetsTo_final_ge_target
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (target : ℝ) (htarget : target < 1) (hp0 : 0 < positiveBias f) :
    target ≤ mean (bribeFunction f (briberySetsTo f (by omega) target n) 1).toReal := by
  by_contra hnot
  have hbelow := lt_of_not_ge hnot
  have hcard := card_briberySetsTo_eq_of_mean_lt
    f hf hn target htarget hp0 (t := n) (by rfl) hbelow
  have huniv : briberySetsTo f (by omega) target n =
      (Finset.univ : Finset (Fin n)) := by
    apply Finset.eq_univ_of_card
    simpa using hcard
  rw [huniv, mean_bribeFunction_univ_one_of_positiveBias f hf hp0] at hbelow
  exact (not_lt_of_ge htarget.le) hbelow

theorem mean_lt_target_of_final_card_gt
    (f : BooleanFunction n) (hn : 0 < n) (target : ℝ)
    {t : ℕ} (htn : t ≤ n)
    (hcard : t < (briberySetsTo f hn target n).card) :
    mean (bribeFunction f (briberySetsTo f hn target t) 1).toReal < target := by
  by_contra hnot
  have hstable := briberySetsTo_stable f hn target (t := t) (not_lt.mp hnot) (n - t)
  rw [Nat.add_sub_of_le htn] at hstable
  rw [hstable] at hcard
  exact (not_lt_of_ge (card_briberySetsTo_le f hn target t)) hcard

theorem log_one_add_two_mul_briberyRate_ge
    (hn : 2 ≤ n) :
    briberyRate n ≤ Real.log (1 + 2 * briberyRate n) := by
  let r := briberyRate n
  have hrpos : 0 < r := briberyRate_pos (n := n) hn
  have hrhalf : r ≤ 1 / 2 := briberyRate_le_one_half (n := n) hn
  have hbase : 0 < 1 + 2 * r := by positivity
  have hlogInv := Real.log_le_sub_one_of_pos (show 0 < (1 + 2 * r)⁻¹ by positivity)
  rw [Real.log_inv] at hlogInv
  have hinv : (1 + 2 * r)⁻¹ - 1 = -(2 * r / (1 + 2 * r)) := by
    field_simp [ne_of_gt hbase]
    ring
  rw [hinv] at hlogInv
  have hlower : 2 * r / (1 + 2 * r) ≤ Real.log (1 + 2 * r) := by
    linarith
  have : r ≤ 2 * r / (1 + 2 * r) := by
    apply (le_div_iff₀ hbase).2
    nlinarith
  exact this.trans hlower

/-- Exercise 9.27(a), with an explicit cardinality bound. -/
theorem exercise9_27_positive
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (δ ε : ℝ) (hδ : 0 < δ) (hvar : δ ≤ variance f.toReal)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ J : Finset (Fin n),
      1 - ε ≤ mean (bribeFunction f J 1).toReal ∧
      (J.card : ℝ) ≤ 1 +
        (100 * (n : ℝ) / Real.log (n : ℝ)) * Real.log (8 / (ε * δ)) := by
  let target := 1 - ε
  let hnpos : 0 < n := by omega
  let J := briberySetsTo f hnpos target n
  let p0 := positiveBias f
  have hp0mem := positiveBias_mem_Icc f
  have hvarBias : δ ≤ 4 * p0 * (1 - p0) := by
    simpa [p0, variance_eq_four_mul_positiveBias] using hvar
  have hq0pos : 0 < 1 - p0 := by
    by_contra h
    have : 1 - p0 = 0 := le_antisymm (not_lt.mp h) (sub_nonneg.mpr hp0mem.2)
    rw [this, mul_zero] at hvarBias
    linarith
  have hp0pos : 0 < p0 := by
    by_contra h
    have : p0 = 0 := le_antisymm (not_lt.mp h) hp0mem.1
    rw [this] at hvarBias
    norm_num at hvarBias
    linarith
  have htarget : target < 1 := by dsimp [target]; linarith [hε.1]
  have htargetReached : target ≤ mean (bribeFunction f J 1).toReal :=
    mean_briberySetsTo_final_ge_target f hf hn target htarget hp0pos
  refine ⟨J, htargetReached, ?_⟩
  by_cases hJzero : J.card = 0
  · rw [hJzero]
    norm_num
    have hlogratio : 0 ≤ Real.log (8 / (ε * δ)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (mul_pos hε.1 hδ)]
      have hvarLe : δ ≤ 1 := hvar.trans (variance_eq_four_mul_probabilities f).2.2.2
      nlinarith [hε.2]
    positivity
  · let k := J.card - 1
    have hklt : k < J.card := Nat.sub_one_lt hJzero
    have hJcardLe : J.card ≤ n := by simpa using Finset.card_le_univ J
    have hkn : k ≤ n := hklt.le.trans hJcardLe
    have hbelow := mean_lt_target_of_final_card_gt f hnpos target hkn hklt
    have hcardk := card_briberySetsTo_eq_of_mean_lt
      f hf hn target htarget hp0pos hkn hbelow
    have hinv := briberySetsTo_odds_invariant f hf hn target htarget hp0pos k
    rw [hcardk] at hinv
    let pk := positiveBias (bribeFunction f (briberySetsTo f hnpos target k) 1)
    have hpkmem := positiveBias_mem_Icc
      (bribeFunction f (briberySetsTo f hnpos target k) 1)
    have hqk : ε / 2 < 1 - pk := by
      dsimp [pk]
      rw [positiveBias_eq_mean]
      dsimp [target] at hbelow ⊢
      linarith
    have hp0lower : δ / 4 ≤ p0 := by
      have hq0le : 1 - p0 ≤ 1 := by linarith [hp0mem.1]
      nlinarith [hvarBias, mul_le_mul_of_nonneg_left hq0le hp0mem.1]
    let R := 1 + 2 * briberyRate n
    have hRpos : 0 < R := by
      dsimp [R]
      have := briberyRate_pos (n := n) hn
      positivity
    have hbasic : R ^ k * (δ / 4) * (ε / 2) ≤ 1 := by
      have hpowNonneg : 0 ≤ R ^ k := pow_nonneg hRpos.le k
      have hepsNonneg : 0 ≤ ε / 2 := div_nonneg hε.1.le (by norm_num)
      have hfirst : R ^ k * (δ / 4) ≤ R ^ k * p0 :=
        mul_le_mul_of_nonneg_left hp0lower hpowNonneg
      have hsecond : R ^ k * p0 * (ε / 2) ≤ R ^ k * p0 * (1 - pk) :=
        mul_le_mul_of_nonneg_left hqk.le (mul_nonneg hpowNonneg hp0mem.1)
      calc
        R ^ k * (δ / 4) * (ε / 2) ≤ R ^ k * p0 * (ε / 2) :=
          mul_le_mul_of_nonneg_right hfirst hepsNonneg
        _ ≤ R ^ k * p0 * (1 - pk) := hsecond
        _ ≤ pk * (1 - p0) := by simpa [R, p0, pk] using hinv
        _ ≤ 1 := by nlinarith [hpkmem.1, hpkmem.2, hp0mem.1, hp0mem.2]
    have hfactor : 0 < (δ / 4) * (ε / 2) :=
      mul_pos (div_pos hδ (by norm_num)) (div_pos hε.1 (by norm_num))
    have hpow : R ^ k ≤ 8 / (ε * δ) := by
      have hraw : R ^ k ≤ 1 / ((δ / 4) * (ε / 2)) :=
        (le_div_iff₀ hfactor).2 (by simpa [mul_assoc] using hbasic)
      calc
        R ^ k ≤ 1 / ((δ / 4) * (ε / 2)) := hraw
        _ = 8 / (ε * δ) := by field_simp; ring
    have hratioPos : 0 < 8 / (ε * δ) :=
      div_pos (by norm_num) (mul_pos hε.1 hδ)
    have hlogPow := Real.log_le_log (pow_pos hRpos k) hpow
    rw [Real.log_pow] at hlogPow
    have hlogRate := log_one_add_two_mul_briberyRate_ge (n := n) hn
    have hkrate : (k : ℝ) * briberyRate n ≤ Real.log (8 / (ε * δ)) := by
      calc
        (k : ℝ) * briberyRate n ≤ k * Real.log R :=
          mul_le_mul_of_nonneg_left (by simpa [R] using hlogRate) (by positivity)
        _ ≤ Real.log (8 / (ε * δ)) := hlogPow
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hnreal : (0 : ℝ) < n := by positivity
    have hkbound : (k : ℝ) ≤
        (100 * (n : ℝ) / Real.log (n : ℝ)) * Real.log (8 / (ε * δ)) := by
      unfold briberyRate at hkrate
      have hdenpos : (0 : ℝ) < 100 * (n : ℝ) := by positivity
      have hscaled := mul_le_mul_of_nonneg_right hkrate hdenpos.le
      have hleft : ((k : ℝ) * (Real.log (n : ℝ) / (100 * (n : ℝ)))) *
          (100 * (n : ℝ)) = (k : ℝ) * Real.log (n : ℝ) := by
        field_simp [ne_of_gt hnreal]
      rw [hleft] at hscaled
      calc
        (k : ℝ) ≤ (100 * (n : ℝ) * Real.log (8 / (ε * δ))) /
            Real.log (n : ℝ) := (le_div_iff₀ hlogn).2 (by nlinarith)
        _ = (100 * (n : ℝ) / Real.log (n : ℝ)) *
            Real.log (8 / (ε * δ)) := by ring
    have hcardEq : J.card = k + 1 := by dsimp [k]; omega
    rw [hcardEq]
    push_cast
    linarith

theorem variance_dualBooleanFunction (f : BooleanFunction n) :
    variance (dualBooleanFunction f).toReal = variance f.toReal := by
  rw [(variance_eq_four_mul_probabilities (dualBooleanFunction f)).1,
    (variance_eq_four_mul_probabilities f).1, mean_dualBooleanFunction]
  ring

/-- Exercise 9.27(b): union of the two directed bribery sets has total coalitional influence at
least `1-ε`, with an explicit `O(log(1/(εδ))) · n/log n` bound. -/
theorem exercise9_27_coalition
    (f : BooleanFunction n) (hf : Monotone f) (hn : 2 ≤ n)
    (δ ε : ℝ) (hδ : 0 < δ) (hvar : δ ≤ variance f.toReal)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ J : Finset (Fin n),
      1 - ε ≤ coalitionalInfluence f J ∧
      (J.card : ℝ) ≤ 2 +
        (200 * (n : ℝ) / Real.log (n : ℝ)) * Real.log (8 / (ε * δ)) := by
  obtain ⟨Jplus, hplus, hplusCard⟩ :=
    exercise9_27_positive f hf hn δ ε hδ hvar hε
  let g := dualBooleanFunction f
  have hg : Monotone g := monotone_dualBooleanFunction f hf
  have hgvar : δ ≤ variance g.toReal := by rw [variance_dualBooleanFunction]; exact hvar
  obtain ⟨Jminus, hminusDual, hminusCard⟩ :=
    exercise9_27_positive g hg hn δ ε hδ hgvar hε
  have hminus : mean (bribeFunction f Jminus (-1)).toReal ≤ -1 + ε := by
    rw [mean_bribeFunction_dual_one] at hminusDual
    linarith
  let J := Jplus ∪ Jminus
  have hplusJ := (mean_bribeFunction_mono_set_one f hf
    (show Jplus ⊆ J by exact Finset.subset_union_left)).trans' hplus
  have hminusJ := (mean_bribeFunction_mono_set_neg_one f hf
    (show Jminus ⊆ J by exact Finset.subset_union_right)).trans hminus
  have hinfluence : coalitionalInfluence f J =
      (mean (bribeFunction f J 1).toReal -
        mean (bribeFunction f J (-1)).toReal) / 2 := by
    rw [coalitionalInfluence_eq_toward_add_toward,
      coalitionalInfluenceToward_one_eq_mean_change f hf,
      coalitionalInfluenceToward_neg_one_eq_mean_change f hf]
    ring
  refine ⟨J, ?_, ?_⟩
  · rw [hinfluence]
    linarith
  · have hcard : ((Jplus ∪ Jminus).card : ℝ) ≤ Jplus.card + Jminus.card := by
      exact_mod_cast Finset.card_union_le Jplus Jminus
    change ((Jplus ∪ Jminus).card : ℝ) ≤ _
    calc
      _ ≤ (Jplus.card : ℝ) + Jminus.card := hcard
      _ ≤ (1 + (100 * (n : ℝ) / Real.log (n : ℝ)) *
          Real.log (8 / (ε * δ))) +
          (1 + (100 * (n : ℝ) / Real.log (n : ℝ)) *
            Real.log (8 / (ε * δ))) := add_le_add hplusCard hminusCard
      _ = 2 + (200 * (n : ℝ) / Real.log (n : ℝ)) *
          Real.log (8 / (ε * δ)) := by ring

/-! ## Exercise 9.28: polarization and monotonization -/

/-- The `i`-polarization from Exercise 2.52: on every edge in direction `i`, place the
larger value at its `+1` endpoint and the smaller value at its `-1` endpoint. -/
def coordinatePolarization (f : BooleanFunction n) (i : Fin n) : BooleanFunction n :=
  fun x ↦
    if x i = 1 then
      max (f (setCoordinate x i 1)) (f (setCoordinate x i (-1)))
    else
      min (f (setCoordinate x i 1)) (f (setCoordinate x i (-1)))

@[simp] theorem coordinatePolarization_setCoordinate_one
    (f : BooleanFunction n) (i : Fin n) (x : SignCube n) :
    coordinatePolarization f i (setCoordinate x i 1) =
      max (f (setCoordinate x i 1)) (f (setCoordinate x i (-1))) := by
  simp [coordinatePolarization]

@[simp] theorem coordinatePolarization_setCoordinate_neg_one
    (f : BooleanFunction n) (i : Fin n) (x : SignCube n) :
    coordinatePolarization f i (setCoordinate x i (-1)) =
      min (f (setCoordinate x i 1)) (f (setCoordinate x i (-1))) := by
  simp [coordinatePolarization]

theorem coordinateExpectation_coordinatePolarization_toReal
    (f : BooleanFunction n) (i : Fin n) :
    coordinateExpectation i (coordinatePolarization f i).toReal =
      coordinateExpectation i f.toReal := by
  funext x
  simp only [coordinateExpectation_apply, BooleanFunction.toReal,
    coordinatePolarization_setCoordinate_one,
    coordinatePolarization_setCoordinate_neg_one]
  rcases le_total (f (setCoordinate x i 1))
      (f (setCoordinate x i (-1))) with h | h
  · rw [max_eq_right h, min_eq_left h]
    ring
  · rw [max_eq_left h, min_eq_right h]

/-- Exercise 2.52(a), Boolean specialization: a polarization preserves the mean. -/
theorem mean_coordinatePolarization (f : BooleanFunction n) (i : Fin n) :
    mean (coordinatePolarization f i).toReal = mean f.toReal := by
  calc
    mean (coordinatePolarization f i).toReal =
        mean (coordinateExpectation i (coordinatePolarization f i).toReal) :=
      (mean_coordinateExpectation _ i).symm
    _ = mean (coordinateExpectation i f.toReal) := by
      rw [coordinateExpectation_coordinatePolarization_toReal]
    _ = mean f.toReal := mean_coordinateExpectation _ i

/-- Polarization preserves the probability of each Boolean output. -/
theorem uniformProbability_coordinatePolarization_eq
    (f : BooleanFunction n) (i : Fin n) (b : Sign) :
    uniformProbability (fun x ↦ coordinatePolarization f i x = b) =
      uniformProbability (fun x ↦ f x = b) := by
  rcases Int.units_eq_one_or b with rfl | rfl
  · have hp := mean_eq_probability_one_sub_probability_neg_one
      (coordinatePolarization f i)
    have hpTotal := uniformProbability_one_add_neg_one_eq_one
      (coordinatePolarization f i)
    have hf := mean_eq_probability_one_sub_probability_neg_one f
    have hfTotal := uniformProbability_one_add_neg_one_eq_one f
    rw [mean_coordinatePolarization] at hp
    linarith
  · have hp := mean_eq_probability_one_sub_probability_neg_one
      (coordinatePolarization f i)
    have hpTotal := uniformProbability_one_add_neg_one_eq_one
      (coordinatePolarization f i)
    have hf := mean_eq_probability_one_sub_probability_neg_one f
    have hfTotal := uniformProbability_one_add_neg_one_eq_one f
    rw [mean_coordinatePolarization] at hp
    linarith

theorem setCoordinate_comm_of_ne (x : SignCube n) {i j : Fin n}
    (hij : i ≠ j) (a b : Sign) :
    setCoordinate (setCoordinate x i a) j b =
      setCoordinate (setCoordinate x j b) i a := by
  unfold setCoordinate
  exact Function.update_comm hij a b x

/-- Exercise 2.52(d): polarization makes the selected direction monotone. -/
theorem isMonotoneInCoordinate_coordinatePolarization_self
    (f : BooleanFunction n) (i : Fin n) :
    IsMonotoneInCoordinate (coordinatePolarization f i) i := by
  intro x
  simp only [coordinatePolarization_setCoordinate_neg_one,
    coordinatePolarization_setCoordinate_one]
  exact min_le_max

/-- Exercise 2.52(d): polarization preserves monotonicity in every direction that was already
monotone. -/
theorem isMonotoneInCoordinate_coordinatePolarization
    (f : BooleanFunction n) {i j : Fin n}
    (hj : IsMonotoneInCoordinate f j) :
    IsMonotoneInCoordinate (coordinatePolarization f i) j := by
  by_cases hij : i = j
  · subst j
    exact isMonotoneInCoordinate_coordinatePolarization_self f i
  intro x
  have hji : j ≠ i := Ne.symm hij
  have hiValueMinus : setCoordinate x j (-1) i = x i :=
    setCoordinate_apply_of_ne x hij (-1)
  have hiValuePlus : setCoordinate x j 1 i = x i :=
    setCoordinate_apply_of_ne x hij 1
  unfold FABL.coordinatePolarization
  rw [hiValueMinus, hiValuePlus]
  by_cases hxi : x i = 1
  · rw [if_pos hxi, if_pos hxi]
    apply max_le_max
    · simpa only [setCoordinate_comm_of_ne x hij 1 (-1),
        setCoordinate_comm_of_ne x hij 1 1] using hj (setCoordinate x i 1)
    · simpa only [setCoordinate_comm_of_ne x hij (-1) (-1),
        setCoordinate_comm_of_ne x hij (-1) 1] using hj (setCoordinate x i (-1))
  · rw [if_neg hxi, if_neg hxi]
    apply min_le_min
    · simpa only [setCoordinate_comm_of_ne x hij 1 (-1),
        setCoordinate_comm_of_ne x hij 1 1] using hj (setCoordinate x i 1)
    · simpa only [setCoordinate_comm_of_ne x hij (-1) (-1),
        setCoordinate_comm_of_ne x hij (-1) 1] using hj (setCoordinate x i (-1))

theorem coalitionCanAttain_coordinatePolarization_imp_of_mem
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign)
    (i : Fin n) (hiJ : i ∈ J) (x : SignCube n) :
    CoalitionCanAttain (coordinatePolarization f i) J b x →
      CoalitionCanAttain f J b x := by
  rintro ⟨y, hy, hpolar⟩
  have hendpoint (s : Sign) (hs : f (setCoordinate y i s) = b) :
      CoalitionCanAttain f J b x := by
    refine ⟨setCoordinate y i s, ?_, hs⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      exact (hj hiJ).elim
    · rw [setCoordinate_apply_of_ne y hji, hy j hj]
  rcases Int.units_eq_one_or (y i) with hyi | hyi
  · rw [coordinatePolarization, if_pos hyi] at hpolar
    rcases (max_eq_iff.mp hpolar) with h | h
    · exact hendpoint 1 h.1
    · exact hendpoint (-1) h.1
  · rw [coordinatePolarization, if_neg (by simp [hyi])] at hpolar
    rcases (min_eq_iff.mp hpolar) with h | h
    · exact hendpoint 1 h.1
    · exact hendpoint (-1) h.1

theorem coalitionCanAttain_coordinatePolarization_one_set_one_imp
    (f : BooleanFunction n) (J : Finset (Fin n)) (i : Fin n)
    (hiJ : i ∉ J) (x : SignCube n) :
    CoalitionCanAttain (coordinatePolarization f i) J 1 (setCoordinate x i 1) →
      CoalitionCanAttain f J 1 (setCoordinate x i 1) ∨
        CoalitionCanAttain f J 1 (setCoordinate x i (-1)) := by
  rintro ⟨y, hy, hpolar⟩
  have hyi : y i = 1 := by simpa using hy i hiJ
  have hendpoint (s : Sign) (hs : f (setCoordinate y i s) = 1) :
      CoalitionCanAttain f J 1 (setCoordinate x i s) := by
    refine ⟨setCoordinate y i s, ?_, hs⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · simpa only [setCoordinate_apply_of_ne _ hji] using hy j hj
  rw [coordinatePolarization, if_pos hyi] at hpolar
  rcases (max_eq_iff.mp hpolar) with h | h
  · exact Or.inl (hendpoint 1 h.1)
  · exact Or.inr (hendpoint (-1) h.1)

theorem coalitionCanAttain_coordinatePolarization_one_set_neg_one_imp
    (f : BooleanFunction n) (J : Finset (Fin n)) (i : Fin n)
    (hiJ : i ∉ J) (x : SignCube n) :
    CoalitionCanAttain (coordinatePolarization f i) J 1 (setCoordinate x i (-1)) →
      CoalitionCanAttain f J 1 (setCoordinate x i 1) ∧
        CoalitionCanAttain f J 1 (setCoordinate x i (-1)) := by
  rintro ⟨y, hy, hpolar⟩
  have hyi : y i = -1 := by simpa using hy i hiJ
  have hendpoint (s : Sign) (hs : f (setCoordinate y i s) = 1) :
      CoalitionCanAttain f J 1 (setCoordinate x i s) := by
    refine ⟨setCoordinate y i s, ?_, hs⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · simpa only [setCoordinate_apply_of_ne _ hji] using hy j hj
  rw [coordinatePolarization, if_neg (by simp [hyi])] at hpolar
  have hplusLower : (1 : Sign) ≤ f (setCoordinate y i 1) := by
    have h := min_le_left (f (setCoordinate y i 1))
      (f (setCoordinate y i (-1)))
    rw [hpolar] at h
    exact h
  have hminusLower : (1 : Sign) ≤ f (setCoordinate y i (-1)) := by
    have h := min_le_right (f (setCoordinate y i 1))
      (f (setCoordinate y i (-1)))
    rw [hpolar] at h
    exact h
  have hplus : f (setCoordinate y i 1) = 1 :=
    le_antisymm (sign_le_one _) hplusLower
  have hminus : f (setCoordinate y i (-1)) = 1 :=
    le_antisymm (sign_le_one _) hminusLower
  exact ⟨hendpoint 1 hplus, hendpoint (-1) hminus⟩

theorem coalitionCanAttain_coordinatePolarization_neg_one_set_one_imp
    (f : BooleanFunction n) (J : Finset (Fin n)) (i : Fin n)
    (hiJ : i ∉ J) (x : SignCube n) :
    CoalitionCanAttain (coordinatePolarization f i) J (-1) (setCoordinate x i 1) →
      CoalitionCanAttain f J (-1) (setCoordinate x i 1) ∧
        CoalitionCanAttain f J (-1) (setCoordinate x i (-1)) := by
  rintro ⟨y, hy, hpolar⟩
  have hyi : y i = 1 := by simpa using hy i hiJ
  have hendpoint (s : Sign) (hs : f (setCoordinate y i s) = -1) :
      CoalitionCanAttain f J (-1) (setCoordinate x i s) := by
    refine ⟨setCoordinate y i s, ?_, hs⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · simpa only [setCoordinate_apply_of_ne _ hji] using hy j hj
  rw [coordinatePolarization, if_pos hyi] at hpolar
  have hplusUpper : f (setCoordinate y i 1) ≤ (-1 : Sign) := by
    have h := le_max_left (f (setCoordinate y i 1))
      (f (setCoordinate y i (-1)))
    rw [hpolar] at h
    exact h
  have hminusUpper : f (setCoordinate y i (-1)) ≤ (-1 : Sign) := by
    have h := le_max_right (f (setCoordinate y i 1))
      (f (setCoordinate y i (-1)))
    rw [hpolar] at h
    exact h
  have hplus : f (setCoordinate y i 1) = -1 :=
    le_antisymm hplusUpper (neg_one_le_sign _)
  have hminus : f (setCoordinate y i (-1)) = -1 :=
    le_antisymm hminusUpper (neg_one_le_sign _)
  exact ⟨hendpoint 1 hplus, hendpoint (-1) hminus⟩

theorem coalitionCanAttain_coordinatePolarization_neg_one_set_neg_one_imp
    (f : BooleanFunction n) (J : Finset (Fin n)) (i : Fin n)
    (hiJ : i ∉ J) (x : SignCube n) :
    CoalitionCanAttain (coordinatePolarization f i) J (-1) (setCoordinate x i (-1)) →
      CoalitionCanAttain f J (-1) (setCoordinate x i 1) ∨
        CoalitionCanAttain f J (-1) (setCoordinate x i (-1)) := by
  rintro ⟨y, hy, hpolar⟩
  have hyi : y i = -1 := by simpa using hy i hiJ
  have hendpoint (s : Sign) (hs : f (setCoordinate y i s) = -1) :
      CoalitionCanAttain f J (-1) (setCoordinate x i s) := by
    refine ⟨setCoordinate y i s, ?_, hs⟩
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · simpa only [setCoordinate_apply_of_ne _ hji] using hy j hj
  rw [coordinatePolarization, if_neg (by simp [hyi])] at hpolar
  rcases (min_eq_iff.mp hpolar) with h | h
  · exact Or.inl (hendpoint 1 h.1)
  · exact Or.inr (hendpoint (-1) h.1)

theorem mean_le_mean_of_pointwise {u v : SignCube n → ℝ}
    (huv : ∀ x, u x ≤ v x) :
    mean u ≤ mean v := by
  unfold mean
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  gcongr
  exact huv i

theorem indicator_pair_le_of_union_inter
    (Pplus Pminus Aplus Aminus : Prop)
    [Decidable Pplus] [Decidable Pminus] [Decidable Aplus] [Decidable Aminus]
    (hplus : Pplus → Aplus ∨ Aminus)
    (hminus : Pminus → Aplus ∧ Aminus) :
    (if Pplus then (1 : ℝ) else 0) + (if Pminus then 1 else 0) ≤
      (if Aplus then 1 else 0) + (if Aminus then 1 else 0) := by
  classical
  by_cases hPplus : Pplus <;> by_cases hPminus : Pminus <;>
    by_cases hAplus : Aplus <;> by_cases hAminus : Aminus <;>
      simp_all

theorem indicator_pair_le_of_imp
    (Pplus Pminus Aplus Aminus : Prop)
    [Decidable Pplus] [Decidable Pminus] [Decidable Aplus] [Decidable Aminus]
    (hplus : Pplus → Aplus)
    (hminus : Pminus → Aminus) :
    (if Pplus then (1 : ℝ) else 0) + (if Pminus then 1 else 0) ≤
      (if Aplus then 1 else 0) + (if Aminus then 1 else 0) := by
  by_cases hPplus : Pplus <;> by_cases hPminus : Pminus <;>
    by_cases hAplus : Aplus <;> by_cases hAminus : Aminus <;>
      simp_all

/-- Exercise 9.28(a), the key one-coordinate rearrangement inequality: polarization cannot
increase the probability that a fixed coalition can force either prescribed output. -/
theorem coalitionSuccessProbability_coordinatePolarization_le
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) (i : Fin n) :
    coalitionSuccessProbability (coordinatePolarization f i) J b ≤
      coalitionSuccessProbability f J b := by
  classical
  unfold coalitionSuccessProbability uniformProbability
  change mean (fun x ↦
      if CoalitionCanAttain (coordinatePolarization f i) J b x then (1 : ℝ) else 0) ≤
    mean (fun x ↦ if CoalitionCanAttain f J b x then (1 : ℝ) else 0)
  rw [← mean_coordinateExpectation (fun x ↦
      if CoalitionCanAttain (coordinatePolarization f i) J b x then (1 : ℝ) else 0) i,
    ← mean_coordinateExpectation (fun x ↦
      if CoalitionCanAttain f J b x then (1 : ℝ) else 0) i]
  apply mean_le_mean_of_pointwise
  intro x
  simp only [coordinateExpectation_apply]
  by_cases hiJ : i ∈ J
  · have hplus := coalitionCanAttain_coordinatePolarization_imp_of_mem
      f J b i hiJ (setCoordinate x i 1)
    have hminus := coalitionCanAttain_coordinatePolarization_imp_of_mem
      f J b i hiJ (setCoordinate x i (-1))
    have hpair := indicator_pair_le_of_imp
      (CoalitionCanAttain (coordinatePolarization f i) J b (setCoordinate x i 1))
      (CoalitionCanAttain (coordinatePolarization f i) J b (setCoordinate x i (-1)))
      (CoalitionCanAttain f J b (setCoordinate x i 1))
      (CoalitionCanAttain f J b (setCoordinate x i (-1))) hplus hminus
    nlinarith
  · rcases Int.units_eq_one_or b with rfl | rfl
    · have hplus := coalitionCanAttain_coordinatePolarization_one_set_one_imp
        f J i hiJ x
      have hminus := coalitionCanAttain_coordinatePolarization_one_set_neg_one_imp
        f J i hiJ x
      have hpair := indicator_pair_le_of_union_inter
        (CoalitionCanAttain (coordinatePolarization f i) J 1 (setCoordinate x i 1))
        (CoalitionCanAttain (coordinatePolarization f i) J 1 (setCoordinate x i (-1)))
        (CoalitionCanAttain f J 1 (setCoordinate x i 1))
        (CoalitionCanAttain f J 1 (setCoordinate x i (-1))) hplus hminus
      nlinarith
    · have hplus := coalitionCanAttain_coordinatePolarization_neg_one_set_one_imp
        f J i hiJ x
      have hminus := coalitionCanAttain_coordinatePolarization_neg_one_set_neg_one_imp
        f J i hiJ x
      have hpair := indicator_pair_le_of_union_inter
        (CoalitionCanAttain (coordinatePolarization f i) J (-1) (setCoordinate x i (-1)))
        (CoalitionCanAttain (coordinatePolarization f i) J (-1) (setCoordinate x i 1))
        (CoalitionCanAttain f J (-1) (setCoordinate x i 1))
        (CoalitionCanAttain f J (-1) (setCoordinate x i (-1))) hminus hplus
      nlinarith

/-- Exercise 9.28(a), directed form: a single polarization does not increase coalition
influence toward either output. -/
theorem coalitionalInfluenceToward_coordinatePolarization_le
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) (i : Fin n) :
    coalitionalInfluenceToward (coordinatePolarization f i) J b ≤
      coalitionalInfluenceToward f J b := by
  unfold coalitionalInfluenceToward
  rw [uniformProbability_coordinatePolarization_eq]
  exact sub_le_sub_right
    (coalitionSuccessProbability_coordinatePolarization_le f J b i) _

/-- Exercise 9.28(a), total form: a single polarization does not increase total coalitional
influence. -/
theorem coalitionalInfluence_coordinatePolarization_le
    (f : BooleanFunction n) (J : Finset (Fin n)) (i : Fin n) :
    coalitionalInfluence (coordinatePolarization f i) J ≤ coalitionalInfluence f J := by
  rw [coalitionalInfluence_eq_toward_add_toward,
    coalitionalInfluence_eq_toward_add_toward]
  exact add_le_add
    (coalitionalInfluenceToward_coordinatePolarization_le f J 1 i)
    (coalitionalInfluenceToward_coordinatePolarization_le f J (-1) i)

/-- Apply coordinate polarizations in the order given by a finite list. -/
def polarizeCoordinates : BooleanFunction n → List (Fin n) → BooleanFunction n
  | f, [] => f
  | f, i :: is => polarizeCoordinates (coordinatePolarization f i) is

@[simp] theorem polarizeCoordinates_nil (f : BooleanFunction n) :
    polarizeCoordinates f [] = f := rfl

@[simp] theorem polarizeCoordinates_cons
    (f : BooleanFunction n) (i : Fin n) (is : List (Fin n)) :
    polarizeCoordinates f (i :: is) =
      polarizeCoordinates (coordinatePolarization f i) is := rfl

theorem mean_polarizeCoordinates
    (f : BooleanFunction n) (is : List (Fin n)) :
    mean (polarizeCoordinates f is).toReal = mean f.toReal := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
      rw [polarizeCoordinates_cons, ih, mean_coordinatePolarization]

theorem coalitionalInfluenceToward_polarizeCoordinates_le
    (f : BooleanFunction n) (is : List (Fin n))
    (J : Finset (Fin n)) (b : Sign) :
    coalitionalInfluenceToward (polarizeCoordinates f is) J b ≤
      coalitionalInfluenceToward f J b := by
  induction is generalizing f with
  | nil => exact le_rfl
  | cons i is ih =>
      rw [polarizeCoordinates_cons]
      exact (ih (coordinatePolarization f i)).trans
        (coalitionalInfluenceToward_coordinatePolarization_le f J b i)

theorem coalitionalInfluence_polarizeCoordinates_le
    (f : BooleanFunction n) (is : List (Fin n)) (J : Finset (Fin n)) :
    coalitionalInfluence (polarizeCoordinates f is) J ≤
      coalitionalInfluence f J := by
  induction is generalizing f with
  | nil => exact le_rfl
  | cons i is ih =>
      rw [polarizeCoordinates_cons]
      exact (ih (coordinatePolarization f i)).trans
        (coalitionalInfluence_coordinatePolarization_le f J i)

theorem isMonotoneInCoordinate_polarizeCoordinates
    (f : BooleanFunction n) (is : List (Fin n)) (j : Fin n)
    (hj : IsMonotoneInCoordinate f j) :
    IsMonotoneInCoordinate (polarizeCoordinates f is) j := by
  induction is generalizing f with
  | nil => exact hj
  | cons i is ih =>
      rw [polarizeCoordinates_cons]
      exact ih (coordinatePolarization f i)
        (isMonotoneInCoordinate_coordinatePolarization f hj)

theorem isMonotoneInCoordinate_polarizeCoordinates_of_mem
    (f : BooleanFunction n) (is : List (Fin n)) (j : Fin n)
    (hj : j ∈ is) :
    IsMonotoneInCoordinate (polarizeCoordinates f is) j := by
  induction is generalizing f with
  | nil => simp at hj
  | cons i is ih =>
      rw [polarizeCoordinates_cons]
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        exact isMonotoneInCoordinate_polarizeCoordinates
          (coordinatePolarization f i) is i
          (isMonotoneInCoordinate_coordinatePolarization_self f i)
      · exact ih (coordinatePolarization f i) hj

theorem le_bribeInput_one_of_isMonotoneInCoordinate
    (f : BooleanFunction n) (hf : ∀ i, IsMonotoneInCoordinate f i)
    (J : Finset (Fin n)) (x : SignCube n) :
    f x ≤ f (bribeInput J 1 x) := by
  induction J using Finset.induction_on generalizing x with
  | empty =>
      have hempty : bribeInput ∅ 1 x = x := by
        funext i
        simp [bribeInput]
      rw [hempty]
  | @insert i J hi ih =>
      rw [bribeInput_insert]
      have hstep : f x ≤ f (setCoordinate x i 1) := by
        rcases Int.units_eq_one_or (x i) with hxi | hxi
        · have hsame : setCoordinate x i 1 = x := by
            simpa [hxi] using setCoordinate_eq_self x i
          rw [hsame]
        · have hsame : setCoordinate x i (-1) = x := by
            simpa [hxi] using setCoordinate_eq_self x i
          have hmono := hf i x
          rw [hsame] at hmono
          exact hmono
      exact hstep.trans (ih (setCoordinate x i 1))

/-- Coordinatewise monotonicity on every direction is equivalent to monotonicity for the product
order; this is the direction needed for the monotonization. -/
theorem monotone_of_isMonotoneInCoordinate
    (f : BooleanFunction n) (hf : ∀ i, IsMonotoneInCoordinate f i) :
    Monotone f := by
  intro x y hxy
  let J : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ y i
  have hbribe : bribeInput J 1 x = y := by
    funext i
    by_cases hneq : x i ≠ y i
    · have hiJ : i ∈ J := by simp [J, hneq]
      rw [bribeInput, if_pos hiJ]
      rcases Int.units_eq_one_or (y i) with hy | hy
      · exact hy.symm
      · have hxUpper : x i ≤ (-1 : Sign) := by simpa [hy] using hxy i
        have hx : x i = -1 := le_antisymm hxUpper (neg_one_le_sign _)
        exact (hneq (hx.trans hy.symm)).elim
    · have heq : x i = y i := not_ne_iff.mp hneq
      have hiJ : i ∉ J := by simp [J, heq]
      rw [bribeInput, if_neg hiJ, heq]
  rw [← hbribe]
  exact le_bribeInput_one_of_isMonotoneInCoordinate f hf J x

/-- Exercise 9.28's monotonization `f*`, obtained by polarizing once in each coordinate. -/
def monotonization (f : BooleanFunction n) : BooleanFunction n :=
  polarizeCoordinates f (List.ofFn fun i : Fin n ↦ i)

theorem mean_monotonization (f : BooleanFunction n) :
    mean (monotonization f).toReal = mean f.toReal := by
  exact mean_polarizeCoordinates f _

theorem isMonotoneInCoordinate_monotonization
    (f : BooleanFunction n) (i : Fin n) :
    IsMonotoneInCoordinate (monotonization f) i := by
  apply isMonotoneInCoordinate_polarizeCoordinates_of_mem
  rw [List.mem_ofFn']
  exact ⟨i, rfl⟩

/-- Exercise 9.28: the full polarization is monotone. -/
theorem monotone_monotonization (f : BooleanFunction n) :
    Monotone (monotonization f) :=
  monotone_of_isMonotoneInCoordinate _ (isMonotoneInCoordinate_monotonization f)

/-- Exercise 9.28(a), directed form for the full monotonization. -/
theorem coalitionalInfluenceToward_monotonization_le
    (f : BooleanFunction n) (J : Finset (Fin n)) (b : Sign) :
    coalitionalInfluenceToward (monotonization f) J b ≤
      coalitionalInfluenceToward f J b := by
  exact coalitionalInfluenceToward_polarizeCoordinates_le f _ J b

/-- Exercise 9.28(a), total form for the full monotonization. -/
theorem coalitionalInfluence_monotonization_le
    (f : BooleanFunction n) (J : Finset (Fin n)) :
    coalitionalInfluence (monotonization f) J ≤ coalitionalInfluence f J := by
  exact coalitionalInfluence_polarizeCoordinates_le f _ J

theorem variance_monotonization (f : BooleanFunction n) :
    variance (monotonization f).toReal = variance f.toReal := by
  rw [(variance_eq_four_mul_probabilities (monotonization f)).1,
    (variance_eq_four_mul_probabilities f).1, mean_monotonization]

/-- Exercise 9.28(b): the general coalition theorem for an arbitrary Boolean function.  The
explicit bound is inherited unchanged from Exercise 9.27 after monotonization. -/
theorem exercise9_28_coalition
    (f : BooleanFunction n) (hn : 2 ≤ n)
    (δ ε : ℝ) (hδ : 0 < δ) (hvar : δ ≤ variance f.toReal)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ J : Finset (Fin n),
      1 - ε ≤ coalitionalInfluence f J ∧
      (J.card : ℝ) ≤ 2 +
        (200 * (n : ℝ) / Real.log (n : ℝ)) * Real.log (8 / (ε * δ)) := by
  have hvarStar : δ ≤ variance (monotonization f).toReal := by
    rw [variance_monotonization]
    exact hvar
  obtain ⟨J, hJ, hJcard⟩ := exercise9_27_coalition
    (monotonization f) (monotone_monotonization f) hn δ ε hδ hvarStar hε
  refine ⟨J, hJ.trans (coalitionalInfluence_monotonization_le f J), hJcard⟩

end FABL
