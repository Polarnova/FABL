/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.HastadTests

/-!
# Limitations of perfect-completeness linear dictator tests

Book item: Exercise 7.7.
-/

open Finset Filter Set
open scoped BigOperators BooleanCube Topology

set_option autoImplicit false

@[expose] public section

namespace FABL

/-- Twice the Boolean acceptance value of a check, shifted to the sign interval. -/
noncomputable def e3LinCheckSignedValue {n : ℕ}
    (C : SignQueryCheck n) (f : BooleanFunction n) : ℝ :=
  2 * C.randomizedValue (BoundedCubeFunction.ofBoolean f) - 1

private theorem e3LinCheckSignedValue_eq {n : ℕ}
    (C : SignQueryCheck n) (b : Sign)
    (hb : e3LinPredicate b = C.predicate) (f : BooleanFunction n) :
    e3LinCheckSignedValue C f =
      signValue b * ∏ j, f.toReal (C.queries j) := by
  rcases C with ⟨predicate, queries⟩
  dsimp at hb ⊢
  subst predicate
  unfold e3LinCheckSignedValue SignQueryCheck.randomizedValue
  rw [e3LinPredicate_randomizedValue]
  let q : Fin 3 → {−1,1}^[n] := fun j ↦ queries j
  change 2 * ((1 + signValue b * f.toReal (q 0) * f.toReal (q 1) *
    f.toReal (q 2)) / 2) - 1 = signValue b * ∏ j, f.toReal (q j)
  rw [Fin.prod_univ_three]
  ring

private theorem e3LinCheckSignedValue_oddParity
    (k : ℕ) (C : SignQueryCheck (2 * k + 1))
    (hC : C.predicate ∈ maxE3LinPredicates) :
    e3LinCheckSignedValue C
        (parityFunction (Finset.univ : Finset (Fin (2 * k + 1)))) =
      ∏ i, e3LinCheckSignedValue C (dictator i) := by
  rcases hC with ⟨b, hb⟩
  rw [e3LinCheckSignedValue_eq C b hb]
  simp_rw [e3LinCheckSignedValue_eq C b hb]
  rw [parityFunction_toReal]
  simp_rw [dictator_toReal_eq_monomial_singleton]
  simp only [monomial, Finset.prod_singleton]
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp [signValue]
  · have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [signValue, hodd]

private theorem eq_one_on_pmf_support {Omega : Type*} [Fintype Omega]
    (p : PMF Omega) (g : Omega → ℝ) (hg : ∀ x, g x ≤ 1)
    (hexpect : pmfExpectation p g = 1) (x : Omega) (hx : p x ≠ 0) : g x = 1 := by
  apply le_antisymm (hg x)
  by_contra hnot
  have hlt : g x < 1 := lt_of_not_ge hnot
  have hweight : 0 < (p x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top p x)
  have hsumlt :
      (∑ y, (p y).toReal * g y) < ∑ y, (p y).toReal * 1 := by
    apply Finset.sum_lt_sum
    · intro y _
      exact mul_le_mul_of_nonneg_left (hg y) ENNReal.toReal_nonneg
    · exact ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left hlt hweight⟩
  have hone : (∑ y, (p y).toReal * (1 : ℝ)) = 1 := by
    simpa [pmfExpectation] using pmfExpectation_const_one p
  have : pmfExpectation p g < 1 := by
    rw [pmfExpectation]
    exact hsumlt.trans_eq hone
  linarith

private theorem e3LinCheckSignedValue_le_one {n : ℕ}
    (C : SignQueryCheck n) (f : BooleanFunction n) :
    e3LinCheckSignedValue C f ≤ 1 := by
  unfold e3LinCheckSignedValue
  have h := C.randomizedValue_mem_Icc (BoundedCubeFunction.ofBoolean f)
  linarith [h.2]

private theorem expect_e3LinCheckSignedValue_eq_one {n : ℕ}
    (T : SignTester n) (f : BooleanFunction n)
    (haccept : T.acceptanceProbability (BoundedCubeFunction.ofBoolean f) = 1) :
    pmfExpectation T.seedLaw
      (fun seed ↦ e3LinCheckSignedValue (T.check seed) f) = 1 := by
  rw [pmfExpectation]
  have hone : (∑ seed, (T.seedLaw seed).toReal) = (1 : ℝ) := by
    simpa [pmfExpectation] using pmfExpectation_const_one T.seedLaw
  have haccept' :
      (∑ seed, (T.seedLaw seed).toReal *
        (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean f)) = 1 := by
    simpa [SignTester.acceptanceProbability, pmfExpectation] using haccept
  calc
    (∑ seed, (T.seedLaw seed).toReal * e3LinCheckSignedValue (T.check seed) f) =
        ∑ seed, (2 * ((T.seedLaw seed).toReal *
          (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean f)) -
            (T.seedLaw seed).toReal) := by
      apply Finset.sum_congr rfl
      intro seed _
      unfold e3LinCheckSignedValue
      ring
    _ = (∑ seed, 2 * ((T.seedLaw seed).toReal *
          (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean f))) -
            ∑ seed, (T.seedLaw seed).toReal := by rw [Finset.sum_sub_distrib]
    _ = 2 * (∑ seed, (T.seedLaw seed).toReal *
          (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean f)) -
            ∑ seed, (T.seedLaw seed).toReal := by rw [Finset.mul_sum]
    _ = 1 := by rw [haccept', hone]; norm_num

/-- A perfect-completeness E3-Lin tester accepts every parity of odd cardinality. -/
theorem e3LinTester_accepts_oddParity_of_accepts_dictators
    (k : ℕ) (T : SignTester (2 * k + 1))
    (huses : T.UsesPredicates maxE3LinPredicates)
    (hcomplete : ∀ i : Fin (2 * k + 1),
      T.acceptanceProbability (BoundedCubeFunction.ofBoolean (dictator i)) = 1) :
    T.acceptanceProbability (BoundedCubeFunction.ofBoolean
      (parityFunction (Finset.univ : Finset (Fin (2 * k + 1))))) = 1 := by
  let parity := parityFunction (Finset.univ : Finset (Fin (2 * k + 1)))
  have hsigned (i : Fin (2 * k + 1)) :
      pmfExpectation T.seedLaw
        (fun seed ↦ e3LinCheckSignedValue (T.check seed) (dictator i)) = 1 :=
    expect_e3LinCheckSignedValue_eq_one T (dictator i) (hcomplete i)
  have hsupport (seed : T.Seed) (hseed : T.seedLaw seed ≠ 0)
      (i : Fin (2 * k + 1)) :
      e3LinCheckSignedValue (T.check seed) (dictator i) = 1 :=
    eq_one_on_pmf_support T.seedLaw
      (fun seed ↦ e3LinCheckSignedValue (T.check seed) (dictator i))
      (fun seed ↦ e3LinCheckSignedValue_le_one (T.check seed) (dictator i))
      (hsigned i) seed hseed
  have hseedValue (seed : T.Seed) (hseed : T.seedLaw seed ≠ 0) :
      (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean parity) = 1 := by
    have hrelation := e3LinCheckSignedValue_oddParity k (T.check seed) (huses seed)
    have hsignedParity : e3LinCheckSignedValue (T.check seed) parity = 1 := by
      rw [hrelation]
      simp [hsupport seed hseed]
    unfold e3LinCheckSignedValue at hsignedParity
    linarith
  rw [SignTester.acceptanceProbability, pmfExpectation]
  calc
    (∑ seed, (T.seedLaw seed).toReal *
        (T.check seed).randomizedValue (BoundedCubeFunction.ofBoolean parity)) =
        ∑ seed, (T.seedLaw seed).toReal * 1 := by
      apply Finset.sum_congr rfl
      intro seed _
      by_cases hseed : T.seedLaw seed = 0
      · simp [hseed]
      · rw [hseedValue seed hseed]
    _ = 1 := by
      simpa [pmfExpectation] using pmfExpectation_const_one T.seedLaw

/-- Exercise 7.7: no Max-E3-Lin Dictator-vs.-No-Notables test can have perfect dictator
completeness with a soundness threshold strictly below one. -/
theorem no_maxE3Lin_dictatorVsNoNotables_of_perfectCompleteness
    (alpha : ℝ) (halpha : alpha < 1) :
    ¬ ∃ (error : ℝ → ℝ) (T : (n : ℕ) → 0 < n → SignTester n),
      IsDictatorVsNoNotablesTest maxE3LinPredicates alpha 1 error T := by
  rintro ⟨error, T, hT⟩
  have herrEventually :
      ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi (0 : ℝ)), error epsilon < 1 - alpha :=
    hT.error_tendsto_zero (Iio_mem_nhds (sub_pos.mpr halpha))
  have hltOneEventually :
      ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi (0 : ℝ)), epsilon < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpositiveEventually :
      ∀ᶠ epsilon in nhdsWithin 0 (Set.Ioi (0 : ℝ)), 0 < epsilon :=
    self_mem_nhdsWithin
  obtain ⟨epsilon, herr, hepsilonOne, hepsilonPos⟩ :=
    (herrEventually.and (hltOneEventually.and hpositiveEventually)).exists
  obtain ⟨k, hk⟩ :=
    exists_pow_lt_of_lt_one hepsilonPos (by linarith : 1 - epsilon < 1)
  let n := 2 * k + 1
  have hn : 0 < n := by simp [n]
  let parity : BooleanFunction n :=
    parityFunction (Finset.univ : Finset (Fin n))
  have hcomplete (i : Fin n) :
      (T n hn).acceptanceProbability
          (BoundedCubeFunction.ofBoolean (dictator i)) = 1 := by
    apply le_antisymm
    · exact ((T n hn).acceptanceProbability_mem_Icc
        (BoundedCubeFunction.ofBoolean (dictator i))).2
    · exact hT.dictator_complete n hn i
  have haccept :
      (T n hn).acceptanceProbability (BoundedCubeFunction.ofBoolean parity) = 1 := by
    simpa [n, parity] using
      e3LinTester_accepts_oddParity_of_accepts_dictators k (T n hn)
        (hT.usesPredicates n hn) hcomplete
  have hbaseNonneg : 0 ≤ 1 - epsilon := by linarith
  have hbaseLeOne : 1 - epsilon ≤ 1 := by linarith
  have hkDouble : k ≤ 2 * k := by omega
  have hpowDouble : (1 - epsilon) ^ (2 * k) ≤ epsilon :=
    (pow_le_pow_of_le_one hbaseNonneg hbaseLeOne hkDouble).trans hk.le
  have hsmallMonomial :
      HasSmallStableInfluences epsilon epsilon
        (monomial (Finset.univ : Finset (Fin n))) := by
    apply monomial_hasSmallStableInfluences_of_card
    · exact hepsilonPos.le
    · simpa [n] using hpowDouble
  have hsmall :
      HasSmallStableInfluences epsilon epsilon
        (BoundedCubeFunction.ofBoolean parity).toFun := by
    simpa [parity, BoundedCubeFunction.ofBoolean, parityFunction_toReal] using hsmallMonomial
  have hsound := hT.noNotables_sound n hn epsilon
    ⟨hepsilonPos.le, hepsilonOne.le⟩ (BoundedCubeFunction.ofBoolean parity) hsmall
  rw [haccept] at hsound
  linarith

end FABL
