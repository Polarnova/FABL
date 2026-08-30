/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.BiasedThresholdPhenomena
public import FABL.Chapter02.TotalInfluence.MajorityInfluence

/-!
# Complements for biased threshold phenomena

Book items: Exercises 8.29(d), 8.29(f), Exercise 8.30(a)--(b), and the
uniform-maximal-path and abstract-coordinate marginal parts of Exercises 8.31(a)--(b).

This module imports the corrected Exercise 8.31 normalization from
`FABL.Chapter08.BiasedThresholdPhenomena`; it never asserts the false printed
`4 * integral influence` formula.

Exercise 8.30(c)--(d), the total-influence asymptotics and coarse-threshold conclusion, are
not claimed by this module.
-/

open Finset Set Filter
open scoped Asymptotics BigOperators BooleanCube Topology

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Exercise 8.31(a): uniformly random maximal paths -/

/-- The `k`th vertex on the maximal path encoded by a permutation. -/
def maximalPathPrefix (pi : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (pi i).val < k.val

theorem card_maximalPathPrefix (pi : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    (maximalPathPrefix pi k).card = k.val := by
  let forward : (i : Fin n) → i ∈ maximalPathPrefix pi k → Fin k.val :=
    fun i hi ↦ ⟨(pi i).val, (Finset.mem_filter.mp hi).2⟩
  have hcard := Finset.card_bij forward (fun i hi ↦ Finset.mem_univ _) (by
    intro i hi j hj hij
    apply pi.injective
    exact Fin.ext (congrArg (fun z : Fin k.val ↦ z.val) hij)) (by
    intro j _
    let value : Fin n := ⟨j.val, j.isLt.trans_le (Nat.le_of_lt_succ k.isLt)⟩
    let i := pi.symm value
    refine ⟨i, ?_, ?_⟩
    · simp [maximalPathPrefix, i, value, j.isLt]
    · apply Fin.ext
      simp [forward, i, value])
  simpa using hcard

/-- At a fixed layer, a uniformly random permutation induces a PMF on path vertices. -/
noncomputable def maximalPathLayerPMF (k : Fin (n + 1)) : PMF (Finset (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun pi ↦ maximalPathPrefix pi k

/-- Uniform random maximal path followed by a uniform random path index. -/
noncomputable def uniformMaximalPathPointPMF (n : ℕ) : PMF (Finset (Fin n)) :=
  (PMF.uniformOfFintype (Fin (n + 1))).bind maximalPathLayerPMF

/-- A PMF supported on a nonempty finite set and constant there is the uniform PMF. -/
private theorem pmf_eq_uniformOfFinset_of_constant_on
    {alpha : Type*} [Finite alpha]
    (p : PMF alpha) (s : Finset alpha) (hs : s.Nonempty)
    (hsupport : ∀ a, a ∉ s → p a = 0)
    (hconstant : ∀ a ∈ s, ∀ b ∈ s, p a = p b) :
    p = PMF.uniformOfFinset s hs := by
  classical
  letI := Fintype.ofFinite alpha
  obtain ⟨a0, ha0⟩ := hs
  have hsum : ∑ a ∈ s, p a = 1 := by
    have htotal : ∑ a, p a = 1 := by
      simpa only [tsum_fintype] using p.tsum_coe
    rw [← htotal]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro a _ ha
    exact hsupport a ha
  have hmul : (p a0) * (s.card : ENNReal) = 1 := by
    rw [← hsum]
    calc
      p a0 * (s.card : ENNReal) = ∑ _a ∈ s, p a0 := by
        simp [mul_comm]
      _ = ∑ a ∈ s, p a := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hconstant a0 ha0 a ha
  apply PMF.ext
  intro a
  rw [PMF.uniformOfFinset_apply]
  by_cases ha : a ∈ s
  · rw [if_pos ha, hconstant a ha a0 ha0]
    exact ENNReal.eq_inv_of_mul_eq_one_left hmul
  · rw [if_neg ha, hsupport a ha]

/-- A permutation of the ambient coordinates carrying `A` to `B`. -/
private noncomputable def finsetTransportPerm
    (A B : Finset (Fin n)) (hcard : A.card = B.card) : Equiv.Perm (Fin n) :=
  let e : {i // i ∈ A} ≃ {i // i ∈ B} :=
    Fintype.equivOfCardEq (by simpa using hcard)
  Equiv.extendSubtype e

private theorem mem_finsetTransportPerm_iff
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (i : Fin n) :
    finsetTransportPerm A B hcard i ∈ B ↔ i ∈ A := by
  classical
  let e : {j // j ∈ A} ≃ {j // j ∈ B} :=
    Fintype.equivOfCardEq (by simpa using hcard)
  by_cases hi : i ∈ A
  · rw [finsetTransportPerm, Equiv.extendSubtype_apply_of_mem e i hi]
    simp [hi]
  · constructor
    · intro hB
      exact False.elim ((Equiv.extendSubtype_not_mem e i hi) hB)
    · intro hA
      exact (hi hA).elim

private theorem maximalPathPrefix_mul_transport_eq_iff
    (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (k : Fin (n + 1)) (pi : Equiv.Perm (Fin n)) :
    maximalPathPrefix (pi * (finsetTransportPerm A B hcard).symm) k = B ↔
      maximalPathPrefix pi k = A := by
  classical
  let tau := finsetTransportPerm A B hcard
  constructor
  · intro h
    ext j
    have hjEq := congrArg (fun S : Finset (Fin n) ↦ tau j ∈ S) h
    have hj : ((pi * tau.symm) (tau j)).val < k.val ↔ tau j ∈ B := by
      simpa [maximalPathPrefix, tau] using iff_of_eq hjEq
    simp only [maximalPathPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [tau, mem_finsetTransportPerm_iff A B hcard] using hj
  · intro h
    ext i
    have hiEq := congrArg (fun S : Finset (Fin n) ↦ tau.symm i ∈ S) h
    have hi : (pi (tau.symm i)).val < k.val ↔ tau.symm i ∈ A := by
      simpa [maximalPathPrefix] using iff_of_eq hiEq
    have hmem : tau.symm i ∈ A ↔ i ∈ B := by
      rw [← mem_finsetTransportPerm_iff A B hcard]
      simp [tau]
    simp only [maximalPathPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [tau] using hi.trans hmem

/-- All subsets in a fixed Hamming layer have equal probability under a uniform random path. -/
private theorem maximalPathLayerPMF_eq_of_card_eq
    (k : Fin (n + 1)) (A B : Finset (Fin n)) (hcard : A.card = B.card) :
    maximalPathLayerPMF k A = maximalPathLayerPMF k B := by
  classical
  let tau := finsetTransportPerm A B hcard
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight tau.symm
  unfold maximalPathLayerPMF
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply]
  have hterm (pi : Equiv.Perm (Fin n)) :
      (if A = maximalPathPrefix pi k then
          ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0) =
        if B = maximalPathPrefix (e pi) k then
          ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0 := by
    have hiff : A = maximalPathPrefix pi k ↔ B = maximalPathPrefix (e pi) k := by
      simpa [e, tau, Equiv.mulRight, eq_comm] using
        (maximalPathPrefix_mul_transport_eq_iff A B hcard k pi).symm
    by_cases hA : A = maximalPathPrefix pi k
    · rw [if_pos hA, if_pos (hiff.mp hA)]
    · rw [if_neg hA, if_neg (fun h ↦ hA (hiff.mpr h))]
  calc
    ∑ pi, (if A = maximalPathPrefix pi k then
        ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0) =
      ∑ pi, (if B = maximalPathPrefix (e pi) k then
        ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0) := by
          apply Finset.sum_congr rfl
          intro pi _
          exact hterm pi
    _ = ∑ pi, (if B = maximalPathPrefix pi k then
        ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0) := by
      simpa using (Equiv.sum_comp e (fun pi : Equiv.Perm (Fin n) ↦
        if B = maximalPathPrefix pi k then
          ((Fintype.card (Equiv.Perm (Fin n)) : ENNReal))⁻¹ else 0))

/-- At fixed `k`, the uniform maximal-path point is uniform on the `k`th layer. -/
theorem maximalPathLayerPMF_eq_uniformLayer (k : Fin (n + 1)) :
    maximalPathLayerPMF k =
      PMF.uniformOfFinset
        ((Finset.univ : Finset (Fin n)).powersetCard k.val)
        (powersetCard_univ_nonempty k) := by
  classical
  apply pmf_eq_uniformOfFinset_of_constant_on
  · intro A hA
    unfold maximalPathLayerPMF
    rw [PMF.map_apply, tsum_fintype]
    apply Finset.sum_eq_zero
    intro pi _
    rw [if_neg]
    intro hEq
    subst A
    apply hA
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, card_maximalPathPrefix pi k⟩
  · intro A hA B hB
    exact maximalPathLayerPMF_eq_of_card_eq k A B
      ((Finset.mem_powersetCard.mp hA).2.trans
        (Finset.mem_powersetCard.mp hB).2.symm)

/-- Exercise 8.31(a), second construction: a uniform maximal path and uniform point on it
produce exactly `nu_n`. -/
theorem uniformMaximalPathPointPMF_eq_shapleySubsetPMF (n : ℕ) :
    uniformMaximalPathPointPMF n = shapleySubsetPMF n := by
  unfold uniformMaximalPathPointPMF shapleySubsetPMF
  congr 1
  funext k
  exact maximalPathLayerPMF_eq_uniformLayer k

/-! ## Exercise 8.31(b): arbitrary-coordinate marginals -/

/-- Restrict an ambient subset to the abstract coordinate type carried by `J`. -/
def restrictSubsetTo (J : Finset (Fin n)) (S : Finset (Fin n)) : Finset J :=
  Finset.univ.filter fun j : J ↦ j.1 ∈ S

/-- Embed an abstract subset of `J` back into the ambient coordinate type. -/
def liftSubsetFrom (J : Finset (Fin n)) (T : Finset J) : Finset (Fin n) :=
  T.map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem restrictSubsetTo_liftSubsetFrom
    (J : Finset (Fin n)) (T : Finset J) :
    restrictSubsetTo J (liftSubsetFrom J T) = T := by
  ext j
  simp [restrictSubsetTo, liftSubsetFrom]

theorem liftSubsetFrom_subset
    (J : Finset (Fin n)) (T : Finset J) : liftSubsetFrom J T ⊆ J := by
  intro i hi
  simp only [liftSubsetFrom, Finset.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact j.2

@[simp] theorem card_liftSubsetFrom
    (J : Finset (Fin n)) (T : Finset J) :
    (liftSubsetFrom J T).card = T.card := by
  exact Finset.card_map _

theorem restrictSubsetTo_union_compl
    (J : Finset (Fin n)) (T : Finset J) (U : Finset (Fin n))
    (hU : U ⊆ Jᶜ) :
    restrictSubsetTo J (liftSubsetFrom J T ∪ U) = T := by
  ext j
  simp only [restrictSubsetTo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, liftSubsetFrom, Finset.mem_map]
  constructor
  · rintro (⟨t, ht, hval⟩ | hjU)
    · have htj : t = j := Subtype.ext hval
      simpa [htj] using ht
    · have := hU hjU
      simp at this
  · intro hjT
    exact Or.inl ⟨j, hjT, rfl⟩

theorem lift_restrict_union_sdiff
    (J : Finset (Fin n)) (S : Finset (Fin n)) :
    liftSubsetFrom J (restrictSubsetTo J S) ∪ (S \ J) = S := by
  ext i
  by_cases hiJ : i ∈ J
  · simp [liftSubsetFrom, restrictSubsetTo, hiJ]
  · simp [liftSubsetFrom, restrictSubsetTo, hiJ]

theorem disjoint_liftSubsetFrom_of_subset_compl
    (J : Finset (Fin n)) (T : Finset J) (U : Finset (Fin n))
    (hU : U ⊆ Jᶜ) :
    Disjoint (liftSubsetFrom J T) U := by
  rw [Finset.disjoint_left]
  intro i hiT hiU
  have hiJ := liftSubsetFrom_subset J T hiT
  have hiComp := hU hiU
  exact (Finset.mem_compl.mp hiComp) hiJ

/-- The beta-binomial consistency identity underlying all `nu_n` marginals. -/
theorem sum_shapleyLayerWeight_add_card_compl
    (J : Finset (Fin n)) (t : ℕ) (ht : t ≤ J.card) :
    ∑ U ∈ Jᶜ.powerset, shapleyLayerWeight n (t + U.card) =
      shapleyLayerWeight J.card t := by
  classical
  rw [← integral_bernoulliSubsetMass_eq_shapleyLayerWeight J.card t ht]
  rw [show (∑ U ∈ Jᶜ.powerset, shapleyLayerWeight n (t + U.card)) =
      ∑ U ∈ Jᶜ.powerset,
        (∫ p : ℝ in 0..1, p ^ (t + U.card) * (1 - p) ^ (n - (t + U.card))) by
    apply Finset.sum_congr rfl
    intro U hU
    rw [integral_bernoulliSubsetMass_eq_shapleyLayerWeight]
    have hUSub := Finset.mem_powerset.mp hU
    have hcardU := Finset.card_le_card hUSub
    have hcompCard : Jᶜ.card = n - J.card := by
      simp [Finset.card_compl, Fintype.card_fin]
    have hJCard : J.card ≤ n := by
      simpa [Fintype.card_fin] using J.card_le_univ
    rw [hcompCard] at hcardU
    omega]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro p _
    have hpartition : n = J.card + Jᶜ.card := by
      have hcompCard : Jᶜ.card = n - J.card := by
        simp [Finset.card_compl, Fintype.card_fin]
      have hJCard : J.card ≤ n := by
        simpa [Fintype.card_fin] using J.card_le_univ
      rw [hcompCard]
      omega
    have hbinomial :
        ∑ U ∈ Jᶜ.powerset, p ^ U.card * (1 - p) ^ (Jᶜ.card - U.card) = 1 := by
      have hprod := Finset.prod_add (fun _ : Fin n ↦ p) (fun _ ↦ 1 - p) Jᶜ
      simp only [Finset.prod_const] at hprod
      rw [show p + (1 - p) = 1 by ring, one_pow] at hprod
      calc
        ∑ U ∈ Jᶜ.powerset, p ^ U.card * (1 - p) ^ (Jᶜ.card - U.card) =
            ∑ U ∈ Jᶜ.powerset, p ^ U.card * (1 - p) ^ (Jᶜ \ U).card := by
          apply Finset.sum_congr rfl
          intro U hU
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
        _ = 1 := hprod.symm
    calc
      ∑ U ∈ Jᶜ.powerset,
          p ^ (t + U.card) * (1 - p) ^ (n - (t + U.card)) =
          p ^ t * (1 - p) ^ (J.card - t) *
            ∑ U ∈ Jᶜ.powerset,
              p ^ U.card * (1 - p) ^ (Jᶜ.card - U.card) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro U hU
        have hUSub := Finset.mem_powerset.mp hU
        have hUCard := Finset.card_le_card hUSub
        have hexp : n - (t + U.card) =
            (J.card - t) + (Jᶜ.card - U.card) := by omega
        rw [pow_add, hexp, pow_add]
        ring
      _ = p ^ t * (1 - p) ^ (J.card - t) := by rw [hbinomial, mul_one]
  · intro U hU
    exact (by fun_prop : Continuous fun p : ℝ ↦
      p ^ (t + U.card) * (1 - p) ^ (n - (t + U.card))).intervalIntegrable 0 1

/-- Transport `nu_|J|` from `Fin |J|` to the abstract coordinate type `J`. -/
noncomputable def shapleySubsetPMFOn (J : Finset (Fin n)) : PMF (Finset J) :=
  (shapleySubsetPMF J.card).map J.equivFin.symm.finsetCongr

/-- The `J`-coordinate marginal of ambient `nu_n`. -/
noncomputable def shapleySubsetMarginalPMF (J : Finset (Fin n)) : PMF (Finset J) :=
  (shapleySubsetPMF n).map (restrictSubsetTo J)

private theorem pmf_map_equiv_apply
    {alpha beta : Type*} [Finite alpha] [Finite beta]
    (p : PMF alpha) (e : alpha ≃ beta) (b : beta) :
    p.map e b = p (e.symm b) := by
  classical
  letI := Fintype.ofFinite alpha
  letI := Fintype.ofFinite beta
  rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    rw [if_neg]
    intro h
    apply ha
    exact e.injective (by simpa using h.symm)
  · simp

theorem shapleySubsetPMFOn_apply_toReal
    (J : Finset (Fin n)) (T : Finset J) :
    (shapleySubsetPMFOn J T).toReal = shapleyLayerWeight J.card T.card := by
  unfold shapleySubsetPMFOn
  rw [pmf_map_equiv_apply, shapleySubsetPMF_apply_toReal_eq_layerWeight]
  simp

private theorem sdiff_lift_union_compl
    (J : Finset (Fin n)) (T : Finset J) (U : Finset (Fin n))
    (hU : U ⊆ Jᶜ) :
    (liftSubsetFrom J T ∪ U) \ J = U := by
  rw [Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.mpr (liftSubsetFrom_subset J T),
    Finset.sdiff_eq_self_iff_disjoint.mpr]
  · simp
  · rw [Finset.disjoint_left]
    intro i hiU hiJ
    exact (Finset.mem_compl.mp (hU hiU)) hiJ

/-- Real mass of the ambient marginal at `T`. -/
theorem shapleySubsetMarginalPMF_apply_toReal
    (J : Finset (Fin n)) (T : Finset J) :
    (shapleySubsetMarginalPMF J T).toReal = shapleyLayerWeight J.card T.card := by
  classical
  unfold shapleySubsetMarginalPMF
  rw [PMF.map_apply, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · simp only [apply_ite, ENNReal.toReal_zero]
    rw [← Finset.sum_filter]
    have hfiber :
        ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦
            T = restrictSubsetTo J S),
            (shapleySubsetPMF n S).toReal =
          ∑ U ∈ Jᶜ.powerset, shapleyLayerWeight n (T.card + U.card) := by
      symm
      apply Finset.sum_bij (fun U _ ↦ liftSubsetFrom J T ∪ U)
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (restrictSubsetTo_union_compl J T U (Finset.mem_powerset.mp hU)).symm
      · intro U hU V hV hEq
        have hUSub := Finset.mem_powerset.mp hU
        have hVSub := Finset.mem_powerset.mp hV
        have hdiff := congrArg (fun S : Finset (Fin n) ↦ S \ J) hEq
        simpa [sdiff_lift_union_compl J T U hUSub,
          sdiff_lift_union_compl J T V hVSub] using hdiff
      · intro S hS
        have hrestrict : T = restrictSubsetTo J S := (Finset.mem_filter.mp hS).2
        let U := S \ J
        have hU : U ∈ Jᶜ.powerset := by
          rw [Finset.mem_powerset]
          intro i hi
          exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
        refine ⟨U, hU, ?_⟩
        unfold U
        rw [hrestrict, lift_restrict_union_sdiff]
      · intro U hU
        have hUSub := Finset.mem_powerset.mp hU
        rw [shapleySubsetPMF_apply_toReal_eq_layerWeight]
        congr 1
        rw [Finset.card_union_of_disjoint
          (disjoint_liftSubsetFrom_of_subset_compl J T U hUSub),
          card_liftSubsetFrom]
    rw [hfiber, sum_shapleyLayerWeight_add_card_compl J T.card]
    simpa using Finset.card_le_univ T
  · intro S _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

/-- Exercise 8.31(b): every coordinate marginal of `nu_n` is the corresponding abstract
Shapley law. -/
theorem shapleySubsetMarginalPMF_eq_shapleySubsetPMFOn
    (J : Finset (Fin n)) :
    shapleySubsetMarginalPMF J = shapleySubsetPMFOn J := by
  apply PMF.ext
  intro T
  rw [← ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top (shapleySubsetMarginalPMF J) T)
    (PMF.apply_ne_top (shapleySubsetPMFOn J) T),
    shapleySubsetMarginalPMF_apply_toReal,
    shapleySubsetPMFOn_apply_toReal]

/-- Explicit reindexing of the abstract marginal back to `Fin |J|`. -/
theorem shapleySubsetMarginal_reindex_eq
    (J : Finset (Fin n)) :
    (shapleySubsetMarginalPMF J).map J.equivFin.finsetCongr =
      shapleySubsetPMF J.card := by
  rw [shapleySubsetMarginalPMF_eq_shapleySubsetPMFOn]
  unfold shapleySubsetPMFOn
  apply PMF.ext
  intro T
  rw [pmf_map_equiv_apply, pmf_map_equiv_apply]
  congr 1
  ext i
  simp

/-! ## Exercise 8.29(d): refined lower-side exponent -/

/-- The improved intermediate probability level `r = tau/(1+tau)`. -/
noncomputable def refinedThresholdLevel (tau : ℝ) : ℝ := tau / (1 + tau)

/-- The explicit `Theta(tau)` coefficient in the refined threshold cutoff. -/
noncomputable def refinedThresholdConstant (tau : ℝ) : ℝ :=
  4 * (refinedThresholdLevel tau) ^ (1 - tau)

/-- The explicit cutoff from Exercise 8.29(d). -/
noncomputable def refinedThresholdCutoff (tau epsilon pc : ℝ) : ℝ :=
  refinedThresholdConstant tau * epsilon ^ (1 + tau) * pc

theorem refinedThresholdLevel_mem_Ioo
    (tau : ℝ) (htau : tau ∈ Set.Ioo (0 : ℝ) 1) :
    refinedThresholdLevel tau ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  unfold refinedThresholdLevel
  constructor
  · exact div_pos htau.1 (by linarith [htau.1])
  · apply (div_lt_iff₀ (by linarith [htau.1] : 0 < 1 + tau)).2
    linarith [htau.2]

theorem one_sub_refinedThresholdLevel
    (tau : ℝ) (htau : 0 < tau) :
    1 - refinedThresholdLevel tau = 1 / (1 + tau) := by
  unfold refinedThresholdLevel
  field_simp [show 1 + tau ≠ 0 by linarith]
  ring

/-- Logarithmic ratio with the improved exponent `1-r`. -/
noncomputable def refinedLowerLogRatio
    (f : BooleanFunction n) (r p : ℝ) : ℝ :=
  Real.log (biasedMinusProbabilityPolynomial f p) - (1 - r) * Real.log p

/-- If `F(pa) ≤ r`, then the refined lower logarithmic ratio is monotone up to `pa`. -/
theorem refinedLowerLogRatio_monotoneOn
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (r pa : ℝ) (_hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hpa : pa ∈ Set.Ioo (0 : ℝ) 1)
    (hFpa : biasedMinusProbabilityPolynomial f pa ≤ r) :
    MonotoneOn (refinedLowerLogRatio f r) (Set.Ioc (0 : ℝ) pa) := by
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 pa)
  · apply ContinuousOn.sub
    · apply ContinuousOn.log
        (continuous_biasedMinusProbabilityPolynomial f).continuousOn
      intro p hpSet
      have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpSet.1, hpSet.2.trans_lt hpa.2⟩
      exact ne_of_gt
        (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).1
    · exact continuousOn_const.mul
        (Real.continuousOn_log.mono fun p hpSet ↦ ne_of_gt hpSet.1)
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo (0 : ℝ) pa := by
      simpa [interior_Ioc] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hpInterior.1, hpInterior.2.trans hpa.2⟩
    have hFpos :=
      (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).1
    unfold refinedLowerLogRatio
    exact (((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
      p hpIoo f hf).log (ne_of_gt hFpos)).sub
        ((Real.hasDerivAt_log (ne_of_gt hpIoo.1)).const_mul (1 - r))).differentiableAt
      |>.differentiableWithinAt
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo (0 : ℝ) pa := by
      simpa [interior_Ioc] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hpInterior.1, hpInterior.2.trans hpa.2⟩
    have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo
    have hFpLePa := hstrict.monotoneOn
      ⟨hpIoo.1.le, hpIoo.2.le⟩ ⟨hpa.1.le, hpa.2.le⟩ hpInterior.2.le
    have hFpLeR : biasedMinusProbabilityPolynomial f p ≤ r := hFpLePa.trans hFpa
    have hlogBase := deriv_biasedMinusProbabilityPolynomial_ge_logistic f hf p hpIoo
    have hFpos := hFIoo.1
    have hpPos := hpIoo.1
    have hqPos := sub_pos.mpr hpIoo.2
    have hlogLower :
        deriv (fun q ↦ Real.log (biasedMinusProbabilityPolynomial f q)) p ≥
          (1 - r) / p := by
      have hdiff := hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
        p hpIoo f hf
      rw [(hdiff.log (ne_of_gt hFpos)).deriv]
      rw [hdiff.deriv] at hlogBase
      apply (le_div_iff₀ hFpos).2
      calc
        (1 - r) / p * biasedMinusProbabilityPolynomial f p =
            biasedMinusProbabilityPolynomial f p * (1 - r) / p := by ring
        _ ≤ biasedMinusProbabilityPolynomial f p *
            (1 - biasedMinusProbabilityPolynomial f p) / p := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hFpos.le) hpPos.le
        _ ≤ biasedMinusProbabilityPolynomial f p *
            (1 - biasedMinusProbabilityPolynomial f p) / (p * (1 - p)) := by
          have hnum : 0 ≤ biasedMinusProbabilityPolynomial f p *
              (1 - biasedMinusProbabilityPolynomial f p) :=
            mul_nonneg hFpos.le (sub_nonneg.mpr hFIoo.2.le)
          apply div_le_div_of_nonneg_left hnum (mul_pos hpPos hqPos)
          nlinarith [hpIoo.1]
        _ ≤ productTotalInfluence
            (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal / biasSigma p ^ 2 :=
          hlogBase
    have hraw := ((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
      p hpIoo f hf).log (ne_of_gt hFpos)).sub
        ((Real.hasDerivAt_log (ne_of_gt hpPos)).const_mul (1 - r))
    unfold refinedLowerLogRatio
    have hfun : (fun q ↦ Real.log (biasedMinusProbabilityPolynomial f q) -
        (1 - r) * Real.log q) =
      ((fun q ↦ Real.log (biasedMinusProbabilityPolynomial f q)) -
        fun q ↦ (1 - r) * Real.log q) := by rfl
    rw [hfun, hraw.deriv]
    have hlogDeriv := ((hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence
      p hpIoo f hf).log (ne_of_gt hFpos)).deriv
    rw [hlogDeriv] at hlogLower
    have hp0 : p ≠ 0 := ne_of_gt hpPos
    rw [show (1 - r) * p⁻¹ = (1 - r) / p by field_simp [hp0]]
    linarith

/-- Integrated refined lower-side bound. -/
theorem biasedMinusProbabilityPolynomial_le_refined_rpow
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (r p pa : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) pa)
    (hpa : pa ∈ Set.Ioo (0 : ℝ) 1)
    (hFpa : biasedMinusProbabilityPolynomial f pa ≤ r) :
    biasedMinusProbabilityPolynomial f p ≤
      r * (p / pa) ^ (1 - r) := by
  have hmono := refinedLowerLogRatio_monotoneOn
    f hf hnonconstant r pa hr hpa hFpa
  have hratio := hmono hp ⟨hpa.1, le_rfl⟩ hp.2
  have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans_lt hpa.2⟩
  have hFpos := (biasedMinusProbabilityPolynomial_mem_Ioo
    f hf hnonconstant p hpIoo).1
  have hlogFpa : Real.log (biasedMinusProbabilityPolynomial f pa) ≤ Real.log r := by
    exact Real.log_le_log
      (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant pa hpa).1 hFpa
  have hlog : Real.log (biasedMinusProbabilityPolynomial f p) ≤
      Real.log r + (1 - r) * (Real.log p - Real.log pa) := by
    unfold refinedLowerLogRatio at hratio
    linarith
  calc
    biasedMinusProbabilityPolynomial f p =
        Real.exp (Real.log (biasedMinusProbabilityPolynomial f p)) :=
      (Real.exp_log hFpos).symm
    _ ≤ Real.exp (Real.log r + (1 - r) * (Real.log p - Real.log pa)) :=
      Real.exp_le_exp.mpr hlog
    _ = r * (p / pa) ^ (1 - r) := by
      rw [Real.exp_add, Real.exp_log hr.1,
        ← Real.log_div (ne_of_gt hp.1) (ne_of_gt hpa.1),
        Real.rpow_def_of_pos (div_pos hp.1 hpa.1)]
      congr 1
      ring

/-- Exercise 8.29(d), explicit `Theta(tau) * epsilon^(1+tau)` cutoff. -/
theorem biasedMinusProbabilityPolynomial_le_epsilon_refined
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (tau epsilon pc p : ℝ) (htau : tau ∈ Set.Ioo (0 : ℝ) 1)
    (hepsilon : epsilon ∈ Set.Ioo (0 : ℝ) (refinedThresholdLevel tau))
    (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hp : 0 ≤ p)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2)
    (hcutoff : p ≤ refinedThresholdCutoff tau epsilon pc) :
    biasedMinusProbabilityPolynomial f p ≤ epsilon := by
  let r := refinedThresholdLevel tau
  let pa := (2 * r) ^ 2 * pc
  have hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2) := refinedThresholdLevel_mem_Ioo tau htau
  have hpaPos : 0 < pa := mul_pos (sq_pos_of_pos (mul_pos (by norm_num) hr.1)) hpc.1
  have hpaLePc : pa ≤ pc := by
    dsimp only [pa]
    have htwo : 2 * r ≤ 1 := by linarith [hr.2]
    have hsquare : (2 * r) ^ 2 ≤ 1 := by
      nlinarith [show 0 ≤ 2 * r by exact mul_nonneg (by norm_num) hr.1.le]
    nlinarith [hpc.1]
  have hpaIoo : pa ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hpaPos, hpaLePc.trans_lt (hpc.2.trans (by norm_num))⟩
  have hFpa : biasedMinusProbabilityPolynomial f pa ≤ r := by
    apply biasedMinusProbabilityPolynomial_le_epsilon_of_le_sq_mul_critical
      f hf hnonconstant r pa pc hr.1 ⟨hpaPos.le, hpaLePc⟩
        ⟨hpc.1, hpc.2.trans (by norm_num)⟩ hcritical
    exact le_rfl
  by_cases hp0 : p = 0
  · subst p
    rw [(biasedMinusProbabilityPolynomial_endpoints f hf hnonconstant).1]
    exact hepsilon.1.le
  have hpPos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hrPos : 0 < r := hr.1
  have hepsPos : 0 < epsilon := hepsilon.1
  have hpcPos : 0 < pc := hpc.1
  have hconstPos : 0 < refinedThresholdConstant tau := by
    unfold refinedThresholdConstant
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hrPos _)
  have hcutoffPos : 0 < refinedThresholdCutoff tau epsilon pc := by
    unfold refinedThresholdCutoff
    exact mul_pos (mul_pos hconstPos (Real.rpow_pos_of_pos hepsPos _)) hpcPos
  have hlogRpow (x : ℝ) (hx : 0 < x) (a : ℝ) :
      Real.log (x ^ a) = a * Real.log x := Real.log_rpow hx a
  have hlogCutoff :
      Real.log (refinedThresholdCutoff tau epsilon pc) - Real.log pa =
        (1 + tau) * (Real.log epsilon - Real.log r) := by
    have hlogConst : Real.log (refinedThresholdConstant tau) =
        Real.log 4 + (1 - tau) * Real.log r := by
      unfold refinedThresholdConstant
      dsimp only [r]
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0)
          (ne_of_gt (Real.rpow_pos_of_pos hrPos _)), Real.log_rpow hrPos]
    have hlogCut : Real.log (refinedThresholdCutoff tau epsilon pc) =
        Real.log (refinedThresholdConstant tau) +
          (1 + tau) * Real.log epsilon + Real.log pc := by
      unfold refinedThresholdCutoff
      rw [Real.log_mul (ne_of_gt (mul_pos hconstPos
          (Real.rpow_pos_of_pos hepsPos _))) (ne_of_gt hpcPos),
        Real.log_mul (ne_of_gt hconstPos)
          (ne_of_gt (Real.rpow_pos_of_pos hepsPos _)), Real.log_rpow hepsPos]
    have hlogPa : Real.log pa =
        2 * (Real.log 2 + Real.log r) + Real.log pc := by
      dsimp only [pa]
      rw [Real.log_mul (ne_of_gt (sq_pos_of_pos (mul_pos (by norm_num) hrPos)))
          (ne_of_gt hpcPos), Real.log_pow,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hrPos)]
      norm_num
    have hlogFour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
      ring
    rw [hlogCut, hlogConst, hlogPa]
    rw [hlogFour]
    ring
  have hlogCutoffLePa :
      Real.log (refinedThresholdCutoff tau epsilon pc) ≤ Real.log pa := by
    rw [← sub_nonpos, hlogCutoff]
    have hlogEpsLeR : Real.log epsilon ≤ Real.log r :=
      Real.log_le_log hepsPos hepsilon.2.le
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [htau.1])
      (sub_nonpos.mpr hlogEpsLeR)
  have hcutoffLePa : refinedThresholdCutoff tau epsilon pc ≤ pa := by
    calc
      refinedThresholdCutoff tau epsilon pc =
          Real.exp (Real.log (refinedThresholdCutoff tau epsilon pc)) :=
        (Real.exp_log hcutoffPos).symm
      _ ≤ Real.exp (Real.log pa) := Real.exp_le_exp.mpr hlogCutoffLePa
      _ = pa := Real.exp_log hpaPos
  have hpPa : p ∈ Set.Ioc (0 : ℝ) pa := ⟨hpPos, hcutoff.trans hcutoffLePa⟩
  have hbase := biasedMinusProbabilityPolynomial_le_refined_rpow
    f hf hnonconstant r p pa ⟨hr.1, hr.2.trans (by norm_num)⟩ hpPa hpaIoo hFpa
  have honeSub : 1 - r = 1 / (1 + tau) := one_sub_refinedThresholdLevel tau htau.1
  have hlogP : Real.log p ≤ Real.log (refinedThresholdCutoff tau epsilon pc) :=
    Real.log_le_log hpPos hcutoff
  have hlogRatio : Real.log r + (1 - r) * (Real.log p - Real.log pa) ≤
      Real.log epsilon := by
    rw [honeSub]
    have htauDen : 0 < 1 + tau := by linarith [htau.1]
    have hdiff : Real.log p - Real.log pa ≤
        Real.log (refinedThresholdCutoff tau epsilon pc) - Real.log pa := by linarith
    rw [hlogCutoff] at hdiff
    have hinvNonneg : 0 ≤ (1 / (1 + tau) : ℝ) :=
      div_nonneg (by norm_num) htauDen.le
    calc
      Real.log r + 1 / (1 + tau) * (Real.log p - Real.log pa) ≤
          Real.log r + 1 / (1 + tau) *
            ((1 + tau) * (Real.log epsilon - Real.log r)) := by
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left hdiff hinvNonneg) _
      _ = Real.log epsilon := by field_simp [ne_of_gt htauDen]; ring
  have hFpos := (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p
    ⟨hpPos, hpPa.2.trans_lt hpaIoo.2⟩).1
  have hlogBase : Real.log (biasedMinusProbabilityPolynomial f p) ≤
      Real.log r + (1 - r) * (Real.log p - Real.log pa) := by
    have hexpBase := Real.log_le_log hFpos hbase
    rw [Real.log_mul (ne_of_gt hrPos)
      (ne_of_gt (Real.rpow_pos_of_pos (div_pos hpPos hpaPos) _)),
      Real.log_rpow (div_pos hpPos hpaPos),
      Real.log_div (ne_of_gt hpPos) (ne_of_gt hpaPos)] at hexpBase
    exact hexpBase
  calc
    biasedMinusProbabilityPolynomial f p =
        Real.exp (Real.log (biasedMinusProbabilityPolynomial f p)) :=
      (Real.exp_log hFpos).symm
    _ ≤ Real.exp (Real.log epsilon) := Real.exp_le_exp.mpr (hlogBase.trans hlogRatio)
    _ = epsilon := Real.exp_log hepsPos

/-! ## Exercise 8.29(f): the endpoint-side weak threshold bound -/

/-- Above the critical probability, the derivative of `-log(1-F(p))` also has the
endpoint-sensitive lower bound `1/(2(1-p))`. -/
theorem deriv_neg_log_one_sub_probability_ge_endpoint
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc p : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hpcp : pc ≤ p)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    deriv (fun t ↦ -Real.log (1 - biasedMinusProbabilityPolynomial f t)) p ≥
      1 / (2 * (1 - p)) := by
  let F := biasedMinusProbabilityPolynomial f
  have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
  have hFge : 1 / 2 ≤ F p := by
    rw [← hcritical]
    exact hstrict.monotoneOn ⟨hpc.1.le, hpc.2.le⟩
      ⟨hp.1.le, hp.2.le⟩ hpcp
  have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hp
  have hbase := deriv_biasedMinusProbabilityPolynomial_ge_logistic f hf p hp
  have hp0 : 0 < p := hp.1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have htailNonneg : 0 ≤ 1 - F p := sub_nonneg.mpr hFIoo.2.le
  have hderivLower : deriv F p ≥ (1 - F p) / (2 * (1 - p)) := by
    apply le_trans ?_ hbase
    calc
      (1 - F p) / (2 * (1 - p)) =
          (1 - F p) * (1 / (2 * (1 - p))) := by ring
      _ ≤ (1 - F p) * (F p / (p * (1 - p))) := by
        apply mul_le_mul_of_nonneg_left _ htailNonneg
        apply (div_le_div_iff₀ (mul_pos (by positivity) hq) (mul_pos hp0 hq)).2
        nlinarith [hp.2.le]
      _ = F p * (1 - F p) / (p * (1 - p)) := by ring
  have hdiff := hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hp f hf
  have htailNe : 1 - F p ≠ 0 := ne_of_gt (sub_pos.mpr hFIoo.2)
  have hnegLog := (((hasDerivAt_const p 1).sub hdiff).log htailNe).neg
  have hfun : (fun t ↦ -Real.log (1 - biasedMinusProbabilityPolynomial f t)) =
      (-fun t ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
        biasedMinusProbabilityPolynomial f) t)) := by rfl
  rw [hfun, hnegLog.deriv]
  change -((0 - productTotalInfluence
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - F p)) ≥ 1 / (2 * (1 - p))
  rw [show -((0 - productTotalInfluence
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - F p)) =
      (productTotalInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2) /
          (1 - F p) by ring]
  rw [hdiff.deriv] at hderivLower
  apply (le_div_iff₀ (sub_pos.mpr hFIoo.2)).2
  calc
    1 / (2 * (1 - p)) * (1 - F p) =
        (1 - F p) / (2 * (1 - p)) := by ring
    _ ≤ productTotalInfluence
        (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) f.toReal / biasSigma p ^ 2 :=
      hderivLower

/-- Logarithmic ratio adapted to the endpoint `p=1`. -/
noncomputable def endpointThresholdLogRatio (f : BooleanFunction n) (p : ℝ) : ℝ :=
  -Real.log (1 - biasedMinusProbabilityPolynomial f p) +
    (1 / 2 : ℝ) * Real.log (1 - p)

theorem endpointThresholdLogRatio_monotoneOn
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc b : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Ico (1 / 2 : ℝ) 1)
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    MonotoneOn (endpointThresholdLogRatio f) (Set.Icc (1 / 2) b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) b)
  · apply ContinuousOn.add
    · apply ContinuousOn.neg
      apply ContinuousOn.log
        (continuous_const.sub
          (continuous_biasedMinusProbabilityPolynomial f)).continuousOn
      intro p hpSet
      have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨(by linarith [hpSet.1]), hpSet.2.trans_lt hb.2⟩
      exact ne_of_gt (sub_pos.mpr
        (biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo).2)
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
        (continuous_const.sub continuous_id).continuousOn
      intro p hpSet
      have hpLt : p < 1 := hpSet.2.trans_lt hb.2
      exact ne_of_gt (sub_pos.mpr hpLt)
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo (1 / 2 : ℝ) b := by
      simpa [interior_Icc, hb.1.trans_lt hb.2] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(by linarith [hpInterior.1]), hpInterior.2.trans hb.2⟩
    have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo
    unfold endpointThresholdLogRatio
    exact (((((hasDerivAt_const p 1).sub
      (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
        (ne_of_gt (sub_pos.mpr hFIoo.2))).neg).add
          (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).log
            (ne_of_gt (sub_pos.mpr hpIoo.2)) |>.const_mul (1 / 2))).differentiableAt
      |>.differentiableWithinAt
  · intro p hpSet
    have hpInterior : p ∈ Set.Ioo (1 / 2 : ℝ) b := by
      simpa [interior_Icc, hb.1.trans_lt hb.2] using hpSet
    have hpIoo : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(by linarith [hpInterior.1]), hpInterior.2.trans hb.2⟩
    have hFIoo := biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant p hpIoo
    have hraw := (((((hasDerivAt_const p 1).sub
      (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
        (ne_of_gt (sub_pos.mpr hFIoo.2))).neg).add
          (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).log
            (ne_of_gt (sub_pos.mpr hpIoo.2)) |>.const_mul (1 / 2)))
    unfold endpointThresholdLogRatio
    have hfun : (fun q ↦ -Real.log (1 - biasedMinusProbabilityPolynomial f q) +
        (1 / 2 : ℝ) * Real.log (1 - q)) =
      ((-fun q ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
          biasedMinusProbabilityPolynomial f) q)) +
        fun q ↦ (1 / 2 : ℝ) * Real.log
          (((fun _ : ℝ ↦ (1 : ℝ)) - (fun x : ℝ ↦ x)) q)) := by
      rfl
    have hidfun :
        ((-fun q ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
            biasedMinusProbabilityPolynomial f) q)) +
          fun q ↦ (1 / 2 : ℝ) * Real.log
            (((fun _ : ℝ ↦ (1 : ℝ)) - (id : ℝ → ℝ)) q)) =
        ((-fun q ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
            biasedMinusProbabilityPolynomial f) q)) +
          fun q ↦ (1 / 2 : ℝ) * Real.log
            (((fun _ : ℝ ↦ (1 : ℝ)) - (fun x : ℝ ↦ x)) q)) := by
      rfl
    rw [hfun, ← hidfun, hraw.deriv]
    have hbase := deriv_neg_log_one_sub_probability_ge_endpoint
      f hf hnonconstant pc p ⟨hpc.1, hpc.2.trans (by norm_num)⟩ hpIoo
      (hpc.2.le.trans hpInterior.1.le) hcritical
    have htailNe : 1 - biasedMinusProbabilityPolynomial f p ≠ 0 :=
      ne_of_gt (sub_pos.mpr hFIoo.2)
    have hnegLogBase := (((hasDerivAt_const p 1).sub
      (hasDerivAt_biasedMinusProbabilityPolynomial_eq_totalInfluence p hpIoo f hf)).log
        htailNe).neg
    have hnegFun : (fun t ↦ -Real.log
        (1 - biasedMinusProbabilityPolynomial f t)) =
      (-fun t ↦ Real.log (((fun _ : ℝ ↦ (1 : ℝ)) -
        biasedMinusProbabilityPolynomial f) t)) := by rfl
    rw [hnegFun, hnegLogBase.deriv] at hbase
    have hq0 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hpIoo.2)
    change -((0 - productTotalInfluence
      (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - biasedMinusProbabilityPolynomial f p)) ≥
          1 / (2 * (1 - p)) at hbase
    change 0 ≤
      -((0 - productTotalInfluence
          (biasedSignPMF p ⟨hpIoo.1.le, hpIoo.2.le⟩) f.toReal / biasSigma p ^ 2) /
        (1 - biasedMinusProbabilityPolynomial f p)) +
          (1 / 2 : ℝ) * ((0 - 1) / (1 - p))
    have hinv : (0 - 1) / (1 - p) = -(1 / (1 - p)) := by
      field_simp [hq0]
      norm_num
    have hhalf : (1 / 2 : ℝ) * (1 / (1 - p)) = 1 / (2 * (1 - p)) := by
      field_simp [hq0]
    rw [hinv, mul_neg, hhalf]
    exact sub_nonneg.mpr hbase

/-- Exercise 8.29(f): `F(1-delta) ≥ 1 - sqrt(delta/2)`. -/
theorem biasedMinusProbabilityPolynomial_one_sub_ge_one_sub_sqrt
    (f : BooleanFunction n) (hf : Monotone f)
    (hnonconstant : IsNonconstantCubeFunction f)
    (pc delta : ℝ) (hpc : pc ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdelta : delta ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hcritical : biasedMinusProbabilityPolynomial f pc = 1 / 2) :
    1 - Real.sqrt (delta / 2) ≤
      biasedMinusProbabilityPolynomial f (1 - delta) := by
  let b := 1 - delta
  have hb : b ∈ Set.Ico (1 / 2 : ℝ) 1 := by
    constructor <;> dsimp only [b] <;> linarith [hdelta.1, hdelta.2]
  have hmono := endpointThresholdLogRatio_monotoneOn
    f hf hnonconstant pc b hpc hb hcritical
  have hratio := hmono ⟨le_rfl, hb.1⟩ ⟨hb.1, le_rfl⟩ hb.1
  have hhalfIoo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hFhalf := biasedMinusProbabilityPolynomial_mem_Ioo
    f hf hnonconstant (1 / 2) hhalfIoo
  have hFb : biasedMinusProbabilityPolynomial f b ∈ Set.Ioo (0 : ℝ) 1 := by
    apply biasedMinusProbabilityPolynomial_mem_Ioo f hf hnonconstant
    exact ⟨by linarith [hb.1], hb.2⟩
  have hFhalfGe : 1 / 2 ≤ biasedMinusProbabilityPolynomial f (1 / 2) := by
    have hstrict := strictMonoOn_biasedMinusProbabilityPolynomial f hf hnonconstant
    have hval := hstrict.monotoneOn ⟨hpc.1.le, (hpc.2.trans (by norm_num)).le⟩
      ⟨by norm_num, by norm_num⟩ hpc.2.le
    rw [hcritical] at hval
    exact hval
  have hlog : Real.log (1 - biasedMinusProbabilityPolynomial f b) ≤
      Real.log (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.log (2 * delta) := by
    unfold endpointThresholdLogRatio at hratio
    dsimp only [b] at hratio
    have hlogMono : Real.log (1 - biasedMinusProbabilityPolynomial f (1 / 2)) ≤
        Real.log (1 / 2 : ℝ) := by
      exact Real.log_le_log (sub_pos.mpr hFhalf.2) (by linarith [hFhalfGe])
    rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by ring,
      show 1 - (1 - delta) = delta by ring] at hratio
    have hlogMul := Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num)
      (ne_of_gt hdelta.1)
    have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hlogMul, hlogHalf]
    linarith
  have htailPos : 0 < 1 - biasedMinusProbabilityPolynomial f b :=
    sub_pos.mpr hFb.2
  have hsqrtPos : 0 < Real.sqrt (delta / 2) :=
    Real.sqrt_pos.2 (div_pos hdelta.1 (by norm_num))
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log htailPos, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hexp
  have hpow : Real.exp ((1 / 2 : ℝ) * Real.log (2 * delta)) =
      2 * Real.sqrt (delta / 2) := by
    have htwoDelta : 0 ≤ 2 * delta := mul_nonneg (by norm_num) hdelta.1.le
    rw [show (1 / 2 : ℝ) * Real.log (2 * delta) =
        Real.log (2 * delta) / 2 by ring, ← Real.log_sqrt htwoDelta,
      Real.exp_log (Real.sqrt_pos.2 (mul_pos (by norm_num) hdelta.1))]
    have hsqrtMul := Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num) (delta / 2)
    rw [show 2 * delta = 4 * (delta / 2) by ring, hsqrtMul]
    norm_num
  rw [hpow] at hexp
  dsimp only [b] at hexp ⊢
  linarith

/-! ## Exercise 8.30: the composed-majority family -/

/-- The split input representation with two distinguished coordinates and an odd tail. -/
abbrev ComposedMajoritySplitCube (m : ℕ) :=
  (Fin 2 → Sign) × (Fin (2 * m + 1) → Sign)

/-- Three-input majority applied to three explicitly supplied signs. -/
noncomputable def majorityThreeValue (a b c : Sign) : Sign :=
  majority 3 fun i ↦ if i = 0 then a else if i = 1 then b else c

/-- Exercise 8.30's function in its transparent two-block representation. -/
noncomputable def composedMajoritySplit (m : ℕ) :
    ComposedMajoritySplitCube m → Sign :=
  fun x ↦ majorityThreeValue (x.1 0) (x.1 1) (majority (2 * m + 1) x.2)

/-- Canonical reindexing between a `(2 + (2m+1))`-cube and the split representation. -/
def composedMajoritySplitEquiv (m : ℕ) :
    (Fin (2 + (2 * m + 1)) → Sign) ≃ ComposedMajoritySplitCube m where
  toFun x :=
    ⟨fun i ↦ x (finSumFinEquiv (Sum.inl i)),
      fun j ↦ x (finSumFinEquiv (Sum.inr j))⟩
  invFun x := fun i ↦ Sum.elim x.1 x.2 (finSumFinEquiv.symm i)
  left_inv x := by
    funext i
    have hi := finSumFinEquiv.apply_symm_apply i
    generalize hs : finSumFinEquiv.symm i = s at hi ⊢
    cases s with
    | inl a =>
        subst i
        simp
    | inr a =>
        subst i
        simp
  right_inv x := by
    ext i <;> simp

/-- Exercise 8.30's canonical sign-cube function. -/
noncomputable def composedMajority (m : ℕ) : BooleanFunction (2 + (2 * m + 1)) :=
  composedMajoritySplit m ∘ composedMajoritySplitEquiv m

theorem majorityThreeValue_monotone :
    Monotone fun x : Fin 3 → Sign ↦ majority 3 x := majority_monotone 3

theorem composedMajority_monotone (m : ℕ) : Monotone (composedMajority m) := by
  intro x y hxy
  apply majority_monotone 3
  intro i
  fin_cases i
  · exact hxy _
  · exact hxy _
  · apply majority_monotone (2 * m + 1)
    intro j
    exact hxy _

theorem composedMajority_isNonconstant (m : ℕ) :
    IsNonconstantCubeFunction (composedMajority m) := by
  refine ⟨(fun _ ↦ -1), (fun _ ↦ 1), ?_⟩
  have htail := majority_unanimous (2 * m + 1) (by omega)
  have hthree := majority_unanimous 3 (by norm_num)
  change majorityThreeValue (-1) (-1) (majority (2 * m + 1) (fun _ ↦ -1)) ≠
    majorityThreeValue 1 1 (majority (2 * m + 1) (fun _ ↦ 1))
  rw [htail.1, htail.2]
  unfold majorityThreeValue
  have hneg : (fun i : Fin 3 ↦ if i = 0 then (-1 : Sign) else
      if i = 1 then -1 else -1) = fun _ ↦ (-1 : Sign) := by
    funext i
    fin_cases i <;> simp
  have hpos : (fun i : Fin 3 ↦ if i = 0 then (1 : Sign) else
      if i = 1 then 1 else 1) = fun _ ↦ (1 : Sign) := by
    funext i
    fin_cases i <;> simp
  rw [hneg, hpos, hthree.1, hthree.2]
  norm_num

/-- The three-input majority truth indicator. -/
theorem majorityThreeValue_neg_indicator
    (a b c : Sign) :
    (if majorityThreeValue a b c = -1 then (1 : ℝ) else 0) =
      (if a = -1 then 1 else 0) * (if b = -1 then 1 else 0) +
      (if a = -1 then 1 else 0) * (if c = -1 then 1 else 0) +
      (if b = -1 then 1 else 0) * (if c = -1 then 1 else 0) -
      2 * (if a = -1 then 1 else 0) * (if b = -1 then 1 else 0) *
        (if c = -1 then 1 else 0) := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;>
        norm_num [majorityThreeValue, majority, thresholdSign, Fin.sum_univ_succ,
          show (2 : Fin 3) ≠ 1 by decide]

/-- Independent biased laws for the distinguished head and odd tail. -/
noncomputable def composedMajoritySplitPMF
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    PMF (ComposedMajoritySplitCube m) :=
  (productProbabilityPMF (biasedSignPMF p hp) 2).bind fun head ↦
    (productProbabilityPMF (biasedSignPMF p hp) (2 * m + 1)).map fun tail ↦
      (head, tail)

theorem composedMajoritySplitPMF_apply
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x : ComposedMajoritySplitCube m) :
    composedMajoritySplitPMF m p hp x =
      productProbabilityPMF (biasedSignPMF p hp) 2 x.1 *
        productProbabilityPMF (biasedSignPMF p hp) (2 * m + 1) x.2 := by
  classical
  unfold composedMajoritySplitPMF
  rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single x.1]
  · rw [PMF.map_apply, tsum_fintype]
    rw [Finset.sum_eq_single x.2]
    · simp
    · intro tail _ htail
      rw [if_neg]
      intro hpair
      exact htail (congrArg Prod.snd hpair.symm)
    · simp
  · intro head _ hhead
    rw [PMF.map_apply, tsum_fintype]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro tail _
    rw [if_neg]
    intro hpair
    exact hhead (congrArg Prod.fst hpair.symm)
  · simp

/-- The canonical biased cube transported to the split representation. -/
theorem productProbabilityPMF_map_composedMajoritySplitEquiv
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (productProbabilityPMF (biasedSignPMF p hp) (2 + (2 * m + 1))).map
        (composedMajoritySplitEquiv m) = composedMajoritySplitPMF m p hp := by
  classical
  apply PMF.ext
  intro x
  rw [pmf_map_equiv_apply, composedMajoritySplitPMF_apply,
    productProbabilityPMF_apply, productProbabilityPMF_apply,
    productProbabilityPMF_apply]
  have hprod := Fintype.prod_sum_type (fun s : Fin 2 ⊕ Fin (2 * m + 1) ↦
    biasedSignPMF p hp ((composedMajoritySplitEquiv m).symm x (finSumFinEquiv s)))
  simpa [composedMajoritySplitEquiv] using
    (finSumFinEquiv.prod_comp
      (fun i ↦ biasedSignPMF p hp ((composedMajoritySplitEquiv m).symm x i))).symm.trans hprod

/-- Probability that a split composed majority is true (`-1`). -/
noncomputable def composedMajoritySplitProbability
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
  pmfExpectation (composedMajoritySplitPMF m p hp) fun x ↦
    if composedMajoritySplit m x = -1 then 1 else 0

theorem composedMajoritySplitProbability_eq_biasedMinusProbability
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    composedMajoritySplitProbability m p hp =
      biasedMinusProbability p hp (composedMajority m) := by
  unfold composedMajoritySplitProbability biasedMinusProbability productMean
  rw [← productProbabilityPMF_map_composedMajoritySplitEquiv,
    pmfExpectation_map]
  rfl

theorem pmfExpectation_biasedSignPMF_negIndicator
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ if x = -1 then (1 : ℝ) else 0) = p := by
  rw [pmfExpectation_biasedSignPMF p hp]
  norm_num

private theorem productMean_headIndicator
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x : Fin 2 → Sign ↦ if x i = -1 then (1 : ℝ) else 0) = p := by
  let q : Fin 2 → Sign → ℝ := fun j x ↦
    if j = i then (if x = -1 then 1 else 0) else 1
  have hpoint (x : Fin 2 → Sign) :
      (if x i = -1 then (1 : ℝ) else 0) = ∏ j, q j (x j) := by
    rw [Finset.prod_eq_single i]
    · simp [q]
    · intro j _ hji
      simp [q, hji]
    · simp
  unfold productMean productProbabilityPMF
  rw [show (fun x : Fin 2 → Sign ↦ if x i = -1 then (1 : ℝ) else 0) =
      fun x ↦ ∏ j, q j (x j) by funext x; exact hpoint x,
    pmfExpectation_independentProductPMF_prod]
  rw [Finset.prod_eq_single i]
  · simp only [q]
    exact pmfExpectation_biasedSignPMF_negIndicator p hp
  · intro j _ hji
    simp [q, hji, pmfExpectation_const_one]
  · simp

private theorem productMean_headIndicator_mul
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    productMean (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x : Fin 2 → Sign ↦
        (if x 0 = -1 then (1 : ℝ) else 0) *
          (if x 1 = -1 then (1 : ℝ) else 0)) = p ^ 2 := by
  let q : Fin 2 → Sign → ℝ := fun _ x ↦ if x = -1 then 1 else 0
  have hpoint (x : Fin 2 → Sign) :
      (if x 0 = -1 then (1 : ℝ) else 0) *
        (if x 1 = -1 then (1 : ℝ) else 0) = ∏ j, q j (x j) := by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
    simp [q, mul_comm]
  unfold productMean productProbabilityPMF
  rw [show (fun x : Fin 2 → Sign ↦
      (if x 0 = -1 then (1 : ℝ) else 0) *
        (if x 1 = -1 then (1 : ℝ) else 0)) =
      fun x ↦ ∏ j, q j (x j) by funext x; exact hpoint x,
    pmfExpectation_independentProductPMF_prod]
  simp_rw [show ∀ j : Fin 2, pmfExpectation
      (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩) (q j) = p by
    intro j
    change pmfExpectation (biasedSignPMF p ⟨hp.1.le, hp.2.le⟩)
      (fun x ↦ if x = -1 then (1 : ℝ) else 0) = p
    exact pmfExpectation_biasedSignPMF_negIndicator p hp]
  simp

/-- Exercise 8.30's exact finite true-probability curve. -/
theorem composedMajority_probability_formula
    (m : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    biasedMinusProbabilityPolynomial (composedMajority m) p =
      p ^ 2 + 2 * p * (1 - p) *
        biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p := by
  let law := biasedSignPMF p ⟨hp.1.le, hp.2.le⟩
  let tailLaw := productProbabilityPMF law (2 * m + 1)
  let tailProbability := biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p
  have htail : pmfExpectation tailLaw
      (fun tail ↦ if majority (2 * m + 1) tail = -1 then (1 : ℝ) else 0) =
      tailProbability := by
    dsimp only [tailProbability, tailLaw, law]
    rw [biasedMinusProbabilityPolynomial_eq p ⟨hp.1.le, hp.2.le⟩]
    rfl
  have hinner (head : Fin 2 → Sign) :
      pmfExpectation tailLaw (fun tail ↦
        if composedMajoritySplit m (head, tail) = -1 then (1 : ℝ) else 0) =
      (if head 0 = -1 then (1 : ℝ) else 0) *
          (if head 1 = -1 then (1 : ℝ) else 0) +
        ((if head 0 = -1 then (1 : ℝ) else 0) +
          (if head 1 = -1 then (1 : ℝ) else 0) -
          2 * (if head 0 = -1 then (1 : ℝ) else 0) *
            (if head 1 = -1 then (1 : ℝ) else 0)) * tailProbability := by
    rw [show (fun tail ↦
        if composedMajoritySplit m (head, tail) = -1 then (1 : ℝ) else 0) =
      fun tail ↦
        let A : ℝ := if head 0 = -1 then 1 else 0
        let B : ℝ := if head 1 = -1 then 1 else 0
        let C : ℝ := if majority (2 * m + 1) tail = -1 then 1 else 0
        A * B + A * C + B * C - 2 * A * B * C by
      funext tail
      exact majorityThreeValue_neg_indicator _ _ _]
    simp only
    rw [show (fun tail ↦
        (if head 0 = -1 then (1 : ℝ) else 0) *
            (if head 1 = -1 then (1 : ℝ) else 0) +
          (if head 0 = -1 then (1 : ℝ) else 0) *
            (if majority (2 * m + 1) tail = -1 then 1 else 0) +
          (if head 1 = -1 then (1 : ℝ) else 0) *
            (if majority (2 * m + 1) tail = -1 then 1 else 0) -
          2 * (if head 0 = -1 then (1 : ℝ) else 0) *
            (if head 1 = -1 then (1 : ℝ) else 0) *
            (if majority (2 * m + 1) tail = -1 then 1 else 0)) =
      (fun _ ↦ (if head 0 = -1 then (1 : ℝ) else 0) *
          (if head 1 = -1 then (1 : ℝ) else 0)) +
        ((if head 0 = -1 then (1 : ℝ) else 0) +
          (if head 1 = -1 then (1 : ℝ) else 0) -
          2 * (if head 0 = -1 then (1 : ℝ) else 0) *
            (if head 1 = -1 then (1 : ℝ) else 0)) •
          (fun tail ↦ if majority (2 * m + 1) tail = -1 then 1 else 0) by
      funext tail
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring,
      pmfExpectation_add_fun, pmfExpectation_const, pmfExpectation_smul_fun, htail]
  rw [biasedMinusProbabilityPolynomial_eq p ⟨hp.1.le, hp.2.le⟩,
    ← composedMajoritySplitProbability_eq_biasedMinusProbability]
  unfold composedMajoritySplitProbability composedMajoritySplitPMF
  rw [pmfExpectation_bind]
  let headLaw := productProbabilityPMF law 2
  simp_rw [pmfExpectation_map]
  change pmfExpectation headLaw (fun head ↦ pmfExpectation tailLaw (fun tail ↦
    if composedMajoritySplit m (head, tail) = -1 then (1 : ℝ) else 0)) = _
  simp_rw [hinner]
  have hA : pmfExpectation headLaw
      (fun head ↦ if head 0 = -1 then (1 : ℝ) else 0) = p := by
    dsimp only [headLaw, law]
    exact productMean_headIndicator p hp 0
  have hB : pmfExpectation headLaw
      (fun head ↦ if head 1 = -1 then (1 : ℝ) else 0) = p := by
    dsimp only [headLaw, law]
    exact productMean_headIndicator p hp 1
  have hAB : pmfExpectation headLaw
      (fun head ↦ (if head 0 = -1 then (1 : ℝ) else 0) *
        (if head 1 = -1 then (1 : ℝ) else 0)) = p ^ 2 := by
    dsimp only [headLaw, law]
    exact productMean_headIndicator_mul p hp
  rw [show (fun head : Fin 2 → Sign ↦
      (if head 0 = -1 then (1 : ℝ) else 0) *
          (if head 1 = -1 then (1 : ℝ) else 0) +
        ((if head 0 = -1 then (1 : ℝ) else 0) +
          (if head 1 = -1 then (1 : ℝ) else 0) -
          2 * (if head 0 = -1 then (1 : ℝ) else 0) *
            (if head 1 = -1 then (1 : ℝ) else 0)) * tailProbability) =
      (fun head : Fin 2 → Sign ↦ (if head 0 = -1 then (1 : ℝ) else 0) *
        (if head 1 = -1 then (1 : ℝ) else 0)) +
      tailProbability •
        ((fun head ↦ if head 0 = -1 then (1 : ℝ) else 0) +
        (fun head ↦ if head 1 = -1 then (1 : ℝ) else 0) -
        (2 : ℝ) • (fun head ↦ (if head 0 = -1 then (1 : ℝ) else 0) *
          (if head 1 = -1 then (1 : ℝ) else 0))) by
    funext head
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring,
    pmfExpectation_add_fun, pmfExpectation_smul_fun, pmfExpectation_sub_general,
    pmfExpectation_add_fun, pmfExpectation_smul_fun,
    hAB, hA, hB]
  dsimp only [tailProbability, law, headLaw]
  ring

/-- The explicit Hoeffding error used for fixed-bias majority limits. -/
noncomputable def fixedBiasMajorityError (d : ℝ) (m : ℕ) : ℝ :=
  2 * Real.exp ((-4 * d ^ 2) * (m : ℝ))

theorem tendsto_fixedBiasMajorityError_zero
    (d : ℝ) (hd : 0 < d) :
    Tendsto (fixedBiasMajorityError d) atTop (nhds 0) := by
  have hcoef : (-4 * d ^ 2 : ℝ) < 0 := by nlinarith [sq_pos_of_pos hd]
  have hinner : Tendsto (fun m : ℕ ↦ (-4 * d ^ 2 : ℝ) * m) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hcoef
  have hexp := Real.tendsto_exp_comp_nhds_zero.mpr hinner
  have hmul := hexp.const_mul (2 : ℝ)
  have hmul0 : Tendsto (fun m : ℕ ↦ 2 * Real.exp ((-4 * d ^ 2) * (m : ℝ)))
      atTop (nhds 0) := by simpa using hmul
  apply hmul0.congr'
  exact Eventually.of_forall fun m ↦ by
    unfold fixedBiasMajorityError
    rfl

/-- Fixed bias below `1/2`: odd majority tends to false (`0` true-probability). -/
theorem tendsto_biasedMinusProbabilityPolynomial_majority_odd_of_lt_half
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun m ↦ biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p)
      atTop (nhds 0) := by
  let d := 1 / 2 - p
  have hd : 0 < d := sub_pos.mpr hp.2
  apply squeeze_zero (g := fixedBiasMajorityError d)
  · intro m
    exact (biasedMinusProbabilityPolynomial_mem_Ioo
      (majority (2 * m + 1)) (majority_monotone _) (majority_odd_isNonconstant m) p
      ⟨hp.1, hp.2.trans (by norm_num)⟩).1.le
  · intro m
    have hN : 0 < Real.sqrt (2 * m + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
    let C := d * Real.sqrt (2 * m + 1 : ℝ)
    have hC : 0 ≤ C := mul_nonneg hd.le hN.le
    have hvalid : C / Real.sqrt (2 * m + 1 : ℝ) ≤ 1 / 2 := by
      dsimp only [C]
      field_simp [ne_of_gt hN]
      dsimp only [d]
      linarith [hp.1]
    have hbound := biasedMinusProbability_majority_lower_le_two_mul_exp m C hC hvalid
    have hpEq : 1 / 2 - C / Real.sqrt (2 * m + 1 : ℝ) = p := by
      dsimp only [C, d]
      field_simp [ne_of_gt hN]
      ring
    have hbound' : biasedMinusProbability p
        ⟨hp.1.le, (hp.2.trans (by norm_num)).le⟩ (majority (2 * m + 1)) ≤
          2 * Real.exp (-(2 * C ^ 2)) := by
      simpa only [hpEq] using hbound
    rw [← biasedMinusProbabilityPolynomial_eq p
      ⟨hp.1.le, (hp.2.trans (by norm_num)).le⟩] at hbound'
    have herr : 2 * Real.exp (-(2 * C ^ 2)) ≤ fixedBiasMajorityError d m := by
      unfold fixedBiasMajorityError
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m + 1)]
      nlinarith [sq_nonneg d]
    exact hbound'.trans herr
  · exact tendsto_fixedBiasMajorityError_zero d hd

/-- Fixed bias above `1/2`: odd majority tends to true (`1`). -/
theorem tendsto_biasedMinusProbabilityPolynomial_majority_odd_of_half_lt
    (p : ℝ) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun m ↦ biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p)
      atTop (nhds 1) := by
  let d := p - 1 / 2
  have hd : 0 < d := sub_pos.mpr hp.1
  have hcompl : Tendsto
      (fun m ↦ 1 - biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p)
      atTop (nhds 0) := by
    apply squeeze_zero (g := fixedBiasMajorityError d)
    · intro m
      exact sub_nonneg.mpr (biasedMinusProbabilityPolynomial_mem_Ioo
        (majority (2 * m + 1)) (majority_monotone _) (majority_odd_isNonconstant m) p
        ⟨by linarith [hp.1], hp.2⟩).2.le
    · intro m
      have hN : 0 < Real.sqrt (2 * m + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
      let C := d * Real.sqrt (2 * m + 1 : ℝ)
      have hC : 0 ≤ C := mul_nonneg hd.le hN.le
      have hvalid : C / Real.sqrt (2 * m + 1 : ℝ) ≤ 1 / 2 := by
        dsimp only [C]
        field_simp [ne_of_gt hN]
        dsimp only [d]
        linarith [hp.2]
      have hbound := one_sub_two_mul_exp_le_biasedMinusProbability_majority_upper
        m C hC hvalid
      have hpEq : 1 / 2 + C / Real.sqrt (2 * m + 1 : ℝ) = p := by
        dsimp only [C, d]
        field_simp [ne_of_gt hN]
        ring
      have hbound' : 1 - 2 * Real.exp (-(2 * C ^ 2)) ≤
          biasedMinusProbability p ⟨(by linarith [hp.1]), hp.2.le⟩
            (majority (2 * m + 1)) := by
        simpa only [hpEq] using hbound
      rw [← biasedMinusProbabilityPolynomial_eq p
        ⟨(by linarith [hp.1]), hp.2.le⟩] at hbound'
      have herr : 2 * Real.exp (-(2 * C ^ 2)) ≤ fixedBiasMajorityError d m := by
        unfold fixedBiasMajorityError
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        dsimp only [C]
        rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m + 1)]
        nlinarith [sq_nonneg d]
      have : 1 - biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p ≤
          fixedBiasMajorityError d m := by
        have hfirst : 1 - biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p ≤
            2 * Real.exp (-(2 * C ^ 2)) := by linarith [hbound']
        exact hfirst.trans herr
      exact this
    · exact tendsto_fixedBiasMajorityError_zero d hd
  simpa using hcompl.const_sub 1

/-- Exercise 8.30(b), lower branch of the limiting probability curve. -/
theorem tendsto_composedMajority_probability_of_lt_half
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun m ↦ biasedMinusProbabilityPolynomial (composedMajority m) p)
      atTop (nhds (p ^ 2)) := by
  have htail := tendsto_biasedMinusProbabilityPolynomial_majority_odd_of_lt_half p hp
  have hformula : (fun m ↦ biasedMinusProbabilityPolynomial (composedMajority m) p) =
      fun m ↦ p ^ 2 + 2 * p * (1 - p) *
        biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p := by
    funext m
    exact composedMajority_probability_formula m p ⟨hp.1, hp.2.trans (by norm_num)⟩
  rw [hformula]
  have h := Filter.Tendsto.const_add (p ^ 2)
    (htail.const_mul (2 * p * (1 - p)))
  simpa only [mul_zero, add_zero] using h

/-- Exercise 8.30(b), upper branch of the limiting probability curve. -/
theorem tendsto_composedMajority_probability_of_half_lt
    (p : ℝ) (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Tendsto (fun m ↦ biasedMinusProbabilityPolynomial (composedMajority m) p)
      atTop (nhds (1 - (1 - p) ^ 2)) := by
  have htail := tendsto_biasedMinusProbabilityPolynomial_majority_odd_of_half_lt p hp
  have hformula : (fun m ↦ biasedMinusProbabilityPolynomial (composedMajority m) p) =
      fun m ↦ p ^ 2 + 2 * p * (1 - p) *
        biasedMinusProbabilityPolynomial (majority (2 * m + 1)) p := by
    funext m
    exact composedMajority_probability_formula m p ⟨by linarith [hp.1], hp.2⟩
  rw [hformula]
  have h := Filter.Tendsto.const_add (p ^ 2)
    (htail.const_mul (2 * p * (1 - p)))
  have hlimit : p ^ 2 + 2 * p * (1 - p) * 1 = 1 - (1 - p) ^ 2 := by ring
  rw [← hlimit]
  exact h

/-- The composed-majority curve is exactly balanced at `p=1/2`. -/
theorem composedMajority_probability_one_half (m : ℕ) :
    biasedMinusProbabilityPolynomial (composedMajority m) (1 / 2) = 1 / 2 := by
  rw [composedMajority_probability_formula m (1 / 2) (by constructor <;> norm_num),
    biasedMinusProbabilityPolynomial_majority_one_half]
  norm_num

/-- Exercise 8.30(a): the critical probability is `1/2`. -/
theorem criticalProbability_composedMajority (m : ℕ) :
    criticalProbability (composedMajority m) (composedMajority_monotone m)
      (composedMajority_isNonconstant m) = 1 / 2 := by
  apply (strictMonoOn_biasedMinusProbabilityPolynomial
    (composedMajority m) (composedMajority_monotone m)
      (composedMajority_isNonconstant m)).injOn
    ⟨(criticalProbability_mem_Ioo _ _ _).1.le,
      (criticalProbability_mem_Ioo _ _ _).2.le⟩ (by constructor <;> norm_num)
  rw [biasedMinusProbabilityPolynomial_criticalProbability,
    composedMajority_probability_one_half]

end FABL
