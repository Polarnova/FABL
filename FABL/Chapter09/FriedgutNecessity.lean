/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.Friedgut
import Mathlib.Data.Fintype.EquivFin

/-!
# Necessity of exponential junta size

Book item: Exercise 9.26.

The book suggests the Tribes construction from Exercise 4.15.  This module proves the same sharp
necessity conclusion with the finite addressing function, whose argument is particularly direct:
its total influence is at most `m+1`, while every junta on at most `2^(m-1)` coordinates has
distance at least `1/4`.  Thus the number of junta coordinates required at fixed error is
exponential in total influence.
-/

open Finset Set Function
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-- A fixed enumeration of the `2^m` possible address strings. -/
noncomputable def addressingAddressEquiv (m : ℕ) :
    SignCube m ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Sign])

/-- Split an addressing input into its address and data-table parts. -/
noncomputable def addressingInputEquiv (m : ℕ) :
    SignCube (m + 2 ^ m) ≃ (SignCube m × (Fin (2 ^ m) → Sign)) :=
  (Equiv.piCongrLeft (fun _ : Fin m ⊕ Fin (2 ^ m) ↦ Sign)
      (finSumFinEquiv (m := m) (n := 2 ^ m)).symm).trans
    (Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (2 ^ m) ↦ Sign))

/-- The addressing Boolean function: return the data bit selected by the address. -/
noncomputable def addressingFunction (m : ℕ) : BooleanFunction (m + 2 ^ m) :=
  fun x ↦
    let parts := addressingInputEquiv m x
    parts.2 (addressingAddressEquiv m parts.1)

/-- Embed an address coordinate into the full input. -/
def addressingAddressCoordinate (m : ℕ) (i : Fin m) : Fin (m + 2 ^ m) :=
  finSumFinEquiv (Sum.inl i)

/-- Embed a data-table coordinate into the full input. -/
def addressingDataCoordinate (m : ℕ) (j : Fin (2 ^ m)) : Fin (m + 2 ^ m) :=
  finSumFinEquiv (Sum.inr j)

/-- Coordinate evaluation on the address part of `addressingInputEquiv`. -/
theorem addressingInputEquiv_addressCoordinate (m : ℕ)
    (x : SignCube (m + 2 ^ m)) (i : Fin m) :
    (addressingInputEquiv m x).1 i = x (addressingAddressCoordinate m i) := by
  have h := Equiv.piCongrLeft_apply_apply
    (P := fun _ : Fin m ⊕ Fin (2 ^ m) ↦ Sign)
    (e := (finSumFinEquiv (m := m) (n := 2 ^ m)).symm)
    x (addressingAddressCoordinate m i)
  simpa [addressingInputEquiv, addressingAddressCoordinate] using h

/-- Coordinate evaluation on the data part of `addressingInputEquiv`. -/
theorem addressingInputEquiv_dataCoordinate (m : ℕ)
    (x : SignCube (m + 2 ^ m)) (j : Fin (2 ^ m)) :
    (addressingInputEquiv m x).2 j = x (addressingDataCoordinate m j) := by
  have h := Equiv.piCongrLeft_apply_apply
    (P := fun _ : Fin m ⊕ Fin (2 ^ m) ↦ Sign)
    (e := (finSumFinEquiv (m := m) (n := 2 ^ m)).symm)
    x (addressingDataCoordinate m j)
  simpa [addressingInputEquiv, addressingDataCoordinate] using h

/-- The full coordinate of the data bit selected by an input's address. -/
noncomputable def addressingSelectedCoordinate (m : ℕ)
    (x : SignCube (m + 2 ^ m)) : Fin (m + 2 ^ m) :=
  addressingDataCoordinate m (addressingAddressEquiv m (addressingInputEquiv m x).1)

/-- Flipping the selected data bit leaves the address part unchanged. -/
theorem addressingInputEquiv_first_flip_selected (m : ℕ)
    (x : SignCube (m + 2 ^ m)) :
    (addressingInputEquiv m
      (flipCoordinate x (addressingSelectedCoordinate m x))).1 =
        (addressingInputEquiv m x).1 := by
  funext i
  rw [addressingInputEquiv_addressCoordinate, addressingInputEquiv_addressCoordinate]
  have hne : addressingAddressCoordinate m i ≠ addressingSelectedCoordinate m x := by
    intro h
    have h' := (finSumFinEquiv (m := m) (n := 2 ^ m)).injective h
    change Sum.inl i = Sum.inr _ at h'
    contradiction
  rw [flipCoordinate, setCoordinate_apply_of_ne x hne]

/-- The selected coordinate is unchanged when that data bit is flipped. -/
theorem addressingSelectedCoordinate_flip (m : ℕ)
    (x : SignCube (m + 2 ^ m)) :
    addressingSelectedCoordinate m (flipCoordinate x (addressingSelectedCoordinate m x)) =
      addressingSelectedCoordinate m x := by
  unfold addressingSelectedCoordinate
  apply congrArg (addressingDataCoordinate m)
  apply congrArg (addressingAddressEquiv m)
  exact addressingInputEquiv_first_flip_selected m x

/-- Flipping the selected data bit negates the addressing function. -/
theorem addressingFunction_flip_selected (m : ℕ)
    (x : SignCube (m + 2 ^ m)) :
    addressingFunction m (flipCoordinate x (addressingSelectedCoordinate m x)) =
      -addressingFunction m x := by
  unfold addressingFunction
  change (addressingInputEquiv m
      (flipCoordinate x (addressingSelectedCoordinate m x))).2
        (addressingAddressEquiv m
          (addressingInputEquiv m
            (flipCoordinate x (addressingSelectedCoordinate m x))).1) =
    -(addressingInputEquiv m x).2
        (addressingAddressEquiv m (addressingInputEquiv m x).1)
  rw [addressingInputEquiv_first_flip_selected]
  rw [addressingInputEquiv_dataCoordinate, addressingInputEquiv_dataCoordinate]
  unfold flipCoordinate setCoordinate addressingSelectedCoordinate addressingDataCoordinate
  simp [Function.update]

/-- Flipping any data bit leaves the address part unchanged. -/
theorem addressingInputEquiv_first_flip_data (m : ℕ)
    (x : SignCube (m + 2 ^ m)) (j : Fin (2 ^ m)) :
    (addressingInputEquiv m (flipCoordinate x (addressingDataCoordinate m j))).1 =
      (addressingInputEquiv m x).1 := by
  funext i
  rw [addressingInputEquiv_addressCoordinate, addressingInputEquiv_addressCoordinate]
  have hne : addressingAddressCoordinate m i ≠ addressingDataCoordinate m j := by
    intro h
    have h' := (finSumFinEquiv (m := m) (n := 2 ^ m)).injective h
    change Sum.inl i = Sum.inr j at h'
    contradiction
  rw [flipCoordinate, setCoordinate_apply_of_ne x hne]

/-- Flipping a nonselected data bit leaves the addressing output unchanged. -/
theorem addressingFunction_flip_data_of_ne (m : ℕ)
    (x : SignCube (m + 2 ^ m)) (j : Fin (2 ^ m))
    (hj : j ≠ addressingAddressEquiv m (addressingInputEquiv m x).1) :
    addressingFunction m (flipCoordinate x (addressingDataCoordinate m j)) =
      addressingFunction m x := by
  unfold addressingFunction
  change (addressingInputEquiv m (flipCoordinate x (addressingDataCoordinate m j))).2
      (addressingAddressEquiv m
        (addressingInputEquiv m (flipCoordinate x (addressingDataCoordinate m j))).1) =
    (addressingInputEquiv m x).2
      (addressingAddressEquiv m (addressingInputEquiv m x).1)
  rw [addressingInputEquiv_first_flip_data]
  rw [addressingInputEquiv_dataCoordinate, addressingInputEquiv_dataCoordinate]
  have hne : addressingDataCoordinate m
      (addressingAddressEquiv m (addressingInputEquiv m x).1) ≠
        addressingDataCoordinate m j := by
    intro h
    have h' := (finSumFinEquiv (m := m) (n := 2 ^ m)).injective h
    exact hj (Sum.inr_injective h').symm
  rw [flipCoordinate, setCoordinate_apply_of_ne x hne]

/-- The address coordinates together with the currently selected data coordinate. -/
noncomputable def addressingRelevantCoordinates (m : ℕ)
    (x : SignCube (m + 2 ^ m)) : Finset (Fin (m + 2 ^ m)) :=
  insert (addressingSelectedCoordinate m x)
    (Finset.univ.image (addressingAddressCoordinate m))

/-- Every pivotal addressing coordinate is in the explicit relevant-coordinate set. -/
theorem isPivotal_addressingFunction_mem_relevant (m : ℕ)
    (x : SignCube (m + 2 ^ m)) (i : Fin (m + 2 ^ m))
    (hi : IsPivotal (addressingFunction m) i x) :
    i ∈ addressingRelevantCoordinates m x := by
  cases hz : (finSumFinEquiv (m := m) (n := 2 ^ m)).symm i with
  | inl a =>
    have hiEq : i = addressingAddressCoordinate m a := by
      have h := congrArg (finSumFinEquiv (m := m) (n := 2 ^ m)) hz
      simpa [addressingAddressCoordinate] using h
    rw [hiEq]
    simp [addressingRelevantCoordinates]
  | inr j =>
    have hiEq : i = addressingDataCoordinate m j := by
      have h := congrArg (finSumFinEquiv (m := m) (n := 2 ^ m)) hz
      simpa [addressingDataCoordinate] using h
    subst i
    by_cases hj : j = addressingAddressEquiv m (addressingInputEquiv m x).1
    · apply Finset.mem_insert.mpr
      left
      unfold addressingSelectedCoordinate
      rw [hj]
    · exact (hi (addressingFunction_flip_data_of_ne m x j hj).symm).elim

/-- The relevant-coordinate set has at most `m+1` elements. -/
theorem card_addressingRelevantCoordinates_le (m : ℕ)
    (x : SignCube (m + 2 ^ m)) :
    (addressingRelevantCoordinates m x).card ≤ m + 1 := by
  unfold addressingRelevantCoordinates
  calc
    (insert (addressingSelectedCoordinate m x)
        (Finset.univ.image (addressingAddressCoordinate m))).card ≤
        (Finset.univ.image (addressingAddressCoordinate m)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ m + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j h
        have h' := (finSumFinEquiv (m := m) (n := 2 ^ m)).injective h
        exact Sum.inl_injective h'

/-- Pointwise sensitivity of the addressing function is at most `m+1`. -/
theorem sensitivity_addressingFunction_le (m : ℕ)
    (x : SignCube (m + 2 ^ m)) :
    sensitivity (addressingFunction m) x ≤ m + 1 := by
  classical
  unfold sensitivity
  apply (Finset.card_le_card ?_).trans (card_addressingRelevantCoordinates_le m x)
  intro i hi
  exact isPivotal_addressingFunction_mem_relevant m x i (Finset.mem_filter.mp hi).2

/-- The addressing function has total influence at most `m+1`. -/
theorem totalInfluence_addressingFunction_le (m : ℕ) :
    totalInfluence (addressingFunction m).toReal ≤ m + 1 := by
  classical
  rw [totalInfluence_toReal_eq_expect_sensitivity]
  calc
    (𝔼 x : SignCube (m + 2 ^ m), (sensitivity (addressingFunction m) x : ℝ)) ≤
        𝔼 _x : SignCube (m + 2 ^ m), ((m + 1 : ℕ) : ℝ) := by
      apply Finset.expect_le_expect
      intro x _
      exact_mod_cast sensitivity_addressingFunction_le m x
    _ = m + 1 := by simp

/-- The involution that flips the currently selected data bit. -/
noncomputable def addressingFlipEquiv (m : ℕ) :
    SignCube (m + 2 ^ m) ≃ SignCube (m + 2 ^ m) where
  toFun x := flipCoordinate x (addressingSelectedCoordinate m x)
  invFun x := flipCoordinate x (addressingSelectedCoordinate m x)
  left_inv x := by
    change flipCoordinate (flipCoordinate x (addressingSelectedCoordinate m x))
      (addressingSelectedCoordinate m
        (flipCoordinate x (addressingSelectedCoordinate m x))) = x
    rw [addressingSelectedCoordinate_flip, flipCoordinate_flipCoordinate]
  right_inv x := by
    change flipCoordinate (flipCoordinate x (addressingSelectedCoordinate m x))
      (addressingSelectedCoordinate m
        (flipCoordinate x (addressingSelectedCoordinate m x))) = x
    rw [addressingSelectedCoordinate_flip, flipCoordinate_flipCoordinate]

/-- Evaluation rule for `addressingFlipEquiv`. -/
theorem addressingFlipEquiv_apply (m : ℕ) (x : SignCube (m + 2 ^ m)) :
    addressingFlipEquiv m x = flipCoordinate x (addressingSelectedCoordinate m x) :=
  rfl

/-- A function depending on `J` is unchanged by the addressing flip whenever the selected data
coordinate lies outside `J`. -/
theorem eq_addressingFlip_of_dependsOn
    (m : ℕ) (J : Finset (Fin (m + 2 ^ m)))
    (g : BooleanFunction (m + 2 ^ m)) (hg : DependsOn g (J : Set _))
    (x : SignCube (m + 2 ^ m)) (hx : addressingSelectedCoordinate m x ∉ J) :
    g (addressingFlipEquiv m x) = g x := by
  apply hg
  intro i hi
  rw [addressingFlipEquiv_apply, flipCoordinate, setCoordinate_apply_of_ne]
  exact fun h ↦ hx (h ▸ hi)

/-- Indicator that two Boolean functions disagree at an input. -/
noncomputable def addressingErrorIndicator
    {N : ℕ} (f g : BooleanFunction N) (x : SignCube N) : ℝ :=
  if f x ≠ g x then 1 else 0

/-- On the selected-outside event, at least one point in an addressing-flip pair is an error. -/
theorem one_le_addressingErrorIndicator_add_flip
    (m : ℕ) (J : Finset (Fin (m + 2 ^ m)))
    (g : BooleanFunction (m + 2 ^ m)) (hg : DependsOn g (J : Set _))
    (x : SignCube (m + 2 ^ m)) (hx : addressingSelectedCoordinate m x ∉ J) :
    1 ≤ addressingErrorIndicator (addressingFunction m) g x +
      addressingErrorIndicator (addressingFunction m) g (addressingFlipEquiv m x) := by
  have hflipF : addressingFunction m (addressingFlipEquiv m x) =
      -addressingFunction m x := by
    rw [addressingFlipEquiv_apply, addressingFunction_flip_selected]
  have hflipG := eq_addressingFlip_of_dependsOn m J g hg x hx
  unfold addressingErrorIndicator
  by_cases hfg : addressingFunction m x = g x
  · rw [if_neg (not_ne_iff.mpr hfg)]
    rw [if_pos]
    · norm_num
    · rw [hflipF, hflipG, ← hfg]
      intro h
      rcases Int.units_eq_one_or (addressingFunction m x) with hv | hv <;>
        simp [hv] at h
  · rw [if_pos hfg]
    split <;> norm_num

/-- The addressing flip preserves the total number of errors. -/
theorem sum_addressingErrorIndicator_flip
    (m : ℕ) (g : BooleanFunction (m + 2 ^ m)) :
    (∑ x, addressingErrorIndicator (addressingFunction m) g (addressingFlipEquiv m x)) =
      ∑ x, addressingErrorIndicator (addressingFunction m) g x := by
  exact Fintype.sum_equiv (addressingFlipEquiv m) _ _ fun _ ↦ rfl

/-- Pairing by the addressing flip lower-bounds twice the error count by the selected-outside
event count. -/
theorem two_mul_sum_addressingErrorIndicator_ge_event_card
    (m : ℕ) (J : Finset (Fin (m + 2 ^ m)))
    (g : BooleanFunction (m + 2 ^ m)) (hg : DependsOn g (J : Set _)) :
    2 * (∑ x, addressingErrorIndicator (addressingFunction m) g x) ≥
      (Finset.univ.filter fun x : SignCube (m + 2 ^ m) ↦
        addressingSelectedCoordinate m x ∉ J).card := by
  rw [show 2 * (∑ x, addressingErrorIndicator (addressingFunction m) g x) =
      (∑ x, addressingErrorIndicator (addressingFunction m) g x) +
        ∑ x, addressingErrorIndicator (addressingFunction m) g
          (addressingFlipEquiv m x) by
    rw [sum_addressingErrorIndicator_flip]
    ring,
    ← Finset.sum_add_distrib]
  calc
    (∑ x, (addressingErrorIndicator (addressingFunction m) g x +
        addressingErrorIndicator (addressingFunction m) g (addressingFlipEquiv m x))) ≥
      ∑ x ∈ Finset.univ.filter (fun x : SignCube (m + 2 ^ m) ↦
        addressingSelectedCoordinate m x ∉ J), (1 : ℝ) := by
      calc
        (∑ x ∈ Finset.univ.filter (fun x : SignCube (m + 2 ^ m) ↦
            addressingSelectedCoordinate m x ∉ J), (1 : ℝ)) ≤
            ∑ x ∈ Finset.univ.filter (fun x : SignCube (m + 2 ^ m) ↦
              addressingSelectedCoordinate m x ∉ J),
              (addressingErrorIndicator (addressingFunction m) g x +
                addressingErrorIndicator (addressingFunction m) g
                  (addressingFlipEquiv m x)) := by
          apply Finset.sum_le_sum
          intro x hx
          exact one_le_addressingErrorIndicator_add_flip m J g hg x
            (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x, (addressingErrorIndicator (addressingFunction m) g x +
              addressingErrorIndicator (addressingFunction m) g
                (addressingFlipEquiv m x)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro x _ _
          unfold addressingErrorIndicator
          split <;> split <;> norm_num
    _ = ((Finset.univ.filter fun x : SignCube (m + 2 ^ m) ↦
        addressingSelectedCoordinate m x ∉ J).card : ℝ) := by simp

/-- Data-table indices whose full coordinates belong to `J`. -/
def addressingDataIndicesIn (m : ℕ) (J : Finset (Fin (m + 2 ^ m))) :
    Finset (Fin (2 ^ m)) :=
  Finset.univ.filter fun j ↦ addressingDataCoordinate m j ∈ J

/-- `J` contains at least as many coordinates as its data-index subset. -/
theorem card_addressingDataIndicesIn_le (m : ℕ)
    (J : Finset (Fin (m + 2 ^ m))) :
    (addressingDataIndicesIn m J).card ≤ J.card := by
  let image := (addressingDataIndicesIn m J).image (addressingDataCoordinate m)
  have himage : image ⊆ J := by
    intro i hi
    simp only [image, Finset.mem_image] at hi
    rcases hi with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  have hinj : Injective (addressingDataCoordinate m) := by
    intro i j h
    have h' := (finSumFinEquiv (m := m) (n := 2 ^ m)).injective h
    exact Sum.inr_injective h'
  rw [show (addressingDataIndicesIn m J).card = image.card by
    exact (Finset.card_image_of_injective _ hinj).symm]
  exact Finset.card_le_card himage

/-- If `J` has at most half the data-table size, at least half the data indices lie outside it. -/
theorem card_addressingDataIndicesOutside_ge
    (m : ℕ) (hm : 0 < m) (J : Finset (Fin (m + 2 ^ m)))
    (hJ : J.card ≤ 2 ^ (m - 1)) :
    (Finset.univ.filter fun j : Fin (2 ^ m) ↦
      addressingDataCoordinate m j ∉ J).card ≥ 2 ^ (m - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 ^ m))))
    (p := fun j ↦ addressingDataCoordinate m j ∈ J)
  have hin := card_addressingDataIndicesIn_le m J
  change (Finset.univ.filter fun j : Fin (2 ^ m) ↦
      addressingDataCoordinate m j ∈ J).card ≤ J.card at hin
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc
      2 ^ m = 2 ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ = 2 ^ (m - 1) * 2 := pow_succ _ _
      _ = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- Exact probability that the selected addressing coordinate lies outside `J`. -/
theorem uniformProbability_addressingSelectedOutside
    (m : ℕ) (J : Finset (Fin (m + 2 ^ m))) :
    uniformProbability (fun x : SignCube (m + 2 ^ m) ↦
      addressingSelectedCoordinate m x ∉ J) =
      ((Finset.univ.filter fun j : Fin (2 ^ m) ↦
        addressingDataCoordinate m j ∉ J).card : ℝ) / 2 ^ m := by
  classical
  unfold uniformProbability
  let F : SignCube (m + 2 ^ m) → ℝ := fun x ↦
    if addressingSelectedCoordinate m x ∉ J then 1 else 0
  let G : SignCube m × (Fin (2 ^ m) → Sign) → ℝ := fun p ↦
    if addressingDataCoordinate m (addressingAddressEquiv m p.1) ∉ J then 1 else 0
  have htransport : (𝔼 x, F x) = 𝔼 p, G p := by
    apply Fintype.expect_equiv (addressingInputEquiv m)
    intro x
    rfl
  rw [show (𝔼 x, if addressingSelectedCoordinate m x ∉ J then (1 : ℝ) else 0) =
      𝔼 x, F x by rfl, htransport]
  change (𝔼 p : SignCube m × (Fin (2 ^ m) → Sign), G p) = _
  rw [← Finset.univ_product_univ, Finset.expect_product]
  have hinner (a : SignCube m) :
      (𝔼 _d : Fin (2 ^ m) → Sign,
        if addressingDataCoordinate m (addressingAddressEquiv m a) ∉ J
          then (1 : ℝ) else 0) =
        if addressingDataCoordinate m (addressingAddressEquiv m a) ∉ J
          then (1 : ℝ) else 0 := by
    by_cases ha : addressingDataCoordinate m (addressingAddressEquiv m a) ∉ J <;>
      simp [ha]
  simp_rw [G, hinner]
  rw [show (𝔼 a : SignCube m,
      if addressingDataCoordinate m (addressingAddressEquiv m a) ∉ J then (1 : ℝ) else 0) =
      𝔼 j : Fin (2 ^ m),
        if addressingDataCoordinate m j ∉ J then (1 : ℝ) else 0 by
    apply Fintype.expect_equiv (addressingAddressEquiv m)
    intro a
    rfl]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_boole, Fintype.card_fin]
  norm_num

/-- A set of at most `2^(m-1)` coordinates misses the selected data bit with probability at least
one half. -/
theorem uniformProbability_addressingSelectedOutside_ge_half
    (m : ℕ) (hm : 0 < m) (J : Finset (Fin (m + 2 ^ m)))
    (hJ : J.card ≤ 2 ^ (m - 1)) :
    (1 / 2 : ℝ) ≤ uniformProbability (fun x : SignCube (m + 2 ^ m) ↦
      addressingSelectedCoordinate m x ∉ J) := by
  rw [uniformProbability_addressingSelectedOutside]
  have hcard := card_addressingDataIndicesOutside_ge m hm J hJ
  have hpowPos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  rw [le_div_iff₀ (by exact_mod_cast hpowPos)]
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc
      2 ^ m = 2 ^ ((m - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      _ = 2 ^ (m - 1) * 2 := pow_succ _ _
      _ = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _
  have hpowReal : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    exact_mod_cast hpow
  calc
    (1 / 2 : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) := by
      rw [hpowReal]
      ring
    _ = ((2 ^ (m - 1) : ℕ) : ℝ) := by norm_num
    _ ≤ (Finset.univ.filter fun j : Fin (2 ^ m) ↦
        addressingDataCoordinate m j ∉ J).card := by exact_mod_cast hcard

/-- Twice the Hamming distance dominates the selected-outside probability. -/
theorem two_mul_relativeHammingDist_addressing_ge_event
    (m : ℕ) (J : Finset (Fin (m + 2 ^ m)))
    (g : BooleanFunction (m + 2 ^ m)) (hg : DependsOn g (J : Set _)) :
    uniformProbability (fun x : SignCube (m + 2 ^ m) ↦
        addressingSelectedCoordinate m x ∉ J) ≤
      2 * relativeHammingDist (addressingFunction m) g := by
  classical
  have hsum := two_mul_sum_addressingErrorIndicator_ge_event_card m J g hg
  unfold addressingErrorIndicator at hsum
  simp only [Finset.sum_boole] at hsum
  rw [← uniformProbability_ne_eq_relativeHammingDist,
    uniformProbability, uniformProbability,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_boole]
  have hcardPos : (0 : ℝ) < Fintype.card (SignCube (m + 2 ^ m)) := by
    exact_mod_cast Fintype.card_pos
  rw [show 2 *
      (((Finset.univ.filter fun x : SignCube (m + 2 ^ m) ↦
        addressingFunction m x ≠ g x).card : ℝ) /
          Fintype.card (SignCube (m + 2 ^ m))) =
      (2 * (Finset.univ.filter fun x : SignCube (m + 2 ^ m) ↦
        addressingFunction m x ≠ g x).card) /
          Fintype.card (SignCube (m + 2 ^ m)) by ring]
  apply (div_le_div_iff_of_pos_right hcardPos).2
  nlinarith

/-- Every function depending on at most half of the data-table coordinates is at least `1/4`-far
from addressing. -/
theorem relativeHammingDist_addressing_ge_quarter
    (m : ℕ) (hm : 0 < m) (J : Finset (Fin (m + 2 ^ m)))
    (hJ : J.card ≤ 2 ^ (m - 1))
    (g : BooleanFunction (m + 2 ^ m)) (hg : DependsOn g (J : Set _)) :
    (1 / 4 : ℝ) ≤ relativeHammingDist (addressingFunction m) g := by
  have hevent := uniformProbability_addressingSelectedOutside_ge_half m hm J hJ
  have hpair := two_mul_relativeHammingDist_addressing_ge_event m J g hg
  nlinarith

/-- No `2^(m-1)`-junta can approximate addressing to error below `1/4`. -/
theorem not_close_addressing_of_isKJunta
    (m : ℕ) (hm : 0 < m) (g : BooleanFunction (m + 2 ^ m))
    (hg : IsKJunta g (2 ^ (m - 1))) :
    (1 / 4 : ℝ) ≤ relativeHammingDist (addressingFunction m) g := by
  rcases hg with ⟨J, hJ, hg⟩
  exact relativeHammingDist_addressing_ge_quarter m hm J hJ g hg

/-- Exercise 9.26: an explicit family with influence `O(m)` requiring `2^(m-1)` junta
coordinates at fixed error. -/
theorem exercise9_26_addressing_witness (m : ℕ) (hm : 0 < m) :
    totalInfluence (addressingFunction m).toReal ≤ m + 1 ∧
      ∀ g : BooleanFunction (m + 2 ^ m),
        IsKJunta g (2 ^ (m - 1)) →
          (1 / 4 : ℝ) ≤ relativeHammingDist (addressingFunction m) g := by
  exact ⟨totalInfluence_addressingFunction_le m,
    fun g hg ↦ not_close_addressing_of_isKJunta m hm g hg⟩

end FABL
