/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/

import FABL.Chapter09.NoiseOperatorExercises
import FABL.Chapter09.HomogeneousMoments
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Matching and even-moment combinatorics

Book items: the algebraic and finite matching-combinatorics content of Exercises 9.3 and
9.36--9.38.  Perfect matchings have both the book-facing complete-multipartite graph model and a
canonical recursive code: pair the least remaining vertex with one of the other remaining
vertices, delete the pair, and continue.  A proved finite-cardinality bridge connects the two
models.  The module also records two errata in Exercise 9.37(b) and Exercise 9.38(c): the first
printed equality has perfect-matching multiplicities, and the second printed squared factorial
counts ordered edge-selection histories; dividing by `(rk)!` yields the unordered count required
for the displayed `C_{q,k}` consequence.
-/

open Finset
open scoped BigOperators BooleanCube ENNReal Real symmDiff

namespace FABL

variable {n : ℕ}

/-! ## Canonically encoded perfect matchings -/

/-- A canonical code for a perfect matching on `2m` linearly ordered vertices.  At the
successor step the least remaining vertex chooses one of the other `2m+1` vertices. -/
def PerfectMatchingCode : ℕ → Type
  | 0 => Unit
  | m + 1 => Fin (2 * m + 1) × PerfectMatchingCode m

@[reducible] def perfectMatchingCodeFintype :
    (m : ℕ) → Fintype (PerfectMatchingCode m)
  | 0 => by simpa [PerfectMatchingCode] using (inferInstance : Fintype Unit)
  | m + 1 => by
      simpa [PerfectMatchingCode] using
        (@instFintypeProd (Fin (2 * m + 1)) (PerfectMatchingCode m)
          inferInstance (perfectMatchingCodeFintype m))

instance (m : ℕ) : Fintype (PerfectMatchingCode m) :=
  perfectMatchingCodeFintype m

@[reducible] def perfectMatchingCodeDecidableEq :
    (m : ℕ) → DecidableEq (PerfectMatchingCode m)
  | 0 => by
      change DecidableEq Unit
      infer_instance
  | m + 1 => by
      change DecidableEq (Fin (2 * m + 1) × PerfectMatchingCode m)
      letI : DecidableEq (PerfectMatchingCode m) :=
        perfectMatchingCodeDecidableEq m
      infer_instance

instance (m : ℕ) : DecidableEq (PerfectMatchingCode m) :=
  perfectMatchingCodeDecidableEq m

/-- Decode a matching code against a current ordered list of unused vertices. -/
def decodePerfectMatchingCode {α : Type} :
    (m : ℕ) → PerfectMatchingCode m → List α → List (α × α)
  | 0, _, _ => []
  | m + 1, (j, rest), x :: xs =>
      match xs[j.val]? with
      | none => []
      | some y =>
          (x, y) :: decodePerfectMatchingCode m rest (xs.eraseIdx j.val)
  | _ + 1, _, [] => []

/-- The decoded edges of a matching on the standard vertex set `Fin (2m)`, represented
by natural labels `0,...,2m-1`. -/
def decodedPerfectMatching (m : ℕ) (code : PerfectMatchingCode m) :
    List (ℕ × ℕ) :=
  decodePerfectMatchingCode m code (List.range (2 * m))

/-- A canonical matching code is `q`-partite with parts of size `k` when every decoded edge
joins vertices whose quotient-by-`k` part labels differ. -/
def IsPartitePerfectMatchingCode
    (q k : ℕ) (code : PerfectMatchingCode ((q * k) / 2)) : Prop :=
  (decodePerfectMatchingCode ((q * k) / 2) code (List.range (q * k))).all
    (fun edge ↦ decide (edge.1 / k ≠ edge.2 / k)) = true

instance (q k : ℕ) (code : PerfectMatchingCode ((q * k) / 2)) :
    Decidable (IsPartitePerfectMatchingCode q k code) := by
  unfold IsPartitePerfectMatchingCode
  infer_instance

/-- Perfect matchings in the complete `q`-partite graph with `k` vertices in each part. -/
def PartitePerfectMatching (q k : ℕ) :=
  {code : PerfectMatchingCode ((q * k) / 2) //
    IsPartitePerfectMatchingCode q k code}

instance (q k : ℕ) : DecidablePred (IsPartitePerfectMatchingCode q k) :=
  fun _ ↦ inferInstance

instance (q k : ℕ) : Fintype (PartitePerfectMatching q k) := by
  unfold PartitePerfectMatching
  infer_instance

/-- There are `(2m-1)!!` canonical perfect-matching codes on `2m` vertices. -/
theorem natCard_perfectMatchingCode (m : ℕ) :
    Nat.card (PerfectMatchingCode m) = Nat.doubleFactorial (2 * m - 1) := by
  induction m with
  | zero => simp [PerfectMatchingCode]
  | succ m ih =>
      rw [show PerfectMatchingCode (m + 1) =
        (Fin (2 * m + 1) × PerfectMatchingCode m) by rfl]
      rw [Nat.card_prod, Nat.card_fin, ih]
      cases m with
      | zero => simp
      | succ m =>
          rw [show 2 * (Nat.succ (Nat.succ m)) - 1 =
            (2 * Nat.succ m - 1) + 2 by omega]
          rw [Nat.doubleFactorial_add_two]
          congr 1

/-- Partite perfect matchings inject into all perfect matchings. -/
theorem natCard_partitePerfectMatching_le_code (q k : ℕ) :
    Nat.card (PartitePerfectMatching q k) ≤
      Nat.card (PerfectMatchingCode ((q * k) / 2)) :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- Exercise 9.38(a): the complete four-partite graph with two vertices in each part
has exactly sixty perfect matchings. -/
theorem card_partitePerfectMatching_four_two :
    Fintype.card (PartitePerfectMatching 4 2) = 60 := by
  decide

/-- There are three perfect matchings of the four singleton parts. -/
theorem card_partitePerfectMatching_four_one :
    Fintype.card (PartitePerfectMatching 4 1) = 3 := by
  decide

/-- Erratum for the printed equality in Exercise 9.37(b).  For `q=4`, `k=1`, and
one available Fourier label, the parity tuple with that label in all four parts has
weight one, whereas the unweighted matching-label sum counts it once for each of the
three perfect matchings. -/
theorem exercise9_37b_printed_multiplicity_counterexample :
    (1 : ℝ) ≠
      (Fintype.card (PartitePerfectMatching 4 1) : ℝ) /
        (Nat.factorial 1 : ℝ) ^ 4 := by
  rw [card_partitePerfectMatching_four_one]
  norm_num

/-- The odd double factorial is bounded by the square of the corresponding factorial. -/
theorem oddDoubleFactorial_le_factorial_sq (m : ℕ) :
    Nat.doubleFactorial (2 * m - 1) ≤ (Nat.factorial m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [show 2 * (Nat.succ (Nat.succ m)) - 1 =
            (2 * Nat.succ m - 1) + 2 by omega]
          rw [Nat.doubleFactorial_add_two, Nat.factorial_succ]
          have hfactor : 2 * Nat.succ m + 1 ≤ (Nat.succ (Nat.succ m)) ^ 2 := by
            nlinarith
          calc
            (2 * Nat.succ m - 1 + 2) * Nat.doubleFactorial (2 * Nat.succ m - 1) =
                (2 * Nat.succ m + 1) *
                  Nat.doubleFactorial (2 * Nat.succ m - 1) := by
              congr 1
            _ ≤ (2 * Nat.succ m + 1) * (Nat.factorial (Nat.succ m) ^ 2) :=
              Nat.mul_le_mul_left _ ih
            _ ≤ (Nat.succ (Nat.succ m)) ^ 2 *
                (Nat.factorial (Nat.succ m) ^ 2) := by
              gcongr
            _ = (Nat.succ (Nat.succ m) * Nat.factorial (Nat.succ m)) ^ 2 := by ring

/-! ## Finite-PMF even-moment expansions -/

/-- The exact binomial expansion of an affine finite random variable. -/
theorem pmfExpectation_affine_pow
    {Ω : Type*} [Fintype Ω] (law : PMF Ω)
    (X : Ω → ℝ) (a c : ℝ) (m : ℕ) :
    pmfExpectation law (fun x ↦ (a + c * X x) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * a ^ (m - j) * c ^ j *
          pmfExpectation law (fun x ↦ X x ^ j) := by
  classical
  unfold pmfExpectation
  have hcomm (x : Ω) : a + c * X x = c * X x + a := by ring
  simp_rw [hcomm, add_pow]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_pow]
  ring

/-- A finite sum through `2r` whose odd-indexed terms vanish reduces to its even terms. -/
theorem sum_range_two_mul_add_one_eq_sum_even
    {R : Type*} [AddCommMonoid R] (F : ℕ → R) (r : ℕ)
    (hodd : ∀ j < r, F (2 * j + 1) = 0) :
    ∑ j ∈ Finset.range (2 * r + 1), F j =
      ∑ j ∈ Finset.range (r + 1), F (2 * j) := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc
        (∑ j ∈ Finset.range (2 * (r + 1) + 1), F j) =
            (∑ j ∈ Finset.range (2 * r + 1), F j) +
              F (2 * r + 1) + F (2 * r + 2) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        _ = (∑ j ∈ Finset.range (r + 1), F (2 * j)) +
              F (2 * (r + 1)) := by
          rw [ih (fun j hj ↦ hodd j (by omega)), hodd r (by omega)]
          simp
          congr 1
        _ = ∑ j ∈ Finset.range (r + 1 + 1), F (2 * j) := by
          simpa using
            (Finset.sum_range_succ (fun j ↦ F (2 * j)) (r + 1)).symm

/-- Exercise 9.36(b), moment form: the stated odd and even moment conditions imply
the sharp affine `(2,2r)` estimate on a finite probability space. -/
theorem affine_evenMoment_le_of_momentConditions
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hρsq : ρ ^ 2 ≤ 1 / (2 * r - 1 : ℝ))
    (_hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j - 1)) = 0)
    (heven : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
        (2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ) /
          ((2 * r).choose (2 * j) : ℝ))
    (a b : ℝ) :
    pmfExpectation law (fun x ↦ (a + ρ * b * X x) ^ (2 * r)) ≤
      (a ^ 2 + b ^ 2) ^ r := by
  classical
  let term : ℕ → ℝ := fun j ↦
    ((2 * r).choose j : ℝ) * a ^ (2 * r - j) * (ρ * b) ^ j *
      pmfExpectation law (fun x ↦ X x ^ j)
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hD : 0 < (2 * r - 1 : ℝ) := by norm_num; linarith
  have hoddTerm : ∀ j < r, term (2 * j + 1) = 0 := by
    intro j hj
    have hmom := hodd (j + 1) (by omega) (by omega)
    have hexp : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hexp] at hmom
    simp [term, hmom]
  rw [pmfExpectation_affine_pow law X a (ρ * b) (2 * r)]
  change (∑ j ∈ Finset.range (2 * r + 1), term j) ≤ _
  rw [sum_range_two_mul_add_one_eq_sum_even term r hoddTerm]
  have hevenTerm (j : ℕ) (hj : j ∈ Finset.range (r + 1)) :
      term (2 * j) ≤
        (r.choose j : ℝ) * (a ^ 2) ^ (r - j) * (b ^ 2) ^ j := by
    have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    by_cases hjzero : j = 0
    · subst j
      simp [term, pmfExpectation_const, pow_mul]
    · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hjzero
      have hchooseNat : 0 < (2 * r).choose (2 * j) :=
        Nat.choose_pos (by omega)
      have hchoose : 0 < ((2 * r).choose (2 * j) : ℝ) := by exact_mod_cast hchooseNat
      have hmomentCross :
          ((2 * r).choose (2 * j) : ℝ) *
              pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
            (2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ) := by
        simpa [mul_comm] using
          (le_div_iff₀ hchoose).1 (heven j hjpos hjr)
      have hρpow : ρ ^ (2 * j) * (2 * r - 1 : ℝ) ^ j ≤ 1 := by
        have hbase : ρ ^ 2 ≤ (1 / (2 * r - 1 : ℝ)) := hρsq
        have hp := pow_le_pow_left₀ (sq_nonneg ρ) hbase j
        have hDpow : 0 ≤ (2 * r - 1 : ℝ) ^ j := by positivity
        have hmul := mul_le_mul_of_nonneg_right hp hDpow
        calc
          ρ ^ (2 * j) * (2 * r - 1 : ℝ) ^ j =
              (ρ ^ 2) ^ j * (2 * r - 1 : ℝ) ^ j := by
            rw [← pow_mul]
          _ ≤ (1 / (2 * r - 1 : ℝ)) ^ j *
              (2 * r - 1 : ℝ) ^ j := hmul
          _ = 1 := by
            rw [← mul_pow]
            field_simp [hD.ne']
            simp
      have hcoeff :
          ((2 * r).choose (2 * j) : ℝ) * ρ ^ (2 * j) *
              pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
            (r.choose j : ℝ) := by
        calc
          ((2 * r).choose (2 * j) : ℝ) * ρ ^ (2 * j) *
              pmfExpectation law (fun x ↦ X x ^ (2 * j)) =
              ρ ^ (2 * j) *
                (((2 * r).choose (2 * j) : ℝ) *
                  pmfExpectation law (fun x ↦ X x ^ (2 * j))) := by ring
          _ ≤ ρ ^ (2 * j) *
              ((2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hmomentCross (by positivity)
          _ = (ρ ^ (2 * j) * (2 * r - 1 : ℝ) ^ j) *
              (r.choose j : ℝ) := by ring
          _ ≤ 1 * (r.choose j : ℝ) := by
            exact mul_le_mul_of_nonneg_right hρpow (by positivity)
          _ = (r.choose j : ℝ) := one_mul _
      have haeven : 0 ≤ a ^ (2 * r - 2 * j) := by
        rw [show 2 * r - 2 * j = 2 * (r - j) by omega, pow_mul]
        positivity
      have hbeven : 0 ≤ b ^ (2 * j) := by
        rw [pow_mul]
        positivity
      dsimp [term]
      rw [mul_pow]
      have haexp : 2 * r - 2 * j = 2 * (r - j) := by omega
      rw [haexp, pow_mul, pow_mul]
      rw [pow_mul] at hcoeff
      have hAB : 0 ≤ (a ^ 2) ^ (r - j) * (b ^ 2) ^ j := by positivity
      calc
        ((2 * r).choose (2 * j) : ℝ) * (a ^ 2) ^ (r - j) *
            ((ρ ^ 2) ^ j * b ^ (2 * j)) *
              pmfExpectation law (fun x ↦ X x ^ (2 * j)) =
            ((a ^ 2) ^ (r - j) * (b ^ 2) ^ j) *
              (((2 * r).choose (2 * j) : ℝ) * (ρ ^ 2) ^ j *
                pmfExpectation law (fun x ↦ X x ^ (2 * j))) := by
          rw [show b ^ (2 * j) = (b ^ 2) ^ j by rw [pow_mul]]
          ring
        _ ≤ ((a ^ 2) ^ (r - j) * (b ^ 2) ^ j) *
              (r.choose j : ℝ) :=
          mul_le_mul_of_nonneg_left hcoeff hAB
        _ = (r.choose j : ℝ) * (a ^ 2) ^ (r - j) * (b ^ 2) ^ j := by ring
  calc
    (∑ j ∈ Finset.range (r + 1), term (2 * j)) ≤
        ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * (a ^ 2) ^ (r - j) * (b ^ 2) ^ j := by
      exact Finset.sum_le_sum fun j hj ↦ hevenTerm j hj
    _ = (a ^ 2 + b ^ 2) ^ r := by
      rw [show a ^ 2 + b ^ 2 = b ^ 2 + a ^ 2 by ring, add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- The weighted `L²` norm of a centered, variance-one affine random variable. -/
theorem pmfLpNorm_two_affine_centered
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (hmean : pmfExpectation law X = 0)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (a b : ℝ) :
    pmfLpNorm law 2 (fun x ↦ a + b * X x) =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  have hmoment :
      pmfExpectation law (fun x ↦ |a + b * X x| ^ (2 : ℝ)) =
        a ^ 2 + b ^ 2 := by
    have hexpand := pmfExpectation_affine_pow law X a b 2
    have hsquare : pmfExpectation law (fun x ↦ (a + b * X x) ^ 2) =
        a ^ 2 + b ^ 2 := by
      rw [hexpand]
      norm_num [Finset.sum_range_succ, hmean, hsecond, pmfExpectation_const]
    calc
      pmfExpectation law (fun x ↦ |a + b * X x| ^ (2 : ℝ)) =
          pmfExpectation law (fun x ↦ (a + b * X x) ^ 2) := by
        apply congrArg (pmfExpectation law)
        funext x
        rw [Real.rpow_two, sq_abs]
      _ = a ^ 2 + b ^ 2 := hsquare
  unfold pmfLpNorm
  change Real.rpow
      (pmfExpectation law (fun x ↦ Real.rpow |a + b * X x| 2)) (2 : ℝ)⁻¹ = _
  change pmfExpectation law (fun x ↦ Real.rpow |a + b * X x| 2) =
    a ^ 2 + b ^ 2 at hmoment
  rw [hmoment, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  exact (Real.sqrt_eq_rpow _).symm

/-- The finite-PMF version of the even-exponent hypercontractive-random-variable predicate. -/
def IsPmfTwoEvenHypercontractive
    {Ω : Type*} [Fintype Ω] (law : PMF Ω)
    (r : ℕ) (ρ : ℝ) (X : Ω → ℝ) : Prop :=
  ∀ a b : ℝ,
    pmfLpNorm law (2 * r : ℝ) (fun x ↦ a + ρ * b * X x) ≤
      pmfLpNorm law 2 (fun x ↦ a + b * X x)

/-- Exercise 9.36(b): the full PMF `(2,2r,ρ)` conclusion under the book's moment
conditions. -/
theorem isPmfTwoEvenHypercontractive_of_momentConditions
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hρsq : ρ ^ 2 ≤ 1 / (2 * r - 1 : ℝ))
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j - 1)) = 0)
    (heven : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
        (2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ) /
          ((2 * r).choose (2 * j) : ℝ)) :
    IsPmfTwoEvenHypercontractive law r ρ X := by
  intro a b
  have hmean : pmfExpectation law X = 0 := by
    simpa using hodd 1 (by norm_num) hr
  have hmoment := affine_evenMoment_le_of_momentConditions
    law X r hr ρ hρ hρsq hsecond hodd heven a b
  have hqpos : 0 < (2 * r : ℝ) := by positivity
  have hqcast : (2 * r : ℝ) = ((2 * r : ℕ) : ℝ) := by norm_num
  have hleftPow :
      pmfLpNorm law (2 * r : ℝ) (fun x ↦ a + ρ * b * X x) ^ (2 * r) =
        pmfExpectation law (fun x ↦ (a + ρ * b * X x) ^ (2 * r)) := by
    have hp := pmfLpNorm_rpow law (2 * r : ℝ) hqpos
      (fun x ↦ a + ρ * b * X x)
    rw [abs_of_nonneg (pmfLpNorm_nonneg law _ _)] at hp
    calc
      pmfLpNorm law (2 * r : ℝ) (fun x ↦ a + ρ * b * X x) ^ (2 * r) =
          Real.rpow (pmfLpNorm law (2 * r : ℝ)
            (fun x ↦ a + ρ * b * X x)) ((2 * r : ℕ) : ℝ) := by
        exact (Real.rpow_natCast _ _).symm
      _ = Real.rpow (pmfLpNorm law (2 * r : ℝ)
            (fun x ↦ a + ρ * b * X x)) (2 * r : ℝ) := by rw [hqcast]
      _ = pmfExpectation law
          (fun x ↦ Real.rpow |a + ρ * b * X x| (2 * r : ℝ)) := hp
      _ = pmfExpectation law (fun x ↦ (a + ρ * b * X x) ^ (2 * r)) := by
        apply congrArg (pmfExpectation law)
        funext x
        rw [hqcast]
        calc
          Real.rpow |a + ρ * b * X x| ((2 * r : ℕ) : ℝ) =
              |a + ρ * b * X x| ^ (2 * r) :=
            Real.rpow_natCast _ _
          _ = (a + ρ * b * X x) ^ (2 * r) := by
            rw [← abs_pow, abs_of_nonneg]
            exact Even.pow_nonneg (even_two_mul r) _
  have hrightNorm := pmfLpNorm_two_affine_centered
    law X hmean hsecond a b
  have hbase : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hsqrtPow : Real.sqrt (a ^ 2 + b ^ 2) ^ (2 * r) =
      (a ^ 2 + b ^ 2) ^ r := by
    rw [pow_mul, Real.sq_sqrt hbase]
  apply le_of_pow_le_pow_left₀ (by omega : 2 * r ≠ 0)
    (pmfLpNorm_nonneg law 2 _)
  rw [hleftPow, hrightNorm, hsqrtPow]
  exact hmoment

/-- PMF analogue of `uniformLpNorm_even_pow_eq_expect_even`. -/
theorem pmfLpNorm_even_pow_eq_pmfExpectation_even
    {Ω : Type*} [Fintype Ω] (law : PMF Ω)
    (r : ℕ) (hr : 0 < r) (f : Ω → ℝ) :
    pmfLpNorm law (2 * r : ℝ) f ^ (2 * r) =
      pmfExpectation law (fun x ↦ f x ^ (2 * r)) := by
  have hqpos : 0 < (2 * r : ℝ) := by positivity
  have hqcast : (2 * r : ℝ) = ((2 * r : ℕ) : ℝ) := by norm_num
  have hp := pmfLpNorm_rpow law (2 * r : ℝ) hqpos f
  rw [abs_of_nonneg (pmfLpNorm_nonneg law _ _)] at hp
  calc
    pmfLpNorm law (2 * r : ℝ) f ^ (2 * r) =
        Real.rpow (pmfLpNorm law (2 * r : ℝ) f) ((2 * r : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow (pmfLpNorm law (2 * r : ℝ) f) (2 * r : ℝ) := by rw [hqcast]
    _ = pmfExpectation law (fun x ↦ Real.rpow |f x| (2 * r : ℝ)) := hp
    _ = pmfExpectation law (fun x ↦ f x ^ (2 * r)) := by
      apply congrArg (pmfExpectation law)
      funext x
      rw [hqcast]
      calc
        Real.rpow |f x| ((2 * r : ℕ) : ℝ) = |f x| ^ (2 * r) :=
          Real.rpow_natCast _ _
        _ = f x ^ (2 * r) := by
          rw [← abs_pow, abs_of_nonneg]
          exact Even.pow_nonneg (even_two_mul r) _

/-- Exact affine even-moment expansion when all relevant odd moments vanish. -/
theorem pmfExpectation_affine_evenMoment_of_oddMoments
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ)
    (hodd : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j - 1)) = 0)
    (c : ℝ) :
    pmfExpectation law (fun x ↦ (1 + c * X x) ^ (2 * r)) =
      ∑ j ∈ Finset.range (r + 1),
        ((2 * r).choose (2 * j) : ℝ) * c ^ (2 * j) *
          pmfExpectation law (fun x ↦ X x ^ (2 * j)) := by
  let term : ℕ → ℝ := fun j ↦
    ((2 * r).choose j : ℝ) * 1 ^ (2 * r - j) * c ^ j *
      pmfExpectation law (fun x ↦ X x ^ j)
  have hoddTerm : ∀ j < r, term (2 * j + 1) = 0 := by
    intro j hj
    have hmom := hodd (j + 1) (by omega) (by omega)
    have hexp : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [hexp] at hmom
    simp [term, hmom]
  rw [pmfExpectation_affine_pow law X 1 c (2 * r)]
  change (∑ j ∈ Finset.range (2 * r + 1), term j) = _
  rw [sum_range_two_mul_add_one_eq_sum_even term r hoddTerm]
  apply Finset.sum_congr rfl
  intro j _
  simp [term]

/-- The sharp noise parameter is necessary for every centered variance-one finite PMF
random variable with vanishing odd moments through order `2r-1`. -/
theorem isPmfTwoEvenHypercontractive_necessary_sq
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j - 1)) = 0)
    (hhyper : IsPmfTwoEvenHypercontractive law r ρ X) :
    ρ ^ 2 ≤ 1 / ((2 * r - 1 : ℕ) : ℝ) := by
  have hmean : pmfExpectation law X = 0 := by
    simpa using hodd 1 (by norm_num) hr
  let t : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have htpos (m : ℕ) : 0 < t m := by dsimp [t]; positivity
  have ht : Filter.Tendsto t Filter.atTop (nhds 0) := by
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htsq : Filter.Tendsto (fun m ↦ t m ^ 2) Filter.atTop (nhds 0) := by
    simpa using ht.pow 2
  let F : ℝ → ℝ := fun x ↦ (x + 1) ^ r
  have hderiv : HasDerivAt F (r : ℝ) 0 := by
    dsimp [F]
    have hinner : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 :=
      (hasDerivAt_id (𝕜 := ℝ) 0).add_const 1
    have houter : HasDerivAt (fun x : ℝ ↦ x ^ r) (r : ℝ) 1 := by
      simpa using hasDerivAt_pow r (1 : ℝ)
    have houterAt : HasDerivAt (fun x : ℝ ↦ x ^ r) (r : ℝ) (0 + 1) := by
      simpa using houter
    simpa [Function.comp_def] using houterAt.comp 0 hinner
  have hsqWithin : Filter.Tendsto (fun m ↦ t m ^ 2) Filter.atTop
      (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) := by
    rw [nhdsWithin, Filter.tendsto_inf]
    exact ⟨htsq, Filter.tendsto_principal.2 <|
      Filter.Eventually.of_forall fun m ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (sq_pos_of_pos (htpos m)).ne'⟩
  have hslope : Filter.Tendsto
      (fun m ↦ ((1 + t m ^ 2) ^ r - 1) / (t m ^ 2))
      Filter.atTop (nhds (r : ℝ)) := by
    have hcomp := hderiv.tendsto_slope_zero.comp hsqWithin
    have hcomp' : Filter.Tendsto
        (fun m ↦ ((t m ^ 2 + 1) ^ r - 1) / (t m ^ 2))
        Filter.atTop (nhds (r : ℝ)) := by
      convert hcomp using 1
      funext m
      simp [F, Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
    simpa [add_comm] using hcomp'
  have hlower (m : ℕ) :
      ((2 * r).choose 2 : ℝ) * ρ ^ 2 ≤
        ((1 + t m ^ 2) ^ r - 1) / (t m ^ 2) := by
    have hnorm := hhyper 1 (t m)
    have hpow := pow_le_pow_left₀
      (pmfLpNorm_nonneg law (2 * r : ℝ) _) hnorm (2 * r)
    rw [pmfLpNorm_even_pow_eq_pmfExpectation_even law r hr,
      pmfLpNorm_two_affine_centered law X hmean hsecond] at hpow
    have hbase : 0 ≤ 1 + t m ^ 2 := by positivity
    norm_num only [one_pow] at hpow
    rw [show Real.sqrt (1 + t m ^ 2) ^ (2 * r) =
        (1 + t m ^ 2) ^ r by rw [pow_mul, Real.sq_sqrt hbase]] at hpow
    rw [pmfExpectation_affine_evenMoment_of_oddMoments law X r hodd] at hpow
    let summand : ℕ → ℝ := fun j ↦
      ((2 * r).choose (2 * j) : ℝ) * (ρ * t m) ^ (2 * j) *
        pmfExpectation law (fun x ↦ X x ^ (2 * j))
    have hsubset : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [hr]
    have htwo : 1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
        ∑ j ∈ Finset.range (r + 1), summand j := by
      calc
        1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 =
            ∑ j ∈ ({0, 1} : Finset ℕ), summand j := by
          simp [summand, hsecond, pmfExpectation_const]
        _ ≤ ∑ j ∈ Finset.range (r + 1), summand j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ ↦ by
            dsimp [summand]
            exact mul_nonneg
              (mul_nonneg (by positivity) (Even.pow_nonneg (even_two_mul j) _))
              (pmfExpectation_nonneg law fun x ↦
                Even.pow_nonneg (even_two_mul j) _))
    have hmain : 1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
        (1 + t m ^ 2) ^ r := htwo.trans hpow
    have ht2 : 0 < t m ^ 2 := sq_pos_of_pos (htpos m)
    apply (le_div_iff₀ ht2).2
    have hdiff : ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
        (1 + t m ^ 2) ^ r - 1 := by linarith
    nlinarith
  have hchooseLimit : ((2 * r).choose 2 : ℝ) * ρ ^ 2 ≤ (r : ℝ) :=
    ge_of_tendsto' hslope hlower
  have hchoose : ((2 * r).choose 2 : ℝ) =
      (r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) := by
    have hNat : (2 * r).choose 2 = r * (2 * r - 1) := by
      rw [Nat.choose_two_right]
      rw [show (2 * r) * (2 * r - 1) = 2 * (r * (2 * r - 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    exact_mod_cast hNat
  rw [hchoose] at hchooseLimit
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 2 * r - 1)
  rw [le_div_iff₀ hD]
  nlinarith

/-- Exercise 9.36(b), exact finite-PMF sharpness statement. -/
theorem isPmfTwoEvenHypercontractive_iff_of_momentConditions
    {Ω : Type*} [Fintype Ω] (law : PMF Ω) (X : Ω → ℝ)
    (r : ℕ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsecond : pmfExpectation law (fun x ↦ X x ^ 2) = 1)
    (hodd : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j - 1)) = 0)
    (heven : ∀ j : ℕ, 1 ≤ j → j ≤ r →
      pmfExpectation law (fun x ↦ X x ^ (2 * j)) ≤
        (2 * r - 1 : ℝ) ^ j * (r.choose j : ℝ) /
          ((2 * r).choose (2 * j) : ℝ)) :
    IsPmfTwoEvenHypercontractive law r ρ X ↔
      ρ ≤ 1 / Real.sqrt ((2 * r : ℝ) - 1) := by
  constructor
  · intro hhyper
    have hsquare := isPmfTwoEvenHypercontractive_necessary_sq
      law X r hr ρ hsecond hodd hhyper
    have hD : 0 < (2 * r : ℝ) - 1 := by
      have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hroot : 0 < Real.sqrt ((2 * r : ℝ) - 1) := Real.sqrt_pos.2 hD
    apply (le_div_iff₀ hroot).2
    apply (sq_le_sq₀ (mul_nonneg hρ hroot.le) zero_le_one).1
    rw [mul_pow, Real.sq_sqrt hD.le]
    have hsquare' : ρ ^ 2 ≤ 1 / ((2 * r : ℝ) - 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ 2 * r)] using hsquare
    have hmul : ρ ^ 2 * ((2 * r : ℝ) - 1) ≤ 1 :=
      (le_div_iff₀ hD).1 hsquare'
    simpa using hmul
  · intro hsharp
    have hrootPos : 0 < Real.sqrt ((2 * r : ℝ) - 1) :=
      Real.sqrt_pos.2 (by
        have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith)
    have hρsq : ρ ^ 2 ≤ 1 / (2 * r - 1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hsharp hρ
      have hsquare : ρ ^ 2 ≤ (1 / Real.sqrt ((2 * r : ℝ) - 1)) ^ 2 := by
        nlinarith
      rw [div_pow, one_pow, Real.sq_sqrt (by
        have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith)] at hsquare
      exact hsquare
    exact isPmfTwoEvenHypercontractive_of_momentConditions
      law X r hr ρ hρ hρsq hsecond hodd heven

/-- Every even moment of a uniform sign is one. -/
theorem pmfExpectation_uniformSign_evenMoment (j : ℕ) :
    pmfExpectation (uniformPMF Sign) (fun x ↦ signValue x ^ (2 * j)) = 1 := by
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [signValue, pow_mul]

/-- Every odd moment of a uniform sign is zero. -/
theorem pmfExpectation_uniformSign_oddMoment (j : ℕ) :
    pmfExpectation (uniformPMF Sign) (fun x ↦ signValue x ^ (2 * j + 1)) = 0 := by
  rw [pmfExpectation_uniformPMF_eq_expect, Fintype.expect_eq_sum_div_card]
  norm_num [signValue, pow_succ, pow_mul]

/-- Exercise 9.36(a), sufficient direction, including the `q=2` endpoint. -/
theorem uniformSign_twoEven_of_rho_le
    (r : ℕ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hsharp : ρ ≤ 1 / Real.sqrt ((2 * r : ℝ) - 1))
    (a b : ℝ) :
    uniformLpNorm (2 * r : ℝ)
        (fun x : Sign ↦ a + ρ * b * signValue x) ≤
      uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x) := by
  have hr1 : 1 ≤ r := hr
  rcases eq_or_lt_of_le hr1 with rfl | hrgt
  · norm_num at hsharp ⊢
    rw [uniformLpNorm_two_affineSign, uniformLpNorm_two_affineSign]
    apply Real.sqrt_le_sqrt
    have hρone : ρ ≤ 1 := by simpa using hsharp
    have hρsq : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg b]
  · have hqNat : 2 < 2 * r := by omega
    have hq : (2 : ℝ) < 2 * r := by exact_mod_cast hqNat
    exact oneBit_twoQ (2 * r : ℝ) a b ρ hq hρ hsharp

/-- Exact even moment of an affine uniform sign. -/
theorem pmfExpectation_uniformSign_affine_evenMoment
    (r : ℕ) (c : ℝ) :
    pmfExpectation (uniformPMF Sign)
        (fun x ↦ (1 + c * signValue x) ^ (2 * r)) =
      ∑ j ∈ Finset.range (r + 1),
        ((2 * r).choose (2 * j) : ℝ) * c ^ (2 * j) := by
  let term : ℕ → ℝ := fun j ↦
    ((2 * r).choose j : ℝ) * 1 ^ (2 * r - j) * c ^ j *
      pmfExpectation (uniformPMF Sign) (fun x ↦ signValue x ^ j)
  have hoddTerm : ∀ j < r, term (2 * j + 1) = 0 := by
    intro j _
    simp [term, pmfExpectation_uniformSign_oddMoment]
  rw [pmfExpectation_affine_pow (uniformPMF Sign) signValue 1 c (2 * r)]
  change (∑ j ∈ Finset.range (2 * r + 1), term j) = _
  rw [sum_range_two_mul_add_one_eq_sum_even term r hoddTerm]
  apply Finset.sum_congr rfl
  intro j _
  simp [term, pmfExpectation_uniformSign_evenMoment]

/-- Raising an even-exponent finite-uniform norm to its exponent gives the ordinary
even moment. -/
theorem uniformLpNorm_even_pow_eq_expect_even
    {Ω : Type*} [Fintype Ω] (r : ℕ) (hr : 0 < r) (f : Ω → ℝ) :
    uniformLpNorm (2 * r : ℝ) f ^ (2 * r) =
      𝔼 x, f x ^ (2 * r) := by
  have hqpos : 0 < (2 * r : ℝ) := by positivity
  have hqcast : (2 * r : ℝ) = ((2 * r : ℕ) : ℝ) := by norm_num
  have hp := uniformLpNorm_rpow (2 * r : ℝ) hqpos f
  calc
    uniformLpNorm (2 * r : ℝ) f ^ (2 * r) =
        Real.rpow (uniformLpNorm (2 * r : ℝ) f) ((2 * r : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow (uniformLpNorm (2 * r : ℝ) f) (2 * r : ℝ) := by
      rw [hqcast]
    _ = 𝔼 x, Real.rpow |f x| (2 * r : ℝ) := hp
    _ = 𝔼 x, f x ^ (2 * r) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [hqcast]
      calc
        Real.rpow |f x| ((2 * r : ℕ) : ℝ) = |f x| ^ (2 * r) :=
          Real.rpow_natCast _ _
        _ = f x ^ (2 * r) := by
          rw [← abs_pow, abs_of_nonneg]
          exact Even.pow_nonneg (even_two_mul r) _

/-- Exercise 9.36(a), necessary quadratic condition for every positive even exponent. -/
theorem uniformSign_twoEven_necessary_sq
    (r : ℕ) (hr : 0 < r) (ρ : ℝ)
    (h : ∀ a b : ℝ,
      uniformLpNorm (2 * r : ℝ)
          (fun x : Sign ↦ a + ρ * b * signValue x) ≤
        uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x)) :
    ρ ^ 2 ≤ 1 / ((2 * r - 1 : ℕ) : ℝ) := by
  let t : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  have htpos (m : ℕ) : 0 < t m := by dsimp [t]; positivity
  have ht : Filter.Tendsto t Filter.atTop (nhds 0) := by
    simpa [t] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htsq : Filter.Tendsto (fun m ↦ t m ^ 2) Filter.atTop (nhds 0) := by
    simpa using ht.pow 2
  let F : ℝ → ℝ := fun x ↦ (x + 1) ^ r
  have hderiv : HasDerivAt F (r : ℝ) 0 := by
    dsimp [F]
    have hinner : HasDerivAt (fun x : ℝ ↦ x + 1) 1 0 :=
      (hasDerivAt_id (𝕜 := ℝ) 0).add_const 1
    have houter : HasDerivAt (fun x : ℝ ↦ x ^ r) (r : ℝ) 1 := by
      simpa using hasDerivAt_pow r (1 : ℝ)
    have houterAt : HasDerivAt (fun x : ℝ ↦ x ^ r) (r : ℝ) (0 + 1) := by
      simpa using houter
    simpa [Function.comp_def] using houterAt.comp 0 hinner
  have hsqWithin : Filter.Tendsto (fun m ↦ t m ^ 2) Filter.atTop
      (nhdsWithin (0 : ℝ) ({0} : Set ℝ)ᶜ) := by
    rw [nhdsWithin, Filter.tendsto_inf]
    constructor
    · exact htsq
    · rw [Filter.tendsto_principal]
      exact Filter.Eventually.of_forall fun m ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (sq_pos_of_pos (htpos m)).ne'
  have hslope : Filter.Tendsto
      (fun m ↦ ((1 + t m ^ 2) ^ r - 1) / (t m ^ 2))
      Filter.atTop (nhds (r : ℝ)) := by
    have hcomp := hderiv.tendsto_slope_zero.comp hsqWithin
    have hcomp' : Filter.Tendsto
        (fun m ↦ ((t m ^ 2 + 1) ^ r - 1) / (t m ^ 2))
        Filter.atTop (nhds (r : ℝ)) := by
      convert hcomp using 1
      funext m
      simp [F, Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
    simpa [add_comm] using hcomp'
  have hlower (m : ℕ) :
      ((2 * r).choose 2 : ℝ) * ρ ^ 2 ≤
        ((1 + t m ^ 2) ^ r - 1) / (t m ^ 2) := by
    have hnorm := h 1 (t m)
    have hpow :
        uniformLpNorm (2 * r : ℝ)
            (fun x : Sign ↦ 1 + ρ * t m * signValue x) ^ (2 * r) ≤
          uniformLpNorm 2
            (fun x : Sign ↦ 1 + t m * signValue x) ^ (2 * r) :=
      pow_le_pow_left₀ (uniformLpNorm_nonneg (2 * r : ℝ) _) hnorm (2 * r)
    rw [uniformLpNorm_even_pow_eq_expect_even r hr,
      uniformLpNorm_two_affineSign] at hpow
    norm_num only [one_pow] at hpow
    have hbase : 0 ≤ 1 + t m ^ 2 := by positivity
    rw [show Real.sqrt (1 + t m ^ 2) ^ (2 * r) =
        (1 + t m ^ 2) ^ r by rw [pow_mul, Real.sq_sqrt hbase]] at hpow
    have hexact := pmfExpectation_uniformSign_affine_evenMoment r (ρ * t m)
    rw [pmfExpectation_uniformPMF_eq_expect] at hexact
    rw [hexact] at hpow
    let summand : ℕ → ℝ := fun j ↦
      ((2 * r).choose (2 * j) : ℝ) * (ρ * t m) ^ (2 * j)
    have hsubset : ({0, 1} : Finset ℕ) ⊆ Finset.range (r + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [hr]
    have htwo : 1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
        ∑ j ∈ Finset.range (r + 1), summand j := by
      calc
        1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 =
            ∑ j ∈ ({0, 1} : Finset ℕ), summand j := by
          simp [summand]
        _ ≤ ∑ j ∈ Finset.range (r + 1), summand j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset
            (fun j _ _ ↦ by
              dsimp [summand]
              exact mul_nonneg (by positivity)
                (Even.pow_nonneg (even_two_mul j) _))
    have hmain :
        1 + ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
          (1 + t m ^ 2) ^ r := htwo.trans hpow
    have ht2 : 0 < t m ^ 2 := sq_pos_of_pos (htpos m)
    apply (le_div_iff₀ ht2).2
    have hdiff : ((2 * r).choose 2 : ℝ) * (ρ * t m) ^ 2 ≤
        (1 + t m ^ 2) ^ r - 1 := by linarith
    nlinarith
  have hchooseLimit : ((2 * r).choose 2 : ℝ) * ρ ^ 2 ≤ (r : ℝ) :=
    ge_of_tendsto' hslope hlower
  have hchoose : ((2 * r).choose 2 : ℝ) =
      (r : ℝ) * ((2 * r - 1 : ℕ) : ℝ) := by
    have hNat : (2 * r).choose 2 = r * (2 * r - 1) := by
      rw [Nat.choose_two_right]
      rw [show (2 * r) * (2 * r - 1) = 2 * (r * (2 * r - 1)) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
    exact_mod_cast hNat
  rw [hchoose] at hchooseLimit
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r - 1)
  rw [le_div_iff₀ hD]
  nlinarith

/-- Exercise 9.36(a): a uniform sign has the sharp `(2,2r,ρ)` range. -/
theorem uniformSign_twoEven_iff
    (r : ℕ) (hr : 0 < r) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ a b : ℝ,
      uniformLpNorm (2 * r : ℝ)
          (fun x : Sign ↦ a + ρ * b * signValue x) ≤
        uniformLpNorm 2 (fun x : Sign ↦ a + b * signValue x)) ↔
      ρ ≤ 1 / Real.sqrt ((2 * r : ℝ) - 1) := by
  constructor
  · intro h
    have hsquare := uniformSign_twoEven_necessary_sq r hr ρ h
    have hD : 0 < (2 * r : ℝ) - 1 := by
      have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have hroot : 0 < Real.sqrt ((2 * r : ℝ) - 1) := Real.sqrt_pos.2 hD
    apply (le_div_iff₀ hroot).2
    apply (sq_le_sq₀ (mul_nonneg hρ hroot.le) zero_le_one).1
    rw [mul_pow, Real.sq_sqrt hD.le]
    have hsquare' : ρ ^ 2 ≤ 1 / ((2 * r : ℝ) - 1) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ 2 * r)] using hsquare
    have hmul : ρ ^ 2 * ((2 * r : ℝ) - 1) ≤ 1 :=
      (le_div_iff₀ hD).1 hsquare'
    simpa using hmul
  · intro h
    exact uniformSign_twoEven_of_rho_le r hr ρ hρ h

/-! ## Fourier moment expansion: Exercise 9.37(a) -/

/-- Symmetric difference of a finite list of subsets. -/
def listSymmDiff {α : Type*} [DecidableEq α] :
    List (Finset α) → Finset α
  | [] => ∅
  | S :: rest => S ∆ listSymmDiff rest

/-- Symmetric difference of a tuple indexed by `Fin q`. -/
def tupleSymmDiff {α : Type*} [DecidableEq α] {q : ℕ}
    (S : Fin q → Finset α) : Finset α :=
  listSymmDiff (List.ofFn S)

/-- Empty list-symmetric-difference is equivalent to even point multiplicity. -/
theorem not_mem_listSymmDiff_iff_even_countP
    {α : Type*} [DecidableEq α] (x : α) :
    ∀ sets : List (Finset α),
      x ∉ listSymmDiff sets ↔ Even (sets.countP fun S ↦ x ∈ S) := by
  intro sets
  induction sets with
  | nil => simp [listSymmDiff]
  | cons S sets ih =>
      by_cases hx : x ∈ S <;>
        simp [listSymmDiff, Finset.mem_symmDiff, hx, ih,
          Nat.even_add_one, Nat.not_even_iff_odd]

/-- Tuple form: an empty total symmetric difference gives even membership count
for every point. -/
theorem even_countP_of_tupleSymmDiff_eq_empty
    {α : Type*} [DecidableEq α] {q : ℕ}
    (sets : Fin q → Finset α) (hsets : tupleSymmDiff sets = ∅) (x : α) :
    Even ((List.ofFn sets).countP fun S ↦ x ∈ S) := by
  rw [← not_mem_listSymmDiff_iff_even_countP]
  change listSymmDiff (List.ofFn sets) = ∅ at hsets
  rw [hsets]
  simp

/-- Counting a predicate over `Fin q` agrees with `List.countP` on `List.ofFn`. -/
theorem sum_ite_eq_countP_ofFn
    (q : ℕ) (p : Fin q → Prop) [DecidablePred p] :
    (∑ i : Fin q, if p i then 1 else 0) =
      (List.ofFn fun i ↦ i).countP fun i ↦ decide (p i) := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Fin.sum_univ_succ, List.ofFn_succ]
      simp only [List.countP_cons]
      rw [ih (fun i ↦ p i.succ)]
      have hcount :
          List.countP (fun i ↦ decide (p i))
              (List.ofFn fun i : Fin q ↦ i.succ) =
            List.countP (fun i ↦ decide (p i.succ))
              (List.ofFn fun i : Fin q ↦ i) := by
        have hof : List.ofFn (fun i : Fin q ↦ i.succ) =
            (List.ofFn fun i : Fin q ↦ i).map Fin.succ := by
          symm
          change (List.ofFn fun i : Fin q ↦ i).map Fin.succ =
            List.ofFn (Fin.succ ∘ fun i : Fin q ↦ i)
          exact List.map_ofFn
        rw [hof, List.countP_map]
        rfl
      rw [hcount]
      by_cases h : p 0 <;> simp [h, add_comm]

/-- Cardinal form of `sum_ite_eq_countP_ofFn`. -/
theorem natCard_subtype_eq_countP_ofFn
    {q : ℕ} (p : Fin q → Prop) [DecidablePred p] :
    Nat.card {i : Fin q // p i} =
      (List.ofFn fun i ↦ i).countP fun i ↦ decide (p i) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  exact sum_ite_eq_countP_ofFn q p

/-- Products of Walsh monomials are indexed by the symmetric difference of their supports. -/
theorem list_prod_monomial
    (sets : List (Finset (Fin n))) (x : {−1,1}^[n]) :
    (sets.map fun S ↦ monomial S x).prod = monomial (listSymmDiff sets) x := by
  induction sets with
  | nil => simp [listSymmDiff, monomial]
  | cons S sets ih =>
      simp only [List.map_cons, List.prod_cons, listSymmDiff]
      rw [ih, monomial_mul_monomial]

/-- Tuple-indexed form of `list_prod_monomial`. -/
theorem prod_monomial_eq_tupleSymmDiff
    {q : ℕ} (sets : Fin q → Finset (Fin n)) (x : {−1,1}^[n]) :
    (∏ j, monomial (sets j) x) = monomial (tupleSymmDiff sets) x := by
  rw [← List.prod_ofFn]
  change (List.ofFn ((fun S ↦ monomial S x) ∘ sets)).prod = _
  rw [← List.map_ofFn]
  exact list_prod_monomial (List.ofFn sets) x

/-- Exercise 9.37(a), equation (9.18), first equality.  The formula is valid without
the homogeneity or parity assumptions; those assumptions only restrict which coefficients
can be nonzero. -/
theorem expect_pow_eq_sum_fourierCoeff_of_tupleSymmDiff_empty
    (q : ℕ) (f : {−1,1}^[n] → ℝ) :
    (𝔼 x, f x ^ q) =
      ∑ sets ∈ (Finset.univ.filter fun sets : Fin q → Finset (Fin n) ↦
        tupleSymmDiff sets = ∅),
        ∏ j, fourierCoeff f (sets j) := by
  classical
  calc
    (𝔼 x, f x ^ q) = 𝔼 x, ∏ _j : Fin q, f x := by
      apply Finset.expect_congr rfl
      intro x _
      simp
    _ = 𝔼 x, ∏ j : Fin q,
          ∑ S : Finset (Fin n), fourierCoeff f S * monomial S x := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.prod_congr rfl
      intro j _
      exact fourier_expansion f x
    _ = 𝔼 x, ∑ sets : Fin q → Finset (Fin n),
          ∏ j, fourierCoeff f (sets j) * monomial (sets j) x := by
      congr 1
      funext x
      exact Fintype.prod_sum _
    _ = ∑ sets : Fin q → Finset (Fin n),
          𝔼 x, ∏ j, fourierCoeff f (sets j) * monomial (sets j) x := by
      rw [Finset.expect_sum_comm]
    _ = ∑ sets : Fin q → Finset (Fin n),
          (∏ j, fourierCoeff f (sets j)) *
            (if tupleSymmDiff sets = ∅ then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro sets _
      have hprod (x : {−1,1}^[n]) :
          (∏ j, fourierCoeff f (sets j) * monomial (sets j) x) =
            (∏ j, fourierCoeff f (sets j)) *
              ∏ j, monomial (sets j) x := by
        exact Finset.prod_mul_distrib
      simp_rw [hprod]
      rw [← Finset.mul_expect]
      congr 1
      calc
        (𝔼 x, ∏ j, monomial (sets j) x) =
            𝔼 x, monomial (tupleSymmDiff sets) x := by
          apply Finset.expect_congr rfl
          intro x _
          exact prod_monomial_eq_tupleSymmDiff sets x
        _ = if tupleSymmDiff sets = ∅ then 1 else 0 :=
          expect_monomial (tupleSymmDiff sets)
    _ = ∑ sets ∈ (Finset.univ.filter fun sets : Fin q → Finset (Fin n) ↦
          tupleSymmDiff sets = ∅),
          ∏ j, fourierCoeff f (sets j) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro sets _
      by_cases hsets : tupleSymmDiff sets = ∅ <;> simp [hsets]

/-- Exercise 9.37(a), equation (9.18), triangle-inequality half. -/
theorem expect_pow_le_sum_abs_fourierCoeff_of_tupleSymmDiff_empty
    (q : ℕ) (f : {−1,1}^[n] → ℝ) :
    (𝔼 x, f x ^ q) ≤
      ∑ sets ∈ (Finset.univ.filter fun sets : Fin q → Finset (Fin n) ↦
        tupleSymmDiff sets = ∅),
        |∏ j, fourierCoeff f (sets j)| := by
  rw [expect_pow_eq_sum_fourierCoeff_of_tupleSymmDiff_empty q f]
  exact Finset.sum_le_sum fun sets _ ↦ le_abs_self _

/-! ### Corrected matching-label overcount for Exercise 9.37(b) -/

/-- Vertices of the complete `q`-partite graph with `k` vertices per part. -/
abbrev BookPartiteVertex (q k : ℕ) := Σ _part : Fin q, Fin k

/-- The complete `q`-partite graph used in Exercise 9.37. -/
abbrev bookPartiteGraph (q k : ℕ) : SimpleGraph (BookPartiteVertex q k) :=
  SimpleGraph.completeMultipartiteGraph (fun _ : Fin q ↦ Fin k)

/-- Graph-theoretic perfect matchings in the book's complete multipartite graph. -/
def GraphPartitePerfectMatching (q k : ℕ) :=
  {matching : (bookPartiteGraph q k).Subgraph // matching.IsPerfectMatching}

noncomputable instance (q k : ℕ) : Fintype (GraphPartitePerfectMatching q k) := by
  unfold GraphPartitePerfectMatching
  exact Fintype.ofFinite _

/-- A vertex labeling is constant on every edge of a matching. -/
def MatchingCompatibleLabeling
    {q k : ℕ} {β : Type*}
    (label : BookPartiteVertex q k → β)
    (matching : (bookPartiteGraph q k).Subgraph) : Prop :=
  ∀ ⦃u v⦄, matching.Adj u v → label u = label v

/-- Even label fibers and injectivity within every part produce a compatible partite
perfect matching. -/
theorem exists_graphPartitePerfectMatching_compatible
    {q k : ℕ} {β : Type*}
    (label : BookPartiteVertex q k → β)
    (hinj : ∀ part, Function.Injective fun pos : Fin k ↦ label ⟨part, pos⟩)
    (heven : ∀ b, Even (Nat.card
      {v : BookPartiteVertex q k // label v = b})) :
    ∃ matching : GraphPartitePerfectMatching q k,
      MatchingCompatibleLabeling label matching.1 := by
  classical
  let fiber : β → Set (BookPartiteVertex q k) :=
    fun b ↦ {v | label v = b}
  have hclique (b : β) : (bookPartiteGraph q k).IsClique (fiber b) := by
    rintro ⟨upart, upos⟩ hu ⟨vpart, vpos⟩ hv huv
    change upart ≠ vpart
    intro hpart
    subst vpart
    have hpos : upos = vpos := by
      apply hinj upart
      exact hu.trans hv.symm
    subst vpos
    exact huv rfl
  have hfinite (b : β) : (fiber b).Finite := Set.toFinite _
  choose matching hverts hmatching using fun b ↦
    (hclique b).even_iff_exists_isMatching (hfinite b) |>.1 (heven b)
  let total : (bookPartiteGraph q k).Subgraph := ⨆ b, matching b
  have htotalMatching : total.IsMatching := by
    apply SimpleGraph.Subgraph.IsMatching.iSup hmatching
    intro b c hbc
    rw [hmatching b |>.support_eq_verts, hmatching c |>.support_eq_verts,
      hverts b, hverts c]
    exact Set.disjoint_left.2 fun v hvb hvc ↦
      hbc (hvb.symm.trans hvc)
  have htotalSpanning : total.IsSpanning := by
    intro v
    change v ∈ (⨆ b, matching b).verts
    rw [SimpleGraph.Subgraph.verts_iSup]
    refine Set.mem_iUnion.2 ⟨label v, ?_⟩
    rw [hverts]
    rfl
  refine ⟨⟨total, htotalMatching, htotalSpanning⟩, ?_⟩
  intro u v huv
  obtain ⟨b, hb⟩ := SimpleGraph.Subgraph.iSup_adj.1 huv
  have hu : u ∈ fiber b := by
    rw [← hverts b]
    exact hb.fst_mem
  have hv : v ∈ fiber b := by
    rw [← hverts b]
    exact hb.snd_mem
  exact hu.trans hv.symm

/-- Weighted overcounting principle used by the corrected inequality form of
Exercise 9.37(b): `m` injective, weight-preserving lifts of every source object into
the target imply that the source sum is at most `1/m` times the target sum. -/
theorem sum_le_inv_mul_sum_of_injective_lifts
    {A B : Type*} [Fintype A] [Fintype B]
    (m : ℕ) (hm : 0 < m) (sourceWeight : A → ℝ) (targetWeight : B → ℝ)
    (htarget : ∀ b, 0 ≤ targetWeight b)
    (lift : A × Fin m → B) (hlift : Function.Injective lift)
    (hweight : ∀ z, targetWeight (lift z) = sourceWeight z.1) :
    ∑ a, sourceWeight a ≤
      (1 / (m : ℝ)) * ∑ b, targetWeight b := by
  classical
  have hsourceNonneg (a : A) : 0 ≤ sourceWeight a := by
    let z : A × Fin m := (a, ⟨0, hm⟩)
    rw [← hweight z]
    exact htarget _
  have hrestricted :
      (∑ z : A × Fin m, targetWeight (lift z)) ≤
        ∑ b : B, targetWeight b := by
    rw [← Finset.sum_image (s := (Finset.univ : Finset (A × Fin m)))
      (f := targetWeight) (g := lift) (fun _ _ _ _ h ↦ hlift h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      (fun b _ _ ↦ htarget b)
  have hliftSum : (∑ z : A × Fin m, targetWeight (lift z)) =
      (m : ℝ) * ∑ a : A, sourceWeight a := by
    rw [Fintype.sum_prod_type]
    simp_rw [hweight]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [hliftSum] at hrestricted
  rw [show (1 / (m : ℝ)) * ∑ b : B, targetWeight b =
      (∑ b : B, targetWeight b) / (m : ℝ) by ring]
  exact (le_div_iff₀ (by exact_mod_cast hm)).2 (by
    simpa [mul_comm] using hrestricted)

/-! ## Matching counts and explicit norm consequences: Exercise 9.38 -/

/-- Exercise 9.38(b): partite perfect matchings are at most all perfect matchings,
whose count is the odd double factorial. -/
theorem natCard_partitePerfectMatching_le_doubleFactorial
    (r k : ℕ) :
    Nat.card (PartitePerfectMatching (2 * r) k) ≤
      Nat.doubleFactorial (2 * r * k - 1) := by
  calc
    Nat.card (PartitePerfectMatching (2 * r) k) ≤
        Nat.card (PerfectMatchingCode (((2 * r) * k) / 2)) :=
      natCard_partitePerfectMatching_le_code (2 * r) k
    _ = Nat.doubleFactorial (2 * (((2 * r) * k) / 2) - 1) :=
      natCard_perfectMatchingCode _
    _ = Nat.doubleFactorial (2 * r * k - 1) := by
      have hhalf : ((2 * r) * k) / 2 = r * k := by
        rw [show (2 * r) * k = 2 * (r * k) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hhalf]
      congr 1
      simp [mul_assoc]

/-- The literal squared-factorial count printed in Exercise 9.38(c).  This weak
inequality factors through `(2m-1)!! ≤ (m!)²`, but it cannot imply the displayed
single-factorial `C_{q,k}` bound that follows it.  The corrected unordered-matching
bound `card_partitePerfectMatching_le_factorial_bound_strong` is proved below. -/
theorem natCard_partitePerfectMatching_le_factorial_bound
    (r k : ℕ) (hr : 0 < r) :
    (Nat.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        ((Nat.factorial (r * k) : ℝ) ^ 2) := by
  let m := r * k
  have hcardNat := natCard_partitePerfectMatching_le_doubleFactorial r k
  have hdfNat := oddDoubleFactorial_le_factorial_sq m
  have hindex : 2 * r * k - 1 = 2 * m - 1 := by simp [m, mul_assoc]
  rw [hindex] at hcardNat
  have hcard : (Nat.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
      (Nat.factorial m : ℝ) ^ 2 := by
    exact_mod_cast hcardNat.trans hdfNat
  have hratio : (1 : ℝ) ≤ (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    rw [le_div_iff₀ hrR]
    norm_num
    exact_mod_cast (show r ≤ 2 * r - 1 by omega)
  have hpow : (1 : ℝ) ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ m :=
    one_le_pow₀ hratio
  calc
    (Nat.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
        (Nat.factorial m : ℝ) ^ 2 := hcard
    _ ≤ (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ m *
        (Nat.factorial m : ℝ) ^ 2 := by
      exact (le_mul_iff_one_le_left (by positivity : 0 < (Nat.factorial m : ℝ) ^ 2)).2 hpow
    _ = (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        (Nat.factorial (r * k) : ℝ) ^ 2 := rfl

/-- Exercise 9.38(b), norm consequence.  The already established sharp low-degree theorem
immediately implies the book's coarser `q^{k/2}` estimate. -/
theorem homogeneous_uniformLpNorm_le_sqrt_two_mul
    (r k : ℕ) (hr : 0 < r) (f : {−1,1}^[n] → ℝ)
    (hdegree : fourierDegree f ≤ k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      Real.sqrt (2 * r : ℝ) ^ k * uniformLpNorm 2 f := by
  have hq : (2 : ℝ) ≤ 2 * r := by exact_mod_cast (Nat.mul_le_mul_left 2 hr)
  have hsharp := lowDegree_uniformLpNorm_le (2 * r : ℝ) hq f k hdegree
  have hroot : Real.sqrt ((2 * r : ℝ) - 1) ≤ Real.sqrt (2 * r : ℝ) := by
    exact Real.sqrt_le_sqrt (by linarith)
  exact hsharp.trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot k)
      (uniformLpNorm_nonneg 2 f))

/-- The constant-composition multinomial coefficient is at most the total number of
length-`rk` words on `r` symbols. -/
theorem multinomial_const_le_pow (r k : ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ ↦ k) ≤
      r ^ (r * k) := by
  let counts : Fin r → ℕ := fun _ ↦ k
  have hmem : counts ∈
      (Finset.univ : Finset (Fin r)).piAntidiag (r * k) := by
    rw [Finset.mem_piAntidiag]
    constructor
    · simp [counts]
    · simp
  have hsingle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin r)).piAntidiag (r * k))
    (f := fun counts : Fin r → ℕ ↦
      Nat.multinomial (Finset.univ : Finset (Fin r)) counts *
        ∏ i : Fin r, (1 : ℕ) ^ counts i)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simp only [one_pow, Finset.prod_const_one, mul_one] at hsingle
  have hexp := Finset.sum_pow_eq_sum_piAntidiag
    (Finset.univ : Finset (Fin r)) (fun _ ↦ (1 : ℕ)) (r * k)
  simp only [one_pow, Finset.prod_const_one, mul_one] at hexp
  have hexpNat : (∑ _i : Fin r, (1 : ℕ)) ^ (r * k) =
      ∑ counts ∈ (Finset.univ : Finset (Fin r)).piAntidiag (r * k),
        Nat.multinomial (Finset.univ : Finset (Fin r)) counts := by
    exact_mod_cast hexp
  rw [← hexpNat] at hsingle
  simpa [counts] using hsingle

/-- The factorial inequality underlying Exercise 9.38(d). -/
theorem factorial_mul_le_factorial_pow_mul_pow (r k : ℕ) :
    Nat.factorial (r * k) ≤
      Nat.factorial k ^ r * r ^ (r * k) := by
  let counts : Fin r → ℕ := fun _ ↦ k
  have hspec := Nat.multinomial_spec
    (Finset.univ : Finset (Fin r)) counts
  have hmulti := multinomial_const_le_pow r k
  have hleft : (∏ i : Fin r, Nat.factorial (counts i)) =
      Nat.factorial k ^ r := by simp [counts]
  have hsum : (∑ i : Fin r, counts i) = r * k := by simp [counts]
  rw [hleft, hsum] at hspec
  calc
    Nat.factorial (r * k) = Nat.factorial k ^ r *
        Nat.multinomial (Finset.univ : Finset (Fin r)) counts := hspec.symm
    _ ≤ Nat.factorial k ^ r * r ^ (r * k) :=
      Nat.mul_le_mul_left _ hmulti

/-- Exercise 9.38(c)'s improvement factor, with `q=2r`. -/
noncomputable def matchingImprovementConstant (r k : ℕ) : ℝ :=
  Real.rpow
    ((Nat.factorial (r * k) : ℝ) /
      ((Nat.factorial k : ℝ) ^ r * (r : ℝ) ^ (r * k)))
    (1 / (2 * r : ℝ))

/-- Exercise 9.38(d): the matching improvement factor is at most one. -/
theorem matchingImprovementConstant_le_one
    (r k : ℕ) (hr : 0 < r) :
    matchingImprovementConstant r k ≤ 1 := by
  let numerator : ℝ := Nat.factorial (r * k)
  let denominator : ℝ :=
    (Nat.factorial k : ℝ) ^ r * (r : ℝ) ^ (r * k)
  have hden : 0 < denominator := by
    dsimp [denominator]
    positivity
  have hfracNonneg : 0 ≤ numerator / denominator := by
    exact div_nonneg (by positivity) hden.le
  have hfrac : numerator / denominator ≤ 1 := by
    rw [div_le_one hden]
    dsimp [numerator, denominator]
    exact_mod_cast factorial_mul_le_factorial_pow_mul_pow r k
  unfold matchingImprovementConstant
  exact Real.rpow_le_one hfracNonneg hfrac (by positivity)

/-! ## The level-`k` parity-tuple model for Exercise 9.3 -/

universe u

/-- Sequentially choose `t` disjoint `d`-element blocks from a finite set of
remaining points. -/
def DisjointBlockChoices {α : Type u} [DecidableEq α]
    (remaining : Finset α) (d : ℕ) : ℕ → Type u
  | 0 => ULift.{u} Unit
  | t + 1 =>
      Σ block : ↥(remaining.powersetCard d),
        DisjointBlockChoices (remaining \ block.1) d t

/-- The list of blocks encoded by a sequential disjoint-block choice. -/
def DisjointBlockChoices.blocks
    {α : Type*} [DecidableEq α] {remaining : Finset α} {d : ℕ} :
    (t : ℕ) → DisjointBlockChoices remaining d t → List (Finset α)
  | 0, _ => []
  | t + 1, ⟨block, rest⟩ =>
      block.1 :: DisjointBlockChoices.blocks t rest

@[simp] theorem DisjointBlockChoices.blocks_length
    {α : Type*} [DecidableEq α] {remaining : Finset α} {d t : ℕ}
    (choice : DisjointBlockChoices remaining d t) :
    (choice.blocks t).length = t := by
  induction t generalizing remaining with
  | zero => simp [DisjointBlockChoices.blocks]
  | succ t ih =>
      rcases choice with ⟨block, rest⟩
      simp [DisjointBlockChoices.blocks, ih rest]

/-- Every chosen block has the requested cardinality. -/
theorem DisjointBlockChoices.blocks_card
    {α : Type*} [DecidableEq α] {remaining : Finset α} {d t : ℕ}
    (choice : DisjointBlockChoices remaining d t)
    {block : Finset α} (hblock : block ∈ choice.blocks t) :
    block.card = d := by
  induction t generalizing remaining with
  | zero => simp [DisjointBlockChoices.blocks] at hblock
  | succ t ih =>
      rcases choice with ⟨first, rest⟩
      simp only [DisjointBlockChoices.blocks, List.mem_cons] at hblock
      rcases hblock with rfl | hblock
      · exact (Finset.mem_powersetCard.1 first.2).2
      · exact ih rest hblock

/-- Every chosen block is contained in the initial remaining set. -/
theorem DisjointBlockChoices.blocks_subset
    {α : Type*} [DecidableEq α] {remaining : Finset α} {d t : ℕ}
    (choice : DisjointBlockChoices remaining d t)
    {block : Finset α} (hblock : block ∈ choice.blocks t) :
    block ⊆ remaining := by
  induction t generalizing remaining with
  | zero => simp [DisjointBlockChoices.blocks] at hblock
  | succ t ih =>
      rcases choice with ⟨first, rest⟩
      simp only [DisjointBlockChoices.blocks, List.mem_cons] at hblock
      rcases hblock with rfl | hblock
      · exact (Finset.mem_powersetCard.1 first.2).1
      · exact (ih rest hblock).trans (Finset.sdiff_subset.trans (by rfl))

/-- The chosen blocks are pairwise disjoint. -/
theorem DisjointBlockChoices.blocks_pairwiseDisjoint
    {α : Type*} [DecidableEq α] {remaining : Finset α} {d t : ℕ}
    (choice : DisjointBlockChoices remaining d t) :
    (choice.blocks t).Pairwise Disjoint := by
  induction t generalizing remaining with
  | zero => simp [DisjointBlockChoices.blocks]
  | succ t ih =>
      rcases choice with ⟨first, rest⟩
      rw [DisjointBlockChoices.blocks]
      rw [List.pairwise_cons]
      constructor
      · intro block hblock
        apply Finset.disjoint_left.2
        intro x hxFirst hxBlock
        have hsubset := DisjointBlockChoices.blocks_subset rest hblock
        have hxRemaining := hsubset hxBlock
        exact (Finset.mem_sdiff.1 hxRemaining).2 hxFirst
      · exact ih rest

/-- A sequential disjoint-block choice is determined by its block list. -/
theorem DisjointBlockChoices.ext_of_blocks_eq
    {α : Type u} [DecidableEq α] {remaining : Finset α} {d t : ℕ}
    (first second : DisjointBlockChoices remaining d t)
    (hblocks : first.blocks t = second.blocks t) : first = second := by
  induction t generalizing remaining with
  | zero =>
      change ULift.{u} Unit at first second
      rcases first with ⟨first⟩
      rcases second with ⟨second⟩
      cases first
      cases second
      rfl
  | succ t ih =>
      rcases first with ⟨firstBlock, firstRest⟩
      rcases second with ⟨secondBlock, secondRest⟩
      simp only [DisjointBlockChoices.blocks, List.cons.injEq] at hblocks
      have hblock : firstBlock = secondBlock :=
        Subtype.ext hblocks.1
      subst secondBlock
      have hrest : firstRest = secondRest := ih _ _ hblocks.2
      subst secondRest
      rfl

/-- Six disjoint `d`-blocks in `[n]`, in their book ordering. -/
abbrev SixDisjointBlockChoice (n d : ℕ) :=
  DisjointBlockChoices (Finset.univ : Finset (Fin n)) d 6

@[reducible] noncomputable def disjointBlockChoicesFintype
    {α : Type u} [DecidableEq α] (remaining : Finset α) (d : ℕ) :
    (t : ℕ) → Fintype (DisjointBlockChoices remaining d t)
  | 0 => by
      change Fintype (ULift.{u} Unit)
      infer_instance
  | t + 1 => by
      change Fintype (Σ block : ↥(remaining.powersetCard d),
        DisjointBlockChoices (remaining \ block.1) d t)
      letI (block : ↥(remaining.powersetCard d)) :
          Fintype (DisjointBlockChoices (remaining \ block.1) d t) :=
        disjointBlockChoicesFintype (remaining \ block.1) d t
      infer_instance

noncomputable instance
    {α : Type u} [DecidableEq α] (remaining : Finset α) (d t : ℕ) :
    Fintype (DisjointBlockChoices remaining d t) :=
  disjointBlockChoicesFintype remaining d t

/-- The `i`th of the six blocks. -/
def SixDisjointBlockChoice.block
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) (i : Fin 6) :
    Finset (Fin n) :=
  (choice.blocks 6).get
    ⟨i, by rw [DisjointBlockChoices.blocks_length]; exact i.isLt⟩

theorem SixDisjointBlockChoice.block_card
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) (i : Fin 6) :
    (choice.block i).card = d := by
  apply DisjointBlockChoices.blocks_card choice
  exact List.get_mem _ _

theorem SixDisjointBlockChoice.block_pairwiseDisjoint
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) :
    Pairwise (fun i j : Fin 6 ↦ Disjoint (choice.block i) (choice.block j)) := by
  intro i j hij
  have hp := DisjointBlockChoices.blocks_pairwiseDisjoint choice
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact hp.rel_get_of_lt hij
  · exact (hp.rel_get_of_lt hji).symm

/-- Cardinality of the type of one `d`-block chosen from `remaining`. -/
theorem natCard_powersetCardSubtype
    {α : Type u}
    (remaining : Finset α) (d : ℕ) :
    Nat.card ↥(remaining.powersetCard d) = remaining.card.choose d := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard]

/-- Exact cardinality of sequential disjoint-block choices. -/
theorem natCard_disjointBlockChoices
    {α : Type u} [DecidableEq α]
    (remaining : Finset α) (d t : ℕ) :
    Nat.card (DisjointBlockChoices remaining d t) =
      ∏ j ∈ Finset.range t, (remaining.card - j * d).choose d := by
  induction t generalizing remaining with
  | zero => simp [DisjointBlockChoices]
  | succ t ih =>
      rw [show DisjointBlockChoices remaining d (t + 1) =
        (Σ block : ↥(remaining.powersetCard d),
          DisjointBlockChoices (remaining \ block.1) d t) by rfl]
      rw [Nat.card_sigma]
      have hinner (block : ↥(remaining.powersetCard d)) :
          Nat.card (DisjointBlockChoices (remaining \ block.1) d t) =
            ∏ j ∈ Finset.range t,
              (remaining.card - (j + 1) * d).choose d := by
        rw [ih]
        have hmem := Finset.mem_powersetCard.1 block.2
        have hcard : (remaining \ block.1).card = remaining.card - d := by
          rw [Finset.card_sdiff_of_subset hmem.1, hmem.2]
        have hdle : d ≤ remaining.card := by
          rw [← hmem.2]
          exact Finset.card_le_card hmem.1
        apply Finset.prod_congr rfl
        intro j _
        rw [hcard]
        rw [Nat.sub_sub]
        congr 2
        ring
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_coe, Finset.card_powersetCard]
      rw [Finset.prod_range_succ']
      simp [mul_comm]

/-- The six-block choice cardinal is the sequential multinomial product. -/
theorem natCard_sixDisjointBlockChoice (n d : ℕ) :
    Nat.card (SixDisjointBlockChoice n d) =
      ∏ j ∈ Finset.range 6, (n - j * d).choose d := by
  rw [natCard_disjointBlockChoices]
  simp

/-- Telescoping factorial identity for sequential equal-size block choices. -/
theorem prod_choose_sub_mul_factorials
    (n d t : ℕ) (hdt : t * d ≤ n) :
    (∏ j ∈ Finset.range t, (n - j * d).choose d) *
        Nat.factorial d ^ t * Nat.factorial (n - t * d) =
      Nat.factorial n := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hadd : t * d + d ≤ n := by
        simpa [add_mul, add_comm, add_left_comm, add_assoc] using hdt
      have htd : t * d ≤ n := (Nat.le_add_right _ _).trans hadd
      have hdle : d ≤ n - t * d :=
        Nat.le_sub_of_add_le (by simpa [add_comm] using hadd)
      have hsub : n - (t + 1) * d = (n - t * d) - d := by
        rw [Nat.sub_sub]
        congr 2
        ring
      rw [Finset.prod_range_succ, pow_succ, hsub]
      have hchoose := Nat.choose_mul_factorial_mul_factorial hdle
      calc
        ((∏ j ∈ Finset.range t, (n - j * d).choose d) *
              (n - t * d).choose d) *
            (Nat.factorial d ^ t * Nat.factorial d) *
              Nat.factorial (n - t * d - d) =
            ((∏ j ∈ Finset.range t, (n - j * d).choose d) *
              Nat.factorial d ^ t) *
              ((n - t * d).choose d * Nat.factorial d *
                Nat.factorial (n - t * d - d)) := by ring
        _ = ((∏ j ∈ Finset.range t, (n - j * d).choose d) *
              Nat.factorial d ^ t) * Nat.factorial (n - t * d) := by
            rw [hchoose]
        _ = Nat.factorial n := by
          simpa [mul_assoc] using ih htd

/-- The seven-cell multinomial coefficient used in Exercise 9.3: six cells have
size `d`, and the residual cell has size `n-6d`. -/
def sixBlockMultinomial (n d : ℕ) : ℕ :=
  Nat.multinomial (Finset.univ : Finset (Fin 7))
    (fun i ↦ if (i : ℕ) < 6 then d else n - 6 * d)

/-- The sequential six-block cardinal equals the book's multinomial coefficient. -/
theorem natCard_sixDisjointBlockChoice_eq_multinomial
    (n d : ℕ) (hnd : 6 * d ≤ n) :
    Nat.card (SixDisjointBlockChoice n d) = sixBlockMultinomial n d := by
  let counts : Fin 7 → ℕ :=
    fun i ↦ if (i : ℕ) < 6 then d else n - 6 * d
  have hsum : (∑ i : Fin 7, counts i) = n := by
    simp [counts, Fin.sum_univ_succ]
    omega
  have hprod : (∏ i : Fin 7, Nat.factorial (counts i)) =
      Nat.factorial d ^ 6 * Nat.factorial (n - 6 * d) := by
    norm_num [counts, Fin.prod_univ_succ, pow_succ]
    ring
  have hspec := Nat.multinomial_spec
    (Finset.univ : Finset (Fin 7)) counts
  rw [hprod, hsum] at hspec
  have hseq := prod_choose_sub_mul_factorials n d 6 hnd
  rw [natCard_sixDisjointBlockChoice]
  unfold sixBlockMultinomial
  change (∏ j ∈ Finset.range 6, (n - j * d).choose d) =
    Nat.multinomial (Finset.univ : Finset (Fin 7)) counts
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (pow_pos (Nat.factorial_pos d) 6)
      (Nat.factorial_pos (n - 6 * d)))
  calc
    (∏ j ∈ Finset.range 6, (n - j * d).choose d) *
        (Nat.factorial d ^ 6 * Nat.factorial (n - 6 * d)) =
        Nat.factorial n := by simpa [mul_assoc] using hseq
    _ = Nat.multinomial (Finset.univ : Finset (Fin 7)) counts *
        (Nat.factorial d ^ 6 * Nat.factorial (n - 6 * d)) := by
      rw [← hspec]
      ring

/-- The six edges of the complete graph on four labeled vertices, in the order
`01,02,03,12,13,23`. -/
def k4EdgeEnds : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Edges incident to a vertex of `K₄`. -/
def k4IncidentEdges (v : Fin 4) : Finset (Fin 6) :=
  Finset.univ.filter fun edge ↦
    (k4EdgeEnds edge).1 = v ∨ (k4EdgeEnds edge).2 = v

theorem card_k4IncidentEdges (v : Fin 4) :
    (k4IncidentEdges v).card = 3 := by
  fin_cases v <;> decide

/-- Union of the three blocks labeling edges incident to `v`. -/
def SixDisjointBlockChoice.incidentSupport
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) (v : Fin 4) :
    Finset (Fin n) :=
  (k4IncidentEdges v).biUnion choice.block

theorem SixDisjointBlockChoice.incidentSupport_card
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) (v : Fin 4) :
    (choice.incidentSupport v).card = 3 * d := by
  unfold SixDisjointBlockChoice.incidentSupport
  have hpair : ((k4IncidentEdges v : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      choice.block := by
    intro i hi j hj hij
    exact choice.block_pairwiseDisjoint hij
  rw [Finset.card_biUnion hpair]
  simp_rw [choice.block_card]
  rw [Finset.sum_const, nsmul_eq_mul, card_k4IncidentEdges]
  norm_num

/-- A point belongs to at most one of the six disjoint blocks. -/
theorem SixDisjointBlockChoice.eq_of_mem_blocks
    {n d : ℕ} (choice : SixDisjointBlockChoice n d)
    {x : Fin n} {i j : Fin 6}
    (hi : x ∈ choice.block i) (hj : x ∈ choice.block j) : i = j := by
  by_contra hij
  exact Finset.disjoint_left.1 (choice.block_pairwiseDisjoint hij) hi hj

/-- Expanding a four-tuple's symmetric difference. -/
theorem tupleSymmDiff_finFour
    {α : Type*} [DecidableEq α] (sets : Fin 4 → Finset α) :
    tupleSymmDiff sets =
      sets 0 ∆ (sets 1 ∆ (sets 2 ∆ (sets 3 ∆ ∅))) := by
  rfl

/-- Every block labels one edge and hence occurs in exactly two of the four incident
supports; their total symmetric difference is empty. -/
theorem SixDisjointBlockChoice.tupleSymmDiff_incidentSupport
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) :
    tupleSymmDiff (fun v ↦ choice.incidentSupport v) = ∅ := by
  rw [tupleSymmDiff_finFour]
  ext x
  by_cases hexists : ∃ edge : Fin 6, x ∈ choice.block edge
  · rcases hexists with ⟨edge, hedge⟩
    have hmem (other : Fin 6) : x ∈ choice.block other ↔ other = edge := by
      constructor
      · intro hother
        exact choice.eq_of_mem_blocks hother hedge
      · rintro rfl
        exact hedge
    fin_cases edge <;>
      simp [SixDisjointBlockChoice.incidentSupport, k4IncidentEdges,
        k4EdgeEnds, Finset.mem_symmDiff, hmem]
  · have hnone (edge : Fin 6) : x ∉ choice.block edge := by
      intro hedge
      exact hexists ⟨edge, hedge⟩
    simp [SixDisjointBlockChoice.incidentSupport, k4IncidentEdges,
      Finset.mem_symmDiff, hnone]

/-- Recover an edge block as the intersection of its two endpoint supports. -/
theorem SixDisjointBlockChoice.block_eq_incidentSupport_inter
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) (edge : Fin 6) :
    choice.block edge =
      choice.incidentSupport (k4EdgeEnds edge).1 ∩
        choice.incidentSupport (k4EdgeEnds edge).2 := by
  ext x
  simp only [Finset.mem_inter]
  constructor
  · intro hx
    constructor
    · exact Finset.mem_biUnion.2
        ⟨edge, by simp [k4IncidentEdges], hx⟩
    · exact Finset.mem_biUnion.2
        ⟨edge, by simp [k4IncidentEdges], hx⟩
  · intro hx
    rcases Finset.mem_biUnion.1 hx.1 with ⟨first, hfirstIncident, hxFirst⟩
    rcases Finset.mem_biUnion.1 hx.2 with ⟨second, hsecondIncident, hxSecond⟩
    have hsame : first = second :=
      choice.eq_of_mem_blocks hxFirst hxSecond
    subst second
    have hedge : first = edge := by
      fin_cases edge <;> fin_cases first <;>
        simp [k4IncidentEdges, k4EdgeEnds] at hfirstIncident hsecondIncident ⊢
    subst first
    exact hxFirst

/-- The sum of all Walsh monomials at level `k`. -/
noncomputable def levelKPolynomial (k : ℕ) : {−1,1}^[n] → ℝ :=
  fun x ↦ ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
    monomial S x

/-- Fourier coefficients of the level-`k` monomial sum. -/
theorem fourierCoeff_levelKPolynomial
    (k : ℕ) (T : Finset (Fin n)) :
    fourierCoeff (levelKPolynomial (n := n) k) T =
      if T.card = k then 1 else 0 := by
  classical
  unfold fourierCoeff levelKPolynomial
  calc
    (𝔼 x, (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
        monomial S x) * monomial T x) =
        𝔼 x, ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
          monomial S x * monomial T x := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.sum_mul]
    _ = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
        𝔼 x, monomial S x * monomial T x := by
      rw [Finset.expect_sum_comm]
    _ = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
        if S = T then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro S _
      exact expect_monomial_mul S T
    _ = if T.card = k then 1 else 0 := by
      by_cases hT : T.card = k <;> simp [hT]

/-- The second moment of the level-`k` monomial sum is `n choose k`. -/
theorem expect_levelKPolynomial_sq
    (n k : ℕ) :
    (𝔼 x, levelKPolynomial (n := n) k x ^ 2) = (n.choose k : ℝ) := by
  have hinner : (𝔼 x, levelKPolynomial (n := n) k x ^ 2) =
      uniformInner (levelKPolynomial (n := n) k)
        (levelKPolynomial (n := n) k) := by
    unfold uniformInner
    rw [RCLike.wInner_cWeight_eq_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [hinner, parseval]
  simp_rw [fourierCoeff_levelKPolynomial]
  calc
    (∑ S : Finset (Fin n), (if S.card = k then (1 : ℝ) else 0) ^ 2) =
        ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k),
          (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hS : S.card = k <;> simp [hS]
    _ = ((Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k).card : ℝ) := by
      simp
    _ = (n.choose k : ℝ) := by
      have hfilter :
          (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
            Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
        ext S
        simp
      rw [hfilter, Finset.card_powersetCard]
      simp

/-- A tuple of level-`k` supports whose total symmetric difference is empty. -/
def LevelKParityTuple (n k q : ℕ) :=
  {sets : Fin q → Finset (Fin n) //
    tupleSymmDiff sets = ∅ ∧ ∀ j, (sets j).card = k}

noncomputable instance (n k q : ℕ) : Fintype (LevelKParityTuple n k q) := by
  unfold LevelKParityTuple
  exact Fintype.ofFinite _

/-- A canonical enumeration of one `k`-element support in a parity tuple. -/
noncomputable def LevelKParityTuple.enumeration
    {n k q : ℕ} (tuple : LevelKParityTuple n k q) (part : Fin q) :
    Fin k ≃ {x : Fin n // x ∈ tuple.1 part} := by
  letI : Fintype {x : Fin n // x ∈ tuple.1 part} := Fintype.ofFinite _
  exact (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact tuple.2.2 part)).symm

/-- The `(k!)^q` independent reorderings of the canonical support enumerations. -/
abbrev ParityTupleReordering (q k : ℕ) :=
  Fin q → Equiv.Perm (Fin k)

/-- Vertex labeling obtained by enumerating every support, then independently permuting
the `k` positions in every part. -/
noncomputable def LevelKParityTuple.assignedVertexLabel
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) :
    BookPartiteVertex q k → Fin n
  | ⟨part, pos⟩ => (tuple.enumeration part (reordering part pos)).1

theorem LevelKParityTuple.assignedVertexLabel_injective_on_part
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) (part : Fin q) :
    Function.Injective fun pos : Fin k ↦
      tuple.assignedVertexLabel reordering ⟨part, pos⟩ := by
  intro first second h
  change (tuple.enumeration part (reordering part first)).1 =
    (tuple.enumeration part (reordering part second)).1 at h
  apply (reordering part).injective
  exact (tuple.enumeration part).injective (Subtype.ext h)

/-- A label fiber of the assigned multipartite vertex labeling is equivalent to the set
of parts whose support contains that label. -/
noncomputable def LevelKParityTuple.assignedLabelFiberEquivPartFiber
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) (x : Fin n) :
    {v : BookPartiteVertex q k // tuple.assignedVertexLabel reordering v = x} ≃
      {part : Fin q // x ∈ tuple.1 part} where
  toFun v := ⟨v.1.1, by
    have hmem := (tuple.enumeration v.1.1 (reordering v.1.1 v.1.2)).2
    have hmem' : tuple.assignedVertexLabel reordering v.1 ∈ tuple.1 v.1.1 := hmem
    simpa only [v.2] using hmem'⟩
  invFun part :=
    ⟨⟨part.1,
      (reordering part.1).symm
        ((tuple.enumeration part.1).symm ⟨x, part.2⟩)⟩, by
      simp [LevelKParityTuple.assignedVertexLabel]⟩
  left_inv v := by
    rcases v with ⟨⟨part, pos⟩, hv⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (reordering part).injective
    rw [Equiv.apply_symm_apply]
    apply (tuple.enumeration part).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact hv.symm
  right_inv part := by
    apply Subtype.ext
    rfl

/-- Empty symmetric difference makes every assigned label fiber even. -/
theorem LevelKParityTuple.assignedVertexLabel_even_fiber
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) (x : Fin n) :
    Even (Nat.card
      {v : BookPartiteVertex q k // tuple.assignedVertexLabel reordering v = x}) := by
  rw [Nat.card_congr (tuple.assignedLabelFiberEquivPartFiber reordering x)]
  rw [natCard_subtype_eq_countP_ofFn]
  have hcount :
      (List.ofFn tuple.1).countP (fun S ↦ decide (x ∈ S)) =
        (List.ofFn fun i : Fin q ↦ i).countP
          (fun i ↦ decide (x ∈ tuple.1 i)) := by
    have hof : List.ofFn tuple.1 =
        (List.ofFn fun i : Fin q ↦ i).map tuple.1 := by
      symm
      change (List.ofFn fun i : Fin q ↦ i).map tuple.1 =
        List.ofFn (tuple.1 ∘ fun i : Fin q ↦ i)
      exact List.map_ofFn
    rw [hof, List.countP_map]
    rfl
  rw [← hcount]
  exact even_countP_of_tupleSymmDiff_eq_empty tuple.1 tuple.2.1 x

/-- Every parity tuple enumeration admits a compatible complete-partite perfect matching. -/
theorem LevelKParityTuple.exists_compatible_matching
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) :
    ∃ matching : GraphPartitePerfectMatching q k,
      MatchingCompatibleLabeling
        (tuple.assignedVertexLabel reordering) matching.1 :=
  exists_graphPartitePerfectMatching_compatible
    (tuple.assignedVertexLabel reordering)
    (tuple.assignedVertexLabel_injective_on_part reordering)
    (tuple.assignedVertexLabel_even_fiber reordering)

/-- Label set seen by one part of a vertex labeling. -/
def matchingLabelSet
    {n q k : ℕ} (label : BookPartiteVertex q k → Fin n) (part : Fin q) :
    Finset (Fin n) :=
  Finset.univ.image fun pos : Fin k ↦ label ⟨part, pos⟩

/-- Assigned labels recover exactly the original parity-tuple supports. -/
theorem LevelKParityTuple.matchingLabelSet_assignedVertexLabel
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) (part : Fin q) :
    matchingLabelSet (tuple.assignedVertexLabel reordering) part = tuple.1 part := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨pos, _, rfl⟩
    exact (tuple.enumeration part (reordering part pos)).2
  · intro hx
    let element : {x : Fin n // x ∈ tuple.1 part} := ⟨x, hx⟩
    let pos : Fin k := (reordering part).symm ((tuple.enumeration part).symm element)
    apply Finset.mem_image.2
    refine ⟨pos, Finset.mem_univ _, ?_⟩
    simp [pos, element, LevelKParityTuple.assignedVertexLabel]

/-- A perfect matching together with a compatible vertex labeling.  Compatibility makes
the vertex labeling equivalent to the book's edge labeling. -/
def GraphMatchingLabeling (q k n : ℕ) :=
  {data : GraphPartitePerfectMatching q k × (BookPartiteVertex q k → Fin n) //
    MatchingCompatibleLabeling data.2 data.1.1}

noncomputable instance (q k n : ℕ) : Fintype (GraphMatchingLabeling q k n) := by
  unfold GraphMatchingLabeling
  exact Fintype.ofFinite _

/-- Choose the compatible perfect matching furnished by the even-fiber theorem. -/
noncomputable def LevelKParityTuple.chosenCompatibleMatching
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) :
    GraphPartitePerfectMatching q k :=
  (tuple.exists_compatible_matching reordering).choose

theorem LevelKParityTuple.chosenCompatibleMatching_spec
    {n k q : ℕ} (tuple : LevelKParityTuple n k q)
    (reordering : ParityTupleReordering q k) :
    MatchingCompatibleLabeling (tuple.assignedVertexLabel reordering)
      (tuple.chosenCompatibleMatching reordering).1 :=
  (tuple.exists_compatible_matching reordering).choose_spec

/-- Lift a parity tuple and one of its `(k!)^q` enumerations to a compatible labeled
perfect matching. -/
noncomputable def parityTupleMatchingLift
    {n k q : ℕ} :
    LevelKParityTuple n k q × ParityTupleReordering q k →
      GraphMatchingLabeling q k n
  | (tuple, reordering) =>
      ⟨(tuple.chosenCompatibleMatching reordering,
          tuple.assignedVertexLabel reordering),
        tuple.chosenCompatibleMatching_spec reordering⟩

/-- The parity-tuple matching lift is injective. -/
theorem parityTupleMatchingLift_injective
    {n k q : ℕ} :
    Function.Injective
      (parityTupleMatchingLift :
        LevelKParityTuple n k q × ParityTupleReordering q k →
          GraphMatchingLabeling q k n) := by
  rintro ⟨firstTuple, firstReordering⟩ ⟨secondTuple, secondReordering⟩ hlift
  have hdata := congrArg Subtype.val hlift
  have hlabel : firstTuple.assignedVertexLabel firstReordering =
      secondTuple.assignedVertexLabel secondReordering :=
    congrArg Prod.snd hdata
  have htuple : firstTuple = secondTuple := by
    apply Subtype.ext
    funext part
    calc
      firstTuple.1 part =
          matchingLabelSet (firstTuple.assignedVertexLabel firstReordering) part :=
        (firstTuple.matchingLabelSet_assignedVertexLabel firstReordering part).symm
      _ = matchingLabelSet (secondTuple.assignedVertexLabel secondReordering) part := by
        rw [hlabel]
      _ = secondTuple.1 part :=
        secondTuple.matchingLabelSet_assignedVertexLabel secondReordering part
  subst secondTuple
  have hreordering : firstReordering = secondReordering := by
    funext part
    apply Equiv.ext
    intro pos
    apply (firstTuple.enumeration part).injective
    apply Subtype.ext
    exact congrFun hlabel ⟨part, pos⟩
  subst secondReordering
  rfl

/-- Cardinality of the independent tuple reorderings. -/
theorem card_parityTupleReordering (q k : ℕ) :
    Fintype.card (ParityTupleReordering q k) = Nat.factorial k ^ q := by
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fin]

/-- Absolute Fourier-product weight of one parity tuple. -/
noncomputable def parityTupleFourierWeight
    {n k q : ℕ} (f : {−1,1}^[n] → ℝ)
    (tuple : LevelKParityTuple n k q) : ℝ :=
  ∏ part, |fourierCoeff f (tuple.1 part)|

/-- Absolute Fourier-product weight of one compatible labeled matching. -/
noncomputable def matchingLabelingFourierWeight
    {n k q : ℕ} (f : {−1,1}^[n] → ℝ)
    (labeled : GraphMatchingLabeling q k n) : ℝ :=
  ∏ part, |fourierCoeff f (matchingLabelSet labeled.1.2 part)|

theorem parityTupleMatchingLift_weight
    {n k q : ℕ} (f : {−1,1}^[n] → ℝ)
    (z : LevelKParityTuple n k q × ParityTupleReordering q k) :
    matchingLabelingFourierWeight f (parityTupleMatchingLift z) =
      parityTupleFourierWeight f z.1 := by
  rcases z with ⟨tuple, reordering⟩
  unfold matchingLabelingFourierWeight parityTupleFourierWeight
  apply Finset.prod_congr rfl
  intro part _
  change |fourierCoeff f
      (matchingLabelSet (tuple.assignedVertexLabel reordering) part)| =
    |fourierCoeff f (tuple.1 part)|
  rw [tuple.matchingLabelSet_assignedVertexLabel reordering part]

/-- Corrected form of Exercise 9.37(b): the matching-label expression is an
overcount, not an equality.  The printed equality fails because a label appearing in
four or more parts admits multiple perfect pairings. -/
theorem parityTuple_sum_le_matchingLabeling_sum
    (n k q : ℕ) (f : {−1,1}^[n] → ℝ) :
    ∑ tuple : LevelKParityTuple n k q, parityTupleFourierWeight f tuple ≤
      (1 / ((Nat.factorial k : ℝ) ^ q)) *
        ∑ labeled : GraphMatchingLabeling q k n,
          matchingLabelingFourierWeight f labeled := by
  classical
  let m : ℕ := Nat.factorial k ^ q
  have hm : 0 < m := pow_pos (Nat.factorial_pos k) q
  let reorderEquiv : ParityTupleReordering q k ≃ Fin m :=
    Fintype.equivFinOfCardEq (by
      dsimp [m]
      exact card_parityTupleReordering q k)
  let lift : LevelKParityTuple n k q × Fin m → GraphMatchingLabeling q k n :=
    fun z ↦ parityTupleMatchingLift (z.1, reorderEquiv.symm z.2)
  have hlift : Function.Injective lift := by
    rintro ⟨firstTuple, firstIndex⟩ ⟨secondTuple, secondIndex⟩ heq
    have hpairs := parityTupleMatchingLift_injective heq
    have hfirst : firstTuple = secondTuple :=
      congrArg (fun pair ↦ pair.1) hpairs
    have hsecond : reorderEquiv.symm firstIndex = reorderEquiv.symm secondIndex :=
      congrArg (fun pair ↦ pair.2) hpairs
    exact Prod.ext hfirst (reorderEquiv.symm.injective hsecond)
  have hweight (z : LevelKParityTuple n k q × Fin m) :
      matchingLabelingFourierWeight f (lift z) =
        parityTupleFourierWeight f z.1 := by
    exact parityTupleMatchingLift_weight f _
  simpa [m] using sum_le_inv_mul_sum_of_injective_lifts
    m hm (parityTupleFourierWeight f) (matchingLabelingFourierWeight f)
    (fun labeled ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    lift hlift hweight

/-- A function is Fourier-homogeneous of degree `k` when every nonzero coefficient
lies on level `k`. -/
def IsFourierHomogeneous
    (f : {−1,1}^[n] → ℝ) (k : ℕ) : Prop :=
  ∀ S, fourierCoeff f S ≠ 0 → S.card = k

/-- Under homogeneity, the absolute XOR-tuple sum is exactly the sum over
`LevelKParityTuple`. -/
theorem sum_abs_fourierCoeff_tupleSymmDiff_eq_parityTuple_sum
    (q k : ℕ) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (∑ sets ∈ (Finset.univ.filter fun sets : Fin q → Finset (Fin n) ↦
        tupleSymmDiff sets = ∅),
        |∏ part, fourierCoeff f (sets part)|) =
      ∑ tuple : LevelKParityTuple n k q,
        parityTupleFourierWeight f tuple := by
  classical
  let xorZero : (Fin q → Finset (Fin n)) → Prop :=
    fun sets ↦ tupleSymmDiff sets = ∅
  let good : (Fin q → Finset (Fin n)) → Prop :=
    fun sets ↦ xorZero sets ∧ ∀ part, (sets part).card = k
  have hzero (sets : Fin q → Finset (Fin n))
      (hxor : xorZero sets) (hnot : ¬good sets) :
      |∏ part, fourierCoeff f (sets part)| = 0 := by
    have hbad : ∃ part, (sets part).card ≠ k := by
      by_contra hall
      apply hnot
      refine ⟨hxor, ?_⟩
      intro part
      exact not_ne_iff.mp (not_exists.mp hall part)
    rcases hbad with ⟨part, hpart⟩
    have hcoeff : fourierCoeff f (sets part) = 0 := by
      by_contra hne
      exact hpart (hf (sets part) hne)
    rw [abs_eq_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ part) hcoeff
  calc
    (∑ sets ∈ (Finset.univ.filter xorZero),
        |∏ part, fourierCoeff f (sets part)|) =
        ∑ sets ∈ (Finset.univ.filter good),
          |∏ part, fourierCoeff f (sets part)| := by
      symm
      apply Finset.sum_subset
      · intro sets hgood
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgood ⊢
        exact hgood.1
      · intro sets hxor hnotGood
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxor hnotGood
        exact hzero sets hxor hnotGood
    _ = ∑ tuple : LevelKParityTuple n k q,
        parityTupleFourierWeight f tuple := by
      let e : LevelKParityTuple n k q ≃
          {sets : Fin q → Finset (Fin n) // good sets} :=
        { toFun := fun tuple ↦ ⟨tuple.1, tuple.2⟩
          invFun := fun tuple ↦ ⟨tuple.1, tuple.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsum :
          (∑ tuple : LevelKParityTuple n k q,
            parityTupleFourierWeight f tuple) =
          ∑ tuple : {sets : Fin q → Finset (Fin n) // good sets},
            ∏ part, |fourierCoeff f (tuple.1 part)| := by
        apply Fintype.sum_equiv e
        intro tuple
        rfl
      rw [hsum]
      rw [Finset.sum_subtype (p := good) (Finset.univ.filter good) (by simp)]
      apply Finset.sum_congr rfl
      intro tuple _
      exact Finset.abs_prod (Finset.univ : Finset (Fin q))
        (fun part ↦ fourierCoeff f (tuple.1 part))

/-- Corrected Exercise 9.37(a,b): a homogeneous even moment is bounded by the
matching-label overcount. -/
theorem homogeneous_evenMoment_le_matchingLabeling_sum
    (r k : ℕ) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (𝔼 x, f x ^ (2 * r)) ≤
      (1 / ((Nat.factorial k : ℝ) ^ (2 * r))) *
        ∑ labeled : GraphMatchingLabeling (2 * r) k n,
          matchingLabelingFourierWeight f labeled := by
  calc
    (𝔼 x, f x ^ (2 * r)) ≤
        ∑ sets ∈ (Finset.univ.filter
          fun sets : Fin (2 * r) → Finset (Fin n) ↦ tupleSymmDiff sets = ∅),
          |∏ part, fourierCoeff f (sets part)| :=
      expect_pow_le_sum_abs_fourierCoeff_of_tupleSymmDiff_empty (2 * r) f
    _ = ∑ tuple : LevelKParityTuple n k (2 * r),
        parityTupleFourierWeight f tuple :=
      sum_abs_fourierCoeff_tupleSymmDiff_eq_parityTuple_sum (2 * r) k f hf
    _ ≤ (1 / ((Nat.factorial k : ℝ) ^ (2 * r))) *
        ∑ labeled : GraphMatchingLabeling (2 * r) k n,
          matchingLabelingFourierWeight f labeled :=
      parityTuple_sum_le_matchingLabeling_sum n k (2 * r) f

/-! ### Two-regular Finner contraction -/

/-- Fubini for a finite vector with its last coordinate split off. -/
theorem expect_fin_snoc
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (m : ℕ)
    (f : (Fin (m + 1) → Ω) → ℝ) :
    (𝔼 z, f z) = 𝔼 y : Fin m → Ω, 𝔼 a : Ω, f (Fin.snoc y a) := by
  rw [← Fintype.expect_equiv (finSnocEquiv m Ω)
    (fun z : ((Fin m → Ω) × Ω) ↦ f (finSnocEquiv m Ω z)) f
    (fun _ ↦ rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rfl

/-- Split two distinct factors out of a finite product. -/
theorem prod_eq_mul_mul_prod_erase_two
    {P : Type*} [Fintype P] [DecidableEq P]
    (a b : P) (hab : a ≠ b) (F : P → ℝ) :
    (∏ p, F p) = F a * F b *
      ∏ p ∈ (Finset.univ.erase a).erase b, F p := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.mul_prod_erase _ _ hb]
  ring

/-- Finner's inequality for a two-regular finite dependency system.  This is the
abstract form of the `rk` successive Cauchy--Schwarz steps in Exercise 9.37(d). -/
theorem uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular
    {Ω P : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P]
    (m : ℕ) (deps : P → Finset (Fin m))
    (hdegree : ∀ edge : Fin m,
      Nat.card {part : P // edge ∈ deps part} = 2)
    (g : P → (Fin m → Ω) → ℝ)
    (hg : ∀ part assignment, 0 ≤ g part assignment)
    (hdepends : ∀ part, DependsOn (g part) {edge | edge ∈ deps part}) :
    (𝔼 assignment, ∏ part, g part assignment) ≤
      ∏ part, Real.sqrt (𝔼 assignment, g part assignment ^ 2) := by
  classical
  induction m with
  | zero =>
      let empty : Fin 0 → Ω := Matrix.vecEmpty
      have hleft : (𝔼 assignment : Fin 0 → Ω, ∏ part, g part assignment) =
          ∏ part, g part empty := by
        calc
          (𝔼 assignment : Fin 0 → Ω, ∏ part, g part assignment) =
              𝔼 _assignment : Fin 0 → Ω, ∏ part, g part empty := by
            apply Finset.expect_congr rfl
            intro assignment _
            apply Finset.prod_congr rfl
            intro part _
            congr 1
            exact Subsingleton.elim assignment empty
          _ = ∏ part, g part empty := by simp
      rw [hleft]
      apply le_of_eq
      apply Finset.prod_congr rfl
      intro part _
      calc
        g part empty = |g part empty| := (abs_of_nonneg (hg _ _)).symm
        _ = Real.sqrt (g part empty ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ = Real.sqrt (𝔼 assignment : Fin 0 → Ω,
            g part assignment ^ 2) := by
          congr 1
          symm
          calc
            (𝔼 assignment : Fin 0 → Ω, g part assignment ^ 2) =
                𝔼 _assignment : Fin 0 → Ω, g part empty ^ 2 := by
              apply Finset.expect_congr rfl
              intro assignment _
              congr 2
              exact Subsingleton.elim assignment empty
            _ = g part empty ^ 2 := by simp
  | succ m ih =>
      let last := Fin.last m
      let incident := {part : P // last ∈ deps part}
      have hcard : Fintype.card incident = 2 := by
        rw [← Nat.card_eq_fintype_card]
        exact hdegree last
      let edgeParts : Fin 2 ≃ incident :=
        (Fintype.equivFinOfCardEq hcard).symm
      let first : P := (edgeParts 0).1
      let second : P := (edgeParts 1).1
      have hfirst : last ∈ deps first := (edgeParts 0).2
      have hsecond : last ∈ deps second := (edgeParts 1).2
      have hne : first ≠ second := by
        intro h
        have : (0 : Fin 2) = 1 := by
          apply edgeParts.injective
          apply Subtype.ext
          exact h
        norm_num at this
      have hincident (part : P) :
          last ∈ deps part ↔ part = first ∨ part = second := by
        constructor
        · intro hp
          obtain ⟨i, hi⟩ := edgeParts.surjective ⟨part, hp⟩
          fin_cases i
          · exact Or.inl (congrArg Subtype.val hi).symm
          · exact Or.inr (congrArg Subtype.val hi).symm
        · rintro (rfl | rfl)
          · exact hfirst
          · exact hsecond
      let base : Ω := Classical.choice inferInstance
      let deps' : P → Finset (Fin m) := fun part =>
        Finset.univ.filter fun edge => edge.castSucc ∈ deps part
      let G : P → (Fin m → Ω) → ℝ := fun part assignment =>
        if last ∈ deps part then
          Real.sqrt (𝔼 value : Ω, g part (Fin.snoc assignment value) ^ 2)
        else g part (Fin.snoc assignment base)
      have hslice (part : P) (hp : last ∉ deps part)
          (assignment : Fin m → Ω) (value : Ω) :
          g part (Fin.snoc assignment value) =
            g part (Fin.snoc assignment base) := by
        apply hdepends part
        intro edge
        refine Fin.lastCases ?_ (fun i => ?_) edge <;> intro hedge
        · change last ∈ deps part at hedge
          exact False.elim (hp hedge)
        · simp only [Fin.snoc_castSucc]
      have hGnonneg (part : P) (assignment : Fin m → Ω) :
          0 ≤ G part assignment := by
        dsimp [G]
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact hg _ _
      have hGdepends (part : P) :
          DependsOn (G part) {edge | edge ∈ deps' part} := by
        intro x y hxy
        dsimp [G]
        split_ifs with hp
        · congr 1
          apply Finset.expect_congr rfl
          intro value _
          congr 1
          apply hdepends part
          intro edge
          refine Fin.lastCases ?_ (fun i => ?_) edge <;> intro hedge
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc]
            apply hxy i
            change i ∈ deps' part
            simp only [deps', Finset.mem_filter, Finset.mem_univ, true_and]
            exact hedge
        · apply hdepends part
          intro edge
          refine Fin.lastCases ?_ (fun i => ?_) edge <;> intro hedge
          · change last ∈ deps part at hedge
            exact False.elim (hp hedge)
          · simp only [Fin.snoc_castSucc]
            apply hxy i
            change i ∈ deps' part
            simp only [deps', Finset.mem_filter, Finset.mem_univ, true_and]
            exact hedge
      have hdegree' (edge : Fin m) :
          Nat.card {part : P // edge ∈ deps' part} = 2 := by
        simpa [deps'] using hdegree edge.castSucc
      have hpoint (assignment : Fin m → Ω) :
          (𝔼 value : Ω, ∏ part, g part (Fin.snoc assignment value)) ≤
            ∏ part, G part assignment := by
        let C : ℝ := ∏ part ∈ (Finset.univ.erase first).erase second,
          g part (Fin.snoc assignment base)
        have hC : 0 ≤ C := Finset.prod_nonneg fun part _ => hg _ _
        have hrest (value : Ω) :
            (∏ part ∈ (Finset.univ.erase first).erase second,
              g part (Fin.snoc assignment value)) = C := by
          apply Finset.prod_congr rfl
          intro part hpart
          have hpairs : part ≠ second ∧ part ≠ first := by simpa using hpart
          have hpfirst : part ≠ first := hpairs.2
          have hpsecond : part ≠ second := hpairs.1
          apply hslice part
          simp [hincident part, hpfirst, hpsecond]
        have hsplit (value : Ω) :
            (∏ part, g part (Fin.snoc assignment value)) =
              g first (Fin.snoc assignment value) *
                g second (Fin.snoc assignment value) * C := by
          rw [prod_eq_mul_mul_prod_erase_two first second hne]
          rw [hrest]
        have hholder :
            (𝔼 value : Ω,
              g first (Fin.snoc assignment value) *
                g second (Fin.snoc assignment value)) ≤
              uniformLpNorm 2 (fun value : Ω =>
                g first (Fin.snoc assignment value)) *
              uniformLpNorm 2 (fun value : Ω =>
                g second (Fin.snoc assignment value)) := by
          have hinner :
              (𝔼 value : Ω,
                g first (Fin.snoc assignment value) *
                  g second (Fin.snoc assignment value)) =
                uniformInner
                  (fun value : Ω => g first (Fin.snoc assignment value))
                  (fun value : Ω => g second (Fin.snoc assignment value)) := by
            unfold uniformInner
            rw [RCLike.wInner_cWeight_eq_expect]
            apply Finset.expect_congr rfl
            intro value _
            simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
            ring
          rw [hinner]
          exact uniformInner_le_uniformLpNorm_mul
            Real.HolderConjugate.two_two _ _
        calc
          (𝔼 value : Ω, ∏ part, g part (Fin.snoc assignment value)) =
              (𝔼 value : Ω,
                g first (Fin.snoc assignment value) *
                  g second (Fin.snoc assignment value)) * C := by
            simp_rw [hsplit]
            have hfun :
                (fun value : Ω =>
                  g first (Fin.snoc assignment value) *
                    g second (Fin.snoc assignment value) * C) =
                (fun value : Ω => C *
                  (g first (Fin.snoc assignment value) *
                    g second (Fin.snoc assignment value))) := by
              funext value
              ring
            rw [hfun, ← Finset.mul_expect]
            ring
          _ ≤ (uniformLpNorm 2 (fun value : Ω =>
                g first (Fin.snoc assignment value)) *
              uniformLpNorm 2 (fun value : Ω =>
                g second (Fin.snoc assignment value))) * C :=
            mul_le_mul_of_nonneg_right hholder hC
          _ = G first assignment * G second assignment * C := by
            rw [uniformLpNorm_two_eq_sqrt_expect_sq,
              uniformLpNorm_two_eq_sqrt_expect_sq]
            simp [G, hfirst, hsecond]
          _ = ∏ part, G part assignment := by
            rw [prod_eq_mul_mul_prod_erase_two first second hne]
            congr 2
            apply Finset.prod_congr rfl
            intro part hpart
            have hpairs : part ≠ second ∧ part ≠ first := by simpa using hpart
            have hpfirst : part ≠ first := hpairs.2
            have hpsecond : part ≠ second := hpairs.1
            simp [G, hincident part, hpfirst, hpsecond]
      have hGsq (part : P) :
          (𝔼 assignment : Fin m → Ω, G part assignment ^ 2) =
            𝔼 assignment : Fin (m + 1) → Ω, g part assignment ^ 2 := by
        rw [expect_fin_snoc]
        by_cases hp : last ∈ deps part
        · apply Finset.expect_congr rfl
          intro assignment _
          simp only [G, if_pos hp]
          rw [Real.sq_sqrt]
          exact Finset.expect_nonneg fun value _ => sq_nonneg _
        · apply Finset.expect_congr rfl
          intro assignment _
          simp only [G, if_neg hp]
          rw [show (𝔼 value : Ω,
              g part (Fin.snoc assignment value) ^ 2) =
              g part (Fin.snoc assignment base) ^ 2 by
            calc
              (𝔼 value : Ω, g part (Fin.snoc assignment value) ^ 2) =
                  𝔼 _value : Ω,
                    g part (Fin.snoc assignment base) ^ 2 := by
                apply Finset.expect_congr rfl
                intro value _
                rw [hslice part hp assignment value]
              _ = g part (Fin.snoc assignment base) ^ 2 := by simp]
      rw [expect_fin_snoc]
      calc
        (𝔼 assignment : Fin m → Ω,
            𝔼 value : Ω, ∏ part, g part (Fin.snoc assignment value)) ≤
            𝔼 assignment : Fin m → Ω, ∏ part, G part assignment := by
          exact Finset.expect_le_expect fun assignment _ => hpoint assignment
        _ ≤ ∏ part,
            Real.sqrt (𝔼 assignment : Fin m → Ω, G part assignment ^ 2) :=
          ih deps' hdegree' G hGnonneg hGdepends
        _ = ∏ part,
            Real.sqrt (𝔼 assignment : Fin (m + 1) → Ω,
              g part assignment ^ 2) := by
          apply Finset.prod_congr rfl
          intro part _
          rw [hGsq]

/-- Coordinate-free form of the two-regular Finner contraction, obtained by
transporting an arbitrary finite edge type to its canonical `Fin` model. -/
theorem uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular_finite
    {Ω P E : Type*} [Fintype Ω] [Nonempty Ω] [Fintype P] [Fintype E]
    [DecidableEq E]
    (deps : P → Finset E)
    (hdegree : ∀ edge : E,
      Nat.card {part : P // edge ∈ deps part} = 2)
    (g : P → (E → Ω) → ℝ)
    (hg : ∀ part assignment, 0 ≤ g part assignment)
    (hdepends : ∀ part, DependsOn (g part) {edge | edge ∈ deps part}) :
    (𝔼 assignment, ∏ part, g part assignment) ≤
      ∏ part, Real.sqrt (𝔼 assignment, g part assignment ^ 2) := by
  classical
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let deps' : P → Finset (Fin (Fintype.card E)) := fun part =>
    Finset.univ.filter fun edge => e edge ∈ deps part
  let g' : P → (Fin (Fintype.card E) → Ω) → ℝ := fun part assignment =>
    g part (assignment ∘ e.symm)
  have hdegree' (edge : Fin (Fintype.card E)) :
      Nat.card {part : P // edge ∈ deps' part} = 2 := by
    simpa [deps'] using hdegree (e edge)
  have hg' (part : P) (assignment : Fin (Fintype.card E) → Ω) :
      0 ≤ g' part assignment := hg _ _
  have hdepends' (part : P) :
      DependsOn (g' part) {edge | edge ∈ deps' part} := by
    intro x y hxy
    apply hdepends part
    intro edge hedge
    change x (e.symm edge) = y (e.symm edge)
    apply hxy
    change e.symm edge ∈ deps' part
    simp [deps', show edge ∈ deps part from hedge]
  have hmain := uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular
    (Fintype.card E) deps' hdegree' g' hg' hdepends'
  have hleft :
      (𝔼 assignment : E → Ω, ∏ part, g part assignment) =
        𝔼 assignment : Fin (Fintype.card E) → Ω, ∏ part, g' part assignment := by
    let pe : (E → Ω) ≃ (Fin (Fintype.card E) → Ω) :=
      Equiv.piCongrLeft (fun _ : Fin (Fintype.card E) => Ω) e.symm
    apply Fintype.expect_equiv pe
    intro assignment
    apply Finset.prod_congr rfl
    intro part _
    congr 1
    funext edge
    simp [pe, e]
  have hright (part : P) :
      (𝔼 assignment : E → Ω, g part assignment ^ 2) =
        𝔼 assignment : Fin (Fintype.card E) → Ω, g' part assignment ^ 2 := by
    let pe : (E → Ω) ≃ (Fin (Fintype.card E) → Ω) :=
      Equiv.piCongrLeft (fun _ : Fin (Fintype.card E) => Ω) e.symm
    apply Fintype.expect_equiv pe
    intro assignment
    congr 2
    funext edge
    simp [pe, e]
  rw [hleft]
  calc
    (𝔼 assignment : Fin (Fintype.card E) → Ω, ∏ part, g' part assignment) ≤
        ∏ part, Real.sqrt
          (𝔼 assignment : Fin (Fintype.card E) → Ω, g' part assignment ^ 2) := hmain
    _ = ∏ part, Real.sqrt (𝔼 assignment : E → Ω, g part assignment ^ 2) := by
      apply Finset.prod_congr rfl
      intro part _
      rw [hright]

/-- Two vertices incident to the same edge of a matching either coincide or are
the two adjacent endpoints of that edge. -/
theorem matching_eq_or_adj_of_toEdge_eq
    {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) (v w : M.verts)
    (h : hM.toEdge v = hM.toEdge w) :
    v = w ∨ M.Adj v w := by
  let edge := hM.toEdge v
  have hv : v.1 ∈ (edge.1 : Sym2 V) := hM.mem_coe_toEdge v.property
  have hw : w.1 ∈ (edge.1 : Sym2 V) := by
    change w.1 ∈ ((hM.toEdge v).1 : Sym2 V)
    rw [h]
    exact hM.mem_coe_toEdge w.property
  rcases edge with ⟨⟨u, z⟩, huz⟩
  change v.1 ∈ s(u, z) at hv
  change w.1 ∈ s(u, z) at hw
  rw [Sym2.mem_iff] at hv hw
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · left
    exact Subtype.ext (hv.trans hw.symm)
  · right
    simpa [hv, hw] using huz
  · right
    simpa [hv, hw] using huz.symm
  · left
    exact Subtype.ext (hv.trans hw.symm)

/-- Edges of a perfect matching incident to one part of the complete multipartite
graph. -/
noncomputable def graphMatchingPartEdges
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    Finset matching.1.edgeSet := by
  classical
  letI : Fintype matching.1.edgeSet := Fintype.ofFinite _
  exact Finset.univ.filter fun edge =>
    ∃ pos : Fin k,
      (⟨part, pos⟩ : BookPartiteVertex q k) ∈ (edge.1 : Sym2 _)

theorem mem_graphMatchingPartEdges_iff
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (part : Fin q) (edge : matching.1.edgeSet) :
    edge ∈ graphMatchingPartEdges matching part ↔
      ∃ pos : Fin k,
        (⟨part, pos⟩ : BookPartiteVertex q k) ∈ (edge.1 : Sym2 _) := by
  simp [graphMatchingPartEdges]

/-- The matching edge incident to a specified vertex of a part. -/
noncomputable def graphMatchingPartEdge
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (part : Fin q) (pos : Fin k) : matching.1.edgeSet :=
  matching.2.1.toEdge ⟨⟨part, pos⟩, matching.2.2 _⟩

theorem graphMatchingPartEdge_mem
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (part : Fin q) (pos : Fin k) :
    graphMatchingPartEdge matching part pos ∈
      graphMatchingPartEdges matching part := by
  rw [mem_graphMatchingPartEdges_iff]
  refine ⟨pos, ?_⟩
  exact matching.2.1.mem_coe_toEdge (matching.2.2 _)

theorem graphMatchingPartEdge_injective
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (part : Fin q) : Function.Injective (graphMatchingPartEdge matching part) := by
  intro first second hedge
  have hpairs := matching_eq_or_adj_of_toEdge_eq matching.2.1
    ⟨⟨part, first⟩, matching.2.2 _⟩
    ⟨⟨part, second⟩, matching.2.2 _⟩ hedge
  rcases hpairs with heq | hadj
  · exact congrArg (fun v : matching.1.verts => v.1.2) heq
  · have hgraph := matching.1.adj_sub hadj
    change part ≠ part at hgraph
    exact False.elim (hgraph rfl)

/-- The `k` vertices of a part are incident to exactly `k` distinct matching
edges. -/
noncomputable def graphMatchingPartEdgeEquiv
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    Fin k ≃ {edge // edge ∈ graphMatchingPartEdges matching part} := by
  let toEdge : Fin k →
      {edge // edge ∈ graphMatchingPartEdges matching part} :=
    fun pos => ⟨graphMatchingPartEdge matching part pos,
      graphMatchingPartEdge_mem matching part pos⟩
  apply Equiv.ofBijective toEdge
  constructor
  · intro first second hedge
    exact graphMatchingPartEdge_injective matching part
      (congrArg Subtype.val hedge)
  · rintro ⟨edge, hedge⟩
    rw [mem_graphMatchingPartEdges_iff] at hedge
    rcases hedge with ⟨pos, hpos⟩
    refine ⟨pos, Subtype.ext ?_⟩
    change graphMatchingPartEdge matching part pos = edge
    rcases edge with ⟨⟨u, v⟩, huv⟩
    simp only at hpos ⊢
    rcases Sym2.mem_iff.mp hpos with hu | hv
    · subst u
      simpa [graphMatchingPartEdge] using
        matching.2.1.toEdge_eq_of_adj huv
    · subst v
      calc
        graphMatchingPartEdge matching part pos =
            ⟨s(⟨part, pos⟩, u), huv.symm⟩ := by
          simpa [graphMatchingPartEdge] using
            matching.2.1.toEdge_eq_of_adj huv.symm
        _ = ⟨s(u, ⟨part, pos⟩), huv⟩ := by
          apply Subtype.ext
          exact Sym2.eq_swap

/-- Every matching edge is incident to exactly two distinct multipartite parts. -/
theorem graphMatchingPartEdges_degree_two
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (edge : matching.1.edgeSet) :
    Nat.card {part : Fin q // edge ∈ graphMatchingPartEdges matching part} = 2 := by
  classical
  rcases edge with ⟨⟨u, v⟩, huv⟩
  have hparts : u.1 ≠ v.1 := by
    have hadj := matching.1.adj_sub huv
    change u.1 ≠ v.1 at hadj
    exact hadj
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun part : Fin q =>
        (⟨s(u, v), huv⟩ : matching.1.edgeSet) ∈
          graphMatchingPartEdges matching part) = {u.1, v.1} := by
    ext part
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      mem_graphMatchingPartEdges_iff, Sym2.mem_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨pos, h | h⟩
      · left
        exact congrArg Sigma.fst h
      · right
        exact congrArg Sigma.fst h
    · rintro (h | h)
      · subst part
        exact ⟨u.2, Or.inl rfl⟩
      · subst part
        exact ⟨v.2, Or.inr rfl⟩
  rw [hfilter]
  simp [hparts]

/-- Uniformly averaging a function which depends only on `D` is the same as
averaging only the coordinates in `D`. -/
theorem expect_eq_expect_subtype_of_dependsOn
    {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω] [Nonempty Ω]
    (D : Finset E) (h : (E → Ω) → ℝ)
    (hh : DependsOn h (D : Set E)) :
    (𝔼 assignment : E → Ω, h assignment) =
      𝔼 inside : D → Ω,
        h (fun edge => if hedge : edge ∈ D then inside ⟨edge, hedge⟩
          else Classical.choice inferInstance) := by
  classical
  let split :=
    Equiv.piEquivPiSubtypeProd (fun edge : E => edge ∈ D) (fun _ => Ω)
  let base : Ω := Classical.choice inferInstance
  let extend : (D → Ω) → Ω → E → Ω := fun inside _outside edge =>
    if hedge : edge ∈ D then inside ⟨edge, hedge⟩ else base
  calc
    (𝔼 assignment : E → Ω, h assignment) =
        𝔼 pair : (D → Ω) × ({edge : E // edge ∉ D} → Ω),
          h (split.symm pair) := by
      apply Fintype.expect_equiv split
      intro assignment
      exact congrArg h (split.left_inv assignment).symm
    _ = 𝔼 inside : D → Ω,
        𝔼 outside : {edge : E // edge ∉ D} → Ω,
          h (split.symm (inside, outside)) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
    _ = 𝔼 inside : D → Ω,
        𝔼 _outside : {edge : E // edge ∉ D} → Ω,
          h (extend inside base) := by
      apply Finset.expect_congr rfl
      intro inside _
      apply Finset.expect_congr rfl
      intro outside _
      apply hh
      intro edge hedge
      change edge ∈ D at hedge
      simp only [split, Equiv.piEquivPiSubtypeProd_symm_apply]
      rw [dif_pos hedge]
      simp [extend, hedge]
    _ = 𝔼 inside : D → Ω, h (extend inside base) := by
      apply Finset.expect_congr rfl
      intro inside _
      simp
    _ = 𝔼 inside : D → Ω,
        h (fun edge => if hedge : edge ∈ D then inside ⟨edge, hedge⟩
          else Classical.choice inferInstance) := by rfl

/-! ### The local level-`k` square sum -/

/-- A Fourier support of cardinality exactly `k`. -/
abbrev LevelKSubset (n k : ℕ) := {S : Finset (Fin n) // S.card = k}

instance (n k : ℕ) : Fintype (LevelKSubset n k) := by
  unfold LevelKSubset
  infer_instance

/-- An ordered `k`-tuple of distinct labels. -/
abbrev InjectiveLabelTuple (n k : ℕ) :=
  {a : Fin k → Fin n // Function.Injective a}

noncomputable instance (n k : ℕ) : Fintype (InjectiveLabelTuple n k) := by
  classical
  unfold InjectiveLabelTuple
  exact Fintype.ofFinite _

noncomputable def InjectiveLabelTuple.image
    {n k : ℕ} (a : InjectiveLabelTuple n k) : LevelKSubset n k :=
  ⟨Finset.univ.image a.1, by
    simpa using Finset.card_image_of_injective Finset.univ a.2⟩

noncomputable def InjectiveLabelTuple.imageEquiv
    {n k : ℕ} (a : InjectiveLabelTuple n k) :
    Fin k ≃ {x // x ∈ a.image.1} := by
  apply Equiv.ofBijective
    (fun i => ⟨a.1 i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
  constructor
  · intro i j h
    exact a.2 (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩
    exact ⟨i, Subtype.ext hi⟩

/-- A level-`k` set together with one of its `k!` enumerations. -/
abbrev InjectiveLabelCodeTarget (n k : ℕ) :=
  Σ S : LevelKSubset n k, Fin k ≃ {x // x ∈ S.1}

noncomputable def InjectiveLabelTuple.code
    {n k : ℕ} (a : InjectiveLabelTuple n k) :
    InjectiveLabelCodeTarget n k :=
  ⟨a.image, a.imageEquiv⟩

theorem injectiveLabelTuple_code_injective {n k : ℕ} :
    Function.Injective (InjectiveLabelTuple.code :
      InjectiveLabelTuple n k → InjectiveLabelCodeTarget n k) := by
  intro first second h
  apply Subtype.ext
  funext i
  have hval := congrArg
    (fun z : InjectiveLabelCodeTarget n k => z.2 i |>.1) h
  exact hval

theorem sum_injectiveLabelCodeTarget
    {n k : ℕ} (w : Finset (Fin n) → ℝ) :
    (∑ z : InjectiveLabelCodeTarget n k, w z.1.1) =
      (Nat.factorial k : ℝ) * ∑ S : LevelKSubset n k, w S.1 := by
  unfold InjectiveLabelCodeTarget LevelKSubset
  rw [Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_equiv (Finset.equivFinOfCardEq S.2).symm]
  simp

/-- There are at most `k!` injective enumerations of each level-`k` set,
with equality when all enumerations are retained. -/
theorem sum_injectiveLabelTuple_le_factorial_mul
    {n k : ℕ} (w : Finset (Fin n) → ℝ) (hw : ∀ S, 0 ≤ w S) :
    (∑ a : InjectiveLabelTuple n k, w (Finset.univ.image a.1)) ≤
      (Nat.factorial k : ℝ) * ∑ S : LevelKSubset n k, w S.1 := by
  classical
  have hrestricted :
      (∑ a : InjectiveLabelTuple n k, w a.code.1.1) ≤
        ∑ z : InjectiveLabelCodeTarget n k, w z.1.1 := by
    rw [← Finset.sum_image
      (s := (Finset.univ : Finset (InjectiveLabelTuple n k)))
      (f := fun z : InjectiveLabelCodeTarget n k => w z.1.1)
      (g := InjectiveLabelTuple.code)
      (fun _ _ _ _ h => injectiveLabelTuple_code_injective h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      (fun z _ _ => hw z.1.1)
  rw [sum_injectiveLabelCodeTarget] at hrestricted
  simpa [InjectiveLabelTuple.code, InjectiveLabelTuple.image] using hrestricted

/-- The ordered level-`k` square sum has at most the expected `k!`
multiplicity.  Noninjective tuples vanish by Fourier homogeneity. -/
theorem sum_labelTuple_fourierCoeff_sq_le
    {n k : ℕ} (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    (∑ a : Fin k → Fin n,
        fourierCoeff f (Finset.univ.image a) ^ 2) ≤
      (Nat.factorial k : ℝ) * fourierWeightAtLevel k f := by
  classical
  have hnoninj (a : Fin k → Fin n) (ha : ¬Function.Injective a) :
      fourierCoeff f (Finset.univ.image a) = 0 := by
    apply Classical.byContradiction
    intro hcoeff
    have hcard := hf (Finset.univ.image a) hcoeff
    have hinjOn :
        Set.InjOn a (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) :=
      (Finset.card_image_iff (s := Finset.univ) (f := a)).mp
        (by simpa using hcard)
    apply ha
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hrestrict :
      (∑ a : Fin k → Fin n,
          fourierCoeff f (Finset.univ.image a) ^ 2) =
        ∑ a : InjectiveLabelTuple n k,
          fourierCoeff f (Finset.univ.image a.1) ^ 2 := by
    change (∑ a : Fin k → Fin n,
        fourierCoeff f (Finset.univ.image a) ^ 2) =
      ∑ a : {a : Fin k → Fin n // Function.Injective a},
        fourierCoeff f (Finset.univ.image a.1) ^ 2
    calc
      (∑ a : Fin k → Fin n,
          fourierCoeff f (Finset.univ.image a) ^ 2) =
          ∑ a with Function.Injective a,
            fourierCoeff f (Finset.univ.image a) ^ 2 := by
        symm
        apply Finset.sum_subset
        · simp
        · intro a _ hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
          rw [hnoninj a hnot]
          simp
      _ = ∑ a : {a : Fin k → Fin n // Function.Injective a},
          fourierCoeff f (Finset.univ.image a.1) ^ 2 :=
        Finset.sum_subtype
          (Finset.univ.filter fun a : Fin k → Fin n => Function.Injective a)
          (by simp) (fun a => fourierCoeff f (Finset.univ.image a) ^ 2)
  rw [hrestrict]
  have hbound := sum_injectiveLabelTuple_le_factorial_mul
    (n := n) (k := k) (fun S => fourierCoeff f S ^ 2)
    (fun S => sq_nonneg _)
  change (∑ a : {a : Fin k → Fin n // Function.Injective a},
      fourierCoeff f (Finset.univ.image a.1) ^ 2) ≤
    (Nat.factorial k : ℝ) *
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => S.card = k),
        fourierCoeff f S ^ 2
  have hlevel :
      (∑ S with S.card = k, fourierCoeff f S ^ 2) =
        ∑ S : {S : Finset (Fin n) // S.card = k},
          fourierCoeff f S.1 ^ 2 :=
    Finset.sum_subtype
      (Finset.univ.filter fun S : Finset (Fin n) => S.card = k)
      (by simp) (fun S => fourierCoeff f S ^ 2)
  rw [hlevel]
  exact hbound

theorem expect_labelTuple_fourierCoeff_sq_le
    {n k : ℕ} (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (𝔼 a : Fin k → Fin n,
        fourierCoeff f (Finset.univ.image a) ^ 2) ≤
      (Nat.factorial k : ℝ) / (n : ℝ) ^ k *
        fourierWeightAtLevel k f := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hden : 0 ≤ (n : ℝ) ^ k := by positivity
  have hbound := sum_labelTuple_fourierCoeff_sq_le f hf
  calc
    (∑ a : Fin k → Fin n,
        fourierCoeff f (Finset.univ.image a) ^ 2) / (n : ℝ) ^ k ≤
      ((Nat.factorial k : ℝ) * fourierWeightAtLevel k f) / (n : ℝ) ^ k :=
        div_le_div_of_nonneg_right hbound hden
    _ = (Nat.factorial k : ℝ) / (n : ℝ) ^ k *
        fourierWeightAtLevel k f := by ring

/-! ### Fixed-matching contraction: Exercises 9.37(d,e) -/

noncomputable instance graphMatchingEdgeSetFintype
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) :
    Fintype matching.1.edgeSet := Fintype.ofFinite _

/-- Labels seen in one part when the independent labels are placed on matching
edges. -/
noncomputable def graphMatchingEdgeLabelSet
    {q k n : ℕ} (matching : GraphPartitePerfectMatching q k)
    (assignment : matching.1.edgeSet → Fin n) (part : Fin q) : Finset (Fin n) :=
  Finset.univ.image fun pos : Fin k =>
    assignment (graphMatchingPartEdge matching part pos)

noncomputable def graphMatchingEdgeFourierFactor
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q)
    (assignment : matching.1.edgeSet → Fin n) : ℝ :=
  |fourierCoeff f (graphMatchingEdgeLabelSet matching assignment part)|

theorem graphMatchingEdgeFourierFactor_nonneg
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q)
    (assignment : matching.1.edgeSet → Fin n) :
    0 ≤ graphMatchingEdgeFourierFactor f matching part assignment :=
  abs_nonneg _

theorem graphMatchingEdgeFourierFactor_dependsOn
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    DependsOn (graphMatchingEdgeFourierFactor f matching part)
      (graphMatchingPartEdges matching part : Set matching.1.edgeSet) := by
  intro first second h
  apply congrArg abs
  apply congrArg (fourierCoeff f)
  apply Finset.image_congr
  intro pos _
  apply h
  exact graphMatchingPartEdge_mem matching part pos

theorem graphMatchingEdgeFourierFactor_sq_dependsOn
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    DependsOn (fun assignment =>
      graphMatchingEdgeFourierFactor f matching part assignment ^ 2)
      (graphMatchingPartEdges matching part : Set matching.1.edgeSet) := by
  intro first second h
  apply congrArg (fun value : ℝ => value ^ 2)
  exact graphMatchingEdgeFourierFactor_dependsOn f matching part h

/-- The local square average at any part is exactly the ordered level-`k`
square average. -/
theorem expect_graphMatchingEdgeFourierFactor_sq_eq
    {q k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    (𝔼 assignment : matching.1.edgeSet → Fin n,
      graphMatchingEdgeFourierFactor f matching part assignment ^ 2) =
      𝔼 values : Fin k → Fin n,
        fourierCoeff f (Finset.univ.image values) ^ 2 := by
  classical
  letI : Fintype matching.1.edgeSet := Fintype.ofFinite _
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D := graphMatchingPartEdges matching part
  have hreduce := expect_eq_expect_subtype_of_dependsOn D
    (fun assignment : matching.1.edgeSet → Fin n =>
      graphMatchingEdgeFourierFactor f matching part assignment ^ 2)
    (graphMatchingEdgeFourierFactor_sq_dependsOn f matching part)
  rw [hreduce]
  let edgeEquiv := graphMatchingPartEdgeEquiv matching part
  let pe : (D → Fin n) ≃ (Fin k → Fin n) :=
    (Equiv.piCongrLeft (fun _ : D => Fin n) edgeEquiv).symm
  apply Fintype.expect_equiv pe
  intro inside
  unfold graphMatchingEdgeFourierFactor
  rw [sq_abs]
  congr 2
  apply Finset.image_congr
  intro pos _
  simp [pe, edgeEquiv, D, graphMatchingPartEdgeEquiv,
    graphMatchingPartEdge_mem]

theorem expect_graphMatchingEdgeFourierFactor_sq_le
    {q k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k)
    (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    (𝔼 assignment : matching.1.edgeSet → Fin n,
      graphMatchingEdgeFourierFactor f matching part assignment ^ 2) ≤
      (Nat.factorial k : ℝ) / (n : ℝ) ^ k *
        fourierWeightAtLevel k f := by
  rw [expect_graphMatchingEdgeFourierFactor_sq_eq hn]
  exact expect_labelTuple_fourierCoeff_sq_le f hf

/-- Exercise 9.37(d)'s `rk` successive Cauchy--Schwarz steps, in normalized
finite-expectation form for an arbitrary fixed matching. -/
theorem graphMatching_finner
    {q k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (matching : GraphPartitePerfectMatching q k) :
    (𝔼 assignment : matching.1.edgeSet → Fin n,
      ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
      ∏ part, Real.sqrt
        (𝔼 assignment : matching.1.edgeSet → Fin n,
          graphMatchingEdgeFourierFactor f matching part assignment ^ 2) := by
  classical
  letI : Fintype matching.1.edgeSet := Fintype.ofFinite _
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact uniform_expect_prod_le_prod_sqrt_expect_sq_twoRegular_finite
    (graphMatchingPartEdges matching)
    (graphMatchingPartEdges_degree_two matching)
    (graphMatchingEdgeFourierFactor f matching)
    (graphMatchingEdgeFourierFactor_nonneg f matching)
    (graphMatchingEdgeFourierFactor_dependsOn f matching)

theorem graphMatching_fixed_expect_le
    {r k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    (𝔼 assignment : matching.1.edgeSet → Fin n,
      ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
      ((Nat.factorial k : ℝ) / (n : ℝ) ^ k *
        fourierWeightAtLevel k f) ^ r := by
  let A : ℝ := (Nat.factorial k : ℝ) / (n : ℝ) ^ k *
    fourierWeightAtLevel k f
  have hweight : 0 ≤ fourierWeightAtLevel k f := by
    unfold fourierWeightAtLevel fourierWeight
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  calc
    (𝔼 assignment : matching.1.edgeSet → Fin n,
      ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
        ∏ part, Real.sqrt
          (𝔼 assignment : matching.1.edgeSet → Fin n,
            graphMatchingEdgeFourierFactor f matching part assignment ^ 2) :=
      graphMatching_finner hn f matching
    _ ≤ ∏ _part : Fin (2 * r), Real.sqrt A := by
      exact Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _)
        (fun part _ => Real.sqrt_le_sqrt
          (expect_graphMatchingEdgeFourierFactor_sq_le hn f hf matching part))
    _ = A ^ r := by
      rw [Fin.prod_const, pow_mul, Real.sq_sqrt hA]

theorem card_graphMatchingPartEdges
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) (part : Fin q) :
    (graphMatchingPartEdges matching part).card = k := by
  rw [← Fintype.card_coe]
  simpa using Fintype.card_congr (graphMatchingPartEdgeEquiv matching part).symm

/-- A perfect matching on `2r` parts of size `k` has exactly `rk` edges. -/
theorem card_graphMatching_edgeSet
    {r k : ℕ} (matching : GraphPartitePerfectMatching (2 * r) k) :
    Fintype.card matching.1.edgeSet = r * k := by
  classical
  have hdouble :
      (∑ part : Fin (2 * r), (graphMatchingPartEdges matching part).card) =
        ∑ edge : matching.1.edgeSet,
          Nat.card {part : Fin (2 * r) //
            edge ∈ graphMatchingPartEdges matching part} := by
    calc
      (∑ part : Fin (2 * r), (graphMatchingPartEdges matching part).card) =
          ∑ part : Fin (2 * r), ∑ edge : matching.1.edgeSet,
            if edge ∈ graphMatchingPartEdges matching part then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro part _
        rw [← Finset.sum_filter]
        simp
      _ = ∑ edge : matching.1.edgeSet, ∑ part : Fin (2 * r),
            if edge ∈ graphMatchingPartEdges matching part then 1 else 0 :=
        Finset.sum_comm
      _ = ∑ edge : matching.1.edgeSet,
          Nat.card {part : Fin (2 * r) //
            edge ∈ graphMatchingPartEdges matching part} := by
        apply Finset.sum_congr rfl
        intro edge _
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [← Finset.sum_filter]
        simp
  simp_rw [card_graphMatchingPartEdges] at hdouble
  simp_rw [graphMatchingPartEdges_degree_two] at hdouble
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hdouble
  have hcancel : 2 * (r * k) = 2 * Fintype.card matching.1.edgeSet := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using hdouble
  exact Nat.mul_left_cancel (by omega) hcancel.symm

/-- Exercise 9.37(d), unnormalized form: for each fixed matching, the
`n^{rk}` label sum contracts to `(k!)^r` times the `r`th power of the level
weight. -/
theorem graphMatching_fixed_sum_le
    {r k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    (∑ assignment : matching.1.edgeSet → Fin n,
      ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
      (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r := by
  have hmain := graphMatching_fixed_expect_le hn f hf matching
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun,
    Fintype.card_fin, card_graphMatching_edgeSet, Nat.cast_pow] at hmain
  have hden : 0 < (n : ℝ) ^ (r * k) := by positivity
  have hmul := (div_le_iff₀ hden).mp hmain
  calc
    (∑ assignment : matching.1.edgeSet → Fin n,
      ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
        ((Nat.factorial k : ℝ) / (n : ℝ) ^ k *
          fourierWeightAtLevel k f) ^ r * (n : ℝ) ^ (r * k) := hmul
    _ = (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r := by
      have hnzero : (n : ℝ) ^ k ≠ 0 := by positivity
      rw [show (n : ℝ) ^ (r * k) = ((n : ℝ) ^ k) ^ r by
        rw [mul_comm, pow_mul]]
      calc
        ((Nat.factorial k : ℝ) / (n : ℝ) ^ k *
              fourierWeightAtLevel k f) ^ r * ((n : ℝ) ^ k) ^ r =
            (((Nat.factorial k : ℝ) * fourierWeightAtLevel k f) /
              (n : ℝ) ^ k) ^ r * ((n : ℝ) ^ k) ^ r := by
          congr 2
          field_simp
        _ = ((((Nat.factorial k : ℝ) * fourierWeightAtLevel k f) /
              (n : ℝ) ^ k) * (n : ℝ) ^ k) ^ r := (mul_pow _ _ r).symm
        _ = ((Nat.factorial k : ℝ) * fourierWeightAtLevel k f) ^ r := by
          rw [div_mul_cancel₀ _ hnzero]
        _ = (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r :=
          mul_pow _ _ r

/-- A canonical endpoint used to read a compatible vertex label as an edge
label. -/
noncomputable def graphMatchingEdgeRepresentative
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (edge : matching.1.edgeSet) : matching.1.verts :=
  (SimpleGraph.Subgraph.IsMatching.toEdge.surjective matching.2.1 edge).choose

theorem graphMatchingEdgeRepresentative_spec
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (edge : matching.1.edgeSet) :
    matching.2.1.toEdge (graphMatchingEdgeRepresentative matching edge) = edge :=
  (SimpleGraph.Subgraph.IsMatching.toEdge.surjective matching.2.1 edge).choose_spec

/-- The compatible vertex labeling induced by independent edge labels. -/
noncomputable def graphMatchingVertexLabel
    {q k n : ℕ} (matching : GraphPartitePerfectMatching q k)
    (assignment : matching.1.edgeSet → Fin n) :
    BookPartiteVertex q k → Fin n :=
  fun vertex => assignment (matching.2.1.toEdge ⟨vertex, matching.2.2 vertex⟩)

theorem graphMatchingVertexLabel_compatible
    {q k n : ℕ} (matching : GraphPartitePerfectMatching q k)
    (assignment : matching.1.edgeSet → Fin n) :
    MatchingCompatibleLabeling
      (graphMatchingVertexLabel matching assignment) matching.1 := by
  intro u v huv
  unfold graphMatchingVertexLabel
  rw [matching.2.1.toEdge_eq_toEdge_of_adj huv]

/-- A graph matching together with independent labels on its edges. -/
abbrev GraphMatchingEdgeAssignment (q k n : ℕ) :=
  Σ matching : GraphPartitePerfectMatching q k, matching.1.edgeSet → Fin n

noncomputable def graphMatchingEdgeAssignmentToLabeling
    {q k n : ℕ} :
    GraphMatchingEdgeAssignment q k n → GraphMatchingLabeling q k n
  | ⟨matching, assignment⟩ =>
      ⟨(matching, graphMatchingVertexLabel matching assignment),
        graphMatchingVertexLabel_compatible matching assignment⟩

noncomputable def graphMatchingLabelingToEdgeAssignment
    {q k n : ℕ} (labeled : GraphMatchingLabeling q k n) :
    GraphMatchingEdgeAssignment q k n :=
  ⟨labeled.1.1, fun edge =>
    labeled.1.2 (graphMatchingEdgeRepresentative labeled.1.1 edge).1⟩

theorem graphMatchingEdgeAssignmentToLabeling_leftInverse
    {q k n : ℕ} : Function.LeftInverse
      (graphMatchingEdgeAssignmentToLabeling :
        GraphMatchingEdgeAssignment q k n → GraphMatchingLabeling q k n)
      graphMatchingLabelingToEdgeAssignment := by
  intro labeled
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · funext vertex
    let matching := labeled.1.1
    let v : matching.1.verts := ⟨vertex, matching.2.2 vertex⟩
    let edge := matching.2.1.toEdge v
    let representative := graphMatchingEdgeRepresentative matching edge
    have hedge :
        matching.2.1.toEdge representative = matching.2.1.toEdge v :=
      graphMatchingEdgeRepresentative_spec matching edge
    rcases matching_eq_or_adj_of_toEdge_eq matching.2.1 representative v hedge with
      heq | hadj
    · exact congrArg labeled.1.2 (congrArg Subtype.val heq)
    · exact labeled.2 hadj

theorem graphMatchingLabelingToEdgeAssignment_leftInverse
    {q k n : ℕ} : Function.LeftInverse
      (graphMatchingLabelingToEdgeAssignment :
        GraphMatchingLabeling q k n → GraphMatchingEdgeAssignment q k n)
      graphMatchingEdgeAssignmentToLabeling := by
  rintro ⟨matching, assignment⟩
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext edge
    change assignment
      (matching.2.1.toEdge (graphMatchingEdgeRepresentative matching edge)) =
        assignment edge
    rw [graphMatchingEdgeRepresentative_spec]

/-- Compatible vertex labelings are exactly independent edge labelings. -/
noncomputable def graphMatchingLabelingEquivEdgeAssignment
    (q k n : ℕ) :
    GraphMatchingLabeling q k n ≃ GraphMatchingEdgeAssignment q k n :=
  Equiv.mk graphMatchingLabelingToEdgeAssignment
    graphMatchingEdgeAssignmentToLabeling
    graphMatchingEdgeAssignmentToLabeling_leftInverse
    graphMatchingLabelingToEdgeAssignment_leftInverse

theorem graphMatchingEdgeAssignmentToLabeling_weight
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ)
    (data : GraphMatchingEdgeAssignment q k n) :
    matchingLabelingFourierWeight f
        (graphMatchingEdgeAssignmentToLabeling data) =
      ∏ part, graphMatchingEdgeFourierFactor f data.1 part data.2 := by
  rcases data with ⟨matching, assignment⟩
  apply Finset.prod_congr rfl
  intro part _
  rfl

/-- Exercise 9.37(c), corrected for the multiplicity erratum in part (b):
the compatible-label overcount is exactly the sum over independent edge labels. -/
theorem sum_matchingLabelingFourierWeight_eq_edgeAssignment
    {q k n : ℕ} (f : {−1,1}^[n] → ℝ) :
    (∑ labeled : GraphMatchingLabeling q k n,
        matchingLabelingFourierWeight f labeled) =
      ∑ data : GraphMatchingEdgeAssignment q k n,
        ∏ part, graphMatchingEdgeFourierFactor f data.1 part data.2 := by
  apply Fintype.sum_equiv (graphMatchingLabelingEquivEdgeAssignment q k n)
  intro labeled
  let e := graphMatchingLabelingEquivEdgeAssignment q k n
  have hw := graphMatchingEdgeAssignmentToLabeling_weight f (e labeled)
  change matchingLabelingFourierWeight f (e.symm (e labeled)) = _ at hw
  rw [e.symm_apply_apply] at hw
  exact hw

theorem sum_matchingLabelingFourierWeight_le
    {r k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (∑ labeled : GraphMatchingLabeling (2 * r) k n,
        matchingLabelingFourierWeight f labeled) ≤
      (Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) *
        ((Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r) := by
  rw [sum_matchingLabelingFourierWeight_eq_edgeAssignment]
  rw [Fintype.sum_sigma]
  calc
    (∑ matching : GraphPartitePerfectMatching (2 * r) k,
      ∑ assignment : matching.1.edgeSet → Fin n,
        ∏ part, graphMatchingEdgeFourierFactor f matching part assignment) ≤
        ∑ _matching : GraphPartitePerfectMatching (2 * r) k,
          ((Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r) := by
      exact Finset.sum_le_sum fun matching _ =>
        graphMatching_fixed_sum_le hn f hf matching
    _ = (Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) *
        ((Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r) := by
      simp

/-- Exercise 9.37(e), moment form.  Because the printed equality in part (b)
overcounts label tuples, the result is an upper bound with the honest graph-matching
count. -/
theorem homogeneous_evenMoment_le_graphMatching_count
    {r k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (𝔼 x, f x ^ (2 * r)) ≤
      (Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) /
        (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r := by
  have hfirst := homogeneous_evenMoment_le_matchingLabeling_sum r k f hf
  have hsecond := sum_matchingLabelingFourierWeight_le (r := r) hn f hf
  calc
    (𝔼 x, f x ^ (2 * r)) ≤
        (1 / ((Nat.factorial k : ℝ) ^ (2 * r))) *
          ∑ labeled : GraphMatchingLabeling (2 * r) k n,
            matchingLabelingFourierWeight f labeled := hfirst
    _ ≤ (1 / ((Nat.factorial k : ℝ) ^ (2 * r))) *
        ((Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) *
          ((Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r)) := by
      exact mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = (Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) /
        (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r := by
      have hfac : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      rw [show (Nat.factorial k : ℝ) ^ (2 * r) =
        ((Nat.factorial k : ℝ) ^ r) ^ 2 by ring]
      field_simp

/-! ## Canonical-code bridge and corrected matching count -/


private theorem proof_heq {P Q : Prop} (p : P) (q : Q) : p ≍ q := by
  let hPQ : P = Q := propext ⟨fun _ => q, fun _ => p⟩
  have hcast : cast hPQ p = q := proof_irrel _ _
  exact (cast_heq hPQ p).symm.trans (heq_of_eq hcast)

def pairEndpoints {α : Type*} (edge : α × α) : List α := [edge.1, edge.2]

def flattenPairList {α : Type*} (edges : List (α × α)) : List α :=
  edges.flatMap pairEndpoints

theorem flattenPairList_decodePerfectMatchingCode_perm
    {α : Type} (m : ℕ) (code : PerfectMatchingCode m)
    (vertices : List α) (hlen : vertices.length = 2 * m) :
    List.Perm (flattenPairList (decodePerfectMatchingCode m code vertices)) vertices := by
  induction m generalizing vertices with
  | zero =>
      have : vertices = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst vertices
      simp [decodePerfectMatchingCode, flattenPairList]
  | succ m ih =>
      rcases code with ⟨j, rest⟩
      rcases vertices with _ | ⟨x, xs⟩
      · simp at hlen
      · have hxs : xs.length = 2 * m + 1 := by simp at hlen; omega
        have hj : j.val < xs.length := by simpa [hxs] using j.isLt
        have hrestLen : (xs.eraseIdx j.val).length = 2 * m := by
          rw [List.length_eraseIdx_of_lt hj]
          omega
        have hrest := ih rest (xs.eraseIdx j.val) hrestLen
        simp only [decodePerfectMatchingCode]
        rw [List.getElem?_eq_getElem hj]
        simp only [flattenPairList, List.flatMap_cons, pairEndpoints]
        exact List.Perm.cons x <|
          (List.Perm.cons xs[j.val] hrest).trans
            (List.getElem_cons_eraseIdx_perm hj)

theorem flattenPairList_decodePerfectMatchingCode_nodup
    {α : Type} (m : ℕ) (code : PerfectMatchingCode m)
    (vertices : List α) (hlen : vertices.length = 2 * m)
    (hnodup : vertices.Nodup) :
    (flattenPairList (decodePerfectMatchingCode m code vertices)).Nodup :=
  (flattenPairList_decodePerfectMatchingCode_perm m code vertices hlen).nodup_iff.mpr hnodup

def pairListGraph {α : Type} (edges : List (α × α)) : SimpleGraph α :=
  SimpleGraph.fromEdgeSet {edge | ∃ pair ∈ edges, edge = s(pair.1, pair.2)}

theorem pairListGraph_adj_iff {α : Type} (edges : List (α × α)) (u v : α) :
    (pairListGraph edges).Adj u v ↔
      ((u, v) ∈ edges ∨ (v, u) ∈ edges) ∧ u ≠ v := by
  simp only [pairListGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hedge, heq⟩, huv⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl hedge, huv⟩
    · exact ⟨Or.inr hedge, huv⟩
  · rintro ⟨hedge | hedge, huv⟩
    · exact ⟨⟨(u, v), hedge, rfl⟩, huv⟩
    · exact ⟨⟨(v, u), hedge, Sym2.eq_swap⟩, huv⟩

theorem pairListGraph_isPerfectMatching
    {α : Type} (vertices : List α) (edges : List (α × α))
    (hperm : List.Perm (flattenPairList edges) vertices)
    (hnodup : vertices.Nodup) (hcomplete : ∀ u, u ∈ vertices)
    (G : SimpleGraph α) (hle : pairListGraph edges ≤ G) :
    (SimpleGraph.toSubgraph (G := G) (pairListGraph edges) hle).IsPerfectMatching := by
  classical
  have hflat : (flattenPairList edges).Nodup := hperm.nodup_iff.mpr hnodup
  have hparts := (List.nodup_flatMap.mp hflat).1
  have hdisjoint := (List.nodup_flatMap.mp hflat).2
  letI : Std.Symm
      (fun first second : α × α =>
        (pairEndpoints first).Disjoint (pairEndpoints second)) :=
    ⟨fun _ _ h => h.symm⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  have huFlat : u ∈ flattenPairList edges := hperm.mem_iff.mpr (hcomplete u)
  rcases List.mem_flatMap.mp huFlat with ⟨⟨a, b⟩, hedge, hu⟩
  simp only [pairEndpoints, List.mem_cons, List.not_mem_nil, or_false] at hu
  have hab : a ≠ b := by
    have hp := hparts (a, b) hedge
    simpa [pairEndpoints] using hp
  rcases hu with rfl | rfl
  · refine ⟨b, ?_, ?_⟩
    · change (pairListGraph edges).Adj u b
      rw [pairListGraph_adj_iff]
      exact ⟨Or.inl hedge, hab⟩
    · intro w huw
      change (pairListGraph edges).Adj u w at huw
      rw [pairListGraph_adj_iff] at huw
      rcases huw with ⟨haw | hwa, hawne⟩
      · have : (u, b) = (u, w) := by
          by_contra hpairs
          have hd := hdisjoint.forall hedge haw hpairs
          exact ((List.disjoint_left.mp hd) (a := u) (by simp [pairEndpoints]))
            (by simp [pairEndpoints])
        exact (congrArg Prod.snd this).symm
      · have : (u, b) = (w, u) := by
          by_contra hpairs
          have hd := hdisjoint.forall hedge hwa hpairs
          exact ((List.disjoint_left.mp hd) (a := u) (by simp [pairEndpoints]))
            (by simp [pairEndpoints])
        have hba : b = u := congrArg Prod.snd this
        exact False.elim (hab hba.symm)
  · refine ⟨a, ?_, ?_⟩
    · change (pairListGraph edges).Adj u a
      rw [pairListGraph_adj_iff]
      exact ⟨Or.inr hedge, hab.symm⟩
    · intro w huw
      change (pairListGraph edges).Adj u w at huw
      rw [pairListGraph_adj_iff] at huw
      rcases huw with ⟨hbw | hwb, hbwne⟩
      · have : (a, u) = (u, w) := by
          by_contra hpairs
          have hd := hdisjoint.forall hedge hbw hpairs
          exact ((List.disjoint_left.mp hd) (a := u) (by simp [pairEndpoints]))
            (by simp [pairEndpoints])
        have hab' : a = u := congrArg Prod.fst this
        exact False.elim (hab hab')
      · have : (a, u) = (w, u) := by
          by_contra hpairs
          have hd := hdisjoint.forall hedge hwb hpairs
          exact ((List.disjoint_left.mp hd) (a := u) (by simp [pairEndpoints]))
            (by simp [pairEndpoints])
        exact (congrArg Prod.fst this).symm

theorem decodePerfectMatchingCode_map
    {α β : Type} (f : α → β) (m : ℕ) (code : PerfectMatchingCode m)
    (vertices : List α) :
    decodePerfectMatchingCode m code (vertices.map f) =
      (decodePerfectMatchingCode m code vertices).map (Prod.map f f) := by
  induction m generalizing vertices with
  | zero => simp [decodePerfectMatchingCode]
  | succ m ih =>
      rcases code with ⟨j, rest⟩
      rcases vertices with _ | ⟨x, xs⟩
      · simp [decodePerfectMatchingCode]
      · simp only [decodePerfectMatchingCode, List.map_cons, List.getElem?_map]
        split <;> rename_i h
        · simp only [Option.map_eq_none_iff] at h
          simp [h]
        · rcases hxy : xs[j.val]? with _ | y
          · simp [hxy] at h
          · simp only [hxy, Option.map_some] at h
            injection h with hfy
            subst hfy
            simp only [List.map_cons, Prod.map_apply]
            rw [List.eraseIdx_map]
            exact congrArg (List.cons (f x, f y))
              (ih rest (xs.eraseIdx j.val))

def bookVertexFinEquiv (q k : ℕ) : BookPartiteVertex q k ≃ Fin (q * k) :=
  (Equiv.sigmaEquivProd (Fin q) (Fin k)).trans finProdFinEquiv

def finVertexList (N : ℕ) : List (Fin N) := List.ofFn id

@[simp] theorem length_finVertexList (N : ℕ) : (finVertexList N).length = N := by
  simp [finVertexList]

theorem nodup_finVertexList (N : ℕ) : (finVertexList N).Nodup := by
  rw [finVertexList, List.nodup_ofFn]
  exact Function.injective_id

theorem mem_finVertexList {N : ℕ} (x : Fin N) : x ∈ finVertexList N := by
  rw [finVertexList, List.mem_ofFn]
  exact ⟨x, rfl⟩

theorem map_val_finVertexList (N : ℕ) :
    (finVertexList N).map Fin.val = List.range N := by
  apply List.ext_getElem
  · simp [finVertexList]
  · intro i hi hri
    simp [finVertexList]

def bookVertexList (q k : ℕ) : List (BookPartiteVertex q k) :=
  (finVertexList (q * k)).map (bookVertexFinEquiv q k).symm

@[simp] theorem length_bookVertexList (q k : ℕ) :
    (bookVertexList q k).length = q * k := by
  simp [bookVertexList]

theorem nodup_bookVertexList (q k : ℕ) : (bookVertexList q k).Nodup := by
  exact (nodup_finVertexList (q * k)).map (bookVertexFinEquiv q k).symm.injective

theorem mem_bookVertexList {q k : ℕ} (v : BookPartiteVertex q k) :
    v ∈ bookVertexList q k := by
  rw [bookVertexList, List.mem_map]
  exact ⟨bookVertexFinEquiv q k v, mem_finVertexList _, by simp⟩

def decodedBookPartiteEdges (q k : ℕ)
    (code : PerfectMatchingCode ((q * k) / 2)) :
    List (BookPartiteVertex q k × BookPartiteVertex q k) :=
  decodePerfectMatchingCode ((q * k) / 2) code (bookVertexList q k)

theorem bookVertexFinEquiv_val_div
    {q k : ℕ} (hk : 0 < k) (v : BookPartiteVertex q k) :
    (bookVertexFinEquiv q k v).val / k = v.1.val := by
  rcases v with ⟨part, pos⟩
  change (pos.val + k * part.val) / k = part.val
  rw [Nat.add_mul_div_left _ _ hk]
  rw [Nat.div_eq_of_lt pos.isLt]
  simp

theorem decodedBookPartiteEdges_map_fin
    (q k : ℕ) (code : PerfectMatchingCode ((q * k) / 2)) :
    (decodedBookPartiteEdges q k code).map
        (Prod.map (bookVertexFinEquiv q k) (bookVertexFinEquiv q k)) =
      decodePerfectMatchingCode ((q * k) / 2) code (finVertexList (q * k)) := by
  unfold decodedBookPartiteEdges bookVertexList
  rw [decodePerfectMatchingCode_map]
  rw [List.map_map]
  rw [show
    (Prod.map (bookVertexFinEquiv q k) (bookVertexFinEquiv q k) ∘
      Prod.map (bookVertexFinEquiv q k).symm (bookVertexFinEquiv q k).symm) = id by
      funext pair
      rcases pair with ⟨first, second⟩
      simp]
  simp

theorem decode_finVertexList_map_val
    (m N : ℕ) (code : PerfectMatchingCode m) :
    (decodePerfectMatchingCode m code (finVertexList N)).map
        (Prod.map Fin.val Fin.val) =
      decodePerfectMatchingCode m code (List.range N) := by
  rw [← decodePerfectMatchingCode_map]
  rw [map_val_finVertexList]

theorem decodedBookPartiteEdge_parts_ne
    {q k : ℕ} (hk : 0 < k) (code : PartitePerfectMatching q k)
    {u v : BookPartiteVertex q k}
    (hedge : (u, v) ∈ decodedBookPartiteEdges q k code.1) :
    u.1 ≠ v.1 := by
  have hfin :
      (bookVertexFinEquiv q k u, bookVertexFinEquiv q k v) ∈
        decodePerfectMatchingCode ((q * k) / 2) code.1 (finVertexList (q * k)) := by
    rw [← decodedBookPartiteEdges_map_fin]
    exact List.mem_map.2 ⟨(u, v), hedge, rfl⟩
  have hnat :
      ((bookVertexFinEquiv q k u).val, (bookVertexFinEquiv q k v).val) ∈
        decodePerfectMatchingCode ((q * k) / 2) code.1 (List.range (q * k)) := by
    rw [← decode_finVertexList_map_val]
    exact List.mem_map.2 ⟨_, hfin, rfl⟩
  have hall := List.all_eq_true.mp code.2 _ hnat
  have hne : (bookVertexFinEquiv q k u).val / k ≠
      (bookVertexFinEquiv q k v).val / k := of_decide_eq_true hall
  rw [bookVertexFinEquiv_val_div hk, bookVertexFinEquiv_val_div hk] at hne
  exact fun huv => hne (congrArg Fin.val huv)

theorem pairListGraph_decodedBookPartiteEdges_le
    {q k : ℕ} (hk : 0 < k) (code : PartitePerfectMatching q k) :
    pairListGraph (decodedBookPartiteEdges q k code.1) ≤ bookPartiteGraph q k := by
  intro u v huv
  rw [pairListGraph_adj_iff] at huv
  change u.1 ≠ v.1
  rcases huv.1 with hedge | hedge
  · exact decodedBookPartiteEdge_parts_ne hk code hedge
  · exact (decodedBookPartiteEdge_parts_ne hk code hedge).symm

noncomputable def partiteMatchingGraphOfCode
    {q k : ℕ} (hk : 0 < k) (heven : Even (q * k))
    (code : PartitePerfectMatching q k) : GraphPartitePerfectMatching q k := by
  let edges := decodedBookPartiteEdges q k code.1
  let matching := SimpleGraph.toSubgraph (G := bookPartiteGraph q k)
    (pairListGraph edges) (pairListGraph_decodedBookPartiteEdges_le hk code)
  refine ⟨matching, ?_⟩
  apply pairListGraph_isPerfectMatching (bookVertexList q k) edges
  · apply flattenPairList_decodePerfectMatchingCode_perm
    rw [length_bookVertexList]
    exact (Nat.two_mul_div_two_of_even heven).symm
  · exact nodup_bookVertexList q k
  · exact mem_bookVertexList

theorem pairListGraph_decodePerfectMatchingCode_injective
    {α : Type} (m : ℕ) (vertices : List α)
    (hlen : vertices.length = 2 * m) (hnodup : vertices.Nodup) :
    Function.Injective fun code : PerfectMatchingCode m =>
      pairListGraph (decodePerfectMatchingCode m code vertices) := by
  classical
  induction m generalizing vertices with
  | zero =>
      intro first second _
      rcases first with ⟨⟩
      rcases second with ⟨⟩
      rfl
  | succ m ih =>
      intro first second hgraph
      rcases first with ⟨firstIndex, firstRest⟩
      rcases second with ⟨secondIndex, secondRest⟩
      rcases vertices with _ | ⟨x, xs⟩
      · simp at hlen
      · have hxs : xs.length = 2 * m + 1 := by simp at hlen; omega
        have hfirstIndex : firstIndex.val < xs.length := by
          simpa [hxs] using firstIndex.isLt
        have hsecondIndex : secondIndex.val < xs.length := by
          simpa [hxs] using secondIndex.isLt
        let firstY := xs[firstIndex.val]
        let secondY := xs[secondIndex.val]
        let firstRemaining := xs.eraseIdx firstIndex.val
        let secondRemaining := xs.eraseIdx secondIndex.val
        let firstEdges := decodePerfectMatchingCode m firstRest firstRemaining
        let secondEdges := decodePerfectMatchingCode m secondRest secondRemaining
        have hdecodeFirst :
            decodePerfectMatchingCode (m + 1) (firstIndex, firstRest) (x :: xs) =
              (x, firstY) :: firstEdges := by
          simp [decodePerfectMatchingCode, firstY, firstEdges, firstRemaining,
            hfirstIndex]
        have hdecodeSecond :
            decodePerfectMatchingCode (m + 1) (secondIndex, secondRest) (x :: xs) =
              (x, secondY) :: secondEdges := by
          simp [decodePerfectMatchingCode, secondY, secondEdges, secondRemaining,
            hsecondIndex]
        change pairListGraph
            (decodePerfectMatchingCode (m + 1) (firstIndex, firstRest) (x :: xs)) =
          pairListGraph
            (decodePerfectMatchingCode (m + 1) (secondIndex, secondRest) (x :: xs)) at hgraph
        rw [hdecodeFirst, hdecodeSecond] at hgraph
        have hxNotXs : x ∉ xs := (List.nodup_cons.mp hnodup).1
        have hxsNodup : xs.Nodup := (List.nodup_cons.mp hnodup).2
        have hsecondRemainingPerm :
            List.Perm (flattenPairList secondEdges) secondRemaining := by
          apply flattenPairList_decodePerfectMatchingCode_perm
          dsimp [secondRemaining]
          rw [List.length_eraseIdx_of_lt hsecondIndex]
          omega
        have hxNotSecondFlat : x ∉ flattenPairList secondEdges := by
          intro hx
          have hxRem : x ∈ secondRemaining := hsecondRemainingPerm.mem_iff.mp hx
          exact hxNotXs (List.mem_of_mem_eraseIdx hxRem)
        have hxyAdj : (pairListGraph ((x, firstY) :: firstEdges)).Adj x firstY := by
          rw [pairListGraph_adj_iff]
          have hxy : x ≠ firstY := by
            intro heq
            apply hxNotXs
            rw [heq]
            exact List.getElem_mem _
          exact ⟨Or.inl (by simp), hxy⟩
        rw [hgraph, pairListGraph_adj_iff] at hxyAdj
        have hY : firstY = secondY := by
          rcases hxyAdj.1 with hedge | hedge
          · simp only [List.mem_cons, Prod.mk.injEq] at hedge
            rcases hedge with hedge | hedge
            · exact hedge.2
            · exact False.elim (hxNotSecondFlat <|
                List.mem_flatMap.2 ⟨(x, firstY), hedge, by simp [pairEndpoints]⟩)
          · simp only [List.mem_cons, Prod.mk.injEq] at hedge
            rcases hedge with hedge | hedge
            · have : firstY = x := hedge.1
              exact False.elim (hxyAdj.2 this.symm)
            · exact False.elim (hxNotSecondFlat <|
                List.mem_flatMap.2 ⟨(firstY, x), hedge, by simp [pairEndpoints]⟩)
        have hIndexVal : firstIndex.val = secondIndex.val := by
          apply (hxsNodup.getElem_inj_iff).mp
          exact hY
        have hIndex : firstIndex = secondIndex := Fin.ext hIndexVal
        subst secondIndex
        have hRemaining : firstRemaining = secondRemaining := rfl
        subst secondRemaining
        have hfirstRemainingLen : firstRemaining.length = 2 * m := by
          dsimp [firstRemaining]
          rw [List.length_eraseIdx_of_lt hfirstIndex]
          omega
        have hfirstRemainingNodup : firstRemaining.Nodup := by
          exact hxsNodup.eraseIdx firstIndex.val
        have hfirstRemainingPerm :
            List.Perm (flattenPairList firstEdges) firstRemaining := by
          exact flattenPairList_decodePerfectMatchingCode_perm m firstRest
            firstRemaining hfirstRemainingLen
        have hfirstFlatNodup : (flattenPairList firstEdges).Nodup :=
          hfirstRemainingPerm.nodup_iff.mpr hfirstRemainingNodup
        have hsecondFlatNodup : (flattenPairList secondEdges).Nodup :=
          hsecondRemainingPerm.nodup_iff.mpr hfirstRemainingNodup
        have hxNotFirstFlat : x ∉ flattenPairList firstEdges := by
          intro hx
          exact hxNotXs (List.mem_of_mem_eraseIdx
            (hfirstRemainingPerm.mem_iff.mp hx))
        have hyNotRemaining : firstY ∉ firstRemaining := by
          have hperm := List.getElem_cons_eraseIdx_perm hfirstIndex
          have hn : (xs[firstIndex.val] :: xs.eraseIdx firstIndex.val).Nodup :=
            hperm.nodup_iff.mpr hxsNodup
          exact (List.nodup_cons.mp hn).1
        have hyNotFirstFlat : firstY ∉ flattenPairList firstEdges := by
          intro hy
          exact hyNotRemaining (hfirstRemainingPerm.mem_iff.mp hy)
        have hyNotSecondFlat : firstY ∉ flattenPairList secondEdges := by
          intro hy
          exact hyNotRemaining (hsecondRemainingPerm.mem_iff.mp hy)
        have hrestGraph : pairListGraph firstEdges = pairListGraph secondEdges := by
          ext u v
          constructor
          · intro huv
            rw [pairListGraph_adj_iff] at huv ⊢
            have htotal : (pairListGraph ((x, firstY) :: firstEdges)).Adj u v := by
              rw [pairListGraph_adj_iff]
              exact ⟨by aesop, huv.2⟩
            rw [hgraph, pairListGraph_adj_iff] at htotal
            refine ⟨?_, htotal.2⟩
            rcases htotal.1 with hedge | hedge <;>
              simp only [List.mem_cons, Prod.mk.injEq] at hedge
            · rcases hedge with hedge | hedge
              · rcases hedge with ⟨rfl, rfl⟩
                rcases huv.1 with hmem | hmem <;>
                  exact False.elim (hxNotFirstFlat <|
                    List.mem_flatMap.2 ⟨_, hmem, by simp [pairEndpoints]⟩)
              · exact Or.inl hedge
            · rcases hedge with hedge | hedge
              · rcases hedge with ⟨rfl, rfl⟩
                rcases huv.1 with hmem | hmem <;>
                  exact False.elim (hxNotFirstFlat <|
                    List.mem_flatMap.2 ⟨_, hmem, by simp [pairEndpoints]⟩)
              · exact Or.inr hedge
          · intro huv
            rw [pairListGraph_adj_iff] at huv ⊢
            have htotal : (pairListGraph ((x, secondY) :: secondEdges)).Adj u v := by
              rw [pairListGraph_adj_iff]
              exact ⟨by aesop, huv.2⟩
            rw [← hgraph, pairListGraph_adj_iff] at htotal
            refine ⟨?_, htotal.2⟩
            rcases htotal.1 with hedge | hedge <;>
              simp only [List.mem_cons, Prod.mk.injEq] at hedge
            · rcases hedge with hedge | hedge
              · rcases hedge with ⟨rfl, rfl⟩
                rcases huv.1 with hmem | hmem <;>
                  exact False.elim (hxNotSecondFlat <|
                    List.mem_flatMap.2 ⟨_, hmem, by simp [pairEndpoints]⟩)
              · exact Or.inl hedge
            · rcases hedge with hedge | hedge
              · rcases hedge with ⟨rfl, rfl⟩
                rcases huv.1 with hmem | hmem <;>
                  exact False.elim (hxNotSecondFlat <|
                    List.mem_flatMap.2 ⟨_, hmem, by simp [pairEndpoints]⟩)
              · exact Or.inr hedge
        have hRest : firstRest = secondRest :=
          ih firstRemaining hfirstRemainingLen hfirstRemainingNodup hrestGraph
        subst secondRest
        rfl

abbrev CompletePerfectMatching (m : ℕ) :=
  {matching : (⊤ : SimpleGraph (Fin (2 * m))).Subgraph //
    matching.IsPerfectMatching}

noncomputable instance (m : ℕ) : Fintype (CompletePerfectMatching m) :=
  Fintype.ofFinite _

noncomputable def perfectMatchingPartner
    {m : ℕ} (matching : CompletePerfectMatching m) (v : Fin (2 * m)) :
    Fin (2 * m) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 v).choose

theorem perfectMatchingPartner_adj
    {m : ℕ} (matching : CompletePerfectMatching m) (v : Fin (2 * m)) :
    matching.1.Adj v (perfectMatchingPartner matching v) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 v).choose_spec.1

theorem perfectMatchingPartner_unique
    {m : ℕ} (matching : CompletePerfectMatching m) (v w : Fin (2 * m))
    (hvw : matching.1.Adj v w) :
    w = perfectMatchingPartner matching v :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 v).choose_spec.2 w hvw

theorem perfectMatchingPartner_involutive
    {m : ℕ} (matching : CompletePerfectMatching m) :
    Function.Involutive (perfectMatchingPartner matching) := by
  intro v
  exact (perfectMatchingPartner_unique matching (perfectMatchingPartner matching v) v
    (perfectMatchingPartner_adj matching v).symm).symm

theorem perfectMatchingPartner_ne
    {m : ℕ} (matching : CompletePerfectMatching m) (v : Fin (2 * m)) :
    perfectMatchingPartner matching v ≠ v := by
  intro h
  have hadj := perfectMatchingPartner_adj matching v
  rw [h] at hadj
  exact matching.1.loopless.irrefl v hadj

noncomputable def perfectMatchingPartnerPerm
    {m : ℕ} (matching : CompletePerfectMatching m) : Equiv.Perm (Fin (2 * m)) :=
  (perfectMatchingPartner_involutive matching).toPerm _

theorem perfectMatchingPartnerPerm_apply
    {m : ℕ} (matching : CompletePerfectMatching m) (v : Fin (2 * m)) :
    perfectMatchingPartnerPerm matching v = perfectMatchingPartner matching v := by
  rfl

theorem perfectMatchingPartnerPerm_injective {m : ℕ} :
    Function.Injective (perfectMatchingPartnerPerm :
      CompletePerfectMatching m → Equiv.Perm (Fin (2 * m))) := by
  intro first second hperm
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · rw [first.2.2.verts_eq_univ, second.2.2.verts_eq_univ]
  · funext u v
    apply propext
    constructor
    · intro huv
      have hv : v = perfectMatchingPartner first u :=
        perfectMatchingPartner_unique first u v huv
      have hpartner : perfectMatchingPartner first u =
          perfectMatchingPartner second u := by
        change perfectMatchingPartnerPerm first u =
          perfectMatchingPartnerPerm second u
        rw [hperm]
      rw [hv, hpartner]
      exact perfectMatchingPartner_adj second u
    · intro huv
      have hv : v = perfectMatchingPartner second u :=
        perfectMatchingPartner_unique second u v huv
      have hpartner : perfectMatchingPartner second u =
          perfectMatchingPartner first u := by
        change perfectMatchingPartnerPerm second u =
          perfectMatchingPartnerPerm first u
        rw [hperm]
      rw [hv, hpartner]
      exact perfectMatchingPartner_adj first u

abbrev PairingPerm (m : ℕ) :=
  {σ : Equiv.Perm (Fin (2 * m)) //
    σ.cycleType = Multiset.replicate m 2}

instance (m : ℕ) : Fintype (PairingPerm m) := by
  unfold PairingPerm
  infer_instance

theorem perfectMatchingPartnerPerm_cycleType
    {m : ℕ} (matching : CompletePerfectMatching m) :
    (perfectMatchingPartnerPerm matching).cycleType = Multiset.replicate m 2 := by
  let σ := perfectMatchingPartnerPerm matching
  have hpow : σ ^ 2 = 1 := by
    apply Equiv.ext
    intro v
    change perfectMatchingPartner matching (perfectMatchingPartner matching v) = v
    exact perfectMatchingPartner_involutive matching v
  have hcycles := Equiv.Perm.cycleType_of_pow_prime_eq_one hpow
  have hsupport : σ.support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.2
    intro v
    rw [Equiv.Perm.mem_support]
    exact perfectMatchingPartner_ne matching v
  have hsum : σ.cycleType.sum = 2 * m := by
    rw [Equiv.Perm.sum_cycleType, hsupport]
    simp
  rw [hcycles] at hsum ⊢
  simp only [Multiset.sum_replicate, nsmul_eq_mul] at hsum
  have hcancel : 2 * σ.cycleType.card = 2 * m := by
    simpa [mul_comm] using hsum
  have hcard : σ.cycleType.card = m :=
    Nat.mul_left_cancel (by omega) hcancel
  rw [hcard]

noncomputable def completePerfectMatchingToPairingPerm
    {m : ℕ} (matching : CompletePerfectMatching m) : PairingPerm m :=
  ⟨perfectMatchingPartnerPerm matching,
    perfectMatchingPartnerPerm_cycleType matching⟩

theorem completePerfectMatchingToPairingPerm_injective {m : ℕ} :
    Function.Injective (completePerfectMatchingToPairingPerm :
      CompletePerfectMatching m → PairingPerm m) := by
  intro first second h
  apply perfectMatchingPartnerPerm_injective
  exact congrArg Subtype.val h

theorem card_pairingPerm (m : ℕ) :
    Fintype.card (PairingPerm m) = Nat.doubleFactorial (2 * m - 1) := by
  rw [Fintype.card_subtype]
  have hformula := Equiv.Perm.card_of_cycleType_mul_eq (Fin (2 * m))
    (Multiset.replicate m 2)
  have hcondition :
      (Multiset.replicate m 2).sum ≤ Fintype.card (Fin (2 * m)) ∧
        ∀ a ∈ Multiset.replicate m 2, 2 ≤ a := by
    constructor
    · simp [Multiset.sum_replicate, mul_comm]
    · intro a ha
      simp only [Multiset.mem_replicate] at ha
      omega
  rw [if_pos hcondition] at hformula
  by_cases hm : m = 0
  · subst m
    simpa using hformula
  have hfactorial : Nat.factorial (2 * m) =
      (2 ^ m * Nat.factorial m) * Nat.doubleFactorial (2 * m - 1) := by
    calc
      Nat.factorial (2 * m) =
          Nat.doubleFactorial (2 * m) * Nat.doubleFactorial (2 * m - 1) := by
        have h := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] using h
      _ = (2 ^ m * Nat.factorial m) * Nat.doubleFactorial (2 * m - 1) := by
        rw [Nat.doubleFactorial_two_mul]
  have hformula' :
      (2 ^ m * Nat.factorial m) *
          #({g | g.cycleType = Multiset.replicate m 2} :
            Finset (Equiv.Perm (Fin (2 * m)))) = Nat.factorial (2 * m) := by
    simpa [Multiset.sum_replicate, mul_comm, mul_left_comm, mul_assoc, hm] using hformula
  rw [hfactorial] at hformula'
  exact Nat.eq_of_mul_eq_mul_left (n := 2 ^ m * Nat.factorial m)
    (by positivity) hformula'

noncomputable def perfectMatchingGraphOfCode
    {m : ℕ} (code : PerfectMatchingCode m) : CompletePerfectMatching m := by
  let edges := decodePerfectMatchingCode m code (finVertexList (2 * m))
  let matching := SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin (2 * m))))
    (pairListGraph edges) le_top
  refine ⟨matching, ?_⟩
  apply pairListGraph_isPerfectMatching (finVertexList (2 * m)) edges
  · exact flattenPairList_decodePerfectMatchingCode_perm m code _ (by simp)
  · exact nodup_finVertexList _
  · exact mem_finVertexList

theorem perfectMatchingGraphOfCode_injective {m : ℕ} :
    Function.Injective (perfectMatchingGraphOfCode :
      PerfectMatchingCode m → CompletePerfectMatching m) := by
  intro first second h
  apply pairListGraph_decodePerfectMatchingCode_injective m
    (finVertexList (2 * m)) (by simp) (nodup_finVertexList _)
  have hsub := congrArg Subtype.val h
  have hadj := congrArg SimpleGraph.Subgraph.Adj hsub
  apply SimpleGraph.ext
  exact hadj

theorem card_completePerfectMatching (m : ℕ) :
    Fintype.card (CompletePerfectMatching m) =
      Nat.doubleFactorial (2 * m - 1) := by
  have hlower : Fintype.card (PerfectMatchingCode m) ≤
      Fintype.card (CompletePerfectMatching m) :=
    Fintype.card_le_of_injective perfectMatchingGraphOfCode
      perfectMatchingGraphOfCode_injective
  have hupper : Fintype.card (CompletePerfectMatching m) ≤
      Fintype.card (PairingPerm m) :=
    Fintype.card_le_of_injective completePerfectMatchingToPairingPerm
      completePerfectMatchingToPairingPerm_injective
  rw [show Fintype.card (PerfectMatchingCode m) =
      Nat.doubleFactorial (2 * m - 1) by
        simpa only [Nat.card_eq_fintype_card] using natCard_perfectMatchingCode m] at hlower
  rw [card_pairingPerm] at hupper
  exact le_antisymm hupper hlower

theorem perfectMatchingGraphOfCode_bijective {m : ℕ} :
    Function.Bijective (perfectMatchingGraphOfCode :
      PerfectMatchingCode m → CompletePerfectMatching m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨perfectMatchingGraphOfCode_injective,
    by
      rw [card_completePerfectMatching]
      simpa only [Nat.card_eq_fintype_card] using natCard_perfectMatchingCode m⟩

noncomputable def perfectMatchingCodeEquivCompletePerfectMatching (m : ℕ) :
    PerfectMatchingCode m ≃ CompletePerfectMatching m :=
  Equiv.ofBijective perfectMatchingGraphOfCode perfectMatchingGraphOfCode_bijective

theorem partiteMatchingGraphOfCode_injective
    {q k : ℕ} (hk : 0 < k) (heven : Even (q * k)) :
    Function.Injective (partiteMatchingGraphOfCode hk heven :
      PartitePerfectMatching q k → GraphPartitePerfectMatching q k) := by
  intro first second h
  apply Subtype.ext
  apply pairListGraph_decodePerfectMatchingCode_injective ((q * k) / 2)
    (bookVertexList q k)
  · rw [length_bookVertexList]
    exact (Nat.two_mul_div_two_of_even heven).symm
  · exact nodup_bookVertexList q k
  · have hsub := congrArg Subtype.val h
    have hadj := congrArg SimpleGraph.Subgraph.Adj hsub
    apply SimpleGraph.ext
    exact hadj

def bookVertexEvenFinEquiv (r k : ℕ) :
    BookPartiteVertex (2 * r) k ≃ Fin (2 * (r * k)) :=
  (bookVertexFinEquiv (2 * r) k).trans
    (finCongr (by simp [mul_assoc] : (2 * r) * k = 2 * (r * k)))

theorem bookVertexEvenFinEquiv_val_div
    {r k : ℕ} (hk : 0 < k) (v : BookPartiteVertex (2 * r) k) :
    (bookVertexEvenFinEquiv r k v).val / k = v.1.val := by
  rw [bookVertexEvenFinEquiv]
  change (bookVertexFinEquiv (2 * r) k v).val / k = v.1.val
  exact bookVertexFinEquiv_val_div hk v

def relabelBookMatchingGraph
    {r k : ℕ} (matching : GraphPartitePerfectMatching (2 * r) k) :
    SimpleGraph (Fin (2 * (r * k))) where
  Adj first second := matching.1.Adj
    ((bookVertexEvenFinEquiv r k).symm first)
    ((bookVertexEvenFinEquiv r k).symm second)
  symm := ⟨fun _ _ h => matching.1.adj_symm h⟩
  loopless := ⟨fun _vertex h => matching.1.loopless.irrefl _ h⟩

noncomputable def graphPartiteMatchingToCompletePerfectMatching
    {r k : ℕ} (matching : GraphPartitePerfectMatching (2 * r) k) :
    CompletePerfectMatching (r * k) := by
  let graph := relabelBookMatchingGraph matching
  let subgraph := SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin (2 * (r * k)))))
    graph le_top
  refine ⟨subgraph, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro vertex
  let bookVertex := (bookVertexEvenFinEquiv r k).symm vertex
  obtain ⟨neighbor, hadj, hunique⟩ :=
    SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 bookVertex
  refine ⟨bookVertexEvenFinEquiv r k neighbor, ?_, ?_⟩
  · change matching.1.Adj bookVertex
      ((bookVertexEvenFinEquiv r k).symm (bookVertexEvenFinEquiv r k neighbor))
    simpa using hadj
  · intro other hother
    apply (bookVertexEvenFinEquiv r k).symm.injective
    simp only [Equiv.symm_apply_apply]
    apply hunique
    exact hother

theorem graphPartiteMatchingToCompletePerfectMatching_injective
    {r k : ℕ} :
    Function.Injective (graphPartiteMatchingToCompletePerfectMatching :
      GraphPartitePerfectMatching (2 * r) k → CompletePerfectMatching (r * k)) := by
  intro first second h
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · rw [first.2.2.verts_eq_univ, second.2.2.verts_eq_univ]
  · have hsub := congrArg Subtype.val h
    have hadj := congrArg SimpleGraph.Subgraph.Adj hsub
    funext u v
    apply propext
    have hrelabeled := congrFun
      (congrFun hadj (bookVertexEvenFinEquiv r k u))
      (bookVertexEvenFinEquiv r k v)
    simp only [graphPartiteMatchingToCompletePerfectMatching,
      relabelBookMatchingGraph, SimpleGraph.toSubgraph_adj,
      Equiv.symm_apply_apply] at hrelabeled
    exact Iff.of_eq hrelabeled

theorem decodedRangeEdge_perfectMatchingGraph_adj
    {m : ℕ} (code : PerfectMatchingCode m) {a b : ℕ}
    (hedge : (a, b) ∈
      decodePerfectMatchingCode m code (List.range (2 * m))) :
    ∃ (ha : a < 2 * m) (hb : b < 2 * m),
      (perfectMatchingGraphOfCode code).1.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hperm := flattenPairList_decodePerfectMatchingCode_perm m code
    (List.range (2 * m)) (by simp)
  have haMemFlat : a ∈ flattenPairList
      (decodePerfectMatchingCode m code (List.range (2 * m))) :=
    List.mem_flatMap.2 ⟨(a, b), hedge, by simp [pairEndpoints]⟩
  have hbMemFlat : b ∈ flattenPairList
      (decodePerfectMatchingCode m code (List.range (2 * m))) :=
    List.mem_flatMap.2 ⟨(a, b), hedge, by simp [pairEndpoints]⟩
  have ha : a < 2 * m := List.mem_range.mp (hperm.mem_iff.mp haMemFlat)
  have hb : b < 2 * m := List.mem_range.mp (hperm.mem_iff.mp hbMemFlat)
  let first : Fin (2 * m) := ⟨a, ha⟩
  let second : Fin (2 * m) := ⟨b, hb⟩
  have hfin : (first, second) ∈
      decodePerfectMatchingCode m code (finVertexList (2 * m)) := by
    have hmap := decode_finVertexList_map_val m (2 * m) code
    rw [← hmap] at hedge
    rcases List.mem_map.mp hedge with ⟨⟨u, v⟩, huv, heq⟩
    have hu : u = first := by
      apply Fin.ext
      exact congrArg Prod.fst heq
    have hv : v = second := by
      apply Fin.ext
      exact congrArg Prod.snd heq
    simpa [hu, hv] using huv
  have hflatNodup := flattenPairList_decodePerfectMatchingCode_nodup m code
    (finVertexList (2 * m)) (by simp) (nodup_finVertexList _)
  have hpairNodup := (List.nodup_flatMap.mp hflatNodup).1 _ hfin
  have hne : first ≠ second := by
    simpa [pairEndpoints] using hpairNodup
  refine ⟨ha, hb, ?_⟩
  change (pairListGraph
    (decodePerfectMatchingCode m code (finVertexList (2 * m)))).Adj first second
  rw [pairListGraph_adj_iff]
  exact ⟨Or.inl hfin, hne⟩

def IsEvenPartitePerfectMatchingCode
    (r k : ℕ) (code : PerfectMatchingCode (r * k)) : Prop :=
  (decodePerfectMatchingCode (r * k) code (List.range (2 * (r * k)))).all
    (fun edge => decide (edge.1 / k ≠ edge.2 / k)) = true

instance (r k : ℕ) (code : PerfectMatchingCode (r * k)) :
    Decidable (IsEvenPartitePerfectMatchingCode r k code) := by
  unfold IsEvenPartitePerfectMatchingCode
  infer_instance

def EvenPartitePerfectMatching (r k : ℕ) :=
  {code : PerfectMatchingCode (r * k) //
    IsEvenPartitePerfectMatchingCode r k code}

instance (r k : ℕ) : Fintype (EvenPartitePerfectMatching r k) := by
  unfold EvenPartitePerfectMatching
  infer_instance

noncomputable def partitePerfectMatchingEvenEquiv (r k : ℕ) :
    PartitePerfectMatching (2 * r) k ≃ EvenPartitePerfectMatching r k := by
  unfold PartitePerfectMatching EvenPartitePerfectMatching
    IsPartitePerfectMatchingCode IsEvenPartitePerfectMatchingCode
  have hhalf : ((2 * r) * k) / 2 = r * k := by
    rw [show (2 * r) * k = 2 * (r * k) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hlength : (2 * r) * k = 2 * (r * k) := by ring
  rw [hhalf, hlength]

noncomputable def graphPartiteMatchingCodeRaw
    {r k : ℕ} (matching : GraphPartitePerfectMatching (2 * r) k) :
    PerfectMatchingCode (r * k) :=
  (perfectMatchingCodeEquivCompletePerfectMatching (r * k)).symm
    (graphPartiteMatchingToCompletePerfectMatching matching)

theorem graphPartiteMatchingCodeRaw_isEvenPartite
    {r k : ℕ} (hk : 0 < k)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    IsEvenPartitePerfectMatchingCode r k
      (graphPartiteMatchingCodeRaw matching) := by
  rw [IsEvenPartitePerfectMatchingCode, List.all_eq_true]
  intro edge hedge
  rcases edge with ⟨a, b⟩
  rcases decodedRangeEdge_perfectMatchingGraph_adj
      (graphPartiteMatchingCodeRaw matching) hedge with ⟨ha, hb, hadj⟩
  have hgraph : perfectMatchingGraphOfCode (graphPartiteMatchingCodeRaw matching) =
      graphPartiteMatchingToCompletePerfectMatching matching := by
    exact (perfectMatchingCodeEquivCompletePerfectMatching (r * k)).apply_symm_apply _
  rw [hgraph] at hadj
  have hbookAdj : matching.1.Adj
      ((bookVertexEvenFinEquiv r k).symm ⟨a, ha⟩)
      ((bookVertexEvenFinEquiv r k).symm ⟨b, hb⟩) := by
    exact hadj
  have hparts :
      ((bookVertexEvenFinEquiv r k).symm ⟨a, ha⟩).1 ≠
        ((bookVertexEvenFinEquiv r k).symm ⟨b, hb⟩).1 := by
    have := matching.1.adj_sub hbookAdj
    change _ ≠ _ at this
    exact this
  apply decide_eq_true
  intro hab
  apply hparts
  apply Fin.ext
  have hfirst := bookVertexEvenFinEquiv_val_div hk
    ((bookVertexEvenFinEquiv r k).symm ⟨a, ha⟩)
  have hsecond := bookVertexEvenFinEquiv_val_div hk
    ((bookVertexEvenFinEquiv r k).symm ⟨b, hb⟩)
  simp only [Equiv.apply_symm_apply] at hfirst hsecond
  exact hfirst.symm.trans (hab.trans hsecond)

noncomputable def graphPartiteMatchingToEvenCode
    {r k : ℕ} (hk : 0 < k)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    EvenPartitePerfectMatching r k :=
  ⟨graphPartiteMatchingCodeRaw matching,
    graphPartiteMatchingCodeRaw_isEvenPartite hk matching⟩

theorem graphPartiteMatchingToEvenCode_injective
    {r k : ℕ} (hk : 0 < k) :
    Function.Injective (graphPartiteMatchingToEvenCode hk :
      GraphPartitePerfectMatching (2 * r) k → EvenPartitePerfectMatching r k) := by
  intro first second h
  apply graphPartiteMatchingToCompletePerfectMatching_injective
  apply (perfectMatchingCodeEquivCompletePerfectMatching (r * k)).symm.injective
  exact congrArg Subtype.val h

theorem card_graphPartitePerfectMatching_eq_partitePerfectMatching_of_pos
    (r k : ℕ) (hk : 0 < k) :
    Fintype.card (GraphPartitePerfectMatching (2 * r) k) =
      Fintype.card (PartitePerfectMatching (2 * r) k) := by
  have heven : Even ((2 * r) * k) := by
    rw [show (2 * r) * k = 2 * (r * k) by ring]
    exact even_two_mul _
  have hlower : Fintype.card (PartitePerfectMatching (2 * r) k) ≤
      Fintype.card (GraphPartitePerfectMatching (2 * r) k) :=
    Fintype.card_le_of_injective (partiteMatchingGraphOfCode hk heven)
      (partiteMatchingGraphOfCode_injective hk heven)
  have hupper : Fintype.card (GraphPartitePerfectMatching (2 * r) k) ≤
      Fintype.card (EvenPartitePerfectMatching r k) :=
    Fintype.card_le_of_injective (graphPartiteMatchingToEvenCode hk)
      (graphPartiteMatchingToEvenCode_injective hk)
  have heqCard : Fintype.card (PartitePerfectMatching (2 * r) k) =
      Fintype.card (EvenPartitePerfectMatching r k) :=
    Fintype.card_congr (partitePerfectMatchingEvenEquiv r k)
  rw [← heqCard] at hupper
  exact le_antisymm hupper hlower

def emptyGraphPartitePerfectMatching (r : ℕ) :
    GraphPartitePerfectMatching (2 * r) 0 := by
  refine ⟨⊤, ?_⟩
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro vertex
  exact Fin.elim0 vertex.2

theorem card_graphPartitePerfectMatching_zero (r : ℕ) :
    Fintype.card (GraphPartitePerfectMatching (2 * r) 0) = 1 := by
  have hupper : Fintype.card (GraphPartitePerfectMatching (2 * r) 0) ≤
      Fintype.card (CompletePerfectMatching 0) :=
    Fintype.card_le_of_injective graphPartiteMatchingToCompletePerfectMatching
      graphPartiteMatchingToCompletePerfectMatching_injective
  rw [card_completePerfectMatching] at hupper
  have hlower : 0 < Fintype.card (GraphPartitePerfectMatching (2 * r) 0) :=
    Fintype.card_pos_iff.mpr ⟨emptyGraphPartitePerfectMatching r⟩
  norm_num at hupper
  omega

theorem card_partitePerfectMatching_zero (r : ℕ) :
    Fintype.card (PartitePerfectMatching (2 * r) 0) = 1 := by
  have hzero : ((2 * r) * 0) / 2 = 0 := by simp
  let codeEquiv : PerfectMatchingCode (((2 * r) * 0) / 2) ≃ Unit :=
    Equiv.cast (congrArg PerfectMatchingCode hzero)
  let e : PartitePerfectMatching (2 * r) 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨codeEquiv.symm (), by
        simp [IsPartitePerfectMatchingCode, decodePerfectMatchingCode]⟩
      left_inv := fun matching => by
        apply Subtype.ext
        apply codeEquiv.injective
        exact Subsingleton.elim _ _
      right_inv := fun value => Subsingleton.elim _ _ }
  simpa using Fintype.card_congr e

/-- Cardinality bridge between the graph-theoretic matchings used by the
Finner proof and the canonical recursive codes used for Exercise 9.38. -/
theorem card_graphPartitePerfectMatching_eq_partitePerfectMatching
    (r k : ℕ) :
    Fintype.card (GraphPartitePerfectMatching (2 * r) k) =
      Fintype.card (PartitePerfectMatching (2 * r) k) := by
  by_cases hk : k = 0
  · subst k
    rw [card_graphPartitePerfectMatching_zero,
      card_partitePerfectMatching_zero]
  · exact card_graphPartitePerfectMatching_eq_partitePerfectMatching_of_pos
      r k (Nat.pos_of_ne_zero hk)

noncomputable def graphPartitePerfectMatchingEquivCode (r k : ℕ) :
    GraphPartitePerfectMatching (2 * r) k ≃
      PartitePerfectMatching (2 * r) k :=
  Fintype.equivOfCardEq
    (card_graphPartitePerfectMatching_eq_partitePerfectMatching r k)

theorem homogeneous_evenMoment_le_partiteMatching_count
    {r k n : ℕ} (hn : 0 < n) (f : {−1,1}^[n] → ℝ)
    (hf : IsFourierHomogeneous f k) :
    (𝔼 x, f x ^ (2 * r)) ≤
      (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ) /
        (Nat.factorial k : ℝ) ^ r * fourierWeightAtLevel k f ^ r := by
  simpa [card_graphPartitePerfectMatching_eq_partitePerfectMatching r k] using
    homogeneous_evenMoment_le_graphMatching_count (r := r) hn f hf

theorem fourierWeightAtLevel_eq_uniformLpNorm_two_sq_of_homogeneous
    {n k : ℕ} (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    fourierWeightAtLevel k f = uniformLpNorm 2 f ^ 2 := by
  rw [uniformLpNorm_two_sq_eq_uniformInner, parseval]
  unfold fourierWeightAtLevel fourierWeight
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S _ hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hcoeff : fourierCoeff f S = 0 := by
    by_contra hne
    exact hS (hf S hne)
  rw [hcoeff]
  simp

/-- Exercise 9.37(e), final displayed norm inequality with the canonical
matching count from Exercise 9.38. -/
theorem homogeneous_uniformLpNorm_le_partiteMatching
    {r k n : ℕ} (hr : 0 < r) (hn : 0 < n)
    (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      Real.rpow (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ)
          (1 / (2 * r : ℝ)) /
        Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f := by
  let C : ℝ := Fintype.card (PartitePerfectMatching (2 * r) k)
  let F : ℝ := Nat.factorial k
  let N : ℝ := uniformLpNorm 2 f
  let B : ℝ := Real.rpow C (1 / (2 * r : ℝ)) / Real.sqrt F * N
  have hC : 0 ≤ C := by positivity
  have hF : 0 ≤ F := by positivity
  have hN : 0 ≤ N := uniformLpNorm_nonneg 2 f
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hmoment := homogeneous_evenMoment_le_partiteMatching_count
    (r := r) hn f hf
  have hweight := fourierWeightAtLevel_eq_uniformLpNorm_two_sq_of_homogeneous f hf
  have hBpow : B ^ (2 * r) =
      C / F ^ r * fourierWeightAtLevel k f ^ r := by
    dsimp [B]
    rw [mul_pow, div_pow]
    have hq : (2 * r : ℕ) ≠ 0 := by omega
    have hroot :
        (Real.rpow C (1 / (2 * r : ℝ))) ^ (2 * r) = C := by
      rw [show (1 / (2 * r : ℝ)) = (((2 * r : ℕ) : ℝ))⁻¹ by
        norm_num [one_div]]
      exact Real.rpow_inv_natCast_pow hC hq
    change (Real.rpow C (1 / (2 * r : ℝ))) ^ (2 * r) /
        Real.sqrt F ^ (2 * r) * N ^ (2 * r) =
      C / F ^ r * fourierWeightAtLevel k f ^ r
    rw [hroot]
    rw [show Real.sqrt F ^ (2 * r) = (Real.sqrt F ^ 2) ^ r by
      rw [pow_mul]]
    rw [Real.sq_sqrt hF]
    rw [show N ^ (2 * r) = (N ^ 2) ^ r by rw [pow_mul]]
    rw [hweight]
  have hpow : uniformLpNorm (2 * r : ℝ) f ^ (2 * r) ≤ B ^ (2 * r) := by
    rw [uniformLpNorm_even_pow_eq_expect_even r hr, hBpow]
    exact hmoment
  exact (pow_le_pow_iff_left₀ (uniformLpNorm_nonneg _ _) hB (by omega)).mp hpow

/-! ### Corrected counting bound for Exercise 9.38(c) -/

def remainingPartSlice
    {r k : ℕ} (remaining : Finset (BookPartiteVertex (2 * r) k))
    (part : Fin (2 * r)) : Finset (BookPartiteVertex (2 * r) k) :=
  remaining.filter fun vertex => vertex.1 = part

noncomputable def greedyLargestPart
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k)) : Fin (2 * r) := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  exact (Finite.exists_max fun part : Fin (2 * r) =>
    (remainingPartSlice remaining part).card).choose

theorem remainingPartSlice_card_le_greedyLargestPart
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (part : Fin (2 * r)) :
    (remainingPartSlice remaining part).card ≤
      (remainingPartSlice remaining (greedyLargestPart hr remaining)).card := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  exact (Finite.exists_max fun part : Fin (2 * r) =>
    (remainingPartSlice remaining part).card).choose_spec part

theorem sum_card_remainingPartSlice
    {r k : ℕ} (remaining : Finset (BookPartiteVertex (2 * r) k)) :
    (∑ part : Fin (2 * r), (remainingPartSlice remaining part).card) =
      remaining.card := by
  classical
  calc
    (∑ part : Fin (2 * r), (remainingPartSlice remaining part).card) =
        ∑ part : Fin (2 * r), ∑ vertex ∈ remaining,
          if vertex.1 = part then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro part _
      rw [← Finset.sum_filter]
      simp [remainingPartSlice]
    _ = ∑ vertex ∈ remaining, ∑ part : Fin (2 * r),
          if vertex.1 = part then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = remaining.card := by
      simp [eq_comm]

theorem remaining_card_le_parts_mul_largest
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k)) :
    remaining.card ≤ (2 * r) *
      (remainingPartSlice remaining (greedyLargestPart hr remaining)).card := by
  rw [← sum_card_remainingPartSlice]
  calc
    (∑ part : Fin (2 * r), (remainingPartSlice remaining part).card) ≤
        ∑ _part : Fin (2 * r),
          (remainingPartSlice remaining (greedyLargestPart hr remaining)).card := by
      exact Finset.sum_le_sum fun part _ =>
        remainingPartSlice_card_le_greedyLargestPart hr remaining part
    _ = (2 * r) *
        (remainingPartSlice remaining (greedyLargestPart hr remaining)).card := by
      simp

theorem greedyLargestPartSlice_nonempty
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) :
    (remainingPartSlice remaining (greedyLargestPart hr remaining)).Nonempty := by
  rcases hremaining with ⟨vertex, hvertex⟩
  have hpositive : 0 < (remainingPartSlice remaining vertex.1).card := by
    rw [Finset.card_pos]
    exact ⟨vertex, by simp [remainingPartSlice, hvertex]⟩
  have hle := remainingPartSlice_card_le_greedyLargestPart hr remaining vertex.1
  exact Finset.card_pos.mp (hpositive.trans_le hle)

noncomputable def greedyPivot
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) : BookPartiteVertex (2 * r) k :=
  (greedyLargestPartSlice_nonempty hr remaining hremaining).choose

theorem greedyPivot_mem
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) :
    greedyPivot hr remaining hremaining ∈ remaining := by
  have hs := (greedyLargestPartSlice_nonempty hr remaining hremaining).choose_spec
  exact (Finset.mem_filter.mp hs).1

theorem greedyPivot_part
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) :
    (greedyPivot hr remaining hremaining).1 = greedyLargestPart hr remaining := by
  have hs := (greedyLargestPartSlice_nonempty hr remaining hremaining).choose_spec
  exact (Finset.mem_filter.mp hs).2

noncomputable def greedyPartnerChoices
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) : Finset (BookPartiteVertex (2 * r) k) :=
  remaining.filter fun vertex =>
    vertex.1 ≠ (greedyPivot hr remaining hremaining).1

theorem card_greedyPartnerChoices_add_largest
    {r k : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) :
    (greedyPartnerChoices hr remaining hremaining).card +
        (remainingPartSlice remaining (greedyLargestPart hr remaining)).card =
      remaining.card := by
  have hpivot := greedyPivot_part hr remaining hremaining
  simpa [greedyPartnerChoices, remainingPartSlice, hpivot, eq_comm,
    Nat.add_comm] using
    Finset.card_filter_add_card_filter_not
      (s := remaining)
      (p := fun vertex : BookPartiteVertex (2 * r) k =>
        vertex.1 = greedyLargestPart hr remaining)

theorem card_greedyPartnerChoices_le
    {r k s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hcard : remaining.card = 2 * s) :
    (greedyPartnerChoices hr remaining (by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty] at hcard
      simp at hcard
      omega)).card ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ) * (s : ℝ)) := by
  let hremaining : remaining.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hcard
    simp at hcard
    omega
  let choices := (greedyPartnerChoices hr remaining hremaining).card
  let largest :=
    (remainingPartSlice remaining (greedyLargestPart hr remaining)).card
  have havgNat : s ≤ r * largest := by
    have hmax := remaining_card_le_parts_mul_largest hr remaining
    rw [hcard] at hmax
    have hmax' : 2 * s ≤ 2 * (r * largest) := by
      simpa [largest, mul_assoc] using hmax
    omega
  have hsumNat : choices + largest = 2 * s := by
    dsimp [choices, largest]
    rw [card_greedyPartnerChoices_add_largest hr remaining hremaining, hcard]
  have havg : (s : ℝ) ≤ (r : ℝ) * (largest : ℝ) := by
    exact_mod_cast havgNat
  have hsum : (choices : ℝ) + largest = 2 * s := by
    exact_mod_cast hsumNat
  have hmul : (r : ℝ) * choices + (r : ℝ) * largest =
      2 * (r : ℝ) * s := by nlinarith
  have hchoice : (r : ℝ) * choices ≤ (2 * r - 1 : ℝ) * s := by
    nlinarith
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  change (choices : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) / (r : ℝ) * (s : ℝ)
  rw [show ((2 * r - 1 : ℕ) : ℝ) / (r : ℝ) * (s : ℝ) =
    (((2 * r - 1 : ℕ) : ℝ) * (s : ℝ)) / (r : ℝ) by ring]
  rw [le_div_iff₀ hrR]
  have hcast : (((r * 2 - 1 : ℕ) : ℝ)) = (r : ℝ) * 2 - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r * 2)]
    norm_num
  simpa [mul_comm, hcast] using hchoice

noncomputable def PartitePairingTrace
    {r k : ℕ} (hr : 0 < r) :
    (s : ℕ) → Finset (BookPartiteVertex (2 * r) k) → Type
  | 0, _remaining => Unit
  | s + 1, remaining =>
      Σ hremaining : PLift remaining.Nonempty,
        Σ partner : ↥(greedyPartnerChoices hr remaining hremaining.down),
          PartitePairingTrace hr s
            ((remaining.erase (greedyPivot hr remaining hremaining.down)).erase partner.1)

@[reducible] noncomputable def partitePairingTraceFintype
    {r k : ℕ} (hr : 0 < r) :
    (s : ℕ) → (remaining : Finset (BookPartiteVertex (2 * r) k)) →
      Fintype (PartitePairingTrace hr s remaining)
  | 0, _remaining => by
      simp only [PartitePairingTrace]
      infer_instance
  | s + 1, remaining => by
      rw [PartitePairingTrace]
      let outer : ∀ hremaining : PLift remaining.Nonempty,
          Fintype (Σ partner : ↥(greedyPartnerChoices hr remaining hremaining.down),
            PartitePairingTrace hr s
              ((remaining.erase (greedyPivot hr remaining hremaining.down)).erase partner.1)) :=
        fun hremaining => by
          letI : ∀ partner : ↥(greedyPartnerChoices hr remaining hremaining.down),
              Fintype (PartitePairingTrace hr s
                ((remaining.erase (greedyPivot hr remaining hremaining.down)).erase
                  partner.1)) := fun partner =>
            partitePairingTraceFintype hr s
              ((remaining.erase (greedyPivot hr remaining hremaining.down)).erase
                partner.1)
          exact Sigma.instFintype
      exact @Sigma.instFintype _ _ outer (Fintype.ofFinite _)

noncomputable instance
    {r k : ℕ} (hr : 0 < r) (s : ℕ)
    (remaining : Finset (BookPartiteVertex (2 * r) k)) :
    Fintype (PartitePairingTrace hr s remaining) :=
  partitePairingTraceFintype hr s remaining

noncomputable def partitePairingTraceSuccEquiv
    {r k s : ℕ} (hr : 0 < r)
    (remaining : Finset (BookPartiteVertex (2 * r) k))
    (hremaining : remaining.Nonempty) :
    PartitePairingTrace hr (s + 1) remaining ≃
      Σ partner : ↥(greedyPartnerChoices hr remaining hremaining),
        PartitePairingTrace hr s
          ((remaining.erase (greedyPivot hr remaining hremaining)).erase partner.1) := by
  rw [PartitePairingTrace]
  refine
    { toFun := fun trace => by
        cases Subsingleton.elim trace.1 (PLift.up hremaining)
        exact trace.2
      invFun := fun trace => ⟨PLift.up hremaining, trace⟩
      left_inv := fun trace => by
        cases Subsingleton.elim trace.1 (PLift.up hremaining)
        rfl
      right_inv := fun trace => rfl }

theorem card_partitePairingTrace_le
    {r k : ℕ} (hr : 0 < r) :
    ∀ (s : ℕ) (remaining : Finset (BookPartiteVertex (2 * r) k)),
      remaining.card = 2 * s →
      (Fintype.card (PartitePairingTrace hr s remaining) : ℝ) ≤
        (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ s *
          (Nat.factorial s : ℝ)
  | 0, remaining, hcard => by
      have hempty : remaining = ∅ := Finset.card_eq_zero.mp (by omega)
      subst remaining
      simp [PartitePairingTrace]
  | s + 1, remaining, hcard => by
      let hremaining : remaining.Nonempty := by
        exact Finset.card_pos.mp (by omega)
      let pivot := greedyPivot hr remaining hremaining
      let choices := greedyPartnerChoices hr remaining hremaining
      let child : ↥choices → Finset (BookPartiteVertex (2 * r) k) :=
        fun partner => (remaining.erase pivot).erase partner.1
      have hpivotMem : pivot ∈ remaining := greedyPivot_mem hr remaining hremaining
      have hpartnerMem (partner : ↥choices) : partner.1 ∈ remaining := by
        exact (Finset.mem_filter.mp partner.2).1
      have hpartnerPart (partner : ↥choices) : partner.1.1 ≠ pivot.1 := by
        exact (Finset.mem_filter.mp partner.2).2
      have hpartnerNe (partner : ↥choices) : partner.1 ≠ pivot := by
        intro h
        exact hpartnerPart partner (congrArg Sigma.fst h)
      have hpartnerErase (partner : ↥choices) :
          partner.1 ∈ remaining.erase pivot := by
        simp [hpartnerMem partner, hpartnerNe partner]
      have hchildCard (partner : ↥choices) :
          (child partner).card = 2 * s := by
        dsimp [child]
        rw [Finset.card_erase_of_mem (hpartnerErase partner),
          Finset.card_erase_of_mem hpivotMem]
        omega
      have hchild (partner : ↥choices) :
          (Fintype.card (PartitePairingTrace hr s (child partner)) : ℝ) ≤
            (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ s *
              (Nat.factorial s : ℝ) :=
        card_partitePairingTrace_le hr s (child partner) (hchildCard partner)
      have hchoice := card_greedyPartnerChoices_le hr (by omega : 0 < s + 1)
        remaining hcard
      have hchoice' : (choices.card : ℝ) ≤
          (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) * (s + 1 : ℝ) := by
        simpa [choices] using hchoice
      rw [Fintype.card_congr
        (partitePairingTraceSuccEquiv hr remaining hremaining),
        Fintype.card_sigma]
      rw [Nat.cast_sum]
      calc
        ∑ partner : ↥choices,
            (Fintype.card (PartitePairingTrace hr s (child partner)) : ℝ) ≤
            ∑ _partner : ↥choices,
              ((((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ s *
                (Nat.factorial s : ℝ)) :=
          Finset.sum_le_sum fun partner _ => hchild partner
        _ = (choices.card : ℝ) *
            ((((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ s *
              (Nat.factorial s : ℝ)) := by simp
        _ ≤ ((((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) * (s + 1 : ℝ)) *
            ((((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ s *
              (Nat.factorial s : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hchoice' (by positivity)
        _ = (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (s + 1) *
            (Nat.factorial (s + 1) : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          ring

noncomputable def graphPartiteMatchingPartner
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (vertex : BookPartiteVertex q k) : BookPartiteVertex q k :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 vertex).choose

theorem graphPartiteMatchingPartner_adj
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (vertex : BookPartiteVertex q k) :
    matching.1.Adj vertex (graphPartiteMatchingPartner matching vertex) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 vertex).choose_spec.1

theorem graphPartiteMatchingPartner_unique
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (vertex neighbor : BookPartiteVertex q k)
    (hneighbor : matching.1.Adj vertex neighbor) :
    neighbor = graphPartiteMatchingPartner matching vertex :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp matching.2 vertex).choose_spec.2
    neighbor hneighbor

theorem graphPartiteMatchingPartner_involutive
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) :
    Function.Involutive (graphPartiteMatchingPartner matching) := by
  intro vertex
  exact (graphPartiteMatchingPartner_unique matching
    (graphPartiteMatchingPartner matching vertex) vertex
    (graphPartiteMatchingPartner_adj matching vertex).symm).symm

theorem graphPartiteMatchingPartner_part_ne
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (vertex : BookPartiteVertex q k) :
    (graphPartiteMatchingPartner matching vertex).1 ≠ vertex.1 := by
  have hadj := matching.1.adj_sub (graphPartiteMatchingPartner_adj matching vertex)
  change vertex.1 ≠ (graphPartiteMatchingPartner matching vertex).1 at hadj
  exact hadj.symm

def GraphMatchingClosedOn
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (remaining : Finset (BookPartiteVertex q k)) : Prop :=
  ∀ vertex ∈ remaining, graphPartiteMatchingPartner matching vertex ∈ remaining

theorem graphMatchingClosedOn_univ
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k) :
    GraphMatchingClosedOn matching Finset.univ := by
  intro vertex _
  exact Finset.mem_univ _

theorem graphMatchingClosedOn_erase_pair
    {q k : ℕ} (matching : GraphPartitePerfectMatching q k)
    (remaining : Finset (BookPartiteVertex q k))
    (hclosed : GraphMatchingClosedOn matching remaining)
    (vertex : BookPartiteVertex q k) (_hvertex : vertex ∈ remaining) :
    GraphMatchingClosedOn matching
      ((remaining.erase vertex).erase (graphPartiteMatchingPartner matching vertex)) := by
  intro other hother
  simp only [Finset.mem_erase] at hother ⊢
  refine ⟨?_, ?_, hclosed other hother.2.2⟩
  · intro hpartnerVertex
    have := congrArg (graphPartiteMatchingPartner matching) hpartnerVertex
    rw [graphPartiteMatchingPartner_involutive matching other,
      graphPartiteMatchingPartner_involutive matching vertex] at this
    exact hother.2.1 this
  · intro hpartner
    have := congrArg (graphPartiteMatchingPartner matching) hpartner
    rw [graphPartiteMatchingPartner_involutive matching other] at this
    exact hother.1 this

noncomputable def graphMatchingTrace
    {r k : ℕ} (hr : 0 < r)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    (s : ℕ) → (remaining : Finset (BookPartiteVertex (2 * r) k)) →
      remaining.card = 2 * s → GraphMatchingClosedOn matching remaining →
      PartitePairingTrace hr s remaining
  | 0, _remaining, _hcard, _hclosed => ()
  | s + 1, remaining, hcard, hclosed => by
      let hremaining : remaining.Nonempty := Finset.card_pos.mp (by omega)
      let pivot := greedyPivot hr remaining hremaining
      let partner := graphPartiteMatchingPartner matching pivot
      have hpivotMem : pivot ∈ remaining := greedyPivot_mem hr remaining hremaining
      have hpartnerMem : partner ∈ remaining := hclosed pivot hpivotMem
      have hpartnerPart : partner.1 ≠ pivot.1 :=
        graphPartiteMatchingPartner_part_ne matching pivot
      have hpartnerChoice : partner ∈ greedyPartnerChoices hr remaining hremaining := by
        rw [greedyPartnerChoices, Finset.mem_filter]
        refine ⟨hpartnerMem, ?_⟩
        change partner.1 ≠ pivot.1
        exact hpartnerPart
      have hpartnerNe : partner ≠ pivot := by
        intro h
        exact hpartnerPart (congrArg Sigma.fst h)
      have hpartnerErase : partner ∈ remaining.erase pivot := by
        simp [hpartnerMem, hpartnerNe]
      have hchildCard : ((remaining.erase pivot).erase partner).card = 2 * s := by
        rw [Finset.card_erase_of_mem hpartnerErase,
          Finset.card_erase_of_mem hpivotMem]
        omega
      have hchildClosed := graphMatchingClosedOn_erase_pair matching remaining
        hclosed pivot hpivotMem
      exact (partitePairingTraceSuccEquiv (s := s) hr remaining hremaining).symm
        ⟨⟨partner, hpartnerChoice⟩,
        graphMatchingTrace hr matching s ((remaining.erase pivot).erase partner)
          hchildCard hchildClosed⟩

theorem graphMatchingTrace_partner_eq_on_remaining
    {r k : ℕ} (hr : 0 < r) :
    ∀ (s : ℕ) (remaining : Finset (BookPartiteVertex (2 * r) k))
      (hcard : remaining.card = 2 * s)
      (first second : GraphPartitePerfectMatching (2 * r) k)
      (hclosedFirst : GraphMatchingClosedOn first remaining)
      (hclosedSecond : GraphMatchingClosedOn second remaining),
      graphMatchingTrace hr first s remaining hcard hclosedFirst =
        graphMatchingTrace hr second s remaining hcard hclosedSecond →
      ∀ vertex ∈ remaining,
        graphPartiteMatchingPartner first vertex =
          graphPartiteMatchingPartner second vertex
  | 0, remaining, hcard, first, second, hclosedFirst, hclosedSecond, _htrace,
      vertex, hvertex => by
      have hempty : remaining = ∅ := Finset.card_eq_zero.mp (by omega)
      subst remaining
      simp at hvertex
  | s + 1, remaining, hcard, first, second, hclosedFirst, hclosedSecond, htrace,
      vertex, hvertex => by
      let hremaining : remaining.Nonempty := Finset.card_pos.mp (by omega)
      let pivot := greedyPivot hr remaining hremaining
      let firstPartner := graphPartiteMatchingPartner first pivot
      let secondPartner := graphPartiteMatchingPartner second pivot
      have hpivotMem : pivot ∈ remaining := greedyPivot_mem hr remaining hremaining
      have hfirstPartnerMem : firstPartner ∈ remaining :=
        hclosedFirst pivot hpivotMem
      have hsecondPartnerMem : secondPartner ∈ remaining :=
        hclosedSecond pivot hpivotMem
      have hfirstPart : firstPartner.1 ≠ pivot.1 :=
        graphPartiteMatchingPartner_part_ne first pivot
      have hsecondPart : secondPartner.1 ≠ pivot.1 :=
        graphPartiteMatchingPartner_part_ne second pivot
      have hfirstChoice : firstPartner ∈ greedyPartnerChoices hr remaining hremaining := by
        rw [greedyPartnerChoices, Finset.mem_filter]
        exact ⟨hfirstPartnerMem, hfirstPart⟩
      have hsecondChoice : secondPartner ∈ greedyPartnerChoices hr remaining hremaining := by
        rw [greedyPartnerChoices, Finset.mem_filter]
        exact ⟨hsecondPartnerMem, hsecondPart⟩
      let firstChoice : ↥(greedyPartnerChoices hr remaining hremaining) :=
        ⟨firstPartner, hfirstChoice⟩
      let secondChoice : ↥(greedyPartnerChoices hr remaining hremaining) :=
        ⟨secondPartner, hsecondChoice⟩
      have hfirstNe : firstPartner ≠ pivot := by
        intro h
        exact hfirstPart (congrArg Sigma.fst h)
      have hsecondNe : secondPartner ≠ pivot := by
        intro h
        exact hsecondPart (congrArg Sigma.fst h)
      have hfirstErase : firstPartner ∈ remaining.erase pivot := by
        simp [hfirstPartnerMem, hfirstNe]
      have hsecondErase : secondPartner ∈ remaining.erase pivot := by
        simp [hsecondPartnerMem, hsecondNe]
      have hfirstChildCard :
          ((remaining.erase pivot).erase firstPartner).card = 2 * s := by
        rw [Finset.card_erase_of_mem hfirstErase,
          Finset.card_erase_of_mem hpivotMem]
        omega
      have hsecondChildCard :
          ((remaining.erase pivot).erase secondPartner).card = 2 * s := by
        rw [Finset.card_erase_of_mem hsecondErase,
          Finset.card_erase_of_mem hpivotMem]
        omega
      have hfirstChildClosed := graphMatchingClosedOn_erase_pair first remaining
        hclosedFirst pivot hpivotMem
      have hsecondChildClosed := graphMatchingClosedOn_erase_pair second remaining
        hclosedSecond pivot hpivotMem
      have hfirstTrace :
          (partitePairingTraceSuccEquiv (s := s) hr remaining hremaining)
              (graphMatchingTrace hr first (s + 1) remaining hcard hclosedFirst) =
            ⟨firstChoice,
              graphMatchingTrace hr first s
                ((remaining.erase pivot).erase firstPartner)
                hfirstChildCard hfirstChildClosed⟩ := by
        simp only [graphMatchingTrace, partitePairingTraceSuccEquiv]
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          congr
      have hsecondTrace :
          (partitePairingTraceSuccEquiv (s := s) hr remaining hremaining)
              (graphMatchingTrace hr second (s + 1) remaining hcard hclosedSecond) =
            ⟨secondChoice,
              graphMatchingTrace hr second s
                ((remaining.erase pivot).erase secondPartner)
                hsecondChildCard hsecondChildClosed⟩ := by
        simp only [graphMatchingTrace, partitePairingTraceSuccEquiv]
        apply Sigma.ext
        · rfl
        · apply heq_of_eq
          congr
      have hsigma := congrArg (partitePairingTraceSuccEquiv
        (s := s) hr remaining hremaining) htrace
      rw [hfirstTrace, hsecondTrace] at hsigma
      have hchoiceEq := (Sigma.mk.inj_iff.mp hsigma).1
      have hpartnerEq : firstPartner = secondPartner :=
        congrArg Subtype.val hchoiceEq
      have hsecondChildCard' :
          ((remaining.erase pivot).erase firstPartner).card = 2 * s := by
        simpa only [hpartnerEq] using hsecondChildCard
      have hsecondChildClosed' :
          GraphMatchingClosedOn second
            ((remaining.erase pivot).erase firstPartner) := by
        simpa only [hpartnerEq] using hsecondChildClosed
      have htail :
          graphMatchingTrace hr first s
              ((remaining.erase pivot).erase firstPartner)
              hfirstChildCard hfirstChildClosed =
            graphMatchingTrace hr second s
              ((remaining.erase pivot).erase firstPartner)
              hsecondChildCard' hsecondChildClosed' :=
        by
          have hheq := (Sigma.mk.inj_iff.mp hsigma).2
          let secondTail : PartitePairingTrace hr s
              ((remaining.erase pivot).erase secondChoice.1) :=
            graphMatchingTrace hr second s
              ((remaining.erase pivot).erase secondPartner)
              hsecondChildCard hsecondChildClosed
          have htype : PartitePairingTrace hr s
                ((remaining.erase pivot).erase secondChoice.1) =
              PartitePairingTrace hr s
                ((remaining.erase pivot).erase firstChoice.1) :=
            congrArg (fun choice : ↥(greedyPartnerChoices hr remaining hremaining) =>
              PartitePairingTrace hr s
                ((remaining.erase pivot).erase choice.1)) hchoiceEq.symm
          let castedSecond := cast htype secondTail
          have hcastHeq : castedSecond ≍ secondTail :=
            cast_heq htype secondTail
          have hfirstCast :
              graphMatchingTrace hr first s
                  ((remaining.erase pivot).erase firstPartner)
                  hfirstChildCard hfirstChildClosed =
                castedSecond :=
            eq_of_heq (hheq.trans hcastHeq.symm)
          rw [hfirstCast]
          apply eq_of_heq
          have hdesired : secondTail ≍
              graphMatchingTrace hr second s
                ((remaining.erase pivot).erase firstPartner)
                hsecondChildCard' hsecondChildClosed' := by
            dsimp [secondTail]
            congr
            · exact hpartnerEq.symm
            · exact proof_heq hsecondChildCard hsecondChildCard'
            · exact proof_heq hsecondChildClosed hsecondChildClosed'
          exact hcastHeq.trans hdesired
      by_cases hvPivot : vertex = pivot
      · subst vertex
        exact hpartnerEq
      by_cases hvPartner : vertex = firstPartner
      · subst vertex
        calc
          graphPartiteMatchingPartner first firstPartner = pivot :=
            graphPartiteMatchingPartner_involutive first pivot
          _ = graphPartiteMatchingPartner second secondPartner :=
            (graphPartiteMatchingPartner_involutive second pivot).symm
          _ = graphPartiteMatchingPartner second firstPartner :=
            congrArg (graphPartiteMatchingPartner second) hpartnerEq.symm
      have hvChild : vertex ∈ (remaining.erase pivot).erase firstPartner := by
        simp [hvertex, hvPivot, hvPartner]
      exact graphMatchingTrace_partner_eq_on_remaining hr s
        ((remaining.erase pivot).erase firstPartner) hfirstChildCard
        first second hfirstChildClosed hsecondChildClosed' htail vertex hvChild

noncomputable def graphMatchingFullTrace
    {r k : ℕ} (hr : 0 < r)
    (matching : GraphPartitePerfectMatching (2 * r) k) :
    PartitePairingTrace hr (r * k)
      (Finset.univ : Finset (BookPartiteVertex (2 * r) k)) := by
  apply graphMatchingTrace hr matching (r * k) Finset.univ
  · simp [mul_assoc]
  · exact graphMatchingClosedOn_univ matching

theorem graphMatchingFullTrace_injective
    {r k : ℕ} (hr : 0 < r) :
    Function.Injective (graphMatchingFullTrace hr :
      GraphPartitePerfectMatching (2 * r) k →
        PartitePairingTrace hr (r * k)
          (Finset.univ : Finset (BookPartiteVertex (2 * r) k))) := by
  intro first second htrace
  have hcard : (Finset.univ : Finset (BookPartiteVertex (2 * r) k)).card =
      2 * (r * k) := by simp [mul_assoc]
  have hpartner (vertex : BookPartiteVertex (2 * r) k) :
      graphPartiteMatchingPartner first vertex =
        graphPartiteMatchingPartner second vertex := by
    apply graphMatchingTrace_partner_eq_on_remaining hr (r * k) Finset.univ
      hcard first second (graphMatchingClosedOn_univ first)
      (graphMatchingClosedOn_univ second)
    · exact htrace
    · exact Finset.mem_univ _
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · rw [first.2.2.verts_eq_univ, second.2.2.verts_eq_univ]
  · funext u v
    apply propext
    constructor
    · intro huv
      have hv := graphPartiteMatchingPartner_unique first u v huv
      rw [hv, hpartner]
      exact graphPartiteMatchingPartner_adj second u
    · intro huv
      have hv := graphPartiteMatchingPartner_unique second u v huv
      rw [hv, ← hpartner]
      exact graphPartiteMatchingPartner_adj first u

/-- Corrected strong form of Exercise 9.38(c).  The printed square counts
ordered edge-selection histories; division by `(rk)!` gives the unordered
perfect-matching count used in Exercise 9.37(e). -/
theorem card_partitePerfectMatching_le_factorial_bound_strong
    (r k : ℕ) (hr : 0 < r) :
    (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        (Nat.factorial (r * k) : ℝ) := by
  have hinj : Fintype.card (GraphPartitePerfectMatching (2 * r) k) ≤
      Fintype.card (PartitePairingTrace hr (r * k)
        (Finset.univ : Finset (BookPartiteVertex (2 * r) k))) :=
    Fintype.card_le_of_injective (graphMatchingFullTrace hr)
      (graphMatchingFullTrace_injective hr)
  have hinjR :
      (Fintype.card (GraphPartitePerfectMatching (2 * r) k) : ℝ) ≤
        (Fintype.card (PartitePairingTrace hr (r * k)
          (Finset.univ : Finset (BookPartiteVertex (2 * r) k))) : ℝ) := by
    exact_mod_cast hinj
  rw [card_graphPartitePerfectMatching_eq_partitePerfectMatching] at hinjR
  exact hinjR.trans (card_partitePairingTrace_le hr (r * k) Finset.univ (by
    simp [mul_assoc]))

/-- The literal squared-factorial inequality printed in Exercise 9.38(c), as
a weaker corollary of the corrected unordered count. -/
theorem card_partitePerfectMatching_le_factorial_bound_printed
    (r k : ℕ) (hr : 0 < r) :
    (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        ((Nat.factorial (r * k) : ℝ) ^ 2) := by
  refine (card_partitePerfectMatching_le_factorial_bound_strong r k hr).trans ?_
  have hfac : (1 : ℝ) ≤ Nat.factorial (r * k) := by
    exact_mod_cast Nat.factorial_pos (r * k)
  have hratio : 0 ≤
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) := by positivity
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg ((Nat.factorial (r * k) : ℝ) - 1)]) hratio

theorem matching_count_root_div_sqrt_factorial
    (r k : ℕ) (hr : 0 < r) :
    Real.rpow
        ((((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
          (Nat.factorial (r * k) : ℝ))
        (1 / (2 * r : ℝ)) /
      Real.sqrt (Nat.factorial k : ℝ) =
        matchingImprovementConstant r k *
          Real.sqrt (2 * r - 1 : ℝ) ^ k := by
  let X : ℝ := (2 * r - 1 : ℕ)
  let R : ℝ := r
  let F : ℝ := Nat.factorial k
  let G : ℝ := Nat.factorial (r * k)
  let m : ℕ := r * k
  let q : ℕ := 2 * r
  let D : ℝ := (X / R) ^ m * G
  let E : ℝ := G / (F ^ r * R ^ m)
  let A : ℝ := Real.rpow D (1 / (q : ℝ)) / Real.sqrt F
  let T : ℝ := Real.rpow E (1 / (q : ℝ)) * Real.sqrt X ^ k
  have hX : 0 ≤ X := by positivity
  have hR : 0 < R := by dsimp [R]; exact_mod_cast hr
  have hF : 0 < F := by positivity
  have hG : 0 ≤ G := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hq : q ≠ 0 := by dsimp [q]; omega
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hrootD : Real.rpow D (1 / (q : ℝ)) ^ q = D := by
    rw [show (1 / (q : ℝ)) = ((q : ℝ))⁻¹ by simp [one_div]]
    exact Real.rpow_inv_natCast_pow hD hq
  have hrootE : Real.rpow E (1 / (q : ℝ)) ^ q = E := by
    rw [show (1 / (q : ℝ)) = ((q : ℝ))⁻¹ by simp [one_div]]
    exact Real.rpow_inv_natCast_pow hE hq
  have hApow : A ^ q = D / F ^ r := by
    dsimp [A]
    rw [div_pow]
    change Real.rpow D (1 / (q : ℝ)) ^ q / Real.sqrt F ^ q = D / F ^ r
    rw [hrootD]
    rw [show Real.sqrt F ^ q = (Real.sqrt F ^ 2) ^ r by
      dsimp [q]
      rw [pow_mul]]
    rw [Real.sq_sqrt hF.le]
  have hTpow : T ^ q = D / F ^ r := by
    dsimp [T]
    rw [mul_pow]
    change Real.rpow E (1 / (q : ℝ)) ^ q * (Real.sqrt X ^ k) ^ q =
      D / F ^ r
    rw [hrootE, ← pow_mul]
    have hsqrt : Real.sqrt X ^ (k * q) = X ^ m := by
      rw [show k * q = 2 * m by dsimp [q, m]; ring]
      rw [pow_mul, Real.sq_sqrt hX]
    rw [hsqrt]
    dsimp [D, E]
    have hRzero : R ^ m ≠ 0 := by positivity
    have hFzero : F ^ r ≠ 0 := by positivity
    field_simp
    symm
    calc
      G * R ^ m * (X / R) ^ m =
          G * (R ^ m * (X ^ m / R ^ m)) := by
        rw [div_pow]
        ring
      _ = G * X ^ m := by
        congr 1
        rw [show R ^ m * (X ^ m / R ^ m) =
          R ^ m * X ^ m / R ^ m by ring]
        exact mul_div_cancel_left₀ (X ^ m) hRzero
  have hAT : A = T := by
    apply le_antisymm
    · exact (pow_le_pow_iff_left₀ hA hT hq).mp (hApow.trans hTpow.symm).le
    · exact (pow_le_pow_iff_left₀ hT hA hq).mp (hTpow.trans hApow.symm).le
  have hXcast : (((2 * r - 1 : ℕ) : ℝ)) = 2 * (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    norm_num
  simpa [A, T, D, E, X, R, F, G, m, q, hXcast,
    matchingImprovementConstant] using hAT

/-- Exercise 9.38(c), norm consequence using the corrected unordered count. -/
theorem homogeneous_uniformLpNorm_le_matchingImprovement
    {n : ℕ} (r k : ℕ) (hr : 0 < r) (hn : 0 < n)
    (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      matchingImprovementConstant r k *
        Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by
  let count : ℝ := Fintype.card (PartitePerfectMatching (2 * r) k)
  let bound : ℝ :=
    (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
      (Nat.factorial (r * k) : ℝ)
  have hcount : count ≤ bound :=
    card_partitePerfectMatching_le_factorial_bound_strong r k hr
  have hcountNonneg : 0 ≤ count := by positivity
  have hroot : Real.rpow count (1 / (2 * r : ℝ)) ≤
      Real.rpow bound (1 / (2 * r : ℝ)) :=
    Real.rpow_le_rpow hcountNonneg hcount (by positivity)
  calc
    uniformLpNorm (2 * r : ℝ) f ≤
        Real.rpow count (1 / (2 * r : ℝ)) /
          Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f :=
      homogeneous_uniformLpNorm_le_partiteMatching hr hn f hf
    _ ≤ Real.rpow bound (1 / (2 * r : ℝ)) /
          Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hroot (Real.sqrt_nonneg _))
        (uniformLpNorm_nonneg _ _)
    _ = matchingImprovementConstant r k *
        Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by
      rw [matching_count_root_div_sqrt_factorial r k hr]

/-- Exercise 9.38(d): the corrected combinatorial improvement and `C_{q,k} ≤ 1`
recover the homogeneous Bonami bound. -/
theorem homogeneous_uniformLpNorm_le_sqrt_two_mul_sub_one
    {n : ℕ} (r k : ℕ) (hr : 0 < r) (hn : 0 < n)
    (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by
  calc
    uniformLpNorm (2 * r : ℝ) f ≤
        matchingImprovementConstant r k *
          Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f :=
      homogeneous_uniformLpNorm_le_matchingImprovement r k hr hn f hf
    _ ≤ 1 * Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by
      calc
        matchingImprovementConstant r k *
            Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f =
          matchingImprovementConstant r k *
            (Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f) := by ring
        _ ≤ 1 * (Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f) :=
          mul_le_mul_of_nonneg_right (matchingImprovementConstant_le_one r k hr)
            (mul_nonneg (by positivity) (uniformLpNorm_nonneg 2 f))
        _ = 1 * Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by ring
    _ = Real.sqrt (2 * r - 1 : ℝ) ^ k * uniformLpNorm 2 f := by ring

/-- Exercise 9.38(b), direct double-factorial norm consequence. -/
theorem homogeneous_uniformLpNorm_le_doubleFactorial
    {n : ℕ} (r k : ℕ) (hr : 0 < r) (hn : 0 < n)
    (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      Real.rpow (Nat.doubleFactorial (2 * r * k - 1) : ℝ)
          (1 / (2 * r : ℝ)) /
        Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f := by
  have hcountNat := natCard_partitePerfectMatching_le_doubleFactorial r k
  have hcount :
      (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ) ≤
        (Nat.doubleFactorial (2 * r * k - 1) : ℝ) := by
    have hcountNat' : Fintype.card (PartitePerfectMatching (2 * r) k) ≤
        Nat.doubleFactorial (2 * r * k - 1) := by
      simpa only [Nat.card_eq_fintype_card] using hcountNat
    exact_mod_cast hcountNat'
  have hroot := Real.rpow_le_rpow
    (show 0 ≤ (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ) by positivity)
    hcount (show 0 ≤ 1 / (2 * r : ℝ) by positivity)
  calc
    uniformLpNorm (2 * r : ℝ) f ≤
        Real.rpow (Fintype.card (PartitePerfectMatching (2 * r) k) : ℝ)
            (1 / (2 * r : ℝ)) /
          Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f :=
      homogeneous_uniformLpNorm_le_partiteMatching hr hn f hf
    _ ≤ Real.rpow (Nat.doubleFactorial (2 * r * k - 1) : ℝ)
            (1 / (2 * r : ℝ)) /
          Real.sqrt (Nat.factorial k : ℝ) * uniformLpNorm 2 f := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hroot (Real.sqrt_nonneg _))
        (uniformLpNorm_nonneg _ _)

theorem isFourierHomogeneous_fourierDegree_le
    {n k : ℕ} (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    fourierDegree f ≤ k := by
  rw [fourierDegree_le_iff]
  intro S hcard
  by_contra hcoeff
  exact (Nat.ne_of_gt hcard) (hf S hcoeff)

/-- Exercise 9.38(b), the coarser displayed `q^{k/2}` consequence. -/
theorem homogeneous_uniformLpNorm_le_sqrt_q
    {n : ℕ} (r k : ℕ) (hr : 0 < r)
    (f : {−1,1}^[n] → ℝ) (hf : IsFourierHomogeneous f k) :
    uniformLpNorm (2 * r : ℝ) f ≤
      Real.sqrt (2 * r : ℝ) ^ k * uniformLpNorm 2 f :=
  homogeneous_uniformLpNorm_le_sqrt_two_mul r k hr f
    (isFourierHomogeneous_fourierDegree_le f hf)

/-- Formal diagnosis of the second Exercise 9.38 erratum: when `rk > 1`,
the printed squared-factorial right-hand side is strictly larger than the
correct unordered-matching right-hand side, so it cannot yield the stated
single-factorial `C_{q,k}` merely by algebraic rewriting. -/
theorem factorial_bound_strong_lt_printed
    (r k : ℕ) (hr : 0 < r) (hm : 1 < r * k) :
    (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        (Nat.factorial (r * k) : ℝ) <
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) *
        ((Nat.factorial (r * k) : ℝ) ^ 2) := by
  have hratio : 0 <
      (((2 * r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ (r * k) := by
    have : 0 < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * r - 1)
    positivity
  have hfacNat : 1 < Nat.factorial (r * k) :=
    Nat.one_lt_factorial.mpr hm
  have hfac : (1 : ℝ) < Nat.factorial (r * k) := by exact_mod_cast hfacNat
  apply mul_lt_mul_of_pos_left _ hratio
  nlinarith [sq_nonneg ((Nat.factorial (r * k) : ℝ) - 1)]



/-- The four level-`3d` supports constructed from six disjoint `d`-blocks. -/
def SixDisjointBlockChoice.toParityTuple
    {n d : ℕ} (choice : SixDisjointBlockChoice n d) :
    LevelKParityTuple n (3 * d) 4 :=
  ⟨fun v ↦ choice.incidentSupport v,
    choice.tupleSymmDiff_incidentSupport,
    choice.incidentSupport_card⟩

/-- The six-block construction is injective: every edge block is recovered as the
intersection of its endpoint supports. -/
theorem SixDisjointBlockChoice.toParityTuple_injective
    {n d : ℕ} :
    Function.Injective
      (SixDisjointBlockChoice.toParityTuple :
        SixDisjointBlockChoice n d → LevelKParityTuple n (3 * d) 4) := by
  intro first second htuple
  apply DisjointBlockChoices.ext_of_blocks_eq first second
  apply List.ext_get
  · rw [DisjointBlockChoices.blocks_length, DisjointBlockChoices.blocks_length]
  · intro index hfirst hsecond
    let edge : Fin 6 := ⟨index, by
      simpa [DisjointBlockChoices.blocks_length] using hfirst⟩
    have hsupport (v : Fin 4) :
        first.incidentSupport v = second.incidentSupport v := by
      exact congrArg (fun tuple ↦ tuple.1 v) htuple
    have hblock : first.block edge = second.block edge := by
      calc
        first.block edge =
            first.incidentSupport (k4EdgeEnds edge).1 ∩
              first.incidentSupport (k4EdgeEnds edge).2 :=
          first.block_eq_incidentSupport_inter edge
        _ = second.incidentSupport (k4EdgeEnds edge).1 ∩
              second.incidentSupport (k4EdgeEnds edge).2 := by
          rw [hsupport, hsupport]
        _ = second.block edge :=
          (second.block_eq_incidentSupport_inter edge).symm
    simpa [SixDisjointBlockChoice.block, edge] using hblock

/-- The moment of the level-`k` monomial sum counts its parity-zero support tuples. -/
theorem expect_levelKPolynomial_pow_eq_natCard_parityTuple
    (n k q : ℕ) :
    (𝔼 x, levelKPolynomial (n := n) k x ^ q) =
      (Nat.card (LevelKParityTuple n k q) : ℝ) := by
  rw [expect_pow_eq_sum_fourierCoeff_of_tupleSymmDiff_empty q
    (levelKPolynomial (n := n) k)]
  simp_rw [fourierCoeff_levelKPolynomial]
  let good : (Fin q → Finset (Fin n)) → Prop := fun sets ↦
    tupleSymmDiff sets = ∅ ∧ ∀ j, (sets j).card = k
  have hterm (sets : Fin q → Finset (Fin n)) :
      (∏ j, if (sets j).card = k then (1 : ℝ) else 0) =
        if (∀ j, (sets j).card = k) then 1 else 0 := by
    by_cases hall : ∀ j, (sets j).card = k
    · simp [hall]
    · push Not at hall
      rcases hall with ⟨j, hj⟩
      rw [if_neg (by simpa using ⟨j, hj⟩)]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp_rw [hterm]
  rw [Finset.sum_filter]
  have hite (sets : Fin q → Finset (Fin n)) :
      (if tupleSymmDiff sets = ∅ then
          (if (∀ j, (sets j).card = k) then (1 : ℝ) else 0)
        else 0) = if good sets then 1 else 0 := by
    by_cases hx : tupleSymmDiff sets = ∅ <;>
      by_cases hk : ∀ j, (sets j).card = k <;> simp [good, hx, hk]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  change (((Finset.univ.filter good).card : ℕ) : ℝ) = _
  have htype : LevelKParityTuple n k q =
      {sets : Fin q → Finset (Fin n) // good sets} := rfl
  rw [htype, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Any explicitly injected family of parity-zero level-`k` tuples gives a fourth-moment
lower bound.  Exercise 9.3 uses the family of six disjoint `k/3`-blocks. -/
theorem natCard_le_fourthMoment_levelKPolynomial_of_injective
    {W : Type*} [Finite W] (n k : ℕ)
    (encode : W → LevelKParityTuple n k 4)
    (hencode : Function.Injective encode) :
    (Nat.card W : ℝ) ≤
      𝔼 x, levelKPolynomial (n := n) k x ^ 4 := by
  rw [expect_levelKPolynomial_pow_eq_natCard_parityTuple]
  exact_mod_cast Nat.card_le_card_of_injective encode hencode

/-- Exercise 9.3(a), finite combinatorial core: six disjoint `d`-blocks inject into
the fourth-moment parity tuples at level `3d`. -/
theorem sixBlockMultinomial_le_fourthMoment_levelKPolynomial
    (n d : ℕ) (hnd : 6 * d ≤ n) :
    (sixBlockMultinomial n d : ℝ) ≤
      𝔼 x, levelKPolynomial (n := n) (3 * d) x ^ 4 := by
  have h := natCard_le_fourthMoment_levelKPolynomial_of_injective
    (W := SixDisjointBlockChoice n d) n (3 * d)
    SixDisjointBlockChoice.toParityTuple
    SixDisjointBlockChoice.toParityTuple_injective
  rw [natCard_sixDisjointBlockChoice_eq_multinomial n d hnd] at h
  exact h

/-- Exercise 9.3(a) in the book's ratio-times-second-moment-squared form. -/
theorem exercise9_3_fourthMoment_lower_bound
    (n d : ℕ) (hnd : 6 * d ≤ n) :
    ((sixBlockMultinomial n d : ℝ) / (n.choose (3 * d) : ℝ) ^ 2) *
        (𝔼 x, levelKPolynomial (n := n) (3 * d) x ^ 2) ^ 2 ≤
      𝔼 x, levelKPolynomial (n := n) (3 * d) x ^ 4 := by
  rw [expect_levelKPolynomial_sq]
  have hchooseNat : 0 < n.choose (3 * d) :=
    Nat.choose_pos (by omega)
  have hchoose : (n.choose (3 * d) : ℝ) ≠ 0 := by
    exact_mod_cast hchooseNat.ne'
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hchoose)]
  exact sixBlockMultinomial_le_fourthMoment_levelKPolynomial n d hnd

/-- Exercise 9.3(a), specialized from the book's hypotheses `3 ∣ k` and `n ≥ 2k`. -/
theorem exercise9_3_fourthMoment_lower_bound_of_dvd
    (n k : ℕ) (_hkpos : 0 < k) (hk : 3 ∣ k) (hn : 2 * k ≤ n) :
    ((sixBlockMultinomial n (k / 3) : ℝ) / (n.choose k : ℝ) ^ 2) *
        (𝔼 x, levelKPolynomial (n := n) k x ^ 2) ^ 2 ≤
      𝔼 x, levelKPolynomial (n := n) k x ^ 4 := by
  have hkEq : 3 * (k / 3) = k := Nat.mul_div_cancel' hk
  have hnd : 6 * (k / 3) ≤ n := by
    calc
      6 * (k / 3) = 2 * k := by omega
      _ ≤ n := hn
  simpa [hkEq] using exercise9_3_fourthMoment_lower_bound n (k / 3) hnd

end FABL
