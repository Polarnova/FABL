/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter09.HypercontractiveAnticoncentration
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Necessary conditions for hypercontractivity

Book items: Exercise 9.10 and the missing mean-zero reduction in Exercise 9.12.

The second assertion of Exercise 9.10 is false for the identically zero random variable.  This
module proves the corrected nonzero statement, records the zero-variable counterexample, and
derives the Exercise 9.12 translation anticoncentration theorem directly from its stated
hypercontractivity hypothesis.
-/

open Finset Set Filter
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace FABL

/-- The real `r`-moment of the affine perturbation `1 + c t X`. -/
noncomputable def affineMoment {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  𝔼 x, (1 + c * t * X x) ^ r

/-- The pointwise first-derivative expression for `affineMoment`. -/
noncomputable def affineMomentDeriv {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  𝔼 x, r * c * X x * (1 + c * t * X x) ^ (r - 1)

/-- The pointwise second-derivative expression for `affineMoment`. -/
noncomputable def affineMomentDeriv2 {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  𝔼 x, r * (r - 1) * c ^ 2 * X x ^ 2 *
    (1 + c * t * X x) ^ (r - 2)

/-- Every affine perturbation `1 + c t X` is pointwise positive for all sufficiently small `t`
on a finite probability space. -/
theorem eventually_affine_positive {Ω : Type*} [Finite Ω]
    (c : ℝ) (X : Ω → ℝ) :
    ∀ᶠ t in 𝓝 0, ∀ x, 0 < 1 + c * t * X x := by
  letI := Fintype.ofFinite Ω
  have h : ∀ᶠ t in 𝓝 0, ∀ x ∈ (Set.univ : Set Ω),
      0 < 1 + c * t * X x :=
    (Set.finite_univ.eventually_all).2 fun x _ ↦ by
      have hc : ContinuousAt (fun t : ℝ ↦ 1 + c * t * X x) 0 := by
        fun_prop
      have ht : Tendsto (fun t : ℝ ↦ 1 + c * t * X x) (𝓝 0) (𝓝 1) := by
        simpa using hc.tendsto
      exact ht.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [h] with t ht
  exact fun x ↦ ht x (Set.mem_univ x)

/-- The derivative of a finite affine real moment at a point where every affine factor is
positive. -/
theorem affineMoment_hasDerivAt {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ)
    (hpos : ∀ x, 0 < 1 + c * t * X x) :
    HasDerivAt (affineMoment r c X) (affineMomentDeriv r c X t) t := by
  unfold affineMoment affineMomentDeriv
  simp only [Fintype.expect_eq_sum_div_card]
  apply (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const (Fintype.card Ω : ℝ)
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + c * s * X x) (c * X x) t := by
    have hmul := ((hasDerivAt_id t).const_mul c).mul_const (X x)
    have hadd := (hasDerivAt_const t (1 : ℝ)).add hmul
    have hfunc : HasDerivAt (fun s : ℝ ↦ 1 + c * s * X x)
        (0 + c * 1 * X x) t :=
      hadd.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ rfl
    exact hfunc.congr_deriv (by ring)
  have hpow := hbase.rpow_const (p := r) (Or.inl (hpos x).ne')
  exact hpow.congr_deriv (by ring)

/-- The derivative of `affineMomentDeriv` at a point where every affine factor is positive. -/
theorem affineMomentDeriv_hasDerivAt {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ)
    (hpos : ∀ x, 0 < 1 + c * t * X x) :
    HasDerivAt (affineMomentDeriv r c X) (affineMomentDeriv2 r c X t) t := by
  unfold affineMomentDeriv affineMomentDeriv2
  simp only [Fintype.expect_eq_sum_div_card]
  apply (HasDerivAt.fun_sum fun x _ ↦ ?_).div_const (Fintype.card Ω : ℝ)
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + c * s * X x) (c * X x) t := by
    have hmul := ((hasDerivAt_id t).const_mul c).mul_const (X x)
    have hadd := (hasDerivAt_const t (1 : ℝ)).add hmul
    have hfunc : HasDerivAt (fun s : ℝ ↦ 1 + c * s * X x)
        (0 + c * 1 * X x) t :=
      hadd.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun _ ↦ rfl
    exact hfunc.congr_deriv (by ring)
  have hpow := hbase.rpow_const (p := r - 1) (Or.inl (hpos x).ne')
  have hmul := hpow.const_mul (r * c * X x)
  exact hmul.congr_deriv (by rw [sub_sub, one_add_one_eq_two]; ring)

/-- An affine moment equals one at perturbation parameter zero. -/
@[simp] theorem affineMoment_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (r c : ℝ) (X : Ω → ℝ) : affineMoment r c X 0 = 1 := by
  simp [affineMoment]

/-- The first affine-moment derivative at zero is `r c 𝔼[X]`. -/
@[simp] theorem affineMomentDeriv_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (r c : ℝ) (X : Ω → ℝ) :
    affineMomentDeriv r c X 0 = r * c * (𝔼 x, X x) := by
  unfold affineMomentDeriv
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp only [mul_zero, zero_mul, add_zero, Real.one_rpow, mul_one]
  rw [← Finset.mul_sum]
  ring

/-- The second affine-moment derivative at zero is `r (r - 1) c² 𝔼[X²]`. -/
@[simp] theorem affineMomentDeriv2_zero {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (r c : ℝ) (X : Ω → ℝ) :
    affineMomentDeriv2 r c X 0 =
      r * (r - 1) * c ^ 2 * (𝔼 x, X x ^ 2) := by
  unfold affineMomentDeriv2
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp only [mul_zero, zero_mul, add_zero, Real.one_rpow, mul_one]
  change (∑ x, (r * (r - 1) * c ^ 2) * X x ^ 2) /
      Fintype.card Ω =
    (r * (r - 1) * c ^ 2) * ((∑ x, X x ^ 2) / Fintype.card Ω)
  rw [← Finset.mul_sum]
  ring

/-- The cross-powered moment gap whose nonnegativity is equivalent locally to the defining
hypercontractive norm comparison. -/
noncomputable def hypercontractiveMomentGap
    {Ω : Type*} [Fintype Ω]
    (p q rho : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  affineMoment p 1 X t ^ q - affineMoment q rho X t ^ p

/-- The first-derivative expression for `hypercontractiveMomentGap`. -/
noncomputable def hypercontractiveMomentGapDeriv
    {Ω : Type*} [Fintype Ω]
    (p q rho : ℝ) (X : Ω → ℝ) (t : ℝ) : ℝ :=
  q * affineMomentDeriv p 1 X t * affineMoment p 1 X t ^ (q - 1) -
    p * affineMomentDeriv q rho X t * affineMoment q rho X t ^ (p - 1)

/-- A finite expectation of pointwise positive real powers is positive. -/
theorem affineMoment_pos {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ)
    (hpos : ∀ x, 0 < 1 + c * t * X x) :
    0 < affineMoment r c X t := by
  unfold affineMoment
  apply Finset.expect_pos
  · intro x _
    exact Real.rpow_pos_of_pos (hpos x) r
  · exact Finset.univ_nonempty

/-- The derivative formula for the cross-powered hypercontractive moment gap. -/
theorem hypercontractiveMomentGap_hasDerivAt
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q rho : ℝ) (X : Ω → ℝ) (t : ℝ)
    (hp : ∀ x, 0 < 1 + t * X x)
    (hq : ∀ x, 0 < 1 + rho * t * X x) :
    HasDerivAt (hypercontractiveMomentGap p q rho X)
      (hypercontractiveMomentGapDeriv p q rho X t) t := by
  have hMp := affineMoment_hasDerivAt p 1 X t (by simpa using hp)
  have hMq := affineMoment_hasDerivAt q rho X t hq
  have hpMoment := affineMoment_pos p 1 X t (by simpa using hp)
  have hqMoment := affineMoment_pos q rho X t hq
  have hleft := hMp.rpow_const (p := q) (Or.inl hpMoment.ne')
  have hright := hMq.rpow_const (p := p) (Or.inl hqMoment.ne')
  unfold hypercontractiveMomentGap hypercontractiveMomentGapDeriv
  exact (hleft.sub hright).congr_deriv (by ring)

/-- At zero and under the mean-zero condition, the derivative of the gap derivative is
`p q ((p - 1) - (q - 1) rho²) 𝔼[X²]`. -/
theorem hypercontractiveMomentGapDeriv_hasDerivAt_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q rho : ℝ) (X : Ω → ℝ) (hmean : (𝔼 x, X x) = 0) :
    HasDerivAt (hypercontractiveMomentGapDeriv p q rho X)
      (p * q * ((p - 1) - (q - 1) * rho ^ 2) * (𝔼 x, X x ^ 2)) 0 := by
  have hp0 : ∀ x, 0 < 1 + (0 : ℝ) * X x := by simp
  have hq0 : ∀ x, 0 < 1 + rho * (0 : ℝ) * X x := by simp
  have hMp := affineMoment_hasDerivAt p 1 X 0 (by simp)
  have hMq := affineMoment_hasDerivAt q rho X 0 hq0
  have hDp := affineMomentDeriv_hasDerivAt p 1 X 0 (by simp)
  have hDq := affineMomentDeriv_hasDerivAt q rho X 0 hq0
  have hpowP := hMp.rpow_const (p := q - 1) (Or.inl (by simp : affineMoment p 1 X 0 ≠ 0))
  have hpowQ := hMq.rpow_const (p := p - 1)
    (Or.inl (by simp : affineMoment q rho X 0 ≠ 0))
  have hleft := ((hDp.const_mul q).mul hpowP)
  have hright := ((hDq.const_mul p).mul hpowQ)
  unfold hypercontractiveMomentGapDeriv
  have h := hleft.sub hright
  simp only [affineMoment_zero, affineMomentDeriv_zero,
    affineMomentDeriv2_zero, hmean, mul_zero, Real.one_rpow,
    zero_mul, add_zero] at h
  exact h.congr_deriv (by ring)

/-- The cross-powered moment gap vanishes at zero. -/
@[simp] theorem hypercontractiveMomentGap_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q rho : ℝ) (X : Ω → ℝ) :
    hypercontractiveMomentGap p q rho X 0 = 0 := by
  simp [hypercontractiveMomentGap]

/-- The first derivative of the moment gap at zero is `p q (1 - rho) 𝔼[X]`. -/
theorem hypercontractiveMomentGap_hasDerivAt_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q rho : ℝ) (X : Ω → ℝ) :
    HasDerivAt (hypercontractiveMomentGap p q rho X)
      (p * q * (1 - rho) * (𝔼 x, X x)) 0 := by
  have h := hypercontractiveMomentGap_hasDerivAt p q rho X 0
    (by simp) (by simp)
  unfold hypercontractiveMomentGapDeriv at h
  rw [affineMomentDeriv_zero, affineMoment_zero,
    affineMomentDeriv_zero, affineMoment_zero] at h
  simp only [Real.one_rpow] at h
  exact h.congr_deriv (by ring)

/-- When the affine perturbation is positive, its raw moment agrees with the corresponding
absolute moment. -/
theorem affineMoment_eq_absMoment
    {Ω : Type*} [Fintype Ω]
    (r c : ℝ) (X : Ω → ℝ) (t : ℝ)
    (hpos : ∀ x, 0 < 1 + c * t * X x) :
    affineMoment r c X t = 𝔼 x, |1 + c * t * X x| ^ r := by
  unfold affineMoment
  apply Finset.expect_congr rfl
  intro x _
  rw [abs_of_pos (hpos x)]

/-- Hypercontractivity makes the cross-powered moment gap nonnegative wherever both affine
perturbations are pointwise positive. -/
theorem hypercontractiveMomentGap_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : NNReal) (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q)
    (rho t : ℝ) (X : Ω → ℝ)
    (hX : IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho X)
    (hposP : ∀ x, 0 < 1 + t * X x)
    (hposQ : ∀ x, 0 < 1 + rho * t * X x) :
    0 ≤ hypercontractiveMomentGap (p : ℝ) (q : ℝ) rho X t := by
  have hnorm := hX 1 t
  rw [uniformLpNormENNReal_coe, uniformLpNormENNReal_coe] at hnorm
  have hpow := Real.rpow_le_rpow
    (uniformLpNorm_nonneg (q : ℝ) _) hnorm
    (mul_nonneg hq.le hp.le)
  have hleft :
      uniformLpNorm (q : ℝ) (fun x ↦ 1 + rho * t * X x) ^
          ((q : ℝ) * (p : ℝ)) =
        affineMoment (q : ℝ) rho X t ^ (p : ℝ) := by
    rw [Real.rpow_mul (uniformLpNorm_nonneg (q : ℝ) _),
      uniformLpNorm_rpow (q : ℝ) hq]
    rw [← affineMoment_eq_absMoment (q : ℝ) rho X t hposQ]
  have hright :
      uniformLpNorm (p : ℝ) (fun x ↦ 1 + t * X x) ^
          ((q : ℝ) * (p : ℝ)) =
        affineMoment (p : ℝ) 1 X t ^ (q : ℝ) := by
    rw [mul_comm (q : ℝ) (p : ℝ),
      Real.rpow_mul (uniformLpNorm_nonneg (p : ℝ) _),
      uniformLpNorm_rpow (p : ℝ) hp]
    have hm : affineMoment (p : ℝ) 1 X t =
        𝔼 x, |1 + t * X x| ^ (p : ℝ) := by
      simpa using affineMoment_eq_absMoment (p : ℝ) 1 X t
        (by simpa using hposP)
    rw [← hm]
  rw [hleft, hright] at hpow
  unfold hypercontractiveMomentGap
  linarith

/-- A twice differentiable real function has nonnegative second derivative at a local minimum. -/
theorem secondDeriv_nonneg_of_isLocalMin
    {f : ℝ → ℝ} {a d d2 : ℝ}
    (hmin : IsLocalMin f a) (hd : HasDerivAt f d a)
    (hd2 : HasDerivAt (deriv f) d2 a) :
    0 ≤ d2 := by
  have hd0 : d = 0 := hmin.hasDerivAt_eq_zero hd
  by_contra hneg
  have hd2neg : deriv (deriv f) a < 0 := by
    rw [hd2.deriv]
    exact lt_of_not_ge hneg
  have hderiv0 : deriv f a = 0 := by rw [hd.deriv, hd0]
  have hmax : IsLocalMax f a :=
    isLocalMax_of_deriv_deriv_neg hd2neg hderiv0 hd.continuousAt
  have heq : f =ᶠ[𝓝 a] fun _ ↦ f a := by
    filter_upwards [hmin, hmax] with x hle hge
    exact le_antisymm hge hle
  have hderivEq : deriv f =ᶠ[𝓝 a] fun _ ↦ 0 := by
    simpa using heq.deriv
  have hzero : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) d2 a :=
    hd2.congr_of_eventuallyEq hderivEq.symm
  have : deriv (fun _ : ℝ ↦ (0 : ℝ)) a = d2 := hzero.deriv
  simp at this
  linarith

/-- Exercise 9.10(a), finite-uniform form: positive-exponent hypercontractivity with `rho < 1`
forces the random variable to have mean zero. -/
theorem IsHypercontractiveRandomVariable.mean_eq_zero
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : NNReal) (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q)
    {rho : ℝ} (hrho : rho < 1) (X : Ω → ℝ)
    (hX : IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho X) :
    (𝔼 x, X x) = 0 := by
  let G := hypercontractiveMomentGap (p : ℝ) (q : ℝ) rho X
  have hposP := eventually_affine_positive 1 X
  have hposQ := eventually_affine_positive rho X
  have hnonneg : ∀ᶠ t in 𝓝 0, 0 ≤ G t := by
    filter_upwards [hposP, hposQ] with t htP htQ
    exact hypercontractiveMomentGap_nonneg p q hp hq rho t X hX
      (by simpa using htP) htQ
  have hmin : IsLocalMin G 0 := by
    filter_upwards [hnonneg] with t ht
    simpa [G] using ht
  have hderiv : HasDerivAt G
      ((p : ℝ) * (q : ℝ) * (1 - rho) * (𝔼 x, X x)) 0 :=
    hypercontractiveMomentGap_hasDerivAt_zero (p : ℝ) (q : ℝ) rho X
  have hzero := hmin.hasDerivAt_eq_zero hderiv
  have hcoef : 0 < (p : ℝ) * (q : ℝ) * (1 - rho) := by positivity
  exact (mul_eq_zero.mp hzero).resolve_left hcoef.ne'

/-- Exercise 9.10(b), corrected finite-uniform squared form for a nonzero random variable. -/
theorem IsHypercontractiveRandomVariable.rho_sq_bound
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : NNReal) (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q)
    {rho : ℝ} (hrho : rho < 1) (X : Ω → ℝ)
    (hX : IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho X)
    (hX2 : 0 < (𝔼 x, X x ^ 2)) :
    ((q : ℝ) - 1) * rho ^ 2 ≤ (p : ℝ) - 1 := by
  have hmean := hX.mean_eq_zero p q hp hq hrho X
  let G := hypercontractiveMomentGap (p : ℝ) (q : ℝ) rho X
  let G' := hypercontractiveMomentGapDeriv (p : ℝ) (q : ℝ) rho X
  have hposP := eventually_affine_positive 1 X
  have hposQ := eventually_affine_positive rho X
  have hnonneg : ∀ᶠ t in 𝓝 0, 0 ≤ G t := by
    filter_upwards [hposP, hposQ] with t htP htQ
    exact hypercontractiveMomentGap_nonneg p q hp hq rho t X hX
      (by simpa using htP) htQ
  have hmin : IsLocalMin G 0 := by
    filter_upwards [hnonneg] with t ht
    simpa [G] using ht
  have hderiv : HasDerivAt G
      ((p : ℝ) * (q : ℝ) * (1 - rho) * (𝔼 x, X x)) 0 :=
    hypercontractiveMomentGap_hasDerivAt_zero (p : ℝ) (q : ℝ) rho X
  have hderivEq : deriv G =ᶠ[𝓝 0] G' := by
    filter_upwards [hposP, hposQ] with t htP htQ
    exact (hypercontractiveMomentGap_hasDerivAt
      (p : ℝ) (q : ℝ) rho X t (by simpa using htP) htQ).deriv
  have hsecondRaw : HasDerivAt G'
      ((p : ℝ) * (q : ℝ) *
        (((p : ℝ) - 1) - ((q : ℝ) - 1) * rho ^ 2) *
          (𝔼 x, X x ^ 2)) 0 :=
    hypercontractiveMomentGapDeriv_hasDerivAt_zero
      (p : ℝ) (q : ℝ) rho X hmean
  have hsecond : HasDerivAt (deriv G)
      ((p : ℝ) * (q : ℝ) *
        (((p : ℝ) - 1) - ((q : ℝ) - 1) * rho ^ 2) *
          (𝔼 x, X x ^ 2)) 0 :=
    hsecondRaw.congr_of_eventuallyEq hderivEq
  have hnonnegSecond := secondDeriv_nonneg_of_isLocalMin hmin hderiv hsecond
  have hpq : 0 < (p : ℝ) * (q : ℝ) := mul_pos hp hq
  have hfactor : 0 < ((p : ℝ) * (q : ℝ)) * (𝔼 x, X x ^ 2) :=
    mul_pos hpq hX2
  have hrearr : 0 ≤
      (((p : ℝ) - 1) - ((q : ℝ) - 1) * rho ^ 2) *
        (((p : ℝ) * (q : ℝ)) * (𝔼 x, X x ^ 2)) := by
    convert hnonnegSecond using 1
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hrearr hfactor)

/-- Exercise 9.10(b), corrected finite-uniform ratio form for a nonzero random variable. -/
theorem IsHypercontractiveRandomVariable.rho_le_sqrt_ratio
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (p q : NNReal) (hp1 : (1 : ℝ) ≤ p) (hq1 : (1 : ℝ) < q)
    {rho : ℝ} (hrho1 : rho < 1) (X : Ω → ℝ)
    (hX : IsHypercontractiveRandomVariable (p : ℝ≥0∞) (q : ℝ≥0∞) rho X)
    (hX2 : 0 < (𝔼 x, X x ^ 2)) :
    rho ≤ Real.sqrt (((p : ℝ) - 1) / ((q : ℝ) - 1)) := by
  have hp : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  have hq : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hsquare := hX.rho_sq_bound p q hp hq hrho1 X hX2
  have hqsub : 0 < (q : ℝ) - 1 := sub_pos.mpr hq1
  have hratio0 : 0 ≤ ((p : ℝ) - 1) / ((q : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hp1) hqsub.le
  have hrhosq : rho ^ 2 ≤ ((p : ℝ) - 1) / ((q : ℝ) - 1) := by
    exact (le_div_iff₀ hqsub).2 (by simpa [mul_comm] using hsquare)
  nlinarith [Real.sq_sqrt hratio0, Real.sqrt_nonneg
    (((p : ℝ) - 1) / ((q : ℝ) - 1))]

/-- The zero random variable is `(1,2,1/2)`-hypercontractive, showing that Exercise 9.10(b)
requires a nonzero hypothesis. -/
theorem zeroVariable_one_two_half_hypercontractive :
    IsHypercontractiveRandomVariable (1 : ℝ≥0∞) (2 : ℝ≥0∞) (1 / 2 : ℝ)
      (fun _ : Unit ↦ (0 : ℝ)) := by
  intro a b
  simp only [mul_zero, add_zero]
  have hconst (r : NNReal) (hr : (0 : ℝ) < r) :
      uniformLpNormENNReal (r : ℝ≥0∞) (fun _ : Unit ↦ a) = |a| := by
    rw [uniformLpNormENNReal_coe]
    calc
      uniformLpNorm (r : ℝ) (fun _ : Unit ↦ a) =
          uniformLpNorm (r : ℝ) (fun x : Unit ↦ a * (1 : ℝ)) := by
        congr 1
        funext x
        rw [mul_one]
      _ = |a| * uniformLpNorm (r : ℝ) (fun _ : Unit ↦ (1 : ℝ)) :=
        uniformLpNorm_const_mul (r : ℝ) a _ hr
      _ = |a| := by simp [uniformLpNorm]
  have h2 := hconst (2 : NNReal) (by norm_num)
  have h1 := hconst (1 : NNReal) (by norm_num)
  exact (h2.trans h1.symm).le

/-- The zero-variable example violates the printed bound in Exercise 9.10(b). -/
theorem exercise9_10_nonzero_hypothesis_necessary :
    ¬ ((1 / 2 : ℝ) ≤ Real.sqrt (((1 : ℝ) - 1) / ((2 : ℝ) - 1))) := by
  norm_num

/-- Positivity of the uniform `L²` norm is equivalent to positivity of the second moment in the
direction needed by Exercise 9.12. -/
theorem expect_sq_pos_of_uniformLpNorm_two_pos
    {Ω : Type*} [Fintype Ω]
    (X : Ω → ℝ) (hX : 0 < uniformLpNorm 2 X) :
    0 < (𝔼 x, X x ^ 2) := by
  rw [← uniformLpNorm_two_sq_eq_expect_sq]
  positivity

/-- Exercise 9.12's sharp intermediate bound, with mean zero derived from the stated
hypercontractivity hypothesis. -/
theorem translated_anticoncentration_exact_of_hypercontractive
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hL : 0 < uniformLpNorm 2 X)
    (rho : ℝ) (hrho : 0 < rho) (hrhoLT : rho < 1)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ((rho ^ 2 * (1 - t ^ 2) +
          rho ^ 2 * (theta / uniformLpNorm 2 X) ^ 2) /
        (1 + rho ^ 2 * (theta / uniformLpNorm 2 X) ^ 2)) ^ 2 ≤
      uniformProbability
        (fun x ↦ t * uniformLpNorm 2 X < |X x - theta|) := by
  have hmean := hX.mean_eq_zero 2 4 (by norm_num) (by norm_num) hrhoLT X
  exact translated_anticoncentration_exact X hmean hL rho hrho hX theta t ht0 ht1

/-- Exercise 9.12's displayed translation-anticoncentration bound, with no additional mean-zero
hypothesis. -/
theorem translated_anticoncentration_of_hypercontractive
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hL : 0 < uniformLpNorm 2 X)
    (rho : ℝ) (hrho : 0 < rho) (hrhoLT : rho < 1)
    (hX : IsHypercontractiveRandomVariable (2 : ℝ≥0∞) (4 : ℝ≥0∞) rho X)
    (theta t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t ^ 2) ^ 2 * rho ^ 4 ≤
      uniformProbability
        (fun x ↦ t * uniformLpNorm 2 X < |X x - theta|) := by
  have hmean := hX.mean_eq_zero 2 4 (by norm_num) (by norm_num) hrhoLT X
  have hX2 := expect_sq_pos_of_uniformLpNorm_two_pos X hL
  have hrhoBound := hX.rho_le_sqrt_ratio 2 4 (by norm_num) (by norm_num)
    hrhoLT X hX2
  have hsqrt : Real.sqrt (((2 : ℝ) - 1) / ((4 : ℝ) - 1)) < 1 := by
    norm_num
    have hspos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsone : 1 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact (inv_lt_one₀ hspos).2 hsone
  have hrho1 : rho ≤ 1 := hrhoBound.trans (le_of_lt hsqrt)
  exact translated_anticoncentration X hmean hL rho hrho hrho1 hX theta t ht0 ht1

end FABL
