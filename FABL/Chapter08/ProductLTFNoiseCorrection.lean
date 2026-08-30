/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter08.ProductLTFNoise

/-!
# Corrected selector coupling for product-space LTF noise

Book item: Exercise 8.34.

The selector construction is correct after reparameterizing binary correlation `θ` as product
retention `ρ = (1 + θ) / 2`.  This module proves equality of the complete finite PMF laws, gives
the inverse parameterization, and transfers the explicit Peres bound without assuming the false
same-parameter assertion disproved in `ProductLTFNoise`.
-/

open Finset Function Set
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-! ## The corrected one-coordinate law -/

/-- Product retention corresponding to binary sign correlation `θ`. -/
noncomputable def selectorRetention (θ : ℝ) : ℝ := (1 + θ) / 2

theorem selectorRetention_mem_Icc
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    selectorRetention θ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold selectorRetention
  constructor <;> linarith [hθ.1, hθ.2]

/-- Inverse conversion from product retention to binary correlation. -/
def retentionCorrelation (ρ : ℝ) : ℝ := 2 * ρ - 1

theorem retentionCorrelation_mem_Icc
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    retentionCorrelation ρ ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold retentionCorrelation
  constructor <;> linarith [hρ.1, hρ.2]

@[simp] theorem selectorRetention_retentionCorrelation (ρ : ℝ) :
    selectorRetention (retentionCorrelation ρ) = ρ := by
  unfold selectorRetention retentionCorrelation
  ring

@[simp] theorem retentionCorrelation_selectorRetention (θ : ℝ) :
    retentionCorrelation (selectorRetention θ) = θ := by
  unfold selectorRetention retentionCorrelation
  ring

/-- Select one of two values according to a sign. -/
def selectProductValue {Ω : Type*} (plus minus : Ω) (selector : Sign) : Ω :=
  if selector = 1 then plus else minus

/-- Every real observable of two signs is determined by its constant, two singleton, and
interaction coefficients. -/
theorem signPair_fourier_expansion (H : Sign × Sign → ℝ) (z : Sign × Sign) :
    H z =
      (H (1, 1) + H (1, -1) + H (-1, 1) + H (-1, -1)) / 4 +
      ((H (1, 1) + H (1, -1) - H (-1, 1) - H (-1, -1)) / 4) *
        signValue z.1 +
      ((H (1, 1) - H (1, -1) + H (-1, 1) - H (-1, -1)) / 4) *
        signValue z.2 +
      ((H (1, 1) - H (1, -1) - H (-1, 1) + H (-1, -1)) / 4) *
        (signValue z.1 * signValue z.2) := by
  rcases z with ⟨first, second⟩
  rcases Int.units_eq_one_or first with hfirst | hfirst <;>
    rcases Int.units_eq_one_or second with hsecond | hsecond <;>
      simp [hfirst, hsecond, signValue] <;> ring

/-- Expectation of an arbitrary observable of a binary `θ`-correlated sign pair. -/
theorem pmfExpectation_correlatedSignPairPMF_eq_four_values
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (H : Sign × Sign → ℝ) :
    pmfExpectation (correlatedSignPairPMF θ hθ) H =
      ((1 + θ) * (H (1, 1) + H (-1, -1)) +
        (1 - θ) * (H (1, -1) + H (-1, 1))) / 4 := by
  let A := (H (1, 1) + H (1, -1) + H (-1, 1) + H (-1, -1)) / 4
  let B := (H (1, 1) + H (1, -1) - H (-1, 1) - H (-1, -1)) / 4
  let C := (H (1, 1) - H (1, -1) + H (-1, 1) - H (-1, -1)) / 4
  let D := (H (1, 1) - H (1, -1) - H (-1, 1) + H (-1, -1)) / 4
  have hfun : H = fun z ↦ A + B * signValue z.1 + C * signValue z.2 +
      D * (signValue z.1 * signValue z.2) := by
    funext z
    exact signPair_fourier_expansion H z
  rw [hfun]
  rw [show (fun z : Sign × Sign ↦ A + B * signValue z.1 + C * signValue z.2 +
      D * (signValue z.1 * signValue z.2)) =
      (fun _ ↦ A) + (fun z ↦ B * signValue z.1) +
        (fun z ↦ C * signValue z.2) +
          (fun z ↦ D * (signValue z.1 * signValue z.2)) by rfl,
    pmfExpectation_add_fun, pmfExpectation_add_fun, pmfExpectation_add_fun,
    pmfExpectation_const, pmfExpectation_const_mul,
    pmfExpectation_const_mul, pmfExpectation_const_mul,
    correlatedSignPairPMF_expect_signValue_fst,
    correlatedSignPairPMF_expect_signValue_snd,
    correlatedSignPairPMF_expect_signValue_mul]
  dsimp [A, B, C, D]
  simp [signValue]
  ring

/-- One-coordinate selector-pair experiment: draw two independent `π` samples and use a
`θ`-correlated pair of signs to select from them. -/
noncomputable def selectorCoordinatePairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : PMF (Ω × Ω) :=
  π.bind fun plus ↦ π.bind fun minus ↦
    (correlatedSignPairPMF θ hθ).map fun selectors ↦
      (selectProductValue plus minus selectors.1,
        selectProductValue plus minus selectors.2)

/-- One-coordinate joint law of a stationary `π` sample and its Definition 8.26 noisy copy. -/
noncomputable def productRetentionCoordinatePairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : PMF (Ω × Ω) :=
  π.bind fun x ↦ (productCoordinateNoisePMF π ρ hρ x).map fun y ↦ (x, y)

theorem pmfExpectation_two_linear
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (a b : ℝ) (f g : Ω → ℝ) :
    pmfExpectation π (fun x ↦ a * f x + b * g x) =
      a * pmfExpectation π f + b * pmfExpectation π g := by
  rw [show (fun x ↦ a * f x + b * g x) =
      (fun x ↦ a * f x) + (fun x ↦ b * g x) by rfl,
    pmfExpectation_add_fun, pmfExpectation_const_mul,
    pmfExpectation_const_mul]

theorem pmfExpectation_four_linear
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (a b c d : ℝ) (f g h k : Ω → ℝ) :
    pmfExpectation π (fun x ↦ a * f x + b * g x + c * h x + d * k x) =
      a * pmfExpectation π f + b * pmfExpectation π g +
        c * pmfExpectation π h + d * pmfExpectation π k := by
  rw [show (fun x ↦ a * f x + b * g x + c * h x + d * k x) =
      ((fun x ↦ a * f x) + (fun x ↦ b * g x)) +
        ((fun x ↦ c * h x) + (fun x ↦ d * k x)) by
      funext x
      simp only [Pi.add_apply]
      ring,
    pmfExpectation_add_fun, pmfExpectation_add_fun, pmfExpectation_add_fun,
    pmfExpectation_const_mul, pmfExpectation_const_mul,
    pmfExpectation_const_mul, pmfExpectation_const_mul]
  ring

theorem pmfExpectation_swap
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (H : Ω → Ω → ℝ) :
    pmfExpectation π (fun x ↦ pmfExpectation π fun y ↦ H x y) =
      pmfExpectation π (fun y ↦ pmfExpectation π fun x ↦ H x y) := by
  unfold pmfExpectation
  simp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Corrected Exercise 8.34(a), one-coordinate expectation form. -/
theorem pmfExpectation_selectorCoordinatePairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (H : Ω × Ω → ℝ) :
    pmfExpectation (selectorCoordinatePairPMF π θ hθ) H =
      pmfExpectation
        (productRetentionCoordinatePairPMF π (selectorRetention θ)
          (selectorRetention_mem_Icc hθ)) H := by
  rw [selectorCoordinatePairPMF, productRetentionCoordinatePairPMF,
    pmfExpectation_bind, pmfExpectation_bind]
  simp_rw [pmfExpectation_bind, pmfExpectation_map]
  simp_rw [pmfExpectation_correlatedSignPairPMF_eq_four_values]
  simp only [Function.comp_apply, selectProductValue,
    if_neg (by norm_num : (-1 : Sign) ≠ 1), if_true]
  simp_rw [pmfExpectation_productCoordinateNoisePMF]
  simp only [Function.comp_apply]
  unfold selectorRetention
  let diagonal := pmfExpectation π fun value ↦ H (value, value)
  let mixed := pmfExpectation π fun plus ↦ pmfExpectation π fun minus ↦ H (plus, minus)
  have hleft :
      pmfExpectation π (fun plus ↦ pmfExpectation π fun minus ↦
        ((1 + θ) * (H (plus, plus) + H (minus, minus)) +
          (1 - θ) * (H (plus, minus) + H (minus, plus))) / 4) =
        (1 + θ) / 2 * diagonal + (1 - θ) / 2 * mixed := by
    rw [show (fun plus ↦ pmfExpectation π fun minus ↦
        ((1 + θ) * (H (plus, plus) + H (minus, minus)) +
          (1 - θ) * (H (plus, minus) + H (minus, plus))) / 4) =
        fun plus ↦
          (1 + θ) / 4 * H (plus, plus) +
          (1 + θ) / 4 * diagonal +
          (1 - θ) / 4 * pmfExpectation π (fun minus ↦ H (plus, minus)) +
          (1 - θ) / 4 * pmfExpectation π (fun minus ↦ H (minus, plus)) by
      funext plus
      rw [show (fun minus ↦
          ((1 + θ) * (H (plus, plus) + H (minus, minus)) +
            (1 - θ) * (H (plus, minus) + H (minus, plus))) / 4) =
          fun minus ↦
            (1 + θ) / 4 * H (plus, plus) +
            (1 + θ) / 4 * H (minus, minus) +
            (1 - θ) / 4 * H (plus, minus) +
            (1 - θ) / 4 * H (minus, plus) by funext minus; ring,
        pmfExpectation_four_linear, pmfExpectation_const]
      ]
    rw [pmfExpectation_four_linear, pmfExpectation_const]
    have hswap : pmfExpectation π
        (fun plus ↦ pmfExpectation π fun minus ↦ H (minus, plus)) = mixed := by
      simpa [mixed] using pmfExpectation_swap π (fun x y ↦ H (y, x))
    rw [hswap]
    dsimp [diagonal, mixed]
    ring
  rw [hleft]
  rw [show (fun x ↦ (1 + θ) / 2 * H (x, x) +
      (1 - (1 + θ) / 2) * pmfExpectation π (H ∘ fun y ↦ (x, y))) =
      fun x ↦ (1 + θ) / 2 * H (x, x) +
        (1 - (1 + θ) / 2) * pmfExpectation π (fun y ↦ H (x, y)) by
    funext x
    rfl]
  rw [show (fun x ↦ (1 + θ) / 2 * H (x, x) +
      (1 - (1 + θ) / 2) * pmfExpectation π (fun y ↦ H (x, y))) =
      fun x ↦ (1 + θ) / 2 * H (x, x) +
        (1 - θ) / 2 * pmfExpectation π (fun y ↦ H (x, y)) by
    funext x
    ring,
    pmfExpectation_two_linear]

theorem selectorCoordinatePairPMF_eq_productRetention
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    selectorCoordinatePairPMF π θ hθ =
      productRetentionCoordinatePairPMF π (selectorRetention θ)
        (selectorRetention_mem_Icc hθ) := by
  classical
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff'
    ((selectorCoordinatePairPMF π θ hθ).apply_ne_top z)
    ((productRetentionCoordinatePairPMF π (selectorRetention θ)
      (selectorRetention_mem_Icc hθ)).apply_ne_top z)).mp
  have h := pmfExpectation_selectorCoordinatePairPMF π θ hθ
    (fun w ↦ if w = z then 1 else 0)
  simpa [pmfExpectation] using h

/-! ## The complete `n`-coordinate PMF law -/

/-- Coordinatewise pairing equivalence for an arbitrary finite alphabet. -/
def productPairCoordinatesEquiv (Ω : Type*) (n : ℕ) :
    ((Fin n → Ω) × (Fin n → Ω)) ≃ (Fin n → Ω × Ω) where
  toFun xy i := (xy.1 i, xy.2 i)
  invFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv xy := by ext i <;> rfl
  right_inv z := by ext i <;> rfl

/-- Complete selector-pair law: every coordinate independently draws its two `π` samples and
its `θ`-correlated selector pair, then the selected coordinate pairs are reassembled as two
strings. -/
noncomputable def productSelectorPairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    PMF ((Fin n → Ω) × (Fin n → Ω)) :=
  (productProbabilityPMF (selectorCoordinatePairPMF π θ hθ) n).map
    (productPairCoordinatesEquiv Ω n).symm

/-- Complete Definition 8.26 stationary pair law. -/
noncomputable def productRetentionPairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    PMF ((Fin n → Ω) × (Fin n → Ω)) :=
  (productProbabilityPMF π n).bind fun x ↦
    (productNoiseKernel π ρ hρ x).map fun y ↦ (x, y)

theorem productRetentionCoordinatePairPMF_apply
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (x y : Ω) :
    productRetentionCoordinatePairPMF π ρ hρ (x, y) =
      π x * productCoordinateNoisePMF π ρ hρ x y := by
  classical
  simp only [productRetentionCoordinatePairPMF, PMF.bind_apply,
    PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy
      exact (hy (Finset.mem_univ y)).elim
  · intro z _ hzx
    simp [Ne.symm hzx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

theorem productRetentionPairPMF_apply
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x y : Fin n → Ω) :
    productRetentionPairPMF π n ρ hρ (x, y) =
      productProbabilityPMF π n x * productNoiseKernel π ρ hρ x y := by
  classical
  simp only [productRetentionPairPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy
      exact (hy (Finset.mem_univ y)).elim
  · intro z _ hzx
    simp [Ne.symm hzx]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- The standard conditional-kernel pair law is the independent product of its one-coordinate
joint laws. -/
theorem productRetentionPairPMF_eq_coordinateProduct
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    productRetentionPairPMF π n ρ hρ =
      (productProbabilityPMF (productRetentionCoordinatePairPMF π ρ hρ) n).map
        (productPairCoordinatesEquiv Ω n).symm := by
  classical
  ext xy
  rw [PMF.map_apply,
    tsum_eq_single (productPairCoordinatesEquiv Ω n xy)]
  · rcases xy with ⟨x, y⟩
    rw [productRetentionPairPMF_apply, productProbabilityPMF_apply]
    rw [if_pos (by rw [Equiv.symm_apply_apply]), productProbabilityPMF_apply]
    change (∏ i, π (x i)) * productNoiseKernel π ρ hρ x y =
      ∏ i, productRetentionCoordinatePairPMF π ρ hρ (x i, y i)
    simp_rw [productRetentionCoordinatePairPMF_apply]
    rw [Finset.prod_mul_distrib]
    rfl
  · intro z hz
    have hne : xy ≠ (productPairCoordinatesEquiv Ω n).symm z := by
      intro h
      apply hz
      apply (productPairCoordinatesEquiv Ω n).symm.injective
      simpa using h.symm
    simp [hne]

/-- Corrected Exercise 8.34(a): equality of the complete selector and Definition 8.26 PMF
laws at `ρ = (1 + θ) / 2`. -/
theorem productSelectorPairPMF_eq_productRetention
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    productSelectorPairPMF π n θ hθ =
      productRetentionPairPMF π n (selectorRetention θ)
        (selectorRetention_mem_Icc hθ) := by
  rw [productSelectorPairPMF]
  have hcoordinate := selectorCoordinatePairPMF_eq_productRetention π θ hθ
  rw [hcoordinate]
  exact (productRetentionPairPMF_eq_coordinateProduct π n
    (selectorRetention θ) (selectorRetention_mem_Icc hθ)).symm

/-- Reverse parameterization: a product-retention parameter `ρ` is obtained from binary
correlation `θ = 2ρ - 1`. -/
theorem productSelectorPairPMF_retentionCorrelation
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    productSelectorPairPMF π n (retentionCorrelation ρ)
        (retentionCorrelation_mem_Icc hρ) =
      productRetentionPairPMF π n ρ hρ := by
  simpa only [selectorRetention_retentionCorrelation] using
    productSelectorPairPMF_eq_productRetention π n (retentionCorrelation ρ)
      (retentionCorrelation_mem_Icc hρ)

/-! ## Reassembling the literal two-sample selector experiment -/

/-- Independent products commute with independent coordinatewise bind. -/
theorem independentProductPMF_bind_coordinates
    {ι : Type*} [Fintype ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (p : ∀ i, PMF (A i)) (q : ∀ i, A i → PMF (B i)) :
    (independentProductPMF p).bind
        (fun x ↦ independentProductPMF fun i ↦ q i (x i)) =
      independentProductPMF fun i ↦ (p i).bind (q i) := by
  classical
  ext y
  rw [PMF.bind_apply]
  simp only [tsum_fintype, independentProductPMF_apply]
  simp_rw [PMF.bind_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

/-- Independent products commute with coordinatewise maps. -/
theorem independentProductPMF_map_coordinates
    {ι : Type*} [Fintype ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (p : ∀ i, PMF (A i)) (f : ∀ i, A i → B i) :
    (independentProductPMF p).map (fun x i ↦ f i (x i)) =
      independentProductPMF fun i ↦ (p i).map (f i) := by
  classical
  ext y
  rw [PMF.map_apply]
  simp only [tsum_fintype, independentProductPMF_apply]
  simp_rw [PMF.map_apply, tsum_fintype]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hglobal : y = fun i ↦ f i (x i)
  · rw [if_pos hglobal]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun hglobal i)]
  · rw [if_neg hglobal]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ f i (x i) := by
      by_contra h
      apply hglobal
      funext i
      exact Classical.byContradiction fun hi ↦ h ⟨i, hi⟩
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg hi]

theorem productProbabilityPMF_bind_coordinates
    {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF A) (q : A → PMF B) (n : ℕ) :
    (productProbabilityPMF p n).bind
        (fun x ↦ independentProductPMF fun i : Fin n ↦ q (x i)) =
      productProbabilityPMF (p.bind q) n := by
  exact independentProductPMF_bind_coordinates
    (fun _ : Fin n ↦ p) (fun _ value ↦ q value)

/-- Coordinate-pair law of the literal experiment which first draws the two complete product
samples and then draws the complete correlated selector pair. -/
noncomputable def literalProductSelectorCoordinatePMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : PMF (Fin n → Ω × Ω) :=
  (productProbabilityPMF π n).bind fun plus ↦
    (productProbabilityPMF π n).bind fun minus ↦
      (productProbabilityPMF (correlatedSignPairPMF θ hθ) n).map
        fun selectors i ↦
          (selectProductValue (plus i) (minus i) (selectors i).1,
            selectProductValue (plus i) (minus i) (selectors i).2)

/-- Conditional one-coordinate output law after the plus sample has been fixed. -/
noncomputable def selectorGivenPlusCoordinatePMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (plus : Ω) : PMF (Ω × Ω) :=
  π.bind fun minus ↦
    (correlatedSignPairPMF θ hθ).map fun selectors ↦
      (selectProductValue plus minus selectors.1,
        selectProductValue plus minus selectors.2)

theorem literalSelector_after_plus
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (plus : Fin n → Ω) :
    ((productProbabilityPMF π n).bind fun minus ↦
        (productProbabilityPMF (correlatedSignPairPMF θ hθ) n).map
          fun selectors i ↦
            (selectProductValue (plus i) (minus i) (selectors i).1,
              selectProductValue (plus i) (minus i) (selectors i).2)) =
      independentProductPMF fun i ↦
        selectorGivenPlusCoordinatePMF π θ hθ (plus i) := by
  rw [show (fun minus : Fin n → Ω ↦
      (productProbabilityPMF (correlatedSignPairPMF θ hθ) n).map
        (fun selectors i ↦
          (selectProductValue (plus i) (minus i) (selectors i).1,
            selectProductValue (plus i) (minus i) (selectors i).2))) =
      fun minus ↦ independentProductPMF fun i ↦
        (correlatedSignPairPMF θ hθ).map fun selectors ↦
          (selectProductValue (plus i) (minus i) selectors.1,
            selectProductValue (plus i) (minus i) selectors.2) by
    funext minus
    unfold productProbabilityPMF
    exact independentProductPMF_map_coordinates
      (fun _ : Fin n ↦ correlatedSignPairPMF θ hθ)
      (fun i selectors ↦
        (selectProductValue (plus i) (minus i) selectors.1,
          selectProductValue (plus i) (minus i) selectors.2))]
  let q : ∀ _ : Fin n, Ω → PMF (Ω × Ω) := fun i minus ↦
    (correlatedSignPairPMF θ hθ).map fun selectors ↦
      (selectProductValue (plus i) minus selectors.1,
        selectProductValue (plus i) minus selectors.2)
  calc
    ((independentProductPMF fun _ : Fin n ↦ π).bind fun minus ↦
        independentProductPMF fun i ↦
          (correlatedSignPairPMF θ hθ).map fun selectors ↦
            (selectProductValue (plus i) (minus i) selectors.1,
              selectProductValue (plus i) (minus i) selectors.2)) =
        independentProductPMF fun i ↦
          π.bind fun minus ↦
            (correlatedSignPairPMF θ hθ).map fun selectors ↦
              (selectProductValue (plus i) minus selectors.1,
                selectProductValue (plus i) minus selectors.2) :=
      by
        have hbind := independentProductPMF_bind_coordinates
          (fun _ : Fin n ↦ π) q
        simpa [q] using hbind
    _ = independentProductPMF fun i ↦
        selectorGivenPlusCoordinatePMF π θ hθ (plus i) := by rfl

/-- Fubini/tensorization: the literal two-complete-sample experiment is exactly the product of
the one-coordinate selector experiments. -/
theorem literalProductSelectorCoordinatePMF_eq_product
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    literalProductSelectorCoordinatePMF π n θ hθ =
      productProbabilityPMF (selectorCoordinatePairPMF π θ hθ) n := by
  unfold literalProductSelectorCoordinatePMF
  rw [show (fun plus : Fin n → Ω ↦
      (productProbabilityPMF π n).bind fun minus ↦
        (productProbabilityPMF (correlatedSignPairPMF θ hθ) n).map
          fun selectors i ↦
            (selectProductValue (plus i) (minus i) (selectors i).1,
              selectProductValue (plus i) (minus i) (selectors i).2)) =
      fun plus ↦ independentProductPMF fun i ↦
        selectorGivenPlusCoordinatePMF π θ hθ (plus i) by
    funext plus
    exact literalSelector_after_plus π n θ hθ plus]
  rw [productProbabilityPMF_bind_coordinates]
  rfl

/-- Literal two-sample selector law on a pair of strings. -/
noncomputable def literalProductSelectorPairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    PMF ((Fin n → Ω) × (Fin n → Ω)) :=
  (literalProductSelectorCoordinatePMF π n θ hθ).map
    (productPairCoordinatesEquiv Ω n).symm

theorem literalProductSelectorPairPMF_eq_productSelectorPairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    literalProductSelectorPairPMF π n θ hθ =
      productSelectorPairPMF π n θ hθ := by
  rw [literalProductSelectorPairPMF, productSelectorPairPMF,
    literalProductSelectorCoordinatePMF_eq_product]

/-- The corrected complete law in the literal notation of Exercise 8.34(a). -/
theorem literalProductSelectorPairPMF_eq_productRetention
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    literalProductSelectorPairPMF π n θ hθ =
      productRetentionPairPMF π n (selectorRetention θ)
        (selectorRetention_mem_Icc hθ) := by
  rw [literalProductSelectorPairPMF_eq_productSelectorPairPMF,
    productSelectorPairPMF_eq_productRetention]

/-! ## Transfer of Peres's theorem -/

/-- Expectation under the literal selector law, written in the conditioning order used by the
book: first the two complete product samples, then the ordinary correlated binary pair. -/
theorem pmfExpectation_literalProductSelectorPairPMF
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) (n : ℕ)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (H : ((Fin n → Ω) × (Fin n → Ω)) → ℝ) :
    pmfExpectation (literalProductSelectorPairPMF π n θ hθ) H =
      pmfExpectation (productProbabilityPMF π n) fun plus ↦
        pmfExpectation (productProbabilityPMF π n) fun minus ↦
          pmfExpectation (correlatedPairPMF θ hθ) fun selectors ↦
            H (selectProductInput plus minus selectors.1,
              selectProductInput plus minus selectors.2) := by
  unfold literalProductSelectorPairPMF literalProductSelectorCoordinatePMF
  rw [pmfExpectation_map, pmfExpectation_bind]
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext plus
  rw [pmfExpectation_bind]
  apply congrArg (pmfExpectation (productProbabilityPMF π n))
  funext minus
  rw [pmfExpectation_map]
  change pmfExpectation (productProbabilityPMF (correlatedSignPairPMF θ hθ) n)
      (fun selectors ↦ H
        (selectProductInput plus minus (fun i ↦ (selectors i).1),
          selectProductInput plus minus (fun i ↦ (selectors i).2))) = _
  rw [show productProbabilityPMF (correlatedSignPairPMF θ hθ) n =
      (correlatedPairPMF θ hθ).map (pairCoordinatesEquiv n) by
    exact (correlatedPairPMF_map_pairCoordinatesEquiv θ hθ n).symm,
    pmfExpectation_map]
  rfl

theorem one_sub_mem_Icc {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    1 - δ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> linarith [hδ.1, hδ.2]

/-- Product-space noise sensitivity at resampling rate `δ`, i.e. retention `1-δ`. -/
noncomputable def productResamplingNoiseSensitivity
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin n → Ω) → Sign) : ℝ :=
  pmfExpectation (productRetentionPairPMF π n (1 - δ) (one_sub_mem_Icc hδ))
    fun xy ↦ if f xy.1 ≠ f xy.2 then 1 else 0

/-- Reparameterized Exercise 8.34(c): for `0 < δ ≤ 1/2`, the ordinary binary Peres theorem
gives the same explicit constant for product-resampling noise. -/
theorem productResamplingNoiseSensitivity_le_peres
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : (Fin n → Ω) → Sign) (hf : IsProductLinearThreshold f)
    (δ : ℝ) (hδpos : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    productResamplingNoiseSensitivity π δ
        ⟨hδpos.le, hδhalf.trans (by norm_num)⟩ f ≤
      Real.sqrt (3 / 2 : ℝ) * Real.sqrt δ := by
  let hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hδpos.le, hδhalf.trans (by norm_num)⟩
  let θ : ℝ := 1 - 2 * δ
  have hθ : θ ∈ Set.Icc (-1 : ℝ) 1 :=
    one_sub_two_mul_mem_Icc δ hδ
  have hret : selectorRetention θ = 1 - δ := by
    unfold selectorRetention θ
    ring
  have hlaw := literalProductSelectorPairPMF_eq_productRetention π n θ hθ
  have hlaw' : literalProductSelectorPairPMF π n θ hθ =
      productRetentionPairPMF π n (1 - δ) (one_sub_mem_Icc hδ) := by
    simpa only [hret] using hlaw
  unfold productResamplingNoiseSensitivity
  change pmfExpectation
      (productRetentionPairPMF π n (1 - δ) (one_sub_mem_Icc hδ))
        (fun xy ↦ if f xy.1 ≠ f xy.2 then 1 else 0) ≤ _
  rw [← hlaw', pmfExpectation_literalProductSelectorPairPMF]
  calc
    pmfExpectation (productProbabilityPMF π n) (fun plus ↦
        pmfExpectation (productProbabilityPMF π n) (fun minus ↦
          pmfExpectation (correlatedPairPMF θ hθ) (fun selectors ↦
            if f (selectProductInput plus minus selectors.1) ≠
                f (selectProductInput plus minus selectors.2) then 1 else 0))) ≤
        pmfExpectation (productProbabilityPMF π n) (fun _ ↦
          pmfExpectation (productProbabilityPMF π n) (fun _ ↦
            Real.sqrt (3 / 2 : ℝ) * Real.sqrt δ)) := by
      apply pmfExpectation_mono
      intro plus
      apply pmfExpectation_mono
      intro minus
      let g : BooleanFunction n := fun x ↦ f (selectProductInput plus minus x)
      have hg : IsLinearThreshold g :=
        isLinearThreshold_selectProductInput f hf plus minus
      have hperes := peresNoiseSensitivityBound g hg
        ⟨δ, hδpos, hδhalf⟩
      simpa [noiseSensitivity, θ, g] using hperes
    _ = Real.sqrt (3 / 2 : ℝ) * Real.sqrt δ := by
      rw [pmfExpectation_const, pmfExpectation_const]

theorem productResamplingNoiseSensitivity_zero
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : (Fin n → Ω) → Sign) :
    productResamplingNoiseSensitivity π 0 (by norm_num) f = 0 := by
  let hret1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hθ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hlaw := literalProductSelectorPairPMF_eq_productRetention π n 1 hθ
  have hlaw' : literalProductSelectorPairPMF π n 1 hθ =
      productRetentionPairPMF π n 1 hret1 := by
    simpa [selectorRetention] using hlaw
  unfold productResamplingNoiseSensitivity
  simp only [sub_zero]
  change pmfExpectation (productRetentionPairPMF π n 1 hret1)
      (fun xy ↦ if f xy.1 ≠ f xy.2 then 1 else 0) = 0
  rw [← hlaw', pmfExpectation_literalProductSelectorPairPMF]
  rw [show (fun plus ↦ pmfExpectation (productProbabilityPMF π n) fun minus ↦
      pmfExpectation (correlatedPairPMF 1 hθ) fun selectors ↦
        if f (selectProductInput plus minus selectors.1) ≠
            f (selectProductInput plus minus selectors.2) then 1 else 0) =
      fun _ ↦ (0 : ℝ) by
    funext plus
    rw [show (fun minus ↦ pmfExpectation (correlatedPairPMF 1 hθ)
        (fun selectors ↦ if f (selectProductInput plus minus selectors.1) ≠
          f (selectProductInput plus minus selectors.2) then 1 else 0)) =
        fun _ ↦ (0 : ℝ) by
      funext minus
      let g : BooleanFunction n := fun x ↦ f (selectProductInput plus minus x)
      have hzero : noiseSensitivity 0 (by norm_num) g = 0 := by
        rw [noiseSensitivity_eq_sum_level]
        simp
      simpa [noiseSensitivity, g] using hzero,
      pmfExpectation_const],
    pmfExpectation_const]

/-- A disagreement indicator has expectation at most one under every finite PMF. -/
theorem pmfDisagreementProbability_le_one
    {A B : Type*} [Fintype A] (law : PMF A) (f g : A → B)
    [DecidableEq B] :
    pmfExpectation law (fun x ↦ if f x ≠ g x then 1 else 0) ≤ 1 := by
  calc
    pmfExpectation law (fun x ↦ if f x ≠ g x then 1 else 0) ≤
        pmfExpectation law (fun _ ↦ (1 : ℝ)) := by
      apply pmfExpectation_mono
      intro x
      split_ifs <;> norm_num
    _ = 1 := pmfExpectation_const law 1

/-- The corrected result on the full positive resampling interval.  Peres gives the sharper
`√(3/2)` constant through `δ=1/2`; the elementary probability bound extends the same
`O(√δ)` order to `1/2 < δ ≤ 1` with universal constant `√2`. -/
theorem productResamplingNoiseSensitivity_le_sqrt_two
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : (Fin n → Ω) → Sign) (hf : IsProductLinearThreshold f)
    (δ : ℝ) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) :
    productResamplingNoiseSensitivity π δ ⟨hδ.1.le, hδ.2⟩ f ≤
      Real.sqrt 2 * Real.sqrt δ := by
  by_cases hhalf : δ ≤ 1 / 2
  · have hperes := productResamplingNoiseSensitivity_le_peres
      π f hf δ hδ.1 hhalf
    have hsqrt : Real.sqrt (3 / 2 : ℝ) ≤ Real.sqrt 2 := by
      exact Real.sqrt_le_sqrt (by norm_num)
    exact hperes.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg δ))
  · have hprob : productResamplingNoiseSensitivity π δ
        ⟨hδ.1.le, hδ.2⟩ f ≤ 1 := by
      unfold productResamplingNoiseSensitivity
      exact pmfDisagreementProbability_le_one _
        (fun xy : (Fin n → Ω) × (Fin n → Ω) ↦ f xy.1)
        (fun xy : (Fin n → Ω) × (Fin n → Ω) ↦ f xy.2)
    have hone : (1 : ℝ) ≤ Real.sqrt 2 * Real.sqrt δ := by
      have htwoδ : (1 : ℝ) ≤ 2 * δ := by linarith
      calc
        (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt htwoδ
        _ = Real.sqrt 2 * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact hprob.trans hone

/-- Full closed-interval form, including the noiseless endpoint. -/
theorem productResamplingNoiseSensitivity_le_sqrt_two_full
    {Ω : Type*} [Fintype Ω] (π : PMF Ω) {n : ℕ}
    (f : (Fin n → Ω) → Sign) (hf : IsProductLinearThreshold f)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    productResamplingNoiseSensitivity π δ hδ f ≤
      Real.sqrt 2 * Real.sqrt δ := by
  by_cases hzero : δ = 0
  · subst δ
    rw [productResamplingNoiseSensitivity_zero]
    norm_num
  · exact productResamplingNoiseSensitivity_le_sqrt_two π f hf δ
      ⟨lt_of_le_of_ne hδ.1 (Ne.symm hzero), hδ.2⟩

end FABL
