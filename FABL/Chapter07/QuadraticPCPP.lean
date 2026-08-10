/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.AlgebraicPCPP

/-!
# Quadratic-character testing and PCPPs

Book items: Exercise 7.18(c)--(d).

The two alleged truth tables remain separate oracles.  Matrices cross to a Boolean cube only
through the explicit finite-coordinate equivalence below; the verifier itself queries the matrix
domain stated in the book.
-/

open Finset Set
open scoped BigOperators BooleanCube Matrix

set_option autoImplicit false

@[expose] public section

namespace FABL

variable {n : ℕ}

/-! ## Matrix coordinates and characters -/

/-- Flatten a square binary matrix in the canonical product order. -/
def flattenBinaryMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽₂) : F₂Cube (n * n) :=
  fun k ↦
    let ij := (finProdFinEquiv (m := n) (n := n)).symm k
    A ij.1 ij.2

/-- Restore a square binary matrix from canonical product coordinates. -/
def unflattenBinaryMatrix {n : ℕ}
    (x : F₂Cube (n * n)) : Matrix (Fin n) (Fin n) 𝔽₂ :=
  fun i j ↦ x (finProdFinEquiv (i, j))

@[simp] theorem flattenBinaryMatrix_unflattenBinaryMatrix {n : ℕ}
    (x : F₂Cube (n * n)) :
    flattenBinaryMatrix (unflattenBinaryMatrix x) = x := by
  funext k
  change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
  rw [Equiv.apply_symm_apply]

@[simp] theorem unflattenBinaryMatrix_flattenBinaryMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽₂) :
    unflattenBinaryMatrix (flattenBinaryMatrix A) = A := by
  ext i j
  simp [flattenBinaryMatrix, unflattenBinaryMatrix]

/-- The explicit equivalence between matrices and their `n²` binary coordinates. -/
def binaryMatrixCubeEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝔽₂ ≃ F₂Cube (n * n) where
  toFun := flattenBinaryMatrix
  invFun := unflattenBinaryMatrix
  left_inv := unflattenBinaryMatrix_flattenBinaryMatrix
  right_inv := flattenBinaryMatrix_unflattenBinaryMatrix

@[simp] theorem flattenBinaryMatrix_zero {n : ℕ} :
    flattenBinaryMatrix (0 : Matrix (Fin n) (Fin n) 𝔽₂) = 0 := rfl

@[simp] theorem flattenBinaryMatrix_add {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽₂) :
    flattenBinaryMatrix (A + B) =
      flattenBinaryMatrix A + flattenBinaryMatrix B := rfl

@[simp] theorem unflattenBinaryMatrix_zero {n : ℕ} :
    unflattenBinaryMatrix (0 : F₂Cube (n * n)) = 0 := rfl

@[simp] theorem unflattenBinaryMatrix_add {n : ℕ}
    (x y : F₂Cube (n * n)) :
    unflattenBinaryMatrix (x + y) =
      unflattenBinaryMatrix x + unflattenBinaryMatrix y := rfl

/-- Frobenius pairing of two binary matrices. -/
def binaryMatrixPairing {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽₂) : 𝔽₂ :=
  ∑ i, ∑ j, A i j * B i j

/-- The rank-one outer product used as a matrix query. -/
def binaryOuterProduct {n : ℕ} (x y : F₂Cube n) :
    Matrix (Fin n) (Fin n) 𝔽₂ :=
  fun i j ↦ x i * y j

/-- Matrix characters are the linear functions indexed by the Frobenius pairing. -/
def binaryMatrixCharacter {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽₂) :
    Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂ :=
  fun B ↦ binaryMatrixPairing A B

/-- The Frobenius pairing is the dot product after explicit coordinate flattening. -/
theorem f₂DotProduct_flattenBinaryMatrix {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝔽₂) :
    f₂DotProduct (flattenBinaryMatrix A) (flattenBinaryMatrix B) =
      binaryMatrixPairing A B := by
  classical
  rw [f₂DotProduct, dotProduct, binaryMatrixPairing]
  change (∑ k : Fin (n * n),
      A ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2) *
        B ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2)) = _
  calc
    (∑ k : Fin (n * n),
        A ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2) *
          B ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2)) =
        ∑ ij : Fin n × Fin n, A ij.1 ij.2 * B ij.1 ij.2 := by
      exact Fintype.sum_equiv
        (finProdFinEquiv (m := n) (n := n)).symm
        (fun k : Fin (n * n) ↦
          A ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2) *
            B ((finProdFinEquiv.symm k).1) ((finProdFinEquiv.symm k).2))
        (fun ij : Fin n × Fin n ↦ A ij.1 ij.2 * B ij.1 ij.2)
        (fun _ ↦ rfl)
    _ = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j :=
      Fintype.sum_prod_type _

/-- Pairing with the rank-one matrix `xyᵀ` is the pairing already analyzed in part (b). -/
theorem binaryMatrixPairing_rankOne {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽₂) (x y : F₂Cube n) :
    binaryMatrixPairing A (binaryOuterProduct x y) =
      matrixRankOnePairing A x y := rfl

/-- Matrix characters respect addition. -/
theorem binaryMatrixCharacter_add {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) 𝔽₂) :
    binaryMatrixCharacter A (B + C) =
      binaryMatrixCharacter A B + binaryMatrixCharacter A C := by
  change (∑ i, ∑ j, A i j * (B i j + C i j)) =
    (∑ i, ∑ j, A i j * B i j) + ∑ i, ∑ j, A i j * C i j
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Matrix characters transported to the flat cube are ordinary dot-product characters. -/
theorem binaryMatrixCharacter_unflattenBinaryMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝔽₂) (x : F₂Cube (n * n)) :
    binaryMatrixCharacter A (unflattenBinaryMatrix x) =
      f₂DotProduct (flattenBinaryMatrix A) x := by
  unfold binaryMatrixCharacter
  rw [← f₂DotProduct_flattenBinaryMatrix]
  simp

/-! ## Exercise 7.18(c): the four-query pair test -/

/-- Addresses distinguish the linear and matrix truth tables without conflating their distances. -/
abbrev QuadraticCharacterAddress (n : ℕ) :=
  Sum (F₂Cube n) (Matrix (Fin n) (Fin n) 𝔽₂)

/-- Combine the two alleged functions into the oracle queried by the actual tester. -/
def quadraticCharacterOracle {n : ℕ}
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    QuadraticCharacterAddress n → 𝔽₂ :=
  Sum.elim ℓ q

/-- The linear-table BLR branch, padded by one unused query slot. -/
@[reducible] noncomputable def quadraticPairLinearBLRTester (n : ℕ) :
    NonadaptiveFunctionTester (QuadraticCharacterAddress n) 𝔽₂ 4 where
  Seed := F₂Cube n × F₂Cube n
  seedFintype := inferInstance
  distribution := uniformPMF (F₂Cube n × F₂Cube n)
  queries seed :=
    ![some (Sum.inl seed.1), some (Sum.inl seed.2),
      some (Sum.inl (seed.1 + seed.2)), none]
  accept _ values :=
    match values 0, values 1, values 2 with
    | some a, some b, some c => decide (a + b = c)
    | _, _, _ => false

/-- The matrix-table BLR branch, transported through the explicit matrix/cube equivalence. -/
@[reducible] noncomputable def quadraticPairMatrixBLRTester (n : ℕ) :
    NonadaptiveFunctionTester (QuadraticCharacterAddress n) 𝔽₂ 4 where
  Seed := F₂Cube (n * n) × F₂Cube (n * n)
  seedFintype := inferInstance
  distribution := uniformPMF (F₂Cube (n * n) × F₂Cube (n * n))
  queries seed :=
    ![some (Sum.inr (unflattenBinaryMatrix seed.1)),
      some (Sum.inr (unflattenBinaryMatrix seed.2)),
      some (Sum.inr (unflattenBinaryMatrix (seed.1 + seed.2))), none]
  accept _ values :=
    match values 0, values 1, values 2 with
    | some a, some b, some c => decide (a + b = c)
    | _, _, _ => false

/-- The rank-one branch uses local correction on `q` at `xyᵀ`. -/
@[reducible] noncomputable def quadraticPairRankOneTester (n : ℕ) :
    NonadaptiveFunctionTester (QuadraticCharacterAddress n) 𝔽₂ 4 where
  Seed := (F₂Cube n × F₂Cube n) × F₂Cube (n * n)
  seedFintype := inferInstance
  distribution := uniformPMF ((F₂Cube n × F₂Cube n) × F₂Cube (n * n))
  queries seed :=
    let X : Matrix (Fin n) (Fin n) 𝔽₂ :=
      binaryOuterProduct seed.1.1 seed.1.2
    ![some (Sum.inl seed.1.1), some (Sum.inl seed.1.2),
      some (Sum.inr (unflattenBinaryMatrix seed.2)),
      some (Sum.inr (unflattenBinaryMatrix seed.2 + X))]
  accept _ values :=
    match values 0, values 1, values 2, values 3 with
    | some a, some b, some c, some d => decide (a * b = c + d)
    | _, _, _, _ => false

/-- The test in Exercise 7.18(c) chooses uniformly among the two BLR branches and the
rank-one local-correction branch. -/
noncomputable def quadraticCharacterPairTester (n : ℕ) :
    NonadaptiveFunctionTester (QuadraticCharacterAddress n) 𝔽₂ 4 :=
  uniformMixtureFunctionTester (by norm_num : 0 < 3)
    ![quadraticPairLinearBLRTester n, quadraticPairMatrixBLRTester n,
      quadraticPairRankOneTester n]

/-- Operational acceptance of the linear branch is exactly ordinary BLR acceptance. -/
theorem quadraticPairLinearBLRTester_acceptanceProbability
    (ℓ : F₂Cube n → 𝔽₂) (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    (quadraticPairLinearBLRTester n).acceptanceProbability
        (quadraticCharacterOracle ℓ q) =
      (blrFunctionTester n).acceptanceProbability ℓ := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (uniformPMF (F₂Cube n × F₂Cube n)) _ =
    pmfExpectation (uniformPMF (F₂Cube n × F₂Cube n)) _
  congr 1

/-- Operational acceptance of the matrix branch is BLR acceptance after flattening. -/
theorem quadraticPairMatrixBLRTester_acceptanceProbability
    (ℓ : F₂Cube n → 𝔽₂) (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    (quadraticPairMatrixBLRTester n).acceptanceProbability
        (quadraticCharacterOracle ℓ q) =
      (blrFunctionTester (n * n)).acceptanceProbability
        (fun x ↦ q (unflattenBinaryMatrix x)) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (uniformPMF
      (F₂Cube (n * n) × F₂Cube (n * n))) _ =
    pmfExpectation (uniformPMF
      (F₂Cube (n * n) × F₂Cube (n * n))) _
  congr 1

/-- Semantic probability measured by the rank-one local-correction branch. -/
noncomputable def quadraticPairRankOneAcceptanceProbability
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) : ℝ :=
  𝔼 x : F₂Cube n,
    𝔼 y : F₂Cube n,
      𝔼 z : F₂Cube (n * n),
        if ℓ x * ℓ y =
          q (unflattenBinaryMatrix z) +
            q (unflattenBinaryMatrix z +
              binaryOuterProduct x y)
        then (1 : ℝ) else 0

/-- The operational four-query branch has the displayed nested-uniform semantics. -/
theorem quadraticPairRankOneTester_acceptanceProbability
    (ℓ : F₂Cube n → 𝔽₂) (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    (quadraticPairRankOneTester n).acceptanceProbability
        (quadraticCharacterOracle ℓ q) =
      quadraticPairRankOneAcceptanceProbability ℓ q := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (uniformPMF
      ((F₂Cube n × F₂Cube n) × F₂Cube (n * n))) _ = _
  rw [pmfExpectation_uniformPMF_eq_expect]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  unfold quadraticPairRankOneAcceptanceProbability
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro z _
  simp [quadraticPairRankOneTester,
    NonadaptiveFunctionTester.transcript_apply, quadraticCharacterOracle]

/-- The exact family recognized by the pair test. -/
def IsQuadraticCharacterPair {n : ℕ}
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) : Prop :=
  ∃ γ : F₂Cube n,
    ℓ = (fun x ↦ f₂DotProduct γ x) ∧
      q = binaryMatrixCharacter (rankOneSelfMatrix γ)

/-- Reindexing the matrix domain preserves relative Hamming distance. -/
theorem relativeHammingDist_unflattenBinaryMatrix
    (f g : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    relativeHammingDist
        (fun x : F₂Cube (n * n) ↦ f (unflattenBinaryMatrix x))
        (fun x : F₂Cube (n * n) ↦ g (unflattenBinaryMatrix x)) =
      relativeHammingDist f g := by
  classical
  rw [← uniformProbability_ne_eq_relativeHammingDist,
    ← uniformProbability_ne_eq_relativeHammingDist]
  unfold uniformProbability
  symm
  apply Fintype.expect_equiv (binaryMatrixCubeEquiv n)
  intro A
  change (if f A ≠ g A then (1 : ℝ) else 0) =
    if f (unflattenBinaryMatrix (flattenBinaryMatrix A)) ≠
      g (unflattenBinaryMatrix (flattenBinaryMatrix A)) then 1 else 0
  rw [unflattenBinaryMatrix_flattenBinaryMatrix]

/-- Distinct binary dot-product characters disagree on exactly half of the cube. -/
theorem relativeHammingDist_f₂DotProduct_eq
    (a b : F₂Cube n) :
    relativeHammingDist (fun x ↦ f₂DotProduct a x)
        (fun x ↦ f₂DotProduct b x) =
      if a = b then 0 else (1 / 2 : ℝ) := by
  classical
  rw [← uniformProbability_ne_eq_relativeHammingDist]
  calc
    uniformProbability
        (fun x : F₂Cube n ↦ f₂DotProduct a x ≠ f₂DotProduct b x) =
        uniformProbability
          (fun x : F₂Cube n ↦ f₂DotProduct (a + b) x ≠ 0) := by
      unfold uniformProbability
      apply Finset.expect_congr rfl
      intro x _
      congr 1
      simp only [f₂DotProduct, add_dotProduct]
      apply propext
      constructor
      · intro hne hzero
        exact hne ((eq_neg_of_add_eq_zero_left hzero).trans
          (ZMod.neg_eq_self_mod_two _))
      · intro hne heq
        apply hne
        rw [heq, ZModModule.add_self]
    _ = if a + b = 0 then 0 else (1 / 2 : ℝ) :=
      uniformProbability_f₂DotProduct_ne_zero (a + b)
    _ = if a = b then 0 else (1 / 2 : ℝ) := by
      simp only [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]

/-- Distinct matrix characters disagree on exactly half of the matrix cube. -/
theorem relativeHammingDist_binaryMatrixCharacter_eq
    (A B : Matrix (Fin n) (Fin n) 𝔽₂) :
    relativeHammingDist (binaryMatrixCharacter A) (binaryMatrixCharacter B) =
      if A = B then 0 else (1 / 2 : ℝ) := by
  rw [← relativeHammingDist_unflattenBinaryMatrix]
  simp_rw [binaryMatrixCharacter_unflattenBinaryMatrix]
  rw [relativeHammingDist_f₂DotProduct_eq]
  by_cases h : A = B
  · subst B
    simp
  · have hflat : flattenBinaryMatrix A ≠ flattenBinaryMatrix B :=
      fun hAB ↦ h ((binaryMatrixCubeEquiv n).injective hAB)
    simp [h, hflat]

/-- The normalized distance inherits Mathlib's left triangle inequality for `hammingDist`. -/
theorem relativeHammingDist_triangle_left
    {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq β]
    (f g h : Ω → β) :
    relativeHammingDist f g ≤
      relativeHammingDist h f + relativeHammingDist h g := by
  unfold relativeHammingDist
  rw [← add_div]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hammingDist_triangle_left f g h
  · positivity

/-- The linear branch accepts every linear character. -/
theorem quadraticPairLinearBLRTester_complete
    (γ : F₂Cube n) :
    (quadraticPairLinearBLRTester n).acceptanceProbability
        (quadraticCharacterOracle (fun x ↦ f₂DotProduct γ x)
          (binaryMatrixCharacter (rankOneSelfMatrix γ))) = 1 := by
  rw [quadraticPairLinearBLRTester_acceptanceProbability]
  apply blrFunctionTester_complete
  exact (isF₂Linear_iff_exists_dotProduct _).2 ⟨γ, fun _ ↦ rfl⟩

/-- The matrix branch accepts every matrix character. -/
theorem quadraticPairMatrixBLRTester_complete
    (γ : F₂Cube n) :
    (quadraticPairMatrixBLRTester n).acceptanceProbability
        (quadraticCharacterOracle (fun x ↦ f₂DotProduct γ x)
          (binaryMatrixCharacter (rankOneSelfMatrix γ))) = 1 := by
  rw [quadraticPairMatrixBLRTester_acceptanceProbability]
  apply blrFunctionTester_complete
  apply (isF₂Linear_iff_exists_dotProduct _).2
  refine ⟨flattenBinaryMatrix (rankOneSelfMatrix γ), ?_⟩
  intro x
  exact binaryMatrixCharacter_unflattenBinaryMatrix _ _

/-- The rank-one branch is an identity on the intended pair of characters. -/
theorem quadraticPairRankOneTester_complete
    (γ : F₂Cube n) :
    (quadraticPairRankOneTester n).acceptanceProbability
        (quadraticCharacterOracle (fun x ↦ f₂DotProduct γ x)
          (binaryMatrixCharacter (rankOneSelfMatrix γ))) = 1 := by
  classical
  rw [quadraticPairRankOneTester_acceptanceProbability]
  unfold quadraticPairRankOneAcceptanceProbability
  calc
    (𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          𝔼 z : F₂Cube (n * n),
            if f₂DotProduct γ x * f₂DotProduct γ y =
              binaryMatrixCharacter (rankOneSelfMatrix γ)
                  (unflattenBinaryMatrix z) +
                binaryMatrixCharacter (rankOneSelfMatrix γ)
                  (unflattenBinaryMatrix z + binaryOuterProduct x y)
            then (1 : ℝ) else 0) =
        𝔼 _x : F₂Cube n,
          𝔼 _y : F₂Cube n,
            𝔼 _z : F₂Cube (n * n), (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      apply Finset.expect_congr rfl
      intro z _
      rw [binaryMatrixCharacter_add]
      change (if f₂DotProduct γ x * f₂DotProduct γ y =
        binaryMatrixPairing (rankOneSelfMatrix γ) (unflattenBinaryMatrix z) +
          (binaryMatrixPairing (rankOneSelfMatrix γ) (unflattenBinaryMatrix z) +
            binaryMatrixPairing (rankOneSelfMatrix γ) (binaryOuterProduct x y))
        then (1 : ℝ) else 0) = 1
      rw [binaryMatrixPairing_rankOne,
        matrixRankOnePairing_rankOneSelfMatrix]
      rw [← add_assoc, ZModModule.add_self, zero_add]
      simp
    _ = 1 := by simp

/-- Exercise 7.18(c), perfect completeness of the actual four-query mixture. -/
theorem quadraticCharacterPairTester_complete
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂)
    (hpair : IsQuadraticCharacterPair ℓ q) :
    (quadraticCharacterPairTester n).acceptanceProbability
        (quadraticCharacterOracle ℓ q) = 1 := by
  rcases hpair with ⟨γ, rfl, rfl⟩
  rw [quadraticCharacterPairTester,
    uniformMixtureFunctionTester_acceptanceProbability]
  calc
    (𝔼 i : Fin 3,
        (![quadraticPairLinearBLRTester n, quadraticPairMatrixBLRTester n,
          quadraticPairRankOneTester n] i).acceptanceProbability
          (quadraticCharacterOracle (fun x ↦ f₂DotProduct γ x)
            (binaryMatrixCharacter (rankOneSelfMatrix γ)))) =
        𝔼 _i : Fin 3, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro i _
      fin_cases i
      · exact quadraticPairLinearBLRTester_complete γ
      · exact quadraticPairMatrixBLRTester_complete γ
      · exact quadraticPairRankOneTester_complete γ
    _ = 1 := Fintype.expect_const 1

/-! ### Soundness of the rank-one branch -/

/-- A shifted matrix query has the same mismatch probability as an unshifted one. -/
theorem expect_matrixCharacter_mismatch_add
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂)
    (A X : Matrix (Fin n) (Fin n) 𝔽₂) :
    (𝔼 z : F₂Cube (n * n),
      if q (unflattenBinaryMatrix z + X) ≠
        binaryMatrixCharacter A (unflattenBinaryMatrix z + X)
      then (1 : ℝ) else 0) =
      relativeHammingDist q (binaryMatrixCharacter A) := by
  classical
  rw [← relativeHammingDist_unflattenBinaryMatrix q (binaryMatrixCharacter A),
    ← uniformProbability_ne_eq_relativeHammingDist, uniformProbability]
  let a : F₂Cube (n * n) := flattenBinaryMatrix X
  have hshift (z : F₂Cube (n * n)) :
      unflattenBinaryMatrix (z + a) = unflattenBinaryMatrix z + X := by
    rw [unflattenBinaryMatrix_add]
    simp [a]
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro z
  rw [show (Equiv.addRight a) z = z + a from rfl, hshift]

/-- Pointwise union bound: if the ideal rank-one equation fails but the observed equation
passes, at least one of its four queried values is erroneous. -/
theorem rankOne_rejection_indicator_le_observed_add_query_errors
    (lx ly lx₀ ly₀ qz qzX qz₀ qzX₀ : 𝔽₂) :
    (if lx₀ * ly₀ ≠ qz₀ + qzX₀ then (1 : ℝ) else 0) ≤
      (if lx * ly ≠ qz + qzX then (1 : ℝ) else 0) +
        (if lx ≠ lx₀ then 1 else 0) +
        (if ly ≠ ly₀ then 1 else 0) +
        (if qz ≠ qz₀ then 1 else 0) +
        (if qzX ≠ qzX₀ then 1 else 0) := by
  by_cases hlx : lx = lx₀
  · by_cases hly : ly = ly₀
    · by_cases hqz : qz = qz₀
      · by_cases hqzX : qzX = qzX₀
        · subst lx₀
          subst ly₀
          subst qz₀
          subst qzX₀
          simp
        · have hle :
              (if lx₀ * ly₀ ≠ qz₀ + qzX₀ then (1 : ℝ) else 0) ≤ 1 := by
              split_ifs <;> norm_num
          simp only [hqzX, ne_eq, not_false_eq_true, if_true]
          have hnonneg : 0 ≤
              (if lx * ly ≠ qz + qzX then (1 : ℝ) else 0) +
                (if lx ≠ lx₀ then 1 else 0) +
                (if ly ≠ ly₀ then 1 else 0) +
                (if qz ≠ qz₀ then 1 else 0) := by positivity
          linarith
      · have hle :
            (if lx₀ * ly₀ ≠ qz₀ + qzX₀ then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
        simp only [hqz, ne_eq, not_false_eq_true, if_true]
        have hnonneg : 0 ≤
            (if lx * ly ≠ qz + qzX then (1 : ℝ) else 0) +
              (if lx ≠ lx₀ then 1 else 0) +
              (if ly ≠ ly₀ then 1 else 0) := by positivity
        have hlast : 0 ≤ (if qzX ≠ qzX₀ then (1 : ℝ) else 0) := by positivity
        linarith
    · have hle :
          (if lx₀ * ly₀ ≠ qz₀ + qzX₀ then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
      simp only [hly, ne_eq, not_false_eq_true, if_true]
      have hfirst : 0 ≤
          (if lx * ly ≠ qz + qzX then (1 : ℝ) else 0) +
            (if lx ≠ lx₀ then 1 else 0) := by positivity
      have hlast : 0 ≤
          (if qz ≠ qz₀ then (1 : ℝ) else 0) +
            (if qzX ≠ qzX₀ then 1 else 0) := by positivity
      linarith
  · have hle :
        (if lx₀ * ly₀ ≠ qz₀ + qzX₀ then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
    simp only [hlx, ne_eq, not_false_eq_true, if_true]
    have hfirst : 0 ≤
        (if lx * ly ≠ qz + qzX then (1 : ℝ) else 0) := by positivity
    have hlast : 0 ≤
        (if ly ≠ ly₀ then (1 : ℝ) else 0) +
          (if qz ≠ qz₀ then 1 else 0) +
          (if qzX ≠ qzX₀ then 1 else 0) := by positivity
    linarith

/-- Rejection of the operational rank-one branch is the expectation of its failure
indicator. -/
theorem quadraticPairRankOne_rejectionProbability_eq
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂) :
    1 - quadraticPairRankOneAcceptanceProbability ℓ q =
      𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          𝔼 z : F₂Cube (n * n),
            if ℓ x * ℓ y ≠
              q (unflattenBinaryMatrix z) +
                q (unflattenBinaryMatrix z + binaryOuterProduct x y)
            then (1 : ℝ) else 0 := by
  classical
  unfold quadraticPairRankOneAcceptanceProbability
  rw [show (1 : ℝ) = 𝔼 _x : F₂Cube n, (1 : ℝ) from
      (Fintype.expect_const 1).symm, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro x _
  rw [show (1 : ℝ) = 𝔼 _y : F₂Cube n, (1 : ℝ) from
      (Fintype.expect_const 1).symm, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro y _
  rw [show (1 : ℝ) = 𝔼 _z : F₂Cube (n * n), (1 : ℝ) from
      (Fintype.expect_const 1).symm, ← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro z _
  by_cases h : ℓ x * ℓ y =
      q (unflattenBinaryMatrix z) +
        q (unflattenBinaryMatrix z + binaryOuterProduct x y) <;> simp [h]

/-- The ideal rejection probability from part (b) is its two-vector failure expectation. -/
theorem one_sub_rankOneConsistencyProbability_eq
    (γ : F₂Cube n) (A : Matrix (Fin n) (Fin n) 𝔽₂) :
    1 - rankOneConsistencyProbability γ A =
      𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          if f₂DotProduct γ x * f₂DotProduct γ y ≠
            binaryMatrixCharacter A (binaryOuterProduct x y)
          then (1 : ℝ) else 0 := by
  classical
  unfold rankOneConsistencyProbability uniformProbability
  rw [← Finset.univ_product_univ, Finset.expect_product]
  calc
    1 - (𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          if f₂DotProduct γ x * f₂DotProduct γ y =
            matrixRankOnePairing A x y then (1 : ℝ) else 0) =
        𝔼 x : F₂Cube n,
          (1 - 𝔼 y : F₂Cube n,
            if f₂DotProduct γ x * f₂DotProduct γ y =
              matrixRankOnePairing A x y then (1 : ℝ) else 0) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ = 𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          (1 - if f₂DotProduct γ x * f₂DotProduct γ y =
            matrixRankOnePairing A x y then (1 : ℝ) else 0) := by
      apply Finset.expect_congr rfl
      intro x _
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ = 𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          if f₂DotProduct γ x * f₂DotProduct γ y ≠
            binaryMatrixCharacter A (binaryOuterProduct x y)
          then (1 : ℝ) else 0 := by
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro y _
      change (1 - if f₂DotProduct γ x * f₂DotProduct γ y =
          matrixRankOnePairing A x y then (1 : ℝ) else 0) =
        if f₂DotProduct γ x * f₂DotProduct γ y ≠
          matrixRankOnePairing A x y then 1 else 0
      by_cases h : f₂DotProduct γ x * f₂DotProduct γ y =
          matrixRankOnePairing A x y <;> simp [h]

/-- The observed rank-one rejection loses at most the four marginal query-error
probabilities. -/
theorem one_sub_rankOneConsistencyProbability_le_observed_add_distances
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂)
    (γ : F₂Cube n) (A : Matrix (Fin n) (Fin n) 𝔽₂) :
    1 - rankOneConsistencyProbability γ A ≤
      (1 - quadraticPairRankOneAcceptanceProbability ℓ q) +
        2 * relativeHammingDist ℓ (fun x ↦ f₂DotProduct γ x) +
        2 * relativeHammingDist q (binaryMatrixCharacter A) := by
  classical
  rw [one_sub_rankOneConsistencyProbability_eq,
    quadraticPairRankOne_rejectionProbability_eq]
  let ℓ₀ : F₂Cube n → 𝔽₂ := fun x ↦ f₂DotProduct γ x
  let q₀ : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂ := binaryMatrixCharacter A
  calc
    (𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          if ℓ₀ x * ℓ₀ y ≠ q₀ (binaryOuterProduct x y)
          then (1 : ℝ) else 0) =
        𝔼 x : F₂Cube n,
          𝔼 y : F₂Cube n,
            𝔼 _z : F₂Cube (n * n),
              if ℓ₀ x * ℓ₀ y ≠ q₀ (binaryOuterProduct x y)
              then (1 : ℝ) else 0 := by simp
    _ ≤ 𝔼 x : F₂Cube n,
        𝔼 y : F₂Cube n,
          𝔼 z : F₂Cube (n * n),
            ((if ℓ x * ℓ y ≠
                q (unflattenBinaryMatrix z) +
                  q (unflattenBinaryMatrix z + binaryOuterProduct x y)
              then (1 : ℝ) else 0) +
              (if ℓ x ≠ ℓ₀ x then 1 else 0) +
              (if ℓ y ≠ ℓ₀ y then 1 else 0) +
              (if q (unflattenBinaryMatrix z) ≠
                q₀ (unflattenBinaryMatrix z) then 1 else 0) +
              (if q (unflattenBinaryMatrix z + binaryOuterProduct x y) ≠
                q₀ (unflattenBinaryMatrix z + binaryOuterProduct x y)
                then 1 else 0)) := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.expect_le_expect
      intro y _
      apply Finset.expect_le_expect
      intro z _
      have hcharacter :
          q₀ (unflattenBinaryMatrix z) +
              q₀ (unflattenBinaryMatrix z + binaryOuterProduct x y) =
            q₀ (binaryOuterProduct x y) := by
        dsimp [q₀]
        rw [binaryMatrixCharacter_add]
        rw [← add_assoc, ZModModule.add_self, zero_add]
      rw [← hcharacter]
      exact rankOne_rejection_indicator_le_observed_add_query_errors
        (ℓ x) (ℓ y) (ℓ₀ x) (ℓ₀ y)
        (q (unflattenBinaryMatrix z))
        (q (unflattenBinaryMatrix z + binaryOuterProduct x y))
        (q₀ (unflattenBinaryMatrix z))
        (q₀ (unflattenBinaryMatrix z + binaryOuterProduct x y))
    _ =
        (𝔼 x : F₂Cube n,
          𝔼 y : F₂Cube n,
            𝔼 z : F₂Cube (n * n),
              if ℓ x * ℓ y ≠
                q (unflattenBinaryMatrix z) +
                  q (unflattenBinaryMatrix z + binaryOuterProduct x y)
              then (1 : ℝ) else 0) +
          2 * relativeHammingDist ℓ ℓ₀ +
          2 * relativeHammingDist q q₀ := by
      have hl :
          (𝔼 x : F₂Cube n, if ℓ x ≠ ℓ₀ x then (1 : ℝ) else 0) =
            relativeHammingDist ℓ ℓ₀ := by
        rw [← uniformProbability_ne_eq_relativeHammingDist, uniformProbability]
      have hq :
          (𝔼 z : F₂Cube (n * n),
            if q (unflattenBinaryMatrix z) ≠ q₀ (unflattenBinaryMatrix z)
            then (1 : ℝ) else 0) = relativeHammingDist q q₀ := by
        rw [← relativeHammingDist_unflattenBinaryMatrix q q₀,
          ← uniformProbability_ne_eq_relativeHammingDist, uniformProbability]
      have hqShift (x y : F₂Cube n) :
          (𝔼 z : F₂Cube (n * n),
            if q (unflattenBinaryMatrix z + binaryOuterProduct x y) ≠
              q₀ (unflattenBinaryMatrix z + binaryOuterProduct x y)
            then (1 : ℝ) else 0) = relativeHammingDist q q₀ := by
        simpa only [q₀] using
          (expect_matrixCharacter_mismatch_add q A (binaryOuterProduct x y))
      simp_rw [Finset.expect_add_distrib]
      simp_rw [hqShift]
      simp only [Fintype.expect_const]
      rw [hl, hq]
      ring
    _ = _ := by rfl

/-- A fixed positive universal rate for the four-query pair test. -/
noncomputable def quadraticCharacterPairRejectionRate : ℝ := 1 / 100

/-- Exercise 7.18(c), positive linear soundness with the book's two componentwise distance
conclusions. -/
theorem quadraticCharacterPairTester_close_of_acceptanceProbability_ge
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : F₂Cube n → 𝔽₂)
    (q : Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂)
    (haccept :
      1 - quadraticCharacterPairRejectionRate * ε ≤
        (quadraticCharacterPairTester n).acceptanceProbability
          (quadraticCharacterOracle ℓ q)) :
    ∃ γ : F₂Cube n,
      IsClose ε ℓ (fun x ↦ f₂DotProduct γ x) ∧
        IsClose ε q (binaryMatrixCharacter (rankOneSelfMatrix γ)) := by
  classical
  let tests : Fin 3 →
      NonadaptiveFunctionTester (QuadraticCharacterAddress n) 𝔽₂ 4 :=
    ![quadraticPairLinearBLRTester n, quadraticPairMatrixBLRTester n,
      quadraticPairRankOneTester n]
  have hoverall :
      1 - ((3 / 100 : ℝ) / (3 : ℕ)) * ε ≤
        (uniformMixtureFunctionTester (by norm_num : 0 < 3) tests).acceptanceProbability
          (quadraticCharacterOracle ℓ q) := by
    change 1 - ((3 / 100 : ℝ) / (3 : ℕ)) * ε ≤
      (quadraticCharacterPairTester n).acceptanceProbability
        (quadraticCharacterOracle ℓ q)
    norm_num [quadraticCharacterPairRejectionRate] at haccept ⊢
    exact haccept
  have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
    (by norm_num : 0 < 3) tests (quadraticCharacterOracle ℓ q)
      (3 / 100 : ℝ) ε hoverall
  have hlinear :
      1 - (3 / 100 : ℝ) * ε ≤
        (quadraticPairLinearBLRTester n).acceptanceProbability
          (quadraticCharacterOracle ℓ q) := by
    simpa [tests] using hcomponent (0 : Fin 3)
  have hmatrix :
      1 - (3 / 100 : ℝ) * ε ≤
        (quadraticPairMatrixBLRTester n).acceptanceProbability
          (quadraticCharacterOracle ℓ q) := by
    simpa [tests] using hcomponent (1 : Fin 3)
  have hrank :
      1 - (3 / 100 : ℝ) * ε ≤
        (quadraticPairRankOneTester n).acceptanceProbability
          (quadraticCharacterOracle ℓ q) := by
    simpa [tests] using hcomponent (2 : Fin 3)
  have hscaled : (3 / 100 : ℝ) * ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hε.1, hε.2]
  rw [quadraticPairLinearBLRTester_acceptanceProbability] at hlinear
  obtain ⟨g, hgLinear, hgClose⟩ :=
    blrFunctionTester_isLocalTester.close_of_acceptanceProbability_ge
      hscaled ℓ (by simpa using hlinear)
  obtain ⟨γ, hgamma⟩ := (isF₂Linear_iff_exists_dotProduct g).1 hgLinear
  have hg : g = fun x ↦ f₂DotProduct γ x := funext hgamma
  rw [hg] at hgClose
  unfold IsClose at hgClose
  let qFlat : F₂Cube (n * n) → 𝔽₂ :=
    fun x ↦ q (unflattenBinaryMatrix x)
  rw [quadraticPairMatrixBLRTester_acceptanceProbability] at hmatrix
  obtain ⟨k, hkLinear, hkClose⟩ :=
    blrFunctionTester_isLocalTester.close_of_acceptanceProbability_ge
      hscaled qFlat (by simpa [qFlat] using hmatrix)
  obtain ⟨a, ha⟩ := (isF₂Linear_iff_exists_dotProduct k).1 hkLinear
  let A : Matrix (Fin n) (Fin n) 𝔽₂ := unflattenBinaryMatrix a
  have hk : k = fun x ↦ binaryMatrixCharacter A (unflattenBinaryMatrix x) := by
    funext x
    calc
      k x = f₂DotProduct a x := ha x
      _ = f₂DotProduct (flattenBinaryMatrix A) x := by simp [A]
      _ = binaryMatrixCharacter A (unflattenBinaryMatrix x) :=
        (binaryMatrixCharacter_unflattenBinaryMatrix A x).symm
  rw [hk] at hkClose
  unfold IsClose at hkClose
  have hqClose :
      relativeHammingDist q (binaryMatrixCharacter A) ≤ (3 / 100 : ℝ) * ε := by
    rw [← relativeHammingDist_unflattenBinaryMatrix]
    exact hkClose
  rw [quadraticPairRankOneTester_acceptanceProbability] at hrank
  have hrankRejection :
      1 - quadraticPairRankOneAcceptanceProbability ℓ q ≤
        (3 / 100 : ℝ) * ε := by
    linarith
  have hA : A = rankOneSelfMatrix γ := by
    by_contra hne
    have hthree := rankOneConsistencyProbability_le_three_fourths γ A hne
    have hquarter :
        (1 / 4 : ℝ) ≤ 1 - rankOneConsistencyProbability γ A := by
      linarith
    have hcompare :=
      one_sub_rankOneConsistencyProbability_le_observed_add_distances
        ℓ q γ A
    have hupper :
        1 - rankOneConsistencyProbability γ A ≤
          (3 / 100 : ℝ) * ε +
            2 * ((3 / 100 : ℝ) * ε) +
            2 * ((3 / 100 : ℝ) * ε) := by
      exact hcompare.trans (add_le_add
        (add_le_add hrankRejection (mul_le_mul_of_nonneg_left hgClose (by norm_num)))
        (mul_le_mul_of_nonneg_left hqClose (by norm_num)))
    nlinarith [hε.2]
  refine ⟨γ, ?_, ?_⟩
  · unfold IsClose
    exact hgClose.trans (by nlinarith [hε.1])
  · unfold IsClose
    rw [← hA]
    exact hqClose.trans (by nlinarith [hε.1])

/-! ## Exercise 7.18(d): homogeneous quadratic systems -/

/-- One homogeneous degree-two equation `∑ᵢⱼ cᵢⱼ wᵢwⱼ = b`.  Diagonal coefficients
represent the permitted terms `wᵢ² = wᵢ`. -/
structure HomogeneousQuadraticEquation (n : ℕ) where
  /-- Coefficient matrix of the quadratic form. -/
  coefficients : Matrix (Fin n) (Fin n) 𝔽₂
  /-- Right-hand side of the equation. -/
  rhs : 𝔽₂

/-- Satisfaction of one homogeneous quadratic equation. -/
def HomogeneousQuadraticEquation.SatisfiedBy
    (equation : HomogeneousQuadraticEquation n) (w : F₂Cube n) : Prop :=
  binaryMatrixPairing equation.coefficients (rankOneSelfMatrix w) = equation.rhs

/-- A finite system is represented by its actual list of equations. -/
abbrev HomogeneousQuadraticSystem (n : ℕ) :=
  List (HomogeneousQuadraticEquation n)

/-- The string property cut out by all equations in the system. -/
def SatisfiesHomogeneousQuadraticSystem
    (L : HomogeneousQuadraticSystem n) (w : F₂Cube n) : Prop :=
  ∀ equation ∈ L, equation.SatisfiedBy w

/-- Linearized satisfaction by an alleged matrix frequency. -/
def SatisfiesLinearizedQuadraticSystem
    (L : HomogeneousQuadraticSystem n)
    (a : F₂Cube (n * n)) : Prop :=
  ∀ equation ∈ L,
    f₂DotProduct (flattenBinaryMatrix equation.coefficients) a = equation.rhs

/-- The common kernel of the linearized equations. -/
def homogeneousQuadraticSystemDirection
    (L : HomogeneousQuadraticSystem n) : Submodule 𝔽₂ (F₂Cube (n * n)) where
  carrier := {a : F₂Cube (n * n) | ∀ equation ∈ L,
    f₂DotProduct (flattenBinaryMatrix equation.coefficients) a = 0}
  zero_mem' := by simp [f₂DotProduct]
  add_mem' := by
    intro a b ha hb equation hequation
    have ha' := ha equation hequation
    have hb' := hb equation hequation
    unfold f₂DotProduct at ha' hb' ⊢
    rw [dotProduct_add, ha', hb', add_zero]
  smul_mem' := by
    intro c a ha equation hequation
    have ha' := ha equation hequation
    unfold f₂DotProduct at ha' ⊢
    rw [dotProduct_smul, ha', smul_zero]

/-- Quadratic satisfaction is exactly satisfaction by the flattened rank-one matrix. -/
theorem satisfiesLinearized_rankOne_iff
    (L : HomogeneousQuadraticSystem n) (w : F₂Cube n) :
    SatisfiesLinearizedQuadraticSystem L
        (flattenBinaryMatrix (rankOneSelfMatrix w)) ↔
      SatisfiesHomogeneousQuadraticSystem L w := by
  constructor
  · intro h equation hequation
    have := h equation hequation
    rw [f₂DotProduct_flattenBinaryMatrix] at this
    exact this
  · intro h equation hequation
    have := h equation hequation
    rw [f₂DotProduct_flattenBinaryMatrix]
    exact this

/-- The solution set of a consistent linearization is the corresponding affine subspace. -/
theorem satisfiesLinearized_iff_mem_binaryAffineSubspace
    (L : HomogeneousQuadraticSystem n)
    (a₀ : F₂Cube (n * n)) (ha₀ : SatisfiesLinearizedQuadraticSystem L a₀)
    (a : F₂Cube (n * n)) :
    SatisfiesLinearizedQuadraticSystem L a ↔
      a ∈ binaryAffineSubspace (homogeneousQuadraticSystemDirection L) a₀ := by
  rw [mem_binaryAffineSubspace_iff_add_mem]
  constructor
  · intro ha equation hequation
    have ha' := ha equation hequation
    have ha₀' := ha₀ equation hequation
    unfold f₂DotProduct at ha' ha₀' ⊢
    rw [dotProduct_add, ha', ha₀', ZModModule.add_self]
  · intro h equation hequation
    have hdirection := h equation hequation
    rw [f₂DotProduct, dotProduct_add] at hdirection
    have hbase := ha₀ equation hequation
    unfold f₂DotProduct at hbase ⊢
    rw [hbase] at hdirection
    have hsum := congrArg (fun t : 𝔽₂ ↦ t + equation.rhs) hdirection
    simpa [add_assoc, ZModModule.add_self] using hsum

/-- In dimension zero, one equation is satisfiable exactly when its right-hand side is zero. -/
theorem homogeneousQuadraticEquation_satisfiedBy_zero_iff
    (equation : HomogeneousQuadraticEquation 0) (w : F₂Cube 0) :
    equation.SatisfiedBy w ↔ equation.rhs = 0 := by
  simp [HomogeneousQuadraticEquation.SatisfiedBy, binaryMatrixPairing, eq_comm]

/-- The zero-dimensional system is universal exactly when every right-hand side is zero. -/
theorem satisfiesHomogeneousQuadraticSystem_zero_iff
    (L : HomogeneousQuadraticSystem 0) (w : F₂Cube 0) :
    SatisfiesHomogeneousQuadraticSystem L w ↔
      ∀ equation ∈ L, equation.rhs = 0 := by
  constructor
  · intro h equation hequation
    exact (homogeneousQuadraticEquation_satisfiedBy_zero_iff equation w).1
      (h equation hequation)
  · intro h equation hequation
    exact (homogeneousQuadraticEquation_satisfiedBy_zero_iff equation w).2
      (h equation hequation)

/-- Every zero-dimensional homogeneous quadratic system is either universal or empty. -/
theorem homogeneousQuadraticSystem_zero_universal_or_empty
    (L : HomogeneousQuadraticSystem 0) :
    (∀ w, SatisfiesHomogeneousQuadraticSystem L w) ∨
      (∀ w, ¬SatisfiesHomogeneousQuadraticSystem L w) := by
  by_cases h : ∀ equation ∈ L, equation.rhs = 0
  · left
    intro w
    exact (satisfiesHomogeneousQuadraticSystem_zero_iff L w).2 h
  · right
    intro w hw
    exact h ((satisfiesHomogeneousQuadraticSystem_zero_iff L w).1 hw)

/-- Boolean inputs satisfying the homogeneous quadratic system after the canonical `Bool`/`𝔽₂`
bridge. -/
def IsBoolHomogeneousQuadraticSystem
    (L : HomogeneousQuadraticSystem n) (w : Fin n → Bool) : Prop :=
  SatisfiesHomogeneousQuadraticSystem L (pcppBoolCubeEquiv n w)

/-! ### Reusing the affine-character tester on the matrix truth table -/

/-- Transport a sign-valued tester across the injective binary sign encoding. -/
noncomputable def f₂FunctionTesterOfSign
    {Ω : Type*} [Fintype Ω] {r : ℕ}
    (T : NonadaptiveFunctionTester Ω Sign r) :
    NonadaptiveFunctionTester Ω 𝔽₂ r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries := T.queries
  accept seed values := T.accept seed (fun j ↦ (values j).map signEncode)

/-- The transport preserves acceptance probability exactly. -/
theorem f₂FunctionTesterOfSign_acceptanceProbability
    {Ω : Type*} [Fintype Ω] {r : ℕ}
    (T : NonadaptiveFunctionTester Ω Sign r) (f : Ω → 𝔽₂) :
    (f₂FunctionTesterOfSign T).acceptanceProbability f =
      T.acceptanceProbability (fun x ↦ signEncode (f x)) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  letI : Fintype T.Seed := T.seedFintype
  congr 1
  funext seed
  congr 1
  congr 1
  apply congrArg (T.accept seed)
  funext j
  simp [f₂FunctionTesterOfSign, NonadaptiveFunctionTester.transcript_apply,
    Function.comp_def]

/-- Injective sign encoding preserves binary relative Hamming distance. -/
theorem relativeHammingDist_signEncode
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → 𝔽₂) :
    relativeHammingDist (fun x ↦ signEncode (f x))
        (fun x ↦ signEncode (g x)) = relativeHammingDist f g := by
  unfold relativeHammingDist
  congr 1
  exact_mod_cast hammingDist_comp (fun _x : Ω ↦ signEncode)
    (fun _x ↦ binarySignEquiv.injective) (x := f) (y := g)

/-- A genuine tester which rejects every seed. -/
@[reducible] noncomputable def alwaysRejectF₂CubeFunctionTester
    (d r : ℕ) : NonadaptiveFunctionTester (F₂Cube d) 𝔽₂ r where
  Seed := Unit
  seedFintype := inferInstance
  distribution := uniformPMF Unit
  queries _ _ := none
  accept _ _ := false

/-- The always-reject tester has zero acceptance probability. -/
theorem alwaysRejectF₂CubeFunctionTester_acceptanceProbability
    (d r : ℕ) (f : F₂Cube d → 𝔽₂) :
    (alwaysRejectF₂CubeFunctionTester d r).acceptanceProbability f = 0 := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability]
  change pmfExpectation (uniformPMF Unit) (fun _ ↦ (0 : ℝ)) = 0
  rw [pmfExpectation_const]

/-- The three-query affine-character tester for the simultaneous linearized solution set.
An inconsistent linearization is represented honestly by an always-reject verifier. -/
noncomputable def linearizedQuadraticSystemCharacterTester
    (L : HomogeneousQuadraticSystem n) :
    NonadaptiveFunctionTester (F₂Cube (n * n)) 𝔽₂ 3 := by
  classical
  exact if h : ∃ a, SatisfiesLinearizedQuadraticSystem L a then
      f₂FunctionTesterOfSign
        (affineCharacterFunctionTester (homogeneousQuadraticSystemDirection L)
          (Classical.choose h))
    else
      alwaysRejectF₂CubeFunctionTester (n * n) 3

/-- A genuine solution character passes the system-character tester perfectly. -/
theorem linearizedQuadraticSystemCharacterTester_complete
    (L : HomogeneousQuadraticSystem n)
    (a : F₂Cube (n * n)) (ha : SatisfiesLinearizedQuadraticSystem L a) :
    (linearizedQuadraticSystemCharacterTester L).acceptanceProbability
        (fun x ↦ f₂DotProduct a x) = 1 := by
  classical
  let hsolv : ∃ a, SatisfiesLinearizedQuadraticSystem L a := ⟨a, ha⟩
  rw [linearizedQuadraticSystemCharacterTester, dif_pos hsolv,
    f₂FunctionTesterOfSign_acceptanceProbability]
  apply (affineCharacterFunctionTester_isLocalTester
    (homogeneousQuadraticSystemDirection L) (Classical.choose hsolv)).2.1
  refine ⟨a, ?_, rfl⟩
  exact (satisfiesLinearized_iff_mem_binaryAffineSubspace L
    (Classical.choose hsolv) (Classical.choose_spec hsolv) a).1 ha

/-- High acceptance supplies a nearby character whose matrix frequency satisfies every
linearized equation. -/
theorem linearizedQuadraticSystemCharacterTester_close_of_acceptanceProbability_ge
    (L : HomogeneousQuadraticSystem n)
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (f : F₂Cube (n * n) → 𝔽₂)
    (haccept : 1 - (1 / 2 : ℝ) * ε ≤
      (linearizedQuadraticSystemCharacterTester L).acceptanceProbability f) :
    ∃ a, SatisfiesLinearizedQuadraticSystem L a ∧
      IsClose ε f (fun x ↦ f₂DotProduct a x) := by
  classical
  by_cases hsolv : ∃ a, SatisfiesLinearizedQuadraticSystem L a
  · rw [linearizedQuadraticSystemCharacterTester, dif_pos hsolv,
      f₂FunctionTesterOfSign_acceptanceProbability] at haccept
    have hscaled : ε / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hε.1, hε.2]
    have haccept' :
        1 - (1 : ℝ) * (ε / 2) ≤
          (affineCharacterFunctionTester (homogeneousQuadraticSystemDirection L)
            (Classical.choose hsolv)).acceptanceProbability
              (fun x ↦ signEncode (f x)) := by
      nlinarith
    obtain ⟨g, ⟨a, haAffine, hga⟩, hgClose⟩ :=
      (affineCharacterFunctionTester_isLocalTester
        (homogeneousQuadraticSystemDirection L) (Classical.choose hsolv))
        |>.close_of_acceptanceProbability_ge hscaled _ haccept'
    have ha : SatisfiesLinearizedQuadraticSystem L a :=
      (satisfiesLinearized_iff_mem_binaryAffineSubspace L
        (Classical.choose hsolv) (Classical.choose_spec hsolv) a).2 haAffine
    refine ⟨a, ha, ?_⟩
    unfold IsClose at hgClose ⊢
    rw [hga] at hgClose
    change relativeHammingDist (fun x ↦ signEncode (f x))
      (fun x ↦ signEncode (f₂DotProduct a x)) ≤ ε / 2 at hgClose
    rw [relativeHammingDist_signEncode] at hgClose
    nlinarith [hε.1]
  · rw [linearizedQuadraticSystemCharacterTester, dif_neg hsolv,
      alwaysRejectF₂CubeFunctionTester_acceptanceProbability] at haccept
    exfalso
    nlinarith [hε.2]

/-! ### The two truth-table proof regions -/

/-- Address of the linear truth-table region in the concatenated proof. -/
def quadraticLinearProofIndex {n : ℕ} (i : Fin (2 ^ n)) :
    Fin (2 ^ n + 2 ^ (n * n)) :=
  finSumFinEquiv (Sum.inl i : Fin (2 ^ n) ⊕ Fin (2 ^ (n * n)))

/-- Address of the matrix truth-table region in the concatenated proof. -/
def quadraticMatrixProofIndex {n : ℕ} (i : Fin (2 ^ (n * n))) :
    Fin (2 ^ n + 2 ^ (n * n)) :=
  finSumFinEquiv (Sum.inr i : Fin (2 ^ n) ⊕ Fin (2 ^ (n * n)))

/-- Extract the Boolean linear truth table. -/
def quadraticLinearProofTable {n : ℕ}
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) : Fin (2 ^ n) → Bool :=
  fun i ↦ proof (quadraticLinearProofIndex i)

/-- Extract the Boolean matrix truth table. -/
def quadraticMatrixProofTable {n : ℕ}
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) : Fin (2 ^ (n * n)) → Bool :=
  fun i ↦ proof (quadraticMatrixProofIndex i)

/-- Decode the linear truth table as a binary function. -/
noncomputable def quadraticLinearProofFunction {n : ℕ}
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) : F₂Cube n → 𝔽₂ :=
  fun x ↦ pcppBoolF₂Equiv
    (quadraticLinearProofTable proof (f₂CubeIndexEquiv n x))

/-- Decode the matrix truth table as a binary function on matrices. -/
noncomputable def quadraticMatrixProofFunction {n : ℕ}
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    Matrix (Fin n) (Fin n) 𝔽₂ → 𝔽₂ :=
  fun A ↦ pcppBoolF₂Equiv
    (quadraticMatrixProofTable proof
      (f₂CubeIndexEquiv (n * n) (flattenBinaryMatrix A)))

/-- Encode the two intended character truth tables into the exact proof layout. -/
noncomputable def encodeHomogeneousQuadraticProof {n : ℕ} (w : F₂Cube n) :
    Fin (2 ^ n + 2 ^ (n * n)) → Bool :=
  fun index ↦
    match finSumFinEquiv.symm index with
    | Sum.inl i => pcppBoolF₂Equiv.symm
        (f₂DotProduct w ((f₂CubeIndexEquiv n).symm i))
    | Sum.inr i => pcppBoolF₂Equiv.symm
        (f₂DotProduct (flattenBinaryMatrix (rankOneSelfMatrix w))
          ((f₂CubeIndexEquiv (n * n)).symm i))

@[simp] theorem quadraticLinearProofFunction_encodeHomogeneousQuadraticProof
    (w : F₂Cube n) :
    quadraticLinearProofFunction (encodeHomogeneousQuadraticProof w) =
      fun x ↦ f₂DotProduct w x := by
  funext x
  simp [quadraticLinearProofFunction, quadraticLinearProofTable,
    quadraticLinearProofIndex, encodeHomogeneousQuadraticProof]

@[simp] theorem quadraticMatrixProofFunction_encodeHomogeneousQuadraticProof
    (w : F₂Cube n) :
    quadraticMatrixProofFunction (encodeHomogeneousQuadraticProof w) =
      binaryMatrixCharacter (rankOneSelfMatrix w) := by
  funext A
  simp only [quadraticMatrixProofFunction, quadraticMatrixProofTable,
    encodeHomogeneousQuadraticProof, quadraticMatrixProofIndex,
    finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [f₂DotProduct_flattenBinaryMatrix]
  rfl

/-! ### Narrow tester transports used by the verifier -/

/-- Reindex a tester's query domain through a pure address map. -/
noncomputable def reindexDomainFunctionTester
    {Ω Ω' β : Type} {r : ℕ} (e : Ω → Ω')
    (T : NonadaptiveFunctionTester Ω β r) :
    NonadaptiveFunctionTester Ω' β r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries seed j := (T.queries seed j).map e
  accept := T.accept

/-- Domain reindexing evaluates the old tester on the restricted oracle. -/
theorem reindexDomainFunctionTester_acceptanceProbability
    {Ω Ω' β : Type} {r : ℕ} (e : Ω → Ω')
    (T : NonadaptiveFunctionTester Ω β r) (f : Ω' → β) :
    (reindexDomainFunctionTester e T).acceptanceProbability f =
      T.acceptanceProbability (f ∘ e) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  letI : Fintype T.Seed := T.seedFintype
  congr 1
  funext seed
  congr 1
  congr 1
  apply congrArg (T.accept seed)
  funext j
  simp [reindexDomainFunctionTester, NonadaptiveFunctionTester.transcript_apply,
    Function.comp_def]

/-- Let a Boolean proof word answer a binary-valued tester through the canonical equivalence. -/
noncomputable def boolFunctionTesterOfF₂
    {Ω : Type} {r : ℕ} (T : NonadaptiveFunctionTester Ω 𝔽₂ r) :
    NonadaptiveFunctionTester Ω Bool r where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries := T.queries
  accept seed values := T.accept seed (fun j ↦ (values j).map pcppBoolF₂Equiv)

/-- Boolean answering preserves the underlying binary tester's acceptance probability. -/
theorem boolFunctionTesterOfF₂_acceptanceProbability
    {Ω : Type} {r : ℕ} (T : NonadaptiveFunctionTester Ω 𝔽₂ r)
    (f : Ω → Bool) :
    (boolFunctionTesterOfF₂ T).acceptanceProbability f =
      T.acceptanceProbability (pcppBoolF₂Equiv ∘ f) := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  letI : Fintype T.Seed := T.seedFintype
  congr 1
  funext seed
  congr 1
  congr 1
  apply congrArg (T.accept seed)
  funext j
  simp [boolFunctionTesterOfF₂, NonadaptiveFunctionTester.transcript_apply,
    Function.comp_def]

/-- Pad a three-query tester to four slots with one unused address. -/
noncomputable def padThreeQueryFunctionTester
    {Ω β : Type} (T : NonadaptiveFunctionTester Ω β 3) :
    NonadaptiveFunctionTester Ω β 4 where
  Seed := T.Seed
  seedFintype := T.seedFintype
  distribution := T.distribution
  queries seed slot :=
    if h : slot.1 < 3 then T.queries seed ⟨slot.1, h⟩ else none
  accept seed values := T.accept seed (fun j ↦ values (Fin.castLE (by omega) j))

/-- Padding does not change acceptance probability. -/
theorem padThreeQueryFunctionTester_acceptanceProbability
    {Ω β : Type} (T : NonadaptiveFunctionTester Ω β 3) (f : Ω → β) :
    (padThreeQueryFunctionTester T).acceptanceProbability f =
      T.acceptanceProbability f := by
  classical
  rw [NonadaptiveFunctionTester.acceptanceProbability,
    NonadaptiveFunctionTester.acceptanceProbability]
  letI : Fintype T.Seed := T.seedFintype
  congr 1
  funext seed
  congr 1
  congr 1
  apply congrArg (T.accept seed)
  funext j
  simp [padThreeQueryFunctionTester, NonadaptiveFunctionTester.transcript_apply,
    Fin.castLE]

/-- Embed the two pair-oracle address regions into the proof part of a PCPP word. -/
noncomputable def quadraticPairProofAddress {n : ℕ} :
    QuadraticCharacterAddress n →
      Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))
  | Sum.inl x => Sum.inr
      (quadraticLinearProofIndex (f₂CubeIndexEquiv n x))
  | Sum.inr A => Sum.inr
      (quadraticMatrixProofIndex
        (f₂CubeIndexEquiv (n * n) (flattenBinaryMatrix A)))

/-- The pair test lifted to the two Boolean proof regions. -/
noncomputable def quadraticPairProofFunctionTester (n : ℕ) :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))) Bool 4 :=
  boolFunctionTesterOfF₂
    (reindexDomainFunctionTester quadraticPairProofAddress
      (quadraticCharacterPairTester n))

/-- The lifted pair tester sees exactly the two decoded functions. -/
theorem quadraticPairProofFunctionTester_acceptanceProbability
    (w : Fin n → Bool) (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    (quadraticPairProofFunctionTester n).acceptanceProbability
        (inputProofWord w proof) =
      (quadraticCharacterPairTester n).acceptanceProbability
        (quadraticCharacterOracle (quadraticLinearProofFunction proof)
          (quadraticMatrixProofFunction proof)) := by
  rw [quadraticPairProofFunctionTester,
    boolFunctionTesterOfF₂_acceptanceProbability,
    reindexDomainFunctionTester_acceptanceProbability]
  congr 1
  funext address
  rcases address with x | A
  · simp [quadraticPairProofAddress, quadraticCharacterOracle,
      quadraticLinearProofFunction, quadraticLinearProofTable, inputProofWord,
      Function.comp_def]
  · simp [quadraticPairProofAddress, quadraticCharacterOracle,
      quadraticMatrixProofFunction, quadraticMatrixProofTable, inputProofWord,
      Function.comp_def]

/-- Embed a flattened matrix address into the matrix proof region. -/
noncomputable def quadraticMatrixCubeProofAddress {n : ℕ}
    (x : F₂Cube (n * n)) :
    Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n))) :=
  Sum.inr (quadraticMatrixProofIndex (f₂CubeIndexEquiv (n * n) x))

/-- The simultaneous-equation character test, lifted and padded to four queries. -/
noncomputable def quadraticSystemProofFunctionTester
    (L : HomogeneousQuadraticSystem n) :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))) Bool 4 :=
  padThreeQueryFunctionTester <|
    boolFunctionTesterOfF₂ <|
      reindexDomainFunctionTester quadraticMatrixCubeProofAddress
        (linearizedQuadraticSystemCharacterTester L)

/-- The lifted system tester sees exactly the flattened decoded matrix function. -/
theorem quadraticSystemProofFunctionTester_acceptanceProbability
    (L : HomogeneousQuadraticSystem n)
    (w : Fin n → Bool) (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    (quadraticSystemProofFunctionTester L).acceptanceProbability
        (inputProofWord w proof) =
      (linearizedQuadraticSystemCharacterTester L).acceptanceProbability
        (fun x ↦ quadraticMatrixProofFunction proof (unflattenBinaryMatrix x)) := by
  rw [quadraticSystemProofFunctionTester,
    padThreeQueryFunctionTester_acceptanceProbability,
    boolFunctionTesterOfF₂_acceptanceProbability,
    reindexDomainFunctionTester_acceptanceProbability]
  congr 1
  funext x
  simp [quadraticMatrixCubeProofAddress, quadraticMatrixProofFunction,
    quadraticMatrixProofTable, inputProofWord, Function.comp_def]

/-- Embed the input/linear-proof address space used by Chapter 7.16 into the larger proof. -/
def quadraticInputConsistencyAddress {n : ℕ} :
    Sum (Fin n) (Fin (2 ^ n)) →
      Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))
  | Sum.inl i => Sum.inl i
  | Sum.inr p => Sum.inr (quadraticLinearProofIndex p)

/-- The input-to-linear-character consistency test from Exercise 7.16, padded to four queries. -/
noncomputable def quadraticInputConsistencyFunctionTester
    (n : ℕ) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))) Bool 4 :=
  padThreeQueryFunctionTester <|
    reindexDomainFunctionTester quadraticInputConsistencyAddress
      (affineConsistencyFunctionTester n)

/-- The lifted consistency tester sees the input and the extracted linear truth table exactly. -/
theorem quadraticInputConsistencyFunctionTester_acceptanceProbability
    [NeZero n] (w : Fin n → Bool)
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    (quadraticInputConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w proof) =
      (affineConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w (quadraticLinearProofTable proof)) := by
  rw [quadraticInputConsistencyFunctionTester,
    padThreeQueryFunctionTester_acceptanceProbability,
    reindexDomainFunctionTester_acceptanceProbability]
  congr 1
  funext address
  rcases address with i | p
  · rfl
  · simp [quadraticInputConsistencyAddress, inputProofWord,
      quadraticLinearProofTable]

/-- Sign decoding of the linear proof is the sign encoding of its binary decoding. -/
theorem f₂CubeProofFunction_quadraticLinearProofTable
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    f₂CubeProofFunction (quadraticLinearProofTable proof) =
      fun x ↦ signEncode (quadraticLinearProofFunction proof x) := by
  funext x
  simp [f₂CubeProofFunction, quadraticLinearProofFunction,
    pcppBoolSignEquiv_eq_signEncode]

/-- The canonical proof passes the input/local-correction branch perfectly. -/
theorem quadraticInputConsistencyFunctionTester_complete
    [NeZero n] (w : Fin n → Bool) :
    (quadraticInputConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w
          (encodeHomogeneousQuadraticProof (pcppBoolCubeEquiv n w))) = 1 := by
  classical
  rw [quadraticInputConsistencyFunctionTester_acceptanceProbability,
    affineConsistencyFunctionTester_acceptanceProbability,
    f₂CubeProofFunction_quadraticLinearProofTable,
    quadraticLinearProofFunction_encodeHomogeneousQuadraticProof]
  calc
    (𝔼 i : Fin n,
        affineCoordinateCorrectionProbability
          (fun x ↦ signEncode (f₂DotProduct (pcppBoolCubeEquiv n w) x))
          i (w i)) = 𝔼 _i : Fin n, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro i _
      rw [affineCoordinateCorrectionProbability, uniformProbability]
      calc
        (𝔼 y : F₂Cube n,
            if localCorrection (f₂SignCharacter (pcppBoolCubeEquiv n w))
                (f₂StandardBasis i) y = pcppBoolSignEquiv (w i)
            then (1 : ℝ) else 0) = 𝔼 _y : F₂Cube n, (1 : ℝ) := by
          apply Finset.expect_congr rfl
          intro y _
          rw [localCorrection_f₂SignCharacter,
            f₂SignCharacter_standardBasis,
            pcppBoolSignEquiv_eq_signEncode, pcppBoolCubeEquiv_apply]
          simp
        _ = 1 := Fintype.expect_const 1
    _ = 1 := Fintype.expect_const 1

/-! ### The four-query PCPP verifier -/

/-- The pair, simultaneous-equation, and input-consistency branches of Exercise 7.18(d). -/
noncomputable def homogeneousQuadraticProofFunctionTester
    (L : HomogeneousQuadraticSystem n) [NeZero n] :
    NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))) Bool 4 :=
  uniformMixtureFunctionTester (by norm_num : 0 < 3)
    ![quadraticPairProofFunctionTester n,
      quadraticSystemProofFunctionTester L,
      quadraticInputConsistencyFunctionTester n]

/-- The exact length-`2^n + 2^(n²)`, four-query system for a homogeneous quadratic
equation system. -/
noncomputable def homogeneousQuadraticPCPPSystem
    (L : HomogeneousQuadraticSystem n) [NeZero n] :
    PCPPSystem Bool n (2 ^ n + 2 ^ (n * n)) 4 where
  verifier := homogeneousQuadraticProofFunctionTester L

/-- The PCPP verifier acceptance is the arithmetic mean of its three branches. -/
theorem homogeneousQuadraticPCPPSystem_acceptanceProbability
    (L : HomogeneousQuadraticSystem n) [NeZero n]
    (w : Fin n → Bool)
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool) :
    (homogeneousQuadraticPCPPSystem L).acceptanceProbability w proof =
      ((quadraticPairProofFunctionTester n).acceptanceProbability
          (inputProofWord w proof) +
        (quadraticSystemProofFunctionTester L).acceptanceProbability
          (inputProofWord w proof) +
        (quadraticInputConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof)) / 3 := by
  rw [PCPPSystem.acceptanceProbability, homogeneousQuadraticPCPPSystem,
    homogeneousQuadraticProofFunctionTester,
    uniformMixtureFunctionTester_acceptanceProbability,
    Fintype.expect_eq_sum_div_card]
  simp [Fin.sum_univ_three]

/-- A genuine solution's two canonical character tables pass the pair branch perfectly. -/
theorem quadraticPairProofFunctionTester_complete
    (w : Fin n → Bool) :
    (quadraticPairProofFunctionTester n).acceptanceProbability
        (inputProofWord w
          (encodeHomogeneousQuadraticProof (pcppBoolCubeEquiv n w))) = 1 := by
  rw [quadraticPairProofFunctionTester_acceptanceProbability,
    quadraticLinearProofFunction_encodeHomogeneousQuadraticProof,
    quadraticMatrixProofFunction_encodeHomogeneousQuadraticProof]
  exact quadraticCharacterPairTester_complete _ _
    ⟨pcppBoolCubeEquiv n w, rfl, rfl⟩

/-- A genuine solution's rank-one matrix character passes every simultaneous equation. -/
theorem quadraticSystemProofFunctionTester_complete
    (L : HomogeneousQuadraticSystem n) (w : Fin n → Bool)
    (hw : IsBoolHomogeneousQuadraticSystem L w) :
    (quadraticSystemProofFunctionTester L).acceptanceProbability
        (inputProofWord w
          (encodeHomogeneousQuadraticProof (pcppBoolCubeEquiv n w))) = 1 := by
  rw [quadraticSystemProofFunctionTester_acceptanceProbability,
    quadraticMatrixProofFunction_encodeHomogeneousQuadraticProof]
  simp_rw [binaryMatrixCharacter_unflattenBinaryMatrix]
  exact linearizedQuadraticSystemCharacterTester_complete L
    (flattenBinaryMatrix (rankOneSelfMatrix (pcppBoolCubeEquiv n w)))
    ((satisfiesLinearized_rankOne_iff L (pcppBoolCubeEquiv n w)).2 hw)

/-- The exact proof encoding gives perfect completeness for the three-branch verifier. -/
theorem homogeneousQuadraticPCPPSystem_complete
    (L : HomogeneousQuadraticSystem n) [NeZero n]
    (w : Fin n → Bool) (hw : IsBoolHomogeneousQuadraticSystem L w) :
    (homogeneousQuadraticPCPPSystem L).acceptanceProbability w
        (encodeHomogeneousQuadraticProof (pcppBoolCubeEquiv n w)) = 1 := by
  rw [homogeneousQuadraticPCPPSystem_acceptanceProbability,
    quadraticPairProofFunctionTester_complete,
    quadraticSystemProofFunctionTester_complete L w hw,
    quadraticInputConsistencyFunctionTester_complete]
  norm_num

/-- A fixed positive universal rejection rate for the three-branch PCPP. -/
noncomputable def homogeneousQuadraticPCPPRejectionRate : ℝ := 1 / 100000

/-- High overall acceptance gives the same quantitative lower bound for each of the three
branches. -/
theorem homogeneousQuadraticPCPPSystem_component_acceptanceProbability_ge
    (L : HomogeneousQuadraticSystem n) [NeZero n]
    (ε : ℝ) (w : Fin n → Bool)
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool)
    (haccept : 1 - homogeneousQuadraticPCPPRejectionRate * ε ≤
      (homogeneousQuadraticPCPPSystem L).acceptanceProbability w proof) :
    1 - (3 / 100000 : ℝ) * ε ≤
        (quadraticPairProofFunctionTester n).acceptanceProbability
          (inputProofWord w proof) ∧
      1 - (3 / 100000 : ℝ) * ε ≤
        (quadraticSystemProofFunctionTester L).acceptanceProbability
          (inputProofWord w proof) ∧
      1 - (3 / 100000 : ℝ) * ε ≤
        (quadraticInputConsistencyFunctionTester n).acceptanceProbability
          (inputProofWord w proof) := by
  let tests : Fin 3 → NonadaptiveFunctionTester
      (Sum (Fin n) (Fin (2 ^ n + 2 ^ (n * n)))) Bool 4 :=
    ![quadraticPairProofFunctionTester n,
      quadraticSystemProofFunctionTester L,
      quadraticInputConsistencyFunctionTester n]
  rw [PCPPSystem.acceptanceProbability, homogeneousQuadraticPCPPSystem] at haccept
  have hoverall :
      1 - ((3 / 100000 : ℝ) / (3 : ℕ)) * ε ≤
        (homogeneousQuadraticProofFunctionTester L).acceptanceProbability
          (inputProofWord w proof) := by
    norm_num [homogeneousQuadraticPCPPRejectionRate] at haccept ⊢
    exact haccept
  have hcomponent := component_acceptanceProbability_ge_of_uniformMixture_ge
    (by norm_num : 0 < 3) tests (inputProofWord w proof)
      (3 / 100000 : ℝ) ε (by
        simpa [homogeneousQuadraticProofFunctionTester, tests] using hoverall)
  exact ⟨by simpa [tests] using hcomponent (0 : Fin 3),
    by simpa [tests] using hcomponent (1 : Fin 3),
    by simpa [tests] using hcomponent (2 : Fin 3)⟩

/-- High PCPP acceptance publicly exposes the satisfying frequency recovered jointly from the
two character tables.  This is the quantitative intermediate used by PCPP composition. -/
theorem homogeneousQuadraticPCPPSystem_character_witness_of_acceptanceProbability_ge
    (L : HomogeneousQuadraticSystem n) [NeZero n]
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Bool)
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool)
    (haccept : 1 - homogeneousQuadraticPCPPRejectionRate * ε ≤
      (homogeneousQuadraticPCPPSystem L).acceptanceProbability w proof) :
    ∃ γ : F₂Cube n,
      SatisfiesHomogeneousQuadraticSystem L γ ∧
        IsClose ((3 / 1000 : ℝ) * ε)
          (quadraticLinearProofFunction proof)
          (fun x ↦ f₂DotProduct γ x) ∧
        IsClose ((3 / 1000 : ℝ) * ε)
          (quadraticMatrixProofFunction proof)
          (binaryMatrixCharacter (rankOneSelfMatrix γ)) := by
  classical
  obtain ⟨hpair, hsystem, _hconsistency⟩ :=
    homogeneousQuadraticPCPPSystem_component_acceptanceProbability_ge
      L ε w proof haccept
  rw [quadraticPairProofFunctionTester_acceptanceProbability] at hpair
  have hpairScaled :
      1 - quadraticCharacterPairRejectionRate * ((3 / 1000 : ℝ) * ε) ≤
        (quadraticCharacterPairTester n).acceptanceProbability
          (quadraticCharacterOracle (quadraticLinearProofFunction proof)
            (quadraticMatrixProofFunction proof)) := by
    norm_num [quadraticCharacterPairRejectionRate] at hpair ⊢
    linarith
  have hpairRange : (3 / 1000 : ℝ) * ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hε.1, hε.2]
  obtain ⟨γ, hlinearClose, hmatrixClose⟩ :=
    quadraticCharacterPairTester_close_of_acceptanceProbability_ge
      ((3 / 1000 : ℝ) * ε) hpairRange
      (quadraticLinearProofFunction proof)
      (quadraticMatrixProofFunction proof) hpairScaled
  rw [quadraticSystemProofFunctionTester_acceptanceProbability] at hsystem
  have hsystemScaled :
      1 - (1 / 2 : ℝ) * ((3 / 50000 : ℝ) * ε) ≤
        (linearizedQuadraticSystemCharacterTester L).acceptanceProbability
          (fun x ↦
            quadraticMatrixProofFunction proof (unflattenBinaryMatrix x)) := by
    norm_num at hsystem ⊢
    linarith
  have hsystemRange : (3 / 50000 : ℝ) * ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [hε.1, hε.2]
  obtain ⟨a, ha, hflatClose⟩ :=
    linearizedQuadraticSystemCharacterTester_close_of_acceptanceProbability_ge
      L ((3 / 50000 : ℝ) * ε) hsystemRange
      (fun x ↦ quadraticMatrixProofFunction proof (unflattenBinaryMatrix x))
      hsystemScaled
  let A : Matrix (Fin n) (Fin n) 𝔽₂ := unflattenBinaryMatrix a
  have hmatrixAClose :
      relativeHammingDist (quadraticMatrixProofFunction proof)
          (binaryMatrixCharacter A) ≤ (3 / 50000 : ℝ) * ε := by
    unfold IsClose at hflatClose
    rw [← relativeHammingDist_unflattenBinaryMatrix]
    simpa [A, binaryMatrixCharacter_unflattenBinaryMatrix] using hflatClose
  unfold IsClose at hmatrixClose
  have hA : A = rankOneSelfMatrix γ := by
    by_contra hne
    have htriangle := relativeHammingDist_triangle_left
      (binaryMatrixCharacter A)
      (binaryMatrixCharacter (rankOneSelfMatrix γ))
      (quadraticMatrixProofFunction proof)
    rw [relativeHammingDist_binaryMatrixCharacter_eq, if_neg hne] at htriangle
    nlinarith [hmatrixAClose, hmatrixClose, hε.2]
  have haRank : a = flattenBinaryMatrix (rankOneSelfMatrix γ) := by
    calc
      a = flattenBinaryMatrix A :=
        (flattenBinaryMatrix_unflattenBinaryMatrix a).symm
      _ = flattenBinaryMatrix (rankOneSelfMatrix γ) := congrArg _ hA
  rw [haRank] at ha
  have hsolution : SatisfiesHomogeneousQuadraticSystem L γ :=
    (satisfiesLinearized_rankOne_iff L γ).1 ha
  refine ⟨γ, hsolution, hlinearClose, ?_⟩
  unfold IsClose
  exact hmatrixClose

/-- A nearby decoded linear table locally corrects every coordinate of its recovered frequency. -/
theorem quadraticLinearProof_localCorrectionProbability_ge
    [NeZero n]
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool)
    (γ : F₂Cube n) (δ : ℝ)
    (hclose : IsClose δ (quadraticLinearProofFunction proof)
      (fun x ↦ f₂DotProduct γ x)) (i : Fin n) :
    1 - 2 * δ ≤
      affineCoordinateCorrectionProbability
        (f₂CubeProofFunction (quadraticLinearProofTable proof)) i
        (((pcppBoolCubeEquiv n).symm γ) i) := by
  let w₀ : Fin n → Bool := (pcppBoolCubeEquiv n).symm γ
  apply affineCoordinateCorrectionProbability_ge
    (f₂CubeProofFunction (quadraticLinearProofTable proof)) w₀ i δ
  rw [f₂CubeProofFunction_quadraticLinearProofTable]
  change relativeHammingDist
      (fun x ↦ signEncode (quadraticLinearProofFunction proof x))
      (fun x ↦ signEncode (f₂DotProduct (pcppBoolCubeEquiv n w₀) x)) ≤ δ
  rw [relativeHammingDist_signEncode]
  unfold IsClose at hclose
  simpa [w₀] using hclose

/-- High acceptance forces the alleged input to be close to the satisfying frequency recovered
from the linear truth table, without losing a factor depending on the input length. -/
theorem homogeneousQuadraticPCPPSystem_close_of_acceptanceProbability_ge
    (L : HomogeneousQuadraticSystem n) [NeZero n]
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin n → Bool)
    (proof : Fin (2 ^ n + 2 ^ (n * n)) → Bool)
    (haccept : 1 - homogeneousQuadraticPCPPRejectionRate * ε ≤
      (homogeneousQuadraticPCPPSystem L).acceptanceProbability w proof) :
    IsCloseToProperty ε w (IsBoolHomogeneousQuadraticSystem L) := by
  classical
  obtain ⟨γ, hγ, hlinearClose, _hmatrixClose⟩ :=
    homogeneousQuadraticPCPPSystem_character_witness_of_acceptanceProbability_ge
      L ε hε w proof haccept
  let w₀ : Fin n → Bool := (pcppBoolCubeEquiv n).symm γ
  have hw₀ : IsBoolHomogeneousQuadraticSystem L w₀ := by
    change SatisfiesHomogeneousQuadraticSystem L (pcppBoolCubeEquiv n w₀)
    simpa [w₀] using hγ
  have hcorrect (i : Fin n) :
      1 / 2 ≤ affineCoordinateCorrectionProbability
        (f₂CubeProofFunction (quadraticLinearProofTable proof)) i (w₀ i) := by
    have hlocal := quadraticLinearProof_localCorrectionProbability_ge
      proof γ ((3 / 1000 : ℝ) * ε) hlinearClose i
    simpa [w₀] using (show (1 / 2 : ℝ) ≤
        affineCoordinateCorrectionProbability
          (f₂CubeProofFunction (quadraticLinearProofTable proof)) i
          (((pcppBoolCubeEquiv n).symm γ) i) by
      nlinarith [hlocal, hε.2])
  have hinputDistance :=
    half_relativeHammingDist_le_affineConsistency_rejection
      (f₂CubeProofFunction (quadraticLinearProofTable proof))
      (quadraticLinearProofTable proof) rfl w w₀ hcorrect
  obtain ⟨_pairAcceptance, _systemAcceptance, hconsistency⟩ :=
    homogeneousQuadraticPCPPSystem_component_acceptanceProbability_ge
      L ε w proof haccept
  rw [quadraticInputConsistencyFunctionTester_acceptanceProbability] at hconsistency
  have hrejection :
      1 - (affineConsistencyFunctionTester n).acceptanceProbability
        (inputProofWord w (quadraticLinearProofTable proof)) ≤
          (3 / 100000 : ℝ) * ε := by
    linarith
  refine ⟨w₀, hw₀, ?_⟩
  unfold IsClose
  nlinarith [hinputDistance.trans hrejection, hε.1]

/-- Exercise 7.18(d): every finite homogeneous quadratic system has a four-query PCPP with
the displayed exact proof length and a positive universal rejection rate. -/
theorem homogeneousQuadraticPCPPSystem_isPCPP
    (L : HomogeneousQuadraticSystem n) [NeZero n] :
    IsPCPP (homogeneousQuadraticPCPPSystem L)
      (IsBoolHomogeneousQuadraticSystem L)
      homogeneousQuadraticPCPPRejectionRate := by
  apply isPCPP_of_exists_close_of_acceptanceProbability_ge
  · norm_num [homogeneousQuadraticPCPPRejectionRate]
  · intro w hw
    exact ⟨encodeHomogeneousQuadraticProof (pcppBoolCubeEquiv n w),
      homogeneousQuadraticPCPPSystem_complete L w hw⟩
  · exact homogeneousQuadraticPCPPSystem_close_of_acceptanceProbability_ge L

/-- The exact semantic PCPP description of Exercise 7.18(d). -/
noncomputable def homogeneousQuadraticPCPPDescription
    (L : HomogeneousQuadraticSystem n) [NeZero n] :
    PCPPDescription n (IsBoolHomogeneousQuadraticSystem L) where
  proofLength := 2 ^ n + 2 ^ (n * n)
  queryCount := 4
  system := homogeneousQuadraticPCPPSystem L
  rejectionRate := homogeneousQuadraticPCPPRejectionRate
  isPCPP := homogeneousQuadraticPCPPSystem_isPCPP L

/-- The Boolean zero-dimensional endpoint is likewise either the universal or the empty
property. -/
theorem isBoolHomogeneousQuadraticSystem_zero_universal_or_empty
    (L : HomogeneousQuadraticSystem 0) :
    (∀ w, IsBoolHomogeneousQuadraticSystem L w) ∨
      (∀ w, ¬IsBoolHomogeneousQuadraticSystem L w) := by
  rcases homogeneousQuadraticSystem_zero_universal_or_empty L with h | h
  · exact Or.inl fun w ↦ h (pcppBoolCubeEquiv 0 w)
  · exact Or.inr fun w hw ↦ h (pcppBoolCubeEquiv 0 w) hw

/-- Exercise 7.18(d) in every dimension: dimension zero is classified explicitly, while every
positive dimension has the exact four-query PCPP description above. -/
theorem homogeneousQuadraticPCPPDescription_or_zero
    {n : ℕ} (L : HomogeneousQuadraticSystem n) :
    (n = 0 ∧
      ((∀ w, IsBoolHomogeneousQuadraticSystem L w) ∨
        (∀ w, ¬IsBoolHomogeneousQuadraticSystem L w))) ∨
      ∃ h : NeZero n,
        Nonempty (@PCPPDescription n h (IsBoolHomogeneousQuadraticSystem L)) := by
  by_cases hn : n = 0
  · left
    subst n
    exact ⟨rfl, isBoolHomogeneousQuadraticSystem_zero_universal_or_empty L⟩
  · right
    let h : NeZero n := ⟨hn⟩
    exact ⟨h, ⟨@homogeneousQuadraticPCPPDescription n L h⟩⟩

end FABL
