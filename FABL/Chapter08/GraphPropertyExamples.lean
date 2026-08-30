/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import FABL.Chapter08.BiasedAnalysis

/-!
# Standard finite graph-property examples

Book item: Example 8.47.

This module completes the graph-property examples omitted from the basic encoded-graph module:
connectivity, three-colorability, non-three-colorability, and containment of a clique of a fixed
size.  The predicates are stated directly on the finite edge encoding and transported explicitly
under vertex permutations.
-/

open Finset Set Function
open scoped BigOperators BooleanCube

@[expose] public section

namespace FABL

/-- Adjacency in an encoded graph, expressed through the unique two-vertex edge containing a
distinct pair. -/
def EncodedGraphAdjacent {v : ℕ} (G : EncodedGraph v) (u w : Fin v) : Prop :=
  u ≠ w ∧ ∃ e : GraphEdge v, G e = true ∧ u ∈ e.1 ∧ w ∈ e.1

/-- Vertex relabeling preserves encoded adjacency. -/
theorem encodedGraphAdjacent_permute_iff {v : ℕ}
    (σ : Equiv.Perm (Fin v)) (G : EncodedGraph v) (u w : Fin v) :
    EncodedGraphAdjacent (permuteEncodedGraph σ G) (σ u) (σ w) ↔
      EncodedGraphAdjacent G u w := by
  constructor
  · rintro ⟨huw, e, heG, hu, hw⟩
    refine ⟨fun h ↦ huw (congrArg σ h), (graphEdgePermEquiv σ).symm e, heG, ?_, ?_⟩
    · simpa [graphEdgePermEquiv] using hu
    · simpa [graphEdgePermEquiv] using hw
  · rintro ⟨huw, e, heG, hu, hw⟩
    refine ⟨σ.injective.ne huw, graphEdgePermEquiv σ e, ?_, ?_, ?_⟩
    · simpa [permuteEncodedGraph]
    · simpa [graphEdgePermEquiv] using hu
    · simpa [graphEdgePermEquiv] using hw

/-- Adding edges preserves adjacency. -/
theorem EncodedGraphAdjacent.mono {v : ℕ} {G H : EncodedGraph v}
    (hGH : EncodedGraphLE G H) {u w : Fin v}
    (h : EncodedGraphAdjacent G u w) : EncodedGraphAdjacent H u w := by
  rcases h with ⟨huw, e, he, hu, hw⟩
  exact ⟨huw, e, hGH e he, hu, hw⟩

/-- Connectivity is reachability in the reflexive-transitive closure of encoded adjacency. -/
def EncodedGraphConnected {v : ℕ} (G : EncodedGraph v) : Prop :=
  ∀ u w, Relation.ReflTransGen (EncodedGraphAdjacent G) u w

/-- Connectivity is invariant under vertex relabeling. -/
theorem encodedGraphConnected_permute_iff {v : ℕ}
    (σ : Equiv.Perm (Fin v)) (G : EncodedGraph v) :
    EncodedGraphConnected (permuteEncodedGraph σ G) ↔ EncodedGraphConnected G := by
  constructor
  · intro h u w
    have hpath := h (σ u) (σ w)
    have hlift := hpath.lift σ.symm fun a b hab ↦ by
      simpa using (encodedGraphAdjacent_permute_iff σ G (σ.symm a) (σ.symm b)).mp
        (by simpa using hab)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using hlift
  · intro h u w
    have hpath := h (σ.symm u) (σ.symm w)
    have hlift := hpath.lift σ fun a b hab ↦ by
      exact (encodedGraphAdjacent_permute_iff σ G a b).mpr hab
    simpa only [Function.onFun, Equiv.apply_symm_apply] using hlift

/-- Adding edges preserves connectivity. -/
theorem EncodedGraphConnected.mono {v : ℕ} {G H : EncodedGraph v}
    (hGH : EncodedGraphLE G H) (hG : EncodedGraphConnected G) :
    EncodedGraphConnected H := by
  intro u w
  induction hG u w with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      exact Relation.ReflTransGen.tail ih (hbc.mono hGH)

/-- An encoded graph is `q`-colorable when adjacent vertices receive distinct colors in `Fin q`. -/
def EncodedGraphColorable {v q : ℕ} (G : EncodedGraph v) : Prop :=
  ∃ c : Fin v → Fin q, ∀ ⦃u w⦄, EncodedGraphAdjacent G u w → c u ≠ c w

/-- Colorability is invariant under vertex relabeling. -/
theorem encodedGraphColorable_permute_iff {v q : ℕ}
    (σ : Equiv.Perm (Fin v)) (G : EncodedGraph v) :
    EncodedGraphColorable (q := q) (permuteEncodedGraph σ G) ↔
      EncodedGraphColorable (q := q) G := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun u ↦ c (σ u), ?_⟩
    intro u w huw
    exact hc ((encodedGraphAdjacent_permute_iff σ G u w).mpr huw)
  · rintro ⟨c, hc⟩
    refine ⟨fun u ↦ c (σ.symm u), ?_⟩
    intro u w huw
    apply hc
    have := (encodedGraphAdjacent_permute_iff σ G (σ.symm u) (σ.symm w)).mp
      (by simpa using huw)
    simpa using this

/-- A coloring of a supergraph colors every encoded subgraph. -/
theorem EncodedGraphColorable.anti {v q : ℕ} {G H : EncodedGraph v}
    (hGH : EncodedGraphLE G H) (hH : EncodedGraphColorable (q := q) H) :
    EncodedGraphColorable (q := q) G := by
  rcases hH with ⟨c, hc⟩
  exact ⟨c, fun _ _ h ↦ hc (h.mono hGH)⟩

/-- An encoded graph contains a `k`-clique when some `k` vertices are pairwise adjacent. -/
def EncodedGraphContainsClique {v : ℕ} (k : ℕ) (G : EncodedGraph v) : Prop :=
  ∃ S : Finset (Fin v), S.card = k ∧
    ∀ ⦃u⦄, u ∈ S → ∀ ⦃w⦄, w ∈ S → u ≠ w → EncodedGraphAdjacent G u w

/-- Fixed-size clique containment is invariant under vertex relabeling. -/
theorem encodedGraphContainsClique_permute_iff {v : ℕ}
    (σ : Equiv.Perm (Fin v)) (k : ℕ) (G : EncodedGraph v) :
    EncodedGraphContainsClique k (permuteEncodedGraph σ G) ↔
      EncodedGraphContainsClique k G := by
  constructor
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.map σ.symm.toEmbedding, by simp [hcard], ?_⟩
    intro u hu w hw huw
    simp only [Finset.mem_map] at hu hw
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hw with ⟨w0, hw0, rfl⟩
    have hne0 : u0 ≠ w0 := fun h ↦ huw (congrArg σ.symm h)
    have hadj := hS hu0 hw0 hne0
    exact (encodedGraphAdjacent_permute_iff σ G (σ.symm u0) (σ.symm w0)).mp
      (by simpa using hadj)
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.map σ.toEmbedding, by simp [hcard], ?_⟩
    intro u hu w hw huw
    simp only [Finset.mem_map] at hu hw
    rcases hu with ⟨u0, hu0, rfl⟩
    rcases hw with ⟨w0, hw0, rfl⟩
    have hne0 : u0 ≠ w0 := fun h ↦ huw (congrArg σ h)
    exact (encodedGraphAdjacent_permute_iff σ G u0 w0).mpr
      (hS hu0 hw0 hne0)

/-- Adding edges preserves fixed-size clique containment. -/
theorem EncodedGraphContainsClique.mono {v k : ℕ} {G H : EncodedGraph v}
    (hGH : EncodedGraphLE G H) (hG : EncodedGraphContainsClique k G) :
    EncodedGraphContainsClique k H := by
  rcases hG with ⟨S, hcard, hS⟩
  exact ⟨S, hcard, fun _ hu _ hw huw ↦ (hS hu hw huw).mono hGH⟩

/-- Example 8.47's connectivity predicate as a Boolean graph property. -/
noncomputable def connectivityGraphProperty {v : ℕ} (G : EncodedGraph v) : Bool := by
  classical
  exact decide (EncodedGraphConnected G)

/-- Connectivity is a graph property. -/
theorem connectivity_isGraphProperty (v : ℕ) :
    IsGraphProperty (@connectivityGraphProperty v) := by
  classical
  intro σ G
  simp only [connectivityGraphProperty]
  exact Bool.decide_congr (encodedGraphConnected_permute_iff σ G)

/-- Connectivity is monotone under edge addition. -/
theorem connectivity_isMonotoneGraphProperty (v : ℕ) :
    IsMonotoneGraphProperty (@connectivityGraphProperty v) := by
  classical
  intro G H hGH hG
  simp only [connectivityGraphProperty, decide_eq_true_eq] at hG ⊢
  exact hG.mono hGH

/-- Example 8.47's three-colorability predicate. -/
noncomputable def threeColorableGraphProperty {v : ℕ} (G : EncodedGraph v) : Bool := by
  classical
  exact decide (EncodedGraphColorable (q := 3) G)

/-- Three-colorability is a graph property. -/
theorem threeColorable_isGraphProperty (v : ℕ) :
    IsGraphProperty (@threeColorableGraphProperty v) := by
  classical
  intro σ G
  simp only [threeColorableGraphProperty]
  exact Bool.decide_congr (encodedGraphColorable_permute_iff σ G)

/-- The negation of three-colorability as a Boolean graph predicate. -/
noncomputable def notThreeColorableGraphProperty {v : ℕ} (G : EncodedGraph v) : Bool := by
  classical
  exact decide (¬ EncodedGraphColorable (q := 3) G)

/-- Non-three-colorability is a graph property. -/
theorem notThreeColorable_isGraphProperty (v : ℕ) :
    IsGraphProperty (@notThreeColorableGraphProperty v) := by
  classical
  intro σ G
  simp only [notThreeColorableGraphProperty]
  exact Bool.decide_congr (not_congr (encodedGraphColorable_permute_iff σ G))

/-- Non-three-colorability is monotone under edge addition. -/
theorem notThreeColorable_isMonotoneGraphProperty (v : ℕ) :
    IsMonotoneGraphProperty (@notThreeColorableGraphProperty v) := by
  classical
  intro G H hGH hG
  simp only [notThreeColorableGraphProperty, decide_eq_true_eq] at hG ⊢
  exact fun hH ↦ hG (hH.anti hGH)

/-- Example 8.47's fixed-size clique-containment predicate. -/
noncomputable def containsCliqueGraphProperty {v : ℕ} (k : ℕ)
    (G : EncodedGraph v) : Bool := by
  classical
  exact decide (EncodedGraphContainsClique k G)

/-- Fixed-size clique containment is a graph property. -/
theorem containsClique_isGraphProperty (v k : ℕ) :
    IsGraphProperty (containsCliqueGraphProperty (v := v) k) := by
  classical
  intro σ G
  simp only [containsCliqueGraphProperty]
  exact Bool.decide_congr (encodedGraphContainsClique_permute_iff σ k G)

/-- Fixed-size clique containment is monotone under edge addition. -/
theorem containsClique_isMonotoneGraphProperty (v k : ℕ) :
    IsMonotoneGraphProperty (containsCliqueGraphProperty (v := v) k) := by
  classical
  intro G H hGH hG
  simp only [containsCliqueGraphProperty, decide_eq_true_eq] at hG ⊢
  exact hG.mono hGH

end FABL
