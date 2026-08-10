/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.Complexity
public import FABL.Chapter07.HastadTests
public import FABL.Chapter07.HastadThreeSat
public import FABL.Chapter02.NoiseStability.FourierSquareConvexity
public import FABL.Chapter02.SocialChoiceFunctions.Definitions
public import FABL.Chapter04.RandomRestrictions
public import FABL.Chapter06.Pseudorandomness.StableInfluences

/-!
# The Unique Games long-code reduction

Book items: Exercises 7.27, 7.30, 7.31, Theorem 7.40, and Corollaries 7.43--7.44.

Unique Games constraints use permutations of `Fin q`, and their two-variable scopes are
injective.  The finite component algorithm and the analytic long-code reduction are pure.  Every
polynomial-time or hardness conclusion is exposed only through an explicitly supplied binary
encoding and CSLib machine witness.
-/

open Finset Function Set
open scoped BigOperators BooleanCube ENNReal NNReal

@[expose] public section

namespace FABL

universe u v w z

/-! ## Exercise 7.26: ordinary-influence testers -/

/-- The ordinary-influence form of Definition 7.37 used in Exercise 7.26.  Its soundness
hypothesis is restricted to functions whose ordinary influences are all at most `ε`; the
randomized `[-1,1]` semantics and repeated-query convention are inherited unchanged. -/
structure IsDictatorVsNoInfluentialsTest
    (Ψ : Set SignPredicate) (α β : ℝ) (error : ℝ → ℝ)
    (T : (n : ℕ) → 0 < n → SignTester n) : Prop where
  /-- The allowed predicate set is finite. -/
  predicateSet_finite : Ψ.Finite
  /-- The lower distinguishing parameter is positive. -/
  alpha_pos : 0 < α
  /-- The distinguishing gap is nontrivial. -/
  alpha_lt_beta : α < β
  /-- Acceptance targets are probabilities. -/
  beta_le_one : β ≤ 1
  /-- The error function maps `[0,1]` to `[0,1]`. -/
  error_mem_Icc : ∀ ε ∈ Set.Icc (0 : ℝ) 1, error ε ∈ Set.Icc (0 : ℝ) 1
  /-- The soundness error tends to zero with the influence threshold. -/
  error_tendsto_zero :
    Filter.Tendsto error (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)
  /-- Every check uses an allowed predicate. -/
  usesPredicates : ∀ n hn, (T n hn).UsesPredicates Ψ
  /-- Every dictator is accepted with probability at least `β`. -/
  dictator_complete : ∀ n hn (i : Fin n),
    β ≤ (T n hn).acceptanceProbability
      (BoundedCubeFunction.ofBoolean (dictator i))
  /-- Functions with no `ε`-influential coordinate have acceptance at most `α + error ε`. -/
  noInfluentials_sound : ∀ n hn (ε : ℝ), ε ∈ Set.Icc (0 : ℝ) 1 →
    ∀ f : BoundedCubeFunction n,
      HasSmallInfluences ε f.toFun →
        (T n hn).acceptanceProbability f ≤ α + error ε

/-- Exercise 7.26's direct tester transfer: a no-notables tester is also sound under the
stronger premise that all ordinary influences are small. -/
theorem IsDictatorVsNoNotablesTest.toNoInfluentials
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoNotablesTest Ψ α β error T) :
    IsDictatorVsNoInfluentialsTest Ψ α β error T where
  predicateSet_finite := hTest.predicateSet_finite
  alpha_pos := hTest.alpha_pos
  alpha_lt_beta := hTest.alpha_lt_beta
  beta_le_one := hTest.beta_le_one
  error_mem_Icc := hTest.error_mem_Icc
  error_tendsto_zero := hTest.error_tendsto_zero
  usesPredicates := hTest.usesPredicates
  dictator_complete := hTest.dictator_complete
  noInfluentials_sound n hn ε hε f hsmall :=
    hTest.noNotables_sound n hn ε hε f
      (hsmall.hasSmallStableInfluences hε)

/-! ## Exercise 7.27: finite Unique Games -/

/-- The family of all Unique Games predicates on the alphabet `Fin q`.  A permutation `π`
accepts the ordered pair `(a,b)` exactly when `π b = a`. -/
def uniqueGamesTemplate (q : ℕ) : CSPTemplate (Fin q) where
  Predicate := Equiv.Perm (Fin q)
  arity _ := 2
  eval π values := decide (π (values 1) = values 0)

/-- The injective ordered scope with first endpoint `u` and second endpoint `v`. -/
def binaryInjectiveScope {V : Type u} (u v : V) (hne : u ≠ v) : Fin 2 ↪ V where
  toFun i := Fin.cases u (fun _ ↦ v) i
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one] at hij
      exact (hne hij).elim
    · simp only [Nat.reduceAdd, Fin.zero_eta, Fin.isValue, Fin.mk_one] at hij
      exact (hne hij.symm).elim
    · rfl

@[simp] theorem binaryInjectiveScope_zero {V : Type u} (u v : V) (hne : u ≠ v) :
    binaryInjectiveScope u v hne 0 = u := rfl

@[simp] theorem binaryInjectiveScope_one {V : Type u} (u v : V) (hne : u ≠ v) :
    binaryInjectiveScope u v hne 1 = v := rfl

set_option linter.checkUnivs false in
/-- A finite Unique Games instance with nonempty constraint multiset and no isolated declared
vertices.  The constraint equation is `π(label target) = label source`. -/
structure FiniteUniqueGame (q : ℕ) where
  /-- Variables of the instance. -/
  Vertex : Type u
  /-- The variable set is finite. -/
  [vertexFintype : Fintype Vertex]
  /-- There is at least one variable. -/
  [vertexNonempty : Nonempty Vertex]
  /-- Constraint occurrences; distinct occurrences may carry identical data. -/
  Edge : Type v
  /-- The constraint-occurrence set is finite. -/
  [edgeFintype : Fintype Edge]
  /-- The instance has at least one constraint. -/
  [edgeNonempty : Nonempty Edge]
  /-- First endpoint of a constraint. -/
  source : Edge → Vertex
  /-- Second endpoint of a constraint. -/
  target : Edge → Vertex
  /-- Unique Games constraints contain two distinct variables. -/
  endpoints_ne : ∀ edge, source edge ≠ target edge
  /-- Bijection decorating a constraint. -/
  permutation : Edge → Equiv.Perm (Fin q)
  /-- Every declared variable participates in a constraint. -/
  participates : ∀ vertex, ∃ edge, source edge = vertex ∨ target edge = vertex

attribute [instance] FiniteUniqueGame.vertexFintype FiniteUniqueGame.vertexNonempty
  FiniteUniqueGame.edgeFintype FiniteUniqueGame.edgeNonempty

namespace FiniteUniqueGame

variable {q : ℕ} (G : FiniteUniqueGame q)

/-- The CSP constraint corresponding to one Unique Games edge. -/
def constraint (edge : G.Edge) : CSPConstraint (uniqueGamesTemplate q) G.Vertex where
  predicate := G.permutation edge
  scope := binaryInjectiveScope (G.source edge) (G.target edge) (G.endpoints_ne edge)

@[simp] theorem constraint_satisfied_iff (edge : G.Edge) (label : G.Vertex → Fin q) :
    (G.constraint edge).Satisfied label ↔
      G.permutation edge (label (G.target edge)) = label (G.source edge) := by
  change decide (G.permutation edge (label (G.target edge)) =
    label (G.source edge)) = true ↔ _
  simp

/-- The specialized finite instance as a genuine `CSPInstance`; edge occurrences retain their
multiplicity and the no-isolated-variable invariant is preserved. -/
def toCSPInstance : CSPInstance (uniqueGamesTemplate q) G.Vertex where
  constraints := (Finset.univ : Finset G.Edge).1.map G.constraint
  constraints_nonempty := by
    obtain ⟨edge⟩ := G.edgeNonempty
    intro h
    have : G.constraint edge ∈ (Finset.univ : Finset G.Edge).1.map G.constraint :=
      Multiset.mem_map.mpr ⟨edge, by simp, rfl⟩
    simp [h] at this
  participates := by
    intro vertex
    obtain ⟨edge, hedge | hedge⟩ := G.participates vertex
    · refine ⟨G.constraint edge, Multiset.mem_map.mpr ⟨edge, by simp, rfl⟩, ?_⟩
      change vertex ∈ Set.range
        (binaryInjectiveScope (G.source edge) (G.target edge) (G.endpoints_ne edge))
      exact ⟨(0 : Fin 2), by simp [hedge]⟩
    · refine ⟨G.constraint edge, Multiset.mem_map.mpr ⟨edge, by simp, rfl⟩, ?_⟩
      change vertex ∈ Set.range
        (binaryInjectiveScope (G.source edge) (G.target edge) (G.endpoints_ne edge))
      exact ⟨(1 : Fin 2), by simp [hedge]⟩

/-- A labeling satisfies every Unique Games constraint. -/
def FullySatisfied (label : G.Vertex → Fin q) : Prop :=
  ∀ edge, G.permutation edge (label (G.target edge)) = label (G.source edge)

/-- A finite Unique Games instance is satisfiable when it has a fully satisfying labeling. -/
def Satisfiable : Prop :=
  ∃ label : G.Vertex → Fin q, G.FullySatisfied label

theorem fullySatisfied_iff_csp (label : G.Vertex → Fin q) :
    G.FullySatisfied label ↔ G.toCSPInstance.FullySatisfied label := by
  constructor
  · intro h constraint hconstraint
    obtain ⟨edge, _, rfl⟩ := Multiset.mem_map.mp hconstraint
    exact (G.constraint_satisfied_iff edge label).2 (h edge)
  · intro h edge
    apply (G.constraint_satisfied_iff edge label).1
    exact h (G.constraint edge) (Multiset.mem_map.mpr ⟨edge, by simp, rfl⟩)

/-- The specialized semantic notion of satisfiability is exactly the generic CSP notion. -/
theorem satisfiable_iff_csp_satisfiable [Nonempty (Fin q)] :
    G.Satisfiable ↔ G.toCSPInstance.Satisfiable := by
  rw [CSPInstance.satisfiable_iff_exists_fullySatisfied]
  exact exists_congr fun label ↦ G.fullySatisfied_iff_csp label

/-- A path in the undirected constraint graph.  Its orientation records the label transport
permutation used by component propagation. -/
inductive Walk {q : ℕ} (G : FiniteUniqueGame.{u, v} q) :
    G.Vertex → G.Vertex → Type (max (u + 1) (v + 1))
  | nil (vertex : G.Vertex) : Walk G vertex vertex
  | forward (edge : G.Edge) : Walk G (G.source edge) (G.target edge)
  | backward (edge : G.Edge) : Walk G (G.target edge) (G.source edge)
  | trans {first middle last : G.Vertex} :
      Walk G first middle → Walk G middle last → Walk G first last

namespace Walk

/-- Reverse an undirected constraint-graph walk. -/
def reverse {first last : G.Vertex} : G.Walk first last → G.Walk last first
  | .nil vertex => .nil vertex
  | .forward edge => .backward edge
  | .backward edge => .forward edge
  | .trans first second => .trans second.reverse first.reverse

/-- Transport a label along a constraint-graph walk. -/
def transport {first last : G.Vertex} : G.Walk first last → Fin q → Fin q
  | .nil _, label => label
  | .forward edge, label => (G.permutation edge).symm label
  | .backward edge, label => G.permutation edge label
  | .trans first second, label => second.transport (first.transport label)

@[simp] theorem transport_nil (vertex : G.Vertex) (label : Fin q) :
    Walk.transport G (Walk.nil vertex) label = label := rfl

/-- A satisfying labeling is exactly transported by every constraint-graph walk. -/
theorem label_eq_transport {first last : G.Vertex} (walk : G.Walk first last)
    {label : G.Vertex → Fin q} (hlabel : G.FullySatisfied label) :
    label last = Walk.transport G walk (label first) := by
  induction walk with
  | nil => rfl
  | forward edge =>
      simpa [transport] using congrArg (G.permutation edge).symm (hlabel edge)
  | backward edge =>
      simpa [transport] using (hlabel edge).symm
  | trans first second ihFirst ihSecond =>
      rw [ihSecond, ihFirst]
      rfl

end Walk

/-- Two vertices lie in the same connected component when an undirected constraint-graph walk
joins them. -/
def Connected (first last : G.Vertex) : Prop :=
  Nonempty (G.Walk first last)

/-- Constraint-graph connectivity as a setoid. -/
def connectedSetoid : Setoid G.Vertex where
  r := G.Connected
  iseqv := {
    refl := fun vertex ↦ ⟨.nil vertex⟩
    symm := by
      intro first last h
      exact ⟨(Classical.choice h).reverse⟩
    trans := by
      intro first middle last h₁ h₂
      exact ⟨.trans (Classical.choice h₁) (Classical.choice h₂)⟩ }

/-- Connected components of the finite constraint graph. -/
abbrev ConnectedComponent := Quotient G.connectedSetoid

/-- Component containing a vertex. -/
def component (vertex : G.Vertex) : G.ConnectedComponent :=
  Quotient.mk G.connectedSetoid vertex

/-- A chosen representative of a finite connected component. -/
noncomputable def componentRoot (component : G.ConnectedComponent) : G.Vertex :=
  Quotient.out component

/-- A chosen walk from the representative of a vertex's component to that vertex. -/
noncomputable def componentPath (vertex : G.Vertex) :
    G.Walk (G.componentRoot (G.component vertex)) vertex :=
  Classical.choice (Quotient.exact (Quotient.out_eq (G.component vertex)))

/-- Propagate one chosen label per connected component to all vertices. -/
noncomputable def propagatedLabel
    (rootLabel : G.ConnectedComponent → Fin q) : G.Vertex → Fin q :=
  fun vertex ↦ Walk.transport G (G.componentPath vertex)
    (rootLabel (G.component vertex))

/-- A satisfying labeling is recovered by propagating its chosen component-root labels. -/
theorem propagatedLabel_eq_of_fullySatisfied
    {label : G.Vertex → Fin q} (hlabel : G.FullySatisfied label) :
    G.propagatedLabel (fun component ↦ label (G.componentRoot component)) = label := by
  funext vertex
  exact (Walk.label_eq_transport G (G.componentPath vertex) hlabel).symm

/-- Exercise 7.27, finite semantic core: satisfiability is decided by trying the `q` possible
root labels independently on each connected component and propagating them along its constraints. -/
theorem satisfiable_iff_exists_component_labels :
    G.Satisfiable ↔
      ∃ rootLabel : G.ConnectedComponent → Fin q,
        G.FullySatisfied (G.propagatedLabel rootLabel) := by
  constructor
  · rintro ⟨label, hlabel⟩
    refine ⟨fun component ↦ label (G.componentRoot component), ?_⟩
    rw [G.propagatedLabel_eq_of_fullySatisfied hlabel]
    exact hlabel
  · rintro ⟨rootLabel, hlabel⟩
    exact ⟨G.propagatedLabel rootLabel, hlabel⟩

/-- The endpoints of every Unique Games edge belong to the same constraint-graph component. -/
theorem component_source_eq_target (edge : G.Edge) :
    G.component (G.source edge) = G.component (G.target edge) := by
  apply Quotient.sound
  exact ⟨Walk.forward edge⟩

/-- A root label is locally valid for one connected component when propagation from that root
satisfies every edge whose source lies in the component. -/
def ComponentRootLabelValid (component : G.ConnectedComponent) (rootLabel : Fin q) : Prop :=
  ∀ edge, G.component (G.source edge) = component →
    G.permutation edge
        (Walk.transport G (G.componentPath (G.target edge)) rootLabel) =
      Walk.transport G (G.componentPath (G.source edge)) rootLabel

/-- Global propagation is fully satisfying exactly when the independently chosen root label for
every component passes that component's local check. -/
theorem fullySatisfied_propagatedLabel_iff
    (rootLabel : G.ConnectedComponent → Fin q) :
    G.FullySatisfied (G.propagatedLabel rootLabel) ↔
      ∀ component, G.ComponentRootLabelValid component (rootLabel component) := by
  constructor
  · intro hlabel component edge hsource
    have htarget : G.component (G.target edge) = component :=
      (G.component_source_eq_target edge).symm.trans hsource
    simpa [ComponentRootLabelValid, propagatedLabel, hsource, htarget] using hlabel edge
  · intro hcomponents edge
    have hvalid := hcomponents (G.component (G.source edge)) edge rfl
    have hcomponentsEq := G.component_source_eq_target edge
    simpa [ComponentRootLabelValid, propagatedLabel, ← hcomponentsEq] using hvalid

/-- The at-most-`q` root labels tested independently for one connected component. -/
noncomputable def validComponentRootLabels (component : G.ConnectedComponent) :
    Finset (Fin q) := by
  classical
  exact Finset.univ.filter (G.ComponentRootLabelValid component)

@[simp] theorem mem_validComponentRootLabels
    (component : G.ConnectedComponent) (rootLabel : Fin q) :
    rootLabel ∈ G.validComponentRootLabels component ↔
      G.ComponentRootLabelValid component rootLabel := by
  classical
  simp [validComponentRootLabels]

/-- Each component search inspects at most `q` possible root labels. -/
theorem card_validComponentRootLabels_le (component : G.ConnectedComponent) :
    (G.validComponentRootLabels component).card ≤ q := by
  classical
  calc
    (G.validComponentRootLabels component).card ≤ (Finset.univ : Finset (Fin q)).card := by
      rw [validComponentRootLabels]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = q := Fintype.card_fin q

/-- Choose a valid root label by searching only the `q` labels of the given component, falling
back to an arbitrary label precisely when no such label exists. -/
noncomputable def optimalComponentLabels [Nonempty (Fin q)] :
    G.ConnectedComponent → Fin q := fun component ↦
  if hvalid : (G.validComponentRootLabels component).Nonempty then
    Classical.choose hvalid
  else Classical.choice inferInstance

/-- Whenever a component admits a valid root label, its independent `q`-label search returns one. -/
theorem optimalComponentLabels_valid [Nonempty (Fin q)]
    (component : G.ConnectedComponent)
    (hexists : ∃ rootLabel, G.ComponentRootLabelValid component rootLabel) :
    G.ComponentRootLabelValid component (G.optimalComponentLabels component) := by
  classical
  have hnonempty : (G.validComponentRootLabels component).Nonempty := by
    obtain ⟨rootLabel, hrootLabel⟩ := hexists
    refine ⟨rootLabel, ?_⟩
    exact (G.mem_validComponentRootLabels component rootLabel).2 hrootLabel
  rw [optimalComponentLabels, dif_pos hnonempty]
  have hmem := Classical.choose_spec hnonempty
  exact (G.mem_validComponentRootLabels component _).1 hmem

/-- Labeling returned by finite component propagation. -/
noncomputable def propagationAssignment [Nonempty (Fin q)] : G.Vertex → Fin q :=
  G.propagatedLabel G.optimalComponentLabels

/-- Exercise 7.27, output guarantee: whenever the Unique Games instance is satisfiable, finite
component search returns a fully satisfying labeling. -/
theorem propagationAssignment_fullySatisfied [Nonempty (Fin q)]
    (hsatisfiable : G.Satisfiable) :
    G.FullySatisfied G.propagationAssignment := by
  obtain ⟨rootLabel, hrootLabel⟩ := G.satisfiable_iff_exists_component_labels.mp hsatisfiable
  apply (G.fullySatisfied_propagatedLabel_iff G.optimalComponentLabels).2
  intro component
  apply G.optimalComponentLabels_valid component
  exact ⟨rootLabel component,
    (G.fullySatisfied_propagatedLabel_iff rootLabel).1 hrootLabel component⟩

/-- Exercise 7.27 in `(1,1)` approximation form: an optimum-one instance receives an
output labeling of value one. -/
theorem propagationAssignment_one_one [Nonempty (Fin q)]
    (hoptimum : G.toCSPInstance.optimum = 1) :
    G.toCSPInstance.value G.propagationAssignment = 1 := by
  have hsatisfiable : G.Satisfiable :=
    G.satisfiable_iff_csp_satisfiable.mpr hoptimum
  exact (G.toCSPInstance.value_eq_one_iff_fullySatisfied _).mpr
    ((G.fullySatisfied_iff_csp _).mp
      (G.propagationAssignment_fullySatisfied hsatisfiable))

end FiniteUniqueGame

/-- A binary encoding of a finite family of Unique Games instances.  Vertex and edge types may
depend on the decoded instance. -/
structure EncodedUniqueGamesFamily (q : ℕ) where
  /-- Semantic instance descriptions. -/
  Instance : Type
  /-- Canonical finite binary encoding. -/
  encoding : BinaryEncoding Instance
  /-- Unique Games semantics of a decoded description. -/
  game : Instance → FiniteUniqueGame q

namespace EncodedUniqueGamesFamily

variable {q : ℕ} (family : EncodedUniqueGamesFamily q)

/-- Injected serialization and objective bridge for output-producing Unique Games search.  It
states only how one concrete binary optimization problem represents the already proved finite
semantics. -/
structure PropagationOptimizationEncoding [Nonempty (Fin q)] where
  /-- Encoded maximization target. -/
  problem : EncodedMaximizationProblem
  /-- Encoding of a labeling for a particular semantic instance. -/
  solutionBits : (semanticInstance : family.Instance) →
    ((family.game semanticInstance).Vertex → Fin q) → List Bool
  /-- Every well-formed problem input is a canonical Unique Games encoding. -/
  every_instance : ∀ bits ∈ problem.instances,
    ∃ semanticInstance, bits = family.encoding.encode semanticInstance
  /-- Canonical instance encodings are valid target inputs. -/
  instance_mem : ∀ semanticInstance,
    family.encoding.encode semanticInstance ∈ problem.instances
  /-- Encoded semantic labelings are feasible. -/
  solution_feasible : ∀ semanticInstance label,
    problem.Feasible (family.encoding.encode semanticInstance)
      (solutionBits semanticInstance label)
  /-- The encoded objective is exactly generic CSP value. -/
  solution_value : ∀ semanticInstance label,
    problem.value (family.encoding.encode semanticInstance)
      (solutionBits semanticInstance label) =
        (family.game semanticInstance).toCSPInstance.value label
  /-- The encoded optimum is exactly generic CSP optimum. -/
  instance_optimum : ∀ semanticInstance,
    problem.optimum (family.encoding.encode semanticInstance) =
      (family.game semanticInstance).toCSPInstance.optimum

/-- Explicit polynomial-time implementation of the output-producing component search. -/
structure PropagationSearchMachine [Nonempty (Fin q)]
    (encoding : family.PropagationOptimizationEncoding) where
  /-- Polynomial-time encoded-labeling producer. -/
  output : PolytimeMap
  /-- Exact output semantics on canonical inputs. -/
  output_eq : ∀ semanticInstance,
    output (family.encoding.encode semanticInstance) =
      encoding.solutionBits semanticInstance
        (family.game semanticInstance).propagationAssignment

/-- Exercise 7.27 at the output-producing machine boundary: once a concrete encoding and CSLib
implementation are injected, component propagation is a `(1,1)` threshold approximation. -/
theorem propagationSearchMachine_isThresholdApproximation [Nonempty (Fin q)]
    (encoding : family.PropagationOptimizationEncoding)
    (machine : family.PropagationSearchMachine encoding) :
    machine.output.IsThresholdApproximation encoding.problem 1 1 := by
  intro bits hbits
  obtain ⟨semanticInstance, rfl⟩ := encoding.every_instance bits hbits
  rw [machine.output_eq]
  refine ⟨encoding.solution_feasible semanticInstance _, ?_⟩
  intro hoptimum
  rw [encoding.solution_value]
  have hvalue := (family.game semanticInstance).propagationAssignment_one_one
    (le_antisymm (family.game semanticInstance).toCSPInstance.optimum_le_one (by
      rw [← encoding.instance_optimum]
      exact hoptimum))
  rw [hvalue]

end EncodedUniqueGamesFamily

/-! ## Exercise 7.30(a--b): regular instances and the long-code reduction -/

/-- The finite CSP template selected by a sign tester.  Predicate names are seeds, so finiteness
is inherited without pretending that the type of all finite sign predicates is finite. -/
def SignTester.cspTemplate {q : ℕ} (tester : SignTester q) : CSPTemplate Sign where
  Predicate := tester.Seed
  arity seed := (tester.check seed).predicate.arity
  eval seed := (tester.check seed).predicate.accepts

/-- The fixed Max-CSP template whose predicate names are exactly the allowed sign predicates in
the finite set `Ψ`. -/
noncomputable def signPredicateSetTemplate (Ψ : Set SignPredicate) (hΨ : Ψ.Finite) :
    CSPTemplate Sign where
  Predicate := Ψ
  fintypePredicate := hΨ.fintype
  arity predicate := predicate.1.arity
  eval predicate := predicate.1.accepts

/-- A finite weighted constraint experiment.  Unlike `CSPInstance`, its occurrence law may have
arbitrary real PMF weights and its query tuple may repeat variables; these two representation
issues are repaired separately by an explicit uniform refinement and clone filtering. -/
structure WeightedConstraintExperiment
    (D : Type u) (Ψ : CSPTemplate D) (V : Type v) where
  /-- Finite experiment outcomes. -/
  Outcome : Type w
  /-- Finiteness of the outcome space. -/
  [outcomeFintype : Fintype Outcome]
  /-- Probability law on constraint occurrences. -/
  law : PMF Outcome
  /-- Predicate selected by an outcome. -/
  predicate : Outcome → Ψ.Predicate
  /-- Ordered query tuple; repetitions are deliberately allowed at this layer. -/
  scope : (outcome : Outcome) → Fin (Ψ.arity (predicate outcome)) → V

attribute [instance] WeightedConstraintExperiment.outcomeFintype

namespace WeightedConstraintExperiment

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}
  (E : WeightedConstraintExperiment.{u, v, w} D Ψ V)

/-- Indicator payoff of one weighted constraint occurrence. -/
def payoff (assignment : V → D) (outcome : E.Outcome) : ℝ :=
  if Ψ.eval (E.predicate outcome) (assignment ∘ E.scope outcome) then 1 else 0

/-- Weighted value of an assignment. -/
noncomputable def value (assignment : V → D) : ℝ :=
  pmfExpectation E.law (E.payoff assignment)

theorem payoff_mem_Icc (assignment : V → D) (outcome : E.Outcome) :
    E.payoff assignment outcome ∈ Set.Icc (0 : ℝ) 1 := by
  unfold payoff
  split <;> simp

/-- Every weighted constraint-experiment value lies in `[0,1]`. -/
theorem value_mem_Icc (assignment : V → D) :
    E.value assignment ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact pmfExpectation_nonneg E.law fun outcome ↦
      (E.payoff_mem_Icc assignment outcome).1
  · have hmono := pmfExpectation_mono E.law fun outcome ↦
      (E.payoff_mem_Icc assignment outcome).2
    simpa [value, pmfExpectation_const] using hmono

section Optimum

variable [Finite D] [Nonempty D] [Finite V]

/-- A maximizing assignment for a finite weighted constraint experiment. -/
noncomputable def optimalAssignment : V → D :=
  Classical.choose (Finite.exists_max E.value)

/-- Maximum value of a finite weighted constraint experiment. -/
noncomputable def optimum : ℝ :=
  E.value E.optimalAssignment

theorem value_le_optimum (assignment : V → D) :
    E.value assignment ≤ E.optimum :=
  Classical.choose_spec (Finite.exists_max E.value) assignment

end Optimum

end WeightedConstraintExperiment

set_option linter.checkUnivs false in
/-- A regular finite Unique Games instance in the exact neighborhood-sampling presentation used
by the long-code reduction: first choose `u` uniformly, then a uniform neighbor occurrence of
`u`. -/
structure RegularUniqueGame (q : ℕ) where
  /-- Variables of the instance. -/
  Vertex : Type u
  /-- Finiteness of the variable set. -/
  [vertexFintype : Fintype Vertex]
  /-- The variable set is nonempty. -/
  [vertexNonempty : Nonempty Vertex]
  /-- Neighbor occurrences of a vertex. -/
  Neighbor : Vertex → Type v
  /-- Every neighborhood is finite. -/
  [neighborFintype : ∀ vertex, Fintype (Neighbor vertex)]
  /-- Every neighborhood is nonempty. -/
  [neighborNonempty : ∀ vertex, Nonempty (Neighbor vertex)]
  /-- Other endpoint of a neighbor occurrence. -/
  neighborVertex : ∀ vertex, Neighbor vertex → Vertex
  /-- A constraint never repeats a variable. -/
  neighbor_ne : ∀ vertex neighbor, vertex ≠ neighborVertex vertex neighbor
  /-- Permutation on each directed neighbor occurrence. -/
  permutation : ∀ vertex, Neighbor vertex → Equiv.Perm (Fin q)
  /-- Common out-degree, counting occurrences. -/
  degree : ℕ
  /-- Regular instances have positive degree. -/
  degree_pos : 0 < degree
  /-- Every vertex has the common degree. -/
  neighbor_card : ∀ vertex, Fintype.card (Neighbor vertex) = degree

attribute [instance] RegularUniqueGame.vertexFintype RegularUniqueGame.vertexNonempty
  RegularUniqueGame.neighborFintype RegularUniqueGame.neighborNonempty

namespace RegularUniqueGame

variable {q : ℕ} (G : RegularUniqueGame q)

/-- The underlying occurrence-indexed finite Unique Games instance. -/
def toFiniteUniqueGame : FiniteUniqueGame q where
  Vertex := G.Vertex
  Edge := Σ vertex, G.Neighbor vertex
  edgeNonempty := by
    obtain ⟨vertex⟩ := G.vertexNonempty
    obtain ⟨neighbor⟩ := G.neighborNonempty vertex
    exact ⟨⟨vertex, neighbor⟩⟩
  source edge := edge.1
  target edge := G.neighborVertex edge.1 edge.2
  endpoints_ne edge := G.neighbor_ne edge.1 edge.2
  permutation edge := G.permutation edge.1 edge.2
  participates vertex := by
    obtain ⟨neighbor⟩ := G.neighborNonempty vertex
    exact ⟨⟨vertex, neighbor⟩, Or.inl rfl⟩

/-- Uniform expectation over directed edge occurrences. -/
noncomputable def edgeExpectation (f : (Σ vertex, G.Neighbor vertex) → ℝ) : ℝ :=
  𝔼 edge, f edge

/-- The regular two-stage law: a uniform vertex followed by a uniform neighbor occurrence. -/
noncomputable def neighborhoodExpectation
    (f : (Σ vertex, G.Neighbor vertex) → ℝ) : ℝ :=
  𝔼 vertex, 𝔼 neighbor, f ⟨vertex, neighbor⟩

/-- Exercise 7.30's regular-edge law: uniform directed edge sampling agrees with uniform-vertex,
uniform-neighbor sampling when every neighborhood has the same positive cardinality. -/
theorem edgeExpectation_eq_neighborhoodExpectation
    (f : (Σ vertex, G.Neighbor vertex) → ℝ) :
    G.edgeExpectation f = G.neighborhoodExpectation f := by
  rw [edgeExpectation, neighborhoodExpectation,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_sigma, Fintype.card_sigma, G.neighbor_card]
  have hvertex : (Fintype.card G.Vertex : ℝ) ≠ 0 := by positivity
  have hdegree : (G.degree : ℝ) ≠ 0 := by exact_mod_cast G.degree_pos.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [← Finset.sum_div]
  field_simp [hvertex, hdegree]

/-- A long-code table assigns one Boolean function on the `q`-cube to each Unique Games
vertex. -/
abbrev LongCodeTable := G.Vertex → BooleanFunction q

/-- The bounded-table domain required by Remark 7.38 soundness: every table entry is a valid
mean of a randomized sign rather than necessarily a deterministic Boolean value. -/
abbrev BoundedLongCodeTable := G.Vertex → BoundedCubeFunction q

/-- A bounded neighbor table entry after the permutation attached to `(u,v)`. -/
def boundedTwistedLongCode (table : G.BoundedLongCodeTable) (vertex : G.Vertex)
    (neighbor : G.Neighbor vertex) : {−1,1}^[q] → ℝ :=
  table (G.neighborVertex vertex neighbor) ∘
    permuteInput (G.permutation vertex neighbor)

/-- Average of the bounded permuted neighbor tables. -/
noncomputable def boundedAveragedNeighborFunction (table : G.BoundedLongCodeTable)
    (vertex : G.Vertex) : BoundedCubeFunction q where
  toFun query := 𝔼 neighbor, G.boundedTwistedLongCode table vertex neighbor query
  mem_Icc query := by
    constructor
    · apply Finset.le_expect Finset.univ_nonempty
      intro neighbor _
      exact (table (G.neighborVertex vertex neighbor)).mem_Icc
        (permuteInput (G.permutation vertex neighbor) query) |>.1
    · apply Finset.expect_le Finset.univ_nonempty
      intro neighbor _
      exact (table (G.neighborVertex vertex neighbor)).mem_Icc
        (permuteInput (G.permutation vertex neighbor) query) |>.2

/-- Analytic tester value of a bounded long-code table. -/
noncomputable def boundedLongCodeValue
    (tester : SignTester q) (table : G.BoundedLongCodeTable) : ℝ :=
  𝔼 vertex, tester.acceptanceProbability
    (G.boundedAveragedNeighborFunction table vertex)

/-- The neighbor long code after the permutation attached to the edge `(u,v)`. -/
def twistedLongCode (table : G.LongCodeTable) (vertex : G.Vertex)
    (neighbor : G.Neighbor vertex) : {−1,1}^[q] → ℝ :=
  (table (G.neighborVertex vertex neighbor)).toReal ∘
    permuteInput (G.permutation vertex neighbor)

/-- The function `g_u = E_v[f_v^π]` from Exercise 7.30(b), packaged with its pointwise
`[-1,1]` bound. -/
noncomputable def averagedNeighborFunction (table : G.LongCodeTable)
    (vertex : G.Vertex) : BoundedCubeFunction q where
  toFun x := 𝔼 neighbor, G.twistedLongCode table vertex neighbor x
  mem_Icc x := by
    constructor
    · apply Finset.le_expect Finset.univ_nonempty
      intro neighbor _
      rcases signValue_eq_neg_one_or_one
        (table (G.neighborVertex vertex neighbor)
          (permuteInput (G.permutation vertex neighbor) x)) with h | h
      · simp [twistedLongCode, BooleanFunction.toReal, h]
      · simp [twistedLongCode, BooleanFunction.toReal, h]
    · apply Finset.expect_le Finset.univ_nonempty
      intro neighbor _
      rcases signValue_eq_neg_one_or_one
        (table (G.neighborVertex vertex neighbor)
          (permuteInput (G.permutation vertex neighbor) x)) with h | h
      · simp [twistedLongCode, BooleanFunction.toReal, h]
      · simp [twistedLongCode, BooleanFunction.toReal, h]

/-- Long-code assignment associated to a Unique Games labeling: each vertex receives its
dictator. -/
def dictatorLongCode (label : G.Vertex → Fin q) : G.LongCodeTable :=
  fun vertex ↦ dictator (label vertex)

/-- Analytic value of the long-code reduction: choose `u` uniformly and run the tester on
`g_u`. -/
noncomputable def longCodeValue (tester : SignTester q) (table : G.LongCodeTable) : ℝ :=
  𝔼 vertex, tester.acceptanceProbability (G.averagedNeighborFunction table vertex)

/-- A finite predicate's multilinear extension agrees with its Boolean indicator at every
deterministic sign assignment. -/
theorem multilinearExtension_signValues
    (predicate : SignPredicate)
    (values : Fin predicate.arity → Sign) :
    predicate.multilinearExtension (fun position ↦ signValue (values position)) =
      predicate.indicator values := by
  rw [SignPredicate.multilinearExtension]
  simpa [monomial] using (fourier_expansion predicate.indicator values).symm

/-- A multilinear predicate extension commutes with independent finite expectation in its
input positions.  This is the subset-product specialization of Chapter 2's canonical
`pmfExpectation_independentProductPMF_prod`. -/
theorem pmfExpectation_multilinearExtension_productLaw
    (predicate : SignPredicate)
    {α : Fin predicate.arity → Type*} [∀ position, Fintype (α position)]
    (laws : ∀ position, PMF (α position))
    (values : ∀ position, α position → ℝ) :
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ predicate.multilinearExtension
          (fun position ↦ values position (sample position))) =
      predicate.multilinearExtension
        (fun position ↦ pmfExpectation (laws position) (values position)) := by
  classical
  unfold SignPredicate.multilinearExtension
  rw [pmfExpectation_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [pmfExpectation_const_mul]
  congr 1
  change pmfExpectation (independentProductPMF laws)
      (fun sample ↦ ∏ position ∈ S, values position (sample position)) =
    ∏ position ∈ S, pmfExpectation (laws position) (values position)
  let coordinateFactor : ∀ position, α position → ℝ :=
    fun position value ↦ if position ∈ S then values position value else 1
  have hsample (sample : ∀ position, α position) :
      (∏ position ∈ S, values position (sample position)) =
        ∏ position, coordinateFactor position (sample position) := by
    simp [coordinateFactor]
  have hcoordinate (position : Fin predicate.arity) :
      pmfExpectation (laws position) (coordinateFactor position) =
        if position ∈ S then
          pmfExpectation (laws position) (values position) else 1 := by
    by_cases hposition : position ∈ S
    · simp [coordinateFactor, hposition]
    · simp [coordinateFactor, hposition, pmfExpectation_const_one]
  calc
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ ∏ position ∈ S, values position (sample position)) =
        pmfExpectation (independentProductPMF laws)
          (fun sample ↦ ∏ position, coordinateFactor position (sample position)) := by
      apply congrArg (pmfExpectation (independentProductPMF laws))
      funext sample
      exact hsample sample
    _ = ∏ position, pmfExpectation (laws position) (coordinateFactor position) :=
      pmfExpectation_independentProductPMF_prod laws coordinateFactor
    _ = ∏ position ∈ S,
        pmfExpectation (laws position) (values position) := by
      simp_rw [hcoordinate]
      rw [Finset.prod_ite_mem]
      simp

/-- A coordinate marginal of an independent finite product has its prescribed coordinate law. -/
theorem pmfExpectation_independentProductPMF_coordinate
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ index, Fintype (α index)]
    (laws : ∀ index, PMF (α index)) (coordinate : ι)
    (value : α coordinate → ℝ) :
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ value (sample coordinate)) =
      pmfExpectation (laws coordinate) value := by
  classical
  let factor : ∀ index, α index → ℝ := fun index x ↦
    if hindex : index = coordinate then value (hindex ▸ x) else 1
  have hsample (sample : ∀ index, α index) :
      value (sample coordinate) = ∏ index, factor index (sample index) := by
    simp [factor]
  calc
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ value (sample coordinate)) =
        pmfExpectation (independentProductPMF laws)
          (fun sample ↦ ∏ index, factor index (sample index)) := by
      apply congrArg (pmfExpectation (independentProductPMF laws))
      funext sample
      exact hsample sample
    _ = ∏ index, pmfExpectation (laws index) (factor index) :=
      pmfExpectation_independentProductPMF_prod laws factor
    _ = pmfExpectation (laws coordinate) value := by
      rw [Fintype.prod_eq_single coordinate]
      · simp [factor]
      · intro index hindex
        simp [factor, hindex, pmfExpectation_const_one]

/-- Two distinct coordinates of an independent finite product have the product of their marginal
laws. -/
theorem pmfExpectation_independentProductPMF_two_coordinates
    {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α]
    (laws : ι → PMF α) (first second : ι) (hne : first ≠ second)
    (value : α → α → ℝ) :
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ value (sample first) (sample second)) =
      pmfExpectation (laws first) fun a ↦
        pmfExpectation (laws second) fun b ↦ value a b := by
  classical
  let atom (a b : α) (sample : ι → α) : ℝ :=
    if a = sample first ∧ b = sample second then 1 else 0
  have hdecompose (sample : ι → α) :
      value (sample first) (sample second) =
        ∑ a, ∑ b, atom a b sample * value a b := by
    symm
    calc
      (∑ a, ∑ b, atom a b sample * value a b) =
          ∑ b, atom (sample first) b sample * value (sample first) b := by
        rw [Fintype.sum_eq_single (sample first)]
        intro a ha
        simp [atom, ha]
      _ = atom (sample first) (sample second) sample *
          value (sample first) (sample second) := by
        rw [Fintype.sum_eq_single (sample second)]
        intro b hb
        simp [atom, hb]
      _ = value (sample first) (sample second) := by simp [atom]
  have hatom (a b : α) :
      pmfExpectation (independentProductPMF laws) (atom a b) =
        (laws first a).toReal * (laws second b).toReal := by
    let factor : ι → α → ℝ := fun index x ↦
      if index = first then (if x = a then 1 else 0)
      else if index = second then (if x = b then 1 else 0)
      else 1
    have hatomProd (sample : ι → α) :
        atom a b sample = ∏ index, factor index (sample index) := by
      rw [Fintype.prod_eq_mul_prod_compl first]
      have hsecondMem : second ∈ ({first}ᶜ : Finset ι) := by
        simp [Ne.symm hne]
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hsecondMem]
      have hrest : ∏ index ∈ ({first}ᶜ : Finset ι) \ {second},
          factor index (sample index) = 1 := by
        apply Finset.prod_eq_one
        intro index hindex
        have hneFirst : index ≠ first := by
          have hmem : index ∈ ({first}ᶜ : Finset ι) :=
            (Finset.mem_sdiff.mp hindex).1
          simpa using hmem
        have hneSecond : index ≠ second := by
          have hnotMem : index ∉ ({second} : Finset ι) :=
            (Finset.mem_sdiff.mp hindex).2
          simpa using hnotMem
        simp [factor, hneFirst, hneSecond]
      rw [hrest]
      by_cases hfirst : a = sample first
      · by_cases hsecond : b = sample second
        · simp [atom, factor, hfirst, hsecond, Ne.symm hne]
        · have hsecond' : sample second ≠ b := fun heq ↦ hsecond heq.symm
          simp [atom, factor, hfirst, hsecond, hsecond', Ne.symm hne]
      · have hfirst' : sample first ≠ a := fun heq ↦ hfirst heq.symm
        by_cases hsecond : b = sample second
        · simp [atom, factor, hfirst, hfirst', hsecond, Ne.symm hne]
        · have hsecond' : sample second ≠ b := fun heq ↦ hsecond heq.symm
          simp [atom, factor, hfirst, hfirst', hsecond, hsecond', Ne.symm hne]
    have hfactorFirst :
        pmfExpectation (laws first) (factor first) = (laws first a).toReal := by
      unfold pmfExpectation
      simp [factor]
    have hfactorSecond :
        pmfExpectation (laws second) (factor second) = (laws second b).toReal := by
      unfold pmfExpectation
      simp [factor, Ne.symm hne]
    calc
      pmfExpectation (independentProductPMF laws) (atom a b) =
          pmfExpectation (independentProductPMF laws)
            (fun sample ↦ ∏ index, factor index (sample index)) := by
        apply congrArg (pmfExpectation (independentProductPMF laws))
        funext sample
        exact hatomProd sample
      _ = ∏ index, pmfExpectation (laws index) (factor index) :=
        pmfExpectation_independentProductPMF_prod laws factor
      _ = (laws first a).toReal * (laws second b).toReal := by
        rw [Fintype.prod_eq_mul_prod_compl first]
        rw [hfactorFirst]
        have hsecondMem : second ∈ ({first}ᶜ : Finset ι) := by
          simp [Ne.symm hne]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hsecondMem]
        rw [hfactorSecond]
        have hrest : ∏ index ∈ ({first}ᶜ : Finset ι) \ {second},
            pmfExpectation (laws index) (factor index) = 1 := by
          apply Finset.prod_eq_one
          intro index hindex
          have hneFirst : index ≠ first := by
            have hmem : index ∈ ({first}ᶜ : Finset ι) :=
              (Finset.mem_sdiff.mp hindex).1
            simpa using hmem
          have hneSecond : index ≠ second := by
            have hnotMem : index ∉ ({second} : Finset ι) :=
              (Finset.mem_sdiff.mp hindex).2
            simpa using hnotMem
          have hfactor : factor index = fun _ ↦ 1 := by
            funext x
            simp [factor, hneFirst, hneSecond]
          rw [hfactor, pmfExpectation_const_one]
        rw [hrest]
        ring
  calc
    pmfExpectation (independentProductPMF laws)
        (fun sample ↦ value (sample first) (sample second)) =
        pmfExpectation (independentProductPMF laws)
          (fun sample ↦ ∑ a, ∑ b, atom a b sample * value a b) := by
      apply congrArg (pmfExpectation (independentProductPMF laws))
      funext sample
      exact hdecompose sample
    _ = ∑ a, ∑ b,
        pmfExpectation (independentProductPMF laws)
          (fun sample ↦ atom a b sample * value a b) := by
      rw [pmfExpectation_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [pmfExpectation_sum]
    _ = ∑ a, ∑ b,
        (laws first a).toReal * (laws second b).toReal * value a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [pmfExpectation_mul_const, hatom]
    _ = pmfExpectation (laws first) fun a ↦
        pmfExpectation (laws second) fun b ↦ value a b := by
      unfold pmfExpectation
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- Randomized-assignment semantics on a Boolean cube function reduces to the deterministic
predicate indicator. -/
theorem randomizedValue_ofBoolean
    (check : SignQueryCheck q) (f : BooleanFunction q) :
    check.randomizedValue (BoundedCubeFunction.ofBoolean f) =
      check.predicate.indicator (fun position ↦ f (check.queries position)) := by
  rw [SignQueryCheck.randomizedValue,
    SignPredicate.randomizedValue_eq_multilinearExtension]
  exact multilinearExtension_signValues check.predicate
    (fun position ↦ f (check.queries position))

/-- Sign returned by one independently sampled neighbor occurrence for one tester-query
position. -/
def neighborResponse (table : G.LongCodeTable) (vertex : G.Vertex)
    (query : {−1,1}^[q]) (neighbor : G.Neighbor vertex) : Sign :=
  table (G.neighborVertex vertex neighbor)
    (permuteInput (G.permutation vertex neighbor) query)

/-- The mean sign returned by a uniform neighbor is exactly the averaged function `g_u`. -/
theorem pmfExpectation_neighborResponse
    (table : G.LongCodeTable) (vertex : G.Vertex) (query : {−1,1}^[q]) :
    pmfExpectation (uniformPMF (G.Neighbor vertex))
        (fun neighbor ↦ signValue (G.neighborResponse table vertex query neighbor)) =
      G.averagedNeighborFunction table vertex query := by
  rw [pmfExpectation_uniformPMF_eq_expect]
  rfl

/-- Indicator that one directed Unique-Games edge is violated by a labeling. -/
def edgeFailureIndicator (label : G.Vertex → Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) : ℝ :=
  if G.permutation vertex neighbor
      (label (G.neighborVertex vertex neighbor)) = label vertex then 0 else 1

/-- Fraction of violated neighbor occurrences incident from one source vertex. -/
noncomputable def localEdgeError (label : G.Vertex → Fin q)
    (vertex : G.Vertex) : ℝ :=
  𝔼 neighbor, G.edgeFailureIndicator label vertex neighbor

/-- Fraction of violated directed edge occurrences of a regular Unique-Games instance. -/
noncomputable def edgeError (label : G.Vertex → Fin q) : ℝ :=
  𝔼 vertex, G.localEdgeError label vertex

theorem localEdgeError_nonneg (label : G.Vertex → Fin q) (vertex : G.Vertex) :
    0 ≤ G.localEdgeError label vertex := by
  exact Finset.expect_nonneg fun neighbor _ ↦ by
    unfold edgeFailureIndicator
    split <;> norm_num

theorem edgeError_nonneg (label : G.Vertex → Fin q) :
    0 ≤ G.edgeError label := by
  exact Finset.expect_nonneg fun vertex _ ↦ G.localEdgeError_nonneg label vertex

/-- The directed edge-error fraction is the complement of the underlying Unique-Games CSP
assignment value. -/
theorem edgeError_eq_one_sub_value (label : G.Vertex → Fin q) :
    G.edgeError label =
      1 - (((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ) := by
  have hcost : G.edgeError label =
      (((G.toFiniteUniqueGame).toCSPInstance.unsatisfiedCost label : ℕ) : ℝ) /
        (G.toFiniteUniqueGame).toCSPInstance.constraints.card := by
    let edgeEquiv : (Σ vertex, G.Neighbor vertex) ≃
        G.toFiniteUniqueGame.Edge := {
      toFun := fun edge ↦ edge
      invFun := fun edge ↦ edge
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    calc
      G.edgeError label = G.neighborhoodExpectation (fun edge ↦
          G.edgeFailureIndicator label edge.1 edge.2) := rfl
      _ = G.edgeExpectation (fun edge ↦
          G.edgeFailureIndicator label edge.1 edge.2) :=
        (G.edgeExpectation_eq_neighborhoodExpectation _).symm
      _ = 𝔼 edge : G.toFiniteUniqueGame.Edge,
          ((((G.toFiniteUniqueGame).constraint edge).unsatisfiedIndicator label : ℕ) : ℝ) := by
        have hindicator (edge : G.toFiniteUniqueGame.Edge) :
            ((G.toFiniteUniqueGame).constraint edge).unsatisfiedIndicator label =
              if (G.toFiniteUniqueGame).permutation edge
                    (label ((G.toFiniteUniqueGame).target edge)) =
                  label ((G.toFiniteUniqueGame).source edge) then 0 else 1 := by
          by_cases hsatisfied : (G.toFiniteUniqueGame).permutation edge
              (label ((G.toFiniteUniqueGame).target edge)) =
                label ((G.toFiniteUniqueGame).source edge)
          · have heval := ((G.toFiniteUniqueGame).constraint_satisfied_iff edge label).2
                hsatisfied
            unfold CSPConstraint.Satisfied at heval
            simp [CSPConstraint.unsatisfiedIndicator, heval, hsatisfied]
          · have hnotSat : ¬((G.toFiniteUniqueGame).constraint edge).Satisfied label := by
              intro hsat
              exact hsatisfied
                (((G.toFiniteUniqueGame).constraint_satisfied_iff edge label).1 hsat)
            unfold CSPConstraint.Satisfied at hnotSat
            have hevalFalse := Bool.eq_false_of_not_eq_true hnotSat
            simp [CSPConstraint.unsatisfiedIndicator, hevalFalse, hsatisfied]
        apply Fintype.expect_equiv edgeEquiv
        intro edge
        rcases edge with ⟨vertex, neighbor⟩
        rw [hindicator]
        have hedgeEquiv : edgeEquiv ⟨vertex, neighbor⟩ =
            (⟨vertex, neighbor⟩ : G.toFiniteUniqueGame.Edge) := rfl
        rw [hedgeEquiv]
        simp [RegularUniqueGame.toFiniteUniqueGame, edgeFailureIndicator]
      _ = (((G.toFiniteUniqueGame).toCSPInstance.unsatisfiedCost label : ℕ) : ℝ) /
          (G.toFiniteUniqueGame).toCSPInstance.constraints.card := by
        rw [Fintype.expect_eq_sum_div_card,
          (G.toFiniteUniqueGame).toCSPInstance.unsatisfiedCost_eq_sum]
        push_cast
        simp [FiniteUniqueGame.toCSPInstance, Multiset.map_map]
  rw [hcost, (G.toFiniteUniqueGame).toCSPInstance.value_eq_one_sub_unsatisfiedCost_div]
  push_cast
  ring

/-- A maximizing finite Unique-Games labeling. -/
noncomputable def optimalLabel [Nonempty (Fin q)] : G.Vertex → Fin q :=
  (G.toFiniteUniqueGame).toCSPInstance.optimalAssignment

/-- An optimum of at least `1-δ` supplies a labeling with directed edge error at most `δ`. -/
theorem edgeError_optimalLabel_le [Nonempty (Fin q)] (δ : ℝ)
    (hoptimum : 1 - δ ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ))) :
    G.edgeError G.optimalLabel ≤ δ := by
  have hnonneg := G.edgeError_nonneg G.optimalLabel
  rw [G.edgeError_eq_one_sub_value] at hnonneg ⊢
  change 0 ≤ 1 -
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) at hnonneg
  change 1 -
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) ≤ δ
  linarith

/-- A satisfied edge makes the queried neighbor dictator equal the source dictator. -/
theorem neighborResponse_dictator_of_satisfied
    (label : G.Vertex → Fin q) (vertex : G.Vertex)
    (neighbor : G.Neighbor vertex) (query : {−1,1}^[q])
    (hsatisfied : G.permutation vertex neighbor
      (label (G.neighborVertex vertex neighbor)) = label vertex) :
    G.neighborResponse (G.dictatorLongCode label) vertex query neighbor =
      dictator (label vertex) query := by
  simp [neighborResponse, dictatorLongCode, dictator, permuteInput, hsatisfied]

/-- Operational value of one long-code check.  A fresh neighbor occurrence is sampled for every
predicate-input position, so equal query strings still receive independent samples. -/
noncomputable def operationalCheckValue
    (table : G.LongCodeTable) (vertex : G.Vertex) (check : SignQueryCheck q) : ℝ :=
  pmfExpectation
    (independentProductPMF fun _position : Fin check.predicate.arity ↦
      uniformPMF (G.Neighbor vertex))
    fun neighbors ↦ check.predicate.indicator fun position ↦
      G.neighborResponse table vertex (check.queries position) (neighbors position)

/-- Coupling estimate for one tester check: replacing every sampled neighbor response by the
source dictator can lose at most one unit for each violated sampled edge. -/
theorem dictatorIndicator_le_operationalCheckValue_add_error
    (label : G.Vertex → Fin q) (vertex : G.Vertex) (check : SignQueryCheck q) :
    check.predicate.indicator
        (fun position ↦ dictator (label vertex) (check.queries position)) ≤
      G.operationalCheckValue (G.dictatorLongCode label) vertex check +
        check.predicate.arity * G.localEdgeError label vertex := by
  classical
  let laws : Fin check.predicate.arity → PMF (G.Neighbor vertex) :=
    fun _position ↦ uniformPMF (G.Neighbor vertex)
  let actual : (Fin check.predicate.arity → G.Neighbor vertex) →
      Fin check.predicate.arity → Sign := fun neighbors position ↦
    G.neighborResponse (G.dictatorLongCode label) vertex
      (check.queries position) (neighbors position)
  let ideal : Fin check.predicate.arity → Sign := fun position ↦
    dictator (label vertex) (check.queries position)
  let failure : (Fin check.predicate.arity → G.Neighbor vertex) →
      Fin check.predicate.arity → ℝ := fun neighbors position ↦
    G.edgeFailureIndicator label vertex (neighbors position)
  have hpointwise (neighbors : Fin check.predicate.arity → G.Neighbor vertex) :
      check.predicate.indicator ideal ≤
        check.predicate.indicator (actual neighbors) +
          ∑ position, failure neighbors position := by
    by_cases hideal : check.predicate.accepts ideal
    · by_cases hactual : check.predicate.accepts (actual neighbors)
      · have hsum : 0 ≤ ∑ position, failure neighbors position :=
          Finset.sum_nonneg fun position _ ↦ by
          unfold failure edgeFailureIndicator
          split <;> norm_num
        simpa [SignPredicate.indicator, hideal, hactual] using hsum
      · have hfailed : ∃ position, G.edgeFailureIndicator label vertex
            (neighbors position) = 1 := by
          by_contra hnone
          push Not at hnone
          have hsatisfied (position : Fin check.predicate.arity) :
              G.permutation vertex (neighbors position)
                  (label (G.neighborVertex vertex (neighbors position))) = label vertex := by
            by_contra hnot
            exact hnone position (by simp [edgeFailureIndicator, hnot])
          have hresponses : actual neighbors = ideal := by
            funext position
            exact G.neighborResponse_dictator_of_satisfied label vertex
              (neighbors position) (check.queries position) (hsatisfied position)
          exact hactual (hresponses.symm ▸ hideal)
        obtain ⟨position, hposition⟩ := hfailed
        have hsum : (1 : ℝ) ≤ ∑ index, failure neighbors index := by
          calc
            (1 : ℝ) = failure neighbors position := by
              simpa [failure] using hposition.symm
            _ ≤ ∑ index, failure neighbors index := by
              apply Finset.single_le_sum
              · intro index _
                unfold failure edgeFailureIndicator
                split <;> norm_num
              · exact Finset.mem_univ position
        simpa [SignPredicate.indicator, hideal, hactual] using hsum
    · have hnonneg : 0 ≤ check.predicate.indicator (actual neighbors) +
          ∑ position, failure neighbors position :=
        add_nonneg (by
          unfold SignPredicate.indicator
          split <;> norm_num)
        (Finset.sum_nonneg fun position _ ↦ by
          unfold failure edgeFailureIndicator
          split <;> norm_num)
      simpa [SignPredicate.indicator, hideal] using hnonneg
  have haverage := pmfExpectation_mono (independentProductPMF laws) hpointwise
  calc
    check.predicate.indicator ideal =
        pmfExpectation (independentProductPMF laws)
          (fun _neighbors ↦ check.predicate.indicator ideal) := by
      rw [pmfExpectation_const]
    _ ≤ pmfExpectation (independentProductPMF laws)
        (fun neighbors ↦ check.predicate.indicator (actual neighbors) +
          ∑ position, failure neighbors position) := haverage
    _ = G.operationalCheckValue (G.dictatorLongCode label) vertex check +
        ∑ position, pmfExpectation (laws position)
          (fun neighbor ↦ G.edgeFailureIndicator label vertex neighbor) := by
      rw [pmfExpectation_add, pmfExpectation_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro position _
      simpa [failure] using
        (pmfExpectation_independentProductPMF_coordinate laws position
          (fun neighbor ↦ G.edgeFailureIndicator label vertex neighbor))
    _ = G.operationalCheckValue (G.dictatorLongCode label) vertex check +
        check.predicate.arity * G.localEdgeError label vertex := by
      simp [laws, localEdgeError, pmfExpectation_uniformPMF_eq_expect]

/-- The operational independent-neighbor check equals evaluation on the averaged bounded
function.  This is Exercise 7.30(b)'s local multilinearity step. -/
theorem operationalCheckValue_eq_randomizedValue
    (table : G.LongCodeTable) (vertex : G.Vertex) (check : SignQueryCheck q) :
    G.operationalCheckValue table vertex check =
      check.randomizedValue (G.averagedNeighborFunction table vertex) := by
  classical
  let laws : Fin check.predicate.arity → PMF (G.Neighbor vertex) :=
    fun _position ↦ uniformPMF (G.Neighbor vertex)
  let response : Fin check.predicate.arity → G.Neighbor vertex → Sign :=
    fun position neighbor ↦
      G.neighborResponse table vertex (check.queries position) neighbor
  change pmfExpectation (independentProductPMF laws)
      (fun neighbors ↦ check.predicate.indicator
        (fun position ↦ response position (neighbors position))) = _
  calc
    _ = pmfExpectation (independentProductPMF laws)
        (fun neighbors ↦ check.predicate.multilinearExtension
          (fun position ↦ signValue (response position (neighbors position)))) := by
      apply congrArg (pmfExpectation (independentProductPMF laws))
      funext neighbors
      exact (multilinearExtension_signValues check.predicate
        (fun position ↦ response position (neighbors position))).symm
    _ = check.predicate.multilinearExtension
        (fun position ↦ pmfExpectation (laws position)
          (fun neighbor ↦ signValue (response position neighbor))) :=
      pmfExpectation_multilinearExtension_productLaw check.predicate laws
        (fun position neighbor ↦ signValue (response position neighbor))
    _ = check.predicate.multilinearExtension
        (fun position ↦ G.averagedNeighborFunction table vertex
          (check.queries position)) := by
      congr 1
      funext position
      exact G.pmfExpectation_neighborResponse table vertex (check.queries position)
    _ = check.predicate.randomizedValue
        (fun position ↦ G.averagedNeighborFunction table vertex
          (check.queries position))
        (fun position ↦
          (G.averagedNeighborFunction table vertex).mem_Icc (check.queries position)) := by
      rw [SignPredicate.randomizedValue_eq_multilinearExtension]
    _ = check.randomizedValue (G.averagedNeighborFunction table vertex) := rfl

/-- Complete outcome type of the operational finite long-code experiment: a vertex, a tester
seed, and one independently sampled neighbor occurrence for every query position. -/
abbrev LongCodeExperimentSample (tester : SignTester q) :=
  Σ vertex : G.Vertex, Σ seed : tester.Seed,
    Fin (tester.check seed).predicate.arity → G.Neighbor vertex

/-- The actual finite PMF used by the long-code reduction.  Its dependent product records the
tester seed before selecting the matching number of independent neighbor occurrences. -/
noncomputable def longCodeExperimentLaw (tester : SignTester q) :
    PMF (G.LongCodeExperimentSample tester) :=
  (uniformPMF G.Vertex).bind fun vertex ↦
    tester.seedLaw.bind fun seed ↦
      (independentProductPMF fun _position : Fin (tester.check seed).predicate.arity ↦
        uniformPMF (G.Neighbor vertex)).map fun neighbors ↦
          (⟨vertex, seed, neighbors⟩ : G.LongCodeExperimentSample tester)

/-- Predicate-input signs read in one operational long-code experiment outcome. -/
def longCodeExperimentResponses
    (tester : SignTester q) (table : G.LongCodeTable)
    (sample : G.LongCodeExperimentSample tester) :
    Fin (tester.check sample.2.1).predicate.arity → Sign :=
  fun position ↦ G.neighborResponse table sample.1
    ((tester.check sample.2.1).queries position) (sample.2.2 position)

/-- Variable queried at one position of an operational long-code outcome. -/
def longCodeExperimentVariable
    (tester : SignTester q) (sample : G.LongCodeExperimentSample tester)
    (position : Fin (tester.check sample.2.1).predicate.arity) :
    G.Vertex × {−1,1}^[q] :=
  (G.neighborVertex sample.1 (sample.2.2 position),
    permuteInput (G.permutation sample.1 (sample.2.2 position))
      ((tester.check sample.2.1).queries position))

/-- Exercise 7.30's operational construction before the two representation repairs: it is a
weighted finite constraint experiment and may have repeated variables in one scope. -/
noncomputable def longCodeWeightedExperiment (tester : SignTester q) :
    WeightedConstraintExperiment Sign tester.cspTemplate
      (G.Vertex × {−1,1}^[q]) where
  Outcome := G.LongCodeExperimentSample tester
  law := G.longCodeExperimentLaw tester
  predicate sample := sample.2.1
  scope sample := G.longCodeExperimentVariable tester sample

/-- The same operational long-code experiment transported from tester seeds to the fixed
Max-CSP predicate family `Ψ`.  The membership proof is supplied by Definition 7.37's
`usesPredicates` field. -/
noncomputable def longCodeAllowedWeightedExperiment
    (tester : SignTester q) (Ψ : Set SignPredicate)
    (hΨ : Ψ.Finite) (huses : tester.UsesPredicates Ψ) :
    WeightedConstraintExperiment Sign (signPredicateSetTemplate Ψ hΨ)
      (G.Vertex × {−1,1}^[q]) where
  Outcome := G.LongCodeExperimentSample tester
  law := G.longCodeExperimentLaw tester
  predicate sample :=
    (⟨(tester.check sample.2.1).predicate, huses sample.2.1⟩ : Ψ)
  scope sample := G.longCodeExperimentVariable tester sample

/-- A long-code table as an assignment to the operational construction's variables. -/
def longCodeAssignment (table : G.LongCodeTable) :
    G.Vertex × {−1,1}^[q] → Sign :=
  fun variableName ↦ table variableName.1 variableName.2

/-- Acceptance value of the actual finite long-code experiment. -/
noncomputable def longCodeExperimentValue
    (tester : SignTester q) (table : G.LongCodeTable) : ℝ :=
  pmfExpectation (G.longCodeExperimentLaw tester) fun sample ↦
    (tester.check sample.2.1).predicate.indicator
      (G.longCodeExperimentResponses tester table sample)

/-- The operational long-code value is exactly the value of the weighted constraint experiment.
No denominator-clearing or injective-scope claim is hidden in this identity. -/
theorem longCodeWeightedExperiment_value
    (tester : SignTester q) (table : G.LongCodeTable) :
    (G.longCodeWeightedExperiment tester).value (G.longCodeAssignment table) =
      G.longCodeExperimentValue tester table := by
  rfl

/-- Expanding the actual PMF exposes its vertex, tester-seed, and independent-neighbor stages. -/
theorem longCodeExperimentValue_eq_iteratedOperational
    (tester : SignTester q) (table : G.LongCodeTable) :
    G.longCodeExperimentValue tester table =
      𝔼 vertex, pmfExpectation tester.seedLaw fun seed ↦
        G.operationalCheckValue table vertex (tester.check seed) := by
  rw [longCodeExperimentValue, longCodeExperimentLaw, pmfExpectation_bind,
    pmfExpectation_uniformPMF_eq_expect]
  apply Finset.expect_congr rfl
  intro vertex _
  rw [pmfExpectation_bind]
  apply congrArg (pmfExpectation tester.seedLaw)
  funext seed
  rw [pmfExpectation_map]
  rfl

/-- The operational experiment, including tester randomness and independent neighbor samples at
repeated query positions, equals the analytic long-code value. -/
theorem longCodeExperimentValue_eq_longCodeValue
    (tester : SignTester q) (table : G.LongCodeTable) :
    G.longCodeExperimentValue tester table = G.longCodeValue tester table := by
  rw [G.longCodeExperimentValue_eq_iteratedOperational, longCodeValue]
  apply Finset.expect_congr rfl
  intro vertex _
  unfold SignTester.acceptanceProbability
  apply congrArg (pmfExpectation tester.seedLaw)
  funext seed
  exact G.operationalCheckValue_eq_randomizedValue table vertex (tester.check seed)

/-- Exercise 7.30(b), value identity for the actual finite experiment:
`Val(ℱ) = E_u[Val_T(g_u)]`. -/
theorem longCode_value_identity (tester : SignTester q) (table : G.LongCodeTable) :
    G.longCodeExperimentValue tester table =
      𝔼 vertex, tester.acceptanceProbability (G.averagedNeighborFunction table vertex) := by
  rw [G.longCodeExperimentValue_eq_longCodeValue]
  rfl

/-- Exercise 7.30(a), quantitative completeness in its operational finite form.  If every check
has arity at most `r` and a labeling violates at most a `δ` fraction of directed edge
occurrences, its dictator long code has value at least `β - rδ`. -/
theorem longCodeExperimentValue_dictator_ge_of_edgeError
    (tester : SignTester q) (r : ℕ) (harity : ∀ seed,
      (tester.check seed).predicate.arity ≤ r)
    (β δ : ℝ)
    (hcomplete : ∀ coordinate : Fin q,
      β ≤ tester.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator coordinate)))
    (label : G.Vertex → Fin q) (herror : G.edgeError label ≤ δ) :
    β - r * δ ≤
      G.longCodeExperimentValue tester (G.dictatorLongCode label) := by
  have hvertex (vertex : G.Vertex) :
      tester.acceptanceProbability
          (BoundedCubeFunction.ofBoolean (dictator (label vertex))) ≤
        pmfExpectation tester.seedLaw (fun seed ↦
          G.operationalCheckValue (G.dictatorLongCode label) vertex
            (tester.check seed)) +
          r * G.localEdgeError label vertex := by
    have hseed (seed : tester.Seed) :
        (tester.check seed).predicate.indicator (fun position ↦
            dictator (label vertex) ((tester.check seed).queries position)) ≤
          G.operationalCheckValue (G.dictatorLongCode label) vertex
              (tester.check seed) +
            r * G.localEdgeError label vertex := by
      have hcheck := G.dictatorIndicator_le_operationalCheckValue_add_error
        label vertex (tester.check seed)
      have harityReal : ((tester.check seed).predicate.arity : ℝ) ≤ r := by
        exact_mod_cast harity seed
      have hscale := mul_le_mul_of_nonneg_right harityReal
        (G.localEdgeError_nonneg label vertex)
      linarith
    have havg := pmfExpectation_mono tester.seedLaw hseed
    unfold SignTester.acceptanceProbability
    simp_rw [randomizedValue_ofBoolean]
    calc
      pmfExpectation tester.seedLaw (fun seed ↦
          (tester.check seed).predicate.indicator (fun position ↦
            dictator (label vertex) ((tester.check seed).queries position))) ≤
          pmfExpectation tester.seedLaw (fun seed ↦
            G.operationalCheckValue (G.dictatorLongCode label) vertex
                (tester.check seed) +
              r * G.localEdgeError label vertex) := havg
      _ = pmfExpectation tester.seedLaw (fun seed ↦
            G.operationalCheckValue (G.dictatorLongCode label) vertex
              (tester.check seed)) +
          r * G.localEdgeError label vertex := by
        rw [pmfExpectation_add, pmfExpectation_const]
  have hglobal : β ≤
      G.longCodeExperimentValue tester (G.dictatorLongCode label) +
        r * G.edgeError label := by
    calc
      β = 𝔼 _vertex : G.Vertex, β := (Fintype.expect_const β).symm
      _ ≤ 𝔼 vertex, (pmfExpectation tester.seedLaw (fun seed ↦
            G.operationalCheckValue (G.dictatorLongCode label) vertex
              (tester.check seed)) +
            r * G.localEdgeError label vertex) := by
        apply Finset.expect_le_expect
        intro vertex _
        exact (hcomplete (label vertex)).trans (hvertex vertex)
      _ = (𝔼 vertex, pmfExpectation tester.seedLaw (fun seed ↦
            G.operationalCheckValue (G.dictatorLongCode label) vertex
              (tester.check seed))) +
          r * (𝔼 vertex, G.localEdgeError label vertex) := by
        rw [Finset.expect_add_distrib, Finset.mul_expect]
      _ = G.longCodeExperimentValue tester (G.dictatorLongCode label) +
          r * G.edgeError label := by
        rw [G.longCodeExperimentValue_eq_iteratedOperational, edgeError]
  have hscaled : (r : ℝ) * G.edgeError label ≤ r * δ :=
    mul_le_mul_of_nonneg_left herror (Nat.cast_nonneg r)
  linarith

/-- Exercise 7.30(a), with the optimizing labeling chosen from the finite Unique-Games
instance: optimum at least `1-δ` gives operational long-code value at least `β-rδ`. -/
theorem longCodeExperimentValue_optimalDictator_ge [Nonempty (Fin q)]
    (tester : SignTester q) (r : ℕ)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r)
    (β δ : ℝ)
    (hcomplete : ∀ coordinate : Fin q,
      β ≤ tester.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator coordinate)))
    (hoptimum : 1 - δ ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ))) :
    β - r * δ ≤
      G.longCodeExperimentValue tester (G.dictatorLongCode G.optimalLabel) :=
  G.longCodeExperimentValue_dictator_ge_of_edgeError tester r harity β δ hcomplete
    G.optimalLabel (G.edgeError_optimalLabel_le δ hoptimum)

/-! ## Exercise 7.30(c--f): notable coordinates and convexity -/

/-- Exercise 2.48 specialized to the finite convex combination needed in Exercise 7.30(d):
stable influence of an average is at most average stable influence. -/
theorem stableInfluence_uniformExpectation_le {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (functions : ι → {−1,1}^[q] → ℝ) (coordinate : Fin q) :
    stableInfluence ρ (fun x ↦ 𝔼 index, functions index x) coordinate ≤
      𝔼 index, stableInfluence ρ (functions index) coordinate := by
  let coefficient : Finset (Fin q) → ℝ := fun S ↦
    if coordinate ∈ S then ρ ^ (S.card - 1) else 0
  have hcoefficient : ∀ S, 0 ≤ coefficient S := by
    intro S
    simp only [coefficient]
    split_ifs
    · exact pow_nonneg hρ.1 _
    · exact le_rfl
  unfold stableInfluence
  simp_rw [Finset.sum_filter]
  simpa [fourierSquareFunctional, coefficient] using
    (fourierSquareFunctional_uniformExpectation_le coefficient hcoefficient functions)

/-- Stable influence reindexes under the same coordinate permutation as Fourier coefficients. -/
theorem stableInfluence_comp_permuteInput
    (ρ : ℝ) (π : Equiv.Perm (Fin q))
    (f : {−1,1}^[q] → ℝ) (coordinate : Fin q) :
    stableInfluence ρ (f ∘ permuteInput π) coordinate =
      stableInfluence ρ f (π.symm coordinate) := by
  classical
  unfold stableInfluence
  simp_rw [fourierCoeff_comp_permuteInput]
  simp only [Finset.sum_filter]
  apply Fintype.sum_equiv π.symm.finsetCongr
  intro S
  simp [Equiv.finsetCongr_apply, permuteFinset]

/-- Coordinates notable for the averaged neighbor function at `u`; this is the corrected
`NbrNotable_u` set in Exercise 7.30(c). -/
noncomputable def neighborNotableCoordinates
    (table : G.LongCodeTable) (ε : ℝ) (vertex : G.Vertex) : Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε < stableInfluence (1 - ε)
      (G.averagedNeighborFunction table vertex).toFun coordinate

/-- Coordinates notable for an individual long code `f_v`; this is the corrected `Notable_v`
set in Exercise 7.30(e). -/
noncomputable def notableCoordinates
    (table : G.LongCodeTable) (ε : ℝ) (vertex : G.Vertex) : Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε / 2 ≤ stableInfluence (1 - ε) (table vertex).toReal coordinate

/-- Exercise 7.30(d): stable influence is convex, and permutation of the queried neighbor long
code sends coordinate `i` to `π⁻¹(i)`. -/
theorem stableInfluence_averagedNeighborFunction_le
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (vertex : G.Vertex) (coordinate : Fin q) :
    stableInfluence (1 - ε) (G.averagedNeighborFunction table vertex).toFun coordinate ≤
      𝔼 neighbor,
        stableInfluence (1 - ε)
          (table (G.neighborVertex vertex neighbor)).toReal
          ((G.permutation vertex neighbor).symm coordinate) := by
  have hρ : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hconvex := stableInfluence_uniformExpectation_le (q := q)
    (1 - ε) hρ
    (fun neighbor ↦ G.twistedLongCode table vertex neighbor) coordinate
  simpa only [averagedNeighborFunction, BoundedCubeFunction.toFun,
    twistedLongCode, stableInfluence_comp_permuteInput] using hconvex

/-- Fraction of vertices having a nonempty corrected `NbrNotable_u` set. -/
noncomputable def neighborNotableVertexFraction
    (table : G.LongCodeTable) (ε : ℝ) : ℝ :=
  𝔼 vertex, if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0

/-- Exercise 7.30(c), with the printed `s` corrected to the tester's soundness threshold `α`:
value at least `α + 2λ(ε)` forces at least a `λ(ε)` fraction of vertices to have a notable
coordinate in `g_u`. -/
theorem error_le_neighborNotableVertexFraction
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.LongCodeTable)
    (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hvalue : α + 2 * error ε ≤
      G.longCodeValue (testerFamily q hq) table) :
    error ε ≤ G.neighborNotableVertexFraction table ε := by
  have herror := htester.error_mem_Icc ε hε
  have hpointwise (vertex : G.Vertex) :
      (testerFamily q hq).acceptanceProbability
          (G.averagedNeighborFunction table vertex) ≤
        α + error ε +
          (if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0) := by
    by_cases hnotable : (G.neighborNotableCoordinates table ε vertex).Nonempty
    · have hprob := (testerFamily q hq).acceptanceProbability_mem_Icc
          (G.averagedNeighborFunction table vertex)
      simp only [hnotable, if_true]
      exact hprob.2.trans (by linarith [htester.alpha_pos, herror.1])
    · have hsmall : HasSmallStableInfluences ε ε
          (G.averagedNeighborFunction table vertex).toFun := by
        intro coordinate
        apply le_of_not_gt
        intro hlarge
        apply hnotable
        exact ⟨coordinate, by
          simp [neighborNotableCoordinates, hlarge]⟩
      have hsound := htester.noNotables_sound q hq ε hε
        (G.averagedNeighborFunction table vertex) hsmall
      simpa [hnotable] using hsound
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hupper : G.longCodeValue (testerFamily q hq) table ≤
      α + error ε + G.neighborNotableVertexFraction table ε := by
    rw [longCodeValue, neighborNotableVertexFraction]
    calc
      (𝔼 vertex,
          (testerFamily q hq).acceptanceProbability
            (G.averagedNeighborFunction table vertex)) ≤
          𝔼 vertex, (α + error ε +
            (if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0)) :=
        havg
      _ = α + error ε +
          𝔼 vertex,
            if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0 := by
        simp_rw [Finset.expect_add_distrib]
        simp
  linarith

/-- Variance of a pointwise `[-1,1]` cube function is at most one. -/
theorem boundedCubeFunction_variance_le_one {n : ℕ} (f : BoundedCubeFunction n) :
    variance f.toFun ≤ 1 := by
  rw [(variance_eq_sum_sq_fourierCoeff f.toFun).2]
  calc
    (∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) ↦ S ≠ ∅),
        fourierCoeff f.toFun S ^ 2) ≤
        ∑ S, fourierCoeff f.toFun S ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        (fun S _ _ ↦ sq_nonneg (fourierCoeff f.toFun S))
    _ ≤ 1 := f.sum_sq_fourierCoeff_le_one

/-- Stable influence of a bounded cube function is at most one. -/
theorem boundedCubeFunction_stableInfluence_le_one {n : ℕ}
    (f : BoundedCubeFunction n) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (coordinate : Fin n) :
    stableInfluence ρ f.toFun coordinate ≤ 1 := by
  rw [stableInfluence]
  calc
    (∑ S with coordinate ∈ S,
        ρ ^ (S.card - 1) * fourierCoeff f.toFun S ^ 2) ≤
        ∑ S with coordinate ∈ S, fourierCoeff f.toFun S ^ 2 := by
      apply Finset.sum_le_sum
      intro S _
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ hρ.1 hρ.2)
    _ ≤ ∑ S, fourierCoeff f.toFun S ^ 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
        (fun S _ _ ↦ sq_nonneg (fourierCoeff f.toFun S))
    _ ≤ 1 := f.sum_sq_fourierCoeff_le_one

/-- A finite averaging lemma used in Exercise 7.30(e): if a `[0,1]`-valued random variable has
mean greater than `ε`, then it exceeds `ε/2` with probability greater than `ε/2`. -/
theorem half_lt_thresholdProbability_of_lt_expect
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (values : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hvalues : ∀ index, values index ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ε < 𝔼 index, values index) :
    ε / 2 < 𝔼 index, if ε / 2 ≤ values index then (1 : ℝ) else 0 := by
  have hpointwise (index : ι) :
      values index ≤ ε / 2 + if ε / 2 ≤ values index then (1 : ℝ) else 0 := by
    by_cases hlarge : ε / 2 ≤ values index
    · simp [hlarge]
      linarith [(hvalues index).2]
    · simpa [hlarge] using le_of_lt (lt_of_not_ge hlarge)
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset ι)) fun index _ ↦ hpointwise index
  have hupper : (𝔼 index, values index) ≤
      ε / 2 + 𝔼 index, if ε / 2 ≤ values index then (1 : ℝ) else 0 := by
    calc
      (𝔼 index, values index) ≤
          𝔼 index, (ε / 2 +
            if ε / 2 ≤ values index then (1 : ℝ) else 0) := havg
      _ = ε / 2 +
          𝔼 index, if ε / 2 ≤ values index then (1 : ℝ) else 0 := by
        rw [Finset.expect_add_distrib]
        simp
  linarith

/-- Probability, over a uniform neighbor occurrence, that `π⁻¹(i)` belongs to the corrected
`Notable_v` set. -/
noncomputable def notableNeighborProbability
    (table : G.LongCodeTable) (ε : ℝ) (vertex : G.Vertex)
    (coordinate : Fin q) : ℝ :=
  𝔼 neighbor,
    if (G.permutation vertex neighbor).symm coordinate ∈
        G.notableCoordinates table ε (G.neighborVertex vertex neighbor)
    then 1 else 0

/-- Exercise 7.30(e), with the printed `Notable_u` corrected to `Notable_v`: a coordinate notable
for `g_u` is transported into the neighbor's notable set with probability at least `ε/2`. -/
theorem half_epsilon_le_notableNeighborProbability
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (vertex : G.Vertex) (coordinate : Fin q)
    (hcoordinate : coordinate ∈ G.neighborNotableCoordinates table ε vertex) :
    ε / 2 ≤ G.notableNeighborProbability table ε vertex coordinate := by
  have hρ : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hnotable : ε < stableInfluence (1 - ε)
      (G.averagedNeighborFunction table vertex).toFun coordinate :=
    (Finset.mem_filter.mp hcoordinate).2
  have hmean : ε < 𝔼 neighbor,
      stableInfluence (1 - ε)
        (table (G.neighborVertex vertex neighbor)).toReal
        ((G.permutation vertex neighbor).symm coordinate) :=
    hnotable.trans_le
      (G.stableInfluence_averagedNeighborFunction_le table ε hε vertex coordinate)
  have hthreshold := half_lt_thresholdProbability_of_lt_expect
    (fun neighbor ↦ stableInfluence (1 - ε)
      (table (G.neighborVertex vertex neighbor)).toReal
      ((G.permutation vertex neighbor).symm coordinate))
    ε hε.1 (fun neighbor ↦ ⟨stableInfluence_nonneg (1 - ε) hρ _ _, by
      change stableInfluence (1 - ε)
        (BoundedCubeFunction.ofBoolean
          (table (G.neighborVertex vertex neighbor))).toFun
        ((G.permutation vertex neighbor).symm coordinate) ≤ 1
      exact boundedCubeFunction_stableInfluence_le_one
        (BoundedCubeFunction.ofBoolean
          (table (G.neighborVertex vertex neighbor)))
        (1 - ε) hρ ((G.permutation vertex neighbor).symm coordinate)⟩) hmean
  apply le_of_lt
  simpa [notableNeighborProbability, notableCoordinates] using hthreshold

/-- Exercise 7.30(f), first bound: `NbrNotable_u` has cardinality at most `1/ε²`. -/
theorem card_neighborNotableCoordinates_le
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.neighborNotableCoordinates table ε vertex).card : ℝ) ≤ 1 / ε ^ 2 := by
  let large := Finset.univ.filter fun coordinate : Fin q ↦
    ε ≤ stableInfluence (1 - ε)
      (G.averagedNeighborFunction table vertex).toFun coordinate
  have hsubset : G.neighborNotableCoordinates table ε vertex ⊆ large := by
    intro coordinate hcoordinate
    have hlarge := (Finset.mem_filter.mp hcoordinate).2
    simp [large, le_of_lt hlarge]
  calc
    ((G.neighborNotableCoordinates table ε vertex).card : ℝ) ≤
        (large.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
    _ ≤ 1 / (ε * ε) := by
      simpa [large] using card_stableInfluence_ge_le
        (G.averagedNeighborFunction table vertex).toFun
        (boundedCubeFunction_variance_le_one
          (G.averagedNeighborFunction table vertex))
        ε ε hε hε
    _ = 1 / ε ^ 2 := by ring

/-- Exercise 7.30(f), second bound: `Notable_u` has cardinality at most `2/ε²`. -/
theorem card_notableCoordinates_le
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.notableCoordinates table ε vertex).card : ℝ) ≤ 2 / ε ^ 2 := by
  have hhalf : ε / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hbound := card_stableInfluence_ge_le
    (table vertex).toReal
    (boundedCubeFunction_variance_le_one
      (BoundedCubeFunction.ofBoolean (table vertex)))
    ε (ε / 2) hε hhalf
  change ((Finset.univ.filter fun coordinate : Fin q ↦
    ε / 2 ≤ stableInfluence (1 - ε) (table vertex).toReal coordinate).card : ℝ) ≤ _
  calc
    _ ≤ 1 / (ε * (ε / 2)) := hbound
    _ = 2 / ε ^ 2 := by field_simp [ne_of_gt hε.1]

/-- Candidate labels used by the randomized decoding assignment in Exercise 7.30(g). -/
noncomputable def decodingCandidates
    (table : G.LongCodeTable) (ε : ℝ) (vertex : G.Vertex) : Finset (Fin q) :=
  G.notableCoordinates table ε vertex ∪
    G.neighborNotableCoordinates table ε vertex

/-- Exercise 7.30(f), exact `O(1/ε²)` estimate: every decoding candidate set has cardinality at
most `3/ε²`. -/
theorem card_decodingCandidates_le
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.decodingCandidates table ε vertex).card : ℝ) ≤ 3 / ε ^ 2 := by
  calc
    ((G.decodingCandidates table ε vertex).card : ℝ) ≤
        (G.notableCoordinates table ε vertex).card +
          (G.neighborNotableCoordinates table ε vertex).card := by
      exact_mod_cast Finset.card_union_le
        (G.notableCoordinates table ε vertex)
        (G.neighborNotableCoordinates table ε vertex)
    _ ≤ 2 / ε ^ 2 + 1 / ε ^ 2 := add_le_add
      (G.card_notableCoordinates_le table ε hε vertex)
      (G.card_neighborNotableCoordinates_le table ε hε vertex)
    _ = 3 / ε ^ 2 := by ring

/-! ## Exercise 7.30(g): randomized decoding -/

/-- Uniform expectation on a nonempty finite candidate set, with an explicit default value for
the empty case. -/
noncomputable def finiteCandidateExpectation {α : Type*}
    (candidates : Finset α) (default : α) (value : α → ℝ) : ℝ :=
  if candidates.Nonempty then 𝔼 candidate ∈ candidates, value candidate else value default

/-- The actual finite law used by randomized decoding: uniform on a nonempty candidate set and
the point mass at the explicit default when that set is empty. -/
noncomputable def finiteCandidatePMF {α : Type*} [DecidableEq α]
    (candidates : Finset α) (default : α) : PMF α :=
  if hnonempty : candidates.Nonempty then
    PMF.uniformOfFinset candidates hnonempty
  else PMF.pure default

/-- The candidate-set formula is the expectation under the actual finite decoding law. -/
theorem pmfExpectation_finiteCandidatePMF {α : Type*}
    [Fintype α] [DecidableEq α]
    (candidates : Finset α) (default : α) (value : α → ℝ) :
    pmfExpectation (finiteCandidatePMF candidates default) value =
      finiteCandidateExpectation candidates default value := by
  classical
  rw [finiteCandidatePMF, finiteCandidateExpectation]
  split_ifs with hnonempty
  · rw [Finset.expect_eq_sum_div_card]
    unfold pmfExpectation
    have hmass (candidate : α) :
        (PMF.uniformOfFinset candidates hnonempty candidate).toReal =
          if candidate ∈ candidates then (candidates.card : ℝ)⁻¹ else 0 := by
      rw [PMF.uniformOfFinset_apply]
      split_ifs <;> simp [ENNReal.toReal_inv]
    simp_rw [hmass]
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.mul_sum]
    ring
  · unfold pmfExpectation
    rw [Fintype.sum_eq_single default]
    · simp [PMF.pure_apply]
    · intro candidate hne
      simp [PMF.pure_apply, hne]

/-- Candidate expectation preserves nonnegativity. -/
theorem finiteCandidateExpectation_nonneg {α : Type*}
    (candidates : Finset α) (default : α) (value : α → ℝ)
    (hvalue : ∀ candidate, 0 ≤ value candidate) :
    0 ≤ finiteCandidateExpectation candidates default value := by
  rw [finiteCandidateExpectation]
  split_ifs with hnonempty
  · exact Finset.expect_nonneg fun candidate _ ↦ hvalue candidate
  · exact hvalue default

/-- Selecting one prescribed satisfying pair gives a lower bound on the independent uniform
candidate-pair success probability. -/
theorem finiteCandidatePairExpectation_ge
    {α : Type*}
    (first second : Finset α) (default : α)
    (relation : α → α → Prop) [DecidableRel relation]
    {a b : α} (ha : a ∈ first) (hb : b ∈ second) (hab : relation a b) :
    1 / ((first.card : ℝ) * second.card) ≤
      finiteCandidateExpectation first default fun x ↦
        finiteCandidateExpectation second default fun y ↦
          if relation x y then 1 else 0 := by
  classical
  have hfirst : first.Nonempty := ⟨a, ha⟩
  have hsecond : second.Nonempty := ⟨b, hb⟩
  rw [finiteCandidateExpectation, if_pos hfirst,
    Finset.expect_eq_sum_div_card]
  have hinnerNonneg (x : α) :
      0 ≤ finiteCandidateExpectation second default fun y ↦
        if relation x y then 1 else 0 :=
    finiteCandidateExpectation_nonneg second default _ fun y ↦ by
      split <;> norm_num
  have hsum : finiteCandidateExpectation second default (fun y ↦
      if relation a y then 1 else 0) ≤
      ∑ x ∈ first, finiteCandidateExpectation second default fun y ↦
        if relation x y then 1 else 0 := by
    exact Finset.single_le_sum (fun x _ ↦ hinnerNonneg x) ha
  have hinner : 1 / (second.card : ℝ) ≤
      finiteCandidateExpectation second default fun y ↦
        if relation a y then 1 else 0 := by
    rw [finiteCandidateExpectation, if_pos hsecond,
      Finset.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hone : (1 : ℝ) ≤ ∑ y ∈ second, if relation a y then 1 else 0 := by
      have := Finset.single_le_sum
        (s := second) (f := fun y ↦ if relation a y then (1 : ℝ) else 0)
        (fun y _ ↦ by split <;> norm_num) hb
      simpa [hab] using this
    exact hone
  have hcardFirst : (0 : ℝ) < first.card := by exact_mod_cast hfirst.card_pos
  have hcardSecond : (0 : ℝ) < second.card := by exact_mod_cast hsecond.card_pos
  calc
    1 / ((first.card : ℝ) * second.card) =
        (1 / (second.card : ℝ)) / first.card := by
      field_simp
    _ ≤ (finiteCandidateExpectation second default fun y ↦
        if relation a y then 1 else 0) / first.card :=
      div_le_div_of_nonneg_right hinner hcardFirst.le
    _ ≤ (∑ x ∈ first, finiteCandidateExpectation second default fun y ↦
        if relation x y then 1 else 0) / first.card :=
      div_le_div_of_nonneg_right hsum hcardFirst.le

/-- Success probability on one directed Unique Games edge for an arbitrary finite family of
candidate-label sets. -/
noncomputable def candidateDecodingEdgeValue
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) : ℝ :=
  finiteCandidateExpectation (candidates vertex) default fun sourceLabel ↦
    finiteCandidateExpectation
      (candidates (G.neighborVertex vertex neighbor)) default fun targetLabel ↦
        if G.permutation vertex neighbor targetLabel = sourceLabel then 1 else 0

/-- Candidate decoding gives a nonnegative success probability on every directed edge. -/
theorem candidateDecodingEdgeValue_nonneg
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
    0 ≤ G.candidateDecodingEdgeValue candidates default vertex neighbor := by
  apply finiteCandidateExpectation_nonneg
  intro sourceLabel
  apply finiteCandidateExpectation_nonneg
  intro targetLabel
  split <;> norm_num

/-- Per-vertex decoding law for an arbitrary finite family of candidate-label sets. -/
noncomputable def candidateDecodingLabelLaw
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q)
    (vertex : G.Vertex) : PMF (Fin q) :=
  finiteCandidatePMF (candidates vertex) default

noncomputable local instance candidateDecodingLabelingFintype :
    Fintype (G.Vertex → Fin q) := by
  classical
  exact Pi.instFintype

/-- One global independent product labeling induced by an arbitrary candidate-set family. -/
noncomputable def candidateDecodingAssignmentLaw
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q) :
    PMF (G.Vertex → Fin q) := by
  classical
  letI : Fintype (G.Vertex → Fin q) := Pi.instFintype
  exact independentProductPMF (G.candidateDecodingLabelLaw candidates default)

/-- Each edge marginal of the global candidate-decoding assignment is its nested finite
candidate expectation. -/
theorem pmfExpectation_candidateDecodingAssignmentLaw_edge
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
    pmfExpectation (G.candidateDecodingAssignmentLaw candidates default) (fun label ↦
        if G.permutation vertex neighbor
            (label (G.neighborVertex vertex neighbor)) = label vertex
          then 1 else 0) =
      G.candidateDecodingEdgeValue candidates default vertex neighbor := by
  classical
  letI : Fintype (G.Vertex → Fin q) := Pi.instFintype
  rw [candidateDecodingAssignmentLaw]
  calc
    pmfExpectation
        (independentProductPMF (G.candidateDecodingLabelLaw candidates default))
        (fun label ↦
          if G.permutation vertex neighbor
              (label (G.neighborVertex vertex neighbor)) = label vertex
            then 1 else 0) =
        pmfExpectation (G.candidateDecodingLabelLaw candidates default vertex)
          fun sourceLabel ↦
            pmfExpectation
              (G.candidateDecodingLabelLaw candidates default
                (G.neighborVertex vertex neighbor)) fun targetLabel ↦
                  if G.permutation vertex neighbor targetLabel = sourceLabel
                    then 1 else 0 :=
      pmfExpectation_independentProductPMF_two_coordinates
        (G.candidateDecodingLabelLaw candidates default) vertex
        (G.neighborVertex vertex neighbor) (G.neighbor_ne vertex neighbor)
        (fun sourceLabel targetLabel ↦
          if G.permutation vertex neighbor targetLabel = sourceLabel then 1 else 0)
    _ = G.candidateDecodingEdgeValue candidates default vertex neighbor := by
      rw [candidateDecodingLabelLaw, pmfExpectation_finiteCandidatePMF]
      apply congrArg
      funext sourceLabel
      rw [candidateDecodingLabelLaw, pmfExpectation_finiteCandidatePMF]

/-- Success probability of the independent decoded labels on one directed Unique Games edge. -/
noncomputable def decodingEdgeValue
    (table : G.LongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) : ℝ :=
  G.candidateDecodingEdgeValue (G.decodingCandidates table ε) default vertex neighbor

/-- Every decoded edge success probability is nonnegative. -/
theorem decodingEdgeValue_nonneg
    (table : G.LongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
    0 ≤ G.decodingEdgeValue table ε default vertex neighbor :=
  G.candidateDecodingEdgeValue_nonneg
    (G.decodingCandidates table ε) default vertex neighbor

/-- The nested regular-edge success fraction of one deterministic labeling is its underlying
Unique-Games CSP value, cast to the analytic real-number representation. -/
theorem neighborhoodSuccessValue_eq_cspValue
    (label : G.Vertex → Fin q) :
    (Finset.univ.expect fun vertex : G.Vertex ↦
      Finset.univ.expect fun neighbor : G.Neighbor vertex ↦
      if G.permutation vertex neighbor
          (label (G.neighborVertex vertex neighbor)) = label vertex
        then (1 : ℝ) else 0) =
      ((((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ)) := by
  have hpointwise (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
      (if G.permutation vertex neighbor
          (label (G.neighborVertex vertex neighbor)) = label vertex
        then (1 : ℝ) else 0) =
        1 - G.edgeFailureIndicator label vertex neighbor := by
    by_cases hsatisfied : G.permutation vertex neighbor
        (label (G.neighborVertex vertex neighbor)) = label vertex <;>
      simp [edgeFailureIndicator, hsatisfied]
  calc
    (Finset.univ.expect fun vertex : G.Vertex ↦
      Finset.univ.expect fun neighbor : G.Neighbor vertex ↦
      if G.permutation vertex neighbor
          (label (G.neighborVertex vertex neighbor)) = label vertex
        then (1 : ℝ) else 0) =
        Finset.univ.expect (fun vertex : G.Vertex ↦
          Finset.univ.expect (fun neighbor : G.Neighbor vertex ↦
            (1 : ℝ) - G.edgeFailureIndicator label vertex neighbor)) := by
      refine Finset.expect_congr rfl ?_
      intro source _
      refine Finset.expect_congr rfl ?_
      intro edge _
      exact hpointwise source edge
    _ = Finset.univ.expect (fun vertex : G.Vertex ↦
        (1 : ℝ) - G.localEdgeError label vertex) := by
      refine Finset.expect_congr rfl ?_
      intro source _
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
      rfl
    _ = 1 - G.edgeError label := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
      rfl
    _ = ((((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ)) := by
      rw [G.edgeError_eq_one_sub_value]
      ring

/-- Expected Unique Games value of the independent product labeling induced by an arbitrary
finite candidate-set family. -/
noncomputable def candidateDecodingValue
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q) : ℝ :=
  𝔼 vertex, 𝔼 neighbor,
    G.candidateDecodingEdgeValue candidates default vertex neighbor

/-- The analytic candidate-decoding value is the expected ordinary Unique Games value under one
global product labeling. -/
theorem pmfExpectation_candidateDecodingAssignmentLaw_value
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q) :
    pmfExpectation (G.candidateDecodingAssignmentLaw candidates default) (fun label ↦
        ((((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ))) =
      G.candidateDecodingValue candidates default := by
  classical
  let law := G.candidateDecodingAssignmentLaw candidates default
  calc
    pmfExpectation law (fun label ↦
        ((((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ))) =
        pmfExpectation law (fun label ↦ 𝔼 vertex, 𝔼 neighbor,
          if G.permutation vertex neighbor
              (label (G.neighborVertex vertex neighbor)) = label vertex
            then (1 : ℝ) else 0) := by
      apply congrArg (pmfExpectation law)
      funext label
      exact (G.neighborhoodSuccessValue_eq_cspValue label).symm
    _ = 𝔼 vertex, pmfExpectation law (fun label ↦ 𝔼 neighbor,
          if G.permutation vertex neighbor
              (label (G.neighborVertex vertex neighbor)) = label vertex
            then (1 : ℝ) else 0) :=
      (fintypeExpectation_pmfExpectation_comm law _).symm
    _ = 𝔼 vertex, 𝔼 neighbor, pmfExpectation law (fun label ↦
          if G.permutation vertex neighbor
              (label (G.neighborVertex vertex neighbor)) = label vertex
            then (1 : ℝ) else 0) := by
      apply Finset.expect_congr rfl
      intro vertex _
      exact (fintypeExpectation_pmfExpectation_comm law _).symm
    _ = 𝔼 vertex, 𝔼 neighbor,
        G.candidateDecodingEdgeValue candidates default vertex neighbor := by
      apply Finset.expect_congr rfl
      intro vertex _
      apply Finset.expect_congr rfl
      intro neighbor _
      exact G.pmfExpectation_candidateDecodingAssignmentLaw_edge
        candidates default vertex neighbor
    _ = G.candidateDecodingValue candidates default := rfl

/-- Every candidate-family randomized decoding is bounded by the finite Unique Games optimum. -/
theorem candidateDecodingValue_le_optimum
    [Nonempty (Fin q)]
    (candidates : G.Vertex → Finset (Fin q)) (default : Fin q) :
    G.candidateDecodingValue candidates default ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) := by
  classical
  rw [← G.pmfExpectation_candidateDecodingAssignmentLaw_value candidates default]
  calc
    pmfExpectation (G.candidateDecodingAssignmentLaw candidates default) (fun label ↦
        ((((G.toFiniteUniqueGame).toCSPInstance.value label : ℚ) : ℝ))) ≤
        pmfExpectation (G.candidateDecodingAssignmentLaw candidates default) (fun _ ↦
          ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ))) :=
      pmfExpectation_mono _ fun label ↦ by
        exact_mod_cast (G.toFiniteUniqueGame).toCSPInstance.value_le_optimum label
    _ = ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) :=
      pmfExpectation_const _ _

/-- Value of the independently randomized decoding assignment for the regular Unique Games
instance. -/
noncomputable def decodingValue
    (table : G.LongCodeTable) (ε : ℝ) (default : Fin q) : ℝ :=
  G.candidateDecodingValue (G.decodingCandidates table ε) default

/-- A single global deterministic labeling has value at least the randomized decoding value;
equivalently the latter is bounded by the finite Unique-Games optimum. -/
theorem decodingValue_le_optimum
    [Nonempty (Fin q)]
    (table : G.LongCodeTable) (ε : ℝ) (default : Fin q) :
    G.decodingValue table ε default ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) :=
  G.candidateDecodingValue_le_optimum
    (G.decodingCandidates table ε) default

/-- A cardinality bound `|C| ≤ 3/ε²` for a nonempty set gives the reciprocal lower bound used
by randomized decoding. -/
theorem epsilon_sq_div_three_le_inv_card
    {α : Type*} (candidates : Finset α) (ε : ℝ) (hε : 0 < ε)
    (hnonempty : candidates.Nonempty)
    (hcard : (candidates.card : ℝ) ≤ 3 / ε ^ 2) :
    ε ^ 2 / 3 ≤ 1 / (candidates.card : ℝ) := by
  have hcardPos : (0 : ℝ) < candidates.card := by exact_mod_cast hnonempty.card_pos
  have hsqNe : ε ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hε)
  have hmul := mul_le_mul_of_nonneg_right hcard (sq_nonneg ε)
  have hcancel : (3 / ε ^ 2) * ε ^ 2 = (3 : ℝ) :=
    div_mul_cancel₀ 3 hsqNe
  rw [hcancel] at hmul
  apply (le_div_iff₀ hcardPos).2
  nlinarith

/-- If the decoded source coordinate and its transported target coordinate are both candidates,
the decoded edge succeeds with probability at least `ε⁴/9`. -/
theorem epsilon_pow_four_div_nine_le_decodingEdgeValue
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (default : Fin q) (vertex : G.Vertex) (neighbor : G.Neighbor vertex)
    (coordinate : Fin q)
    (hsource : coordinate ∈ G.neighborNotableCoordinates table ε vertex)
    (htarget : (G.permutation vertex neighbor).symm coordinate ∈
      G.notableCoordinates table ε (G.neighborVertex vertex neighbor)) :
    ε ^ 4 / 9 ≤ G.decodingEdgeValue table ε default vertex neighbor := by
  let sourceCandidates := G.decodingCandidates table ε vertex
  let targetCandidates :=
    G.decodingCandidates table ε (G.neighborVertex vertex neighbor)
  let targetCoordinate := (G.permutation vertex neighbor).symm coordinate
  have hsourceCandidate : coordinate ∈ sourceCandidates := by
    simp [sourceCandidates, decodingCandidates, hsource]
  have htargetCandidate : targetCoordinate ∈ targetCandidates := by
    simp [targetCandidates, targetCoordinate, decodingCandidates, htarget]
  have hsourceNonempty : sourceCandidates.Nonempty := ⟨coordinate, hsourceCandidate⟩
  have htargetNonempty : targetCandidates.Nonempty :=
    ⟨targetCoordinate, htargetCandidate⟩
  have hsourceInv : ε ^ 2 / 3 ≤ 1 / (sourceCandidates.card : ℝ) :=
    epsilon_sq_div_three_le_inv_card sourceCandidates ε hε.1 hsourceNonempty
      (G.card_decodingCandidates_le table ε hε vertex)
  have htargetInv : ε ^ 2 / 3 ≤ 1 / (targetCandidates.card : ℝ) :=
    epsilon_sq_div_three_le_inv_card targetCandidates ε hε.1 htargetNonempty
      (G.card_decodingCandidates_le table ε hε
        (G.neighborVertex vertex neighbor))
  have hpair : 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) ≤
      G.decodingEdgeValue table ε default vertex neighbor := by
    simpa [decodingEdgeValue, candidateDecodingEdgeValue, sourceCandidates, targetCandidates,
      targetCoordinate] using
      finiteCandidatePairExpectation_ge sourceCandidates targetCandidates default
        (fun sourceLabel targetLabel ↦
          G.permutation vertex neighbor targetLabel = sourceLabel)
        hsourceCandidate htargetCandidate (by simp [targetCoordinate])
  have hsourceInvNonneg : 0 ≤ 1 / (sourceCandidates.card : ℝ) := by positivity
  have hbaseNonneg : 0 ≤ ε ^ 2 / 3 := by positivity
  calc
    ε ^ 4 / 9 = (ε ^ 2 / 3) * (ε ^ 2 / 3) := by ring
    _ ≤ (1 / (sourceCandidates.card : ℝ)) *
        (1 / (targetCandidates.card : ℝ)) :=
      mul_le_mul hsourceInv htargetInv hbaseNonneg hsourceInvNonneg
    _ = 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) := by
      field_simp
    _ ≤ G.decodingEdgeValue table ε default vertex neighbor := hpair

/-- Expected decoded edge value from one source vertex. -/
noncomputable def decodingVertexValue
    (table : G.LongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) : ℝ :=
  𝔼 neighbor, G.decodingEdgeValue table ε default vertex neighbor

/-- A vertex with nonempty `NbrNotable_u` contributes at least `ε⁵/18` to the randomized
decoding value. -/
theorem epsilon_pow_five_div_eighteen_le_decodingVertexValue
    (table : G.LongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (default : Fin q) (vertex : G.Vertex)
    (hnotable : (G.neighborNotableCoordinates table ε vertex).Nonempty) :
    ε ^ 5 / 18 ≤ G.decodingVertexValue table ε default vertex := by
  let coordinate := Classical.choose hnotable
  have hcoordinate : coordinate ∈ G.neighborNotableCoordinates table ε vertex :=
    Classical.choose_spec hnotable
  have hpointwise (neighbor : G.Neighbor vertex) :
      ε ^ 4 / 9 *
          (if (G.permutation vertex neighbor).symm coordinate ∈
              G.notableCoordinates table ε (G.neighborVertex vertex neighbor)
            then 1 else 0) ≤
        G.decodingEdgeValue table ε default vertex neighbor := by
    by_cases htarget : (G.permutation vertex neighbor).symm coordinate ∈
        G.notableCoordinates table ε (G.neighborVertex vertex neighbor)
    · simpa [htarget] using
        G.epsilon_pow_four_div_nine_le_decodingEdgeValue
          table ε hε default vertex neighbor coordinate hcoordinate htarget
    · simp [htarget, G.decodingEdgeValue_nonneg table ε default vertex neighbor]
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset (G.Neighbor vertex)))
    fun neighbor _ ↦ hpointwise neighbor
  have hmatch : ε / 2 ≤
      G.notableNeighborProbability table ε vertex coordinate :=
    G.half_epsilon_le_notableNeighborProbability table ε
      ⟨hε.1.le, hε.2⟩ vertex coordinate hcoordinate
  calc
    ε ^ 5 / 18 = (ε ^ 4 / 9) * (ε / 2) := by ring
    _ ≤ (ε ^ 4 / 9) *
        G.notableNeighborProbability table ε vertex coordinate :=
      mul_le_mul_of_nonneg_left hmatch (by positivity)
    _ = 𝔼 neighbor, ε ^ 4 / 9 *
        (if (G.permutation vertex neighbor).symm coordinate ∈
            G.notableCoordinates table ε (G.neighborVertex vertex neighbor)
          then 1 else 0) := by
      rw [notableNeighborProbability, Finset.mul_expect]
    _ ≤ 𝔼 neighbor, G.decodingEdgeValue table ε default vertex neighbor := havg

/-- Exercise 7.30(g), quantitative decoding conclusion: value at least `α + 2λ(ε)` produces an
independent randomized Unique Games labeling of value at least `λ(ε) ε⁵ / 18`. -/
theorem error_mul_epsilon_pow_five_div_eighteen_le_decodingValue
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.LongCodeTable)
    (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + 2 * error ε ≤
      G.longCodeValue (testerFamily q hq) table) :
    error ε * ε ^ 5 / 18 ≤
      G.decodingValue table ε ⟨0, hq⟩ := by
  let default : Fin q := ⟨0, hq⟩
  have hfraction : error ε ≤ G.neighborNotableVertexFraction table ε :=
    G.error_le_neighborNotableVertexFraction htester hq table ε
      ⟨hε.1.le, hε.2⟩ hvalue
  have hpointwise (vertex : G.Vertex) :
      (if (G.neighborNotableCoordinates table ε vertex).Nonempty
        then ε ^ 5 / 18 else 0) ≤
        G.decodingVertexValue table ε default vertex := by
    by_cases hnotable : (G.neighborNotableCoordinates table ε vertex).Nonempty
    · simpa [hnotable] using
        G.epsilon_pow_five_div_eighteen_le_decodingVertexValue
          table ε hε default vertex hnotable
    · simpa [hnotable, decodingVertexValue] using
        (Finset.expect_nonneg fun neighbor _ ↦
          G.decodingEdgeValue_nonneg table ε default vertex neighbor)
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hfractionBound :
      G.neighborNotableVertexFraction table ε * (ε ^ 5 / 18) ≤
        G.decodingValue table ε default := by
    rw [neighborNotableVertexFraction, decodingValue]
    calc
      (𝔼 vertex,
          if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0) *
          (ε ^ 5 / 18) =
          𝔼 vertex,
            (if (G.neighborNotableCoordinates table ε vertex).Nonempty then 1 else 0) *
              (ε ^ 5 / 18) := Finset.expect_mul _ _ _
      _ = 𝔼 vertex,
          if (G.neighborNotableCoordinates table ε vertex).Nonempty
            then ε ^ 5 / 18 else 0 := by
        apply Finset.expect_congr rfl
        intro vertex _
        split <;> simp_all
      _ ≤ 𝔼 vertex, 𝔼 neighbor,
          G.decodingEdgeValue table ε default vertex neighbor := by
        simpa [decodingVertexValue] using havg
  have hscale : 0 ≤ ε ^ 5 / 18 :=
    div_nonneg (pow_nonneg hε.1.le _) (by norm_num)
  calc
    error ε * ε ^ 5 / 18 = error ε * (ε ^ 5 / 18) := by ring
    _ ≤ G.neighborNotableVertexFraction table ε * (ε ^ 5 / 18) :=
      mul_le_mul_of_nonneg_right hfraction hscale
    _ ≤ G.decodingValue table ε default := hfractionBound
    _ = G.decodingValue table ε ⟨0, hq⟩ := rfl

/-- Exercise 7.30(g), deterministic decoding conclusion: the global product law and finite
maximization extract one ordinary labeling, so the quantitative decoded value lower-bounds the
actual Unique-Games optimum. -/
theorem error_mul_epsilon_pow_five_div_eighteen_le_optimum
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    [Nonempty (Fin q)]
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.LongCodeTable)
    (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + 2 * error ε ≤
      G.longCodeValue (testerFamily q hq) table) :
    error ε * ε ^ 5 / 18 ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) := by
  exact (G.error_mul_epsilon_pow_five_div_eighteen_le_decodingValue
    htester hq table ε hε hvalue).trans
      (G.decodingValue_le_optimum table ε ⟨0, hq⟩)

end RegularUniqueGame

/-! ## Exercise 7.31: clone scopes and collision removal -/

/-- Coordinates other than two distinguished query positions. -/
abbrev CloneRest (r : ℕ) (first second : Fin r) :=
  {coordinate : Fin r // coordinate ≠ first ∧ coordinate ≠ second}

/-- Split a clone tuple into its values at two distinct positions and all remaining values. -/
def clonePairEquiv (r M : ℕ) (first second : Fin r) (hne : first ≠ second) :
    (Fin r → Fin M) ≃
      Fin M × (Fin M × (CloneRest r first second → Fin M)) where
  toFun clones :=
    (clones first, clones second, fun coordinate ↦ clones coordinate.1)
  invFun data coordinate :=
    if hfirst : coordinate = first then data.1
    else if hsecond : coordinate = second then data.2.1
    else data.2.2 ⟨coordinate, hfirst, hsecond⟩
  left_inv clones := by
    funext coordinate
    by_cases hfirst : coordinate = first
    · subst coordinate
      simp
    · by_cases hsecond : coordinate = second
      · subst coordinate
        simp [hfirst]
      · simp [hfirst, hsecond]
  right_inv data := by
    rcases data with ⟨firstClone, secondClone, rest⟩
    simp only [Prod.mk.injEq]
    constructor
    · simp
    · constructor
      · simp [Ne.symm hne]
      · funext coordinate
        simp [coordinate.2.1, coordinate.2.2]

private theorem fintype_expect_prod {α β : Type*} [Fintype α] [Fintype β]
    (value : α × β → ℝ) :
    (𝔼 pair, value pair) = 𝔼 first, 𝔼 second, value (first, second) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The first `a` coordinates inside `Fin r`, under an explicit arity bound. -/
def finInitialSegmentEquiv (a r : ℕ) (h : a ≤ r) :
    Fin a ≃ {index : Fin r // index.1 < a} where
  toFun index := ⟨Fin.castLE h index, index.2⟩
  invFun index := ⟨index.1.1, index.2⟩
  left_inv _index := Fin.ext rfl
  right_inv _index := Subtype.ext (Fin.ext rfl)

/-- Split a padded clone tuple into its first `a` coordinates and the unused padding. -/
def paddedCloneTupleEquiv (a r M : ℕ) (h : a ≤ r) :
    (Fin r → Fin M) ≃
      (Fin a → Fin M) × ({index : Fin r // ¬index.1 < a} → Fin M) :=
  (Equiv.piEquivPiSubtypeProd (fun index : Fin r ↦ index.1 < a)
      (fun _ ↦ Fin M)).trans
    (Equiv.prodCongr
      (Equiv.arrowCongr (finInitialSegmentEquiv a r h).symm (Equiv.refl (Fin M)))
      (Equiv.refl _))

@[simp] theorem paddedCloneTupleEquiv_fst_apply
    (a r M : ℕ) (h : a ≤ r) (clones : Fin r → Fin M) (position : Fin a) :
    (paddedCloneTupleEquiv a r M h clones).1 position =
      clones (Fin.castLE h position) := by
  rfl

/-- A uniformly random padded clone tuple restricts to the uniform law on the actually queried
coordinates. -/
theorem uniformPaddedCloneExpectation
    (a r M : ℕ) (h : a ≤ r) (hM : 0 < M)
    (value : (Fin a → Fin M) → ℝ) :
    (𝔼 clones : Fin r → Fin M,
      value (fun position ↦ clones (Fin.castLE h position))) =
      𝔼 clones : Fin a → Fin M, value clones := by
  let split := paddedCloneTupleEquiv a r M h
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  calc
    (𝔼 clones : Fin r → Fin M,
      value (fun position ↦ clones (Fin.castLE h position))) =
        𝔼 data : (Fin a → Fin M) ×
            ({index : Fin r // ¬index.1 < a} → Fin M),
          value data.1 := by
      apply Fintype.expect_equiv split
      intro clones
      congr 1
    _ = 𝔼 clones : Fin a → Fin M, value clones := by
      rw [fintype_expect_prod]
      simp

/-- Two distinct coordinates of a uniformly random clone tuple agree with probability exactly
`1/M`. -/
theorem uniformCloneTuple_pair_eq_probability
    (r M : ℕ) (hM : 0 < M) (first second : Fin r) (hne : first ≠ second) :
    (𝔼 clones : Fin r → Fin M,
      if clones first = clones second then (1 : ℝ) else 0) = 1 / M := by
  let split := clonePairEquiv r M first second hne
  calc
    (𝔼 clones : Fin r → Fin M,
        if clones first = clones second then (1 : ℝ) else 0) =
        𝔼 data : Fin M × (Fin M × (CloneRest r first second → Fin M)),
          if data.1 = data.2.1 then (1 : ℝ) else 0 := by
      apply Fintype.expect_equiv split
      intro clones
      rfl
    _ = 1 / M := by
      haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      haveI : Nonempty (CloneRest r first second → Fin M) := inferInstance
      rw [fintype_expect_prod]
      simp_rw [fintype_expect_prod]
      have hrest (a b : Fin M) :
          (𝔼 _rest : CloneRest r first second → Fin M,
            if a = b then (1 : ℝ) else 0) = if a = b then 1 else 0 :=
        Fintype.expect_const _
      have hsecond (a : Fin M) :
          (𝔼 b : Fin M, if a = b then (1 : ℝ) else 0) = 1 / M := by
        rw [Fintype.expect_ite_eq]
        simp [Fintype.card_fin]
      simp_rw [hrest, hsecond]
      simp

/-- Uniform probability that a clone tuple is not injective. -/
noncomputable def cloneTupleCollisionProbability (r M : ℕ) : ℝ :=
  𝔼 clones : Fin r → Fin M, if Function.Injective clones then 0 else 1

/-- Exercise 7.31(b), birthday/union bound: independently uniform clone indices collide with
probability at most `r²/M`. -/
theorem cloneTupleCollisionProbability_le
    (r M : ℕ) (hM : 0 < M) :
    cloneTupleCollisionProbability r M ≤ (r : ℝ) ^ 2 / M := by
  classical
  have hpointwise (clones : Fin r → Fin M) :
      (if Function.Injective clones then (0 : ℝ) else 1) ≤
        ∑ first : Fin r, ∑ second : Fin r,
          if first ≠ second ∧ clones first = clones second then 1 else 0 := by
    by_cases hinjective : Function.Injective clones
    · rw [if_pos hinjective]
      exact Finset.sum_nonneg fun first _ ↦
        Finset.sum_nonneg fun second _ ↦ by split <;> norm_num
    · simp only [hinjective, if_false]
      rw [Function.not_injective_iff] at hinjective
      obtain ⟨first, second, hsame, hne⟩ := hinjective
      have hinner : (1 : ℝ) ≤ ∑ candidate : Fin r,
          if first ≠ candidate ∧ clones first = clones candidate then 1 else 0 := by
        have hsingle := Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin r)))
          (f := fun candidate ↦
            if first ≠ candidate ∧ clones first = clones candidate then (1 : ℝ) else 0)
          (fun candidate _ ↦ by split <;> norm_num) (Finset.mem_univ second)
        simpa [hne, hsame] using hsingle
      exact hinner.trans (Finset.single_le_sum
        (s := (Finset.univ : Finset (Fin r)))
        (f := fun candidate ↦ ∑ second : Fin r,
          if candidate ≠ second ∧ clones candidate = clones second then (1 : ℝ) else 0)
        (fun candidate _ ↦ Finset.sum_nonneg fun _ _ ↦ by split <;> norm_num)
        (Finset.mem_univ first))
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset (Fin r → Fin M))) fun clones _ ↦ hpointwise clones
  rw [cloneTupleCollisionProbability]
  calc
    (𝔼 clones : Fin r → Fin M,
        if Function.Injective clones then 0 else 1) ≤
        𝔼 clones : Fin r → Fin M,
          ∑ first : Fin r, ∑ second : Fin r,
            if first ≠ second ∧ clones first = clones second then 1 else 0 := havg
    _ = ∑ first : Fin r, ∑ second : Fin r,
        𝔼 clones : Fin r → Fin M,
          if first ≠ second ∧ clones first = clones second then 1 else 0 := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.expect_sum_comm]
    _ ≤ ∑ _first : Fin r, ∑ _second : Fin r, (1 : ℝ) / M := by
      apply Finset.sum_le_sum
      intro first _
      apply Finset.sum_le_sum
      intro second _
      by_cases hne : first ≠ second
      · simpa [hne] using
          (uniformCloneTuple_pair_eq_probability r M hM first second hne).le
      · simp [hne]
    _ = (r : ℝ) ^ 2 / M := by
      simp [Fintype.card_fin]
      ring

/-- A possibly repeated query tuple, as permitted by Remark 7.38. -/
structure RepeatedQueryScope (X : Type u) where
  /-- Number of query positions. -/
  arity : ℕ
  /-- Queried variable at each position; repetitions are allowed. -/
  query : Fin arity → X

namespace RepeatedQueryScope

variable {X : Type u} (scope : RepeatedQueryScope X)

/-- Clone each query position independently, producing variables in `X × Fin M`. -/
def clonedQuery (M : ℕ) (clones : Fin scope.arity → Fin M) :
    Fin scope.arity → X × Fin M :=
  fun position ↦ (scope.query position, clones position)

/-- Injective clone indices always give an injective cloned query scope. -/
theorem clonedQuery_injective_of_cloneTuple_injective
    (M : ℕ) (clones : Fin scope.arity → Fin M)
    (hinjective : Function.Injective clones) :
    Function.Injective (scope.clonedQuery M clones) := by
  intro first second heq
  exact hinjective (Prod.mk.inj heq).2

/-- Probability that cloning still leaves a repeated query scope. -/
noncomputable def clonedScopeCollisionProbability [DecidableEq X] (M : ℕ) : ℝ :=
  𝔼 clones : Fin scope.arity → Fin M,
    if Function.Injective (scope.clonedQuery M clones) then 0 else 1

/-- Exercise 7.31(b): for an `r`-query check, failure of clone-scope injectivity has probability
at most `r²/M`. -/
theorem clonedScopeCollisionProbability_le [DecidableEq X] (M : ℕ) (hM : 0 < M) :
    scope.clonedScopeCollisionProbability M ≤ (scope.arity : ℝ) ^ 2 / M := by
  have hpointwise (clones : Fin scope.arity → Fin M) :
      (if Function.Injective (scope.clonedQuery M clones) then (0 : ℝ) else 1) ≤
        if Function.Injective clones then 0 else 1 := by
    by_cases hinjective : Function.Injective clones
    · have hcloned := scope.clonedQuery_injective_of_cloneTuple_injective M clones hinjective
      simp [hinjective, hcloned]
    · by_cases hcloned : Function.Injective (scope.clonedQuery M clones)
      · simp [hinjective, hcloned]
      · simp [hinjective, hcloned]
  calc
    scope.clonedScopeCollisionProbability M ≤ cloneTupleCollisionProbability scope.arity M := by
      apply Finset.expect_le_expect
      intro clones _
      exact hpointwise clones
    _ ≤ (scope.arity : ℝ) ^ 2 / M :=
      cloneTupleCollisionProbability_le scope.arity M hM

end RepeatedQueryScope

/-! ### The operational clone experiment -/

namespace WeightedConstraintExperiment

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}
  (E : WeightedConstraintExperiment.{u, v, w} D Ψ V)

/-- Conditioning a uniform finite experiment on a nonempty event changes the expectation of a
`[0,1]` payoff by at most the failure probability of that event. -/
theorem abs_uniformExpectation_subtype_le_failureProbability
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (good : Ω → Prop) [DecidablePred good]
    (hgood : ∃ outcome, good outcome)
    (payoff : Ω → ℝ) (hpayoff : ∀ outcome, payoff outcome ∈ Set.Icc (0 : ℝ) 1) :
    |(𝔼 outcome : Ω, payoff outcome) -
        (𝔼 outcome : {outcome // good outcome}, payoff outcome.1)| ≤
      𝔼 outcome : Ω, if good outcome then 0 else 1 := by
  classical
  letI : Nonempty {outcome // good outcome} :=
    ⟨⟨Classical.choose hgood, Classical.choose_spec hgood⟩⟩
  let Good := {outcome : Ω // good outcome}
  let Bad := {outcome : Ω // ¬good outcome}
  let goodSum : ℝ := ∑ outcome : Good, payoff outcome.1
  let badSum : ℝ := ∑ outcome : Bad, payoff outcome.1
  let totalCard : ℝ := Fintype.card Ω
  let goodCard : ℝ := Fintype.card Good
  let badCard : ℝ := Fintype.card Bad
  have htotalCard : 0 < totalCard := by
    have h : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr inferInstance
    change (0 : ℝ) < (Fintype.card Ω : ℝ)
    exact_mod_cast h
  have hgoodCard : 0 < goodCard := by
    have h : 0 < Fintype.card Good := Fintype.card_pos_iff.mpr inferInstance
    change (0 : ℝ) < (Fintype.card Good : ℝ)
    exact_mod_cast h
  have hbadCard : 0 ≤ badCard := by positivity
  have hcard : totalCard = goodCard + badCard := by
    have hle : Fintype.card {outcome : Ω // good outcome} ≤ Fintype.card Ω :=
      Fintype.card_subtype_le good
    dsimp only [totalCard, goodCard, badCard, Good, Bad]
    rw [Fintype.card_subtype_compl good]
    norm_cast
    omega
  have hgoodSumNonneg : 0 ≤ goodSum := by
    exact Finset.sum_nonneg fun outcome _ ↦ (hpayoff outcome.1).1
  have hgoodSumLe : goodSum ≤ goodCard := by
    calc
      goodSum ≤ ∑ _outcome : Good, (1 : ℝ) :=
        Finset.sum_le_sum fun outcome _ ↦ (hpayoff outcome.1).2
      _ = goodCard := by simp [goodCard]
  have hbadSumNonneg : 0 ≤ badSum := by
    exact Finset.sum_nonneg fun outcome _ ↦ (hpayoff outcome.1).1
  have hbadSumLe : badSum ≤ badCard := by
    calc
      badSum ≤ ∑ _outcome : Bad, (1 : ℝ) :=
        Finset.sum_le_sum fun outcome _ ↦ (hpayoff outcome.1).2
      _ = badCard := by simp [badCard]
  have hsum : (∑ outcome : Ω, payoff outcome) = goodSum + badSum := by
    simpa [goodSum, badSum, Good, Bad] using
      (Fintype.sum_subtype_add_sum_subtype good payoff).symm
  have hfailure :
      (𝔼 outcome : Ω, if good outcome then (0 : ℝ) else 1) =
        badCard / totalCard := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    · calc
        (∑ outcome : Ω, if good outcome then (0 : ℝ) else 1) =
            ∑ outcome : Ω, if ¬good outcome then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro outcome _
          by_cases houtcome : good outcome <;> simp [houtcome]
        _ = ((Finset.univ.filter fun outcome ↦ ¬good outcome).card : ℝ) := by
          simpa using (Finset.sum_boole (R := ℝ)
            (fun outcome : Ω ↦ ¬good outcome) Finset.univ)
        _ = badCard := by
          change ((Finset.univ.filter fun outcome ↦ ¬good outcome).card : ℝ) =
            (Fintype.card {outcome : Ω // ¬good outcome} : ℝ)
          norm_cast
          exact (Fintype.card_subtype fun outcome : Ω ↦ ¬good outcome).symm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    hsum, hfailure]
  change |(goodSum + badSum) / totalCard - goodSum / goodCard| ≤
    badCard / totalCard
  have hupper : goodCard * badSum - badCard * goodSum ≤ badCard * goodCard := by
    have h₁ := mul_le_mul_of_nonneg_left hbadSumLe hgoodCard.le
    have h₂ := mul_nonneg hbadCard hgoodSumNonneg
    nlinarith
  have hlower : -(badCard * goodCard) ≤
      goodCard * badSum - badCard * goodSum := by
    have h₁ := mul_le_mul_of_nonneg_left hgoodSumLe hbadCard
    have h₂ := mul_nonneg hgoodCard.le hbadSumNonneg
    nlinarith
  have habs : |goodCard * badSum - badCard * goodSum| ≤
      badCard * goodCard := (abs_le).2 ⟨hlower, hupper⟩
  have hdenom : 0 < totalCard * goodCard := mul_pos htotalCard hgoodCard
  have hdiff :
      (goodSum + badSum) / totalCard - goodSum / goodCard =
        (goodCard * badSum - badCard * goodSum) / (totalCard * goodCard) := by
    field_simp [htotalCard.ne', hgoodCard.ne']
    nlinarith [hcard]
  rw [hdiff, abs_div, abs_of_pos hdenom]
  calc
    |goodCard * badSum - badCard * goodSum| / (totalCard * goodCard) ≤
        (badCard * goodCard) / (totalCard * goodCard) :=
      div_le_div_of_nonneg_right habs hdenom.le
    _ = badCard / totalCard := by
      field_simp [htotalCard.ne', hgoodCard.ne']

/-- Outcome of independently cloning every query position. -/
abbrev CloneOutcome (M : ℕ) :=
  Σ outcome : E.Outcome, Fin (Ψ.arity (E.predicate outcome)) → Fin M

/-- Independently clone every query position.  The base weighted law is unchanged; conditional on
an outcome, clone indices are uniform and independent, including at repeated base variables. -/
noncomputable def clone (M : ℕ) (hM : 0 < M) :
    WeightedConstraintExperiment D Ψ (V × Fin M) := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  exact {
    Outcome := E.CloneOutcome M
    law := E.law.bind fun outcome ↦
      (uniformPMF (Fin (Ψ.arity (E.predicate outcome)) → Fin M)).map
        fun clones ↦ (⟨outcome, clones⟩ : E.CloneOutcome M)
    predicate sample := E.predicate sample.1
    scope sample position := (E.scope sample.1 position, sample.2 position) }

/-- Payoff obtained from one base outcome and one clone tuple. -/
def clonePayoff {M : ℕ} (assignment : V × Fin M → D) (outcome : E.Outcome)
    (clones : Fin (Ψ.arity (E.predicate outcome)) → Fin M) : ℝ :=
  if Ψ.eval (E.predicate outcome)
      (fun position ↦ assignment (E.scope outcome position, clones position))
    then 1 else 0

theorem clonePayoff_mem_Icc {M : ℕ}
    (assignment : V × Fin M → D) (outcome : E.Outcome)
    (clones : Fin (Ψ.arity (E.predicate outcome)) → Fin M) :
    E.clonePayoff assignment outcome clones ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clonePayoff
  split <;> simp

/-- Collision probability of the independently cloned weighted experiment. -/
noncomputable def cloneCollisionProbability (M : ℕ) (hM : 0 < M) : ℝ := by
  classical
  exact pmfExpectation (E.clone M hM).law fun sample ↦
    if Function.Injective ((E.clone M hM).scope sample) then 0 else 1

/-- Expansion of cloned value into the base law followed by uniform clone tuples. -/
theorem clone_value_eq_iterated
    (M : ℕ) (hM : 0 < M) (assignment : V × Fin M → D) :
    (E.clone M hM).value assignment =
      pmfExpectation E.law fun outcome ↦
        𝔼 clones : Fin (Ψ.arity (E.predicate outcome)) → Fin M,
          E.clonePayoff assignment outcome clones := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [WeightedConstraintExperiment.value, clone, pmfExpectation_bind]
  apply congrArg (pmfExpectation E.law)
  funext outcome
  rw [pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
  rfl

/-- Mean sign assigned to one base variable after uniformly choosing one of its clones. -/
noncomputable def cloneMean (M : ℕ)
    (assignment : V × Fin M → Sign) (variableName : V) : ℝ :=
  𝔼 clone : Fin M, signValue (assignment (variableName, clone))

/-- A nonempty uniform clone mean is a valid randomized-sign mean. -/
theorem cloneMean_mem_Icc (M : ℕ) (hM : 0 < M)
    (assignment : V × Fin M → Sign) (variableName : V) :
    cloneMean M assignment variableName ∈ Set.Icc (-1 : ℝ) 1 := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  constructor
  · calc
      (-1 : ℝ) = 𝔼 _clone : Fin M, (-1 : ℝ) :=
        (Fintype.expect_const (-1 : ℝ)).symm
      _ ≤ 𝔼 clone : Fin M, signValue (assignment (variableName, clone)) := by
        apply Finset.expect_le_expect
        intro clone _
        rcases signValue_eq_neg_one_or_one (assignment (variableName, clone)) with h | h <;>
          simp [h]
  · calc
      (𝔼 clone : Fin M, signValue (assignment (variableName, clone))) ≤
          𝔼 _clone : Fin M, (1 : ℝ) := by
        apply Finset.expect_le_expect
        intro clone _
        rcases signValue_eq_neg_one_or_one (assignment (variableName, clone)) with h | h <;>
          simp [h]
      _ = 1 := Fintype.expect_const (1 : ℝ)

/-- Remark 7.38's corrected clone semantics: even when a base scope repeats a variable, its
independently cloned Boolean value is exactly randomized predicate evaluation at the clone means.
Each repeated position remains an independent input to the multilinear extension. -/
theorem clone_value_eq_randomizedCloneMean
    {q : ℕ} (tester : SignTester q)
    (signExperiment : WeightedConstraintExperiment Sign tester.cspTemplate V)
    (M : ℕ) (hM : 0 < M) (assignment : V × Fin M → Sign) :
    (signExperiment.clone M hM).value assignment =
      pmfExpectation signExperiment.law fun outcome ↦
        let predicate := (tester.check (signExperiment.predicate outcome)).predicate
        predicate.randomizedValue
          (fun position ↦ cloneMean M assignment (signExperiment.scope outcome position))
          (fun position ↦ cloneMean_mem_Icc M hM assignment
            (signExperiment.scope outcome position)) := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [signExperiment.clone_value_eq_iterated M hM assignment]
  apply congrArg (pmfExpectation signExperiment.law)
  funext outcome
  let predicate := (tester.check (signExperiment.predicate outcome)).predicate
  let response : Fin predicate.arity → Fin M → Sign := fun position clone ↦
    assignment (signExperiment.scope outcome position, clone)
  change (𝔼 clones : Fin predicate.arity → Fin M,
      predicate.indicator (fun position ↦ response position (clones position))) = _
  rw [← pmfExpectation_uniformPMF_eq_expect,
    ← independentProductPMF_uniform]
  calc
    pmfExpectation (independentProductPMF fun _position : Fin predicate.arity ↦
        uniformPMF (Fin M))
        (fun clones ↦ predicate.indicator
          (fun position ↦ response position (clones position))) =
        pmfExpectation (independentProductPMF fun _position : Fin predicate.arity ↦
          uniformPMF (Fin M))
          (fun clones ↦ predicate.multilinearExtension
            (fun position ↦ signValue (response position (clones position)))) := by
      apply congrArg
      funext clones
      exact (RegularUniqueGame.multilinearExtension_signValues predicate
        (fun position ↦ response position (clones position))).symm
    _ = predicate.multilinearExtension (fun position ↦
        pmfExpectation (uniformPMF (Fin M))
          (fun clone ↦ signValue (response position clone))) :=
      RegularUniqueGame.pmfExpectation_multilinearExtension_productLaw predicate
        (fun _position ↦ uniformPMF (Fin M))
        (fun position clone ↦ signValue (response position clone))
    _ = predicate.multilinearExtension (fun position ↦
        cloneMean M assignment (signExperiment.scope outcome position)) := by
      congr 1
      funext position
      rw [cloneMean, pmfExpectation_uniformPMF_eq_expect]
    _ = predicate.randomizedValue
        (fun position ↦ cloneMean M assignment
          (signExperiment.scope outcome position))
        (fun position ↦ cloneMean_mem_Icc M hM assignment
          (signExperiment.scope outcome position)) :=
      (predicate.randomizedValue_eq_multilinearExtension _ _).symm

/-! ### Exercise 7.31(a) erratum for repeated scopes -/

/-- The binary sign disequality predicate used by the repeated-scope counterexample. -/
def repeatedNotEqualPredicate : SignPredicate where
  arity := 2
  accepts values := decide (values 0 ≠ values 1)

/-- A two-query check that asks the same query twice, as permitted by Remark 7.38. -/
def repeatedNotEqualCheck : SignQueryCheck 1 where
  predicate := repeatedNotEqualPredicate
  queries := fun _position _coordinate ↦ 1

/-- The deterministic one-seed tester carrying the repeated disequality check. -/
noncomputable def repeatedNotEqualTester : SignTester 1 where
  Seed := Unit
  seedFintype := inferInstance
  seedLaw := PMF.pure ()
  check _ := repeatedNotEqualCheck

/-- One repeated base variable constrained to disagree with itself. -/
noncomputable def repeatedNotEqualExperiment :
    WeightedConstraintExperiment Sign repeatedNotEqualTester.cspTemplate Unit where
  Outcome := Unit
  law := PMF.pure ()
  predicate _ := ()
  scope _ _ := ()

/-- Every Boolean assignment to the repeated base scope has value zero. -/
theorem repeatedNotEqualExperiment_value (assignment : Unit → Sign) :
    repeatedNotEqualExperiment.value assignment = 0 := by
  unfold WeightedConstraintExperiment.value WeightedConstraintExperiment.payoff
  unfold repeatedNotEqualExperiment repeatedNotEqualTester repeatedNotEqualCheck
    repeatedNotEqualPredicate SignTester.cspTemplate
  unfold pmfExpectation
  simp [PMF.pure_apply]

/-- Hence the original repeated-scope Boolean optimum in the erratum example is zero. -/
theorem repeatedNotEqualExperiment_optimum :
    repeatedNotEqualExperiment.optimum = 0 :=
  repeatedNotEqualExperiment_value repeatedNotEqualExperiment.optimalAssignment

/-- Assign opposite signs to the two clones of the unique base variable. -/
def repeatedNotEqualCloneAssignment : Unit × Fin 2 → Sign :=
  fun variableName ↦ if variableName.2 = 0 then -1 else 1

theorem repeatedNotEqualCloneAssignment_injective :
    Function.Injective (fun clone : Fin 2 ↦
      repeatedNotEqualCloneAssignment ((), clone)) := by
  intro first second heq
  fin_cases first <;> fin_cases second <;>
    simp [repeatedNotEqualCloneAssignment] at heq ⊢

/-- With two clones, the displayed cloned assignment satisfies the disequality occurrence with
probability exactly one half. -/
theorem repeatedNotEqual_clone_value :
    (repeatedNotEqualExperiment.clone 2 (by omega)).value
      repeatedNotEqualCloneAssignment = 1 / 2 := by
  rw [repeatedNotEqualExperiment.clone_value_eq_iterated]
  have hpointwise (clones : Fin 2 → Fin 2) :
      repeatedNotEqualExperiment.clonePayoff repeatedNotEqualCloneAssignment () clones =
        1 - (if clones 0 = clones 1 then (1 : ℝ) else 0) := by
    unfold clonePayoff repeatedNotEqualExperiment repeatedNotEqualTester
      repeatedNotEqualCheck repeatedNotEqualPredicate SignTester.cspTemplate
    have hinjective := repeatedNotEqualCloneAssignment_injective
    by_cases heq : clones 0 = clones 1
    · simp [heq]
    · have hne : repeatedNotEqualCloneAssignment ((), clones 0) ≠
          repeatedNotEqualCloneAssignment ((), clones 1) := by
        intro hsame
        exact heq (hinjective hsame)
      simpa [heq] using hne
  change pmfExpectation (PMF.pure ()) (fun _outcome : Unit ↦
      𝔼 clones : Fin 2 → Fin 2,
        repeatedNotEqualExperiment.clonePayoff
          repeatedNotEqualCloneAssignment () clones) = 1 / 2
  have hpure : pmfExpectation (PMF.pure ()) (fun _outcome : Unit ↦
      𝔼 clones : Fin 2 → Fin 2,
        repeatedNotEqualExperiment.clonePayoff
          repeatedNotEqualCloneAssignment () clones) =
      𝔼 clones : Fin 2 → Fin 2,
        repeatedNotEqualExperiment.clonePayoff
          repeatedNotEqualCloneAssignment () clones :=
    pmfExpectation_pure () _
  rw [hpure]
  calc
    (Finset.univ.expect (fun clones : Fin 2 → Fin 2 ↦
        repeatedNotEqualExperiment.clonePayoff
          repeatedNotEqualCloneAssignment () clones)) =
        Finset.univ.expect (fun clones : Fin 2 → Fin 2 ↦
          1 - (if clones 0 = clones 1 then (1 : ℝ) else 0)) := by
      apply Finset.expect_congr rfl
      intro clones _
      exact hpointwise clones
    _ = 1 - Finset.univ.expect (fun clones : Fin 2 → Fin 2 ↦
        if clones 0 = clones 1 then (1 : ℝ) else 0) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ = 1 / 2 := by
      rw [uniformCloneTuple_pair_eq_probability 2 2 (by omega) 0 1 (by decide)]
      norm_num

/-- Formal erratum for the printed optimum-preservation claim in Exercise 7.31(a): the base
Boolean optimum is zero, whereas its two-clone optimum is at least one half. -/
theorem exercise7_31a_repeatedScope_counterexample :
    repeatedNotEqualExperiment.optimum = 0 ∧
      1 / 2 ≤ (repeatedNotEqualExperiment.clone 2 (by omega)).optimum := by
  refine ⟨repeatedNotEqualExperiment_optimum, ?_⟩
  rw [← repeatedNotEqual_clone_value]
  exact (repeatedNotEqualExperiment.clone 2 (by omega)).value_le_optimum
    repeatedNotEqualCloneAssignment

/-- Lift a base assignment constantly to every clone. -/
def constantCloneAssignment (assignment : V → D) (M : ℕ) : V × Fin M → D :=
  assignment ∘ Prod.fst

/-- Exercise 7.31(a), completeness direction: independent cloning preserves the value of every
constant lift exactly. -/
theorem clone_value_constantCloneAssignment
    (assignment : V → D) (M : ℕ) (hM : 0 < M) :
    (E.clone M hM).value (constantCloneAssignment assignment M) = E.value assignment := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [WeightedConstraintExperiment.value, clone, pmfExpectation_bind]
  apply congrArg (pmfExpectation E.law)
  funext outcome
  rw [pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
  change (𝔼 _clones : Fin (Ψ.arity (E.predicate outcome)) → Fin M,
      E.payoff assignment outcome) = E.payoff assignment outcome
  exact Fintype.expect_const _

/-- Exercise 7.31(b), weighted form: if all predicates have arity at most `r`, a cloned scope
collides with probability at most `r²/M`. -/
theorem cloneCollisionProbability_le
    (r M : ℕ) (hM : 0 < M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    E.cloneCollisionProbability M hM ≤ (r : ℝ) ^ 2 / M := by
  classical
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  rw [cloneCollisionProbability, clone, pmfExpectation_bind]
  calc
    pmfExpectation E.law (fun outcome ↦
        pmfExpectation
          ((uniformPMF (Fin (Ψ.arity (E.predicate outcome)) → Fin M)).map
            fun clones ↦ (⟨outcome, clones⟩ : E.CloneOutcome M))
          (fun sample ↦ if Function.Injective ((E.clone M hM).scope sample) then 0 else 1)) ≤
        pmfExpectation E.law (fun _outcome ↦ (r : ℝ) ^ 2 / M) := by
      apply pmfExpectation_mono
      intro outcome
      rw [pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
      let scope : RepeatedQueryScope V :=
        ⟨Ψ.arity (E.predicate outcome), E.scope outcome⟩
      have hscope :
          (𝔼 clones : Fin scope.arity → Fin M,
              if Function.Injective (scope.clonedQuery M clones) then 0 else 1) ≤
            (scope.arity : ℝ) ^ 2 / M :=
        scope.clonedScopeCollisionProbability_le M hM
      have harityReal : (scope.arity : ℝ) ≤ r := by
        exact_mod_cast harity outcome
      have hsquare : (scope.arity : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 :=
        (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 harityReal
      have hdiv : (scope.arity : ℝ) ^ 2 / M ≤ (r : ℝ) ^ 2 / M :=
        div_le_div_of_nonneg_right hsquare (Nat.cast_nonneg M)
      exact hscope.trans hdiv
    _ = (r : ℝ) ^ 2 / M := pmfExpectation_const _ _

end WeightedConstraintExperiment

namespace RegularUniqueGame

variable {q : ℕ} (G : RegularUniqueGame q)

/-- Predicate-family transport changes only predicate names, so every cloned assignment has the
same operational value before and after transport from tester seeds to `Ψ`. -/
theorem longCodeAllowedWeightedExperiment_clone_value
    (tester : SignTester q) (Ψ : Set SignPredicate)
    (hΨ : Ψ.Finite) (huses : tester.UsesPredicates Ψ)
    (M : ℕ) (hM : 0 < M)
    (assignment : (G.Vertex × {−1,1}^[q]) × Fin M → Sign) :
    ((G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses).clone M hM).value assignment =
      ((G.longCodeWeightedExperiment tester).clone M hM).value assignment := by
  rw [(G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses).clone_value_eq_iterated,
    (G.longCodeWeightedExperiment tester).clone_value_eq_iterated]
  apply congrArg (pmfExpectation (G.longCodeExperimentLaw tester))
  funext outcome
  apply Finset.expect_congr rfl
  intro clones _
  rfl

/-- Exercise 7.31(a), connected to Exercise 7.30's actual operational law: constant clone tables
have exactly the original long-code value. -/
theorem clonedLongCodeWeightedExperiment_value_constant
    (tester : SignTester q) (table : G.LongCodeTable)
    (M : ℕ) (hM : 0 < M) :
    ((G.longCodeWeightedExperiment tester).clone M hM).value
        (WeightedConstraintExperiment.constantCloneAssignment
          (G.longCodeAssignment table) M) =
      G.longCodeExperimentValue tester table := by
  rw [(G.longCodeWeightedExperiment tester).clone_value_constantCloneAssignment _ M hM]
  exact G.longCodeWeightedExperiment_value tester table

/-! ### Bounded-table soundness for arbitrary cloned assignments -/

/-- Clone means of an arbitrary assignment, organized as the bounded long-code table required
by the tester's real-valued soundness clause. -/
noncomputable def cloneMeanLongCodeTable
    (M : ℕ) (hM : 0 < M)
    (assignment : (G.Vertex × {−1,1}^[q]) × Fin M → Sign) :
    G.BoundedLongCodeTable :=
  fun vertex ↦ {
    toFun := fun query ↦
      WeightedConstraintExperiment.cloneMean M assignment (vertex, query)
    mem_Icc := fun query ↦
      WeightedConstraintExperiment.cloneMean_mem_Icc M hM assignment (vertex, query) }

/-- Operational independent-neighbor value of one check on a bounded long-code table. -/
noncomputable def boundedOperationalCheckValue
    (table : G.BoundedLongCodeTable) (vertex : G.Vertex)
    (check : SignQueryCheck q) : ℝ :=
  pmfExpectation
    (independentProductPMF fun _position : Fin check.predicate.arity ↦
      uniformPMF (G.Neighbor vertex)) fun neighbors ↦
        check.predicate.randomizedValue
          (fun position ↦ G.boundedTwistedLongCode table vertex
            (neighbors position) (check.queries position))
          (fun position ↦
            (table (G.neighborVertex vertex (neighbors position))).mem_Icc
              (permuteInput (G.permutation vertex (neighbors position))
                (check.queries position)))

/-- Multilinearity moves the independent neighbor expectation inside one bounded check. -/
theorem boundedOperationalCheckValue_eq_randomizedValue
    (table : G.BoundedLongCodeTable) (vertex : G.Vertex)
    (check : SignQueryCheck q) :
    G.boundedOperationalCheckValue table vertex check =
      check.randomizedValue (G.boundedAveragedNeighborFunction table vertex) := by
  classical
  rw [boundedOperationalCheckValue]
  simp_rw [SignPredicate.randomizedValue_eq_multilinearExtension]
  calc
    pmfExpectation
        (independentProductPMF fun _position : Fin check.predicate.arity ↦
          uniformPMF (G.Neighbor vertex))
        (fun neighbors ↦ check.predicate.multilinearExtension
          (fun position ↦ G.boundedTwistedLongCode table vertex
            (neighbors position) (check.queries position))) =
      check.predicate.multilinearExtension (fun position ↦
        pmfExpectation (uniformPMF (G.Neighbor vertex)) fun neighbor ↦
          G.boundedTwistedLongCode table vertex neighbor
            (check.queries position)) :=
      RegularUniqueGame.pmfExpectation_multilinearExtension_productLaw
        check.predicate
        (fun _position ↦ uniformPMF (G.Neighbor vertex))
        (fun position neighbor ↦ G.boundedTwistedLongCode table vertex neighbor
          (check.queries position))
    _ = check.predicate.multilinearExtension (fun position ↦
        G.boundedAveragedNeighborFunction table vertex (check.queries position)) := by
      congr 1
      funext position
      rw [pmfExpectation_uniformPMF_eq_expect]
      rfl
    _ = check.randomizedValue (G.boundedAveragedNeighborFunction table vertex) := by
      rw [SignQueryCheck.randomizedValue,
        SignPredicate.randomizedValue_eq_multilinearExtension]

/-- The operational cloned assignment has exactly the analytic bounded-table value; no Boolean
rounding assumption is inserted, and repeated base queries retain independent clone samples. -/
theorem clonedLongCode_value_eq_boundedLongCodeValue
    (tester : SignTester q) (M : ℕ) (hM : 0 < M)
    (assignment : (G.Vertex × {−1,1}^[q]) × Fin M → Sign) :
    ((G.longCodeWeightedExperiment tester).clone M hM).value assignment =
      G.boundedLongCodeValue tester (G.cloneMeanLongCodeTable M hM assignment) := by
  have hclone := WeightedConstraintExperiment.clone_value_eq_randomizedCloneMean
    tester (G.longCodeWeightedExperiment tester) M hM assignment
  simp only [SignTester.cspTemplate, longCodeWeightedExperiment] at hclone
  refine hclone.trans ?_
  change pmfExpectation (G.longCodeExperimentLaw tester) (fun outcome ↦
      (tester.check outcome.2.1).predicate.randomizedValue
        (fun position ↦ WeightedConstraintExperiment.cloneMean M assignment
          (G.longCodeExperimentVariable tester outcome position))
        (fun position ↦ WeightedConstraintExperiment.cloneMean_mem_Icc M hM assignment
          (G.longCodeExperimentVariable tester outcome position))) = _
  rw [longCodeExperimentLaw, pmfExpectation_bind,
    pmfExpectation_uniformPMF_eq_expect, boundedLongCodeValue]
  apply Finset.expect_congr rfl
  intro vertex _
  rw [pmfExpectation_bind]
  apply congrArg (pmfExpectation tester.seedLaw)
  funext seed
  rw [pmfExpectation_map]
  change G.boundedOperationalCheckValue
      (G.cloneMeanLongCodeTable M hM assignment) vertex (tester.check seed) = _
  exact G.boundedOperationalCheckValue_eq_randomizedValue
    (G.cloneMeanLongCodeTable M hM assignment) vertex (tester.check seed)

/-- Coordinates notable for the bounded averaged neighbor function. -/
noncomputable def boundedNeighborNotableCoordinates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) : Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε < stableInfluence (1 - ε)
      (G.boundedAveragedNeighborFunction table vertex).toFun coordinate

/-- Coordinates notable for one bounded long-code table entry. -/
noncomputable def boundedNotableCoordinates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) : Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε / 2 ≤ stableInfluence (1 - ε) (table vertex).toFun coordinate

/-- Stable influence of the bounded neighbor average is at most the average transported stable
influence of its entries. -/
theorem stableInfluence_boundedAveragedNeighborFunction_le
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (vertex : G.Vertex) (coordinate : Fin q) :
    stableInfluence (1 - ε)
        (G.boundedAveragedNeighborFunction table vertex).toFun coordinate ≤
      𝔼 neighbor,
        stableInfluence (1 - ε)
          (table (G.neighborVertex vertex neighbor)).toFun
          ((G.permutation vertex neighbor).symm coordinate) := by
  have hρ : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hconvex := stableInfluence_uniformExpectation_le (q := q)
    (1 - ε) hρ
    (fun neighbor ↦ G.boundedTwistedLongCode table vertex neighbor) coordinate
  simpa only [boundedAveragedNeighborFunction, BoundedCubeFunction.toFun,
    boundedTwistedLongCode, stableInfluence_comp_permuteInput] using hconvex

/-- Fraction of vertices whose bounded neighbor average has a notable coordinate. -/
noncomputable def boundedNeighborNotableVertexFraction
    (table : G.BoundedLongCodeTable) (ε : ℝ) : ℝ :=
  𝔼 vertex,
    if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty then 1 else 0

/-- The dictator-test soundness clause applies directly to bounded table entries: any excess
`τ` above `α + error ε` forces at least a `τ` fraction of notable averaged vertices. -/
theorem excess_le_boundedNeighborNotableVertexFraction
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ ≤ G.boundedNeighborNotableVertexFraction table ε := by
  have herror := htester.error_mem_Icc ε hε
  have hpointwise (vertex : G.Vertex) :
      (testerFamily q hq).acceptanceProbability
          (G.boundedAveragedNeighborFunction table vertex) ≤
        α + error ε +
          (if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
            then 1 else 0) := by
    by_cases hnotable :
        (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
    · have hprob := (testerFamily q hq).acceptanceProbability_mem_Icc
          (G.boundedAveragedNeighborFunction table vertex)
      simp only [hnotable, if_true]
      exact hprob.2.trans (by linarith [htester.alpha_pos, herror.1])
    · have hsmall : HasSmallStableInfluences ε ε
          (G.boundedAveragedNeighborFunction table vertex).toFun := by
        intro coordinate
        apply le_of_not_gt
        intro hlarge
        apply hnotable
        exact ⟨coordinate, by
          simp [boundedNeighborNotableCoordinates, hlarge]⟩
      have hsound := htester.noNotables_sound q hq ε hε
        (G.boundedAveragedNeighborFunction table vertex) hsmall
      simpa [hnotable] using hsound
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hupper : G.boundedLongCodeValue (testerFamily q hq) table ≤
      α + error ε + G.boundedNeighborNotableVertexFraction table ε := by
    rw [boundedLongCodeValue, boundedNeighborNotableVertexFraction]
    calc
      (𝔼 vertex,
          (testerFamily q hq).acceptanceProbability
            (G.boundedAveragedNeighborFunction table vertex)) ≤
          𝔼 vertex, (α + error ε +
            (if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
              then 1 else 0)) := havg
      _ = α + error ε +
          𝔼 vertex,
            if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
              then 1 else 0 := by
        simp_rw [Finset.expect_add_distrib]
        simp
  linarith

/-- Probability that the transported coordinate is notable in a bounded neighbor table. -/
noncomputable def boundedNotableNeighborProbability
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex)
    (coordinate : Fin q) : ℝ :=
  𝔼 neighbor,
    if (G.permutation vertex neighbor).symm coordinate ∈
        G.boundedNotableCoordinates table ε (G.neighborVertex vertex neighbor)
      then 1 else 0

/-- A coordinate notable in a bounded neighbor average is transported to a notable coordinate
of the bounded neighbor table with probability at least `ε/2`. -/
theorem half_epsilon_le_boundedNotableNeighborProbability
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (vertex : G.Vertex) (coordinate : Fin q)
    (hcoordinate : coordinate ∈
      G.boundedNeighborNotableCoordinates table ε vertex) :
    ε / 2 ≤ G.boundedNotableNeighborProbability table ε vertex coordinate := by
  have hρ : 1 - ε ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hnotable : ε < stableInfluence (1 - ε)
      (G.boundedAveragedNeighborFunction table vertex).toFun coordinate :=
    (Finset.mem_filter.mp hcoordinate).2
  have hmean : ε < 𝔼 neighbor,
      stableInfluence (1 - ε)
        (table (G.neighborVertex vertex neighbor)).toFun
        ((G.permutation vertex neighbor).symm coordinate) :=
    hnotable.trans_le
      (G.stableInfluence_boundedAveragedNeighborFunction_le
        table ε hε vertex coordinate)
  have hthreshold := half_lt_thresholdProbability_of_lt_expect
    (fun neighbor ↦ stableInfluence (1 - ε)
      (table (G.neighborVertex vertex neighbor)).toFun
      ((G.permutation vertex neighbor).symm coordinate))
    ε hε.1 (fun neighbor ↦
      ⟨stableInfluence_nonneg (1 - ε) hρ _ _,
        boundedCubeFunction_stableInfluence_le_one
          (table (G.neighborVertex vertex neighbor))
          (1 - ε) hρ ((G.permutation vertex neighbor).symm coordinate)⟩) hmean
  apply le_of_lt
  simpa [boundedNotableNeighborProbability, boundedNotableCoordinates] using hthreshold

/-- The bounded averaged-neighbor notable set has size at most `1/ε²`. -/
theorem card_boundedNeighborNotableCoordinates_le
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.boundedNeighborNotableCoordinates table ε vertex).card : ℝ) ≤
      1 / ε ^ 2 := by
  let large := Finset.univ.filter fun coordinate : Fin q ↦
    ε ≤ stableInfluence (1 - ε)
      (G.boundedAveragedNeighborFunction table vertex).toFun coordinate
  have hsubset : G.boundedNeighborNotableCoordinates table ε vertex ⊆ large := by
    intro coordinate hcoordinate
    have hlarge := (Finset.mem_filter.mp hcoordinate).2
    simp [large, le_of_lt hlarge]
  calc
    ((G.boundedNeighborNotableCoordinates table ε vertex).card : ℝ) ≤
        (large.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset
    _ ≤ 1 / (ε * ε) := by
      simpa [large] using card_stableInfluence_ge_le
        (G.boundedAveragedNeighborFunction table vertex).toFun
        (boundedCubeFunction_variance_le_one
          (G.boundedAveragedNeighborFunction table vertex))
        ε ε hε hε
    _ = 1 / ε ^ 2 := by ring

/-- A bounded table entry has at most `2/ε²` notable coordinates. -/
theorem card_boundedNotableCoordinates_le
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.boundedNotableCoordinates table ε vertex).card : ℝ) ≤
      2 / ε ^ 2 := by
  have hhalf : ε / 2 ∈ Set.Ioc (0 : ℝ) 1 := by
    constructor <;> linarith [hε.1, hε.2]
  have hbound := card_stableInfluence_ge_le
    (table vertex).toFun
    (boundedCubeFunction_variance_le_one (table vertex))
    ε (ε / 2) hε hhalf
  change ((Finset.univ.filter fun coordinate : Fin q ↦
    ε / 2 ≤ stableInfluence (1 - ε) (table vertex).toFun coordinate).card : ℝ) ≤ _
  calc
    _ ≤ 1 / (ε * (ε / 2)) := hbound
    _ = 2 / ε ^ 2 := by field_simp [ne_of_gt hε.1]

/-- Candidate labels obtained from both bounded notable-coordinate sets. -/
noncomputable def boundedDecodingCandidates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) :
    Finset (Fin q) :=
  G.boundedNotableCoordinates table ε vertex ∪
    G.boundedNeighborNotableCoordinates table ε vertex

/-- Every bounded-table candidate set has size at most `3/ε²`. -/
theorem card_boundedDecodingCandidates_le
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (vertex : G.Vertex) :
    ((G.boundedDecodingCandidates table ε vertex).card : ℝ) ≤
      3 / ε ^ 2 := by
  calc
    ((G.boundedDecodingCandidates table ε vertex).card : ℝ) ≤
        (G.boundedNotableCoordinates table ε vertex).card +
          (G.boundedNeighborNotableCoordinates table ε vertex).card := by
      exact_mod_cast Finset.card_union_le
        (G.boundedNotableCoordinates table ε vertex)
        (G.boundedNeighborNotableCoordinates table ε vertex)
    _ ≤ 2 / ε ^ 2 + 1 / ε ^ 2 := add_le_add
      (G.card_boundedNotableCoordinates_le table ε hε vertex)
      (G.card_boundedNeighborNotableCoordinates_le table ε hε vertex)
    _ = 3 / ε ^ 2 := by ring

/-- Candidate-pair success on one directed edge for the bounded long-code table. -/
noncomputable def boundedDecodingEdgeValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) : ℝ :=
  G.candidateDecodingEdgeValue
    (G.boundedDecodingCandidates table ε) default vertex neighbor

/-- Bounded-table candidate decoding gives a nonnegative success probability on every edge. -/
theorem boundedDecodingEdgeValue_nonneg
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
    0 ≤ G.boundedDecodingEdgeValue table ε default vertex neighbor :=
  G.candidateDecodingEdgeValue_nonneg
    (G.boundedDecodingCandidates table ε) default vertex neighbor

/-- Expected ordinary Unique Games value of the global product decoding induced by a bounded
long-code table. -/
noncomputable def boundedDecodingValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q) : ℝ :=
  G.candidateDecodingValue (G.boundedDecodingCandidates table ε) default

/-- The bounded-table randomized decoding value is at most the finite Unique Games optimum. -/
theorem boundedDecodingValue_le_optimum
    [Nonempty (Fin q)]
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q) :
    G.boundedDecodingValue table ε default ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) :=
  G.candidateDecodingValue_le_optimum
    (G.boundedDecodingCandidates table ε) default

/-- If a transported source coordinate and its target coordinate are both bounded-table
candidates, the independently decoded edge succeeds with probability at least `ε⁴/9`. -/
theorem epsilon_pow_four_div_nine_le_boundedDecodingEdgeValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (default : Fin q) (vertex : G.Vertex) (neighbor : G.Neighbor vertex)
    (coordinate : Fin q)
    (hsource : coordinate ∈ G.boundedNeighborNotableCoordinates table ε vertex)
    (htarget : (G.permutation vertex neighbor).symm coordinate ∈
      G.boundedNotableCoordinates table ε (G.neighborVertex vertex neighbor)) :
    ε ^ 4 / 9 ≤ G.boundedDecodingEdgeValue table ε default vertex neighbor := by
  let sourceCandidates := G.boundedDecodingCandidates table ε vertex
  let targetCandidates :=
    G.boundedDecodingCandidates table ε (G.neighborVertex vertex neighbor)
  let targetCoordinate := (G.permutation vertex neighbor).symm coordinate
  have hsourceCandidate : coordinate ∈ sourceCandidates := by
    simp [sourceCandidates, boundedDecodingCandidates, hsource]
  have htargetCandidate : targetCoordinate ∈ targetCandidates := by
    simp [targetCandidates, targetCoordinate, boundedDecodingCandidates, htarget]
  have hsourceNonempty : sourceCandidates.Nonempty := ⟨coordinate, hsourceCandidate⟩
  have htargetNonempty : targetCandidates.Nonempty :=
    ⟨targetCoordinate, htargetCandidate⟩
  have hsourceInv : ε ^ 2 / 3 ≤ 1 / (sourceCandidates.card : ℝ) :=
    epsilon_sq_div_three_le_inv_card sourceCandidates ε hε.1 hsourceNonempty
      (G.card_boundedDecodingCandidates_le table ε hε vertex)
  have htargetInv : ε ^ 2 / 3 ≤ 1 / (targetCandidates.card : ℝ) :=
    epsilon_sq_div_three_le_inv_card targetCandidates ε hε.1 htargetNonempty
      (G.card_boundedDecodingCandidates_le table ε hε
        (G.neighborVertex vertex neighbor))
  have hpair : 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) ≤
      G.boundedDecodingEdgeValue table ε default vertex neighbor := by
    simpa [boundedDecodingEdgeValue, candidateDecodingEdgeValue, sourceCandidates,
      targetCandidates, targetCoordinate] using
      finiteCandidatePairExpectation_ge sourceCandidates targetCandidates default
        (fun sourceLabel targetLabel ↦
          G.permutation vertex neighbor targetLabel = sourceLabel)
        hsourceCandidate htargetCandidate (by simp [targetCoordinate])
  have hsourceInvNonneg : 0 ≤ 1 / (sourceCandidates.card : ℝ) := by positivity
  have hbaseNonneg : 0 ≤ ε ^ 2 / 3 := by positivity
  calc
    ε ^ 4 / 9 = (ε ^ 2 / 3) * (ε ^ 2 / 3) := by ring
    _ ≤ (1 / (sourceCandidates.card : ℝ)) *
        (1 / (targetCandidates.card : ℝ)) :=
      mul_le_mul hsourceInv htargetInv hbaseNonneg hsourceInvNonneg
    _ = 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) := by
      field_simp
    _ ≤ G.boundedDecodingEdgeValue table ε default vertex neighbor := hpair

/-- Expected bounded-table decoded edge value from one source vertex. -/
noncomputable def boundedDecodingVertexValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) : ℝ :=
  𝔼 neighbor, G.boundedDecodingEdgeValue table ε default vertex neighbor

/-- A vertex with a nonempty bounded `NbrNotable_u` contributes at least `ε⁵/18` to the
randomized decoding value. -/
theorem epsilon_pow_five_div_eighteen_le_boundedDecodingVertexValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (default : Fin q) (vertex : G.Vertex)
    (hnotable : (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty) :
    ε ^ 5 / 18 ≤ G.boundedDecodingVertexValue table ε default vertex := by
  let coordinate := Classical.choose hnotable
  have hcoordinate : coordinate ∈ G.boundedNeighborNotableCoordinates table ε vertex :=
    Classical.choose_spec hnotable
  have hpointwise (neighbor : G.Neighbor vertex) :
      ε ^ 4 / 9 *
          (if (G.permutation vertex neighbor).symm coordinate ∈
              G.boundedNotableCoordinates table ε (G.neighborVertex vertex neighbor)
            then 1 else 0) ≤
        G.boundedDecodingEdgeValue table ε default vertex neighbor := by
    by_cases htarget : (G.permutation vertex neighbor).symm coordinate ∈
        G.boundedNotableCoordinates table ε (G.neighborVertex vertex neighbor)
    · simpa [htarget] using
        G.epsilon_pow_four_div_nine_le_boundedDecodingEdgeValue
          table ε hε default vertex neighbor coordinate hcoordinate htarget
    · simp [htarget,
        G.boundedDecodingEdgeValue_nonneg table ε default vertex neighbor]
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset (G.Neighbor vertex)))
    fun neighbor _ ↦ hpointwise neighbor
  have hmatch : ε / 2 ≤
      G.boundedNotableNeighborProbability table ε vertex coordinate :=
    G.half_epsilon_le_boundedNotableNeighborProbability table ε
      ⟨hε.1.le, hε.2⟩ vertex coordinate hcoordinate
  calc
    ε ^ 5 / 18 = (ε ^ 4 / 9) * (ε / 2) := by ring
    _ ≤ (ε ^ 4 / 9) *
        G.boundedNotableNeighborProbability table ε vertex coordinate :=
      mul_le_mul_of_nonneg_left hmatch (by positivity)
    _ = 𝔼 neighbor, ε ^ 4 / 9 *
        (if (G.permutation vertex neighbor).symm coordinate ∈
            G.boundedNotableCoordinates table ε (G.neighborVertex vertex neighbor)
          then 1 else 0) := by
      rw [boundedNotableNeighborProbability, Finset.mul_expect]
    _ ≤ 𝔼 neighbor,
        G.boundedDecodingEdgeValue table ε default vertex neighbor := havg

/-- Positive excess `τ` above bounded-table soundness decodes to a global Unique Games labeling
distribution of value at least `τ ε⁵/18`. -/
theorem excess_mul_epsilon_pow_five_div_eighteen_le_boundedDecodingValue
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ * ε ^ 5 / 18 ≤
      G.boundedDecodingValue table ε ⟨0, hq⟩ := by
  let default : Fin q := ⟨0, hq⟩
  have hfraction : τ ≤ G.boundedNeighborNotableVertexFraction table ε :=
    G.excess_le_boundedNeighborNotableVertexFraction htester hq table ε τ
      ⟨hε.1.le, hε.2⟩ hvalue
  have hpointwise (vertex : G.Vertex) :
      (if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
        then ε ^ 5 / 18 else 0) ≤
        G.boundedDecodingVertexValue table ε default vertex := by
    by_cases hnotable :
        (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
    · simpa [hnotable] using
        G.epsilon_pow_five_div_eighteen_le_boundedDecodingVertexValue
          table ε hε default vertex hnotable
    · simpa [hnotable, boundedDecodingVertexValue] using
        (Finset.expect_nonneg fun neighbor _ ↦
          G.boundedDecodingEdgeValue_nonneg table ε default vertex neighbor)
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hfractionBound :
      G.boundedNeighborNotableVertexFraction table ε * (ε ^ 5 / 18) ≤
        G.boundedDecodingValue table ε default := by
    rw [boundedNeighborNotableVertexFraction, boundedDecodingValue,
      candidateDecodingValue]
    calc
      (𝔼 vertex,
          if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty then 1 else 0) *
          (ε ^ 5 / 18) =
          𝔼 vertex,
            (if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty then 1 else 0) *
              (ε ^ 5 / 18) := Finset.expect_mul _ _ _
      _ = 𝔼 vertex,
          if (G.boundedNeighborNotableCoordinates table ε vertex).Nonempty
            then ε ^ 5 / 18 else 0 := by
        apply Finset.expect_congr rfl
        intro vertex _
        split <;> simp_all
      _ ≤ 𝔼 vertex, 𝔼 neighbor,
          G.boundedDecodingEdgeValue table ε default vertex neighbor := by
        simpa [boundedDecodingVertexValue, boundedDecodingEdgeValue] using havg
  have hscale : 0 ≤ ε ^ 5 / 18 :=
    div_nonneg (pow_nonneg hε.1.le _) (by norm_num)
  calc
    τ * ε ^ 5 / 18 = τ * (ε ^ 5 / 18) := by ring
    _ ≤ G.boundedNeighborNotableVertexFraction table ε * (ε ^ 5 / 18) :=
      mul_le_mul_of_nonneg_right hfraction hscale
    _ ≤ G.boundedDecodingValue table ε default := hfractionBound
    _ = G.boundedDecodingValue table ε ⟨0, hq⟩ := rfl

/-- Deterministic bounded-table soundness: finite maximization extracts one global Unique Games
labeling whose value is at least the decoded `τ ε⁵/18`. -/
theorem excess_mul_epsilon_pow_five_div_eighteen_le_optimum
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    [Nonempty (Fin q)]
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ * ε ^ 5 / 18 ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) := by
  exact
    (G.excess_mul_epsilon_pow_five_div_eighteen_le_boundedDecodingValue
      htester hq table ε τ hε hvalue).trans
      (G.boundedDecodingValue_le_optimum table ε ⟨0, hq⟩)

/-! ### Exercise 7.26: ordinary-influence long-code soundness -/

/-- Ordinary influence is convex under a finite uniform average; this is Exercise 2.48 at
correlation one. -/
theorem influence_uniformExpectation_le {ι : Type*}
    [Fintype ι] [Nonempty ι]
    (functions : ι → {−1,1}^[q] → ℝ) (coordinate : Fin q) :
    influence (fun x ↦ 𝔼 index, functions index x) coordinate ≤
      𝔼 index, influence (functions index) coordinate := by
  simpa only [stableInfluence_one_eq_influence] using
    (stableInfluence_uniformExpectation_le (q := q) 1
      (by exact ⟨zero_le_one, le_rfl⟩) functions coordinate)

/-- Ordinary influence reindexes under the coordinate permutation used by the long-code
constraint. -/
theorem influence_comp_permuteInput
    (π : Equiv.Perm (Fin q)) (f : {−1,1}^[q] → ℝ) (coordinate : Fin q) :
    influence (f ∘ permuteInput π) coordinate =
      influence f (π.symm coordinate) := by
  simpa only [stableInfluence_one_eq_influence] using
    (stableInfluence_comp_permuteInput (q := q) 1 π f coordinate)

/-- Ordinary influence of a bounded cube function is at most one. -/
theorem boundedCubeFunction_influence_le_one
    (f : BoundedCubeFunction q) (coordinate : Fin q) :
    influence f.toFun coordinate ≤ 1 := by
  simpa only [stableInfluence_one_eq_influence] using
    boundedCubeFunction_stableInfluence_le_one f 1
      (by exact ⟨zero_le_one, le_rfl⟩) coordinate

/-- Coordinates whose ordinary influence is large in the bounded averaged-neighbor function. -/
noncomputable def boundedNeighborInfluentialCoordinates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) :
    Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε < influence (G.boundedAveragedNeighborFunction table vertex).toFun coordinate

/-- Coordinates whose ordinary influence is large in one bounded long-code table entry. -/
noncomputable def boundedInfluentialCoordinates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) :
    Finset (Fin q) :=
  Finset.univ.filter fun coordinate ↦
    ε / 2 ≤ influence (table vertex).toFun coordinate

/-- Convexity and permutation transport for ordinary influence of the bounded neighbor
average. -/
theorem influence_boundedAveragedNeighborFunction_le
    (table : G.BoundedLongCodeTable) (vertex : G.Vertex) (coordinate : Fin q) :
    influence (G.boundedAveragedNeighborFunction table vertex).toFun coordinate ≤
      𝔼 neighbor,
        influence (table (G.neighborVertex vertex neighbor)).toFun
          ((G.permutation vertex neighbor).symm coordinate) := by
  have hconvex := influence_uniformExpectation_le (q := q)
    (fun neighbor ↦ G.boundedTwistedLongCode table vertex neighbor) coordinate
  simpa only [boundedAveragedNeighborFunction, BoundedCubeFunction.toFun,
    boundedTwistedLongCode, influence_comp_permuteInput] using hconvex

/-- Fraction of vertices whose bounded neighbor average has an ordinary influential
coordinate. -/
noncomputable def boundedNeighborInfluentialVertexFraction
    (table : G.BoundedLongCodeTable) (ε : ℝ) : ℝ :=
  𝔼 vertex,
    if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty then 1 else 0

/-- Soundness against functions with small ordinary influences forces every positive excess
`τ` to be supported on at least a `τ` fraction of influential averaged vertices. -/
theorem excess_le_boundedNeighborInfluentialVertexFraction
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoInfluentialsTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ ≤ G.boundedNeighborInfluentialVertexFraction table ε := by
  have herror := htester.error_mem_Icc ε hε
  have hpointwise (vertex : G.Vertex) :
      (testerFamily q hq).acceptanceProbability
          (G.boundedAveragedNeighborFunction table vertex) ≤
        α + error ε +
          (if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
            then 1 else 0) := by
    by_cases hinfluential :
        (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
    · have hprob := (testerFamily q hq).acceptanceProbability_mem_Icc
          (G.boundedAveragedNeighborFunction table vertex)
      simp only [hinfluential, if_true]
      exact hprob.2.trans (by linarith [htester.alpha_pos, herror.1])
    · have hsmall : HasSmallInfluences ε
          (G.boundedAveragedNeighborFunction table vertex).toFun := by
        rw [hasSmallInfluences_iff]
        intro coordinate
        apply le_of_not_gt
        intro hlarge
        apply hinfluential
        exact ⟨coordinate, by
          simp [boundedNeighborInfluentialCoordinates, hlarge]⟩
      have hsound := htester.noInfluentials_sound q hq ε hε
        (G.boundedAveragedNeighborFunction table vertex) hsmall
      simpa [hinfluential] using hsound
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hupper : G.boundedLongCodeValue (testerFamily q hq) table ≤
      α + error ε + G.boundedNeighborInfluentialVertexFraction table ε := by
    rw [boundedLongCodeValue, boundedNeighborInfluentialVertexFraction]
    calc
      (𝔼 vertex,
          (testerFamily q hq).acceptanceProbability
            (G.boundedAveragedNeighborFunction table vertex)) ≤
          𝔼 vertex, (α + error ε +
            (if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
              then 1 else 0)) := havg
      _ = α + error ε +
          𝔼 vertex,
            if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
              then 1 else 0 := by
        simp_rw [Finset.expect_add_distrib]
        simp
  linarith

/-- Probability that an influential coordinate of the bounded neighbor average remains
influential after transport to a sampled neighbor table. -/
noncomputable def boundedInfluentialNeighborProbability
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex)
    (coordinate : Fin q) : ℝ :=
  𝔼 neighbor,
    if (G.permutation vertex neighbor).symm coordinate ∈
        G.boundedInfluentialCoordinates table ε (G.neighborVertex vertex neighbor)
      then 1 else 0

/-- A coordinate with ordinary influence above `ε` in the neighbor average is transported to
a coordinate of influence at least `ε/2` with probability at least `ε/2`. -/
theorem half_epsilon_le_boundedInfluentialNeighborProbability
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (vertex : G.Vertex) (coordinate : Fin q)
    (hcoordinate : coordinate ∈
      G.boundedNeighborInfluentialCoordinates table ε vertex) :
    ε / 2 ≤ G.boundedInfluentialNeighborProbability table ε vertex coordinate := by
  have hinfluential : ε <
      influence (G.boundedAveragedNeighborFunction table vertex).toFun coordinate :=
    (Finset.mem_filter.mp hcoordinate).2
  have hmean : ε < 𝔼 neighbor,
      influence (table (G.neighborVertex vertex neighbor)).toFun
        ((G.permutation vertex neighbor).symm coordinate) :=
    hinfluential.trans_le
      (G.influence_boundedAveragedNeighborFunction_le table vertex coordinate)
  have hthreshold := half_lt_thresholdProbability_of_lt_expect
    (fun neighbor ↦ influence
      (table (G.neighborVertex vertex neighbor)).toFun
      ((G.permutation vertex neighbor).symm coordinate))
    ε hε.1 (fun neighbor ↦
      ⟨influence_nonneg _ _,
        boundedCubeFunction_influence_le_one
          (table (G.neighborVertex vertex neighbor))
          ((G.permutation vertex neighbor).symm coordinate)⟩) hmean
  apply le_of_lt
  simpa [boundedInfluentialNeighborProbability,
    boundedInfluentialCoordinates] using hthreshold

/-- Candidate labels for ordinary-influence decoding are the union of the local and averaged
influential-coordinate sets. -/
noncomputable def boundedOrdinaryDecodingCandidates
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) :
    Finset (Fin q) :=
  G.boundedInfluentialCoordinates table ε vertex ∪
    G.boundedNeighborInfluentialCoordinates table ε vertex

/-- For fixed alphabet size `q`, every ordinary-influence candidate set has cardinality at most
`2q`. -/
theorem card_boundedOrdinaryDecodingCandidates_le
    (table : G.BoundedLongCodeTable) (ε : ℝ) (vertex : G.Vertex) :
    ((G.boundedOrdinaryDecodingCandidates table ε vertex).card : ℝ) ≤
      2 * q := by
  have hlocal :
      ((G.boundedInfluentialCoordinates table ε vertex).card : ℝ) ≤ q := by
    have hcard : (G.boundedInfluentialCoordinates table ε vertex).card ≤ q := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (G.boundedInfluentialCoordinates table ε vertex))
    exact_mod_cast hcard
  have havg :
      ((G.boundedNeighborInfluentialCoordinates table ε vertex).card : ℝ) ≤ q := by
    have hcard :
        (G.boundedNeighborInfluentialCoordinates table ε vertex).card ≤ q := by
      simpa using Finset.card_le_card
        (Finset.subset_univ
          (G.boundedNeighborInfluentialCoordinates table ε vertex))
    exact_mod_cast hcard
  calc
    ((G.boundedOrdinaryDecodingCandidates table ε vertex).card : ℝ) ≤
        (G.boundedInfluentialCoordinates table ε vertex).card +
          (G.boundedNeighborInfluentialCoordinates table ε vertex).card := by
      exact_mod_cast Finset.card_union_le
        (G.boundedInfluentialCoordinates table ε vertex)
        (G.boundedNeighborInfluentialCoordinates table ε vertex)
    _ ≤ q + q := add_le_add hlocal havg
    _ = 2 * q := by ring

/-- A nonempty candidate set of size at most `2q` assigns probability at least `1/(2q)` to
each candidate. -/
theorem one_div_two_mul_q_le_inv_card
    (candidates : Finset (Fin q))
    (hnonempty : candidates.Nonempty)
    (hcard : (candidates.card : ℝ) ≤ 2 * q) :
    1 / (2 * (q : ℝ)) ≤ 1 / (candidates.card : ℝ) := by
  have hcardPos : (0 : ℝ) < candidates.card := by
    exact_mod_cast hnonempty.card_pos
  exact one_div_le_one_div_of_le hcardPos hcard

/-- Candidate-pair success on one edge for ordinary-influence decoding. -/
noncomputable def boundedOrdinaryDecodingEdgeValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) : ℝ :=
  G.candidateDecodingEdgeValue
    (G.boundedOrdinaryDecodingCandidates table ε) default vertex neighbor

/-- Ordinary-influence candidate decoding has nonnegative success probability on every edge. -/
theorem boundedOrdinaryDecodingEdgeValue_nonneg
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) (neighbor : G.Neighbor vertex) :
    0 ≤ G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor :=
  G.candidateDecodingEdgeValue_nonneg
    (G.boundedOrdinaryDecodingCandidates table ε) default vertex neighbor

/-- If a source influential coordinate and its transported target are both candidates, the
decoded edge succeeds with probability at least `1/(4q²)`. -/
theorem one_div_four_mul_q_sq_le_boundedOrdinaryDecodingEdgeValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (hq : 0 < q)
    (default : Fin q) (vertex : G.Vertex) (neighbor : G.Neighbor vertex)
    (coordinate : Fin q)
    (hsource : coordinate ∈
      G.boundedNeighborInfluentialCoordinates table ε vertex)
    (htarget : (G.permutation vertex neighbor).symm coordinate ∈
      G.boundedInfluentialCoordinates table ε (G.neighborVertex vertex neighbor)) :
    1 / (4 * (q : ℝ) ^ 2) ≤
      G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := by
  let sourceCandidates := G.boundedOrdinaryDecodingCandidates table ε vertex
  let targetCandidates :=
    G.boundedOrdinaryDecodingCandidates table ε (G.neighborVertex vertex neighbor)
  let targetCoordinate := (G.permutation vertex neighbor).symm coordinate
  have hsourceCandidate : coordinate ∈ sourceCandidates := by
    simp [sourceCandidates, boundedOrdinaryDecodingCandidates, hsource]
  have htargetCandidate : targetCoordinate ∈ targetCandidates := by
    simp [targetCandidates, targetCoordinate, boundedOrdinaryDecodingCandidates, htarget]
  have hsourceNonempty : sourceCandidates.Nonempty := ⟨coordinate, hsourceCandidate⟩
  have htargetNonempty : targetCandidates.Nonempty :=
    ⟨targetCoordinate, htargetCandidate⟩
  have hsourceInv : 1 / (2 * (q : ℝ)) ≤
      1 / (sourceCandidates.card : ℝ) :=
    one_div_two_mul_q_le_inv_card sourceCandidates hsourceNonempty
      (G.card_boundedOrdinaryDecodingCandidates_le table ε vertex)
  have htargetInv : 1 / (2 * (q : ℝ)) ≤
      1 / (targetCandidates.card : ℝ) :=
    one_div_two_mul_q_le_inv_card targetCandidates htargetNonempty
      (G.card_boundedOrdinaryDecodingCandidates_le table ε
        (G.neighborVertex vertex neighbor))
  have hpair : 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) ≤
      G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := by
    simpa [boundedOrdinaryDecodingEdgeValue, candidateDecodingEdgeValue,
      sourceCandidates, targetCandidates, targetCoordinate] using
      finiteCandidatePairExpectation_ge sourceCandidates targetCandidates default
        (fun sourceLabel targetLabel ↦
          G.permutation vertex neighbor targetLabel = sourceLabel)
        hsourceCandidate htargetCandidate (by simp [targetCoordinate])
  have hbaseNonneg : 0 ≤ 1 / (2 * (q : ℝ)) := by positivity
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    1 / (4 * (q : ℝ) ^ 2) =
        (1 / (2 * (q : ℝ))) * (1 / (2 * (q : ℝ))) := by
      field_simp [ne_of_gt hqReal]
      all_goals ring
    _ ≤ (1 / (sourceCandidates.card : ℝ)) *
        (1 / (targetCandidates.card : ℝ)) :=
      mul_le_mul hsourceInv htargetInv hbaseNonneg
        (by positivity)
    _ = 1 / ((sourceCandidates.card : ℝ) * targetCandidates.card) := by
      field_simp [Nat.cast_ne_zero.mpr hsourceNonempty.card_pos.ne',
        Nat.cast_ne_zero.mpr htargetNonempty.card_pos.ne']
    _ ≤ G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := hpair

/-- Expected ordinary-influence decoded value from one source vertex. -/
noncomputable def boundedOrdinaryDecodingVertexValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q)
    (vertex : G.Vertex) : ℝ :=
  𝔼 neighbor,
    G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor

/-- Every source vertex with an influential averaged coordinate contributes at least
`ε/(8q²)` to the ordinary-influence decoding. -/
theorem epsilon_div_eight_mul_q_sq_le_boundedOrdinaryDecodingVertexValue
    (table : G.BoundedLongCodeTable) (ε : ℝ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hq : 0 < q)
    (default : Fin q) (vertex : G.Vertex)
    (hinfluential :
      (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty) :
    ε / (8 * (q : ℝ) ^ 2) ≤
      G.boundedOrdinaryDecodingVertexValue table ε default vertex := by
  let coordinate := Classical.choose hinfluential
  have hcoordinate : coordinate ∈
      G.boundedNeighborInfluentialCoordinates table ε vertex :=
    Classical.choose_spec hinfluential
  have hpointwise (neighbor : G.Neighbor vertex) :
      (1 / (4 * (q : ℝ) ^ 2)) *
          (if (G.permutation vertex neighbor).symm coordinate ∈
              G.boundedInfluentialCoordinates table ε
                (G.neighborVertex vertex neighbor)
            then 1 else 0) ≤
        G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := by
    by_cases htarget : (G.permutation vertex neighbor).symm coordinate ∈
        G.boundedInfluentialCoordinates table ε (G.neighborVertex vertex neighbor)
    · simpa [htarget] using
        G.one_div_four_mul_q_sq_le_boundedOrdinaryDecodingEdgeValue
          table ε hq default vertex neighbor coordinate hcoordinate htarget
    · simp [htarget,
        G.boundedOrdinaryDecodingEdgeValue_nonneg table ε default vertex neighbor]
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset (G.Neighbor vertex)))
    fun neighbor _ ↦ hpointwise neighbor
  have hmatch : ε / 2 ≤
      G.boundedInfluentialNeighborProbability table ε vertex coordinate :=
    G.half_epsilon_le_boundedInfluentialNeighborProbability table ε
      ⟨hε.1.le, hε.2⟩ vertex coordinate hcoordinate
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    ε / (8 * (q : ℝ) ^ 2) =
        (1 / (4 * (q : ℝ) ^ 2)) * (ε / 2) := by
      field_simp [ne_of_gt hqReal]
      all_goals ring
    _ ≤ (1 / (4 * (q : ℝ) ^ 2)) *
        G.boundedInfluentialNeighborProbability table ε vertex coordinate :=
      mul_le_mul_of_nonneg_left hmatch (by positivity)
    _ = 𝔼 neighbor, (1 / (4 * (q : ℝ) ^ 2)) *
        (if (G.permutation vertex neighbor).symm coordinate ∈
            G.boundedInfluentialCoordinates table ε (G.neighborVertex vertex neighbor)
          then 1 else 0) := by
      rw [boundedInfluentialNeighborProbability, Finset.mul_expect]
    _ ≤ 𝔼 neighbor,
        G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := havg

/-- Expected Unique Games value of the global product decoding induced by ordinary-influence
candidates. -/
noncomputable def boundedOrdinaryDecodingValue
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q) : ℝ :=
  G.candidateDecodingValue (G.boundedOrdinaryDecodingCandidates table ε) default

/-- Ordinary-influence randomized decoding is bounded by the finite Unique Games optimum. -/
theorem boundedOrdinaryDecodingValue_le_optimum
    [Nonempty (Fin q)]
    (table : G.BoundedLongCodeTable) (ε : ℝ) (default : Fin q) :
    G.boundedOrdinaryDecodingValue table ε default ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) :=
  G.candidateDecodingValue_le_optimum
    (G.boundedOrdinaryDecodingCandidates table ε) default

/-- Exercise 7.26, ordinary-influence decoding: positive tester excess `τ` yields one global
randomized labeling of expected value at least `τε/(8q²)`. -/
theorem excess_mul_epsilon_div_eight_mul_q_sq_le_boundedOrdinaryDecodingValue
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoInfluentialsTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ * ε / (8 * (q : ℝ) ^ 2) ≤
      G.boundedOrdinaryDecodingValue table ε ⟨0, hq⟩ := by
  let default : Fin q := ⟨0, hq⟩
  have hfraction : τ ≤ G.boundedNeighborInfluentialVertexFraction table ε :=
    G.excess_le_boundedNeighborInfluentialVertexFraction htester hq table ε τ
      ⟨hε.1.le, hε.2⟩ hvalue
  have hpointwise (vertex : G.Vertex) :
      (if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
        then ε / (8 * (q : ℝ) ^ 2) else 0) ≤
        G.boundedOrdinaryDecodingVertexValue table ε default vertex := by
    by_cases hinfluential :
        (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
    · simpa [hinfluential] using
        G.epsilon_div_eight_mul_q_sq_le_boundedOrdinaryDecodingVertexValue
          table ε hε hq default vertex hinfluential
    · simpa [hinfluential, boundedOrdinaryDecodingVertexValue] using
        (Finset.expect_nonneg fun neighbor _ ↦
          G.boundedOrdinaryDecodingEdgeValue_nonneg table ε default vertex neighbor)
  have havg := Finset.expect_le_expect
    (s := (Finset.univ : Finset G.Vertex)) fun vertex _ ↦ hpointwise vertex
  have hfractionBound :
      G.boundedNeighborInfluentialVertexFraction table ε *
          (ε / (8 * (q : ℝ) ^ 2)) ≤
        G.boundedOrdinaryDecodingValue table ε default := by
    rw [boundedNeighborInfluentialVertexFraction, boundedOrdinaryDecodingValue,
      candidateDecodingValue]
    calc
      (𝔼 vertex,
          if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
            then 1 else 0) * (ε / (8 * (q : ℝ) ^ 2)) =
          𝔼 vertex,
            (if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
              then 1 else 0) * (ε / (8 * (q : ℝ) ^ 2)) :=
        Finset.expect_mul _ _ _
      _ = 𝔼 vertex,
          if (G.boundedNeighborInfluentialCoordinates table ε vertex).Nonempty
            then ε / (8 * (q : ℝ) ^ 2) else 0 := by
        apply Finset.expect_congr rfl
        intro vertex _
        split <;> simp_all
      _ ≤ 𝔼 vertex, 𝔼 neighbor,
          G.boundedOrdinaryDecodingEdgeValue table ε default vertex neighbor := by
        simpa [boundedOrdinaryDecodingVertexValue,
          boundedOrdinaryDecodingEdgeValue] using havg
  have hscale : 0 ≤ ε / (8 * (q : ℝ) ^ 2) :=
    div_nonneg hε.1.le (mul_nonneg (by norm_num) (sq_nonneg (q : ℝ)))
  calc
    τ * ε / (8 * (q : ℝ) ^ 2) =
        τ * (ε / (8 * (q : ℝ) ^ 2)) := by ring
    _ ≤ G.boundedNeighborInfluentialVertexFraction table ε *
        (ε / (8 * (q : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hfraction hscale
    _ ≤ G.boundedOrdinaryDecodingValue table ε default := hfractionBound
    _ = G.boundedOrdinaryDecodingValue table ε ⟨0, hq⟩ := rfl

/-- Exercise 7.26, deterministic endpoint: finite maximization extracts one global labeling,
so ordinary-influence tester excess `τ` implies Unique Games optimum at least `τε/(8q²)`. -/
theorem excess_mul_epsilon_div_eight_mul_q_sq_le_optimum_of_noInfluentials
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    [Nonempty (Fin q)]
    (htester : IsDictatorVsNoInfluentialsTest Ψ α β error testerFamily)
    (hq : 0 < q) (table : G.BoundedLongCodeTable)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hvalue : α + error ε + τ ≤
      G.boundedLongCodeValue (testerFamily q hq) table) :
    τ * ε / (8 * (q : ℝ) ^ 2) ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) :=
  (G.excess_mul_epsilon_div_eight_mul_q_sq_le_boundedOrdinaryDecodingValue
      htester hq table ε τ hε hvalue).trans
    (G.boundedOrdinaryDecodingValue_le_optimum table ε ⟨0, hq⟩)

end RegularUniqueGame

/-! ### Removing isolated variables -/

/-- A nonempty CSP constraint multiset before deleting isolated declared variables. -/
structure RawCSPInstance {D : Type u} (Ψ : CSPTemplate D) (V : Type v) where
  /-- Constraint occurrences. -/
  constraints : Multiset (CSPConstraint Ψ V)
  /-- At least one constraint is present. -/
  constraints_nonempty : constraints ≠ 0

namespace RawCSPInstance

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}
  (P : RawCSPInstance Ψ V)

/-- Variables that occur in at least one constraint scope. -/
def ParticipatingVariable :=
  {variableName : V // ∃ constraint ∈ P.constraints,
    variableName ∈ Set.range constraint.scope}

/-- Restrict one raw constraint occurrence to its intrinsically participating variable type. -/
def participatingConstraint (constraint : CSPConstraint Ψ V)
    (hconstraint : constraint ∈ P.constraints) :
    CSPConstraint Ψ P.ParticipatingVariable where
  predicate := constraint.predicate
  scope := {
    toFun := fun position ↦ ⟨constraint.scope position,
      ⟨constraint, hconstraint, position, rfl⟩⟩
    inj' := fun _ _ heq ↦ constraint.scope.injective
      (congrArg Subtype.val heq) }

/-- The genuine CSP obtained by discarding isolated variable names. -/
def removeIsolatedVariables : CSPInstance Ψ P.ParticipatingVariable where
  constraints := P.constraints.attach.map fun constraint ↦
    P.participatingConstraint constraint.1 constraint.2
  constraints_nonempty := by
    intro hzero
    rw [Multiset.map_eq_zero] at hzero
    apply P.constraints_nonempty
    apply Multiset.card_eq_zero.mp
    rw [← Multiset.card_attach, hzero]
    rfl
  participates := by
    intro variableName
    obtain ⟨constraint, hconstraint, position, hposition⟩ := variableName.2
    refine ⟨P.participatingConstraint constraint hconstraint,
      Multiset.mem_map.mpr ⟨⟨constraint, hconstraint⟩, by simp, rfl⟩, ?_⟩
    exact ⟨position, Subtype.ext hposition⟩

/-- Raw normalized value before isolated-variable removal. -/
def value (assignment : V → D) : ℚ :=
  ((P.constraints.map fun constraint ↦
    constraint.satisfiedIndicator assignment).sum : ℚ) / P.constraints.card

/-- Restrict a raw assignment to participating variables. -/
def restrictAssignment (assignment : V → D) : P.ParticipatingVariable → D :=
  assignment ∘ Subtype.val

@[simp] theorem participatingConstraint_satisfiedIndicator
    (constraint : CSPConstraint Ψ V) (hconstraint : constraint ∈ P.constraints)
    (assignment : V → D) :
    (P.participatingConstraint constraint hconstraint).satisfiedIndicator
        (P.restrictAssignment assignment) =
      constraint.satisfiedIndicator assignment := by
  rfl

/-- Removing isolated variables preserves every raw assignment's value exactly. -/
theorem value_restrictAssignment (assignment : V → D) :
    P.removeIsolatedVariables.value (P.restrictAssignment assignment) =
      P.value assignment := by
  unfold CSPInstance.value CSPInstance.satisfiedCount value
  simp only [removeIsolatedVariables, Nat.cast_multiset_sum, Multiset.card_map,
    Multiset.card_attach, Multiset.map_map, Function.comp_apply,
    participatingConstraint_satisfiedIndicator]
  have hattach :
      (P.constraints.attach.map fun constraint ↦
        ((constraint.1.satisfiedIndicator assignment : ℕ) : ℚ)) =
        P.constraints.map fun constraint ↦
          ((constraint.satisfiedIndicator assignment : ℕ) : ℚ) :=
    Multiset.attach_map_val' P.constraints fun constraint ↦
      ((constraint.satisfiedIndicator assignment : ℕ) : ℚ)
  rw [hattach]

/-- Extend an assignment on participating variables, using an arbitrary default only on isolated
variables. -/
noncomputable def extendAssignment [Nonempty D]
    (assignment : P.ParticipatingVariable → D) : V → D := by
  classical
  intro variableName
  exact if hparticipates : ∃ constraint ∈ P.constraints,
      variableName ∈ Set.range constraint.scope
    then assignment ⟨variableName, hparticipates⟩
    else Classical.choice ‹Nonempty D›

@[simp] theorem restrictAssignment_extendAssignment [Nonempty D]
    (assignment : P.ParticipatingVariable → D) :
    P.restrictAssignment (P.extendAssignment assignment) = assignment := by
  classical
  funext variableName
  change (if hparticipates : ∃ constraint ∈ P.constraints,
      variableName.1 ∈ Set.range constraint.scope
    then assignment ⟨variableName.1, hparticipates⟩
    else Classical.choice ‹Nonempty D›) = assignment variableName
  rw [dif_pos variableName.2]
  rfl

/-- Every assignment after isolated-variable removal is the restriction of a raw assignment with
the same value. -/
theorem exists_raw_assignment_same_value [Nonempty D]
    (assignment : P.ParticipatingVariable → D) :
    ∃ rawAssignment : V → D,
      P.value rawAssignment = P.removeIsolatedVariables.value assignment := by
  refine ⟨P.extendAssignment assignment, ?_⟩
  rw [← P.value_restrictAssignment, P.restrictAssignment_extendAssignment]

section Optimum

variable [Finite D] [Nonempty D] [Finite V]

noncomputable local instance : Finite P.ParticipatingVariable :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Maximizing raw assignment. -/
noncomputable def optimalAssignment : V → D :=
  Classical.choose (Finite.exists_max P.value)

/-- Raw optimum before deleting isolated variables. -/
noncomputable def optimum : ℚ :=
  P.value P.optimalAssignment

theorem value_le_optimum (assignment : V → D) :
    P.value assignment ≤ P.optimum :=
  Classical.choose_spec (Finite.exists_max P.value) assignment

/-- Exercise 7.31(c): deleting isolated variable names preserves the CSP optimum exactly. -/
theorem optimum_removeIsolatedVariables :
    P.removeIsolatedVariables.optimum = P.optimum := by
  unfold CSPInstance.optimum optimum
  apply le_antisymm
  · obtain ⟨rawAssignment, hvalue⟩ :=
      P.exists_raw_assignment_same_value
        P.removeIsolatedVariables.optimalAssignment
    rw [← hvalue]
    exact P.value_le_optimum rawAssignment
  · rw [← P.value_restrictAssignment P.optimalAssignment]
    exact P.removeIsolatedVariables.value_le_optimum
      (P.restrictAssignment P.optimalAssignment)

end Optimum

end RawCSPInstance

/-! ### From a weighted experiment to an unweighted CSP -/

namespace WeightedConstraintExperiment

variable {D : Type u} {Ψ : CSPTemplate D} {V : Type v}
  (E : WeightedConstraintExperiment.{u, v, w} D Ψ V)

/-- Explicit denominator-clearing data for a finite PMF: the weighted law is the pushforward of
the uniform law on a finite nonempty occurrence type.  Such data exists for rational weights, but
is intentionally not asserted for an arbitrary `PMF`. -/
structure UniformRefinement where
  /-- Uniform constraint-occurrence type after clearing denominators. -/
  Occurrence : Type z
  /-- The refined occurrence set is finite. -/
  [occurrenceFintype : Fintype Occurrence]
  /-- At least one refined occurrence is present. -/
  [occurrenceNonempty : Nonempty Occurrence]
  /-- Weighted outcome represented by a refined occurrence. -/
  outcome : Occurrence → E.Outcome
  /-- Pushforward of the uniform refined law is exactly the original weighted law. -/
  law_eq : (uniformPMF Occurrence).map outcome = E.law

attribute [instance] UniformRefinement.occurrenceFintype
  UniformRefinement.occurrenceNonempty

namespace UniformRefinement

variable (R : E.UniformRefinement)

/-! ### Literal global deletion after uniform refinement -/

/-- A denominator-cleared base occurrence together with `r` independent clone indices.  Padding
to the common arity bound keeps every base occurrence at the same multiplicity. -/
abbrev PaddedCloneOccurrence (r M : ℕ) :=
  R.Occurrence × (Fin r → Fin M)

/-- The cloned scope obtained by restricting the common padded clone tuple to the positions
actually used by this occurrence. -/
def paddedCloneScope (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (sample : PaddedCloneOccurrence E R r M) :
    Fin (Ψ.arity (E.predicate (R.outcome sample.1))) → V × Fin M :=
  fun position ↦
    (E.scope (R.outcome sample.1) position,
      sample.2 (Fin.castLE (harity (R.outcome sample.1)) position))

/-- Indicator payoff of one padded cloned occurrence. -/
def paddedClonePayoff (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D)
    (sample : PaddedCloneOccurrence E R r M) : ℝ :=
  E.clonePayoff assignment (R.outcome sample.1)
    (fun position ↦
      sample.2 (Fin.castLE (harity (R.outcome sample.1)) position))

/-- Uniform value of the fully expanded padded clone multiset before deleting collisions. -/
noncomputable def paddedCloneValue (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D) : ℝ :=
  𝔼 sample : PaddedCloneOccurrence E R r M,
    paddedClonePayoff E R r M harity assignment sample

/-- The uniform padded multiset is exactly the weighted operational clone experiment.  The
explicit refinement witness supplies the base-law denominator clearing; padding supplies a common
number `M^r` of clone tuples for every occurrence. -/
theorem paddedCloneValue_eq_clone_value
    (r M : ℕ) (hM : 0 < M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D) :
    paddedCloneValue E R r M harity assignment =
      (E.clone M hM).value assignment := by
  rw [paddedCloneValue, fintype_expect_prod, E.clone_value_eq_iterated,
    ← R.law_eq, pmfExpectation_map, pmfExpectation_uniformPMF_eq_expect]
  apply Finset.expect_congr rfl
  intro occurrence _
  exact uniformPaddedCloneExpectation
    (Ψ.arity (E.predicate (R.outcome occurrence))) r M
    (harity (R.outcome occurrence)) hM
    (E.clonePayoff assignment (R.outcome occurrence))

/-- Collision-free padded clone occurrences retained by the literal global deletion operation. -/
def PaddedCloneGood (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (sample : PaddedCloneOccurrence E R r M) : Prop :=
  Function.Injective (paddedCloneScope E R r M harity sample)

/-- The globally retained occurrence type after filtering the full uniform refined multiset. -/
abbrev GloballyFilteredCloneOccurrence (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :=
  {sample : PaddedCloneOccurrence E R r M // PaddedCloneGood E R r M harity sample}

noncomputable instance paddedCloneGoodDecidable
    [DecidableEq V] (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    DecidablePred (PaddedCloneGood E R r M harity) :=
  fun _sample ↦ Classical.propDecidable _

/-- If the common arity fits in the clone alphabet, the global filter retains an occurrence. -/
theorem exists_paddedCloneGood
    (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    ∃ sample : PaddedCloneOccurrence E R r M,
      PaddedCloneGood E R r M harity sample := by
  obtain ⟨occurrence⟩ := R.occurrenceNonempty
  refine ⟨(occurrence, Fin.castLE hrM), ?_⟩
  intro first second heq
  apply Fin.castLE_injective (harity (R.outcome occurrence))
  apply Fin.castLE_injective hrM
  exact (Prod.mk.inj heq).2

/-- One retained occurrence as an injective CSP constraint. -/
def globallyFilteredCloneConstraint
    [DecidableEq V] (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (sample : GloballyFilteredCloneOccurrence E R r M harity) :
    CSPConstraint Ψ (V × Fin M) where
  predicate := E.predicate (R.outcome sample.1.1)
  scope := {
    toFun := paddedCloneScope E R r M harity sample.1
    inj' := sample.2 }

/-- The literal unweighted multiset obtained by globally deleting every padded clone occurrence
whose resulting scope repeats a variable. -/
noncomputable def globallyFilteredCloneRawCSP
    [DecidableEq V] (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    RawCSPInstance Ψ (V × Fin M) := by
  classical
  let sample : PaddedCloneOccurrence E R r M :=
    Classical.choose (exists_paddedCloneGood E R r M hrM harity)
  have hsample : PaddedCloneGood E R r M harity sample :=
    Classical.choose_spec (exists_paddedCloneGood E R r M hrM harity)
  letI : Nonempty (GloballyFilteredCloneOccurrence E R r M harity) :=
    ⟨⟨sample, hsample⟩⟩
  exact {
    constraints :=
      (Finset.univ : Finset (GloballyFilteredCloneOccurrence E R r M harity)).1.map
        (globallyFilteredCloneConstraint E R r M harity)
    constraints_nonempty := by
      obtain ⟨sample⟩ :=
        (inferInstance : Nonempty (GloballyFilteredCloneOccurrence E R r M harity))
      intro hzero
      have hmem : globallyFilteredCloneConstraint E R r M harity sample ∈
          (Finset.univ :
            Finset (GloballyFilteredCloneOccurrence E R r M harity)).1.map
              (globallyFilteredCloneConstraint E R r M harity) :=
        Multiset.mem_map.mpr ⟨sample, by simp, rfl⟩
      simp [hzero] at hmem }

/-- The real cast of the globally filtered raw-CSP value is exactly uniform expectation over the
single globally retained subtype. -/
theorem globallyFilteredCloneRawCSP_value_eq_expectation
    [DecidableEq V] (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D) :
    (((globallyFilteredCloneRawCSP E R r M hrM harity).value assignment : ℚ) : ℝ) =
      𝔼 sample : GloballyFilteredCloneOccurrence E R r M harity,
        paddedClonePayoff E R r M harity assignment sample.1 := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  have hraw : (globallyFilteredCloneRawCSP E R r M hrM harity).value assignment =
      (∑ sample : GloballyFilteredCloneOccurrence E R r M harity,
        if Ψ.eval (E.predicate (R.outcome sample.1.1))
            (assignment ∘ paddedCloneScope E R r M harity sample.1)
          then (1 : ℚ) else 0) /
        Fintype.card (GloballyFilteredCloneOccurrence E R r M harity) := by
    unfold RawCSPInstance.value
    simp [globallyFilteredCloneRawCSP, globallyFilteredCloneConstraint,
      CSPConstraint.satisfiedIndicator]
  rw [hraw]
  push_cast
  apply congrArg₂ (fun numerator denominator : ℝ ↦ numerator / denominator)
  · apply Finset.sum_congr rfl
    intro sample _
    unfold paddedClonePayoff clonePayoff paddedCloneScope
    change
      (((if Ψ.eval (E.predicate (R.outcome sample.1.1))
          (fun position ↦ assignment
            (E.scope (R.outcome sample.1.1) position,
              sample.1.2
                (Fin.castLE (harity (R.outcome sample.1.1)) position)))
        then (1 : ℚ) else 0 : ℚ) : ℝ)) =
      if Ψ.eval (E.predicate (R.outcome sample.1.1))
          (fun position ↦ assignment
            (E.scope (R.outcome sample.1.1) position,
              sample.1.2
                (Fin.castLE (harity (R.outcome sample.1.1)) position)))
        then 1 else 0
    cases Ψ.eval (E.predicate (R.outcome sample.1.1))
        (fun position ↦ assignment
          (E.scope (R.outcome sample.1.1) position,
            sample.1.2
              (Fin.castLE (harity (R.outcome sample.1.1)) position))) <;>
      simp
  · rfl

/-- Failure of injectivity for the actual restricted scope is bounded pointwise by a collision
in the full padded clone tuple. -/
theorem paddedCloneFailure_le_tupleFailure
    [DecidableEq V] (r M : ℕ)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (sample : PaddedCloneOccurrence E R r M) :
    (if PaddedCloneGood E R r M harity sample then (0 : ℝ) else 1) ≤
      if Function.Injective sample.2 then 0 else 1 := by
  by_cases hclones : Function.Injective sample.2
  · have hgood : PaddedCloneGood E R r M harity sample := by
      intro first second heq
      apply Fin.castLE_injective (harity (R.outcome sample.1))
      apply hclones
      exact (Prod.mk.inj heq).2
    simp [hclones, hgood]
  · split <;> norm_num

/-- The globally deleted fraction of the fully uniform padded multiset is at most `r²/M`. -/
theorem paddedCloneFailureProbability_le
    [DecidableEq V] (r M : ℕ) (hM : 0 < M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    (𝔼 sample : PaddedCloneOccurrence E R r M,
      if PaddedCloneGood E R r M harity sample then (0 : ℝ) else 1) ≤
      (r : ℝ) ^ 2 / M := by
  rw [fintype_expect_prod]
  calc
    (𝔼 occurrence : R.Occurrence, 𝔼 clones : Fin r → Fin M,
      if PaddedCloneGood E R r M harity (occurrence, clones)
        then (0 : ℝ) else 1) ≤
        𝔼 _occurrence : R.Occurrence, cloneTupleCollisionProbability r M := by
      apply Finset.expect_le_expect
      intro occurrence _
      rw [cloneTupleCollisionProbability]
      apply Finset.expect_le_expect
      intro clones _
      exact paddedCloneFailure_le_tupleFailure E R r M harity (occurrence, clones)
    _ = cloneTupleCollisionProbability r M := by simp
    _ ≤ (r : ℝ) ^ 2 / M := cloneTupleCollisionProbability_le r M hM

/-- Exercise 7.31(b), literal uniform-multiset form: globally deleting every repeated-scope
occurrence changes every assignment's value by at most `r²/M`. -/
theorem abs_paddedCloneValue_sub_globallyFilteredCloneRawCSP_value_le
    [DecidableEq V] (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D) :
    |paddedCloneValue E R r M harity assignment -
        (((globallyFilteredCloneRawCSP E R r M hrM harity).value assignment : ℚ) : ℝ)| ≤
      (r : ℝ) ^ 2 / M := by
  letI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  classical
  rw [globallyFilteredCloneRawCSP_value_eq_expectation E R r M hrM harity assignment]
  exact (abs_uniformExpectation_subtype_le_failureProbability
    (PaddedCloneGood E R r M harity)
    (exists_paddedCloneGood E R r M hrM harity)
    (paddedClonePayoff E R r M harity assignment)
    (fun sample ↦ E.clonePayoff_mem_Icc assignment _ _)).trans
      (paddedCloneFailureProbability_le E R r M hM harity)

/-- A maximizing assignment for the fully expanded padded clone multiset. -/
noncomputable def paddedCloneOptimalAssignment
    [Finite D] [Nonempty D] [Finite V]
    (r M : ℕ) (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    V × Fin M → D :=
  Classical.choose (Finite.exists_max (paddedCloneValue E R r M harity))

/-- Optimum of the fully expanded padded clone multiset. -/
noncomputable def paddedCloneOptimum
    [Finite D] [Nonempty D] [Finite V]
    (r M : ℕ) (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) : ℝ :=
  paddedCloneValue E R r M harity
    (paddedCloneOptimalAssignment E R r M harity)

theorem paddedCloneValue_le_optimum
    [Finite D] [Nonempty D] [Finite V]
    (r M : ℕ) (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r)
    (assignment : V × Fin M → D) :
    paddedCloneValue E R r M harity assignment ≤
      paddedCloneOptimum E R r M harity :=
  Classical.choose_spec (Finite.exists_max (paddedCloneValue E R r M harity)) assignment

/-- Exercise 7.31(b), optimum form for literal deletion from the complete uniformly refined
multiset. -/
theorem abs_paddedCloneOptimum_sub_globallyFilteredCloneRawCSP_optimum_le
    [Finite D] [Nonempty D] [Finite V] [DecidableEq V]
    (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    |paddedCloneOptimum E R r M harity -
        (((globallyFilteredCloneRawCSP E R r M hrM harity).optimum : ℚ) : ℝ)| ≤
      (r : ℝ) ^ 2 / M := by
  let fullAssignment := paddedCloneOptimalAssignment E R r M harity
  let filtered := globallyFilteredCloneRawCSP E R r M hrM harity
  let filteredAssignment := filtered.optimalAssignment
  have hfullLoss :=
    R.abs_paddedCloneValue_sub_globallyFilteredCloneRawCSP_value_le
      E r M hM hrM harity fullAssignment
  have hfilteredLoss :=
    R.abs_paddedCloneValue_sub_globallyFilteredCloneRawCSP_value_le
      E r M hM hrM harity filteredAssignment
  have hfilteredLe (assignment : V × Fin M → D) :
      (((filtered.value assignment : ℚ) : ℝ)) ≤
        (((filtered.optimum : ℚ) : ℝ)) := by
    exact_mod_cast filtered.value_le_optimum assignment
  have hfullLe (assignment : V × Fin M → D) :
      paddedCloneValue E R r M harity assignment ≤
        paddedCloneOptimum E R r M harity :=
    paddedCloneValue_le_optimum E R r M harity assignment
  apply (abs_le).2
  constructor
  · have hloss := (abs_le.mp hfilteredLoss).1
    have hmax := hfullLe filteredAssignment
    change -((r : ℝ) ^ 2 / M) ≤
      paddedCloneOptimum E R r M harity - (((filtered.optimum : ℚ) : ℝ))
    change -((r : ℝ) ^ 2 / M) ≤
      paddedCloneOptimum E R r M harity - (((filtered.value filteredAssignment : ℚ) : ℝ))
    linarith
  · have hloss := (abs_le.mp hfullLoss).2
    have hmax := hfilteredLe fullAssignment
    change paddedCloneOptimum E R r M harity -
      (((filtered.optimum : ℚ) : ℝ)) ≤ (r : ℝ) ^ 2 / M
    change paddedCloneValue E R r M harity fullAssignment -
      (((filtered.optimum : ℚ) : ℝ)) ≤ (r : ℝ) ^ 2 / M
    linarith

/-- The genuine CSP produced after global collision deletion and removal of all isolated variable
names. -/
noncomputable def globallyFilteredCloneCSP
    [DecidableEq V] (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :=
  (globallyFilteredCloneRawCSP E R r M hrM harity).removeIsolatedVariables

noncomputable instance globallyFilteredCloneParticipatingFinite
    [Finite V] [DecidableEq V] (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    Finite (globallyFilteredCloneRawCSP E R r M hrM harity).ParticipatingVariable :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Exercise 7.31(c): the final isolated-variable deletion preserves the globally filtered
optimum exactly. -/
theorem globallyFilteredCloneCSP_optimum
    [Finite D] [Nonempty D] [Finite V] [DecidableEq V]
    (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ outcome, Ψ.arity (E.predicate outcome) ≤ r) :
    (globallyFilteredCloneCSP E R r M hrM harity).optimum =
      (globallyFilteredCloneRawCSP E R r M hrM harity).optimum :=
  (globallyFilteredCloneRawCSP E R r M hrM harity).optimum_removeIsolatedVariables

end UniformRefinement

end WeightedConstraintExperiment

namespace RegularUniqueGame

variable {q : ℕ} (G : RegularUniqueGame q)

/-- The literal unweighted CSP produced from the operational long-code experiment after an
explicit uniform refinement, global collision deletion, and isolated-variable removal. -/
noncomputable def globallyFilteredLongCodeCSP
    [DecidableEq G.Vertex]
    (tester : SignTester q) (Ψ : Set SignPredicate) (hΨ : Ψ.Finite)
    (huses : tester.UsesPredicates Ψ)
    (R : (G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses).UniformRefinement)
    (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r) :=
  R.globallyFilteredCloneCSP
    (G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses) r M hrM
      (fun sample ↦ harity sample.2.1)

/-- Finite completeness of the literal long-code CSP: a Unique Games optimum at least `1-δ`
gives target optimum at least `β-rδ-r²/M`. -/
theorem beta_sub_edgeError_sub_collision_le_globallyFilteredLongCodeCSP_optimum
    [DecidableEq G.Vertex] [Nonempty (Fin q)]
    (tester : SignTester q) (Ψ : Set SignPredicate) (hΨ : Ψ.Finite)
    (huses : tester.UsesPredicates Ψ)
    (R : (G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses).UniformRefinement)
    (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r)
    (β δ : ℝ)
    (hcomplete : ∀ coordinate : Fin q,
      β ≤ tester.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator coordinate)))
    (hoptimum : 1 - δ ≤
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ))) :
    β - r * δ - (r : ℝ) ^ 2 / M ≤
      ((((G.globallyFilteredLongCodeCSP tester Ψ hΨ huses R r M hrM
        harity).optimum : ℚ) : ℝ)) := by
  let E := G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses
  let arityBound : ∀ outcome,
      (signPredicateSetTemplate Ψ hΨ).arity (E.predicate outcome) ≤ r :=
    fun outcome ↦ by
      simpa [E, longCodeAllowedWeightedExperiment, signPredicateSetTemplate] using
        harity outcome.2.1
  let assignment := WeightedConstraintExperiment.constantCloneAssignment
    (G.longCodeAssignment (G.dictatorLongCode G.optimalLabel)) M
  have hlongCode : β - r * δ ≤
      G.longCodeExperimentValue tester (G.dictatorLongCode G.optimalLabel) :=
    G.longCodeExperimentValue_optimalDictator_ge tester r harity β δ hcomplete hoptimum
  have hpadded : G.longCodeExperimentValue tester
        (G.dictatorLongCode G.optimalLabel) =
      WeightedConstraintExperiment.UniformRefinement.paddedCloneValue
        E R r M arityBound assignment := by
    rw [R.paddedCloneValue_eq_clone_value E r M hM arityBound assignment,
      G.longCodeAllowedWeightedExperiment_clone_value tester Ψ hΨ huses M hM assignment,
      G.clonedLongCodeWeightedExperiment_value_constant tester
        (G.dictatorLongCode G.optimalLabel) M hM]
  have hpaddedLe :
      WeightedConstraintExperiment.UniformRefinement.paddedCloneValue
          E R r M arityBound assignment ≤
        WeightedConstraintExperiment.UniformRefinement.paddedCloneOptimum
          E R r M arityBound :=
    WeightedConstraintExperiment.UniformRefinement.paddedCloneValue_le_optimum
      E R r M arityBound assignment
  have hfilter :=
    R.abs_paddedCloneOptimum_sub_globallyFilteredCloneRawCSP_optimum_le
      E r M hM hrM arityBound
  have hisolated :
      (G.globallyFilteredLongCodeCSP tester Ψ hΨ huses R r M hrM harity).optimum =
        (R.globallyFilteredCloneRawCSP E r M hrM arityBound).optimum := by
    exact R.globallyFilteredCloneCSP_optimum E r M hrM arityBound
  change β - (r : ℝ) * δ - (r : ℝ) ^ 2 / M ≤ _
  rw [hisolated]
  have hfilterLower := (abs_le.mp hfilter).2
  rw [hpadded] at hlongCode
  linarith

/-- Common literal-filter soundness controller: any bounded-table decoding lower bound transfers
through uniform refinement, cloning, global collision deletion, and isolated-variable removal. -/
theorem globallyFilteredLongCodeCSP_optimum_le_of_boundedSoundness
    [DecidableEq G.Vertex] [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {α : ℝ} (error : ℝ → ℝ)
    (tester : SignTester q) (hΨ : Ψ.Finite) (huses : tester.UsesPredicates Ψ)
    (R : (G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses).UniformRefinement)
    (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r)
    (ε τ decodedLower : ℝ)
    (hsound : ∀ table : G.BoundedLongCodeTable,
      α + error ε + τ ≤ G.boundedLongCodeValue tester table →
        decodedLower ≤
          ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)))
    (hoptimum :
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) <
        decodedLower) :
    ((((G.globallyFilteredLongCodeCSP tester Ψ hΨ huses R r M hrM
        harity).optimum : ℚ) : ℝ)) ≤
      α + error ε + τ + (r : ℝ) ^ 2 / M := by
  let E := G.longCodeAllowedWeightedExperiment tester Ψ hΨ huses
  let arityBound : ∀ outcome,
      (signPredicateSetTemplate Ψ hΨ).arity (E.predicate outcome) ≤ r :=
    fun outcome ↦ by
      simpa [E, longCodeAllowedWeightedExperiment, signPredicateSetTemplate] using
        harity outcome.2.1
  let filtered := R.globallyFilteredCloneRawCSP E r M hrM arityBound
  let assignment := filtered.optimalAssignment
  have hisolated :
      (G.globallyFilteredLongCodeCSP tester Ψ hΨ huses R r M hrM harity).optimum =
        filtered.optimum := by
    exact R.globallyFilteredCloneCSP_optimum E r M hrM arityBound
  rw [hisolated]
  apply le_of_not_gt
  intro htarget
  have hvalue :
      α + error ε + τ ≤
        WeightedConstraintExperiment.UniformRefinement.paddedCloneValue
          E R r M arityBound assignment := by
    have hloss :=
      R.abs_paddedCloneValue_sub_globallyFilteredCloneRawCSP_value_le
        E r M hM hrM arityBound assignment
    have hraw :
        ((((filtered.value assignment : ℚ) : ℝ)) =
          (((filtered.optimum : ℚ) : ℝ))) := rfl
    rw [hraw] at hloss
    exact le_of_lt (by linarith [(abs_le.mp hloss).1])
  have hclone :
      WeightedConstraintExperiment.UniformRefinement.paddedCloneValue
          E R r M arityBound assignment =
        ((E.clone M hM).value assignment) :=
    R.paddedCloneValue_eq_clone_value E r M hM arityBound assignment
  have hbounded : α + error ε + τ ≤
      G.boundedLongCodeValue tester
        (G.cloneMeanLongCodeTable M hM assignment) := by
    rw [← G.clonedLongCode_value_eq_boundedLongCodeValue tester M hM assignment,
      ← G.longCodeAllowedWeightedExperiment_clone_value tester Ψ hΨ huses M hM assignment,
      ← hclone]
    exact hvalue
  have hdecoded := hsound (G.cloneMeanLongCodeTable M hM assignment) hbounded
  exact (not_lt_of_ge hdecoded) hoptimum

/-- Finite soundness of the literal long-code CSP.  If the Unique Games optimum is below
`τ ε⁵/18`, then no filtered cloned assignment can exceed
`α + error ε + τ + r²/M`. -/
theorem globallyFilteredLongCodeCSP_optimum_le_alpha_add_error_add_excess_add_collision
    [DecidableEq G.Vertex] [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoNotablesTest Ψ α β error testerFamily)
    (hq : 0 < q)
    (R : (G.longCodeAllowedWeightedExperiment (testerFamily q hq) Ψ
      htester.predicateSet_finite (htester.usesPredicates q hq)).UniformRefinement)
    (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ seed,
      ((testerFamily q hq).check seed).predicate.arity ≤ r)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hoptimum :
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) <
        τ * ε ^ 5 / 18) :
    ((((G.globallyFilteredLongCodeCSP (testerFamily q hq) Ψ
        htester.predicateSet_finite (htester.usesPredicates q hq) R r M hrM
          harity).optimum : ℚ) : ℝ)) ≤
      α + error ε + τ + (r : ℝ) ^ 2 / M := by
  apply G.globallyFilteredLongCodeCSP_optimum_le_of_boundedSoundness
    error (testerFamily q hq) htester.predicateSet_finite
      (htester.usesPredicates q hq) R r M hM hrM harity ε τ
        (τ * ε ^ 5 / 18) ?_ hoptimum
  intro table hvalue
  exact G.excess_mul_epsilon_pow_five_div_eighteen_le_optimum
    htester hq table ε τ hε hvalue

/-- Exercise 7.26 for the literal finite output: ordinary-influence soundness and fixed alphabet
size give the corrected decoding threshold `τε/(8q²)`. -/
theorem globallyFilteredLongCodeCSP_optimum_le_of_noInfluentials
    [DecidableEq G.Vertex] [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {testerFamily : (n : ℕ) → 0 < n → SignTester n}
    (htester : IsDictatorVsNoInfluentialsTest Ψ α β error testerFamily)
    (hq : 0 < q)
    (R : (G.longCodeAllowedWeightedExperiment (testerFamily q hq) Ψ
      htester.predicateSet_finite (htester.usesPredicates q hq)).UniformRefinement)
    (r M : ℕ) (hM : 0 < M) (hrM : r ≤ M)
    (harity : ∀ seed,
      ((testerFamily q hq).check seed).predicate.arity ≤ r)
    (ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hoptimum :
      ((((G.toFiniteUniqueGame).toCSPInstance.optimum : ℚ) : ℝ)) <
        τ * ε / (8 * (q : ℝ) ^ 2)) :
    ((((G.globallyFilteredLongCodeCSP (testerFamily q hq) Ψ
        htester.predicateSet_finite (htester.usesPredicates q hq) R r M hrM
          harity).optimum : ℚ) : ℝ)) ≤
      α + error ε + τ + (r : ℝ) ^ 2 / M := by
  apply G.globallyFilteredLongCodeCSP_optimum_le_of_boundedSoundness
    error (testerFamily q hq) htester.predicateSet_finite
      (htester.usesPredicates q hq) R r M hM hrM harity ε τ
        (τ * ε / (8 * (q : ℝ) ^ 2)) ?_ hoptimum
  intro table hvalue
  exact G.excess_mul_epsilon_div_eight_mul_q_sq_le_optimum_of_noInfluentials
    htester hq table ε τ hε hvalue

end RegularUniqueGame

/-! ## Conditional complexity transfer -/

/-- The representation data shared by stable- and ordinary-influence long-code reductions:
the predicate family is finite and the fixed tester uses only that family. -/
structure LongCodeTestBoundary {q : ℕ}
    (Ψ : Set SignPredicate) (tester : SignTester q) where
  /-- The allowed predicate family is finite. -/
  predicateSet_finite : Ψ.Finite
  /-- Every tester check uses an allowed predicate. -/
  usesPredicates : tester.UsesPredicates Ψ

/-- Predicate-family boundary extracted from a no-notables tester. -/
theorem IsDictatorVsNoNotablesTest.longCodeTestBoundary
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoNotablesTest Ψ α β error T)
    (n : ℕ) (hn : 0 < n) : LongCodeTestBoundary Ψ (T n hn) where
  predicateSet_finite := hTest.predicateSet_finite
  usesPredicates := hTest.usesPredicates n hn

/-- Predicate-family boundary extracted from a no-influentials tester. -/
theorem IsDictatorVsNoInfluentialsTest.longCodeTestBoundary
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoInfluentialsTest Ψ α β error T)
    (n : ℕ) (hn : 0 < n) : LongCodeTestBoundary Ψ (T n hn) where
  predicateSet_finite := hTest.predicateSet_finite
  usesPredicates := hTest.usesPredicates n hn

/-- A finite encoded family of regular Unique Games instances. -/
structure EncodedRegularUniqueGamesFamily (q : ℕ) where
  /-- Semantic instance descriptions. -/
  Instance : Type u
  /-- Canonical binary encoding of semantic instances. -/
  encoding : BinaryEncoding Instance
  /-- Decoded regular Unique Games instance. -/
  game : Instance → RegularUniqueGame q
  /-- Decidable equality required only by the finite collision filter. -/
  vertexDecidableEq : ∀ semanticInstance,
    DecidableEq (game semanticInstance).Vertex

namespace EncodedRegularUniqueGamesFamily

variable {q : ℕ} (family : EncodedRegularUniqueGamesFamily q)

/-- Representation of the regular Unique Games family as an encoded maximization problem. -/
structure OptimizationEncoding [Nonempty (Fin q)] where
  /-- Encoded maximization problem. -/
  problem : EncodedMaximizationProblem
  /-- Every valid encoded input is a canonical family encoding. -/
  every_instance : ∀ bits ∈ problem.instances,
    ∃ semanticInstance, bits = family.encoding.encode semanticInstance
  /-- Every canonical family encoding is valid. -/
  instance_mem : ∀ semanticInstance,
    family.encoding.encode semanticInstance ∈ problem.instances
  /-- Encoded and finite-semantic optima agree exactly. -/
  instance_optimum : ∀ semanticInstance,
    problem.optimum (family.encoding.encode semanticInstance) =
      ((family.game semanticInstance).toFiniteUniqueGame).toCSPInstance.optimum

/-- Rational optimum of the literal finite long-code output for one encoded regular instance. -/
noncomputable def filteredLongCodeOptimum
    {Ψ : Set SignPredicate} {tester : SignTester q}
    (boundary : LongCodeTestBoundary Ψ tester)
    (semanticInstance : family.Instance)
    (R : ((family.game semanticInstance).longCodeAllowedWeightedExperiment
      tester Ψ boundary.predicateSet_finite boundary.usesPredicates).UniformRefinement)
    (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r) : ℚ := by
  letI := family.vertexDecidableEq semanticInstance
  exact ((family.game semanticInstance).globallyFilteredLongCodeCSP
    tester Ψ boundary.predicateSet_finite boundary.usesPredicates
      R r M hrM harity).optimum

/-- The hidden typeclass implementation of `filteredLongCodeOptimum` is exactly the displayed
finite output-CSP optimum. -/
theorem filteredLongCodeOptimum_eq
    {Ψ : Set SignPredicate} {tester : SignTester q}
    (boundary : LongCodeTestBoundary Ψ tester)
    (semanticInstance : family.Instance)
    (R : ((family.game semanticInstance).longCodeAllowedWeightedExperiment
      tester Ψ boundary.predicateSet_finite boundary.usesPredicates).UniformRefinement)
    (r M : ℕ) (hrM : r ≤ M)
    (harity : ∀ seed, (tester.check seed).predicate.arity ≤ r) :
    family.filteredLongCodeOptimum boundary semanticInstance R r M hrM harity =
      ((@RegularUniqueGame.globallyFilteredLongCodeCSP q (family.game semanticInstance)
        (family.vertexDecidableEq semanticInstance) tester Ψ boundary.predicateSet_finite
          boundary.usesPredicates R r M hrM harity).optimum) := by
  rfl

/-- Finite data for the literal
`UniformRefinement → clone → global filter → remove isolated variables` transform. -/
structure LongCodeFiniteTransform
    {Ψ : Set SignPredicate} {tester : SignTester q}
    (boundary : LongCodeTestBoundary Ψ tester) where
  /-- Common tester arity bound. -/
  r : ℕ
  /-- Number of clones per long-code variable. -/
  M : ℕ
  /-- Clone count is positive. -/
  M_pos : 0 < M
  /-- Enough clone names exist to retain an injective scope. -/
  arity_le_clones : r ≤ M
  /-- Every tester check obeys the common arity bound. -/
  arityBound : ∀ seed, (tester.check seed).predicate.arity ≤ r
  /-- Denominator-cleared occurrence type for every semantic instance. -/
  RefinementOccurrence : family.Instance → Type z
  /-- Every refined occurrence type is finite. -/
  [refinementFintype : ∀ semanticInstance,
    Fintype (RefinementOccurrence semanticInstance)]
  /-- Every refined occurrence type is nonempty. -/
  [refinementNonempty : ∀ semanticInstance,
    Nonempty (RefinementOccurrence semanticInstance)]
  /-- Refined occurrence mapped to its operational weighted outcome. -/
  refinementOutcome : ∀ semanticInstance,
    RefinementOccurrence semanticInstance →
      ((family.game semanticInstance).longCodeAllowedWeightedExperiment
        tester Ψ boundary.predicateSet_finite boundary.usesPredicates).Outcome
  /-- Uniform refined occurrences push forward to the operational law. -/
  refinementLaw_eq : ∀ semanticInstance,
    (uniformPMF (RefinementOccurrence semanticInstance)).map
        (refinementOutcome semanticInstance) =
      ((family.game semanticInstance).longCodeAllowedWeightedExperiment
        tester Ψ boundary.predicateSet_finite boundary.usesPredicates).law

attribute [instance] LongCodeFiniteTransform.refinementFintype
  LongCodeFiniteTransform.refinementNonempty

/-- Explicit uniform refinement assembled from the finite transform's denominator-clearing
data. -/
noncomputable def LongCodeFiniteTransform.uniformRefinement
    {Ψ : Set SignPredicate} {tester : SignTester q}
    {boundary : LongCodeTestBoundary Ψ tester}
    (transform : family.LongCodeFiniteTransform boundary)
    (semanticInstance : family.Instance) :
    ((family.game semanticInstance).longCodeAllowedWeightedExperiment
      tester Ψ boundary.predicateSet_finite boundary.usesPredicates).UniformRefinement where
  Occurrence := transform.RefinementOccurrence semanticInstance
  outcome := transform.refinementOutcome semanticInstance
  law_eq := transform.refinementLaw_eq semanticInstance

/-- Binary codec for the literal finite output CSP.  It contains representation laws but no
promise-reduction correctness field. -/
structure LongCodeOutputCodec
    {Ψ : Set SignPredicate} {tester : SignTester q}
    {boundary : LongCodeTestBoundary Ψ tester}
    (transform : family.LongCodeFiniteTransform boundary) where
  /-- Encoded target Max-CSP problem. -/
  target : EncodedMaximizationProblem
  /-- Binary codec for the literal finite output CSP. -/
  encodeOutput : family.Instance → List Bool
  /-- Encoded literal outputs are valid target instances. -/
  output_mem : ∀ semanticInstance,
    encodeOutput semanticInstance ∈ target.instances
  /-- The target codec preserves the literal finite output optimum. -/
  output_optimum : ∀ semanticInstance,
    target.optimum (encodeOutput semanticInstance) =
      family.filteredLongCodeOptimum boundary semanticInstance
        (LongCodeFiniteTransform.uniformRefinement family transform semanticInstance)
        transform.r transform.M transform.arity_le_clones transform.arityBound

/-- The only machine-level witness required for the long-code transform: a polynomial-time map
whose output is the encoded literal finite construction. -/
structure LongCodeTransformMachine
    {Ψ : Set SignPredicate} {tester : SignTester q}
    {boundary : LongCodeTestBoundary Ψ tester}
    {transform : family.LongCodeFiniteTransform boundary}
    (codec : family.LongCodeOutputCodec transform) where
  /-- Polynomial-time binary transform. -/
  output : PolytimeMap
  /-- Exact implementation of the pure finite codec on canonical inputs. -/
  output_eq : ∀ semanticInstance,
    output (family.encoding.encode semanticInstance) =
      codec.encodeOutput semanticInstance

/-- Explicit UGC-style gap hypothesis at the encoded regular-family boundary.  Only this
external hypothesis supplies a source-to-Unique-Games reduction. -/
structure GapHypothesis [Nonempty (Fin q)]
    (source : BinaryPromiseProblem) (encoding : family.OptimizationEncoding) where
  /-- Unique Games soundness threshold. -/
  soundness : ℝ
  /-- Unique Games completeness threshold. -/
  completeness : ℝ
  /-- Nontrivial Unique Games gap. -/
  gap : soundness < completeness
  /-- Explicit conditional source-to-Unique-Games Karp witness. -/
  reduction : PromiseKarpReducible source
    (encoding.problem.gapPromiseReal soundness completeness gap)

/-- Common finite and machine-conditional long-code reduction.  The only analytic input is a
bounded-table decoder lower bound; promise correctness is not injected into the machine witness. -/
theorem longCodeFiniteTransform_reducesGap_of_boundedSoundness
    [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {tester : SignTester q}
    (boundary : LongCodeTestBoundary Ψ tester)
    {α β : ℝ} (error : ℝ → ℝ)
    (hcomplete : ∀ coordinate : Fin q,
      β ≤ tester.acceptanceProbability
        (BoundedCubeFunction.ofBoolean (dictator coordinate)))
    (encoding : family.OptimizationEncoding)
    (transform : family.LongCodeFiniteTransform boundary)
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (ugSoundness ugCompleteness targetSoundness targetCompleteness : ℝ)
    (hugGap : ugSoundness < ugCompleteness)
    (htargetGap : targetSoundness < targetCompleteness)
    (δUG ε τ decodedLower : ℝ)
    (hugCompleteness : 1 - δUG ≤ ugCompleteness)
    (hugSoundness : ugSoundness < decodedLower)
    (htargetCompleteness :
      targetCompleteness ≤ β - transform.r * δUG -
        (transform.r : ℝ) ^ 2 / transform.M)
    (htargetSoundness :
      α + error ε + τ + (transform.r : ℝ) ^ 2 / transform.M ≤
        targetSoundness)
    (hboundedSoundness : ∀ semanticInstance
      (table : (family.game semanticInstance).BoundedLongCodeTable),
      α + error ε + τ ≤
          (family.game semanticInstance).boundedLongCodeValue tester table →
        decodedLower ≤
          (((((family.game semanticInstance).toFiniteUniqueGame).toCSPInstance.optimum : ℚ) :
            ℝ))) :
    PromiseKarpReducible
      (encoding.problem.gapPromiseReal ugSoundness ugCompleteness hugGap)
      (codec.target.gapPromiseReal targetSoundness targetCompleteness
        htargetGap) := by
  refine ⟨machine.output, ?_, ?_⟩
  · rintro input ⟨hinput, hoptimum⟩
    obtain ⟨semanticInstance, rfl⟩ := encoding.every_instance input hinput
    letI := family.vertexDecidableEq semanticInstance
    rw [machine.output_eq]
    refine ⟨codec.output_mem semanticInstance, ?_⟩
    rw [codec.output_optimum,
      family.filteredLongCodeOptimum_eq boundary semanticInstance
        (LongCodeFiniteTransform.uniformRefinement family transform semanticInstance)
          transform.r transform.M
          transform.arity_le_clones transform.arityBound]
    apply htargetCompleteness.trans
    apply
      RegularUniqueGame.beta_sub_edgeError_sub_collision_le_globallyFilteredLongCodeCSP_optimum
        (family.game semanticInstance)
        tester Ψ boundary.predicateSet_finite boundary.usesPredicates
          (LongCodeFiniteTransform.uniformRefinement family transform semanticInstance)
            transform.r transform.M transform.M_pos
            transform.arity_le_clones transform.arityBound β δUG
              hcomplete
    calc
      1 - δUG ≤ ugCompleteness := hugCompleteness
      _ ≤ (encoding.problem.optimum (family.encoding.encode semanticInstance) : ℝ) := hoptimum
      _ = (((family.game semanticInstance).toFiniteUniqueGame.toCSPInstance.optimum : ℚ) :
          ℝ) := by
        rw [encoding.instance_optimum]
  · rintro input ⟨hinput, hoptimum⟩
    obtain ⟨semanticInstance, rfl⟩ := encoding.every_instance input hinput
    letI := family.vertexDecidableEq semanticInstance
    rw [machine.output_eq]
    refine ⟨codec.output_mem semanticInstance, ?_⟩
    rw [codec.output_optimum,
      family.filteredLongCodeOptimum_eq boundary semanticInstance
        (LongCodeFiniteTransform.uniformRefinement family transform semanticInstance)
          transform.r transform.M
          transform.arity_le_clones transform.arityBound]
    refine (RegularUniqueGame.globallyFilteredLongCodeCSP_optimum_le_of_boundedSoundness
      (family.game semanticInstance)
        error tester boundary.predicateSet_finite boundary.usesPredicates
        (LongCodeFiniteTransform.uniformRefinement family transform semanticInstance)
        transform.r transform.M transform.M_pos transform.arity_le_clones
        transform.arityBound ε τ decodedLower (hboundedSoundness semanticInstance) ?_).trans
          htargetSoundness
    calc
      (((family.game semanticInstance).toFiniteUniqueGame.toCSPInstance.optimum : ℚ) : ℝ) =
          (encoding.problem.optimum (family.encoding.encode semanticInstance) : ℝ) := by
        rw [encoding.instance_optimum]
      _ ≤ ugSoundness := hoptimum
      _ < decodedLower := hugSoundness

/-- Theorem 7.40's stable-influence specialization of the finite long-code reduction. -/
theorem longCodeFiniteTransform_reducesGap
    [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoNotablesTest Ψ α β error T)
    (hq : 0 < q) (encoding : family.OptimizationEncoding)
    (transform : family.LongCodeFiniteTransform
      (hTest.longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (ugSoundness ugCompleteness targetSoundness targetCompleteness : ℝ)
    (hugGap : ugSoundness < ugCompleteness)
    (htargetGap : targetSoundness < targetCompleteness)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hugCompleteness : 1 - δUG ≤ ugCompleteness)
    (hugSoundness : ugSoundness < τ * ε ^ 5 / 18)
    (htargetCompleteness :
      targetCompleteness ≤ β - transform.r * δUG -
        (transform.r : ℝ) ^ 2 / transform.M)
    (htargetSoundness :
      α + error ε + τ + (transform.r : ℝ) ^ 2 / transform.M ≤
        targetSoundness) :
    PromiseKarpReducible
      (encoding.problem.gapPromiseReal ugSoundness ugCompleteness hugGap)
      (codec.target.gapPromiseReal targetSoundness targetCompleteness
        htargetGap) := by
  apply family.longCodeFiniteTransform_reducesGap_of_boundedSoundness
    (hTest.longCodeTestBoundary q hq) error (hTest.dictator_complete q hq)
      encoding transform codec machine ugSoundness ugCompleteness targetSoundness
        targetCompleteness hugGap htargetGap δUG ε τ (τ * ε ^ 5 / 18)
          hugCompleteness hugSoundness htargetCompleteness htargetSoundness
  intro semanticInstance table hvalue
  exact (family.game semanticInstance).excess_mul_epsilon_pow_five_div_eighteen_le_optimum
    hTest hq table ε τ hε hvalue

/-- Exercise 7.26's independent ordinary-influence specialization of Theorem 7.40. -/
theorem longCodeFiniteTransform_reducesGap_of_noInfluentials
    [Nonempty (Fin q)]
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoInfluentialsTest Ψ α β error T)
    (hq : 0 < q) (encoding : family.OptimizationEncoding)
    (transform : family.LongCodeFiniteTransform
      (hTest.longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (ugSoundness ugCompleteness targetSoundness targetCompleteness : ℝ)
    (hugGap : ugSoundness < ugCompleteness)
    (htargetGap : targetSoundness < targetCompleteness)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hugCompleteness : 1 - δUG ≤ ugCompleteness)
    (hugSoundness : ugSoundness < τ * ε / (8 * (q : ℝ) ^ 2))
    (htargetCompleteness :
      targetCompleteness ≤ β - transform.r * δUG -
        (transform.r : ℝ) ^ 2 / transform.M)
    (htargetSoundness :
      α + error ε + τ + (transform.r : ℝ) ^ 2 / transform.M ≤
        targetSoundness) :
    PromiseKarpReducible
      (encoding.problem.gapPromiseReal ugSoundness ugCompleteness hugGap)
      (codec.target.gapPromiseReal targetSoundness targetCompleteness
        htargetGap) := by
  apply family.longCodeFiniteTransform_reducesGap_of_boundedSoundness
    (hTest.longCodeTestBoundary q hq) error (hTest.dictator_complete q hq)
      encoding transform codec machine ugSoundness ugCompleteness targetSoundness
        targetCompleteness hugGap htargetGap δUG ε τ
          (τ * ε / (8 * (q : ℝ) ^ 2)) hugCompleteness hugSoundness
            htargetCompleteness htargetSoundness
  intro semanticInstance table hvalue
  exact
    RegularUniqueGame.excess_mul_epsilon_div_eight_mul_q_sq_le_optimum_of_noInfluentials
      (family.game semanticInstance) hTest hq table ε τ hε hvalue

/-- Honest conditional form of Theorem 7.40: compose an explicit UGC-style source witness with
the proved finite long-code reduction. -/
theorem conditional_uniqueGames_hardness
    [Nonempty (Fin q)]
    {source : BinaryPromiseProblem}
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoNotablesTest Ψ α β error T)
    (hq : 0 < q) (encoding : family.OptimizationEncoding)
    (UG : family.GapHypothesis source encoding)
    (transform : family.LongCodeFiniteTransform
      (hTest.longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (targetSoundness targetCompleteness : ℝ)
    (htargetGap : targetSoundness < targetCompleteness)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hugCompleteness : 1 - δUG ≤ UG.completeness)
    (hugSoundness : UG.soundness < τ * ε ^ 5 / 18)
    (htargetCompleteness :
      targetCompleteness ≤ β - transform.r * δUG -
        (transform.r : ℝ) ^ 2 / transform.M)
    (htargetSoundness :
      α + error ε + τ + (transform.r : ℝ) ^ 2 / transform.M ≤
        targetSoundness) :
    PromiseKarpReducible source
      (codec.target.gapPromiseReal targetSoundness targetCompleteness
        htargetGap) :=
  UG.reduction.trans (family.longCodeFiniteTransform_reducesGap hTest hq encoding
    transform codec machine UG.soundness UG.completeness targetSoundness targetCompleteness
      UG.gap htargetGap δUG ε τ hε hugCompleteness hugSoundness
        htargetCompleteness htargetSoundness)

/-- Exercise 7.26's honest conditional hardness composition for a tester whose soundness premise
uses ordinary influences. -/
theorem conditional_uniqueGames_hardness_of_noInfluentials
    [Nonempty (Fin q)]
    {source : BinaryPromiseProblem}
    {Ψ : Set SignPredicate} {α β : ℝ} {error : ℝ → ℝ}
    {T : (n : ℕ) → 0 < n → SignTester n}
    (hTest : IsDictatorVsNoInfluentialsTest Ψ α β error T)
    (hq : 0 < q) (encoding : family.OptimizationEncoding)
    (UG : family.GapHypothesis source encoding)
    (transform : family.LongCodeFiniteTransform
      (hTest.longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (targetSoundness targetCompleteness : ℝ)
    (htargetGap : targetSoundness < targetCompleteness)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hugCompleteness : 1 - δUG ≤ UG.completeness)
    (hugSoundness : UG.soundness < τ * ε / (8 * (q : ℝ) ^ 2))
    (htargetCompleteness :
      targetCompleteness ≤ β - transform.r * δUG -
        (transform.r : ℝ) ^ 2 / transform.M)
    (htargetSoundness :
      α + error ε + τ + (transform.r : ℝ) ^ 2 / transform.M ≤
        targetSoundness) :
    PromiseKarpReducible source
      (codec.target.gapPromiseReal targetSoundness targetCompleteness
        htargetGap) :=
  UG.reduction.trans
    (family.longCodeFiniteTransform_reducesGap_of_noInfluentials hTest hq encoding
      transform codec machine UG.soundness UG.completeness targetSoundness
        targetCompleteness UG.gap htargetGap δUG ε τ hε hugCompleteness
          hugSoundness htargetCompleteness htargetSoundness)

end EncodedRegularUniqueGamesFamily

/-- Corollary 7.43, conditional on the explicit regular-UG gap, uniform refinement, codecs, and
polynomial-time implementation witnesses. -/
theorem maxE3Sat_conditional_uniqueGames_hardness
    {q : ℕ} [Nonempty (Fin q)] {source : BinaryPromiseProblem}
    (family : EncodedRegularUniqueGamesFamily q)
    (encoding : family.OptimizationEncoding)
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8 : ℝ))
    (hq : 0 < q)
    (UG : family.GapHypothesis source encoding)
    (transform : family.LongCodeFiniteTransform
      ((hastadThreeSat_dictatorVsNoNotables (δ / 2)
        ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 7 / 8 + δ < 1 - δ)
    (hugCompleteness : 1 - δUG ≤ UG.completeness)
    (hugSoundness : UG.soundness < τ * ε ^ 5 / 18)
    (hcompleteness : 1 - δ ≤ 1 - transform.r * δUG -
      (transform.r : ℝ) ^ 2 / transform.M)
    (hsoundness : 7 / 8 + δ / 2 +
        oxrE3SatReplacementError
          (hastadThreeSatOXRError (hastadThreeSatDegree (δ / 2)
            ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)) ε +
        τ + (transform.r : ℝ) ^ 2 / transform.M ≤ 7 / 8 + δ) :
    PromiseKarpReducible source
      (codec.target.gapPromiseReal (7 / 8 + δ) (1 - δ) hgap) :=
  family.conditional_uniqueGames_hardness
    (hastadThreeSat_dictatorVsNoNotables (δ / 2)
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    hq encoding UG transform codec machine (7 / 8 + δ) (1 - δ) hgap
      δUG ε τ hε hugCompleteness hugSoundness hcompleteness hsoundness

/-- Corollary 7.44, conditional on the explicit regular-UG gap, uniform refinement, codecs, and
polynomial-time implementation witnesses. -/
theorem maxE3Lin_conditional_uniqueGames_hardness
    {q : ℕ} [Nonempty (Fin q)] {source : BinaryPromiseProblem}
    (family : EncodedRegularUniqueGamesFamily q)
    (encoding : family.OptimizationEncoding)
    (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ))
    (hq : 0 < q)
    (UG : family.GapHypothesis source encoding)
    (transform : family.LongCodeFiniteTransform
      ((hastad_dictatorVsNoNotables (δ / 2)
        ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).longCodeTestBoundary q hq))
    (codec : family.LongCodeOutputCodec transform)
    (machine : family.LongCodeTransformMachine codec)
    (δUG ε τ : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hgap : 1 / 2 + δ < 1 - δ)
    (hugCompleteness : 1 - δUG ≤ UG.completeness)
    (hugSoundness : UG.soundness < τ * ε ^ 5 / 18)
    (hcompleteness : 1 - δ ≤ 1 - δ / 2 - transform.r * δUG -
      (transform.r : ℝ) ^ 2 / transform.M)
    (hsoundness : 1 / 2 + hastadSoundnessError δ ε + τ +
        (transform.r : ℝ) ^ 2 / transform.M ≤ 1 / 2 + δ) :
    PromiseKarpReducible source
      (codec.target.gapPromiseReal (1 / 2 + δ) (1 - δ) hgap) := by
  apply family.conditional_uniqueGames_hardness
    (hastad_dictatorVsNoNotables (δ / 2)
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩)
    hq encoding UG transform codec machine (1 / 2 + δ) (1 - δ) hgap
      δUG ε τ hε hugCompleteness hugSoundness hcompleteness
  simpa [show (2 : ℝ) * (δ / 2) = δ by ring] using hsoundness

end FABL
