/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
module

public import FABL.Chapter07.CSP
public import FABL.Chapter07.PCPP
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Mathlib.Computability.Language

/-!
# Complexity boundary for Chapter 7

This infrastructure module connects Chapter 7 to CSLib 4.32.0 only at the binary-string
boundary. It supplies polynomial-time maps, Karp reductions, promise reductions, and the
threshold formulation used by approximation gaps. It contains no unconditional NP-hardness,
PCP, Håstad, or Unique Games assertion.

Mathlib's computable many-one reducibility is deliberately not used here: Karp reducibility
requires the explicit polynomial-time single-tape machine witness provided by CSLib.
-/

@[expose] public section

open Function Relation Set

namespace FABL

open Cslib.Turing

/-- A total binary-string map accompanied by a CSLib single-tape polynomial-time computation. -/
structure PolytimeMap where
  /-- Extensional function computed by the machine. -/
  toFun : List Bool → List Bool
  /-- CSLib computation and polynomial runtime certificate. -/
  computation : SingleTapeTM.PolyTimeComputable toFun

instance : CoeFun PolytimeMap fun _ ↦ List Bool → List Bool := ⟨PolytimeMap.toFun⟩

namespace PolytimeMap

/-- Polynomials over `ℕ` are monotone on `ℕ`, since all coefficients are nonnegative. -/
theorem polynomial_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  change p.eval a ≤ p.eval b
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  simp only [Polynomial.sum_def]
  exact Finset.sum_le_sum fun n _ ↦
    Nat.mul_le_mul_left (p.coeff n) (Nat.pow_le_pow_left hab n)

/-- Replace a CSLib time bound by its polynomial majorant. This exposes the monotone bound
needed by CSLib's composition constructor without changing the computed function or machine. -/
noncomputable def monotoneBounded {f : List Bool → List Bool}
    (h : SingleTapeTM.PolyTimeComputable f) : SingleTapeTM.PolyTimeComputable f where
  toTimeComputable := {
    tm := h.tm
    timeBound := h.poly.eval
    outputsFunInTime := fun input ↦
      RelatesWithinSteps.of_le (h.outputsFunInTime input) (h.bounds input.length) }
  poly := h.poly
  bounds _ := le_rfl

/-- The polynomial-majorant time bound is monotone on input lengths. -/
theorem monotone_monotoneBounded {f : List Bool → List Bool}
    (h : SingleTapeTM.PolyTimeComputable f) :
    Monotone (monotoneBounded h).timeBound :=
  polynomial_eval_monotone h.poly

/-- The identity binary-string map. -/
noncomputable def id : PolytimeMap where
  toFun := _root_.id
  computation := SingleTapeTM.PolyTimeComputable.id

/-- Composition of polynomial-time binary-string maps, using CSLib's machine composition after
replacing the second runtime bound by its monotone polynomial majorant. -/
noncomputable def comp (g f : PolytimeMap) : PolytimeMap where
  toFun := g.toFun ∘ f.toFun
  computation := SingleTapeTM.PolyTimeComputable.comp f.computation
    (monotoneBounded g.computation) (monotone_monotoneBounded g.computation)

@[simp] theorem id_apply (input : List Bool) : id input = input := rfl

@[simp] theorem comp_apply (g f : PolytimeMap) (input : List Bool) :
    g.comp f input = g (f input) := rfl

end PolytimeMap

/-! ## Circuit encodings and output-sensitive PCPP reductions -/

/-- An injective binary encoding with a partial decoder. Failure to decode is represented by
`none`; successful decoding is canonical. -/
structure BinaryEncoding (A : Type*) where
  /-- Encode a semantic object as a binary string. -/
  encode : A → List Bool
  /-- Decode a binary string, returning `none` on malformed input. -/
  decode : List Bool → Option A
  /-- Encoding followed by decoding recovers the object. -/
  decode_encode : ∀ object, decode (encode object) = some object
  /-- Every successfully decoded string is the canonical encoding of its result. -/
  encode_decode : ∀ {bits object}, decode bits = some object → encode object = bits

namespace BinaryEncoding

/-- Every binary encoding is injective. -/
theorem encode_injective {A : Type*} (encoding : BinaryEncoding A) :
    Injective encoding.encode := by
  intro first second h
  have := congrArg encoding.decode h
  rw [encoding.decode_encode, encoding.decode_encode] at this
  exact Option.some.inj this

/-- Language of well-formed strings for an encoding. -/
def language {A : Type*} (encoding : BinaryEncoding A) : Language Bool :=
  {bits | (encoding.decode bits).isSome}

@[simp] theorem encode_mem_language {A : Type*} (encoding : BinaryEncoding A) (object : A) :
    encoding.encode object ∈ encoding.language := by
  change (encoding.decode (encoding.encode object)).isSome = true
  rw [encoding.decode_encode]
  rfl

end BinaryEncoding

/-- A Boolean circuit with the nonzero input length required by Definition 7.17. -/
structure PackedBooleanCircuit where
  /-- Number of input bits. -/
  inputLength : ℕ
  /-- PCPP proximity is normalized by this positive input length. -/
  inputLength_ne_zero : inputLength ≠ 0
  /-- Canonical ordered-DAG circuit from `PCPP.lean`. -/
  circuit : BooleanCircuit inputLength

instance (C : PackedBooleanCircuit) : NeZero C.inputLength :=
  ⟨C.inputLength_ne_zero⟩

namespace PackedBooleanCircuit

/-- Representation size of a packed circuit: declared input coordinates plus ordered-DAG gates. -/
def size (C : PackedBooleanCircuit) : ℕ :=
  C.inputLength + C.circuit.size

end PackedBooleanCircuit

/-- An honest circuit encoding additionally records that the representation size is bounded by the
encoded input length. This is the size-faithfulness needed to pass from output-sensitive time to
ordinary input-length polynomial time. -/
structure BooleanCircuitEncoding extends BinaryEncoding PackedBooleanCircuit where
  /-- A serialized circuit contains at least one bit per unit of represented input and gate data. -/
  size_le_encode_length : ∀ C, C.size ≤ (encode C).length

/-- A PCPP description in the image of one fixed semantic reduction, packaged together with its
source circuit. The equality field prevents the output codec from pretending to serialize an
arbitrary real-valued PCPP description. -/
structure PackedPCPPDescription (semantic : SemanticPCPPReduction) where
  /-- Source circuit. -/
  source : PackedBooleanCircuit
  /-- Semantic PCPP description for the source circuit. -/
  description : PCPPDescription source.inputLength source.circuit.acceptedProperty
  /-- The description is exactly the output selected by the semantic reduction. -/
  description_eq : description = semantic source.circuit

/-- Package the output of an existing semantic PCPP reduction. -/
def packPCPPDescription (semantic : SemanticPCPPReduction) (C : PackedBooleanCircuit) :
    PackedPCPPDescription semantic where
  source := C
  description := semantic C.circuit
  description_eq := rfl

/-- A two-parameter time bound certified polynomial in the sum of its parameters. Over natural
parameters this is the standard `poly(first, second)` bound while retaining the two arguments in
the machine statement. -/
structure PolynomialTimeBound₂ where
  /-- Concrete bound as a function of two size parameters. -/
  timeBound : ℕ → ℕ → ℕ
  /-- Polynomial majorant. -/
  polynomial : Polynomial ℕ
  /-- The two-parameter bound is polynomial. -/
  le_polynomial : ∀ first second,
    timeBound first second ≤ polynomial.eval (first + second)

/-- Definition 7.17's machine boundary. The machine runs on total binary strings, with malformed
encodings handled by the explicit `none` decoder branch. On a valid circuit its CSLib runtime is
bounded in the two independent parameters `size C` and the generated proof length. -/
structure OutputSensitivePCPPReduction (circuitEncoding : BooleanCircuitEncoding) where
  /-- Pure PCPP construction. -/
  semantic : SemanticPCPPReduction
  /-- Binary encoding of semantic outputs. -/
  descriptionEncoding : BinaryEncoding (PackedPCPPDescription semantic)
  /-- Total encoded output function; behavior on malformed encodings remains explicit below. -/
  output : List Bool → List Bool
  /-- The machine's output agrees with the semantic PCPP construction on canonical inputs. -/
  output_encode : ∀ C,
    output (circuitEncoding.encode C) =
      descriptionEncoding.encode (packPCPPDescription semantic C)
  /-- Underlying CSLib single-tape machine. -/
  machine : SingleTapeTM Bool
  /-- Runtime as a polynomially bounded function of circuit size and proof length. -/
  runtime : PolynomialTimeBound₂
  /-- Actual CSLib bounded execution. Malformed strings use `(input.length, 0)`; valid strings use
  `(circuit size, generated proof length)`. -/
  outputsWithinTime : ∀ input,
    machine.OutputsWithinTime input (output input)
      (match circuitEncoding.decode input with
      | some C => runtime.timeBound C.size (semantic C.circuit).proofLength
      | none => runtime.timeBound input.length 0)

/-- The additional condition under which an output-sensitive PCPP construction is ordinary
input-length polynomial time. -/
structure ProofLengthPolynomiallyBounded {circuitEncoding : BooleanCircuitEncoding}
    (reduction : OutputSensitivePCPPReduction circuitEncoding) where
  /-- Polynomial proof-length majorant in circuit representation size. -/
  polynomial : Polynomial ℕ
  /-- Generated proof lengths obey the majorant. -/
  proofLength_le : ∀ C : PackedBooleanCircuit,
    (reduction.semantic C.circuit).proofLength ≤ polynomial.eval C.size

namespace OutputSensitivePCPPReduction

/-- An output-sensitive PCPP reduction becomes CSLib polynomial-time computable when its proof
length is polynomially bounded by circuit size. -/
noncomputable def toPolyTimeComputable {circuitEncoding : BooleanCircuitEncoding}
    (reduction : OutputSensitivePCPPReduction circuitEncoding)
    (hproof : ProofLengthPolynomiallyBounded reduction) :
    SingleTapeTM.PolyTimeComputable reduction.output where
  toTimeComputable := {
    tm := reduction.machine
    timeBound := fun inputLength ↦
      reduction.runtime.polynomial.eval (inputLength + hproof.polynomial.eval inputLength)
    outputsFunInTime := fun input ↦ by
      refine RelatesWithinSteps.of_le (reduction.outputsWithinTime input) ?_
      cases hdecode : circuitEncoding.decode input with
      | none =>
          exact (reduction.runtime.le_polynomial input.length 0).trans
            (PolytimeMap.polynomial_eval_monotone reduction.runtime.polynomial
              (Nat.add_le_add_left (Nat.zero_le _) input.length))
      | some C =>
          have hencode : circuitEncoding.encode C = input :=
            circuitEncoding.encode_decode hdecode
          have hsize : C.size ≤ input.length := by
            rw [← hencode]
            exact circuitEncoding.size_le_encode_length C
          have hproofLength : (reduction.semantic C.circuit).proofLength ≤
              hproof.polynomial.eval input.length :=
            (hproof.proofLength_le C).trans
              (PolytimeMap.polynomial_eval_monotone hproof.polynomial hsize)
          exact
            (reduction.runtime.le_polynomial C.size
              (reduction.semantic C.circuit).proofLength).trans
              (PolytimeMap.polynomial_eval_monotone reduction.runtime.polynomial
                (Nat.add_le_add hsize hproofLength)) }
  poly := reduction.runtime.polynomial.comp (Polynomial.X + hproof.polynomial)
  bounds inputLength := by
    simp [Polynomial.eval_comp]

/-- The corresponding book-facing polynomial-time map, available under the same proof-length
hypothesis and not otherwise. -/
noncomputable def toPolytimeMap {circuitEncoding : BooleanCircuitEncoding}
    (reduction : OutputSensitivePCPPReduction circuitEncoding)
    (hproof : ProofLengthPolynomiallyBounded reduction) : PolytimeMap where
  toFun := reduction.output
  computation := reduction.toPolyTimeComputable hproof

end OutputSensitivePCPPReduction

/-! ## Karp and promise reductions -/

/-- Polynomial-time many-one (Karp) reducibility between binary languages. -/
def KarpReducible (source target : Language Bool) : Prop :=
  ∃ reduction : PolytimeMap, ∀ input, input ∈ source ↔ reduction input ∈ target

infixl:50 " ≤ₖ " => KarpReducible

namespace KarpReducible

/-- Karp reducibility is reflexive. -/
theorem refl (language : Language Bool) : language ≤ₖ language := by
  exact ⟨PolytimeMap.id, fun _ ↦ Iff.rfl⟩

/-- Karp reductions compose. -/
theorem trans {first second third : Language Bool}
    (h₁₂ : first ≤ₖ second) (h₂₃ : second ≤ₖ third) : first ≤ₖ third := by
  obtain ⟨f, hf⟩ := h₁₂
  obtain ⟨g, hg⟩ := h₂₃
  exact ⟨g.comp f, fun input ↦ (hf input).trans (hg (f input))⟩

end KarpReducible

/-- A binary promise problem with disjoint yes- and no-instance languages. -/
structure BinaryPromiseProblem where
  /-- Inputs on which the promised answer is yes. -/
  yesInstances : Language Bool
  /-- Inputs on which the promised answer is no. -/
  noInstances : Language Bool
  /-- No input carries both promised answers. -/
  disjoint : Disjoint yesInstances noInstances

/-- Polynomial-time many-one reducibility between binary promise problems. The reduction must
preserve both sides of the promise; behavior outside the source promise is unrestricted. -/
def PromiseKarpReducible (source target : BinaryPromiseProblem) : Prop :=
  ∃ reduction : PolytimeMap,
    (∀ input ∈ source.yesInstances, reduction input ∈ target.yesInstances) ∧
    (∀ input ∈ source.noInstances, reduction input ∈ target.noInstances)

namespace PromiseKarpReducible

/-- Promise Karp reducibility is reflexive. -/
theorem refl (problem : BinaryPromiseProblem) : PromiseKarpReducible problem problem := by
  exact ⟨PolytimeMap.id, fun _ h ↦ h, fun _ h ↦ h⟩

/-- Promise Karp reductions compose. -/
theorem trans {first second third : BinaryPromiseProblem}
    (h₁₂ : PromiseKarpReducible first second)
    (h₂₃ : PromiseKarpReducible second third) :
    PromiseKarpReducible first third := by
  obtain ⟨f, hfYes, hfNo⟩ := h₁₂
  obtain ⟨g, hgYes, hgNo⟩ := h₂₃
  exact ⟨g.comp f,
    fun input h ↦ hgYes (f input) (hfYes input h),
    fun input h ↦ hgNo (f input) (hfNo input h)⟩

end PromiseKarpReducible

namespace PolytimeMap

/-- A polynomial-time one-bit decision map distinguishes a promise problem when it returns
`[true]` on every yes-instance and `[false]` on every no-instance. -/
def DistinguishesPromise (decision : PolytimeMap) (problem : BinaryPromiseProblem) : Prop :=
  (∀ input ∈ problem.yesInstances, decision input = [true]) ∧
    (∀ input ∈ problem.noInstances, decision input = [false])

end PolytimeMap

/-- Existence of a polynomial-time distinguisher for a binary promise problem. -/
def HasPolytimeDistinguisher (problem : BinaryPromiseProblem) : Prop :=
  ∃ decision : PolytimeMap, decision.DistinguishesPromise problem

/-- A promise Karp reduction transports a polynomial-time distinguisher back to its source. -/
theorem PromiseKarpReducible.hasPolytimeDistinguisher
    {source target : BinaryPromiseProblem}
    (hreduction : PromiseKarpReducible source target)
    (hdistinguisher : HasPolytimeDistinguisher target) :
    HasPolytimeDistinguisher source := by
  obtain ⟨reduction, hyes, hno⟩ := hreduction
  obtain ⟨decision, decisionYes, decisionNo⟩ := hdistinguisher
  exact ⟨decision.comp reduction,
    fun input h ↦ decisionYes (reduction input) (hyes input h),
    fun input h ↦ decisionNo (reduction input) (hno input h)⟩

/-! ## Encoded maximization and approximation gaps -/

/-- A maximization problem presented at the binary encoding boundary. Mathematical CSP values
remain in `CSP.lean`; an application supplies the concrete encoders and the following semantics. -/
structure EncodedMaximizationProblem where
  /-- Well-formed encoded instances. -/
  instances : Language Bool
  /-- Feasibility relation between an instance and an encoded solution. -/
  Feasible : List Bool → List Bool → Prop
  /-- Objective value of an encoded solution. -/
  value : List Bool → List Bool → ℚ
  /-- Optimum objective value of an encoded instance. -/
  optimum : List Bool → ℚ
  /-- Feasible solutions never exceed the stated optimum. -/
  value_le_optimum : ∀ {input solution}, input ∈ instances →
    Feasible input solution → value input solution ≤ optimum input

namespace PolytimeMap

/-- An `(outputThreshold, optimumThreshold)` threshold approximation: on each valid instance it
returns a feasible solution, and whenever the optimum reaches `optimumThreshold`, its output
value reaches `outputThreshold`. -/
def IsThresholdApproximation (algorithm : PolytimeMap)
    (problem : EncodedMaximizationProblem) (outputThreshold optimumThreshold : ℚ) : Prop :=
  ∀ input, input ∈ problem.instances →
    problem.Feasible input (algorithm input) ∧
      (optimumThreshold ≤ problem.optimum input →
        outputThreshold ≤ problem.value input (algorithm input))

/-- A supplied polynomial-time implementation of thresholding an approximation algorithm's
semantic output value. This interface is necessary because a bare rational-valued objective need
not itself be computable. -/
structure ValueThresholdTest (algorithm : PolytimeMap)
    (problem : EncodedMaximizationProblem) (threshold : ℚ) where
  /-- Polynomial-time one-bit test. -/
  decision : PolytimeMap
  /-- Exact threshold semantics. -/
  decision_eq : ∀ input,
    decision input = [decide (threshold ≤ problem.value input (algorithm input))]

namespace IsThresholdApproximation

/-- Threshold guarantees weaken monotonically in the output threshold and antitonically in the
triggering optimum threshold. -/
theorem weaken {algorithm : PolytimeMap} {problem : EncodedMaximizationProblem}
    {outputThreshold optimumThreshold weakerOutput weakerOptimum : ℚ}
    (h : algorithm.IsThresholdApproximation problem outputThreshold optimumThreshold)
    (hOutput : weakerOutput ≤ outputThreshold)
    (hOptimum : optimumThreshold ≤ weakerOptimum) :
    algorithm.IsThresholdApproximation problem weakerOutput weakerOptimum := by
  intro input hinput
  obtain ⟨hfeasible, hvalue⟩ := h input hinput
  exact ⟨hfeasible, fun hopt ↦ hOutput.trans (hvalue (hOptimum.trans hopt))⟩

/-- The value returned by a threshold approximation is bounded by the problem optimum. -/
theorem value_le_optimum {algorithm : PolytimeMap} {problem : EncodedMaximizationProblem}
    {outputThreshold optimumThreshold : ℚ}
    (h : algorithm.IsThresholdApproximation problem outputThreshold optimumThreshold)
    {input : List Bool} (hinput : input ∈ problem.instances) :
    problem.value input (algorithm input) ≤ problem.optimum input :=
  problem.value_le_optimum hinput (h input hinput).1

end IsThresholdApproximation

end PolytimeMap

namespace EncodedMaximizationProblem

/-- The promise problem of distinguishing optimum at least `completeness` from optimum at most
`soundness`. The strict gap makes the two promise sides disjoint. -/
def gapPromise (problem : EncodedMaximizationProblem) (soundness completeness : ℚ)
    (hgap : soundness < completeness) : BinaryPromiseProblem where
  yesInstances := {input | input ∈ problem.instances ∧ completeness ≤ problem.optimum input}
  noInstances := {input | input ∈ problem.instances ∧ problem.optimum input ≤ soundness}
  disjoint := Set.disjoint_left.2 fun _input hyes hno ↦
    (not_le_of_gt hgap) (hyes.2.trans hno.2)

/-- The same maximization gap with real thresholds, comparing them to the real coercion of the
rational encoded optimum.  This is the faithful boundary for analytic reductions whose constants
need not be rational. -/
def gapPromiseReal (problem : EncodedMaximizationProblem) (soundness completeness : ℝ)
    (hgap : soundness < completeness) : BinaryPromiseProblem where
  yesInstances := {input |
    input ∈ problem.instances ∧ completeness ≤ (problem.optimum input : ℝ)}
  noInstances := {input |
    input ∈ problem.instances ∧ (problem.optimum input : ℝ) ≤ soundness}
  disjoint := Set.disjoint_left.2 fun _input hyes hno ↦
    (not_le_of_gt hgap) (hyes.2.trans hno.2)

/-- The identity machine weakens a real-valued encoded maximization gap by raising its soundness
threshold or lowering its completeness threshold. -/
theorem gapPromiseReal_reducible_of_thresholds
    (problem : EncodedMaximizationProblem)
    {soundness completeness weakerSoundness weakerCompleteness : ℝ}
    (hgap : soundness < completeness)
    (hweakerGap : weakerSoundness < weakerCompleteness)
    (hsoundness : soundness ≤ weakerSoundness)
    (hcompleteness : weakerCompleteness ≤ completeness) :
    PromiseKarpReducible
      (problem.gapPromiseReal soundness completeness hgap)
      (problem.gapPromiseReal weakerSoundness weakerCompleteness hweakerGap) := by
  refine ⟨PolytimeMap.id, ?_, ?_⟩
  · rintro input ⟨hinput, hvalue⟩
    exact ⟨hinput, hcompleteness.trans hvalue⟩
  · rintro input ⟨hinput, hvalue⟩
    exact ⟨hinput, hvalue.trans hsoundness⟩

end EncodedMaximizationProblem

namespace PolytimeMap.IsThresholdApproximation

/-- Exercise 7.10, generic form: a threshold approximation, followed by a polynomial-time value
test, distinguishes every compatible optimum gap. -/
theorem distinguishesGap {algorithm : PolytimeMap} {problem : EncodedMaximizationProblem}
    {outputThreshold optimumThreshold soundness completeness : ℚ}
    (happrox : algorithm.IsThresholdApproximation
      problem outputThreshold optimumThreshold)
    (thresholdTest : ValueThresholdTest algorithm problem outputThreshold)
    (hgap : soundness < completeness)
    (hsoundness : soundness < outputThreshold)
    (hcompleteness : optimumThreshold ≤ completeness) :
    thresholdTest.decision.DistinguishesPromise
      (problem.gapPromise soundness completeness hgap) := by
  constructor
  · rintro input ⟨hinput, hoptimum⟩
    rw [thresholdTest.decision_eq]
    have hvalue := (happrox input hinput).2 (hcompleteness.trans hoptimum)
    simp [hvalue]
  · rintro input ⟨hinput, hoptimum⟩
    rw [thresholdTest.decision_eq]
    have hfeasible := (happrox input hinput).1
    have hvalueOptimum := problem.value_le_optimum hinput hfeasible
    have hvalue : problem.value input (algorithm input) < outputThreshold :=
      lt_of_le_of_lt (hvalueOptimum.trans hoptimum) hsoundness
    simp [not_le_of_gt hvalue]

end PolytimeMap.IsThresholdApproximation

end FABL
