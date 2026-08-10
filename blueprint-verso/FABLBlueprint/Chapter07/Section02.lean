/-
Copyright (c) 2026 Asher Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Asher Yan with Codex
-/
import Verso
import VersoManual
import VersoBlueprint
import FABL.Chapter07

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "Probabilistically Checkable Proofs of Proximity" =>

:::definition "definition-7.10" (parent := "fabl-chapter-7") (lean := "FABL.NonadaptiveStringTester") (uses := "definition-7.1") (tags := "section-7-2, fidelity-exact")
*Definition 7.10.* An $`r`-query tester for a string
$`w\in\{0,1\}^n` randomly chooses at most $`r` coordinates, reads only
those symbols, and deterministically accepts or rejects from the answers.
The same definition applies to strings in $`\Omega^n` over any finite
alphabet $`\Omega`.
:::

:::definition "definition-7.11" (parent := "fabl-chapter-7") (lean := "FABL.IsLocalStringTester") (uses := "definition-7.2, definition-7.10") (tags := "section-7-2, fidelity-exact")
*Definition 7.11.* A string tester locally tests a property
$`\mathcal C\subseteq\{0,1\}^n` with rejection rate $`\lambda>0` when it
accepts every member of $`\mathcal C` with probability $`1` and, for all
$`0\le\epsilon\le1`,
$$`
 \operatorname{dist}(w,\mathcal C)>\epsilon
 \quad\Longrightarrow\quad
 \Pr[\text{tester rejects }w]>\lambda\epsilon,
`
where distance is relative Hamming distance.
:::

:::lemma_ "example-7.12" (parent := "fabl-chapter-7") (lean := "FABL.IsAllZeroString, FABL.IsAllEqualString, FABL.pcppBoolF₂Equiv, FABL.boolStringParity, FABL.IsOddWeightString, FABL.allZeroStringTester, FABL.allZeroStringTester_acceptanceProbability, FABL.allZeroStringTester_rejectionProbability, FABL.allZeroStringTester_isLocalTester, FABL.allEqualStringTester, FABL.allEqualStringTester_rejectionProbability, FABL.allEqualStringTester_rejectionProbability_eq, FABL.uniformProbability_bool_false_add_true, FABL.allEqualStringTester_isLocalTester") (uses := "definition-7.11") (tags := "section-7-2, fidelity-exact")
*Example 7.12.* Let
$`\mathcal Z=\{0^n\}`, $`\mathcal E=\{0^n,1^n\}`, and
$`\mathcal O=\{w\in\mathbb F_2^n:\sum_iw_i=1\}`.

* Sampling one uniform coordinate and checking that it is zero locally
  tests $`\mathcal Z` with one query and rejection rate $`1`.
* Sampling independent uniform $`i,j` and checking $`w_i=w_j` locally
  tests $`\mathcal E` with two queries and rejection rate $`1`; at distance
  $`\epsilon` its rejection probability is
  $$`
  \frac12-\frac12(1-2\epsilon)^2\ge\epsilon.
  `
* Every tester for $`\mathcal O` with perfect completeness must query all
  $`n` coordinates.
:::

:::definition "definition-7.13" (parent := "fabl-chapter-7") (lean := "FABL.inputProofWord, FABL.PCPPSystem, FABL.PCPPSystem.acceptanceProbability, FABL.PCPPSystem.rejectionProbability, FABL.IsPCPP, FABL.IsPCPP.exists_close_of_acceptanceProbability_ge, FABL.isPCPP_of_exists_close_of_acceptanceProbability_ge") (uses := "definition-7.11") (tags := "section-7-2, fidelity-exact")
*Definition 7.13.* A property
$`\mathcal C\subseteq\{0,1\}^n` has an $`r`-query, length-$`\ell`,
rejection-rate-$`\lambda` PCPP if there is an $`r`-query tester $`T` for
pairs $`(w,\Pi)\in\{0,1\}^{n+\ell}` such that
$$`
 w\in\mathcal C
 \Longrightarrow
 \exists\Pi,\ \Pr[T(w,\Pi)\text{ accepts}]=1,
`
and, for every $`0\le\epsilon\le1`,
$$`
 \operatorname{dist}(w,\mathcal C)>\epsilon
 \Longrightarrow
 \forall\Pi,\ \Pr[T(w,\Pi)\text{ rejects}]>\lambda\epsilon.
`
The distance is measured only on the alleged input $`w`, not on the proof.
:::

:::lemma_ "remark-7.14" (parent := "fabl-chapter-7") (uses := "definition-7.13") (tags := "section-7-2, statement-only, non-dependency")
*Remark 7.14.* The desired PCPP parameters have a very small universal
query bound $`r`, a proof length as short as possible, and a positive
rejection-rate constant independent of the input length.
:::

:::lemma_ "example-7.15" (parent := "fabl-chapter-7") (lean := "FABL.OddWeightPartialSumCheckSeed, FABL.boolPrefixParity, FABL.oddWeightPartialSumProof, FABL.OddWeightPartialSumCheckHolds, FABL.oddWeightPartialSumPCPPSystem, FABL.oddWeightPartialSumPCPPSystem_rejectionProbability, FABL.oddWeightPartialSumProof_checks, FABL.isOddWeightString_of_partialSumChecks, FABL.oddWeightPartialSumPCPPSystem_isPCPP") (uses := "example-7.12, definition-7.13") (tags := "section-7-2, fidelity-explicit-endpoint-domains")
*Example 7.15.* For $`n\ge2`, the odd-weight property $`\mathcal O` has a
$`3`-query, length-$`n-1`, rejection-rate-$`1` PCPP.  A valid proof records
the partial sums
$$`
 \Pi_j=\sum_{i=1}^{j+1}w_i\pmod2.
`
The verifier uniformly checks one of the local equations
$$`
 \Pi_1=w_1+w_2,\qquad
 \Pi_j=\Pi_{j-1}+w_{j+1},\qquad
 \Pi_{n-1}=1.
`
The formal construction is parameterized as $`n=m+2`, so every dimension
in the stated range has a valid first, step, and final check without an
out-of-range partial-sum index.
:::

:::theorem "theorem-7.16" (parent := "fabl-chapter-7") (lean := "FABL.pcppBoolSignEquiv, FABL.booleanStringIndexEquiv, FABL.signCubeIndexEquiv, FABL.pcppProofFunction, FABL.encodeBooleanFunctionProof, FABL.coordinateTruthTable, FABL.propertyIndexSet, FABL.boolTruthTableLiftTester, FABL.boolTruthTableLiftTester_acceptanceProbability, FABL.coordinateTrueIndexSet, FABL.subsetIndicatorSign_coordinateTrueIndexSet, FABL.coordinateLocalCorrection_correctProbability_ge, FABL.coordinateCorrectionProbability, FABL.coordinateConsistencyFunctionTester, FABL.coordinateConsistencyFunctionTester_acceptanceProbability, FABL.coordinateLocalCorrection_dictator, FABL.propertyTruthTableFunctionTester, FABL.arbitraryPropertyPCPPSystem, FABL.arbitraryPropertyPCPPSystem_acceptanceProbability, FABL.arbitraryPropertyPCPPSystem_complete, FABL.arbitraryPropertyPCPPSystem_close_of_acceptanceProbability_ge, FABL.arbitraryPropertyPCPPSystem_isPCPP, FABL.arbitraryPropertyPCPPDescription, FABL.exists_arbitraryPropertyPCPPSystem") (uses := "definition-7.13, theorem-7.9, proposition-1.31") (tags := "section-7-2, fidelity-exact")
*Theorem 7.16.* Every property
$`\mathcal C\subseteq\{0,1\}^n` has a $`3`-query PCPP of proof length
$$`
 2^{2^n}
`
and rejection rate $`0.001`.

Writing $`N=2^n`, identify a proof with a Boolean function on
$`\{0,1\}^N`.  A correct proof is the truth table of the dictator indexed
by a word $`w'\in\mathcal C`.  One branch tests this dictator subclass; the
other locally corrects it at the strings
$`X^{(j)}_{\iota(y)}=y_j` and compares the answers with the alleged input
bits $`w_j`.

The production theorem also covers the empty property: completeness is
vacuous, while every alleged input has normalized distance $`1` and the
property-test branch supplies soundness.
:::

:::lemma_ "equation-7.1" (parent := "fabl-chapter-7") (lean := "FABL.equation_7_1") (uses := "theorem-7.9, proposition-1.31") (tags := "section-7-2, support, fidelity-exact")
*Equation (7.1).* If a proof function $`\Pi` has relative Hamming distance
at most $`200\lambda\epsilon` from the dictator
$`\chi_{\iota(w')}`, then for every coordinate $`j`,
$$`
 \Pr[\operatorname{LC}_{\Pi}(X^{(j)})=w'_j]
 \ge1-400\lambda\epsilon\ge\frac12.
`
Here $`\operatorname{LC}` is the BLR local-correction procedure and the
last inequality is used with $`\lambda=.001` and $`\epsilon\le1`.
:::

:::definition "equation-7.2" (parent := "fabl-chapter-7") (lean := "FABL.OrderedBooleanGate, FABL.BooleanCircuit, FABL.BooleanCircuit.evalGate, FABL.BooleanCircuit.eval, FABL.BooleanCircuit.size, FABL.BooleanCircuit.acceptedProperty") (tags := "section-7-2, support, fidelity-exact")
*Equation (7.2).* The string property accepted by an $`n`-input Boolean
circuit $`C` is
$$`
 \mathcal C_C=\{w\in\{0,1\}^n:C(w)=1\}.
`
:::

:::definition "definition-7.17" (parent := "fabl-chapter-7") (lean := "FABL.PCPPDescription, FABL.SemanticPCPPReduction, FABL.BinaryEncoding, FABL.BinaryEncoding.encode_injective, FABL.BinaryEncoding.language, FABL.PackedBooleanCircuit, FABL.PackedBooleanCircuit.size, FABL.BooleanCircuitEncoding, FABL.PackedPCPPDescription, FABL.packPCPPDescription, FABL.PolynomialTimeBound₂, FABL.OutputSensitivePCPPReduction, FABL.ProofLengthPolynomiallyBounded, FABL.OutputSensitivePCPPReduction.toPolyTimeComputable, FABL.OutputSensitivePCPPReduction.toPolytimeMap") (uses := "definition-7.13, equation-7.2") (tags := "section-7-2, complexity-boundary, fidelity-explicit-computation-model")
*Definition 7.17.* A PCPP reduction is an algorithm which, given a finite
encoding of a Boolean circuit $`C`, outputs a description of a PCPP for the
accepted property $`\mathcal C_C`.  It has query bound $`r`, proof length
$`\ell(n,\operatorname{size}(C))`, and rejection rate $`\lambda` when every
output system has those parameters.  Its machine running time is bounded
by a polynomial in the two quantities
$$`
 \operatorname{size}(C)
 \quad\text{and}\quad
 \ell(n,\operatorname{size}(C)).
`
This is a two-parameter output-sensitive bound; it is not ordinary
polynomial time in the circuit encoding when $`\ell` is exponential.
For the canonical packed ordered-DAG encoding used by the formal machine
adapter, $`\operatorname{size}(C)` is the declared input length plus the
gate count; the codec certifies that this representation size is bounded by
the encoded bit length.
:::

:::theorem "theorem-7.18" (parent := "fabl-chapter-7") (lean := "FABL.exhaustiveCircuitSemanticPCPPReduction, FABL.exhaustiveCircuitSemanticPCPPReduction_resources") (uses := "theorem-7.16, definition-7.17") (tags := "section-7-2, complexity-boundary, fidelity-partial-output-sensitive-machine-witness, fidelity-explicit-semantic-layer")
*Theorem 7.18.* There is a $`3`-query PCPP reduction with proof length
$`2^{2^n}` and rejection rate $`0.001`.  The reduction enumerates the
accepted property of the input circuit and instantiates the construction of
Theorem 7.16 within time polynomial in the circuit size and its output
length.

The associated production declarations prove the complete finite semantic
construction and its exact resources.  The machine-facing output-sensitive
certificate is represented by Definition 7.17's injected CSLib adapter; no
ordinary input-length polynomial-time conclusion is inferred for this
doubly-exponential output.
:::

:::theorem "theorem-7.19" (parent := "fabl-chapter-7") (lean := "FABL.quadraticCircuitSemanticPCPPReduction, FABL.quadraticCircuitSemanticPCPPReduction_resources, FABL.quadraticCircuitSemanticPCPPReduction_proofLength, FABL.quadraticCircuitSemanticPCPPReduction_proofLength_le_explicit, FABL.QuadraticCircuitOutputSensitiveAdapter, FABL.QuadraticCircuitOutputSensitiveAdapter.semantic_eq_canonical") (uses := "definition-7.17, support-exercise-7.18") (tags := "section-7-2, complexity-boundary, fidelity-partial-output-sensitive-machine-witness, fidelity-explicit-semantic-and-output-sensitive-interface, fidelity-explicit-representation-size")
*Theorem 7.19.* There is a $`3`-query PCPP reduction of proof length
$$`
 2^{\operatorname{poly}(\operatorname{size}(C))}
`
and positive universal rejection rate.

For the ordered-DAG representation, the proved size parameter is the input
length plus the gate count.  This is necessary even when a circuit leaves
some declared inputs unused.  The construction has rejection rate
$`1/12800000` and proof length at most
$$`
 2^{12(n+\operatorname{gateCount}(C)+2)^2}.
`
Its semantic reduction is unconditional; the output-sensitive CSLib layer
requires a concrete codec and machine certificate satisfying Definition
7.17's adapter.  The ordinary-input `PolytimeMap` specialization is not
applicable here because this theorem deliberately has exponential proof
length; its running time is polynomial in the output length instead.
:::

:::theorem "pcpp-theorem-7.2" (parent := "fabl-chapter-7") (uses := "definition-7.17") (tags := "section-7-2, external-dependency, statement-only")
*The PCPP Theorem.* There is a $`3`-query PCPP reduction whose proof length
is polynomial in $`\operatorname{size}(C)` and whose rejection rate is a
positive universal constant.

This quoted PCP/PCPP result is not proved in the book and supplies no
assumption to the production library.
:::

:::theorem "theorem-7.20" (parent := "fabl-chapter-7") (uses := "definition-7.17") (tags := "section-7-2, external-dependency, statement-only")
*Theorem 7.20.* There is a $`3`-query PCPP reduction with proof length
$$`
 \operatorname{size}(C)\,
 \operatorname{polylog}(\operatorname{size}(C))
`
and positive universal rejection rate.

The near-linear PCPP theorem is external to the book and remains a
statement-only node.
:::
