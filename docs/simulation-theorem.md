# Cross-Semantics Simulation: Relation and First Proof

**Status:** The simulation relation and conditional proof obligations are formalized; finite trace checks are implemented. The argument below is a paper proof sketch, not a mechanized proof of the Python implementation.

## 1. Semantic domains

Fix a validated signature \(\Sigma\), static context \(\Gamma\), and runtime environment \(\rho\) consistent with \(\Gamma\). Let \(\mathrm{Val}\) contain runtime quantities and language-level ResultValue values. Let \(\mathrm{Fail}\) contain declared failures \(f=(\mathit{code},\mathit{message})\).

\[
\mathcal O=\operatorname{Success}(v)\mid\operatorname{Failure}(f).
\]

Static type errors, invalid environments, missing implementations, and primitive contract violations are outside \(\mathcal O\).

## 2. Recursive semantics

Write:

\[
\langle e,\rho\rangle\Downarrow_\Sigma r
\]

when the recursive evaluator evaluates \(e\) in \(\rho\) to \(r\in\mathcal O\). Arithmetic evaluates left then right, and applies the shared primitive contract:

\[
\frac{
\langle e_1,\rho\rangle\Downarrow_\Sigma\operatorname{Success}(q_1)
\quad
\langle e_2,\rho\rangle\Downarrow_\Sigma\operatorname{Success}(q_2)
\quad
\operatorname{prim}_\Sigma(op,q_1,q_2)=\operatorname{Success}(q)
}{
\langle op(e_1,e_2),\rho\rangle\Downarrow_\Sigma\operatorname{Success}(q)
}
\]

A left-operand failure propagates without evaluating the right operand. A declared primitive failure becomes the expression's outcome. Function application has the analogous argument-then-primitive rule.

## 3. Small-step configurations

A configuration is \(C=\langle e,\rho\rangle\). The abstract transition system distinguishes:

\[
C\longrightarrow_\Sigma C',
\qquad
C\longrightarrow_\Sigma\operatorname{Done}(v),
\qquad
C\longrightarrow_\Sigma\operatorname{Failed}(f).
\]

The current Python step API returns an expression for an ordinary transition, None for a final value, and raises EvaluationError for a declared failure. These abstract terminal transitions normalize those implementation conventions; they are not yet separate Python transition constructors.

## 4. Simulation relation

Define the outcome-indexed relation:

\[
\boxed{
\mathcal R_\Sigma(\langle e,\rho\rangle,r)
\iff
\langle e,\rho\rangle\Downarrow_\Sigma r
}
\]

It relates a residual small-step configuration to the outcome assigned to it by recursive semantics. One recursive call may evaluate an entire subtree, so the correspondence is many-to-one.

The local obligation is transition invariance:

\[
\frac{
C\longrightarrow_\Sigma C'
\qquad
\mathcal R_\Sigma(C,r)
}{
\mathcal R_\Sigma(C',r)
}
\]

Terminal transitions must agree:

\[
C\longrightarrow_\Sigma\operatorname{Done}(v)
\implies
\mathcal R_\Sigma(C,\operatorname{Success}(v))
\]

\[
C\longrightarrow_\Sigma\operatorname{Failed}(f)
\implies
\mathcal R_\Sigma(C,\operatorname{Failure}(f)).
\]

## 5. Auxiliary substitution lemma

MatchResult uses substitution in the small-step evaluator and an environment extension in the recursive evaluator. For a closed quantity value \(v\):

\[
\boxed{
\langle e[x:=v],\rho\rangle\Downarrow_\Sigma r
\iff
\langle e,\rho[x\mapsto v]\rangle\Downarrow_\Sigma r
}
\]

provided substitution respects nested MatchResult binders and the environment update does not capture or overwrite an unrelated binding.

**Proof sketch.** By structural induction on \(e\). Variables follow by whether the variable is \(x\); literals and result literals are unchanged. Arithmetic and function application follow by the induction hypotheses on their immediate subexpressions and use the same primitive rule. Attempt follows by applying the induction hypothesis to its operand and preserving the same declared-failure capture. For MatchResult, apply the induction hypothesis to the scrutinee and branches, renaming a nested success binder if it shadows \(x\). The current language has no lambda abstraction or other binding constructs. \(\square\)

This lemma covers closed literal quantity substitution. A richer language will require a general capture-avoiding substitution theorem.

## 6. Theorem 1 — Trace outcome invariance

**Theorem.** Suppose (1) \(\Sigma\) is validated and each primitive occurrence has exactly one applicable rule; (2) \(\rho\) agrees with \(\Gamma\); (3) primitive implementations realize the shared primitive outcomes declared by \(\Sigma\); (4) transitions are defined deterministic left-to-right rules; and (5) MatchResult substitution satisfies the lemma above. Then:

\[
\mathcal R_\Sigma(C,r)\land C\longrightarrow_\Sigma C'
\implies
\mathcal R_\Sigma(C',r).
\]

**Proof sketch by cases on the transition rule.**

- **Variable lookup:** the recursive variable rule reads the same \(\rho(x)\); replacing the variable by that value leaves the outcome unchanged.
- **Arithmetic-left context:** both semantics evaluate the left operand first. The induction hypothesis preserves its outcome, so the enclosing expression retains its result.
- **Arithmetic-right context:** once the left operand is a value, the same reasoning applies to the right operand.
- **Arithmetic contraction:** both evaluators call the same apply_binary contract and receive the same success quantity or declared failure.
- **Function argument and contraction:** apply the induction hypothesis to the argument, then use the shared apply_function contract.
- **Attempt:** the abstract rule captures the operand outcome. Success becomes a successful ResultValue; declared failure becomes a failed ResultValue. The recursive rule performs the same mapping. The Python small-step implementation currently does this as a macro-step by calling evaluate internally; the abstract proof is not yet a proof that the Python implementation is a literal one-transition machine.
- **MatchResult failure:** both semantics select the same failure handler or default branch.
- **MatchResult success:** the recursive evaluator extends the environment, while the small-step evaluator substitutes the closed quantity. The auxiliary lemma equates the selected branch outcomes.

All defined transition cases preserve \(r\). \(\square\)

This is a conditional paper proof sketch, not a machine-checked proof.

## 7. Theorem 2 — Adequacy for terminating executions

Assume Theorem 1 and termination of the small-step execution. Then:

\[
\langle e,\rho\rangle\Downarrow_\Sigma r
\iff
\langle e,\rho\rangle\longrightarrow_\Sigma^*
\operatorname{Terminal}(r),
\]

where Terminal(Success(v))=Done(v) and Terminal(Failure(f))=Failed(f).

**Recursive-to-small-step.** By structural induction on the recursive derivation. Left-to-right context rules reduce the selected subexpression; the induction hypothesis supplies its finite reduction to a value or declared failure; the matching primitive or control rule produces the same outcome. Attempt uses the capture rule; MatchResult uses the substitution lemma.

**Small-step-to-recursive.** By induction on the length of the terminating trace. Transition invariance preserves the recursive outcome across every ordinary transition. The terminal rule identifies it with the terminal value or failure. \(\square\)

This is an adequacy proof sketch for the abstract finite semantics. Executable conformance still requires showing that Python transitions faithfully realize every abstract rule.

## 8. Executable evidence

tests/test_evaluator_parity.py now includes trace-level comparisons: it repeatedly applies step, records intermediate expressions, checks inferred-type preservation at every ordinary transition, and compares terminal observable results with the recursive evaluator.

The tests cover arithmetic, nested expressions, Attempt, and MatchResult, with successful and zero-denominator environments. The latest verified trace-test run completed with 102 passing tests.

These are finite tests, not a proof. Attempt currently evaluates its operand internally to completion; it should be expanded into explicit machine states before the implementation is described as a fully small-step machine.

## 9. Remaining obligations

1. Represent successful and failed terminal transitions explicitly in the executable machine API.
2. Expand Attempt into explicit intermediate machine states rather than an internal call to evaluate.
3. Prove determinism, progress, and preservation for the normalized transition system.
4. Extend the substitution lemma if additional binding constructs are introduced.
5. Mechanize Theorems 1 and 2, for example in Lean or Coq.
6. Expand trace generation to every AST constructor and primitive rule.

**Conclusion:** the simulation relation is defined; a conditional trace-invariance theorem and terminating-execution adequacy argument are written; and selected executable traces agree. General machine-checked conformance has not been established.
