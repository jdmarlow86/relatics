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


# Simulation for the Explicit Continuation Machine

## 10. Machine configurations and continuation meaning

An explicit running configuration is `M = <c, Gamma, rho, Sigma, phi, K, T>`, where `c` is the control (expression, quantity, Result value, or declared failure), `K` is the outermost-to-innermost continuation stack, `phi` is the fixed primitive registry, and `T` is the original expected result type. Let `Obs(M)` be the recursive evaluator's observable outcome for the computation represented by the entire configuration.

For an expression control and empty stack, `Obs(<e,...,epsilon,T>)` is the recursive result of evaluating `e`. For a value control and nonempty stack, `Obs` is defined compositionally by plugging the control into the next frame and recursively interpreting the rest of the stack. Binary frames represent the pending right operand/operator contraction; function frames represent pending application; Attempt frames map an admitted failure to ResultFailure and success to ResultSuccess; MatchResult frames select a branch; RestoreContext frames restore the saved context/environment pair. A failure passed through ordinary frames remains the same failure. This continuation interpretation is the missing bridge between a residual machine state and the original recursive expression.

Define the simulation relation:

`M ~ r` iff `Obs(M) = r`.

This is a continuation-aware refinement of the earlier expression-only relation. It does not incorrectly assert that a machine control expression alone denotes the entire remaining computation.

## 11. Local simulation theorem

**Theorem (local simulation, conditional).** For every well-formed running configuration `M` under a validated signature and fixed deterministic primitive registry, if `M -> M'`, then `Obs(M) = Obs(M')`. For terminal delivery, `Obs(M) = Success(v)` when `M -> Done(v)`, and `Obs(M) = Failure(f)` when `M -> Failed(f)`.

**Proof outline by machine transition.**

- Expression decomposition pushes exactly the frame that represents the expression's pending evaluation context. By the recursive evaluator's left-to-right clauses, plugging the selected subexpression into that frame has the same outcome as evaluating the original expression.
- Literal and variable evaluation replace control with the corresponding quantity. Environment consistency makes the variable case identical to recursive lookup.
- Binary-left and binary-right delivery correspond to recursive left-then-right evaluation. If the left operand fails, the right operand is not evaluated. Once both values exist, both semantics call the same `apply_binary` contract.
- Function argument delivery and contraction follow the same argument-first rule and shared `apply_function` contract.
- Attempt delivery maps successful quantities to ResultSuccess and admitted declared failures to ResultFailure. Both recursive and machine semantics use the same Result error set. Unlike the older small-step adapter, the explicit machine does not recursively evaluate the Attempt operand internally.
- MatchResult success uses an environment extension in the machine. The earlier closed-value substitution lemma equates this with the recursive evaluator's environment semantics; the branch result is then interpreted under the same extended binding. Failure selection uses the unique explicit handler or the default and leaves represented failure data non-escaping.
- RestoreContext changes only the lexical scope used for the remaining outer continuation; its saved context and environment are restored together. The branch's observable result is unchanged.
- Failure unwinding through ordinary frames preserves the same failure. Attempt is the only frame that changes a declared failure into Result data.

Every case preserves `Obs`; therefore one machine step preserves the recursive meaning of the whole configuration. The proof relies on frame interpretation being defined compositionally and on primitive calls being deterministic and outcome-identical.

## 12. Trace correspondence and termination

**Theorem (terminating machine adequacy).** If `M0` is the initial machine state for expression `e`, and a finite machine trace reaches `Done(v)` or `Failed(f)`, then the recursive evaluator returns the same observable outcome. Conversely, if the recursive evaluator returns a declared outcome and the machine transition system is progress-preserving and terminating for that expression/environment, the machine reaches the corresponding terminal state.

Forward direction: apply local simulation at every transition. At the terminal state, its observation is the corresponding success or failure. Backward direction: the recursive derivation is finite; by structural induction on that derivation, each expression's selected machine subcomputation takes finitely many decomposition/delivery steps, and shared primitive contraction or control selection advances to the next subcomputation. Attempt and MatchResult are handled by their explicit frames and the substitution/environment lemma.

Termination is a separate premise for the general converse. The current language has no general recursion, but termination still depends on primitive termination and finite host-function behavior. The machine's `max_steps` guard is an implementation safeguard, not a proof of semantic termination.

## 13. Observable equivalence

Two evaluators are observationally equivalent on a domain `D` when, for every well-typed expression and consistent environment in `D`, they agree on success/failure, quantity dimension and semantic kind, finite SI value (under the selected numeric equality policy), Result success/failure data, declared failure code, and specified message policy. Static errors and implementation-contract defects must remain outside the declared language outcome domain for both evaluators.

## 14. Executable evidence and limits

`tests/test_machine_simulation.py` adds deterministic-step checks along representative machine traces and compares explicit-machine outcomes with the recursive direct evaluator for arithmetic success, unhandled division failure, Attempt capture, MatchResult success/failure, function application, and a bounded nested expression family.

These tests are finite conformance evidence. They do not prove local simulation for all configurations, nor termination for arbitrary host functions. The mathematical theorem remains conditional on a precise compositional interpretation of every continuation frame and on implementation/semantics correspondence.
---

# Simulation Against the Normalized Transition Relation

The simulation relation in Sections 10–14 is now interpreted over the normalized relation specified in `docs/explicit-machine.md`, including the three explicit terminal-delivery rules and terminal absorption.

## 15. Terminal simulation cases

- If the empty-stack control is a quantity `q` with `type(q)=T`, the machine takes the explicit success-delivery transition to `Done(q)`. The recursive observation of the configuration is `Success(q)`, matching the terminal observation.
- If the empty-stack control is a well-typed Result value, the machine takes the explicit Result-delivery transition to `Done(rv)`. The recursive observation preserves the Result success payload or represented failure code/message.
- If the empty-stack control is a declared failure `f` admitted by the original escaping effect set `F`, the machine takes the explicit failure-delivery transition to `Failed(f)`. The recursive observation is `Failure(f)`.
- Done and Failed are absorbing. Their observation is unchanged by the terminal self-transition.

Consequently, the terminal cases close the local simulation argument rather than treating a host return from the evaluation loop as an unmodeled semantic event.

## 16. One relation for all metatheory

Determinism, progress, combined preservation, and local simulation now refer to the same normalized one-step relation. The intended dependency structure is:

1. Signature and environment well-formedness establish typed controls and valid primitive contracts.
2. The inductive transition rules determine the unique next configuration.
3. Combined preservation maintains the `(T,F)` judgment.
4. Progress supplies a successor for every well-formed nonterminal configuration.
5. Local simulation preserves the continuation-aware recursive observation across each successor.
6. Explicit terminal delivery identifies that observation with the public EvaluationResult outcome.

This is the normalized proof architecture. The Python validator and finite trace tests provide executable evidence but do not themselves establish the inductive premises or universal theorems.