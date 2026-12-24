# Cross-Semantics Simulation: Relation and First Proof

**Status:** Formal relation and proof obligations specified; finite trace checks added. The proof below is a mathematical proof sketch for the stated finite language under explicit assumptions. It is not a mechanized proof and does not establish correctness of arbitrary Python execution.

## 1. Semantic domains

Fix a validated signature `Σ), a static context `Γ), and a runtime environment `ρ) consistent with `Γ).

Let `Val` contain runtime quantities and language-level Result values. Let `Fail` contain declared failure values `f=(code,message)).

The observable outcome domain is:

[
mathcal O = operatorname{Success}(v) mid operatorname{Failure}(f).
]

Host defects (static type errors, missing implementations, invalid environments, and primitive contract violations) are outside `𝒪`. They are not language-level failures.

## 2. Recursive semantics

Write:

[
langle e,hoangle Downarrow_Sigma r
]

when the recursive evaluator evaluates expression `e` in environment `ρ` to observable outcome `r∈𝒪`.

This judgment includes left-to-right evaluation, declared primitive outcomes, failure propagation, `Attempt` capture, and selected-branch evaluation for `MatchResult`.

For arithmetic, for example:

[
rac{
langle e_1,hoangleDownarrowoperatorname{Success}(q_1)
quad
langle e_2,hoangleDownarrowoperatorname{Success}(q_2)
quad
operatorname{prim}_Sigma(op,q_1,q_2)=operatorname{Success}(q)
}{
langle op(e_1,e_2),hoangleDownarrowoperatorname{Success}(q)
}
]

If the left operand fails, that failure is propagated without evaluating the right operand. If the primitive returns a declared failure, that failure becomes the expression's outcome.

## 3. Small-step configurations and terminal outcomes

A machine configuration is:

[
C=langle e,hoangle.
]

We distinguish ordinary transitions from terminal outcomes:

[
Clongrightarrow_Sigma C'
]

[
Clongrightarrow_Sigma operatorname{Done}(v)
qquad
Clongrightarrow_Sigma operatorname{Failed}(f).
]

The implementation's `step` function represents ordinary transitions and final values with `None`; declared failures currently cross its Python API as `EvaluationError`. The two terminal forms above are the mathematical normalization of that API boundary, not yet separate Python transition constructors.

Write `⇒*` for zero or more ordinary transitions followed by a terminal outcome.

## 4. The simulation relation

Define the recursive-result relation:

[
oxed{
mathcal R_Sigma(langle e,hoangle,r)
quadLongleftrightarrowquad
langle e,hoangleDownarrow_Sigma r
}
]

This relates a residual small-step configuration to the outcome that the recursive semantics assigns to it.

It is deliberately outcome-indexed. We do not require one recursive call to correspond to one small-step transition; a recursive call may evaluate an entire subtree.

The central local simulation obligation is:

**Transition invariance**

[
rac{
langle e,hoanglelongrightarrow_Sigma
langle e',hoangle
qquad
mathcal R_Sigma(langle e,hoangle,r)
}{
mathcal R_Sigma(langle e',hoangle,r)
}
]

For a declared-failure terminal transition:

[
rac{
langle e,hoanglelongrightarrow_Sigma
operatorname{Failed}(f)
}{
langle e,hoangleDownarrow_Sigmaoperatorname{Failure}(f)
}
]

For a successful terminal transition:

[
rac{
langle e,hoanglelongrightarrow_Sigma
operatorname{Done}(v)
}{
langle e,hoangleDownarrow_Sigmaoperatorname{Success}(v)
}
]

The relation is a forward simulation with a many-to-one correspondence: any finite number of small steps may preserve the same recursive outcome.

## 5. Auxiliary substitution lemma

`MatchResult` uses different implementation mechanisms in the two evaluators:

- the small-step evaluator substitutes a successful Result's bound quantity into the success branch;
- the recursive evaluator extends the runtime environment with the success binding.

For a closed value `v), the required lemma is:

[
oxed{
langle e[x:=v],hoangleDownarrow_Sigma r
iff
langle e,ho[xmapsto v]angleDownarrow_Sigma r
}
]

provided `x` is fresh for the relevant environment domain and substitution respects nested `MatchResult` binders.

Because the current executable language has no lambda abstraction or general binding forms, substitution of a closed literal quantity introduces no free variables. Nested `MatchResult` success binders must still be respected. This lemma is the bridge needed for the `MatchResult` case.

## 6. First theorem: outcome preservation along a trace

**Theorem 1 — Trace outcome invariance.**

Assume:
1. `Σ` is validated and every primitive used has exactly one applicable signature rule.
2. The runtime environment agrees with `Γ`.
3. Each primitive implementation returns exactly the shared primitive outcome declared by `Σ`.
4. The transition is one of the language's defined deterministic left-to-right transitions.
5. For a `MatchResult` success transition, the substitution lemma above holds.

Then:

[
mathcal R_Sigma(C,r)land Clongrightarrow_Sigma C'
implies
mathcal R_Sigma(C',r).
]

**Proof sketch by cases on the transition rule.**

- **Variable:** replacing a variable by its environment quantity preserves the recursive result by the environment lookup rule.
- **Arithmetic-left:** the recursive evaluator evaluates the left operand first. By the induction hypothesis, reducing that operand preserves its outcome; the enclosing arithmetic expression therefore retains the same result.
- **Arithmetic-right:** after the left operand is a value, the same argument applies to the right operand.
- **Primitive contraction:** both evaluators call the same `apply_binary` primitive contract. Therefore they receive the same success quantity or declared failure.
- **Function argument:** reducing the argument preserves its result by the induction hypothesis.
- **Function contraction:** both evaluators call the same `apply_function` contract, so their primitive outcomes agree.
- **Attempt:** the small-step implementation currently evaluates its inner expression to completion before producing a `ResultLiteral`. The recursive evaluator captures the same declared failure as a `ResultValue`. This case follows from the induction hypothesis for the strictly smaller inner expression and the shared failure declaration.
- **MatchResult failure:** both evaluators select the same declared failure handler (or default handler).
- **MatchResult success:** the recursive evaluator extends the environment, while the small-step evaluator substitutes the successful value. The auxiliary substitution lemma makes these branches observationally equivalent.

Thus every defined transition preserves the recursive outcome. (square)

The proof is conditional on the stated primitive and substitution assumptions. In particular, the `Attempt` implementation is presently a macro-step that invokes the evaluator internally; a fully explicit abstract machine would instead give `Attempt` its own intermediate control states.

## 7. Adequacy theorem

**Theorem 2 — Agreement of terminating executions.**

Under the assumptions of Theorem 1, plus termination of the expression's small-step execution:

[
langle e,hoangleDownarrow_Sigma r
iff
langle e,hoangle⇒^* operatorname{Terminal}(r).
]

Here `Terminal(Success(v)) = Done(v)` and `Terminal(Failure(f)) = Failed(f)`.

**Proof direction (recursive to small-step):** by structural induction on the recursive evaluation derivation. The left-to-right congruence rules reduce the selected subexpression; the induction hypothesis supplies its finite reduction to a value or declared failure. The matching primitive contraction then yields the same outcome. `Attempt` and `MatchResult` use the auxiliary capture and substitution arguments above.

**Proof direction (small-step to recursive):** by induction on the length of the terminating trace. Theorem 1 preserves the recursive outcome across every ordinary transition; the terminal rule identifies that outcome with the terminal value or failure.

(square)

This is a proof sketch for the finite expression language and its stated rules. A mechanized proof and a complete rule-by-rule formalization remain future work.

## 8. Executable evidence

`tests/test_evaluator_parity.py` now includes trace-level comparisons. It repeatedly applies the small-step `step` function, records intermediate expressions, checks inferred-type preservation at every recorded ordinary transition, and compares the terminal observable result with the recursive evaluator.

The current trace tests include arithmetic, nested expressions, `Attempt`, and `MatchResult`, with both successful and zero-denominator environments.

These tests support the theorem's implementation assumptions for selected cases; they do not prove the theorem. In particular, the current `Attempt` transition performs internal multi-step evaluation and should be expanded into explicit machine states before claiming a fully small-step implementation.

## 9. Remaining proof and implementation obligations

1. Formalize every transition and terminal rule independently of Python exceptions.
2. Prove the substitution lemma for all expression constructors and nested binders.
3. Make `Attempt` an explicit machine construct rather than an internal call to `evaluate`.
4. Prove determinism and progress for the extended terminal transition system.
5. Mechanize Theorems 1 and 2 (for example, in Lean, Coq, or another proof assistant).
6. Expand trace generation across every AST constructor and primitive rule.

**Conclusion:** we now have a precise candidate simulation relation, a conditional trace-invariance theorem, and an adequacy proof sketch. The implementation has finite trace evidence, but general machine-checked conformance is not yet established.
