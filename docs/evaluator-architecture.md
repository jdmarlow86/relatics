# Unified Evaluator API and Equivalence Testing

**Status:** Shared public result contract implemented; finite cross-evaluator tests in progress. This document distinguishes implementation evidence from formal proof.

## 1. Shared public result

Both execution strategies expose:

`EvaluationResult[T]`

with exactly one of:

- `value: T` — successful evaluation; or
- `failure: FailureValue(code, message)` — a declared language-level computational failure.

The invariant is:

$$
(\text{value} \neq \varnothing) \oplus (\text{failure} \neq \varnothing)
$$

The public types live in `src/relatica_evaluation_result.py`.

A language-level `ResultValue` is distinct from the outer evaluation result. `Attempt(e)` converts a declared failure of `e` into a successful evaluation whose value is a failed `ResultValue`. The outer `EvaluationResult` describes whether evaluation itself completed according to the language's declared semantics.

## 2. Public entry points

- `src.relatica_interpreter.evaluate_result`: small-step evaluator adapter.
- `src.relatica_outcomes.evaluate_result`: recursive evaluator.
- `src.relatica_outcomes.evaluate_outcome`: compatibility alias for the recursive entry point.

Both return the same `EvaluationResult` class.

Static type errors, invalid runtime environments, missing implementations, and primitive contract violations remain host-level exceptions. They are not reclassified as declared language failures. The small-step adapter only converts an `EvaluationError` to a language failure when its code appears in the signature's declared failure kinds.

The older small-step `evaluate` function remains available for compatibility with the original tests and clients. It is a lower-level compatibility API; new callers should use `evaluate_result`.

## 3. Observable equivalence

For an expression (e), static context (Gamma), runtime environment (ho), and signature (Sigma), define the observable result projection:

$$
\operatorname{Obs}(E(e,\Gamma,\rho,\Sigma))
$$

It preserves:
- success versus declared failure;
- the returned quantity's numeric value, dimension, and semantic kind;
- Result success/failure state, error code, and message;
- declared failure code and message.

For the tested subset, the target property is:

$$
\operatorname{Obs}(E_{\text{small}}(e,\Gamma,\rho,\Sigma))
=
\operatorname{Obs}(E_{\text{recursive}}(e,\Gamma,\rho,\Sigma)).
$$

Floating-point quantities are compared with a numerical tolerance, while dimensions and semantic quantity kinds are compared exactly.

## 4. Finite test evidence

`tests/test_evaluator_parity.py` checks:
- successful arithmetic;
- `Attempt` around division by zero;
- unhandled declared failure;
- `MatchResult` recovery;
- consistency with static type inference;
- a deterministic bounded family of nested Angle expressions;
- equality of the public failure result for a zero denominator.

These are finite tests, not a proof for all expressions. The generated family is deliberately deterministic and bounded; it is not random fuzzing and does not cover every AST constructor or custom primitive.

## 5. Remaining obligations

1. Extend equivalence coverage to every expression constructor, every primitive rule, custom runtime functions, and nested failure/recovery combinations.
2. Add property-based or grammar-generated well-typed expressions with reproducible seeds and bounded depth.
3. Compare small-step traces with recursive outcomes, not only final results.
4. Formalize a simulation relation and prove that each small-step transition preserves the recursive evaluator's observable result.
5. Decide whether the compatibility `evaluate` API should eventually be deprecated.

**Current conclusion:** the two evaluators now share a public result type and primitive semantics. Selected finite cases agree. General semantic equivalence has not been established.
