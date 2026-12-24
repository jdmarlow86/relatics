

## 10. Direct result-producing evaluator prototype

A second evaluator entry point is implemented in `src/relatica_outcomes.py`. Its public operation, `evaluate_outcome`, returns an explicit `Outcome` containing exactly one of:

- a successful runtime value; or
- a `FailureValue(code, message)`.

Declared primitive failures are returned as data. Arithmetic and function evaluation propagate an existing failure without evaluating later operands. `Attempt(e)` converts a declared failure into a successful outer evaluation containing a failed `ResultValue`; successful inner evaluation becomes a successful `ResultValue`.

`MatchResult` evaluates only the scrutinee and selected branch. The success binding is introduced into a branch-local context and environment. Static typing is performed before evaluation.

### Contract boundary

Static type errors, missing runtime implementations, invalid runtime environments, and primitive results whose type disagrees with the signature remain `StaticTypeError` or `InterpreterContractError`. They are not silently converted into declared mathematical failures.

Operator and function runtime failures are checked against the applicable signature rule before being returned. The finite prototype currently treats add/subtract as total over finite values; multiply/divide and registered functions must declare the effects they can return. Runtime functions may return either a Quantity or an explicit Outcome.

### Important limitations

- The earlier `relatica_interpreter.py` remains as a legacy small-step evaluator and still uses exception-mediated capture. The new direct evaluator is a separate reference path; it has not replaced the legacy evaluator.
- The direct evaluator is recursive big-step evaluation, not yet a small-step transition implementation of the formal operational semantics.
- Host arithmetic exceptions are still translated at the primitive boundary into declared outcomes. They are not used as the language's result representation or caught indiscriminately.
- The runtime implementation and the paper semantics have not yet been mechanically proved equivalent.
- Full coverage of numeric overflow, all built-ins, nested results, and every expression constructor remains a conformance obligation.


## 11. Shared primitive outcome contract and evaluator convergence

The primitive execution layer is now centralized in `src/relatica_primitives.py`. Its `apply_binary` and `apply_function` operations return `PrimitiveOutcome`, containing either a `Quantity` or a declared `FailureValue`. It validates the applicable signature rule and rejects undeclared effects or result-contract violations.

Both evaluator strategies now call this shared primitive layer:

- `relatica_interpreter.py`: small-step evaluator. It adapts a primitive failure into its existing `EvaluationError` boundary so that the current small-step transition API remains compatible.
- `relatica_outcomes.py`: recursive evaluator. It adapts the same primitive failure into its explicit `Outcome` value.

Thus primitive arithmetic and registered function behavior have one implementation, while evaluation control flow remains strategy-specific.

Cross-evaluator parity tests are in `tests/test_evaluator_parity.py`. They compare successful arithmetic, attempted failures, unhandled failure codes, recovery branches, and static type judgments.

### Remaining convergence work

This is shared primitive semantics, not yet a single unified evaluator API. The small-step evaluator still exposes exceptions at its public failure boundary, whereas the recursive evaluator exposes `Outcome`. A future compatibility-breaking milestone may make both expose one common evaluation result type.

The parity suite covers selected representative expressions, not all ASTs. The recursive evaluator also remains big-step, and no formal simulation theorem has yet been proved between either implementation and the abstract small-step semantics.


## 12. Shared public evaluation result

Both public evaluator entry points now return the same `EvaluationResult[T]` type from `src/relatica_evaluation_result.py`:

- `src.relatica_interpreter.evaluate_result` — small-step strategy.
- `src.relatica_outcomes.evaluate_result` — recursive strategy.

The older recursive name `evaluate_outcome` remains as a compatibility alias. The original small-step `evaluate` remains available for existing callers and tests, but new clients should use `evaluate_result`.

The outer evaluation result is distinct from the language-level `ResultValue` created by `Attempt`. A declared failure is an outer `EvaluationResult.failure`; a failure deliberately captured by `Attempt` is an outer success whose value is a failed `ResultValue`.

The small-step adapter maps only errors whose codes are declared in the signature's failure kinds into `EvaluationResult.failure`. Static errors and runtime contract defects remain exceptions.

See `docs/evaluator-architecture.md` for the public contract, observable-equivalence definition, test evidence, and remaining proof obligations.
