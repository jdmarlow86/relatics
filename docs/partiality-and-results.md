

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
