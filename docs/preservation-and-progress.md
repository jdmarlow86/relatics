

## 11. Direct evaluator conformance status

A separate direct result-producing evaluator is now available in `src/relatica_outcomes.py`. It evaluates the current finite AST recursively and returns an explicit `Outcome` containing either a runtime value or a declared `FailureValue`. `Attempt` converts a declared failure into a Result value, while arithmetic and function evaluation propagate failures directly. `MatchResult` selects and evaluates only the chosen branch.

The evaluator checks runtime environments, inferred result types, and declared failure effects. Static errors, missing runtime implementations, and contract mismatches remain host-level contract exceptions rather than being reclassified as mathematical failures.

This is a meaningful implementation step, but it is not yet a conformance proof for the operational semantics in Sections 6–8. In particular, it is a recursive big-step evaluator rather than the specified small-step machine; the legacy small-step evaluator remains unchanged. The next work should define a single primitive outcome interface shared by both evaluators, complete effect declarations for every executable primitive, and test a step-by-step simulation relation between implementation execution and the abstract transition rules.
