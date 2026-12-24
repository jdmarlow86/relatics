

### Direct result-producing interpreter — finite prototype

**Implementation:** `src/relatica_outcomes.py`; tests in `tests/test_direct_outcomes.py`.

- [x] Add an explicit runtime Outcome carrying either a value or a declared FailureValue.
- [x] Return division and declared function failures as data rather than evaluator exceptions.
- [x] Propagate failures through arithmetic without evaluating later operands.
- [x] Implement Attempt as a conversion from a declared failure into a typed Result value.
- [x] Implement MatchResult using branch-local success bindings and selected-branch evaluation.
- [x] Keep static typing errors, missing implementations, and runtime contract violations distinct from declared failures.
- [ ] Replace the legacy exception-mediated evaluator or unify both evaluators behind one primitive outcome interface.
- [ ] Complete effect declarations and verify every runtime failure is covered by its signature.
- [ ] Align recursive direct evaluation with the formal small-step transition semantics.
- [ ] Add simulation/conformance proofs or mechanized checks against the abstract semantics.

**Status:** A separate direct outcome evaluator is implemented as a finite prototype. It is not yet a verified realization of the formal small-step semantics, and the legacy evaluator remains available.
