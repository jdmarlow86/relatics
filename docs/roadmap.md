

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


### Shared primitive semantics and evaluator convergence

**Implementation:** `src/relatica_primitives.py`; parity tests in `tests/test_evaluator_parity.py`.

- [x] Centralize binary arithmetic execution behind `PrimitiveOutcome`.
- [x] Centralize registered function execution behind the same contract.
- [x] Enforce signature-declared failure effects at the shared primitive boundary.
- [x] Route the small-step evaluator through shared primitive execution.
- [x] Route the recursive outcome evaluator through shared primitive execution.
- [x] Add cross-evaluator parity tests for representative success, failure, and recovery cases.
- [ ] Give both evaluator APIs the same public evaluation-result type.
- [ ] Expand parity testing to generated/wide AST coverage and every primitive rule.
- [ ] Prove or mechanize a simulation relation between recursive evaluation, small-step transitions, and the formal semantics.

**Status:** Primitive semantics are shared. Evaluator control flow and public failure APIs remain distinct by design for now; full evaluator equivalence is not established.


### Unified public evaluator API and systematic equivalence

**Implementation:** `src/relatica_evaluation_result.py`, `src/relatica_interpreter.py`, `src/relatica_outcomes.py`; tests in `tests/test_evaluator_parity.py`; overview in `docs/evaluator-architecture.md`.

- [x] Define one public `EvaluationResult[T]` with success and declared-failure cases.
- [x] Distinguish outer evaluation failure from the language-level `ResultValue` created by `Attempt`.
- [x] Expose the same `evaluate_result` API shape from both execution strategies.
- [x] Preserve static errors and implementation/contract defects as exceptions.
- [x] Retain compatibility entry points while directing new callers to the shared API.
- [x] Expand parity testing with a deterministic bounded family of nested typed expressions.
- [ ] Add grammar-generated/property-based coverage for every AST constructor and primitive signature rule.
- [ ] Compare complete small-step traces with recursive evaluation outcomes.
- [ ] Prove or mechanize a simulation theorem establishing observable equivalence.

**Status:** Shared public result contract and selected finite parity tests are implemented. General equivalence remains unproved.


### Cross-semantics simulation and adequacy

**Specification:** `docs/simulation-theorem.md`; trace checks in `tests/test_evaluator_parity.py`.

- [x] Define observable outcomes and distinguish declared failures from host contract defects.
- [x] Define an outcome-indexed relation between residual small-step configurations and recursive results.
- [x] State the local transition-invariance obligation.
- [x] State the closed-value substitution lemma needed by MatchResult.
- [x] Write conditional trace-invariance and terminating-execution adequacy proof sketches.
- [x] Add finite trace-level comparison and per-transition inferred-type checks.
- [ ] Normalize success and failure as explicit executable terminal transitions.
- [ ] Expand Attempt into explicit machine states.
- [ ] Complete a rule-by-rule proof, including determinism, progress, and preservation.
- [ ] Mechanize the simulation and adequacy theorems.

**Status:** Formal relation and conditional paper proof sketches are documented; selected trace tests pass (102 tests). General or machine-checked equivalence is not established.


### Explicit abstract machine, terminal states, and progress

**Implementation:** `src/relatica_machine.py`; tests in `tests/test_explicit_machine.py`; specification in `docs/explicit-machine.md`.

- [x] Introduce explicit `MachineRunning`, `MachineDone`, and `MachineFailed` states.
- [x] Add continuation frames for arithmetic, function application, Attempt, and MatchResult.
- [x] Implement Attempt capture through an explicit continuation frame rather than recursively calling the legacy evaluator.
- [x] Propagate declared failures through ordinary frames and capture at the nearest Attempt.
- [x] Scope MatchResult success bindings and restore both context and environment.
- [x] Enforce finite runtime quantities and shared primitive contracts.
- [x] Add tests for explicit terminals, Attempt success/failure, MatchResult, scope, and deterministic stepping.
- [x] State determinism and progress theorems under a well-formed machine-state invariant.
- [ ] Encode and validate continuation-stack typing invariants.
- [ ] Prove machine preservation and complete the rule-by-rule progress proof.
- [ ] Re-establish simulation/adequacy for the explicit machine.
- [ ] Mechanize the formal properties.

**Status:** The finite executable machine and 110-test CI suite are implemented. Determinism and progress are documented as paper proofs under explicit well-formedness assumptions; general machine-checked proofs remain open.


### Continuation typing and machine preservation

**Implementation:** `validate_machine_state` and `machine_typing_judgment` in `src/relatica_machine.py`; tests in `tests/test_continuation_typing.py`; specification appended to `docs/explicit-machine.md`.

- [x] Define a machine-level typing judgment for control plus continuation stack.
- [x] Check top-frame input compatibility and adjacent continuation input/output compatibility.
- [x] Check runtime environment bindings against active context.
- [x] Validate Result values and declared failure codes in typed positions.
- [x] Preserve function-expression metadata and MatchResult branch restoration metadata.
- [x] Validate machine typing before each ordinary transition.
- [x] Add trace tests for arithmetic, Attempt, MatchResult, unhandled failures, and malformed control/frame combinations.
- [ ] Replace executable frame contracts with inductive formal typing rules.
- [ ] Prove primitive preservation from signature and implementation contracts.
- [ ] Complete the rule-by-rule machine preservation proof.
- [ ] Re-establish progress from the formal machine-typing judgment.
- [ ] Reconnect the explicit machine to recursive evaluation with a simulation proof.
- [ ] Mechanize the judgments and proofs.

**Status:** The runtime validator and representative preservation traces pass in CI (117 tests). The preservation theorem is documented as a conditional proof strategy, not yet a completed formal proof.


### Formal continuation typing rules

**Implementation:** `ContinuationType` and `infer_continuation_type` in `src/relatica_machine.py`; tests in `tests/test_continuation_rules.py`; formal rules in `docs/explicit-machine.md`.

- [x] Define continuation input/output judgment `K : A => B`.
- [x] Define empty-stack identity and sequential composition rules.
- [x] Specify binary-left, binary-right, function, Attempt, MatchResult, and restoration frame rules.
- [x] Separate normal-value flow from declared-failure propagation and Attempt capture.
- [x] Implement compositional stack-contract inference.
- [x] Test each frame contract and stack composition, including invalid composition.
- [ ] Make propagated failure effects a first-class component of continuation contracts.
- [ ] Prove frame-contract soundness for all constructors.
- [ ] Complete machine preservation from the inductive rules.
- [ ] Prove progress and re-establish evaluator simulation using the refined judgment.
- [ ] Mechanize the formal properties.

**Status:** Formal continuation rules and executable correspondence checks are added. The rules are a specification and the tests are finite evidence; a general soundness/preservation proof remains open.


### Combined continuation value-and-effect contracts

**Implementation:** `FailureEffect`, `EffectContinuationType`, and `infer_effect_continuation_type` in `src/relatica_machine.py`; `possible_errors` in `src/relatica_static_types.py`; tests in `tests/test_continuation_rules.py`; specification in `docs/explicit-machine.md`.

- [x] Extend continuation contracts with input and escaping failure sets.
- [x] Model per-frame admitted, captured, and generated failures.
- [x] Make Attempt consume admitted failures into its Result value.
- [x] Make MatchResult propagate branch effects rather than Result scrutinee alternatives.
- [x] Compose effect transformers in execution order.
- [x] Integrate combined contract validation into machine-state validation.
- [x] Add regression tests for Attempt capture, binary generated effects, MatchResult branch effects, and combined stack inference.
- [ ] Prove primitive effect soundness against runtime implementations.
- [ ] Prove effect preservation for every machine transition.
- [ ] Refine effects with path-sensitive information where useful.
- [ ] Complete combined value/effect progress and preservation theorems.
- [ ] Re-establish simulation/adequacy and mechanize the results.

**Status:** Combined value/effect contracts and finite regression tests are implemented. The effect analysis is signature-derived and conservative; universal soundness and preservation proofs remain open.


### Primitive effect soundness

**Implementation:** primitive boundary enforcement in `src/relatica_primitives.py`; finite evidence in `tests/test_primitive_effect_soundness.py`; theorem and trust boundary in `docs/explicit-machine.md`.

- [x] State primitive effect soundness relative to a validated signature.
- [x] Validate finite, correctly typed primitive inputs.
- [x] Validate finite, correctly typed successful binary results.
- [x] Validate finite, correctly typed successful function results.
- [x] Reject undeclared structured function failures.
- [x] Keep unrelated host exceptions and implementation defects outside language failure effects.
- [x] Test every currently declared operator rule with representative finite success and failure inputs.
- [x] Test custom function failure and result contract violations.
- [ ] Prove arithmetic exception coverage for the selected host/runtime semantics.
- [ ] Make function implementation effect declarations auditable or restrict arbitrary host callables.
- [ ] Prove expression-level effect soundness by structural induction.
- [ ] Prove machine continuation effect preservation using primitive soundness.
- [ ] Mechanize the proof.

**Status:** Runtime enforcement and finite regression evidence are implemented. The theorem is conditional on the primitive implementation and host arithmetic assumptions; universal mathematical and machine-checked proofs remain open.


### Expression-level effect soundness

**Implementation:** `possible_errors` in `src/relatica_static_types.py`; regression evidence in `tests/test_expression_effect_soundness.py`; theorem in `docs/explicit-machine.md`.

- [x] State expression-level effect soundness relative to a validated signature and consistent runtime environment.
- [x] Give structural proof cases for literals, variables, arithmetic, function application, Attempt, and MatchResult.
- [x] Include failures arising while evaluating a MatchResult scrutinee, before branch selection.
- [x] Require unique declared Add/Subtract rules during static inference, matching primitive execution.
- [x] Add finite regression tests for constructor coverage and effect composition.
- [ ] Prove the induction against a fully formal operational semantics.
- [ ] Prove effect preservation for every explicit-machine transition using the expression theorem.
- [ ] Mechanize primitive and expression effect soundness.

**Status:** Structural paper proof and finite regression tests are added. The theorem remains conditional on primitive effect soundness and evaluator/semantics correspondence; it is not machine-checked.

### Continuation effect preservation

**Implementation:** Combined continuation contracts in `src/relatica_machine.py`; trace tests in `tests/test_continuation_rules.py`; theorem in `docs/explicit-machine.md`.

- [x] State a machine judgment combining current control, final value type, continuation stack, and escaping failure effects.
- [x] Specify conditional preservation cases for expression decomposition, value delivery, Attempt capture, MatchResult branch selection, context restoration, failure unwinding, and terminal transitions.
- [x] Connect the proof cases to primitive and expression-level effect soundness.
- [x] Add per-transition trace tests for binary success/failure, function application, Attempt capture, MatchResult branches, and restoration.
- [ ] Complete a derivation-level proof against a fully formal operational semantics.
- [ ] Mechanize the typing/effect judgments and preservation theorem.
- [ ] Re-establish progress and evaluator simulation from the combined machine judgment.

**Status:** Conditional frame-by-frame paper proof and finite trace evidence are documented. The theorem is not machine-checked and depends on primitive/expression soundness and faithful correspondence between the Python machine and the formal transition system.

### Combined machine preservation and progress

**Implementation evidence:** `tests/test_machine_preservation_progress.py`; machine validator and transition semantics in `src/relatica_machine.py`; theorem in `docs/explicit-machine.md`.

- [x] State a combined configuration judgment carrying expected normal result type and escaping failure bound.
- [x] State machine preservation for running successors and typed terminal success/failure outcomes.
- [x] Give transition-case arguments for literals, variables, arithmetic, functions, Attempt, MatchResult, restoration, failure unwinding, and terminals.
- [x] Revisit progress using the same combined judgment, including ordinary value delivery, failure propagation/capture, and exhaustive Result matching.
- [x] State determinism from unique decomposition, unique handlers, and the top-frame rule.
- [x] Add finite tests checking invariant validity at every transition, terminal result/failure bounds, Attempt capture, MatchResult branches, and non-stuttering deterministic progress.
- [ ] Replace executable validation helpers with inductive formal configuration and frame typing judgments.
- [ ] Prove all cases in a fully specified operational semantics and mechanize preservation/progress.
- [ ] Re-establish recursive evaluator simulation and adequacy from the strengthened judgment.

**Status:** Conditional paper theorems and finite regression evidence are documented. Universal preservation/progress remain unmechanized and depend on primitive/expression soundness and faithful correspondence between the reference Python machine and the formal transition rules.

### Explicit machine determinism and recursive simulation

**Implementation evidence:** `src/relatica_machine.py`; finite regression tests in `tests/test_machine_simulation.py`; specifications in `docs/explicit-machine.md` and `docs/simulation-theorem.md`.

- [x] State machine determinism under a fixed signature, environment, function registry, and deterministic primitive implementations.
- [x] Prove by control/frame cases that each well-formed state selects at most one transition.
- [x] Define a continuation-aware observation of a whole machine configuration, not just its active control expression.
- [x] State local simulation: one machine transition preserves the recursive observable outcome.
- [x] Cover binary evaluation order, shared primitive contraction, function application, explicit Attempt capture, MatchResult scope, restoration, and failure unwinding.
- [x] State terminating machine adequacy and the converse under progress and termination assumptions.
- [x] Add finite tests for repeated-step determinism and machine/recursive outcome parity across representative and bounded nested expressions.
- [ ] Prove the compositional continuation observation and every local simulation case in a formal derivation.
- [ ] Expand systematic grammar/property-based coverage to every AST constructor and primitive signature rule.
- [ ] Prove termination for the language's primitive/function domain, or explicitly restrict the theorem to terminating computations.
- [ ] Mechanize determinism, simulation, and adequacy in a proof assistant.

**Status:** Conditional paper proof arguments and finite executable evidence are added. Determinism excludes arbitrary impure/nondeterministic host callables. Simulation is defined over the whole continuation configuration; general local simulation and termination remain unmechanized.

### Normalized operational semantics and explicit terminal transitions

**Implementation:** `machine_trace` and `machine_evaluate` in `src/relatica_machine.py`; tests in `tests/test_machine_simulation.py`; unified rules in `docs/explicit-machine.md`; terminal simulation cases in `docs/simulation-theorem.md`.

- [x] Specify explicit successful quantity terminal delivery.
- [x] Specify explicit successful Result terminal delivery.
- [x] Specify explicit declared-failure terminal delivery bounded by the original effect set.
- [x] Specify terminal absorption.
- [x] Expose a complete executable machine trace including the terminal state.
- [x] Derive the public machine evaluation outcome from the terminal trace state.
- [x] Specify one normalized transition relation covering decomposition, all continuation frames, failure propagation, restoration, and terminal delivery.
- [x] Align preservation, progress, determinism, and simulation statements to the same relation.
- [ ] Replace the executable state validator with inductive configuration/control/frame typing rules.
- [ ] Prove every normalized transition rule preserves the combined judgment and satisfies progress/determinism.
- [ ] Prove local simulation rule-by-rule against the recursive evaluator and mechanize the metatheory.

**Status:** Explicit terminal delivery is exposed in traces and documented in the unified operational semantics. Finite executable evidence is being added; the universal metatheory remains a conditional paper proof until formally derived/mechanized.

### Graded convolution and semantic quotient algebra — unital ring milestone

**Formal implementation:** `Relatica/Semantics.lean`; detailed proof record: `docs/graded-algebra.md`.

- [x] Establish finite-fold permutation invariance, zero-term elimination, finite extensibility, and nested-fold flattening.
- [x] Prove finite convolution associativity by comparing common finite triple enumerations and homogeneous summands.
- [x] Prove representative-level left and right convolution distributivity.
- [x] Lift associativity and both distributive laws to the semantic quotient.
- [x] Package the general quotient construction as a non-unital ring.
- [x] Add optional unital grading and unital homogeneous-family interfaces without imposing identity requirements on existing non-unital families.
- [x] Derive homogeneous zero-annihilation laws from additive cancellation and distributivity.
- [x] Construct the finite-support identity representative at the distinguished identity grade.
- [x] Prove its left and right action on every homogeneous component and lift these to direct-sum equivalence.
- [x] Lift the two identity laws to the semantic quotient.
- [x] Package the quotient as a unital ring when the optional unital structures are supplied.

**Status:** The full unital quotient-ring construction is Lean-checked. GitHub Actions completed successfully for both `Relatica Lean proofs` and `Relatica Python tests` on the final implementation commit `77aaa14d4221e383b58e802110b13de4fccbd87e`. The general graded-family theory remains non-unital unless its optional unital extensions are provided. Multiplicative commutativity and field structure are not claimed.
