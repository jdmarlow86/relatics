# Explicit Abstract Machine

**Status:** Finite executable machine implemented. Explicit success/failure terminal states and continuation-based Attempt capture are tested. Determinism and progress have initial executable checks; general formal theorems remain conditional and unproved.

## 1. Machine states

A machine configuration is:

[
M=langle c,kappa,Gamma,ho,Sigmaangle
]

where:
- (c) is the current control (expression, quantity, Result value, or declared failure);
- (kappa) is a continuation stack;
- (Gamma) is the current typing context;
- (ho) is the runtime environment;
- (Sigma) is the validated language signature.

Terminal states are explicit:

[
operatorname{Done}(v)
qquad
operatorname{Failed}(f)
]

The executable forms are `MachineDone` and `MachineFailed`. A nonterminal state is `MachineRunning`.

Host-level contract defects (ill-typed input, missing runtime values, missing implementations, invalid primitive results) remain exceptions. They are not converted into `MachineFailed`.

## 2. Continuation frames

The finite machine uses frames for:
- left and right binary operands;
- function arguments;
- Attempt capture;
- MatchResult selection;
- restoration of the prior context and environment after a successful MatchResult branch.

The stack encodes the evaluation context. The machine evaluates left-to-right and call-by-value.

## 3. Explicit Attempt semantics

For a declared failure (f), the abstract behavior is:

[
rac{
langle e,kappa::operatorname{AttemptFrame},Gamma,hoangle
longrightarrow
langle f,kappa::operatorname{AttemptFrame},Gamma,hoangle
}{
langle f,kappa::operatorname{AttemptFrame},Gamma,hoangle
longrightarrow
langle operatorname{ResultFailure}(f),kappa,Gamma,hoangle
}
]

In the implementation, entering `Attempt(e)` pushes an `AttemptFrame`; the operand is evaluated by ordinary machine transitions. When a declared `FailureValue` reaches that frame, it is converted into a failed language-level `ResultValue`. A successful quantity is similarly wrapped as a successful `ResultValue`.

No recursive call to the legacy `evaluate` function is used for Attempt execution.

## 4. Failure propagation

A declared failure unwinds ordinary continuation frames without evaluating later operands. It is captured only when an `AttemptFrame` is encountered. If no Attempt frame remains, the machine enters `MachineFailed(f)`.

This separates:
- language-level declared failure, which is a machine outcome;
- host-level contract defect, which remains an exception.

## 5. MatchResult scope

On a successful Result, the machine binds the success quantity in a branch-local environment and context. A restoration frame reinstates both after the selected branch finishes. This avoids leaking the branch binding into the surrounding evaluation.

Failure branches use the original environment and context.

## 6. Determinism and progress

For a well-formed running machine state, the intended properties are:

**Determinism**

[
M	o M_1land M	o M_2implies M_1=M_2.
]

**Progress**

[
M	ext{ is well formed}
implies
M	ext{ is terminal}lorexists M'.,M	o M'.
]

The implementation chooses one transition by ordered pattern matching on the control and top continuation frame. Tests check repeatability of a successor and that representative well-formed traces do not get stuck.

These executable checks are evidence for the finite cases tested, not a proof for every possible machine state. A formal progress theorem requires a typing judgment for continuation stacks, not merely a typing judgment for the current expression.

## 7. Executable API

Implementation: `src/relatica_machine.py`.

- `machine_start` validates the expression and runtime environment and creates the initial state.
- `machine_step` performs one transition, returning a new running or terminal state.
- `machine_evaluate` runs the machine to termination and returns the shared `EvaluationResult`.

The machine enforces finite runtime quantities, uses the shared primitive contracts, and has a configurable transition bound.

## 8. Tests

`tests/test_explicit_machine.py` covers:
- explicit successful terminal state;
- explicit unhandled declared-failure terminal state;
- Attempt failure capture through an actual continuation frame;
- Attempt success wrapping;
- MatchResult success and failure branches;
- branch-local binding scope;
- shared public EvaluationResult;
- deterministic repeated transition.

The latest completed CI run before the final finite-input validation adjustment passed the suite. The final commit's CI run is being checked separately.

## 9. Remaining formal obligations

1. Define a typing judgment for machine configurations and continuation stacks.
2. Prove each machine transition preserves that judgment.
3. Prove determinism by exhaustive cases on control and continuation.
4. Prove progress: every well-typed running state is either terminal or has a successor.
5. Prove failure-unwinding correctness and Attempt capture.
6. Re-establish simulation/adequacy for the explicit machine, replacing the earlier macro-step account.
7. Mechanize the proofs when the transition system stabilizes.

**Conclusion:** the executable architecture now has explicit terminal states and explicit Attempt continuation behavior. Determinism and progress have finite implementation checks; the universal formal theorems remain open.
