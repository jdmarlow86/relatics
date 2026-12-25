# Explicit Abstract Machine: Terminal States, Failure Capture, and Progress

**Status:** A finite executable abstract machine is implemented in `src/relatica_machine.py`. Its terminal states and Attempt continuation are explicit. A focused test suite passes. The determinism and progress results below are stated for well-formed machine states; they are not yet machine-checked proofs.

## 1. Machine configurations

The machine uses an expression/value control, a lexical environment, a static context, a validated signature, a runtime function registry, an expected result type, and a continuation stack:

\[
M=\langle c,\Gamma,\rho,\Sigma,F,K,\tau\rangle.
\]

- \(c\): current expression, runtime quantity, Result value, or declared failure.
- \(\Gamma\): static type context.
- \(\rho\): runtime environment.
- \(\Sigma\): quantity and failure signature.
- \(F\): registered runtime functions.
- \(K\): continuation stack.
- \(\tau\): expected type of the complete expression.

The Python representation is `MachineRunning`.

## 2. Explicit terminal states

The machine has three disjoint state constructors:

\[
\operatorname{Running}(M),\qquad
\operatorname{Done}(v),\qquad
\operatorname{Failed}(f).
\]

`MachineDone(value)` represents successful termination. `MachineFailed(failure)` represents a declared language-level failure. Neither is encoded as `None` or a Python exception.

Host-level defects—ill-typed expressions, invalid environments, missing runtime functions, and primitive contract violations—remain exceptions. They are not transitions to `MachineFailed`.

Terminal states are absorbing under `machine_step`: stepping either terminal state returns it unchanged.

## 3. Continuation frames and deterministic evaluation order

The continuation stack represents the unique left-to-right evaluation context:

- `BinaryLeftFrame`: evaluate the left operand, then begin the right.
- `BinaryRightFrame`: retain the left quantity while evaluating the right.
- `FunctionArgumentFrame`: apply a registered function after its argument evaluates.
- `AttemptFrame`: capture a declared failure or wrap a successful quantity.
- `MatchResultFrame`: select the success or failure branch.
- `RestoreContextFrame`: restore the lexical context and environment after the success branch.

Each expression constructor has one decomposition rule. Once operands are values, the machine calls the shared primitive contract exactly once.

## 4. Explicit Attempt semantics

For an expression \(e\) whose inferred type is a quantity type, `Attempt(e)` pushes an `AttemptFrame` and evaluates \(e\) through ordinary machine transitions.

On success:

\[
\langle q,\operatorname{AttemptFrame}(\tau)::K\rangle
\longrightarrow
\langle \operatorname{ResultSuccess}(q),K\rangle.
\]

On a declared failure \(f\):

\[
\langle \operatorname{Failure}(f),
\operatorname{AttemptFrame}(\tau)::K\rangle
\longrightarrow
\langle \operatorname{ResultFailure}(f),K\rangle
\]

provided \(f\) is among the statically declared effects of the attempted expression. Otherwise the evaluator reports a host-level contract defect.

Failures unwind ordinary frames unchanged until the nearest enclosing Attempt frame captures them. This gives nested Attempt expressions nearest-handler behavior.

Unlike the former implementation, the machine never calls the legacy `evaluate` function to complete an Attempt operand. Its operand is evaluated through ordinary machine transitions.

## 5. MatchResult scope

On a successful Result, the machine binds the contained quantity in a branch-local environment and context. A `RestoreContextFrame` restores both after the branch finishes, including when a declared failure propagates out of it.

On a failed Result, the machine selects the matching failure handler or default branch. A failure not handled by MatchResult continues unwinding.

The environment is copied when the branch binding is introduced; the caller's environment is not mutated.

## 6. Determinism theorem

**Theorem (determinism, well-formed states).** For every well-formed running state \(M\), there is at most one successor state \(M'\) such that:

\[
M\longrightarrow M'.
\]

**Argument.** The control constructors are disjoint. For expression controls, exactly one constructor-specific decomposition clause applies. For runtime values or failures, the continuation stack has a unique top frame, and the control/frame pair selects one clause. Binary operator and function execution delegate to shared primitive operations whose signature lookup requires exactly one applicable rule. Terminal states have no outgoing computational transition (the executable API returns them unchanged). Thus no state has two distinct successors. \(\square\)

This assumes signature validation, a well-formed continuation stack, and deterministic runtime function implementations. It establishes at-most-one successor, not existence of a successor for malformed states.

## 7. Progress theorem

A well-formed running state satisfies:

1. Its initial expression has a typing derivation under \(\Gamma,\Sigma\).
2. Every runtime quantity in \(\rho\) has the type declared by \(\Gamma\).
3. Every continuation frame matches the pending control/result type.
4. Every declared failure is drawn from \(\Sigma\)'s failure registry and is permitted by the active Attempt frame when captured.
5. Every primitive/function frame has exactly one applicable signature rule and implementation.

**Theorem (machine progress).** If \(M\) is well-formed and running, then exactly one of the following holds:

- \(M\) has a unique next computational transition to another running state;
- \(M\) has a unique next transition to \(\operatorname{Done}(v)\);
- \(M\) has a unique next transition to \(\operatorname{Failed}(f)\).

**Argument by control/frame cases.**

- A literal, variable, Result literal, arithmetic expression, function application, Attempt, or MatchResult has its corresponding decomposition/lookup rule.
- A quantity with an empty continuation stack becomes Done after its final type check.
- A Result value with an empty stack becomes Done after its Result type check.
- A declared failure with an empty stack becomes Failed.
- A value with a nonempty stack is consumed by the unique matching continuation frame.
- A declared failure with a nonempty stack is captured by Attempt, restores a branch scope, or propagates through the unique ordinary frame.

Well-formedness excludes mismatched control/frame pairs and missing primitive implementations. Thus each case has a successor, and determinism makes it unique. \(\square\)

This is a paper proof for the abstract machine's intended well-formed-state invariant. The Python type system does not yet encode that invariant as a refinement type, and the proof has not been mechanized.

## 8. Executable evidence

`tests/test_explicit_machine.py` checks successful termination, unhandled declared failure, explicit Attempt capture, Attempt success, MatchResult success/failure branches, lexical binding scope, the shared public result type, and deterministic repeated stepping.

The latest completed CI run for the machine tests reported **110 passing tests**.

These finite tests are implementation evidence, not a proof of determinism or progress for all possible machine states.

## 9. Remaining obligations

1. Encode well-formed machine-state invariants in constructors or a dedicated validator.
2. Add generated transition tests over every control/frame pairing.
3. Prove preservation for the machine's continuation-typing invariant.
4. Connect this machine's explicit transitions to the earlier evaluator simulation relation.
5. Mechanize determinism, progress, preservation, and simulation.

**Conclusion:** successful termination, declared failure, and Attempt capture are now explicit machine behavior. Determinism and progress have precise statements and paper proofs under a stated well-formedness invariant; general machine-checked verification remains future work.


---

# Continuation Typing and Machine Preservation

**Status:** An executable machine-typing validator is implemented in `src/relatica_machine.py`. It checks control/frame compatibility, adjacent continuation compatibility, runtime environment bindings, and declared failures. Trace-level tests verify that the judgment holds before every tested transition. This is finite executable evidence, not a proof for all machine states.

## 1. Why expression typing is insufficient

Ordinary expression typing establishes:

\[
\Gamma;\Sigma\vdash e:\tau.
\]

But an abstract machine contains more than an expression. It also contains pending work. A well-typed expression can be placed beside an incompatible continuation and produce an invalid machine configuration.

We therefore introduce a machine judgment.

## 2. Machine typing judgment

Write:

\[
\Gamma;\Sigma\vdash\langle c,K\rangle:\tau
\]

to mean that control (c), continuation stack (K), and expected final type (	au) form a compatible machine configuration under static context (Gamma) and signature (Sigma).

The judgment has four obligations:

1. **Control compatibility:** an expression has its inferred type; a runtime quantity has its declared dimension and semantic kind; a Result value has the value type and failure effects expected at that position.
2. **Top-frame compatibility:** the control's type is the input type expected by the top continuation frame.
3. **Stack compatibility:** each inner continuation frame produces exactly the type expected by the next outer frame.
4. **Runtime consistency:** every variable in the active context has a finite runtime quantity of exactly its declared type; every failure is declared, and any active Attempt frame admits the failure it captures.

For a continuation (K=F_1::F_2::cdots::F_n), with (F_1) the top frame, define:
- (operatorname{in}(F)): the type consumed by a frame;
- (operatorname{out}(F)): the type produced by a frame.

The stack obligation is:

\[
\operatorname{out}(F_{i+1})=\operatorname{in}(F_i)
\quad (1\le i<n).
\]

At the top:

\[
\operatorname{type}(c)=\operatorname{in}(F_1).
\]

For an empty stack, control must have the complete expression's expected type (	au).

## 3. Frame typing contracts

| Frame | Input type | Output type |
|---|---|---|
| Binary-left | Left operand type | Enclosing operator result |
| Binary-right | Right operand type | Enclosing operator result |
| Function-argument | Function argument type | Function result type |
| Attempt | Attempted quantity type | Result type with declared effects |
| MatchResult | Scrutinee Result type | Common branch type |
| RestoreContext | Branch result type | Same branch result type |

A frame stores enough syntax or type metadata to recover its input and output contracts. The function frame retains its original Apply expression; the restoration frame retains the branch result type and the prior lexical context and environment.

## 4. Executable validator

The implementation adds:

- `validate_machine_state(state)`: raises a contract error if the machine-typing invariant is violated.
- `machine_typing_judgment(state)`: returns whether the invariant holds.
- Validation at the beginning of every `machine_step`.

This validator is an executable approximation of the judgment. Python's ordinary type system does not enforce the invariant statically, and a runtime validator is not itself a proof of preservation.

The validator also checks that MatchResult restoration restores both the static context and runtime environment. This prevents a branch-local success binding from leaking after the branch returns or fails.

## 5. Preservation theorem

**Theorem (machine preservation, conditional).** If:

\[
\Gamma;\Sigma\vdash\langle c,K\rangle:\tau
\]

and the machine takes a valid transition to (M'), then (M') satisfies the corresponding machine-typing judgment. If the transition changes the active lexical context, the judgment is interpreted under that updated context.

**Proof strategy.** Induct/case-analyze on the transition rule:

- Literal and variable transitions replace an expression with a quantity of its inferred type.
- Result-literal transitions construct a Result value matching the declared Result type.
- Binary decomposition pushes a frame whose input contract matches the selected operand; the adjacent stack equation is preserved.
- Binary contraction consumes the right operand and produces the operator's statically inferred result type, using the shared primitive contract.
- Function decomposition and contraction follow the function rule's input/output types.
- Attempt pushes a frame whose input is the attempted quantity type and whose output is the inferred Result type. Success wraps a quantity of that type; a permitted declared failure becomes a Result failure with an admitted code.
- MatchResult pushes a frame expecting its Result scrutinee. Its selected branch has the common inferred result type. The success branch extends the context and environment with the same value type; restoration removes both bindings.
- Failure propagation removes an ordinary frame without changing the failure. Attempt capture converts it into a Result failure admitted by the frame.

The proof relies on the shared primitive contract returning exactly the statically declared result type or a declared failure, and on well-formed continuation frames. The current implementation and finite tests support these cases, but this case analysis has not been machine-checked. In particular, a fully formal proof still needs a precise inductive definition of frame typing and a theorem for every constructor.

## 6. Trace-level evidence

`tests/test_continuation_typing.py` checks the machine-typing judgment before each transition in representative traces:

- arithmetic;
- Attempt success and failure;
- unhandled failure;
- MatchResult success and failure branches;
- branch-scope restoration;
- rejection of a deliberately malformed control/frame pair.

The latest full CI run completed with **117 passing tests**.

These tests show that the validator accepts the selected well-typed traces and rejects the selected malformed state. They do not prove preservation for every reachable state or establish the mathematical theorem without its stated assumptions.

## 7. Remaining proof obligations

1. Define frame typing as an inductive relation rather than a runtime helper.
2. Give a formal typing rule for each continuation constructor.
3. Prove primitive preservation from the signature and implementation contracts.
4. Prove machine preservation by cases over all transition rules.
5. Prove progress from the same well-formed machine-state invariant.
6. Reconnect the explicit machine to recursive semantics with a simulation theorem.
7. Mechanize the judgments and proofs in a proof assistant.

**Conclusion:** Relatica now checks a meaningful machine-level typing invariant during execution. The next formal step is to turn the validator's contracts into inductive rules and prove preservation from those rules.


---

# Formal Continuation Typing Rules

**Status:** The continuation contracts are now expressed as compositional typing rules and mirrored by executable inference in `src/relatica_machine.py`. Unit tests cover each frame rule, composition, and rejection of incompatible stacks. These are formal specification rules and executable checks; the preservation theorem remains conditional and is not mechanized.

## 1. Continuation judgment

We write:

\[
\Gamma;\Sigma\vdash K:A\Rightarrow B
\]

to mean that continuation (K), when supplied with a normal value of type (A), produces a normal value of type (B), provided its primitive contracts are respected.

The judgment concerns normal-value flow. Declared failures are handled by separate propagation and capture rules below; they are not silently treated as ordinary values.

For an empty continuation:

\[
\frac{}{\Gamma;\Sigma\vdash\epsilon:A\Rightarrow A}
\quad(\textsc{K-Empty})
\]

For sequential continuation composition:

\[
\frac{
 \Gamma;\Sigma\vdash K_1:B\Rightarrow C
 \qquad
 \Gamma;\Sigma\vdash K_2:A\Rightarrow B
}{
 \Gamma;\Sigma\vdash K_1\circ K_2:A\Rightarrow C
}
\quad(\textsc{K-Compose})
\]

The rightmost continuation receives the current control first. Thus (K_1\circ K_2) means: execute (K_2), then pass its result to (K_1).

## 2. Frame rules

Let (e=e_1\mathbin{op}e_2), with inferred types (A,B,C) as prescribed by the unique operator rule in (Sigma).

### Binary-left frame

\[
\frac{
 \Gamma;\Sigma\vdash e_1:A
 \qquad
 \Gamma;\Sigma\vdash e_2:B
 \qquad
 \Sigma\vdash op:A\times B\to C
}{
 \Gamma;\Sigma\vdash
 \operatorname{BL}(e,e_2):A\Rightarrow C
}
\quad(\textsc{K-BinLeft})
\]

### Binary-right frame

Once the left operand has evaluated to (v_A:A):

\[
\frac{
 \Gamma;\Sigma\vdash e_2:B
 \qquad
 \Gamma;\Sigma\vdash op:A\times B\to C
 \qquad
 v_A:A
}{
 \Gamma;\Sigma\vdash
 \operatorname{BR}(e,v_A):B\Rightarrow C
}
\quad(\textsc{K-BinRight})
\]

The runtime quantity retained by the frame must have exactly the statically inferred left-operand type.

### Function-argument frame

For a uniquely declared function rule (f:A\to B):

\[
\frac{
 \Gamma;\Sigma\vdash e:A
 \qquad
 \Sigma\vdash f:A\to B
}{
 \Gamma;\Sigma\vdash
 \operatorname{Fun}(f,e):A\Rightarrow B
}
\quad(\textsc{K-Fun})
\]

### Attempt frame

For an attempted expression with value type (A) and statically inferred failure set (F):

\[
\frac{
 \Gamma;\Sigma\vdash e:A
 \qquad
 F=\operatorname{Errors}_{\Sigma}(e)
}{
 \Gamma;\Sigma\vdash
 \operatorname{Attempt}(A,F):A\Rightarrow\operatorname{Result}(A,F)
}
\quad(\textsc{K-Attempt})
\]

The failure set is part of the Result type. A failure outside (F) is a contract violation, not a successful capture.

### MatchResult frame

Suppose the scrutinee has type (\operatorname{Result}(A,F)). The success branch is typed under (\Gamma,x:A); each failure branch is typed under (\Gamma). All branches must have the same type (B):

\[
\frac{
 \Gamma;\Sigma\vdash e_r:\operatorname{Result}(A,F)
 \qquad
 \Gamma,x:A;\Sigma\vdash e_s:B
 \qquad
 \forall f\in F,\;\Gamma;\Sigma\vdash e_f:B
}{
 \Gamma;\Sigma\vdash
 \operatorname{Match}(e_r,x,e_s,\{e_f\}):\operatorname{Result}(A,F)\Rightarrow B
}
\quad(\textsc{K-Match})
\]

The premise for every (f\in F) is discharged by explicit handlers or a default branch.

### Restore-context frame

For a branch result of type (B), restoration does not change the value type:

\[
\frac{
 \Gamma' = \Gamma[x:A]
}{
 \Gamma';\Sigma\vdash
 \operatorname{Restore}(\Gamma,\rho):B\Rightarrow B
}
\quad(\textsc{K-Restore})
\]

Operationally, the frame restores the prior context and environment together. The type-level rule states that this restoration is value-type preserving; the saved environment must itself satisfy the prior context.

## 3. Failure propagation and capture

Normal-value continuation typing is supplemented by a failure judgment. Write:

\[
\Gamma;\Sigma\vdash K\dashv F
\]

when failures in set (F) may propagate through (K) without being converted into ordinary values.

Ordinary binary, function, MatchResult-branch, and restoration frames propagate a declared failure unchanged. Attempt is the boundary that captures its admitted failure set:

\[
\frac{f\in F}{
 \operatorname{Failure}(f)
 \xrightarrow{\operatorname{Attempt}(A,F)}
 \operatorname{ResultFailure}(f)
}
\quad(\textsc{K-Capture})
\]

If (f\notin F), capture is forbidden. If no enclosing Attempt frame captures a failure, it reaches the machine's explicit Failed terminal state.

This separation prevents the continuation's normal input/output types from concealing its failure behavior. A future refinement can make the propagated failure set a first-class component of the continuation contract.

## 4. Stack composition

For stack (K=F_1::\cdots::F_n), with (F_1) outermost and (F_n) next to receive control, composition is valid exactly when:

\[
\operatorname{in}(F_n)=A,
\qquad
\operatorname{out}(F_{i+1})=\operatorname{in}(F_i),
\qquad
\operatorname{out}(F_1)=B.
\]

Then:

\[
\Gamma;\Sigma\vdash K:A\Rightarrow B.
\]

The executable function `infer_continuation_type` computes this composed input/output contract and rejects any adjacent mismatch. The machine-state validator uses the same composition check.

## 5. Executable correspondence

The Python frame contracts correspond to the rules as follows:

| Formal rule | Executable frame |
|---|---|
| K-BinLeft | `BinaryLeftFrame` |
| K-BinRight | `BinaryRightFrame` |
| K-Fun | `FunctionArgumentFrame` |
| K-Attempt | `AttemptFrame` |
| K-Match | `MatchResultFrame` |
| K-Restore | `RestoreContextFrame` |
| K-Compose | `infer_continuation_type` |

The test suite `tests/test_continuation_rules.py` checks the input/output types of every frame, Attempt's exact inferred error set, successful stack composition, the empty-stack identity contract, and rejection of an incompatible frame composition.

These tests establish correspondence for the tested finite signature and expressions. They do not constitute a proof that the Python implementation realizes every derivation of the formal rules.

## 6. Preservation obligation

The next theorem is now precisely scoped:

\[
\frac{
 \Gamma;\Sigma\vdash K:A\Rightarrow B
 \qquad
 \Gamma;\Sigma\vdash c:A
 \qquad
 \langle c,K\rangle\to\langle c',K'\rangle
}{
 \Gamma';\Sigma\vdash K':A'\Rightarrow B
 \quad\text{and}\quad
 \Gamma';\Sigma\vdash c':A'
}
\]

where (\Gamma') may differ only through a well-typed lexical branch extension or its corresponding restoration. Failure transitions are proved separately using propagation and capture.

This is the target preservation schema, not yet a completed proof. The proof must establish each machine transition preserves both the current-control typing and the continuation contract, including the declared failure effects.


---

# Combined Continuation Value-and-Effect Contracts

**Status:** The executable specification now combines normal-value input/output types with signature-derived escaping failure effects. The effect calculation distinguishes failures arriving from the current subcomputation, failures captured by Attempt, and failures introduced by later work. This is an executable finite model; a general soundness theorem remains open.

## 1. Combined judgment

The continuation judgment is extended to:

\[
\Gamma;\Sigma\vdash
K:(A,F_{\mathrm{in}})\Rightarrow(B,F_{\mathrm{out}})
\]

where:
- (A): normal value type accepted by the continuation;
- (B): normal value type produced if evaluation completes normally;
- (F_{\mathrm{in}}): declared failure effects that may arrive from the current subcomputation;
- (F_{\mathrm{out}}): declared failures that may escape after the continuation executes.

The value component and effect component are checked together. A failure does not become a normal value merely because its code is declared.

## 2. Frame effect contracts

Write a frame's effect transformer as:

\[
\mathcal E_F=(I_F,H_F,G_F)
\]

where:
- (I_F): failures permitted to arrive from the frame's current subcomputation;
- (H_F): failures captured and consumed by the frame;
- (G_F): additional failures that may arise from work performed after the input value arrives.

For incoming set (F\subseteq I_F), define:

\[
\Phi_F(F)=(F\setminus H_F)\cup G_F.
\]

An incoming failure outside (I_F) is a typing/effect-contract violation.

### Binary-left

The left operand is evaluated first. Its own failures are input effects; failures from evaluating the right operand and applying the operator are generated by the frame:

\[
I_{BL}=\operatorname{Errors}(e_1)
\]
\[
H_{BL}=\varnothing
\]
\[
G_{BL}=\operatorname{Errors}(e_1\mathbin{op}e_2)
\setminus\operatorname{Errors}(e_1).
\]

### Binary-right

The left operand has already produced a value. The right operand's failures are input effects; operator failures not already attributable to that operand are generated effects:

\[
I_{BR}=\operatorname{Errors}(e_2),\quad
H_{BR}=\varnothing
\]
\[
G_{BR}=\operatorname{Errors}(e_1\mathbin{op}e_2)
\setminus\operatorname{Errors}(e_2).
\]

The retained left value is separately required to have its statically inferred type.

### Function argument

\[
I_{Fun}=\operatorname{Errors}(e),\quad H_{Fun}=\varnothing
\]
\[
G_{Fun}=\operatorname{Errors}(f(e))
\setminus\operatorname{Errors}(e).
\]

### Attempt

For (F=\operatorname{Errors}(e)), Attempt converts those failures into the Result value rather than allowing them to escape:

\[
I_{Attempt}=F,\quad H_{Attempt}=F,\quad
G_{Attempt}=\varnothing.
\]

Its normal output type is (\operatorname{Result}(A,F)). The captured failure is represented in that value's error alternative.

### MatchResult

The scrutinee is already a Result value. Its represented error alternative is not an escaping machine failure. The frame's escaping effects arise from whichever branch executes:

\[
I_{Match}=\varnothing,\quad H_{Match}=\varnothing
\]
\[
G_{Match}=\bigcup_{b\in\operatorname{Branches}(M)}
\operatorname{Errors}(b).
\]

### RestoreContext

Restoration changes neither normal value type nor failure effects:

\[
I_{Restore}=H_{Restore}=G_{Restore}=\varnothing.
\]

It restores the previous lexical context and runtime environment together.

## 3. Composition of effects

For a stack (K=F_1::\cdots::F_n), frames are stored outermost-to-innermost, so effects execute from (F_n) outward to (F_1).

Starting with the innermost input effect set:

\[
E_n=I_{F_n},
\qquad
E_{i}=\Phi_{F_i}(E_{i+1})
\quad(i=n-1,\ldots,1).
\]

Every intermediate set must be admitted by the next frame's input contract. The composed input effect is (I_{F_n}); the composed escaping effect is (E_1).

The combined stack contract is:

\[
\Gamma;\Sigma\vdash
K:(A,I_{F_n})\Rightarrow(B,E_1),
\]

provided both the normal-value contracts and all intermediate effect-admission checks compose.

## 4. Executable implementation

In `src/relatica_machine.py`:

- `FailureEffect` represents (I_F,H_F,G_F).
- `EffectContinuationType` represents the combined value and effect contract.
- `_frame_failure_effect` derives a frame's effect transformer from the expression and signature.
- `infer_effect_continuation_type` composes effects from the innermost frame outward.
- `validate_machine_state` now uses the combined contract.

In `src/relatica_static_types.py`, `possible_errors` exposes the signature-derived escaping failure set. Attempt consumes its inner failures into a Result value; MatchResult exposes branch failures rather than treating the scrutinee's Result alternatives as escaping failures.

## 5. Soundness boundary and known limitation

The effect sets are conservative syntactic possibilities derived from the current signature. They do not express path-sensitive correlations between values and failures, and the current frame metadata does not yet encode every possible effect refinement. The model also assumes that signature-declared primitive failure sets accurately cover runtime behavior.

The executable implementation checks the represented contracts. It does not yet prove that every concrete execution failure is included in the inferred set. That requires primitive effect soundness and a rule-by-rule machine effect-preservation theorem.

## 6. Tests

`tests/test_continuation_rules.py` now checks:
- Attempt consumes all admitted inner failures;
- binary-left introduces failures from later operand/operator work;
- MatchResult exposes branch failures, not captured scrutinee alternatives;
- composed value and effect contracts are inferred together.

These are finite regression tests, not a universal proof.


---

# Primitive Effect Soundness

**Status:** The primitive boundary now checks typed inputs and typed successful outputs for binary and registered function primitives. Finite regression tests cover every currently declared operator rule, representative declared failures, and hostile custom-function outcomes. This establishes executable contract enforcement for the finite prototype, not a mathematical proof for arbitrary host-language implementations.

## 1. The theorem and its trust boundary

For a validated signature \(\Sigma\), primitive \(p\), and well-typed finite inputs \(\vec v\), the desired effect-soundness property is:

\[
\operatorname{FailureCodes}(\operatorname{run}(p,\vec v))
\subseteq
\operatorname{DeclaredFailures}_{\Sigma}(p).
\]

The property concerns language-level computational failures returned as \(\operatorname{PrimitiveOutcome}\). It does not classify arbitrary host exceptions, malformed runtime values, missing implementations, or contract violations as language failures.

The theorem is conditional on:
1. the signature being validated;
2. primitive input values satisfying the declared input types and finiteness invariant;
3. the primitive implementation being the implementation checked at the primitive boundary;
4. the host arithmetic/library behavior satisfying the documented primitive assumptions.

## 2. Binary primitive argument

For a binary operator rule \(r=(op,A,B,C,F)\), the runtime checks:
- exactly one applicable rule exists;
- both operands have the declared kinds and dimensions;
- both operands are finite;
- zero division is returned only when \(\texttt{DivisionByZero}\in F\);
- arithmetic/value errors are returned only as \(\texttt{NonFiniteResult}\), and only when declared;
- every successful result is finite and has the rule's declared result type (for addition/subtraction, the common operand type).

Thus, if apply_binary returns a failure, its code is checked against F; if it returns success, its value is checked against the declared result type.

This argument is conditional on Python's arithmetic operations raising the documented exceptions or producing a finite/non-finite scalar result. Unexpected host exceptions remain implementation defects and are not converted into language failures.

## 3. Registered function primitive argument

For a function rule \(r=(f,A,B,F)\), the runtime checks:
- exactly one applicable rule exists;
- the argument is finite and has the declared input type;
- the registered implementation exists;
- a returned failure outcome with code c has c in F;
- a successful return is a finite Quantity of the declared output type;
- caught arithmetic/value exceptions are mapped to NonFiniteResult only if that effect is declared.

A custom function may therefore return only declared language failures through the structured outcome channel. A custom function that raises an unrelated host exception remains outside the language failure semantics and is surfaced as an implementation defect.

## 4. Executable enforcement and finite evidence

The implementation is in src/relatica_primitives.py:
- _validate_quantity checks finite input and declared kind/dimension;
- _operator_rule validates both binary operands;
- apply_binary validates successful result kind/dimension and declared failure codes;
- apply_function validates input, returned failure code, finiteness, and output kind/dimension.

The tests in tests/test_primitive_effect_soundness.py cover:
- a finite successful case for every declared operator rule;
- a failure case for every operator rule, checking every returned failure against its declaration;
- default function outcomes;
- rejection of undeclared custom function failures;
- acceptance of declared custom function failures;
- rejection of wrong input and output types;
- propagation of unrelated host exceptions as defects;
- rejection of signature references to undeclared failure names.

These tests are finite executable evidence. They are not a universal proof over all real values, all Python implementations, or arbitrary user-supplied callables.

## 5. Consequence for continuation effects

The continuation effect theorem can now use the primitive boundary as a lemma:

\[
\operatorname{PrimitiveFailure}(p,\vec v)
\Rightarrow
c\in\operatorname{DeclaredFailures}_{\Sigma}(p).
\]

The remaining machine proof must show that:
- failures from subexpressions are propagated unchanged;
- a primitive's declared effects are included in the enclosing expression's inferred effect set;
- Attempt captures only failures included in its Result type;
- MatchResult branch effects are included in the enclosing continuation contract.

Primitive soundness is therefore one necessary lemma for machine effect preservation, not by itself a proof of whole-machine preservation.

---

# Expression-Level Effect Soundness

**Status:** Static effect analysis is specified compositionally over the supported expression grammar. Primitive effect soundness is a premise for the binary and function cases. Finite regression tests exercise the cases; the universal structural theorem remains a paper proof obligation and is not machine-checked.

## 1. Effect judgment

We write `Sigma; Gamma |- e : T ! F` when expression `e`, under context `Gamma` and validated signature `Sigma`, has value type `T` and may produce only declared language-level failures in `F`.

The executable projection is `possible_errors(e, context, signature)`. The theorem concerns language-level evaluation failures, not host exceptions, static typing errors, or primitive contract defects.

## 2. Theorem

**Expression effect soundness.** For every expression `e` in the supported grammar, validated signature `Sigma`, and runtime environment satisfying `Gamma`, if evaluation returns a declared failure `f`, then:

`FailureCode(Eval_Sigma(e, rho)) = f` implies `f in PossibleErrors_Sigma,Gamma(e)`.

The theorem is conditional on primitive effect soundness, runtime-environment consistency, and the evaluator implementing the stated left-to-right semantics. It excludes implementation defects and contract violations, which are not language outcomes.

## 3. Structural induction

The proof is by induction on the syntax of `e`.

### Literal

A finite literal evaluates successfully and introduces no failure. Its effect set is empty.

### Variable

For an environment satisfying `Gamma`, variable lookup succeeds with the declared quantity type. Missing or ill-typed bindings violate the environment premise and are contract errors, not declared effects.

### Addition and subtraction

The induction hypotheses cover failures while evaluating the left and right operands. If both operands succeed, primitive effect soundness says any operator failure belongs to the unique applicable signature rule. Static analysis unions both operand effects and the rule's declared effects.

### Multiplication and division

Operand failures are covered by the induction hypotheses. Once both operands are values, primitive effect soundness covers the operation's declared failures, including division by zero and non-finite results where declared.

### Function application

The induction hypothesis covers argument evaluation. If the argument succeeds, primitive function effect soundness ensures every structured function failure is declared by the unique applicable function rule. Static analysis unions argument effects with that rule's failure set.

### Attempt

By induction, every failure of the inner expression belongs to its inferred effect set `F`. Attempt captures exactly those admitted failures into the language-level Result value. Therefore the outer expression has no escaping failure effect, while its Result type records `F`. This case depends on runtime capture rejecting any failure outside `F`.

### MatchResult

First evaluate the Result-valued scrutinee. Any failure while evaluating that scrutinee occurs before branch selection and must be included by the induction hypothesis. If it produces a Result value, exactly one exhaustive branch is selected. The induction hypothesis for that branch covers its escaping failures. Since branch analysis unions the effects of all possible branches, it covers the selected branch. Result alternatives stored as data are not themselves escaping machine failures.

Thus the scrutinee's evaluation effects and all selected-branch effects are included in the enclosing effect set.

## 4. Consequence for continuation effects

Primitive effect soundness supplies the local inclusion at primitive contraction. The induction hypothesis supplies it for subexpressions. Attempt removes only effects represented in its Result type, and MatchResult contributes the effects of scrutinee evaluation and branches. These facts are the expression-level lemma required by machine continuation effect preservation.

## 5. Executable evidence and limits

`tests/test_expression_effect_soundness.py` checks literal and variable base cases; all four binary constructors; operand/operator composition; function effects; Attempt capture and Result error typing; MatchResult branch analysis; and rejection of Add/Subtract expressions without a unique signature rule.

These are finite regression tests, not a universal proof. Each new expression constructor must add a typing rule, effect-analysis case, evaluator rule, and induction case.
---

# Continuation Effect Preservation

**Status:** The combined value/effect contract is executable and trace-tested for representative machine paths. A frame-by-frame conditional paper proof is specified below. It is not a mechanized proof, and the current Python validator is not itself a formal derivation checker.

## 1. Judgment and theorem

Write `Gamma; Sigma |- <c,K> : (T,F)` when the current control and continuation stack are well-typed, the stack's normal-value contracts compose to the machine's expected result type `T`, and its escaping declared failures are bounded by `F`.

**Continuation effect preservation (conditional).** If a well-formed running configuration `M` has judgment `(T,F)`, and `M -> M'` is one transition of the specified abstract machine, then `M'` has the corresponding judgment with the same final value type `T` and no newly escaping failure outside `F`. The active lexical context may change only through the typed MatchResult success binding or its paired restoration.

The theorem assumes: (i) expression-level effect soundness; (ii) primitive effect soundness; (iii) unique, validated signature rules; (iv) a runtime environment satisfying the active context; (v) exhaustive MatchResult handling for the Result error alternatives; and (vi) the transition rules below faithfully describe the implementation.

## 2. Proof by transition cases

### Expression decomposition

Entering a binary expression pushes `BinaryLeftFrame`. Its input type is the left operand type; its output is the enclosing expression type. The frame effect contract includes failures from evaluating the left operand, the later right operand, and the primitive operation. The expression effect theorem bounds these by the enclosing expression effect set.

Entering a function application pushes `FunctionArgumentFrame`. Its input is the argument type and output is the declared function result type. Argument effects and the signature-declared function effects are included by expression effect soundness.

Entering `Attempt(e)` pushes `AttemptFrame(Result(T,F_e))`. The frame accepts exactly the inner expression's inferred failures and converts each admitted failure into a `ResultFailure` value. The escaping effect set is therefore reduced by the captured set; no failure is silently discarded.

Entering `MatchResult(e_r,...)` pushes `MatchResultFrame`. Failures while evaluating `e_r` remain escaping effects and are covered by the scrutinee's expression effect set. Once a Result value is produced, the frame selects one statically typed branch. The selected branch's effects are included in the union of all branch effects.

### Value delivery

A successful left operand changes `BinaryLeftFrame` into `BinaryRightFrame`, retaining a quantity whose runtime type equals the statically inferred left operand type. The right frame's input/output contract therefore composes with the remaining stack.

A successful function argument contracts through the shared primitive boundary. Primitive effect soundness bounds any returned declared failure; a successful result has the declared output type.

A successful Attempt operand becomes `ResultSuccess`, matching the frame's `Result(T,F)` output type. A failed Attempt operand becomes `ResultFailure` only when its code belongs to `F`; the same code is removed from escaping effects and represented in the Result type.

A successful MatchResult scrutinee extends both static context and runtime environment with the same typed binding. The success branch is evaluated under that extended context, and `RestoreContextFrame` restores the saved pair without changing the branch result type or its failure effects. A failure branch is evaluated under the original context. Exhaustiveness ensures a branch is selected for every represented Result failure.

### Failure unwinding

A declared failure crossing an ordinary binary, function, or MatchResult branch frame is propagated unchanged. A RestoreContext frame restores its saved context/environment pair and propagates the same failure. An Attempt frame captures only a code admitted by its Result error set. With no remaining frame, the failure reaches `MachineFailed`; it remains within the enclosing expression effect set by expression-level effect soundness.

### Terminal transitions

Successful terminal delivery produces `MachineDone` with a value matching the original expected type. Failed terminal delivery produces `MachineFailed` with a code in the expression's inferred effect set. Terminal states are absorbing and do not alter either contract.

## 3. Corollary

Combining primitive effect soundness, expression-level effect soundness, and the frame cases above yields the intended machine-level bound: every declared failure observable at termination belongs to the statically inferred escaping effect set of the original expression. Attempt-captured failures occur as Result data and are not counted as escaping machine failures.

## 4. Executable evidence

`tests/test_continuation_rules.py` now includes full machine-trace checks that validate the machine typing judgment and infer the combined continuation contract at every intermediate state for: binary success, division failure unwinding, Attempt capture, MatchResult success and failure branches (including context restoration), and function application.

These tests are finite evidence over the executable reference model. They do not prove the theorem for arbitrary signatures, arbitrary host functions, or future language extensions. The paper theorem remains conditional until the operational semantics and typing/effect judgments are mechanized or otherwise independently formalized.
---

# Combined Machine Preservation and Progress

## 1. Strong machine judgment

Write `Gamma; Sigma; rho |- M : (T,F)` for a running machine configuration when:

1. `Gamma` and runtime environment `rho` agree on every binding's semantic quantity type and finite value representation;
2. the active control is well-typed in `Gamma`, or is a declared failure admitted by the top frame;
3. the top frame accepts the control's normal type, and adjacent frame contracts compose;
4. the complete continuation's normal-value contract returns the original expected type `T`; and
5. the continuation effect contract admits the currently possible escaping failures, with Attempt-captured failures represented as Result alternatives rather than outer effects.

The judgment is indexed by the original computation's expected result type and escaping failure bound. MatchResult success selection changes `Gamma` and `rho` together; its restoration frame records the prior pair and restores both.

## 2. Complete machine preservation

**Theorem (combined machine preservation, conditional).** If a running configuration satisfies `Gamma; Sigma; rho |- M : (T,F)` and takes one specified machine transition `M -> M'`, then either:

- `M'` is a terminal success containing a value of type `T` (or a Result whose payload/error alternatives match `T`);
- `M'` is a terminal declared failure with code in `F`; or
- `M'` is running and satisfies the corresponding judgment with the same original `T` and no escaping effect outside `F`.

### Proof by cases on the transition

- **Literal / ResultLiteral:** construction follows the literal's validated finite value and declared type. A Result failure literal must use a code in its Result type.
- **Variable:** the environment-consistency premise supplies a finite value matching the context type.
- **Binary decomposition:** the selected left operand has the input type of the pushed BinaryLeft frame; the frame's output matches the enclosing operator type. The same contract equation holds when BinaryLeft becomes BinaryRight after the left value arrives.
- **Binary contraction:** both operand values match the unique signature rule. Primitive soundness yields either its declared result type or a failure in its declared effect set; the expression-level effect theorem places that failure in `F`.
- **Function decomposition / contraction:** the argument frame accepts the inferred argument type. The shared function primitive returns the declared output type or a declared failure, covered by expression effect soundness.
- **Attempt decomposition / success:** the Attempt frame accepts the inner expression's value type and returns its Result type. A successful value is wrapped with exactly that payload type.
- **Attempt failure capture:** expression effect soundness places the failure code in the Attempt Result error set. The frame converts it to Result data and removes it from the outer escaping effect set; no failure is lost.
- **MatchResult decomposition:** the frame accepts the inferred Result scrutinee type. Scrutinee evaluation failures remain in the outer effect bound.
- **MatchResult success selection:** the Result payload has the declared success type. The machine extends context and environment with the same typed binding; the success branch's inferred type equals the common MatchResult result type. The restoration frame records the previous context/environment.
- **MatchResult failure selection:** exhaustiveness and Result typing guarantee a matching explicit or default branch. The selected branch has the same common result type; represented Result failure codes are data, not escaping machine failures.
- **RestoreContext:** restoration changes only the active context/environment pair back to the saved pair. The branch result's type and escaping effect contract are unchanged. On failure unwinding, the same failure is propagated while restoring the saved pair.
- **Ordinary failure unwinding:** binary, function, and MatchResult frames propagate the same declared failure code. Expression effect soundness ensures it belongs to `F`.
- **Terminal delivery:** a final value is checked against `T`; a final failure is checked against `F`. Terminal states are absorbing.

The proof depends on primitive effect soundness, expression-level effect soundness, unique validated signature rules, environment consistency, exhaustive Result matching, and correspondence between the Python transition implementation and these abstract rules. It is a conditional paper proof, not a machine-checked derivation.

## 3. Progress under the combined judgment

**Theorem (progress, conditional).** If `M` is a well-formed running configuration satisfying the combined judgment, then either `M` is already terminal (when the judgment is extended to terminal configurations), or there exists a configuration `M'` such that `M -> M'`.

More directly for the current state representation: every `MachineRunning` state satisfying the judgment has a next transition. The proof is by cases on control and the top continuation frame:

- An expression control is one of the supported constructors; its unique decomposition rule pushes the corresponding frame or evaluates its immediate subexpression.
- A normal runtime value with an empty stack transitions to `MachineDone` after its type check.
- A declared failure with an empty stack transitions to `MachineFailed` because the combined effect bound admits its code.
- A normal value with a nonempty stack matches exactly one frame-delivery case by the frame input contract.
- A declared failure with a nonempty stack either propagates through a transparent/ordinary frame or is captured by an Attempt frame whose Result error set admits the code.
- MatchResult receives a well-formed Result value and, by exhaustive branch typing, selects exactly one branch.

Determinism follows because the control form and top frame select at most one transition rule, and MatchResult handlers are unique with a default used only when no explicit code matches.

Progress and determinism rely on the same well-formedness and evaluator-correspondence assumptions. A Python exception caused by an implementation defect, missing primitive implementation, or violated host contract is not a language-level stuck state; it is outside the theorem's semantic domain.

## 4. Executable regression evidence

`tests/test_machine_preservation_progress.py` checks combined typing before and after every running transition, final value types, final failure membership in the original inferred effect set, Attempt capture as Result data, both MatchResult branches, and deterministic non-stuttering progress on representative expressions.

These are finite tests over selected expressions and runtime environments. They do not establish the universal theorems for all values, signatures, or future AST extensions.

## 5. Remaining formal obligations

- Replace helper-based machine validation with inductively defined control/frame/configuration typing judgments.
- Define terminal typing judgments explicitly for both success and failure.
- Prove primitive and expression soundness within the same formal semantics.
- Prove every transition case from the inductive judgments, without relying on Python execution as a proof.
- Mechanize preservation, progress, determinism, and simulation in a proof assistant.
---

# Determinism of the Explicit Machine

## Determinism theorem

Let `M -> M1` and `M -> M2` be transitions from the same well-formed running configuration under the same validated signature, runtime environment, function registry, and immutable semantic snapshot. If every primitive implementation is deterministic and total on contract-valid inputs, then:

`M1 = M2`.

Terminal states are absorbing (`step(Done(v)) = Done(v)` and `step(Failed(f)) = Failed(f)`), so they also have a unique successor.

## Proof

Proceed by cases on the control form and, for values/failures, the top continuation frame.

- **Expression control:** the AST constructors are disjoint. Literal, ResultLiteral, Variable, each binary constructor, Apply, Attempt, and MatchResult each select exactly one decomposition rule. Binary evaluation always selects the left operand first; function application selects its argument; no alternative evaluation context is enabled.
- **Value control with empty stack:** the unique terminal rule produces Done after the final type check (or the Result-specific terminal check).
- **Failure control with empty stack:** the unique terminal rule produces Failed.
- **Failure with a nonempty stack:** Attempt captures exactly when it is the top frame and the code is admitted; RestoreContext restores the saved pair; every other frame propagates the same failure. These cases are mutually exclusive.
- **Quantity with a nonempty stack:** the top frame determines one delivery rule. BinaryLeft creates BinaryRight; BinaryRight and FunctionArgument invoke one shared primitive contract; Attempt wraps one ResultSuccess; MatchResult selects success or exactly one matching failure handler/default; RestoreContext restores the saved scope.
- **ResultValue with a nonempty stack:** only a well-typed MatchResult frame accepts it, and success/failure data determine one branch. Handler uniqueness and the default-only-if-no-explicit-match condition prevent overlap.

The only semantic computation delegated outside structural pattern matching is a primitive call. Its determinism is an explicit premise; it is not guaranteed for arbitrary user-supplied Python callables. Thus the theorem applies to deterministic registered primitives and fixed function registries, not to impure or nondeterministic host functions.

## Executable evidence

`tests/test_machine_simulation.py` checks equal successors from repeated calls at every state along representative traces, including arithmetic, function application, Attempt, and MatchResult. This is finite regression evidence, not a proof for all states or arbitrary host callables.
---

# Normalized Small-Step Semantics and Explicit Terminal Delivery

## 1. Configuration and terminal forms

Use configurations `⟨c, Γ, ρ, Σ, Φ, K, T⟩`, where `c` is expression/value/failure control, `Γ` the active typing context, `ρ` the runtime environment, `Σ` the validated signature, `Φ` the fixed primitive registry, `K` the outermost-to-innermost continuation, and `T` the original expected result type. Terminal configurations are `Done(v)` and `Failed(f)`. They are absorbing under the extended step relation.

The executable `machine_trace` API records the initial configuration and every successor, including the first terminal configuration. `machine_evaluate` now obtains its public outcome from the final trace element rather than maintaining a separate terminal-detection loop.

## 2. Terminal transition rules

Write `M → N` for one transition. Let `K=ε` mean the continuation is empty.

**Successful quantity delivery**

`⟨q, Γ, ρ, Σ, Φ, ε, T⟩ → Done(q)` provided `type(q)=T`.

**Successful Result delivery**

`⟨rv, Γ, ρ, Σ, Φ, ε, T_Result⟩ → Done(rv)` provided its success payload has the declared payload type or its error code belongs to `T_Result.errors`.

**Failed delivery**

`⟨Failure(f), Γ, ρ, Σ, Φ, ε, T⟩ → Failed(f)` provided `f.code ∈ F`, the escaping effect component of the original judgment.

**Terminal absorption**

`Done(v) → Done(v)` and `Failed(f) → Failed(f)`.

These are semantic transitions, not merely host-language return conventions. In the Python reference machine, the empty-stack value/failure cases in `machine_step` implement the first three rules, while terminal states are absorbing by identity.

## 3. Normalized transition relation

The single relation is the union of the following disjoint rule families. In every rule, the signature and primitive registry are fixed for the entire trace.

- **Decomposition:** Literal, ResultLiteral, and Variable controls produce their corresponding runtime values. Add/Subtract/Multiply/Divide push BinaryLeft and evaluate the left operand. Apply pushes FunctionArgument and evaluates its argument. Attempt pushes AttemptFrame and evaluates its operand. MatchResult pushes MatchResultFrame and evaluates its scrutinee.
- **Binary delivery:** a quantity delivered to BinaryLeft replaces that frame with BinaryRight and evaluates the right operand. A quantity delivered to BinaryRight invokes the unique declared operator primitive and produces either its typed quantity or declared Failure control.
- **Function delivery:** a quantity delivered to FunctionArgument invokes the unique registered function contract and produces its typed quantity or declared Failure control.
- **Attempt delivery:** a quantity delivered to Attempt becomes ResultSuccess. A failure delivered to Attempt becomes ResultFailure exactly when its code is admitted by the frame's ResultType; otherwise the configuration is outside the well-formed semantics.
- **MatchResult delivery:** ResultSuccess extends Γ and ρ together and evaluates the success branch under a RestoreContext frame. ResultFailure selects the unique matching explicit handler, or the default only when no explicit handler matches. A missing branch is excluded by static exhaustiveness.
- **Restoration:** RestoreContext reinstates the saved Γ and ρ on both normal and failure delivery.
- **Failure propagation:** a declared failure crossing an ordinary frame is passed unchanged to the remaining continuation.
- **Terminal delivery:** with empty K, a typed quantity/Result value becomes Done and a failure admitted by the original effect bound becomes Failed.

Constructor disjointness, the unique top frame, unique signature rules, unique MatchResult handler codes, and deterministic primitive implementations make these rule families non-overlapping.

## 4. Single-relation theorem boundary

Typing preservation, progress, determinism, and simulation are now stated against this same one-step relation. Preservation uses the combined `(T,F)` judgment. Progress says every well-formed nonterminal configuration has a successor. Determinism says that successor is unique. Simulation interprets the entire configuration compositionally through its continuation and proves that one step preserves its recursive observation.

Host exceptions caused by missing implementations, invalid runtime contracts, or nondeterministic/impure host callables are not declared language transitions. They remain outside the semantic domain. The reference implementation's `validate_machine_state` is executable checking support, not a derivation of the inductive judgment.

## 5. Trace evidence

`machine_trace` exposes the complete sequence including terminal success and failure. Tests assert that every adjacent pair is exactly `machine_step`, that success and failure terminal states appear in the trace, and that Attempt captures a failure into Result data before successful outer termination. This is finite implementation evidence; a rule-by-rule mechanized proof remains open.