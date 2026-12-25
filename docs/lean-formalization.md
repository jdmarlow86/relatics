# Relatica's first Lean formalization

**Status:** Initial inductive judgment layer committed. The Lean build workflow has been added; its first CI result has not yet been verified. This is a formalization kernel, not yet a complete encoding of the Python machine or proofs of its global metatheory.

## Scope and design decisions

- Semantic quantity kinds remain declared identifiers (`Nat`) paired with dimensions. The kind universe is not a closed enum.
- A type is either a quantity type or a Result type carrying its payload type and declared error-code set.
- Expression typing carries both a normal type and a list of possible declared failure effects.
- Runtime values and environments have separate typing judgments.
- Continuations have explicit input/output types and failure-effect contracts.
- A running configuration judgment composes environment, control, continuation, expected final type, and escaping failure bound.
- Terminal success and failure have their own typing judgment.
- The operational relation explicitly includes successful delivery, declared-failure delivery, and terminal absorption.

## Inductive judgments introduced

| Lean judgment | Intended meaning |
|---|---|
| `HasType Γ sig e τ E` | Expression has normal type `τ` and failure effects `E` |
| `ValueHasType sig v τ` | Runtime value has type `τ` |
| `EnvironmentHasTypes sig Γ ρ` | Runtime environment conforms to static context |
| `FrameHasContract sig frame` | Frame's value/effect contract is admissible |
| `ContinuationHasContract sig K A B E F` | Stack transforms input type/effects to output type/effects |
| `ControlHasType Γ sig c τ E` | Active control has type/effects |
| `ConfigurationWellFormed sig config` | Combined running configuration judgment |
| `TerminalHasType sig τ E state` | Terminal value/failure satisfies expected contract |
| `StateWellFormed sig τ E state` | Unified running-or-terminal state judgment |
| `MachineStep sig M N` | Inductive one-step transition relation |

## Initial theorems

The module includes direct constructor theorems for typed terminal success and failure. These are deliberately small proof checks that exercise the terminal judgment. They are not preservation, progress, determinism, or simulation proofs.

## Important limitations to resolve

1. **Payload representation:** the first kernel uses `Nat` placeholders for runtime numeric payloads. Replace these with a representation suitable for finite real quantities (for example an explicit rational/finite-float model) and prove arithmetic contracts against it. This is not yet a formalization of SI floating-point behavior.
2. **MatchResult:** the initial AST has one failure branch in the Lean kernel. It must be generalized to explicit code-indexed handlers plus an optional default, with uniqueness and exhaustiveness proofs.
3. **Result value typing:** success and failure constructors should carry the exact Result error set, preventing an unconstrained result type from being inferred for a runtime value.
4. **Environment relation:** current list-based context/environment typing is deliberately simple. Prove lookup correspondence and extension/restoration lemmas; consider finite maps after the core proofs.
5. **Continuation frames:** the first frame record captures type/effect contracts, but the final version should use constructor-specific frame data and derive contracts from the pending expressions and signature rather than accept arbitrary fields.
6. **Machine transitions:** the current Lean `MachineStep` contains terminal delivery and absorption only. It does not yet encode expression decomposition, primitive contraction, Attempt capture, MatchResult selection, restoration, or failure unwinding.
7. **Primitive trust boundary:** represent primitive semantics as relations or total functions with proved type/effect contracts. Do not assume arbitrary Python host callables are pure, deterministic, or total.
8. **Proofs still required:** configuration preservation, progress, determinism, local recursive/machine simulation, and terminating adequacy remain open.

## Next Lean milestones

1. Repair the limitations above and prove lookup, extension, and restoration lemmas.
2. Replace generic frames with typed constructors for BinaryLeft, BinaryRight, FunctionArgument, Attempt, MatchResult, and RestoreContext.
3. Add every normalized transition constructor to `MachineStep`.
4. Prove determinism by inversion on the transition derivations.
5. Prove preservation and progress from `ConfigurationWellFormed`.
6. Define a recursive evaluator relation and a compositional continuation observation; prove local simulation and adequacy.
7. Keep Python conformance tests, but treat Lean theorem proofs as the source of universal guarantees.

## Build

The repository pins Lean 4.19.0 using `lean-toolchain`, provides a Lake project, and runs `lake build` through `.github/workflows/lean.yml`. The workflow's result must be checked before describing this first draft as compile-verified.