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
---

## Strengthened runtime value representation

The Lean kernel now uses an exact rational payload instead of `Nat` placeholders:

`Rational := { numerator : Int, denominator : Nat, denominator_pos : 0 < denominator }`

A positive denominator is enforced by the structure itself. The initial arithmetic operations are exact addition, multiplication, and negation. `Rational.Equivalent` defines mathematical equality across unreduced representations, so `1/2` and `2/4` can be related without requiring canonical reduction.

Quantity literals and runtime quantity values now carry a dimension vector and an extensible semantic-kind identifier separately from their rational magnitude. This prevents a Result type or arbitrary Ty from being smuggled into a quantity value.

Result success now stores a recursively typed `Value`, rather than an untyped natural-number payload. Both success and failure alternatives carry the exact declared error-code set. `ValueHasType` checks the success payload recursively and requires every error code in the set to be signature-declared; failure additionally requires its code to belong to that exact set.

### Current numeric boundary

- Exact rational arithmetic is suitable for mathematical semantics and avoids silently importing host floating-point rounding.
- It is not yet an IEEE-754 model and does not claim to match Python float behavior.
- Rational values are not normalized; semantic equality must use `Rational.Equivalent`, not structural equality.
- Division, ordering, dimensional conversion, and physical-unit scaling laws remain to be specified and proved.
- The quantity's dimension and semantic kind are represented, but the signature-level admissibility of kind/dimension pairs and operator dimensional rules still need dedicated judgments.

### Immediate follow-up

Prove rational equivalence is an equivalence relation and that addition, multiplication, and negation respect it. Then add explicit quantity well-formedness and primitive contracts before extending the operational relation. Keep the exact-rational semantics distinct from any later executable floating-point refinement.

## Rational equivalence and algebraic compatibility

The rational kernel now includes proof declarations for:

- Reflexivity and symmetry of cross-multiplied equivalence.
- Transitivity using the nonzero-denominator invariant.
- Compatibility of addition with equivalence.
- Compatibility of multiplication with equivalence.
- Compatibility of negation with equivalence.
- Additive identity laws for zero and multiplicative identity laws for one.

The compatibility theorems are stated for two independently equivalent operand pairs, so they establish that arithmetic is well-defined on equivalence classes rather than only on selected examples. These proofs are committed in the Lean module; their CI compilation status must be checked for the latest commit before treating them as verified.

Associativity, commutativity, distributivity, additive inverses, and multiplicative inverses (for nonzero values) remain future algebraic laws. The current milestone proves only the laws explicitly listed above.

## Extended algebraic foundation (proof candidates)

The rational module has been extended with theorem declarations for:

- Associativity of addition and multiplication.
- Commutativity of addition and multiplication.
- Multiplication distributing over addition.
- Additive inverses on both sides.
- A reciprocal constructor for any rational whose numerator is nonzero.

All algebraic laws are stated using `Rational.Equivalent`, so they concern represented rational values rather than structural equality of numerator/denominator pairs.

**Verification status:** these new declarations have been committed, but a successful Lean CI run for this exact commit has not been observed. They must be treated as proof candidates until the Lean 4.19.0 build confirms them. In particular, the reciprocal constructor is present, but the reciprocal identity theorem (`a * inverse(a) ~ 1`) is not yet proved. The next proof task is to establish that identity by splitting on the sign of the numerator, then verify the full file in CI and repair any elaboration failures.

The current scope does not yet establish every field law: additive/multiplicative identity laws and earlier compatibility results are present, while distributivity and associativity/commutativity are newly added candidates. Further laws such as right-distributivity (derivable from commutativity plus left-distributivity), cancellation, and nonzero-product properties can follow after verification.