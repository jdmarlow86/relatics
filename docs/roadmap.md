# Research Roadmap

**Status:** Active planning document  
**Version:** 0.1

## Research philosophy

Relatica should advance through formal definitions and testable demonstrations, not through notation alone. Each milestone should produce an artifact that can be reviewed, challenged, and revised.

## Milestone 1 — Foundational specification

**Current phase**

- [x] State the universal research objective.
- [x] Adopt entities, relations, and transformations as co-fundamental.
- [x] Identify six initial element types.
- [x] Draft initial notation and operator vocabulary.
- [x] Record provisional axiom candidates.
- [x] Define a precise signature/theory/model distinction.
- [x] Specify literal identity, structural isomorphism, and observation-relative equivalence.
- [x] Formalize identity continuity and lineage across transformations at the provisional semantic level.
- [x] Draft model context, levels, and typed cross-context representation profiles; finite validation remains next.

**Exit criterion:** A small, unambiguous formal signature and at least one satisfiable model.

## Milestone 2 — Type system and grammar

- Define sorts, contexts, declarations, and typing judgments.
- Specify identifiers, grouping, operator precedence, and binding.
- Define relation arity and transformation signatures.
- Define well-formed configuration expressions.
- Specify syntax errors and type errors.

**Exit criterion:** A parser or a fully specified grammar with examples of valid and invalid expressions.

## Milestone 2 — Formal type system (proposal added)

**Draft specification:** [Formal Type System](type-system.md), version 0.2.

- [x] Propose a contextual, many-sorted architecture.
- [x] Separate signature, context, and model.
- [x] Define provisional core sorts and parameterized profiles.
- [x] Draft typing judgments for variables, relation application, transformation application, and composition.
- [x] Distinguish well-typedness, definedness, and semantic truth.
- [ ] Fix the core grammar and declaration syntax.
- [ ] Define complete semantics for every constructor.
- [ ] Construct and validate a small model.
- [ ] Establish soundness properties and test invalid expressions.

**Status:** Architecture drafted; milestone not yet complete. The proposal is not a verified type theory.

## Milestone 3 — Semantics and logic

- Choose a logical foundation.
- Define what expressions denote.
- Define satisfaction and entailment.
- Specify quantifiers, equality, equivalence, and negation.
- Examine consistency and independence of the proposed axioms.

**Exit criterion:** A model-theoretic account and a sound inference system.

## Milestone 4 — Operations and dynamics

- Define relation composition.
- Define transformation composition and identity.
- Define configuration comparison and change.
- Define invariants and constraint satisfaction.
- Investigate transformations of rules and constraints.

**Exit criterion:** At least one nontrivial derivation in a small dynamic model.

## Milestone 4A — Configuration composition (proposal added)

**Draft specification:** [Configuration Composition](composition.md), version 0.3.

- [x] Introduce interface-dependent composition notation.
- [x] Separate typed amalgamation, cross-system structure, and assembly.
- [x] Distinguish well-formedness from model-relative admissibility.
- [x] Identify identity, associativity, commutativity, idempotence, and cancellation as conditional research questions.
- [ ] Define composition-interface grammar and typing.
- [ ] Construct finite worked models and incompatible-interface diagnostics.
- [ ] Prove or refute algebraic laws under explicit hypotheses.

**Status:** Proposed operation documented; no monoid or category structure is claimed.

## Milestone 4B — Explicit composition interfaces (proposal added)

**Draft specification:** [Configuration Composition](composition.md), sections 12–17.

- [x] Select explicit interfaces as the foundational interaction mechanism.
- [x] Separate exposed ports, identity declarations, cross-system interactions, guards, validation obligations, and context.
- [x] Distinguish relations, exchanges, operations, and execution events.
- [x] Distinguish interface validity, state-dependent permission, well-formedness, and admissibility.
- [ ] Finalize interface and port grammar.
- [ ] Define formal interface typing and guard semantics.
- [ ] Build finite test cases for valid, incompatible, blocked, undetermined, and inadmissible outcomes.
- [ ] Establish provenance and associativity/coherence conditions.

**Status:** Interaction principles documented; formal semantics and validation remain open.

## Milestone 5 — Demonstration models

Start with systems that have well-understood conventional descriptions:

1. A finite graph or network.
2. A simple pendulum.
3. A chemical or molecular structure.
4. A thermodynamic system.
5. A selected quantum or relativistic example, only after the simpler models are sound.

For each model, document:
- The Relatica representation.
- The conventional representation.
- A translation between them.
- What Relatica expresses clearly or poorly.
- Any genuine advantage, if one is demonstrated.

## Milestone 6 — Computational implementation

- Define a machine-readable representation.
- Build a parser and type checker.
- Add model validation.
- Implement selected operations.
- Create tests for valid and invalid expressions.
- Preserve reproducible examples.

A software implementation can help expose ambiguities, but successful parsing does not establish mathematical consistency.

## Core research questions

### Identity
When does an entity remain the same through transformation? How do identity, similarity, and observational indistinguishability differ?

### Emergence
Can a system-level property be defined relative to a decomposition and a restricted component description?

### Causality
How can the language distinguish correlation, structural dependence, logical implication, and causal influence?

### Time
The working direction is to derive temporal ordering from histories of transformations while allowing duration, clocks, and spacetime structures as explicit model-level constructs. The implications and limits are documented in the type-system refinement.

### Universality
What is the smallest common formal foundation that can express the intended domains without flattening their important differences?

## Validation discipline

For every proposed construct, record:

| Question | Required evidence |
|---|---|
| Is it well-defined? | Explicit definition and type |
| Is it consistent? | Satisfiable model or consistency argument |
| Is it useful? | Worked example |
| Is it distinct? | Comparison with existing formalisms |
| Is it advantageous? | Demonstrated improvement on a stated task |

## Research status

Relatica v0.1 is a conceptual and notational draft. No claim of novelty, consistency, completeness, or superiority has yet been established. Those are research goals, not current results.

## Milestone 4C — Executable finite composition model (prototype added)

**Implementation:** [Executable Reference Model](reference-model.md), with source in `src/relatica_reference.py` and tests in `tests/`.

- [x] Implement finite typed graph configurations.
- [x] Implement immutable interface-version values and exact version references.
- [x] Implement explicit ports, identity identifications, and cross-edges.
- [x] Preserve tagged identity and edge provenance through composition.
- [x] Distinguish false and unknown guards.
- [x] Preserve constraints and report well-formed but inadmissible results.
- [x] Test three-way chain composition under both parenthesizations; the tested outputs are isomorphic.
- [x] Add a conflicting identity/type-path test under both parenthesizations.
- [x] Add a plan-level global identity validator with transitive closure and distinctness constraints.
- [x] Test pairwise-valid identity equations that jointly violate a global separation requirement.
- [ ] Integrate global identity plans into graph assembly and provenance.
- [ ] Formalize global interface coherence and test broader finite cases.
- [ ] Add persistent interface-version history and explicit compatibility/migration declarations.

**Status:** A graph-specific prototype now includes a separate global identity-plan validator. Passing example tests does not establish general correctness or a complete composition semantics.


## Milestone 1 — Finite model demonstration

**Demonstration:** [Pendulum across three model levels](pendulum-model.md).

- [x] Define a finite physical-system input and explicit idealization assumptions.
- [x] Define the nonlinear mathematical pendulum model.
- [x] Implement a finite RK4 computational representation.
- [x] Declare preservation and omission obligations for both representation steps.
- [x] Add tests for parameter validation, initial-state preservation, equilibrium, finite sampling, and a case-specific energy-drift bound.

**Status:** A finite executable demonstration is present. It provides evidence that the proposed distinctions can be used together in one small example; it does not prove general cross-level semantics or overall Relatica soundness.


## Dimensional consistency — finite prototype

**Specification:** [Dimensional Analysis](dimensional-analysis.md).

- [x] Represent dimensions as SI exponent vectors for mass, length, and time.
- [x] Separate unit scale from physical dimension.
- [x] Implement compatible addition/subtraction and dimension-combining multiplication/division.
- [x] Check pendulum angular acceleration and mechanical-energy dimensions.
- [x] Test unit conversion, trigonometric arguments, and incompatible operations.
- [ ] Integrate dimensional types into the Relatica static type system.
- [ ] Decide whether angle requires a semantic quantity-kind distinct from generic dimensionless values.
- [ ] Extend units, derived-unit parsing, affine conversions, and measurement uncertainty.

**Status:** Finite runtime prototype added; static typing and general unit semantics remain open.


## Semantic quantity kinds — finite prototype

**Specification:** [Dimensional Analysis](dimensional-analysis.md), section 6 and following.

- [x] Add semantic kind tags independently of physical dimensions.
- [x] Require matching dimensions and kinds for addition, subtraction, and unit conversion.
- [x] Distinguish angle from generic dimensionless ratio.
- [x] Distinguish angular velocity from linear velocity.
- [x] Require angle kind for sine/cosine and return ratio kind.
- [x] Add a finite explicit kind-propagation table with compound-kind fallback.
- [ ] Define general kind algebra and extension/compatibility rules.
- [ ] Integrate semantic kinds into static Relatica typing judgments.

**Status:** Finite runtime prototype implemented; general kind algebra and static integration remain open.


## Static quantity typing — finite checker

**Specification:** [Static Quantity Typing](static-quantity-typing.md).

- [x] Define declared extensible quantity kinds with dimensions.
- [x] Define a typing context for expression variables.
- [x] Implement static type inference for variables, addition, subtraction, multiplication, division, and declared functions.
- [x] Require explicit operator/function rules for semantic kind propagation.
- [x] Check derived dimensions against declared result-kind dimensions.
- [x] Demonstrate valid and invalid pendulum expressions.
- [x] Demonstrate domain-specific custom kinds without changing the checker.
- [ ] Define a complete Relatica expression grammar and connect it to the checker.
- [ ] Define operational semantics and prove preservation/progress for an appropriate executable subset.
- [ ] Add explicit conversion/coercion rules, polymorphism, and module/import semantics only where justified.

**Status:** Finite static quantity-expression checker implemented. It is a prototype, not a verified or complete Relatica type system.


## Executable expression language — finite evaluator

**Specification:** [Executable Expressions](executable-expressions.md).

- [x] Extend the shared AST with typed numeric literals.
- [x] Implement a runtime environment of dimension-and-kind checked quantities.
- [x] Implement deterministic small-step, left-to-right evaluation.
- [x] Implement arithmetic and registered trigonometric functions.
- [x] Check inferred type against runtime result type.
- [x] Check type preservation after every successful reduction in the evaluator.
- [x] Test environment mismatch, missing runtime functions, and division by zero.
- [ ] Define total semantics for partial operations or explicit precondition/result types.
- [ ] Define a textual grammar and parser.
- [ ] Prove preservation and conditional progress for the formalized subset.
- [ ] Extend beyond scalar quantities to the wider Relatica expression language.

**Status:** Finite executable AST and evaluator implemented. Runtime checks support experiments but do not constitute metatheoretic proofs.


## Explicit partiality — Result prototype

**Specification:** [Partiality and Results](partiality-and-results.md).

- [x] Introduce a typed \`Result(Q, F)\` expression type.
- [x] Add \`Attempt(e)\` to capture declared runtime failures as values.
- [x] Represent success and failure as distinct final result values.
- [x] Test successful division and division-by-zero capture.
- [x] Preserve ordinary evaluator errors for failures not declared by the Result type.
- [ ] Move failure declarations from inferred hard-coded analysis into signature/operator/function declarations.
- [ ] Add explicit Result inspection and recovery/branching constructs.
- [ ] Replace exception-mediated capture with direct formal result transition rules.
- [ ] Prove preservation and conditional progress for the Result-extended language.

**Status:** Finite explicit Result/Attempt prototype implemented. Failure analysis and evaluator semantics remain preliminary; no general totality or soundness theorem is claimed.


### Result matching and recovery — finite prototype

**Specification:** [Partiality and Results](partiality-and-results.md), section 8.

- [x] Add typed success and failure branch matching.
- [x] Bind successful values locally in the success branch.
- [x] Require explicit handlers for every declared failure or an explicit default.
- [x] Reject duplicate/undeclared failure handlers and branch type disagreement.
- [x] Evaluate selected recovery branches through the finite step evaluator.
- [ ] Bind structured failure diagnostics in failure branches.
- [ ] Move failure declarations into operator/function signatures.
- [ ] Replace exception-mediated capture with direct result-producing semantics.
- [ ] Prove preservation and conditional progress for the Result-extended language.

**Status:** Finite typed matching/recovery prototype implemented; formal metatheory and signature-declared effects remain open.


### Signature-declared failure effects — finite prototype

**Specification:** [Partiality and Results](partiality-and-results.md), section 9.

- [x] Add an extensible failure-kind registry to the quantity signature.
- [x] Allow operator and function rules to declare failure effects.
- [x] Validate every effect reference against the signature registry.
- [x] Derive Attempt result failure sets compositionally from expression rules.
- [x] Test custom failure kinds and custom function declarations.
- [ ] Define whether all primitive arithmetic operations declare finite-representation failures.
- [ ] Add explicit effect declarations for every executable operator and built-in function.
- [ ] Formalize effect propagation through nested Result and MatchResult expressions.
- [ ] Prove preservation and conditional progress for the effect-annotated subset.

**Status:** Signature-level failure vocabulary and rule annotations implemented for the current finite quantity subset; effect semantics remain preliminary.


### Preservation and substitution — formal specification draft

**Specification:** [Preservation and Progress](preservation-and-progress.md).

- [x] Define the finite executable fragment and its type/effect judgments.
- [x] State a closed quantity-value substitution lemma and give a structural-induction proof.
- [x] State preservation with explicit primitive-soundness and finite-value assumptions, and give a case analysis.
- [x] Separate abstract primitive outcome semantics from Python exception handling.
- [x] Prove effect-aware progress for closed, well-typed expressions and derive ordinary progress for the effect-free quantity subset.
- [ ] Align every primitive operation's declared effects with implementation behavior.
- [ ] Implement direct result-producing semantics and test conformance with the formal rules.
- [ ] Mechanize the proof after the definitions stabilize.

**Status:** Substitution, conditional preservation, and effect-aware progress are documented as paper proofs for a restricted fragment. Implementation conformance remains open; no proof assistant verification has been performed.


### Effect-aware progress — proof draft

**Specification:** [Preservation and Progress](preservation-and-progress.md), section 8.

- [x] Define left-to-right evaluation contexts and declared failure frontiers.
- [x] State canonical-forms lemmas for quantity and Result values.
- [x] Prove effect-aware progress by cases over the restricted expression grammar.
- [x] Derive ordinary progress for the effect-free quantity subset.
- [x] Combine progress and preservation into a restricted type-safety statement.
- [ ] Align the Python evaluator with the direct primitive-outcome semantics.
- [ ] Add executable tests for each progress case, including unhandled declared failure.
- [ ] Prove implementation conformance or mechanize the metatheory after the semantics stabilizes.

**Status:** Effect-aware progress and its effect-free corollary are documented as paper proofs under explicit primitive-totality and signature-soundness assumptions. No mechanized proof or implementation-conformance claim is made.
