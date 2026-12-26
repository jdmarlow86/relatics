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

`Rational` is a public Relatica wrapper around Mathlib's canonical `Rat` field (`structure Rational where value : Rat`). This delegates canonical rational arithmetic and equality to the established exact rational type while keeping a stable Relatica-facing abstraction. `Rational.Equivalent` is equality of the wrapped values; distinct fraction spellings such as `1/2` and `2/4` therefore denote the same canonical value.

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

Associativity, commutativity, distributivity, additive inverses, and multiplicative inverses (for nonzero values) were subsequently added and compiled in the field-verification milestone below.

## Extended algebraic foundation (proof candidates)

The rational module has been extended with theorem declarations for:

- Associativity of addition and multiplication.
- Commutativity of addition and multiplication.
- Multiplication distributing over addition.
- Additive inverses on both sides.
- A reciprocal constructor for any rational whose numerator is nonzero.

All algebraic laws are stated using `Rational.Equivalent`, so they concern represented rational values rather than structural equality of numerator/denominator pairs.

**Verification status:** the field-law declarations, including both reciprocal identities for nonzero values and `zero_ne_one`, compile successfully in the Lean 4.19.0 build recorded above. They are machine-checked proofs, not merely declarations or proof sketches.

The current field layer covers the standard additive and multiplicative identities, associativity, commutativity, left distributivity, additive inverses, multiplicative inverses for nonzero values, and zero distinct from one. Further derived results such as cancellation and nonzero-product properties can be added as useful lemmas.

## Signature-indexed quantity well-formedness

The Lean kernel now defines an extensible declaration record, `QuantityKindSpec`,
whose dimension vector is attached to a semantic-kind identifier through the
signature's partial `quantityKinds : Nat → Option QuantityKindSpec` registry.
This keeps semantic kinds open-ended: adding a kind is a signature change, not
a change to Relatica's core type constructors.

Each signature also declares `dimensionArity`, the number of base dimensions
used by its dimension vectors. `DimensionWellFormed` requires a vector's
length to equal that arity. The new inductive judgment

```lean
QuantityWellFormed sig magnitude dimension kind
```

requires all three conditions:

1. The kind is declared in `sig.quantityKinds`.
2. The dimension vector has the signature's declared arity.
3. The vector exactly matches the dimension attached to that kind.

The magnitude is an exact `Rational`. Consequently, every represented
magnitude is a finite mathematical rational; there are no NaN or infinity
values in this semantic domain. This judgment deliberately does not impose
physical range restrictions, positivity, or unit-conversion policy. Those
belong in separately declared semantic constraints or conversion rules.

The expression-literal typing rule and runtime quantity-value typing rule now
both require `QuantityWellFormed`. Thus an undeclared kind or a kind paired
with a different dimension cannot enter through either static literals or
runtime values. The example signature declares kind `42` with dimension
`[1, 0, 0]`; checked examples establish acceptance of that declaration and
rejection of an undeclared kind and a mismatched dimension.

**Verification:** the complete Lean 4.19.0 / Mathlib build passed for commit
`fb9bb030b13292f0750d84b1f53c8e4e7e39e14d`
([workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51837449914)).
This confirms compilation of the new judgment and its example proofs. It does
not yet prove operator dimensional compatibility, unit conversion, or global
preservation for the machine.


## Dimensional compatibility for quantity operators

Quantity operators now have a dedicated signature declaration,
`QuantityOperatorSpec`, separate from generic `BinarySpec`. A declaration
specifies the left, right, and result semantic-kind identifiers together with
a `DimensionRule`. The core currently supports three dimension behaviors:

- `preserve`: operands must have identical dimension vectors and the result
  retains that vector (suitable for addition/subtraction).
- `multiply`: add corresponding integer exponents.
- `divide`: subtract corresponding integer exponents.

Dimension-vector combination is partial: vectors of different lengths return
`none`. This prevents implicit truncation or padding when signatures use
different base-dimension arities.

The judgment `QuantityOperatorCompatible` combines the operator declaration,
the declared semantic-kind specifications, dimension well-formedness, and the
computed result dimension. The quantity-specific `HasType.quantityBinary`
rule requires this judgment for both operands and the result. The generic
binary typing rule is restricted to non-quantity result types, so a quantity
result cannot bypass dimensional checking through the generic operator path.

The test signature declares kind 42 as length `[1, 0, 0]`, kind 43 as area
`[2, 0, 0]`, and kind 44 as dimensionless `[0, 0, 0]`. It declares
multiplication and division operators with the corresponding kind contracts.
Machine-checked examples establish length × length → area, length ÷ length →
dimensionless, rejection of unequal dimensions for preservation, and rejection
of dimension vectors with mismatched arities.

**Verification:** the Lean 4.19.0 build passed for commit
`d765ae172c8e90901b2f71b612ccbffe30db4809`
([workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51842597853)).

This milestone intentionally does not yet define physical-unit conversion,
affine quantities (such as absolute temperature), or domain-specific semantic
kind policies beyond the exact kinds named by an operator declaration.


## Extensible semantic-kind operator policies

Dimensional compatibility is necessary but not sufficient for an operator to be
meaningful. The signature now declares a `SemanticKindPolicy` independently
of the dimension rule:

- `sameKind` requires left, right, and result kinds to be identical. This
  supports homogeneous operations such as adding or subtracting like quantities.
- `distinctOperands` requires the two operand kinds to differ, for operators
  whose domain contract explicitly requires unlike concepts.
- `declaredMapping` allows an explicitly declared left-kind, right-kind, and
  result-kind mapping. It is intentionally the general mechanism for domain
  policies and affine transformations.

`QuantityOperatorCompatible` now requires both the policy proposition and
the dimensional conditions. Therefore an operator cannot become valid merely
because its exponent vectors happen to combine correctly.

The example signature distinguishes absolute temperature (kind 50) from
temperature difference (kind 51), while both use the same temperature
dimension vector. It declares two affine mappings:

- absolute temperature + temperature difference → absolute temperature;
- absolute temperature − absolute temperature → temperature difference.

The Lean proofs establish both mappings and prove that the first operator
rejects an absolute-temperature right operand. A separate negative proof
establishes that a `sameKind` declaration cannot accept mismatched operand
kinds.

**Verification:** the Lean 4.19.0 / Mathlib build passed for commit
`089a76922518c13ebbe27e18e96747b15b9f8d49`
([workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51845802289)).

The policy layer is deliberately declarative. It does not hard-code a universal
temperature ontology, nor does it yet define numeric affine offsets or unit
conversion. Those require separate conversion semantics and proofs.


## Exact unit conversion and affine transformation semantics

The rational wrapper now exposes exact subtraction and division (with a proof
that the divisor is nonzero). Unit declarations are signature-indexed through
`UnitSpec`, which records a semantic kind, a conversion mode, a rational
scale, a rational offset, and evidence that the scale is nonzero.

The conversion convention is:

```
canonical = displayed × scale + offset
```

The three unit modes are deliberately distinct:

- `linear`: scale is applied; no offset is applied.
- `affinePoint`: scale and offset are applied. This represents absolute
  positions in an affine measurement space, such as absolute temperature.
- `affineDelta`: scale is applied but offset is ignored. This represents
  differences, for which translating the origin would be incorrect.

Conversion to a target unit subtracts the target offset for affine points and
then divides by the target scale. All arithmetic remains exact rational
arithmetic; no floating-point rounding is introduced.

`UnitConversionCompatible` requires both units to be declared, to share a
semantic kind and conversion mode, and to have nonzero scales. The kind must
also be declared in the signature. This prevents converting an absolute
temperature as though it were a temperature difference, even though both
share the same physical dimension.

The signature's examples include Celsius, Kelvin, Fahrenheit, and temperature
difference units. Machine-checked examples establish:

- 0 °C converts exactly to 273.15 K.
- 273.15 K converts exactly to 0 °C.
- A 10-degree temperature difference remains 10 K (no offset is applied).
- Celsius and Fahrenheit absolute-temperature units satisfy the declared
  conversion-compatibility judgment.

**Verification:** Lean 4.19.0 / Mathlib compilation passed for commit
`fb19b743d41e486abddaae32642d8d23781a7a35`
([workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51850541044)).

This is the exact rational conversion layer, not yet a complete measurement
metrology system. Context-dependent conversions, uncertainty propagation,
calendar/time scales, logarithmic units, and conversion graphs remain future
extensions.


## Conversion identity, round trips, and composition

The unit conversion function is now expressed directly as an exact rational
affine map. Only `affinePoint` units activate an origin offset; linear units
and affine differences use zero effective offset. This makes the conversion
formula explicit:

```
convert(A, B, x) =
  (x * scale(A) + offset(A) - offset(B)) / scale(B)
```

The Lean development proves three general laws for units with nonzero scales:

- `convertMagnitude_identity`: converting a unit to itself returns the
  original magnitude.
- `convertMagnitude_roundTrip`: converting A → B → A returns the original
  magnitude when both units have the same mode.
- `convertMagnitude_compose`: converting A → B → C equals direct A → C
  conversion when all three units have the same mode.

These are universally quantified theorems over `UnitSpec`, not merely
numeric examples. Their proofs use the rational field laws and the
nonzero-scale evidence stored in each unit declaration.

The separate `UnitConversionCompatible` judgment supplies the semantic
preconditions: both units must be declared, share a semantic kind and mode,
and refer to a declared quantity kind. Since a semantic kind fixes its
dimension in the signature, compatible units cannot silently change the
quantity's declared dimension. The conversion algebra itself changes only
the magnitude representation.

**Verification:** Lean 4.19.0 / Mathlib build passed for commit
`884f7b7e4476302e23aab082720b9f15e5c9c045`
([workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51869748689)).

The laws currently require a shared `UnitMode`. More expressive cross-mode
transformations, contextual conversions, uncertainty propagation, and
conversion-path consistency remain separate future topics.


## Conversion path consistency and unit-family equivalence

Unit declarations now induce an equivalence relation, `UnitFamilyEquivalent`,
when they share both semantic kind and unit mode. The proofs establish
reflexivity, symmetry, and transitivity, and package the relation as
`unitFamilySetoid`. Thus the corresponding equivalence classes group units
that represent the same declared semantic quantity under compatible
linear/affine-point/affine-delta behavior.

The conversion graph's edge relation, `UnitConversionCompatible`, is also
proved symmetric and transitive. Symmetry reverses a declared conversion edge;
transitivity composes two compatible declarations through their shared
intermediate unit.

At the magnitude level, `conversion_triangle_path_consistent` proves the
two-edge path A → B → C equals direct A → C conversion for units in the same
family. It reuses the general exact-rational composition theorem, so path
independence is not tied to particular Celsius/Kelvin/Fahrenheit examples.

Together with the previously established identity and round-trip laws, this
gives the conversion family the expected identity, inverse, and composition
structure. The setoid is on unit specifications; it does not quotient
magnitudes or erase unit identifiers.

**Verification:** Lean 4.19.0 / Mathlib workflow for commit
`56015e60cab505ab0ab0c2974472348835491079`:
[Relatica Lean proofs](https://github.com/jdmarlow86/relatics/actions/runs/51872869719).


## Canonical unit representation and normalization

The signature now includes `canonicalUnits`, a mapping from semantic kind
and `UnitMode` to a designated unit identifier. A canonical unit is not
assumed globally: each signature chooses its preferred representation for
each declared quantity family.

`CanonicalUnitDeclared` verifies that the selected unit exists, has the
requested semantic kind and mode, belongs to a declared quantity kind, and
has a nonzero scale. `CanonicalQuantity` stores the exact normalized
magnitude together with its dimension, semantic kind, and canonical unit ID.

`normalizeMagnitude` delegates to the already-proved exact conversion
semantics. `normalizeQuantity` carries the source semantic kind and dimension
into the canonical representation, with a proof argument that the source and
canonical units share semantic identity. Separate theorems establish that
normalization preserves both the semantic kind and dimension.

The test signature chooses metre (unit 106) as the canonical linear length
unit and Kelvin (unit 101) as the canonical absolute-temperature unit; unit
103 is the canonical temperature-difference representation. The Lean examples
prove that 100 centimetres and 1 metre normalize to exactly equal rational
magnitudes. A further theorem proves normalization in an already canonical
unit is idempotent.

**Verification:** Lean 4.19.0 / Mathlib build for implementation commit
`8c0252b164078400afeb606b8c54c8b13622b959`:
[Relatica Lean proofs](https://github.com/jdmarlow86/relatics/actions/runs/51875367078).


## Canonical quantity equality and semantic equivalence

The canonical quantity representation now records five identity-bearing
fields: exact normalized magnitude, dimension vector, semantic kind, unit
mode, and canonical unit identifier.

`CanonicalQuantityEquivalent` relates two canonical quantities exactly when
all five fields agree. The Lean development proves reflexivity, symmetry, and
transitivity and packages the relation as `canonicalQuantitySetoid`.
Consequently, semantic equivalence classes of canonical quantities are
available as a formal quotient-level foundation without discarding the
underlying unit identity.

The supporting results establish that semantic equivalence implies exact
magnitude equality and that equality of all canonical fields is sufficient
for equivalence. A concrete theorem proves that 100 centimetres and 1 metre
normalize to equivalent canonical quantities in the metre-based length
family.

This relation is deliberately strict about canonical-unit identity and mode:
values are comparable only after normalization into the same canonical
representation. It does not conflate quantities that happen to share a
numeric magnitude but differ in dimension or semantic kind.

**Verification status:** The preceding canonical-unit declaration and
normalization milestone passed Lean 4.19.0 / Mathlib at commit
`8c0252b164078400afeb606b8c54c8b13622b959`
([successful workflow](https://github.com/jdmarlow86/relatics/actions/runs/51875367078)).
The canonical quantity equivalence extension is committed as
`400c27635c15a732734b6574c15a8c2bfbbc121d`; its Lean verification is
pending at [workflow run](https://github.com/jdmarlow86/relatics/actions/runs/51876519853).


## Quantity comparison and order-preserving normalization

The canonical quantity layer now defines `CanonicalQuantitiesComparable`,
which requires matching dimension vectors, semantic kinds, unit modes, and
canonical unit identifiers. Strict ordering is defined only for quantities
satisfying that compatibility relation; numerical magnitude alone cannot
authorize a cross-dimension comparison.

`CanonicalQuantityLT` supplies strict ordering, with Lean proofs of
irreflexivity and transitivity. Canonical semantic equivalence implies
comparable metadata and equality of exact magnitudes.

At the conversion layer, `convertMagnitude_strictMono` states that exact
conversion preserves strict order when both source and target scales are
positive. Offsets cancel in the difference, and division by a positive target
scale preserves the inequality. `normalizeMagnitude_strictMono` lifts this
to normalization, while `normalizeMagnitude_orderEmbedding` states both
order preservation and order reflection.

The positive-scale hypotheses are explicit: the existing unit declaration
requires a nonzero scale, but does not yet require it to be positive. The
comparison theorem therefore does not silently assume all declared units
have positive orientation.

The canonical quantity equality milestone passed at commit
`400c27635c15a732734b6574c15a8c2bfbbc121d`
([Lean workflow](https://github.com/jdmarlow86/relatics/actions/runs/51876519853)).
The comparison extension is committed as
`f44fdb1478a5de7cd51983aadbc3730e0f9d3538`; its Lean workflow is pending:
[verification run](https://github.com/jdmarlow86/relatics/actions/runs/51883690261).


## Non-strict quantity ordering and equality interaction

Canonical quantities now support non-strict comparison through
`CanonicalQuantityLE`. As with strict ordering, a comparison is defined
only when dimensions, semantic kinds, unit modes, and canonical unit
identifiers agree. Numeric magnitude alone never permits comparison across
incompatible quantity families.

The Lean development establishes the order laws:

- Reflexivity: every canonical quantity is less than or equal to itself.
- Transitivity: compatible non-strict comparisons compose.
- Antisymmetry: comparisons in both directions imply
  `CanonicalQuantityEquivalent`.
- Totality within a compatible family: either a ≤ b or b ≤ a.

Equality and strict ordering are connected explicitly:

```
a ≤ b  ↔  (a < b) ∨ CanonicalQuantityEquivalent a b
```

It also proves that semantic equivalence is exactly mutual non-strict
ordering, and that strict ordering implies non-strict ordering. These laws
make the comparison interface coherent rather than treating equality,
strict order, and non-strict order as unrelated predicates.

The order is total only *within a compatible canonical family*. Relatica
does not impose a global order over quantities with different dimensions or
semantic meanings.

**Verification status:** implementation and documentation have been committed;
the Lean 4.19.0 / Mathlib workflow must pass before this extension is marked
verified.


## Quantity arithmetic compatibility and order interaction

The arithmetic layer connects exact rational operations to canonical quantity
families. Same-family addition requires matching dimensions, semantic kind,
unit mode, and canonical unit identity through
`CanonicalQuantityAdditionCompatible`. The resulting canonical quantity
retains that family metadata and adds normalized rational magnitudes.

The development proves the order behavior of the underlying operations:

- Addition is monotone in either operand.
- Subtraction is monotone in its left operand and antitone in its right.
- Multiplication by a nonnegative value is monotone.
- Multiplication by a nonpositive value is antitone.
- Multiplication by a positive value is strictly monotone.
- Multiplication by a negative value is strictly order reversing.

Canonical same-family addition inherits non-strict and strict order
preservation. Subtraction receives corresponding left- and right-operand
order laws. Operations whose result dimensions or semantic kinds differ
from their operands remain gated by the signature's
`QuantityOperatorCompatible` judgment; the arithmetic laws do not bypass
that declaration.

**Verification status:** source and documentation committed; Lean workflow
must pass before this extension is marked verified.


## Signed multiplication and division order laws

The preceding arithmetic/order milestone is accepted as verified following
the successful Lean and Python workflow results.

The signed rational arithmetic layer now makes order behavior conditional
on explicit sign evidence:

- Multiplication by a positive value is strictly order preserving.
- Multiplication by a negative value is strictly order reversing.
- Nonnegative multiplication preserves non-strict order.
- Nonpositive multiplication reverses non-strict order.
- Multiplication by zero collapses every input to zero.
- Division requires a proof that the divisor is nonzero.
- Division by a positive fixed divisor preserves strict and non-strict order.
- Division by a negative fixed divisor reverses strict and non-strict order.

These are exact theorems over Relatica's rational wrapper. The
`signedArithmetic_requires_declared_operator` theorem also makes explicit
that numeric order laws do not authorize a quantity operation by themselves:
the signature must first declare compatible operand and result kinds and
dimensional behavior.

**Verification status:** implementation and documentation committed;
awaiting Lean and Python CI results.


## Exact rational intervals and sign inference

The interval foundation introduces `RationalInterval`, a closed interval
whose constructor carries proof that its lower endpoint does not exceed its
upper endpoint. Membership is represented by exact rational inequalities.

The sign layer uses evidence-bearing `SignEvidence` cases: strictly
positive, nonnegative, strictly negative, nonpositive, exactly zero, and
sign-indeterminate. The classifier derives one of these cases from endpoint
inequalities; it does not sample values or use floating-point approximations.

Exact interval addition and subtraction are implemented with outward-safe
endpoints and accompanied by containment proofs. Division is gated by
`DivisionSafe`, which requires the divisor interval to lie strictly on one
side of zero; a proof establishes that such an interval cannot contain zero.

**Scope of this milestone:** multiplication interval bounds and interval
division bounds are intentionally left for the next proof layer. They must
be established from signed endpoint cases rather than approximated.

**Verification status:** implementation and documentation committed;
Lean and Python CI must pass before marking this milestone verified.


## Interval multiplication and division

Closed rational intervals now support sign-independent multiplication.
The lower and upper bounds are respectively the minimum and maximum of
the four endpoint products. This handles all sign combinations without
assuming that either operand is positive.

Interval division is defined as multiplication by a reciprocal interval.
The divisor must carry `DivisionSafe` evidence, proving that it lies
strictly above or strictly below zero. Reciprocal endpoints are sorted
explicitly, so the construction handles either sign.

Both operations construct valid ordered intervals, and the Lean
development exposes their well-formedness theorems. The next proof
refinement is the full enclosure theorem showing every product or quotient
of members of the input intervals belongs to the computed output interval.

**Verification status:** implementation and documentation committed;
Lean and Python workflows must pass before marking the milestone verified.
