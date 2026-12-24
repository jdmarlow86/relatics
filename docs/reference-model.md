# Executable Reference Model

**Status:** Initial prototype  
**Scope:** Finite directed graphs; not a complete Relatica interpreter.

## Purpose

This prototype makes a narrow part of the proposed composition semantics executable. It is intended to expose ambiguities and counterexamples, not to establish consistency or novelty for the whole Relatica project.

## Implemented concepts

- Finite graph configurations with typed nodes, directed edges, and out-degree constraints.
- Immutable interface-version records, identified by an exact `interface_id@version`.
- Explicit ports, identity identifications, and cross-edges.
- Tagged disjoint union followed by only declared identity quotients.
- Tri-valued guards: true, false, and unknown.
- Structured outcomes: invalid, blocked, undetermined, well-formed but inadmissible, and valid/admissible.
- Preservation of input constraints and edge provenance.
- A global identity-plan validator that computes transitive identity classes and checks explicit distinctness requirements.

## Global identity-class validation

The module `tests/test_global_identity_classes.py` tests three same-typed members:

```text
A::x : Node
B::y : Node
C::z : Node
```

Two identity equations are declared:

$$
A::x\sim B::y,\qquad B::y\sim C::z
$$

A separate global requirement states:

$$
A::x\not\sim C::z
$$

Each identity equation, considered individually, is compatible with the distinctness requirement. Together, their transitive closure puts all three members in one equivalence class, violating the separation requirement.

The new `GlobalIdentityPlan` and `validate_global_identity_plan` are deliberately a plan-level validator, separate from binary `compose`. This distinction matters: the current pairwise composition result does not retain enough global identity and separation metadata to detect every conflict that only emerges across a complete multi-system plan.

The validator currently checks exact type equality on each identity equation, computes equivalence closure, and reports `global_identity_separation_conflict` when a forbidden pair is merged. It is a small prototype, not yet integrated into graph assembly or a complete interface lifecycle.

### Interpretation

This experiment demonstrates a concrete need for **global identity validation** in addition to pairwise interface validation. It does not show that the existing pairwise composition operator itself detects the conflict; the new plan-level representation is an explicit first step toward that capability.

## Deliberate limitations

1. The first prototype supports only node types and directed graph edges.
2. Context mappings, unit conversions, transformation schemas, observations, and general relation profiles are not implemented.
3. The interface version is immutable as a Python value, but persistent version storage and compatibility/migration declarations are not implemented.
4. Guard values are supplied, not evaluated by a logic engine.
5. Constraint checking currently implements only maximum out-degree.
6. Duplicate edges are retained as distinct occurrences.
7. Provenance is attached to edges; richer provenance for quotient nodes and constraints remains future work.
8. Global identity plans are validated separately; plan-level equivalence classes are not yet carried into composed graph configurations.

## Run the tests

From the repository root:

```bash
python -m unittest discover -s tests -v
```

## Interpretation discipline

A passing test suite means only that these examples behave as encoded. It does not prove associativity, soundness, completeness, or consistency of Relatica. Associativity requires additional coherence conditions on interface composition and identity declarations.

## Research history

### Initial execution

The initial six tests covered disjoint composition, explicit shared identity, preserved constraint violations, type mismatch, false guards, and unknown guards.

### Three-configuration composition experiment

A test module, `tests/test_three_way_composition.py`, exercises three finite configurations (A,B,C), each containing a directed edge. Interfaces identify the target of A with the source of B, and the target of B with the source of C.

Both parenthesizations were executed:

$$
(A\oplus B)\oplus C
\qquad\text{and}\qquad
A\oplus(B\oplus C)
$$

The tests cover left-associated transitive identity, right-associated transitive identity, and equality of a directed-chain structural signature for the two results. This is evidence for this finite case only, not a general associativity proof.

The second interface must refer to the exact qualified identifier produced by the first composition. This highlights the need for stable boundary references in future versions.

### Identity-coherence stress test

The module `tests/test_identity_coherence.py` checks a type mismatch encountered at different stages under the two parenthesizations. Both paths reject the attempted construction with an `identity_type_mismatch` diagnostic. This is a rejection-path coherence test for that example only.

### Global identity-class conflict test

The new plan-level experiment goes beyond pairwise type mismatch: all three members have the same type, and both pairwise identity equations are individually valid. The contradiction is introduced by the transitive identity class conflicting with a global distinctness requirement. This tests a separate dimension of coherence: global identity closure must respect separation constraints.


### Converging identity paths and cross-interface conflicts

The module `tests/test_converging_identity_paths.py` adds four members, with three independently declared identity equations converging on a hub:

\[
A::x\sim B::hub,\quad C::z\sim B::hub,\quad D::w\sim B::hub.
\]

Two distinctness requirements are declared by separate interfaces: \(A::x\not\sim C::z\) and \(C::z\not\sim D::w\). Each identity equation considered alone satisfies both separation requirements. The complete identity closure violates both.

Identity equations and distinctness constraints now carry a `declared_by` provenance label. The validator includes the declaring interface in separation-conflict diagnostics. The tests also permute the order of identity equations to check that the conflict result is order-independent for this example.

This remains a finite plan-level experiment. It does not yet establish general confluence, nor does it integrate identity plans into graph assembly.
