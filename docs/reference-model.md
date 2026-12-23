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

## Deliberate limitations

1. The first prototype supports only node types and directed graph edges.
2. Context mappings, unit conversions, transformation schemas, observations, and general relation profiles are not implemented.
3. The interface version is immutable as a Python value, but persistent version storage and compatibility/migration declarations are not implemented.
4. Guard values are supplied, not evaluated by a logic engine.
5. Constraint checking currently implements only maximum out-degree.
6. Duplicate edges are retained as distinct occurrences.
7. Provenance is attached to edges; richer provenance for quotient nodes and constraints remains future work.

## Run the tests

From the repository root:

```bash
python -m unittest discover -s tests -v
```

The tests cover disjoint composition, explicit shared identity, preserved constraint violations, type mismatch, false guards, and unknown guards.

## Interpretation

A passing test suite means only that these examples behave as encoded. It does not prove associativity, soundness, completeness, or consistency of Relatica. In particular, associativity requires additional coherence conditions on interface composition and identity declarations. The next research step is to construct nested three-configuration examples and test when the two parenthesizations are isomorphic.


## Initial execution result

Executed with Python's standard-library unittest runner:

```text
Ran 6 tests in 0.001s
OK
```

All six currently defined example tests passed: disjoint composition, explicit shared identity, preserved constraint violation, type mismatch, false guard, and unknown guard. This confirms those test cases pass; it does not establish general correctness or associativity.
