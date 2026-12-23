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


## Three-configuration composition experiment

A second test module, `tests/test_three_way_composition.py`, exercises three finite configurations (A,B,C), each containing a directed edge. The interfaces identify the target of A with the source of B, and the target of B with the source of C.

Both parenthesizations were executed:

[
(A\oplus B)\oplus C
\qquad\text{and}\qquad
A\oplus(B\oplus C)
]

All three tests passed:
- left-associated transitive identity;
- right-associated transitive identity;
- equality of a directed-chain structural signature for the two results.

For this particular directed-path example, the signature (node count, edge count, and sorted in/out-degree profile) determines the path shape up to isomorphism. This is evidence for this finite case only, not a general associativity proof.

### Important implementation observation

The second interface must refer to the exact qualified identifier produced by the first composition. For example, after composing B with C, the representative for their identified node is `A::b` in the resulting configuration. Referring instead to a guessed source-side name produces an unresolved-identification diagnostic. This is a useful reminder that composition outputs need explicit, stable boundary references if later composition is to be ergonomic and robust.

### Current conclusion

The tested chain composition is associative up to graph isomorphism under the explicit, coherent identifications used here. General associativity remains open. A stronger test suite should compare complete graph isomorphism, preserve equivalence-class provenance, and generate multiple finite configurations and interfaces.


## Identity-coherence stress test

The module `tests/test_identity_coherence.py` adds a deliberately conflicting three-configuration case:

- A and B declare compatible `Node` boundary entities.
- B's next boundary entity is also `Node`.
- C declares the entity to be identified with that boundary as `Temperature`.

The left-associated path accepts A+B, then rejects the attempted identification with C. The right-associated path rejects B+C immediately. The full three-test module checks that both parenthesizations ultimately reject the construction with an `identity_type_mismatch` diagnostic.

**Interpretation:** this is a successful rejection-path coherence test. It shows that, for this example, grouping changes when the conflict is detected but not the final acceptance decision. It does not establish general coherence or associativity.

### Candidate coherence condition

For a fixed family of configurations and a fixed global set of intended identity equations, intermediate composition should preserve enough typed identity information that every parenthesization yields the same result class (accepted, rejected, or unresolved), and accepted results should be isomorphic while preserving types, relations, constraints, and provenance.

This candidate needs a formal definition of global interface compatibility and a canonical comparison of failure diagnostics before it can become a Relatica law.
