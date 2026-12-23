# Unified Foundations

**Status:** Proposed foundation  
**Version:** 0.1

## 1. The unified starting point

Relatica begins with three co-fundamental element types:

- **Entity (E):** distinguishability or existence within a model.
- **Relation (R):** association or structure connecting participants.
- **Transformation (T):** a rule-governed transition between configurations.

The term *co-fundamental* means that the framework does not assume one of these categories is the universal starting point. It does not mean the categories are interchangeable, identical, or mathematically equivalent.

A relation may connect entities, properties, states, or other relations. A transformation may act on entities or entire configurations. Relations and transformations may themselves be studied as entities in a higher-level model.

## 2. The six initial element types

| Symbol | Name | Working definition | Example |
|---|---|---|---|
| E | Entity | A distinguishable participant in a model | Particle, number, field |
| R | Relation | A structured association among participants | Bond, ordering, distance |
| T | Transformation | A transition rule between configurations | Rotation, reaction, time evolution |
| C | Constraint | A condition defining admissibility | Conservation law, boundary condition |
| P | Property | An attribute or invariant of an element | Mass, charge, symmetry |
| O | Observation | A measurement or accessible description | Position reading, detector result |

These are **types** in the proposed language, not necessarily six disjoint sets. For example, a transformation may have properties, be observed, be constrained, and participate in relations.

## 3. A provisional universe signature

We introduce the signature:

$$
\mathcal{U} =
(\mathcal{E},\mathcal{R},\mathcal{T},
\mathcal{C},\mathcal{P},\mathcal{O},\Sigma)
$$

where each calligraphic collection represents the elements of the corresponding type, and $\Sigma$ represents the structural rules and typing judgments of a model.

A signature specifies the kinds of elements and operations available. A **model** supplies actual elements, relations, transformations, and interpretations satisfying the signature's rules.

The notation is provisional. A future formalization may use a many-sorted logic, dependent type theory, category-theoretic structure, or another suitable foundation.

## 4. Co-fundamentality is not equivalence

The initial shorthand $E \sim R \sim T$ is withdrawn because the symbol $\sim$ commonly denotes an equivalence relation. Equivalence has specific mathematical requirements, including reflexivity, symmetry, and transitivity.

Instead, write in prose:

$$
\operatorname{CoFundamental}(E,R,T)
$$

This is currently a declaration of design intent, not a predicate with a completed formal semantics.

## 5. Structural nesting and levels

Relatica should permit a system to be modeled at different levels:

- A molecule may be an entity in a chemical model.
- Its atoms may be entities in a lower-level model.
- The molecule may be represented as a configuration of atoms and bonds.
- That entire configuration may be treated as an entity in a higher-level model.

The same principle may apply to relations and transformations. This suggests the need for explicit model boundaries, levels, or contexts so that self-reference and circular definitions are handled rigorously rather than accidentally.

## 6. Open formal questions

1. Are the six types primitive, or can some be defined in terms of others?
2. Are types disjoint, overlapping, or context-dependent?
3. What constitutes identity across model levels?
4. Can a relation have itself as a participant?
5. How are recursive and self-referential structures represented?
6. What formal foundation best supports the intended universality?

These questions remain open. No answer should be assumed merely because a notation is convenient.