# Provisional Axioms

**Status:** Hypotheses for formalization  
**Version:** 0.1

The following principles are candidates for the foundational theory. They are not yet a complete axiom system. Each must be given precise semantics and tested for independence, consistency, and usefulness.

## Axiom candidate 1 — Co-fundamentality

Entities, relations, and transformations are co-fundamental categories of the framework.

$$
\operatorname{CoFundamental}(E,R,T)
$$

**Intended meaning:** No one category is assumed to be the universal ontological or mathematical starting point.

**Formalization needed:** Define whether this is a property of the signature, a constraint on models, or a methodological principle. Avoid using ordinary equivalence notation for co-fundamentality.

## Axiom candidate 2 — Structural distinction

If two entities are distinct in a model, their distinction must be supported by the model's identity criteria.

$$
A\neq B \Rightarrow \operatorname{Distinguishable}(A,B)
$$

**Intended meaning:** Distinctness should not be arbitrary or undefined.

**Formalization needed:** Specify identity, equality, observational indistinguishability, and structural equivalence. Distinct objects can be indistinguishable under a limited set of observations, so these concepts must not be conflated.

## Axiom candidate 3 — Relation well-formedness

Every relation has a declared arity or participant signature and an interpretation.

$$
R(A_1,\ldots,A_n)
$$

**Intended meaning:** Relations have defined participants and rules for evaluating or interpreting them.

**Formalization needed:** Allow relations whose participants include relations or transformations, while preventing uncontrolled self-reference and type errors.

## Axiom candidate 4 — Transformation validity

A transformation specifies an admissible source, a transition rule, and an admissible target.

$$
T:S_i\rightarrow S_j
$$

**Intended meaning:** A transformation is not merely a change symbol; it has a defined operational meaning.

**Formalization needed:** Decide how to represent partiality, nondeterminism, reversibility, composition, and transformations that modify the rule system itself.

## Axiom candidate 5 — Constraint satisfaction

A valid configuration satisfies all constraints applicable to it.

$$
S\models C
$$

**Intended meaning:** Constraints define which configurations are permitted in a model.

**Formalization needed:** Define satisfaction, scope, conflicting constraints, and whether constraints can evolve.

## Axiom candidate 6 — Emergent properties

A system may have properties not attributable to any component considered in isolation.

**Intended meaning:** The framework must be able to represent collective or higher-level properties.

**Formalization needed:** The earlier shorthand

$$
P(\mathcal{U})\not\equiv\bigcup_i P(E_i)
$$

is not a satisfactory general axiom. A property may be relational, statistical, structural, or scale-dependent. We need a precise definition of emergence relative to a decomposition, component language, and explanatory level.

## 7. Consistency requirements

A future axiom set should be examined for:

- **Consistency:** no contradiction is derivable under the chosen logic.
- **Independence:** determine whether an axiom follows from the others.
- **Satisfiability:** construct at least one model satisfying the axioms.
- **Conservativity:** where possible, identify whether the system adds new consequences in an existing mathematical language.
- **Expressive power:** identify which structures can and cannot be represented.

## 8. Important distinction

An axiom is a starting assumption within a formal system. It is not automatically a fact about physical reality. Physical applications require an interpretation, empirical assumptions, and comparison with observation.