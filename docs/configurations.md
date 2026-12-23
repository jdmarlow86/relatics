# States & Configurations

**Status:** Working model  
**Version:** 0.1

## 1. From elements to configurations

A system is not adequately described by an unordered list of its components. Its structure and organization matter.

A **configuration** is intended to represent participating elements together with their typed relationships, properties, constraints, and relevant observations.

A provisional shorthand is:

$$
S=\{E,R,T,C,P,O\}
$$

This notation is only schematic. A rigorous configuration will need typed collections, incidence information, scopes, and possibly a model context. The same elements arranged differently may constitute different configurations.

## 2. State transitions

A system may evolve through a sequence of transformations:

$$
S_0\xrightarrow{T_1}S_1
\xrightarrow{T_2}S_2
$$

A transition must identify:

- The source configuration.
- The transformation rule.
- The target configuration.
- The constraints governing the transition.

A transformation may be deterministic or nondeterministic, reversible or irreversible, continuous or discrete. These distinctions should be explicit in a model.

## 3. Change categories

We propose distinguishing several kinds of change:

| Symbol | Category | Working meaning |
|---|---|---|
| $\Delta E$ | Entity change | Entities appear, disappear, or change identity |
| $\Delta R$ | Relational change | Connections or relational structure change |
| $\Delta T$ | Rule change | Available transformation rules change |
| $\Delta C$ | Constraint change | Admissibility conditions change |
| $\Delta P$ | Property change | Property values or assignments change |
| $\Delta O$ | Observation change | Available observations or records change |

These are labels for classes of change, not yet defined operators.

## 4. Change within rules versus change of rules

A key research distinction is between:

**State evolution:** A configuration changes while its governing rules remain fixed.

$$
S_0\xrightarrow{T}S_1
$$

**Rule evolution:** The transformation or constraint structure itself changes.

$$
\Sigma_0\xrightarrow{T_\Sigma}\Sigma_1
$$

This distinction may be useful for describing learning systems, biological development, adaptive networks, evolving institutions, and theories whose laws or rules are themselves under study.

It must not be assumed that physical laws literally evolve in every such application. The notation only provides a way to model changing rule structures when justified.

## 5. Configuration difference

The expression $S_1-S_0$ is not generally meaningful for arbitrary configurations. Unlike vectors or sets with a specified algebraic structure, configurations do not automatically support subtraction.

A future difference operator should report structured changes, perhaps as:

$$
\Delta(S_0,S_1)=
(\text{added},\text{removed},\text{modified},\text{preserved})
$$

This is a proposed data shape, not a completed definition. We must decide how identity and correspondence between elements are established across configurations.

## 6. Invariants

An invariant is a property preserved under a specified class of transformations.

If $I$ is an invariant of transformation $T$, then informally:

$$
I(S)=I(T(S))
$$

A formal definition must state the domain of $T$, the meaning of I, and whether equality is exact, approximate, or equivalence under a chosen relation.

Invariants may become a bridge to conservation laws, symmetry, and the study of dynamical systems.

## 7. Example: a pendulum

A pendulum model may include:

- Entities: bob, support, Earth.
- Relations: attachment, spatial position, gravitational interaction.
- Properties: mass, length, angular position.
- Constraints: fixed string length, support conditions.
- Transformations: evolution from one state to another.
- Observations: measured angular position and time.

Conventional mechanics provides a mathematical model for this system. Relatica's challenge is to encode the same structure, derive or represent the dynamics, and make the correspondence precise.

## 8. Open questions

1. What is the formal data structure for a configuration?
2. How are identity and correspondence defined across states?
3. Can transformations operate on transformations?
4. How are continuous and discrete changes unified?
5. Is time a primitive, a parameter, an ordering, or something derived from transformations?
6. What is the appropriate formal definition of invariance?