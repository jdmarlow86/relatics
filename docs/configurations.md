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

## 8. Original design questions — reconciled status

The questions below are retained from the original working model. Sections 9–12 and the Type System specification have since refined several of them. Their status is classified explicitly so that an architectural decision is not mistaken for an implementation or proof.

| Original question | Current status | Reconciled position |
|---|---|---|
| What is the formal data structure for a configuration? | **Resolved architecturally; formal details remain** | The selected direction is the unified typed structure \(\mathfrak S=(E,R,T,C,P,O,\mathcal I,\mathcal K)\), with formation and well-formedness conditions in Section 9. It is not a claim that every arbitrary tuple is valid. |
| How are identity and correspondence defined across states? | **Partially resolved** | Section 9.4 distinguishes literal identity, signature-relative structural isomorphism, and purpose-relative observational equivalence. Section 10 adds a partial identity-continuity map and a separate lineage relation. A universal identity criterion remains open. |
| Can transformations operate on transformations? | **Resolved at the representation level; operational semantics remain open** | A transformation schema can be represented as an entity in an explicitly higher-level model (Section 9.3). This establishes representability, not a general rule for executing transformations on transformations. |
| How are continuous and discrete changes unified? | **Open** | The current transition and configuration framework can describe changes, but no general semantics connecting continuous evolution and discrete transitions has been established. |
| Is time a primitive, a parameter, an ordering, or something derived from transformations? | **Open; deferred** | No universal choice has been made. Time and duration require a dedicated formal treatment in the Type System and dynamics work. |
| What is the appropriate formal definition of invariance? | **Partially resolved** | Invariance is defined relative to a specified class of transformations and a declared property (Section 6). A general typed invariance calculus, including exact, approximate, and equivalence-relative preservation, remains to be developed. |

**Status convention:** “Resolved architecturally” records an accepted design direction; “implemented and tested” requires executable evidence; “partially resolved” means a useful framework exists but important semantics remain; “open” means no decision is yet established. None of these labels alone claims a mathematical proof.


## 9. Unified configuration — proposed formal definition

**Decision:** Unified is the selected foundational direction. This is a working definition, not yet a verified formal result.

A configuration is not merely a bag of entities or a snapshot of change. It is a structured mathematical arrangement in which entities, relations, and transformation schemas are jointly represented under constraints and an interpretation context.

Write:

$$
\mathfrak S=(E,R,T,C,P,O,\mathcal I,\mathcal K)
$$

where:

- $E$ is a typed collection of entities.
- $R$ is a typed collection of relation instances or relation structures.
- $T$ is a typed collection of admissible transformation schemas.
- $C$ is a typed collection of constraints.
- $P$ is a typed collection of properties or predicates.
- $O$ is a typed collection of observations or records.
- $\mathcal I$ is incidence and dependency structure specifying how components participate in one another.
- $\mathcal K$ is the context carrying the signature, model level, interpretation, and relevant scope.

The components are not assumed to be disjoint sets. Their types and roles remain distinct even when an object can be represented in more than one role. The tuple is shorthand for a structured object with well-defined domains, typing maps, and incidence rules; it is not a claim that arbitrary eight-tuples automatically form valid configurations.

### 9.1 Formation and well-formedness

A configuration is well-formed only when its components and their connections satisfy the declared signature and typing rules.

Write:

$$
\operatorname{WF}_{\Sigma,\mathcal K}(\mathfrak S)
$$

for the judgment that $\mathfrak S$ is well-formed under signature $\Sigma$ and context $\mathcal K$.

At minimum, well-formedness requires:

1. Every component has a declared type and model level.
2. Every relation's participants match its declared profile.
3. Every transformation schema has a declared source and target configuration type, or an explicitly stated partial/nondeterministic profile.
4. Every property is attached to an admissible subject and has a declared value type.
5. Every observation has a declared target, value structure, and provenance policy where required.
6. Incidence and dependency references are valid at their declared levels.
7. Constraints are well-typed against the configuration they govern.

Well-formedness is syntactic and structural. It does not by itself establish that the configuration is physically realizable, consistent with every constraint, or empirically accurate.

### 9.2 Admissibility is separate

Let $\operatorname{Adm}_{\mathcal M}(\mathfrak S)$ mean that configuration $\mathfrak S$ is admissible under model $\mathcal M$. Then:

$$
\operatorname{Adm}_{\mathcal M}(\mathfrak S)
\Rightarrow
\operatorname{WF}_{\Sigma,\mathcal K}(\mathfrak S)
$$

is a desired design condition: admissibility presupposes well-formedness. The converse need not hold. A structurally valid configuration may violate a conservation law, boundary condition, or other model constraint.

### 9.3 Transformation schemas and transition events

A transformation schema is part of a configuration's represented dynamics. A transition event is a particular application of a schema.

For a schema $t$:

$$
t:A\rightharpoonup B
$$

the partial arrow indicates that the transformation may be undefined for some inputs. A transition event can be written:

$$
\mathfrak S_A\xrightarrow{t}\mathfrak S_B
$$

when $t$ is defined on $\mathfrak S_A$ and produces $\mathfrak S_B$.

This distinction avoids confusing the rule with its execution. It also allows a configuration to represent available transformation rules without claiming that every possible transition has occurred.

A transformation schema may itself be represented as an entity in a higher-level model, using the explicit representation discipline established in the type-system document. This does not identify its role as a transformation with its higher-level representation as an entity.

### 9.4 Identity and structural equivalence

The type-system specification now distinguishes literal object identity, signature-relative structural isomorphism, and equivalence relative to an explicit observation profile. These distinctions refine the working statements below; they do not yet settle identity across model levels or transformations.

Having the same entities is not sufficient for two configurations to be identical:

$$
E_A=E_B\centernot\Rightarrow\mathfrak S_A=\mathfrak S_B
$$

Their relations, properties, constraints, transformation schemas, observations, or incidence structures may differ.

Relatica should distinguish at least:

- **Literal identity:** the same configuration object.
- **Structural isomorphism:** a type-preserving correspondence that preserves the specified incidence and structure.
- **Equivalence relative to a purpose:** indistinguishability under a declared set of observations or properties.

These notions must not be conflated. In particular, observational equivalence may be weaker than structural isomorphism.

### 9.5 A minimal network example

Let:

$$
E=\{a,b,c\}
$$

and let $R$ contain two directed edges, $r(a,b)$ and $r(b,c)$. Let $T$ contain a schema that adds an admissible edge, and let $C$ contain a constraint forbidding self-loops.

The configuration includes not only the three nodes but also the edge structure, the available edge-addition operation, the no-self-loop constraint, and the context specifying that the edges are directed binary relations over entities.

A second configuration with the same three nodes but edges $r(a,c)$ and $r(c,b)$ is not identical merely because its entity collection is unchanged.

### 9.6 Consequences and research questions

The unified definition makes several investigations possible:

1. **Structural identity:** which components must be preserved for two configurations to count as the same?
2. **Emergence:** which properties are properties of the whole arrangement rather than individual components?
3. **Partial observation:** how can an observation describe only a projection of a configuration?
4. **Rule evolution:** how can transformation schemas themselves change between configurations?
5. **Composition:** under what conditions can two configurations be combined into a larger configuration?
6. **Invariants:** which properties remain preserved under a specified class of transformations?

The definition does not settle these questions; it gives them a common typed setting in which they can be stated and tested.


## 10. Identity through transformation

The type-system specification introduces a provisional identity policy for transitions. The key distinction is between strict identity continuation and broader lineage.

For a transition \(\mathfrak S\xrightarrow{t}\mathfrak S'\), a partial injective map \(\mu_t:E(\mathfrak S)\rightharpoonup E(\mathfrak S')\) records which entities persist as the same entities. A separate relation \(\lambda_t\subseteq E(\mathfrak S)\times E(\mathfrak S')\) records lineage, including split and merge ancestry.

Property change does not by itself break identity, and shared properties do not establish identity. A split or merge is lineage, not automatic identity. The policy is attached to the exact transition and transformation version.

The full provisional definition, consistency conditions, history composition, and open questions are in [the Type System specification](type-system.md#15-identity-through-transformation).


## 11. Model context and representation across levels

A configuration receives meaning within a model context. The type-system specification provisionally defines that context using a level identifier, signature, theory, optional model, local context, and assumptions.

Representations between levels are typed mappings or relations with explicit preservation profiles. They are not identity claims. A representation profile records signature translation, preserved structure or observations, approximation, and validation obligations.

For example, a physical pendulum, its mathematical model, and a numerical simulation occupy distinct representational contexts. Each mapping has its own assumptions and preservation obligations; neither mapping makes the represented objects identical.

See [Model context and representation across levels](type-system.md#16-model-context-and-representation-across-levels) for the provisional definitions and open questions.


## 12. Finite cross-level demonstration: pendulum

The [finite pendulum demonstration](pendulum-model.md) provides an executable example with three distinct contexts: a physical-system description, an idealized mathematical model, and a finite numerical simulation. It declares representation profiles, assumptions, preservation obligations, and testable validation conditions.

The example uses the nonlinear undamped simple-pendulum equation and a fixed-step RK4 simulation. It demonstrates one concrete chain of representation, but does not establish a general representation calculus or a universal error-composition theorem.
