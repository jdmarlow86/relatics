# Relatica Type System

**Specification:** 0.2  
**Status:** Proposed formal core — open to revision  
**Purpose:** Define the kinds of expressions Relatica permits and the conditions under which they are well-typed.

> A notation becomes a language only when its expressions have precise formation rules.

## 1. Design choice

The current proposal is a **contextual, many-sorted type system with typed constructors for relations, transformations, and configurations**.

- **Many-sorted:** different kinds of objects have distinct declared types.
- **Contextual:** typing is evaluated relative to a model signature and a local declaration context.
- **Compositional:** complex expressions are built from smaller expressions using typed constructors.
- **Extensible:** a model may introduce domain-specific types without changing the core grammar.

This is a design proposal, not a claim that Relatica has already achieved a complete or novel type theory. It borrows familiar techniques from many-sorted logic, typed lambda calculi, and algebraic specification. Its distinctiveness must be demonstrated through formal results and useful applications.

## 2. Three layers: signature, context, model

Relatica should distinguish three things that are easy to conflate.

### 2.1 Signature

A signature declares the available types and operation symbols. Write:

$$
\Sigma = (\mathsf{Sorts},\mathsf{Symbols},\mathsf{Arities})
$$

A signature tells us, for example, that there is an entity sort, a relation constructor, and a transformation constructor. It does not by itself provide the actual entities or explain what they mean.

### 2.2 Context

A context records the variables and their types that are currently in scope:

$$
\Gamma = x_1:A_1,\;x_2:A_2,\;\ldots,\;x_n:A_n
$$

For example:

$$
\Gamma = a:E,\;b:E,\;r:R(E,E)
$$

This says that a and b are entity-typed variables and r is a binary relation accepting two entities.

### 2.3 Model

A model interprets the declared types and symbols:

$$
\mathcal{M}\models\Sigma
$$

Informally, a model supplies domains for the sorts and interpretations for the operations while respecting the signature. Multiple models may satisfy the same signature.

**Key distinction:** a signature declares what can be expressed; a context tracks what is available in an expression; a model gives the symbols an interpretation.

## 3. Core sorts

The six initial categories remain the core vocabulary:

| Sort | Name | Role |
|---|---|---|
| $E$ | Entity | A distinguishable participant in a model |
| $R$ | Relation | A structured association with a declared participant profile |
| $T$ | Transformation | A typed operation between configurations or states |
| $C$ | Constraint | A condition that a configuration may satisfy or violate |
| $P$ | Property | A typed attribute or predicate associated with an object |
| $O$ | Observation | A typed record or measurement of a system |

These names are **sort constructors or sort families**, not necessarily six disjoint universal sets. In particular, relations and transformations may be represented as entities at a higher model level. That representation must be explicit rather than silently identifying their types.

## 4. Parameterized type constructors

Some categories need more information than a single letter can carry.

### 4.1 Relation profiles

A relation has an ordered participant profile:

$$
R(A_1,\ldots,A_n)
$$

For a binary relation on entities:

$$
r:R(E,E)
$$

For a relation between an entity and a property:

$$
q:R(E,P(E))
$$

The profile records expected input types. Whether a particular relation is directed, symmetric, reflexive, or otherwise constrained is separate semantic information.

### 4.2 Configuration types

A configuration type records the structure of a system. Use the provisional constructor:

$$
\operatorname{Cfg}(\mathcal{E},\mathcal{R},\mathcal{T},\mathcal{C},\mathcal{P},\mathcal{O})
$$

The arguments denote typed collections or components, not merely six unstructured sets. A full definition must also specify incidence, identity, scope, and dependency information.

A configuration may be treated as an entity in a larger model, but the two views are not identical:

$$
S:\operatorname{Cfg}(\ldots)
\qquad
\operatorname{asEntity}(S):E
$$

The notation asEntity is illustrative. Its typing and semantics still need definition.

### 4.3 Transformation profiles

A transformation maps a source configuration type to a target configuration type:

$$
T:A\rightarrow B
$$

For example:

$$
T:S_0\rightarrow S_1
$$

This signature alone does not say whether T is total, partial, deterministic, probabilistic, continuous, or reversible. Those are additional properties of the transformation.

### 4.4 Property and observation profiles

Properties and observations also need explicit domains and value types. A property may be modeled as a function:

$$
p:A\rightarrow V
$$

where A is an object type and V is a value type. A predicate-valued property instead has type:

$$
p:A\rightarrow\mathsf{Bool}
$$

An observation may record a value together with provenance, method, and uncertainty. Those fields should be explicit in a later measurement specification.

## 5. Typing judgments

The central judgment is:

$$
\Gamma\vdash_{\Sigma} e:A
$$

Read: under signature Σ and context Γ, expression e has type A.

The judgment is a claim that must follow from the formation rules. It is not merely a label attached to an expression.

### Rule 1 — Variable

If x is declared with type A in Γ, then:

$$
\frac{x:A\in\Gamma}
{\Gamma\vdash_{\Sigma}x:A}
$$

### Rule 2 — Relation application

If r has the required relation profile and each participant has its declared type, the application is well-typed:

$$
\frac{
\Gamma\vdash r:R(A_1,\ldots,A_n)
\quad
\Gamma\vdash a_i:A_i\;(1\leq i\leq n)
}{
\Gamma\vdash r(a_1,\ldots,a_n):\mathsf{Prop}
}
$$

Here Prop is a proposed logical proposition sort. It is introduced because applying a relation should produce a truth-valued assertion, not another relation symbol. Whether Relatica uses propositions as a separate sort or embeds them in a logic remains a foundational decision.

### Rule 3 — Transformation application

For a transformation t:A→B:

$$
\frac{
\Gamma\vdash t:A\rightarrow B
\quad
\Gamma\vdash s:A
}{
\Gamma\vdash t(s):B
}
$$

This rule assumes t is defined for s. For partial transformations, an explicit definedness judgment or option-valued result will be required.

### Rule 4 — Composition

If the output type of one transformation matches the input type of the next:

$$
\frac{
\Gamma\vdash t_1:A\rightarrow B
\quad
\Gamma\vdash t_2:B\rightarrow C
}{
\Gamma\vdash t_2\circ t_1:A\rightarrow C
}
$$

The rightmost transformation acts first.

### Rule 5 — Constraint satisfaction

A satisfaction judgment is distinct from an ordinary type judgment:

$$
\mathcal{M},s\models c
$$

It means configuration s satisfies constraint c in model M. The types of s and c must be compatible, but satisfaction is a semantic claim, not simply a type.

## 6. Type checking versus truth

A crucial distinction:

- **Well-typed:** the expression is structurally valid.
- **Defined:** its operations have an interpretation for the supplied inputs.
- **True or satisfied:** its proposition holds in a particular model or configuration.

For example, a relation application can be well-typed even if it is false in the chosen model. A transformation application can be well-typed by signature but undefined for a particular input if the transformation is partial.

Relatica must not treat these three conditions as interchangeable.

## 7. Nesting and model levels

A relation can be studied as an object in a meta-model. A transformation can also be represented and analyzed by another model. This is useful, but unrestricted self-reference risks paradoxes or ill-founded definitions.

The proposed safeguard is to make model levels or universes explicit:

$$
E_0, E_1, E_2,\ldots
$$

An object at level n may describe structures from a lower level, subject to declared rules. This notation is only a proposal; a formal universe hierarchy must define permitted dependencies and whether levels can be cumulative.

Do not assume that every object can contain itself, or that every type can be an element of itself.

## 8. Worked example: a simple network

Let a model contain three nodes and two directed connections:

$$
\Gamma = a:E,\;b:E,\;c:E,\;r:R(E,E)
$$

Then the following applications are well-typed:

$$
r(a,b),\qquad r(b,c)
$$

A transformation that adds a connection could have a signature such as:

$$
\operatorname{addEdge}:\operatorname{Cfg}(G)\rightarrow\operatorname{Cfg}(G')
$$

This last expression is schematic: a proper definition must distinguish the general configuration type from the particular source and target configurations, and specify the conditions under which adding an edge is permitted.

The example illustrates the intended separation between node types, relation profiles, and transformations over whole configurations.

## 9. What the type system should reject

A type checker should reject, or require an explicit conversion for:

1. Applying a binary entity relation to three arguments.
2. Passing a property where a transformation requires a configuration.
3. Composing transformations whose intermediate types do not match.
4. Using an undeclared symbol.
5. Applying a partial transformation without accounting for its definedness.
6. Mixing model levels without an explicit, valid lifting or representation rule.

A strong type system is defined as much by what it prevents as by what it permits.

## 10. Decisions still open

| Question | Current position |
|---|---|
| Are the six categories disjoint? | No such assumption; overlap and representation across levels need formal treatment |
| Are relations first-class objects? | They can be represented as objects in an explicitly higher-level model |
| Can transformations act on relations? | Yes in principle, subject to typed signatures |
| Are configurations primitive? | Not yet decided; currently a structured constructor |
| Are transformations total? | No universal assumption; partiality must be representable |
| Is time a primitive type? | Deferred to the time and dynamics specification |
| Which logic is used? | Open; propositions and satisfaction need a precise foundation |

## 11. Formalization tests

Before calling this type system stable, we should:

1. Give a precise grammar for signatures, contexts, types, and terms.
2. State all typing rules in one consistent notation.
3. Define substitution and prove or test preservation of typing.
4. Define semantics for every core constructor.
5. Check that typing is sound with respect to the chosen semantics.
6. Construct small models and test both accepted and rejected expressions.
7. Compare the resulting system with many-sorted first-order logic, simple type theory, dependent type theory, and categorical formulations.

Two especially important metatheoretic goals are:

- **Preservation:** a valid transformation of a well-typed term does not silently change its type.
- **Progress:** a well-typed executable expression is either a result or can take a valid next step, under the chosen operational semantics.

These properties require a specified evaluation model; they are not automatically true for every possible Relatica design.

## 12. Milestone 2 exit criteria

The type-system milestone is complete only when Relatica has:

- A fixed grammar for its core declarations.
- A declared signature and context structure.
- Explicit formation and typing rules.
- A semantics for the core types and constructors.
- At least one fully worked model.
- Examples of both valid and invalid expressions.
- A documented account of what is borrowed from existing type theories and what, if anything, is new.

**Current conclusion:** Relatica now has a proposed architecture for a type system. It does not yet have a fully specified or verified type theory. The next task is to turn this architecture into a small, internally consistent formal core.
