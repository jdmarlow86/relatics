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

## 2. Signature, context, theory, and model

These four layers have distinct jobs. In particular, a signature declares a vocabulary; it does not assert that any particular proposition is true.

### 2.1 Signature

A many-sorted signature is provisionally:

\[
\Sigma=(\mathsf{Sorts},\mathsf{Fun},\mathsf{Rel})
\]

where:
- \(\mathsf{Sorts}\) is a collection of sort symbols.
- \(\mathsf{Fun}\) is a collection of function symbols, each with a declared input profile and output sort.
- \(\mathsf{Rel}\) is a collection of relation symbols, each with a declared participant profile.

For example, a signature may declare sorts \(E\) and \(\mathsf{Bool}\), a constant \(a:E\), a function \(f:E\to E\), and a binary relation \(r:E\times E\).

The signature specifies arity and typing, not the values of \(a\), the behavior of \(f\), or which pairs satisfy \(r\). It also does not, by itself, assert domain laws such as symmetry or transitivity. Such laws belong to a theory or are properties of a particular interpretation.

### 2.2 Context

A context records locally available variables and their types:

\[
\Gamma=x_1:A_1,\ldots,x_n:A_n.
\]

For example, \(\Gamma=a:E,b:E\) allows expressions involving the two entity-typed variables. A context is relative to a signature; it does not create new global sort or operation declarations.

### 2.3 Theory

A theory adds axioms or sentences stated in the language of a signature:

\[
\mathcal T=(\Sigma,\mathsf{Ax})
\]

where \(\mathsf{Ax}\) is a set of well-formed sentences over \(\Sigma\). For example, symmetry of a binary relation can be expressed as an axiom. This separates the vocabulary from additional laws imposed on its interpretations.

The exact logic, syntax of sentences, and treatment of partial or higher-order constructions remain open design decisions.

### 2.4 Model

A model for a signature \(\Sigma\) assigns:
- a nonempty carrier domain \(D_A\) to each sort \(A\), under the current classical many-sorted convention;
- an interpretation of each function symbol as a function of its declared profile;
- an interpretation of each relation symbol as a relation on the appropriate product of domains.

Write \(\mathcal M\models\Sigma\) when these assignments respect the signature's typing requirements. For a theory, \(\mathcal M\models\mathcal T\) additionally means every axiom in \(\mathsf{Ax}\) is true in \(\mathcal M\).

Thus:

\[
\text{signature: vocabulary and profiles}
\]
\[
\text{theory: vocabulary plus axioms}
\]
\[
\text{model: domains and interpretations}
\]
\[
\text{context: local variables in scope}
\]

A single signature can have many non-isomorphic models. A theory can have no models if its axioms are inconsistent. A model can interpret the same signature differently from another model without changing the declared vocabulary.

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

## 10. Original design decisions — reconciled status

The table preserves the original design questions while incorporating decisions and prototypes developed since this section was first written. “Resolved” here means the architectural question has a current answer; it does not imply that the entire formal theory is complete.

| Original question | Current status | Current position and remaining obligation |
|---|---|---|
| Are the six categories disjoint? | **Resolved architecturally** | No. Core categories are typed roles/sort families and are not assumed to be six disjoint universal sets. Cross-level representation remains explicit. |
| Are relations first-class objects? | **Resolved architecturally** | Relations may be represented as entities in an explicitly higher-level model. Their relational role is not thereby erased or identified with the representation. |
| Can transformations act on relations? | **Partially resolved** | Typed representation and transformation schemas provide the intended route. A general, formally specified higher-order transformation semantics remains open. |
| Are configurations primitive? | **Resolved architecturally** | The selected direction is a unified, typed configuration constructor with explicit incidence and context; see Section 14 and States & Configurations. Its complete formation theory remains under development. |
| Are transformations total? | **Resolved architecturally and supported by the executable subset** | No. Partial application and explicit failure are representable. This does not establish that every future transformation implementation is correct or total. |
| Is time a primitive type? | **Open; deferred** | No universal choice has been made. Time, ordering, duration, and dynamics require a dedicated formal treatment. |
| Which logic is used? | **Open** | The current many-sorted convention supplies a working typing framework, but the logic of propositions, satisfaction, partiality, and higher-order constructions has not been finalized. |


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


## 13. Foundational refinement — explicit nesting, derived time, hybrid logic

**Decision status:** selected as the working direction for v0.2.1; definitions remain provisional.

### 13.1 Explicit nesting and model levels

Relatica uses explicit model levels rather than unrestricted self-membership. Write $\mathcal U_n$ for a universe or domain of discourse at level n, and introduce a representation map:

$$
\iota_n:\mathcal U_n\rightarrow\mathcal U_{n+1}
$$

The map represents lower-level objects in a higher-level model. It does not assert that the source and representation are identical, nor does it require literal set inclusion between universes.

A level discipline should enforce:

1. Every declaration has a level.
2. Cross-level reference is permitted only through a declared representation, interpretation, or encoding map.
3. Representation does not imply identity or preservation of every property.
4. Meta-models may describe lower-level signatures, rules, and models.
5. Self-reference is allowed only through explicitly typed encodings and consistency conditions; unrestricted type-in-type is not assumed.

A future formal account must specify whether levels are cumulative, predicative, or implemented through another universe discipline. It must also state which properties each representation map preserves.

### 13.2 Derived temporal structure

The working foundation does not make a universal clock or real-valued time primitive. Instead, histories are built from transitions between configurations.

A history can be represented schematically as:

$$
H=(S_0\xrightarrow{t_0}S_1\xrightarrow{t_1}S_2\cdots)
$$

A precedence relation $\prec_H$ may be induced by position in a history, provided the history has a well-defined transition order. This gives an ordering of events, not a duration.

Duration requires additional structure. A model may provide a temporal measure:

$$
\tau_H:\operatorname{Events}(H)\times\operatorname{Events}(H)
\rightharpoonup \mathbb R_{\geq0}
$$

The partial arrow indicates that duration need not be defined for every event pair. A clock is then a particular measurement process or subsystem, not the definition of time itself.

Important limitations:

- A static configuration alone does not establish elapsed time.
- Absence of modeled transitions does not prove that physical time does not exist.
- Branching histories may not admit one global linear ordering.
- Relativistic applications require observer- and spacetime-aware temporal structure; a single universal sequence must not be presumed.

Thus the refined position is: **derive temporal ordering from histories of transformations; permit duration, clocks, and spacetime structures as explicitly declared model-level constructs.**

### 13.3 Hybrid logic through explicit logical profiles

Relatica should not silently combine incompatible inference rules. Instead, each reasoning context declares a logical profile:

$$
\Lambda=(L,\mathcal A,\mathcal I)
$$

where $L$ identifies a logic, $\mathcal A$ its assumptions or axiom set, and $\mathcal I$ its interpretation or semantics.

A derivability judgment becomes:

$$
\Gamma\vdash_{\Sigma,\Lambda}\phi
$$

Candidate profiles include classical, intuitionistic, modal, temporal, probabilistic, and paraconsistent systems. They are not automatically interchangeable.

Movement between profiles requires an explicit translation or interpretation. For a translation $F:L_1\rightarrow L_2$, Relatica must state and prove or test the desired preservation property—for example, preservation of derivability, validity, or selected connectives. A translation does not generally mean every theorem transfers unchanged.

A useful implementation may have a common interface for propositions, assumptions, and proof results while retaining logic-specific inference and semantics underneath.

### 13.4 Interaction between the three choices

The three decisions have separate responsibilities:

- **Nesting** determines the level at which a structure is represented or discussed.
- **Dynamics** supplies histories and a basis for derived temporal order.
- **Logical profiles** determine which inferences are licensed about those structures and histories.

They must remain orthogonal. For example, a higher-level model may reason temporally about a lower-level history using a declared temporal logic, but this must not silently change the lower-level model's own time structure or logic.

### 13.5 Revised open questions

1. Are universe levels cumulative, or are they separate domains linked by representation maps?
2. Which properties must representation maps preserve?
3. Should histories be linear, branching, or support both?
4. What additional structure makes duration additive or metric-like?
5. How are incompatible logical profiles compared without collapsing their semantics?
6. Which translations between logical profiles are sound, complete, or merely useful?

These questions are research obligations, not settled results.

**Reconciled status:** (1) **Partially resolved** — explicit model-level contexts are defined, but universe/cumulativity rules are not fixed. (2) **Partially resolved** — representation profiles identify preservation obligations, but a general preservation theory is open. (3) **Partially resolved** — identity maps compose along a declared history; the allowed global history structure (linear, branching, or both) is not fixed. (4) **Open** — additive or metric duration semantics are not established. (5) **Open** — no universal comparison semantics for incompatible logical profiles has been selected. (6) **Open** — soundness and completeness of translations between logical profiles remain to be established.


## 14. Unified configuration as a typed structure

The configuration proposal is refined in [States & Configurations](configurations.md). Its provisional constructor is:

$$
\operatorname{Cfg}(E,R,T,C,P,O,\mathcal I,\mathcal K)
$$

This is a structured type constructor, not an untyped tuple. Its arguments must carry declared component types, incidence information, and context.

A configuration term $s$ is admitted only when its component declarations and incidence data satisfy the formation rules of its signature. We write:

$$
\Gamma\vdash_{\Sigma}s:
\operatorname{Cfg}(E,R,T,C,P,O,\mathcal I,\mathcal K)
$$

This judgment establishes well-typedness, not constraint satisfaction or physical realizability.

### 14.1 Two distinct judgments

Structural well-formedness:

$$
\operatorname{WF}_{\Sigma,\mathcal K}(s)
$$

Model-relative admissibility:

$$
\mathcal M\models\operatorname{Adm}(s)
$$

The intended discipline is that admissibility is defined only for well-formed configurations. A well-formed configuration may nevertheless violate a model's constraints.

### 14.2 Transformation schemas and events

A transformation schema belongs to the represented dynamics of a configuration. Its application is a transition event:

$$
t:A\rightharpoonup B
\qquad
s_A\xrightarrow{t}s_B
$$

The schema and the event are distinct typed notions. The schema may be represented as an entity in a higher-level model only through an explicit level-changing representation map.

### 14.3 Identity is not entity-set equality

Two configurations with the same entity collection need not be identical. Relations, properties, constraints, transformation schemas, observations, and incidence structure can differ.

Relatica should eventually distinguish literal identity, structural isomorphism, and equivalence relative to a declared observational purpose. These are separate relations and require separate definitions.


## 11. Identity, isomorphism, and observational equivalence

Relatica must not use the word *same* without specifying the relevant notion.

### 11.1 Object identity

Within a model, each carrier element is an individual object. Equality \(a=b\) in a sort means that the two terms denote the very same element of that carrier. Equality is interpreted as actual identity, not merely similarity of properties.

For configurations and other structured objects, literal identity likewise means one and the same object, not merely two objects with matching descriptions.

Identity is sort-respecting. Expressions of unrelated sorts cannot be equated without an explicit representation or coercion construction. A cross-level representation relation does not, by itself, make the represented object identical to its representation.

### 11.2 Structural isomorphism

Two structures may be distinct yet structurally isomorphic. For structures \(\mathcal A\) and \(\mathcal B\) over the same signature, an isomorphism is a family of bijections between corresponding sort domains that preserves and reflects all interpreted function and relation symbols.

For configurations, this means a type-preserving bijection of their components that preserves the structure explicitly included in the chosen configuration signature: incidence, relations, properties, constraints, and any other declared structure.

Write:

\[
\mathcal A\cong_\Sigma\mathcal B.
\]

The subscript matters: isomorphism is relative to the vocabulary whose structure must be preserved. Omitting observations from that vocabulary, for example, may permit an isomorphism that would fail under a richer signature.

### 11.3 Observational equivalence

Two structures may be indistinguishable to a restricted observer even when they are not isomorphic.

Let \(\mathcal O\) be a declared observation language or observation profile. Define:

\[
\mathcal A\equiv_{\mathcal O}\mathcal B
\]

when the structures agree on every observation expressible in \(\mathcal O\), under a specified comparison of observation results.

The observation profile must state what can be measured, which parameters and contexts are fixed, and whether equality means exact equality, equality within tolerance, or agreement under another metric. Without those choices, observational equivalence is underspecified.

In general, observational equivalence need not imply isomorphism:

\[
\mathcal A\equiv_{\mathcal O}\mathcal B
\centernot\Rightarrow
\mathcal A\cong_\Sigma\mathcal B.
\]

### 11.4 Relationship between the notions

- Literal identity is the strongest claim: one object is itself.
- Isomorphism is a structure-preserving correspondence between possibly distinct objects.
- Observational equivalence is relative to a restricted observation profile and may ignore structural differences.

These are not interchangeable. In particular, a composition interface that declares two references identical makes a stronger claim than one that merely relates them or declares them observationally equivalent.

### 11.5 Identity and the global composition validator

The executable reference model currently treats explicit identity equations as generators of equivalence classes and checks them against declared distinctness constraints. This is a plan-level finite prototype, not yet a complete semantics for identity across arbitrary Relatica sorts or model levels.

The formal distinction above gives that work a target: identity equations must denote actual identification; structural isomorphism must remain a separate comparison; observational equivalence must be indexed by an explicit observation profile.


## 15. Identity through transformation

**Status:** Provisional semantic framework; not yet a complete identity theory.

A transformation changes a configuration. It does not follow that every entity in the source is destroyed, nor that every entity in the target is numerically identical to a source entity. Relatica therefore distinguishes the identity of an entity from the continuity, lineage, or similarity relation connecting entities across a transition.

### 15.1 Configurations and entity domains

Let source and target configurations have entity domains:

\[
E_S=E(\mathfrak S),\qquad E_{S'}=E(\mathfrak S').
\]

A transformation schema has a possibly partial application:

\[
t:A\rightharpoonup B.
\]

For a particular defined transition:

\[
\mathfrak S\xrightarrow{t}\mathfrak S',
\]

Relatica may declare an identity-continuity map:

\[
\mu_t:E_S\rightharpoonup E_{S'}.
\]

The map is partial because some source entities may cease to exist in the target. Its domain is the set of source entities declared to persist through this transition.

For strict one-to-one persistence, require injectivity on that domain:

\[
\mu_t(e_1)=\mu_t(e_2)\Rightarrow e_1=e_2.
\]

This prevents two distinct source entities from silently becoming one entity under a rule that claims identity preservation.

The map is not inferred merely because source and target entities have matching properties, names, positions, or types. It is part of the transformation's declared identity policy or is established by an explicit semantic rule.

### 15.2 Identity is not state equality

An entity may persist while its properties change. If \(e' = \mu_t(e)\), it does not follow that every property value is unchanged:

\[
\operatorname{IdentityContinuation}_t(e,e')
\centernot\Rightarrow
P_S(e)=P_{S'}(e').
\]

Conversely, two distinct entities may have exactly the same observed properties without being identical.

Thus Relatica must distinguish:
- entity identity across a transition;
- state or property change of a persisting entity;
- qualitative similarity between distinct entities;
- observational equivalence under a declared observation profile.

Identity continuity is a claim about which entity persists, not a claim that its state remains constant.

### 15.3 Four transformation outcomes

The identity policy for a transition may classify entities as follows:

| Outcome | Formal shape | Meaning |
|---|---|---|
| Persistence | one source ↔ one target | Same entity continues |
| Creation | no source → one target | New entity appears |
| Termination | one source → no target | Entity does not continue |
| Split or merge | one-to-many or many-to-one lineage | New identity policy required |

For split and merge, a general lineage relation is more expressive than a function:

\[
\lambda_t\subseteq E_S\times E_{S'}.
\]

A lineage relation records which target entities descend from which source entities. It does not, by itself, assert identity. A split may produce several descendants without any one of them being numerically identical to the original; a merge may produce a new composite entity without making the former entities identical.

A transformation contract should therefore distinguish its strict persistence map \(\mu_t\) from its broader lineage relation \(\lambda_t\).

### 15.4 Identity policy for a transformation

A provisional identity policy is:

\[
\Pi_t=(\mu_t,\lambda_t,\mathsf{Created}_t,\mathsf{Terminated}_t,\mathsf{Rules}_t).
\]

Here:
- \(\mu_t\) records declared identity continuations;
- \(\lambda_t\) records lineage, including split/merge ancestry;
- \(\mathsf{Created}_t\) identifies target entities without a source predecessor;
- \(\mathsf{Terminated}_t\) identifies source entities without a continuing target;
- \(\mathsf{Rules}_t\) records the criteria and evidence governing these declarations.

The policy must satisfy at least these consistency conditions:

1. Every pair in \(\mu_t\) belongs to \(\lambda_t\).
2. \(\mu_t\) is single-valued and injective on its declared persistence domain.
3. Every created entity is in the target domain and has no declared lineage predecessor, unless the policy explicitly classifies it as a derived or composite result instead.
4. Every terminated entity is in the source domain and has no declared identity continuation.
5. Split and merge lineage must not be silently converted into identity.
6. The policy is scoped to the exact transition and transformation version; a later version does not rewrite historical identity claims.

These are candidate well-formedness conditions. Their exact interaction with composite entities, re-identification, and domain-specific persistence criteria remains open.

### 15.5 Identity across a history

For a history:

\[
H:\quad \mathfrak S_0\xrightarrow{t_0}\mathfrak S_1
\xrightarrow{t_1}\cdots\xrightarrow{t_{n-1}}\mathfrak S_n,
\]

identity continuation across multiple steps is obtained by composing the declared partial maps where defined:

\[
\mu_{H}=
\mu_{t_{n-1}}\circ\cdots\circ\mu_{t_1}\circ\mu_{t_0}.
\]

If an entity has no continuation at an intermediate step, this composite is undefined for that entity. A lineage relation may still record descendant paths across a split or merge, but those paths must not be mistaken for strict identity.

The result is history-relative: two entities may be connected by a lineage path without being the same entity.

### 15.6 Example: a network node changes state

Suppose a network configuration contains node \(v\) with property \(\mathsf{load}(v)=4\). A transformation changes its load to 7:

\[
\mathfrak S\xrightarrow{t}\mathfrak S'.
\]

The transformation declares \(\mu_t(v)=v'\). Then \(v'\) is the continuing identity of \(v\), while:

\[
\mathsf{load}_{S}(v)=4,\qquad
\mathsf{load}_{S'}(v')=7.
\]

The changed load does not negate identity continuity. If the transformation instead replaces the node with two new nodes, it should declare a split in \(\lambda_t\), not arbitrarily identify both descendants with the original.

### 15.7 Open questions

1. Which domain-specific criteria justify persistence for physical objects, organisms, software processes, abstract entities, and social entities?
2. Can identity continuation be inferred from causal or structural invariants, or must it always be declared?
3. How should re-identification after temporary absence be represented?
4. What semantics should apply to composite entities whose components are replaced?
5. How do probabilistic or uncertain identity claims interact with strict identity?
6. Which properties are preserved by representation maps between model levels, and does identity ever transfer across such maps?

**Reconciled status:** (1) **Partially resolved** — a transition-scoped identity policy exists, but persistence criteria remain domain-dependent. (2) **Open** — causal or structural inference of identity is not established. (3) **Open** — re-identification after absence lacks a formal rule. (4) **Partially resolved** — lineage handles split/merge ancestry, but composite-entity persistence criteria remain open. (5) **Open** — probabilistic identity is not integrated with strict identity. (6) **Open** — representation preservation is specified, but transfer of identity across representation maps is not established.

**Current conclusion:** Relatica now has a provisional distinction between strict identity continuation and broader lineage across transformations. It does not yet provide a universal metaphysical criterion for deciding when an entity persists. Such criteria may be domain-dependent and must be represented explicitly.


## 16. Model context and representation across levels

**Status:** Provisional semantic framework; not yet a complete semantics of representation.

### 16.1 Model context

A model context is the declared setting in which an expression or configuration receives meaning:

\[
\mathcal K_i=(i,\Sigma_i,\mathcal T_i,\mathcal M_i,\Gamma_i,\mathcal A_i)
\]

Here \(i\) is a level identifier; \(\Sigma_i\) a signature; \(\mathcal T_i\) a theory; \(\mathcal M_i\) an optional interpreting model; \(\Gamma_i\) a local typing/reference context; and \(\mathcal A_i\) the assumptions, scope, and interpretation conditions. A model may be absent while a specification is being developed.

A level is an organizational and semantic index, not an intrinsic ranking of reality, complexity, truth, or importance. Levels may form a graph rather than a total hierarchy: one source may have multiple representations for different purposes.

### 16.2 Representation is not identity

For an object \(x\) in source context \(\mathcal K_i\), a representation in target context \(\mathcal K_j\) is:

\[
\rho_{i\to j}(x)=r.
\]

The mapping is typed by its source and target contexts. It does not assert \(x=r\). Representation is distinct from literal identity, structural isomorphism, observational equivalence, causal influence, and physical interaction.

### 16.3 Representation profile

A provisional profile is:

\[
\mathcal R_{i\to j}=(\rho,\tau,\mathcal O,\epsilon,\mathcal V)
\]

where \(\rho\) maps source structures to target representations; \(\tau\) translates relevant source vocabulary into target vocabulary; \(\mathcal O\) declares required preservation obligations; \(\epsilon\) specifies permitted approximation, if any; and \(\mathcal V\) declares validation obligations and evidence.

The profile is purpose-relative. A representation can be adequate for one observation profile and inadequate for another. Exact representation is the special case in which all selected preservation conditions hold without approximation.

### 16.4 Preservation conditions

If a source operation \(f:A\to B\) is represented by \(f':A'\to B'\), a profile may require:

\[
\rho_B(f^{\mathcal M_i}(x))
=
(f')^{\mathcal M_j}(\rho_A(x)).
\]

This is a homomorphism-style preservation condition. It is not imposed automatically on every representation. For relations, a profile must specify preservation, reflection, or both. A lossy abstraction may preserve only selected operations, relations, or observations.

### 16.5 Partial and approximate representation

A representation may be partial:

\[
\rho:D\rightharpoonup D'.
\]

Approximation requires a declared comparison structure, such as a metric, tolerance, error bound, or probabilistic criterion. Omitted information is not automatically an error, but it must not be treated as preserved or inferable without additional assumptions.

### 16.6 Interpretation and concretization

The reverse relationship need not be a function. A target description may be compatible with multiple source structures. Represent this possibility with a relation:

\[
\kappa_{j\to i}\subseteq D_j\times D_i.
\]

This relation is not presumed to be the inverse of \(\rho\); its compatibility semantics must be declared.

### 16.7 Composition of representations

For mappings across three contexts,

\[
\mathcal K_i\xrightarrow{\rho_{i\to j}}\mathcal K_j
\xrightarrow{\rho_{j\to k}}\mathcal K_k,
\]

the composite mapping is \(\rho_{j\to k}\circ\rho_{i\to j}\), where defined. It is a valid representation only if signature translations and preservation obligations compose. Approximation errors may accumulate, partial domains may shrink, and omitted information cannot be presumed recoverable.

### 16.8 Example: physical pendulum, mathematical model, simulation

Let \(\mathcal M_0\) describe a physical pendulum, \(\mathcal M_1\) its mathematical model, and \(\mathcal M_2\) a numerical simulation. The first mapping may assume a point mass, fixed length, and negligible air resistance. The second introduces numerical discretization and error. Neither mapping identifies the pendulum with its equations or the equations with the simulation.

### 16.9 Three distinct judgments

\[
\operatorname{WF}_{\mathcal K_i,\mathcal K_j}(\mathcal R_{i\to j})
\]

The representation declaration is well-formed and typed.

\[
\operatorname{Preserves}_{\mathcal O}(\mathcal R_{i\to j})
\]

The selected preservation obligations hold.

\[
\operatorname{Adequate}_{p}(\mathcal R_{i\to j})
\]

The representation is fit for declared purpose \(p\), given assumptions, evidence, and permitted error.

Well-formedness does not imply preservation; preservation under one profile does not imply adequacy for every purpose.

### 16.10 Provisional principles

1. Every representation identifies source and target contexts.
2. Representation does not imply literal identity.
3. Preservation is declared, not presumed.
4. Cross-level types and symbols require explicit translation.
5. Omitted and approximated information is recorded.
6. Adequacy is purpose-relative.
7. Chained representations require compatible translations and preservation obligations.
8. Representation claims retain their profile, version, assumptions, and validation evidence.

### 16.11 Open questions

1. Should model levels form a category, a graph of contexts, or a more general typed relation?
2. Which representation profiles should be primitive?
3. How should uncertainty and empirical confidence be represented?
4. How should competing representations of one source be reconciled?
5. What conditions guarantee safe composition of approximate representations?
6. How do representation profiles interact with transformations and identity continuity?

**Reconciled status:** (1) **Open** — levels may form a graph, category, or more general typed relation; no foundation is selected. (2) **Partially resolved** — representation profiles are defined provisionally, but which profiles are primitive remains undecided. (3) **Open** — uncertainty and empirical confidence need formal semantics. (4) **Open** — reconciliation of competing representations is not defined generally. (5) **Partially resolved** — composition conditions and error obligations are stated, but a general safe-composition theorem is absent. (6) **Open** — the interaction between representation profiles and identity continuity remains unsettled.

**Current conclusion:** Relatica now has a provisional distinction between model context, level-indexed representation, preservation, approximation, and purpose-relative adequacy. A universal category-theoretic or model-theoretic foundation has not yet been selected.


## 17. Dimensional types and unit consistency (prototype)

The finite dimensional-analysis prototype is documented in [Dimensional Consistency and Units](dimensional-analysis.md), implemented in `src/relatica_units.py`, and tested in `tests/test_dimensional_consistency.py`.

A physical dimension is represented by an exponent vector over SI base dimensions. In the current prototype:

\[
\mathbf d=(M,L,T).
\]

A quantity is represented by a finite SI scalar and a dimension:

\[
q=(v_{SI},\mathbf d).
\]

Addition and subtraction require equal dimensions; multiplication adds exponent vectors; division subtracts them; integer powers multiply exponents. Unit conversion changes scale but preserves dimension.

The candidate dimensional type constructor is:

\[
\operatorname{Quantity}(\mathbf d).
\]

This is presently a runtime prototype, not an integrated static typing rule. Radians and degrees are treated as dimensionless SI quantities, and the current design does not yet distinguish angle-kind from other dimensionless values. The unit registry and base dimensions are intentionally finite.

The pendulum checks establish that \(g/L\) has angular-acceleration dimension when angle is dimensionless, and that both terms in the ideal mechanical-energy expression have energy dimension.

Open work includes a larger SI base-dimension system, derived-unit parsing, affine units, uncertainty, static typing integration, and a decision about semantic quantity kinds such as angle.


## 18. Semantic quantity kinds (finite prototype)

The dimensional quantity prototype now distinguishes physical dimension from semantic quantity kind:

\[
\operatorname{Quantity}(\mathbf d,\kappa).
\]

Dimension \(\mathbf d\) captures SI exponent behavior; kind \(\kappa\) captures the semantic role of a quantity. This distinction matters when two quantities share dimensions but are not interchangeable, such as angle and generic ratio, or angular velocity and linear velocity.

The current runtime prototype requires both dimension and kind equality for addition, subtraction, and unit conversion. Multiplication and division propagate dimensions algebraically and use a finite explicit kind-rule table. Unrecognized kind combinations remain explicit compound kinds rather than being guessed equivalent.

Trigonometric functions require an `Angle` kind and return a `Ratio` kind. This addresses the dimensionless-angle ambiguity in the pendulum example.

The implementation is not yet part of the static typing judgment. The kind algebra is finite and incomplete; a general theory of kind constructors, subkinds, conversions, and domain-specific extensions remains open.


## 19. Static typing for declared quantity kinds

The finite expression checker is specified in [Static Typing for Dimensional and Semantic Quantities](static-quantity-typing.md), implemented in `src/relatica_static_types.py`, and tested in `tests/test_static_quantity_typing.py`.

The working judgment is:

\[
\Gamma\vdash_{\Sigma}e:\operatorname{Quantity}(\mathbf d,\kappa)
\]

Here \(\Sigma\) declares extensible quantity kinds, their dimensions, and explicit operator/function rules. \(\Gamma\) assigns declared quantity types to variables. The checker infers the type of a small expression tree without evaluating numerical values.

Addition and subtraction require identical dimension-and-kind pairs. Multiplication and division require a unique declared kind rule; the result dimension is independently derived by exponent arithmetic and checked against the declared result kind. Function application requires a declared input-kind/output-kind rule.

This is a finite static checker, not yet the complete Relatica type system. It does not establish preservation, progress, or soundness. Those require a defined evaluation semantics and proofs.


## 20. Executable quantity-expression subset

The first executable subset is specified in [Executable Relatica Quantity Expressions](executable-expressions.md). It reuses the static expression AST and adds typed numeric literals, a runtime environment, a function registry, deterministic left-to-right call-by-value reduction, and an evaluator.

The evaluator checks static/runtime agreement and checks that each successful reduction preserves the inferred quantity type. This is a finite executable invariant check, not a proof of preservation.

Progress is conditional: the runtime environment must be complete and well-typed, every declared function must have an implementation, and division denominators must be nonzero. Division by zero produces an explicit evaluation error. An unconditional progress theorem would require a totalized division result or a statically enforced nonzero precondition.

The subset has no parser and is not yet a complete Relatica language.
