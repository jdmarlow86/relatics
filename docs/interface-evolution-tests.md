# Interface Evolution and Composition Test Suite

**Specification:** 0.4  
**Status:** Proposed versioning rules and hand-worked finite validation examples  
**Depends on:** Configuration Composition 0.3 and the explicit-interface decision

> An interface may evolve, but a composition must always refer to the exact immutable interface version under which it was constructed.

## 1. Interface versioning

An interface is a versioned mathematical contract. Write:

$$
\chi_{AB}^{[v]}
$$

where $v$ is an immutable version identifier. The bracket notation emphasizes that the version is part of the interface's identity, not a mutable field.

A later version is a new interface object:

$$
\chi_{AB}^{[v_1]}\longrightarrow\chi_{AB}^{[v_2]}
$$

This arrow denotes a declared evolution or revision relation. It does not mean that the earlier object has been modified.

### 1.1 Version identity

Each published version must have:
- a stable interface identifier;
- a unique version identifier within that interface lineage;
- its complete declarations, port types, guards, validation obligations, and context;
- provenance identifying its authoring or derivation event;
- an explicit predecessor/evolution link where applicable.

A human-readable sequence such as 1.0, 1.1, 2.0 may be used as a label. The label itself does not prove compatibility or semantic continuity.

### 1.2 Immutability

Once published, a version is immutable. A correction, changed port, altered guard, or changed semantic interpretation creates a new version.

Historical composition records continue to reference the exact version originally used:

$$
e=(\mathfrak S_A,\mathfrak S_B,\chi_{AB}^{[v]},\mathfrak S_{AB})
$$

A later version must not rewrite the meaning of an existing event.

### 1.3 Evolution and compatibility

Define a version-evolution relation:

$$
\chi^{[v_1]}\leadsto\chi^{[v_2]}
$$

This records that $v_2$ was derived from or succeeds $v_1$. It does **not** imply that every use of $v_1$ can be replaced by $v_2$.

Compatibility is a separate, purpose-relative judgment:

$$
\operatorname{Compat}_{\rho}(\chi^{[v_1]},\chi^{[v_2]})
$$

where $\rho$ specifies the intended use, such as substituting the new version in a particular composition, preserving an exposed-port contract, or replaying an old model.

Possible compatibility outcomes include:
- **Equivalent:** same declared semantics for the stated scope.
- **Backward-compatible:** the new version accepts all relevant old interactions while preserving their specified meaning.
- **Forward-compatible:** the old version can interpret the relevant subset of new interactions.
- **Partially compatible:** only a declared subset or migration path is preserved.
- **Incompatible:** the required contract cannot be preserved.
- **Undetermined:** available formal information does not establish compatibility.

These are not assumed to be a total ordering. Compatibility may depend on the consumer, model, context, or operation being considered.

### 1.4 Migration is explicit

Replacing one interface version with another in an existing model requires a migration declaration or proof obligation. Migration may require:
- port renaming or mapping;
- type conversion with declared semantics;
- guard refinement;
- context translation;
- constraint reconciliation;
- regeneration or revalidation of derived structures.

No automatic migration is implied by a higher version number.

## 2. Finite model vocabulary

For hand calculation, use a small directed graph model.

A network configuration has:
- a finite entity set $E$;
- a directed edge relation $R\subseteq E\times E$;
- an optional constraint set $C$;
- a context declaring that all edges are directed and all node identifiers are local to their source configuration.

A graph port is a typed reference to a node. An identification explicitly declares that two local references denote one shared node in the composed graph.

For a directed graph $G=(E,R)$, define out-degree:

$$
\deg^+(x)=|\{y\in E:(x,y)\in R\}|
$$

The test constraint is:

$$
c_{\leq 1}:\quad \forall x\in E,\;\deg^+(x)\leq 1
$$

This is a model constraint, not an intrinsic law of Relatica.

## 3. Test A — Disjoint composition

Let:

$$
E_A=\{a,b\},\quad R_A=\{(a,b)\}
$$

$$
E_B=\{c,d\},\quad R_B=\{(c,d)\}
$$

Define interface $\chi_{AB}^{[1.0]}$ with four typed read-only node ports and no identifications or cross-relations.

The result is the tagged disjoint union:

$$
E_{AB}=\{a_A,b_A,c_B,d_B\}
$$

$$
R_{AB}=\{(a_A,b_A),(c_B,d_B)\}
$$

No names are merged merely because their labels happen to match. The interface is valid, composition is well-formed, and no additional constraint is asserted.

**Result:** successful disjoint composition.

## 4. Test B — Explicit shared identity

Let:

$$
E_A=\{a,h_A\},\quad R_A=\{(a,h_A)\}
$$

$$
E_B=\{h_B,c\},\quad R_B=\{(h_B,c)\}
$$

Define $\chi_{AB}^{[1.0]}$ with a declared identity:

$$
h_A\sim h_B
$$

The interface establishes that both references have the same node type and compatible context. The quotient gives:

$$
E_{AB}=\{a,h,c\}
$$

$$
R_{AB}=\{(a,h),(h,c)\}
$$

The two local references become one shared entity. Their provenance remains available through the quotient map and composition record.

**Result:** successful composition producing a directed chain.

## 5. Test C — Constraint introduced by a third configuration

Use the result of Test B as the network configuration $N$. Introduce a third configuration $C$ that carries the model constraint:

$$
c_{\leq 1}:\quad \forall x,\;\deg^+(x)\leq 1
$$

An explicit interface exposes the network's edge relation and the constraint's graph domain. It declares that the constraint is to be evaluated over the composed network.

Since:

$$
\deg^+(a)=1,\quad \deg^+(h)=1,\quad \deg^+(c)=0
$$

the constraint is satisfied.

**Result:** structurally well-formed and admissible under $c_{\leq 1}$.

### 5.1 Deliberately conflicting variant

Replace $B$ with:

$$
E_{B'}=\{h_B,c,d\}
$$

$$
R_{B'}=\{(h_B,c),(h_B,d)\}
$$

Use the same explicit identification $h_A\sim h_B$. The composed graph now contains:

$$
R_{AB'}=\{(a,h),(h,c),(h,d)\}
$$

Therefore:

$$
\deg^+(h)=2
$$

and:

$$
\mathfrak S_{AB'}\not\models c_{\leq 1}
$$

The graph is still a well-formed directed graph. The interface can be valid and the assembly can succeed, while the result is inadmissible under the selected model constraint.

**Result:** well-formed but inadmissible. The constraint is retained and the violation is reported; no edge is silently deleted.

## 6. Test D — Type-incompatible interface

Suppose one configuration exposes a port of type $\mathsf{Mass}$ and another exposes a port of type $\mathsf{Temperature}$. The interface declares an exchange requiring equal port types, with no conversion or interpretation map.

The interface fails type validation. Composition under this interface is undefined:

$$
\mathfrak S_A\oplus_{\chi_{AB}}\mathfrak S_B\;\uparrow
$$

Here $\uparrow$ denotes failure of definedness, not a false proposition about an assembled result.

A new interface could explicitly introduce a meaningful conversion, but that conversion must be typed and semantically justified. It cannot be inferred from the names or numeric representation of the values.

**Result:** invalid interface; no composed configuration is produced.

## 7. Test E — Guard blocked versus undetermined

Let an otherwise valid interface contain a guard $g$ for a proposed interaction.

If the selected logic establishes $g=\mathsf{false}$, the interaction is **blocked**. The interface itself may remain valid.

If the selected logic cannot establish either $g$ or its negation, the result is **undetermined**. The interface policy must specify whether the interaction is deferred, blocked pending evidence, or represented as a possible transition. Unknown must not silently be treated as true.

This test distinguishes structural validity from state-dependent permission.

## 8. Test summary

| Test | Interface / assembly result | Model status |
|---|---|---|
| A. Disjoint | Valid; composition succeeds | No extra constraint asserted |
| B. Shared identity | Valid; composition succeeds | Well-formed |
| C. Constraint satisfied | Valid; composition succeeds | Admissible |
| C′. Constraint conflict | Valid; composition succeeds | Well-formed but inadmissible |
| D. Type mismatch | Invalid; composition undefined | No result |
| E. False guard | Interface valid; interaction blocked | No execution |
| E. Unknown guard | Interface valid; permission undetermined | No execution absent policy |

These examples are finite hand calculations. They exercise the proposed distinctions but are not a machine-checked proof of consistency or completeness.

## 9. Consequences for composition algebra

The tests support several design constraints.

1. **Composition depends on interface data.** The same configurations may compose differently under different interfaces.
2. **Identity is explicit.** Shared names do not create shared entities.
3. **Constraints survive composition.** A violation is reported, not repaired silently.
4. **Definedness and admissibility differ.** A structurally successful composition can be inadmissible.
5. **Permission and execution differ.** A valid interface with a false or unknown guard does not authorize execution.
6. **History is stable.** A new interface version does not rewrite prior compositions.

Associativity remains an open theorem. A future associativity statement must specify how interface versions, shared identifications, cross-relations, constraints, and provenance are transported across both parenthesizations.

## 10. Current conclusion and next obligations

The versioned-interface proposal and finite examples make the design more precise, but several formal tasks remain:

- define the interface and port grammar;
- define a formal interface typing judgment;
- define identity quotienting and provenance maps;
- define version compatibility and migration semantics;
- define the multi-valued guard result semantics;
- encode these examples in a small executable reference checker;
- test associativity under coherent interface composition.

**Current status:** Relatica has a coherent proposed test discipline for explicit, versioned interfaces. This is evidence that the distinctions are useful in small examples, not yet proof that the entire framework is consistent, novel, or universal.
