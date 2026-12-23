# Grammar & Syntax

**Status:** Draft notation  
**Version:** 0.1

## 1. Design goal

Relatica syntax should make the structure of an expression visible while ensuring that every valid expression has a precise type and interpretation.

The symbols below are a proposed vocabulary. Their final semantics and precedence rules have not yet been established.

## 2. Initial notation

| Notation | Proposed name | Intended use |
|---|---|---|
| $A : E$ | Type assertion | Declare that A is an entity |
| $R(A,B)$ | Relation application | Apply relation R to participants A and B |
| $A \leftrightarrow B$ | Relational shorthand | Indicate an association between A and B |
| $T:S_i\rightarrow S_j$ | Transformation signature | Declare a transition from state $S_i$ to $S_j$ |
| $A\otimes B$ | Coupling | Indicate coupled participation |
| $A\Rightarrow B$ | Implication | Express a logical consequence |
| $A\dashv C$ | Constraint application | Indicate that A is subject to constraint C |
| $P(A)=x$ | Property assignment | Assign or assert a value for property P of A |
| $O(A)$ | Observation | Represent an observation of A |
| $T_2\circ T_1$ | Composition | Compose compatible transformations |
| $A\sim B$ | Equivalence | Assert equivalence under a separately defined criterion |
| $\Delta X$ | Difference/change | Represent a defined change in X |

## 3. Typed expressions

A basic type judgment is written:

$$
\Gamma \vdash A : E
$$

Read this as: under context $\Gamma$, expression A has type E.

For a relation:

$$
\Gamma \vdash R(A,B) : R
$$

This is only valid if the declared input signature of R accepts the types of A and B.

For a transformation:

$$
T : S_i \rightarrow S_j
$$

The transformation accepts an admissible configuration of type $S_i$ and produces one of type $S_j$. We still need to define whether transformations are total, partial, deterministic, or potentially nondeterministic.

## 4. Composition

The intended composition convention is that the rightmost transformation acts first:

$$
T_2 \circ T_1
$$

is valid when the output type of $T_1$ is compatible with the input type of $T_2$.

If:

$$
T_1:S_0\rightarrow S_1
\qquad
T_2:S_1\rightarrow S_2
$$

then:

$$
T_2\circ T_1:S_0\rightarrow S_2
$$

Composition should be associative wherever it is defined:

$$
T_3\circ(T_2\circ T_1)
=
(T_3\circ T_2)\circ T_1
$$

Whether every transformation has an identity transformation, and what that identity means for each type, remains to be specified.

## 5. Syntax versus semantics

A string of symbols can be syntactically well-formed but still lack a meaningful interpretation in a particular model. Relatica must distinguish:

- **Syntax:** which expressions can be written.
- **Typing:** which expressions are structurally valid.
- **Semantics:** what valid expressions mean.
- **Inference:** which statements follow from other statements.

These layers should not be conflated.

## 6. Grammar sketch

A future grammar might include productions such as:

```text
expression      ::= assertion | relation | transformation | composition
assertion       ::= identifier ":" type
relation        ::= identifier "(" arguments ")"
transformation  ::= identifier ":" state "->" state
composition     ::= expression "o" expression
arguments       ::= expression ("," expression)*
```

This is an illustrative grammar sketch, not a complete parser specification. A formal grammar must settle tokenization, precedence, grouping, identifiers, declarations, and error handling.

## 7. Open syntax decisions

1. Should relations be written as named operators, function applications, or both?
2. Should configurations use braces, tuples, graphs, or a dedicated construct?
3. How should quantifiers and logical connectives be expressed?
4. How should time, probability, and uncertainty be represented?
5. Which symbols are reserved, and how are user-defined operators declared?