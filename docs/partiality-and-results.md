# Explicit Partiality and Result Types

**Status:** Finite language extension prototype  
**Static types:** \`src/relatica_static_types.py\`  
**Evaluator:** \`src/relatica_interpreter.py\`  
**Tests:** \`tests/test_executable_expressions.py\`

## 1. Motivation

A partial operation is one that does not produce an ordinary value for every possible runtime input. Division is the simplest example: its denominator may be zero.

The language now distinguishes an operation that may fail from the act of handling that failure. An \`Attempt(e)\` expression explicitly captures the declared failures of \`e\` as data.

## 2. Result type

For a quantity type \(Q\) and finite set of failure codes \(F\), define:

\[
\operatorname{Result}(Q,F)
\]

The static expression judgment becomes:

\[
\Gamma\vdash_\Sigma \operatorname{Attempt}(e):
\operatorname{Result}(Q,F)
\]

when:

\[
\Gamma\vdash_\Sigma e:Q
\]

and \(F\) is the conservative failure set inferred for the current expression subset.

For division, the current failure set includes \`DivisionByZero\` and \`NonFiniteResult\`.

## 3. Runtime values

A result value is exactly one of:

\[
\operatorname{Success}(v),\quad \operatorname{Failure}(c,m)
\]

where \(v\) has the declared quantity type, \(c\in F\) is a declared error code, and \(m\) is explanatory diagnostic text.

The runtime representation is \`ResultValue\`. A successful result has a quantity and no error code; a failed result has an error code and no quantity.

## 4. Semantics of Attempt

Evaluation of \`Attempt(e)\` first evaluates \(e\).

- If \(e\) returns a quantity \(v\), produce \(\operatorname{Success}(v)\).
- If \(e\) produces a declared failure \(c\in F\), produce \(\operatorname{Failure}(c,m)\).
- If an undeclared evaluator failure occurs, it is not silently swallowed; it remains an evaluator error.

Thus the Attempt construct turns specified partiality into an ordinary value at the language level.

## 5. Example

\[
\operatorname{Attempt}(\theta/t)
\]

has type:

\[
\operatorname{Result}(\operatorname{AngularVelocity},
\{\operatorname{DivisionByZero},\operatorname{NonFiniteResult}\})
\]

If \(t=2\,s\), evaluation returns Success with the angular velocity. If \(t=0\,s\), evaluation returns Failure(DivisionByZero).

## 6. Progress and preservation implications

Result values are final values, whether successful or failed. For a well-typed Attempt expression, the intended evaluator behavior is therefore to produce a typed result value, assuming its runtime environment is well-typed and all invoked runtime functions are available.

This is a prototype behavior, not a proof. The current evaluator still uses host-language exceptions internally to detect failures and package them. A formal semantics should define the result-producing transition rules directly, rather than appeal to Python exceptions.

The existing \`step_checked\` mechanism checks preservation for successful reduction steps. A formal proof must account for ResultType and ResultLiteral, as well as all expression constructors.

## 7. Limitations and open questions

- The failure set is currently inferred from a small hard-coded analysis, not declared by each operator rule.
- Nested Result expressions and explicit pattern matching/handling are not yet supported.
- The current Attempt evaluator uses recursive evaluation of its inner expression, rather than a fully small-step Result transition.
- Runtime function failures are represented coarsely.
- No general exception hierarchy, effect system, or proof of totality is claimed.

The next refinement should make failure sets part of the signature declarations, and introduce explicit result inspection/branching so programs can safely recover from a failure.


## 8. Typed result matching and recovery

The expression AST now includes:

\[
\operatorname{MatchResult}(r,x,e_s,\{c_i\mapsto e_i\},e_d?)
\]

It evaluates \(r\), then selects:
- \(e_s\), with the successful quantity bound to \(x\), for Success;
- the matching \(e_i\) for a declared failure code \(c_i\);
- the optional default failure branch \(e_d\) when no explicit code branch matches.

Static checking requires the scrutinee to have a Result type. Every declared failure must have an explicit handler unless a default branch is provided. Duplicate and undeclared handlers are rejected. All branches must infer to exactly the same type.

The evaluator implements branch selection through small-step reduction and substitutes the successful quantity into the success branch. This is a finite prototype of pattern matching, not yet a complete formal language construct.

### Current limitations

- Failure codes are still inferred by a hard-coded analysis rather than declared by each operator/function signature.
- Failure branches currently receive no structured diagnostic binding; they select by code only.
- Substitution is implemented for the current AST constructors and must be revisited if binders or richer scopes are added.
- The evaluator still uses host exceptions internally when capturing failures.
- No formal preservation/progress proof has been established.
