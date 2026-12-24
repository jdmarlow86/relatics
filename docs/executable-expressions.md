# Executable Relatica Quantity Expressions

**Status:** Finite executable language and evaluator prototype  
**Static rules:** `src/relatica_static_types.py`  
**Evaluator:** `src/relatica_interpreter.py`  
**Tests:** `tests/test_executable_expressions.py`

## 1. Language subset

The first executable subset shares the static checker's abstract syntax tree. It contains:

```text
e ::= literal | variable
    | e + e | e - e | e * e | e / e
    | sin(e) | cos(e)
```

A literal carries a finite SI scalar and a declared quantity type. A variable is resolved through a static context and a runtime environment. Function names are resolved through the signature and a runtime implementation registry.

This is an AST-level language, not yet a textual parser or user-facing source syntax.

## 2. Runtime values and environments

A runtime quantity is:

\[
v=(x_{SI},\mathbf d,\kappa)
\]

where the scalar is finite, \(\mathbf d\) is the physical dimension, and \(\kappa\) is a declared semantic kind.

The static context \(\Gamma\) maps variables to quantity types. The runtime environment \(\rho\) maps the same variables to values. Evaluation requires:

\[
\operatorname{type}(\rho(x))=\Gamma(x)
\]

for every variable in scope. Missing or mismatched runtime bindings are evaluation errors.

## 3. Evaluation strategy

The evaluator uses deterministic, left-to-right, call-by-value reduction. Variables reduce to literals containing their environment values. Binary operators reduce their left operand, then their right operand, then apply the operation. Functions reduce their argument before invoking the registered implementation.

The `step` function performs one reduction step. `evaluate` repeatedly steps until it reaches a literal value, while checking the static type before execution and after every reduction.

## 4. Static and dynamic agreement

The static checker determines an expression's expected type before evaluation:

\[
\Gamma\vdash_\Sigma e:Q.
\]

Evaluation returns a runtime value \(v\) only when:

\[
\operatorname{type}(v)=Q.
\]

The `step_checked` function also checks the prototype preservation condition for every successful step:

\[
\Gamma\vdash_\Sigma e:Q
\land e\rightarrow e'
\Rightarrow
\Gamma\vdash_\Sigma e':Q.
\]

This is an executable invariant check over tested examples, not a mathematical proof for all expressions.

## 5. Progress and partial operations

For this finite language, every well-typed expression is either a literal value or has a next reduction step, provided its runtime environment is complete and well-typed, every declared function has a runtime implementation, and each division encountered has a nonzero denominator.

Division by zero is a defined evaluator error rather than an unhandled crash or a silent value. Therefore unconditional progress does not hold for all statically well-typed expressions unless division is made total through an option/result type or guarded by a nonzero precondition.

## 6. Pendulum examples

The evaluator executes:

- `sin(theta)` and `cos(theta)`, returning a Ratio.
- `theta / time`, returning AngularVelocity.
- `gravity / length`, returning AngularAcceleration.
- `mass * gravity * length`, returning Energy.

All quantities are stored internally in SI units. The runtime function registry currently provides sine and cosine. Other signature-declared functions require explicit runtime implementations.

## 7. Validation

Run:

```bash
python -m unittest discover -s tests -v
```

Tests cover literal typing, variable lookup, arithmetic, trigonometric evaluation, type preservation across a reduction, environment mismatch, missing runtime functions, static rejection before execution, and division by zero.

## 8. Limitations

The prototype has no parser, control flow, bindings/lets, comparisons, booleans, user-defined function bodies, closures, recursion, symbolic values, or general configuration expressions. It uses a finite scalar quantity runtime and a small explicit signature. It does not prove preservation or progress for all terms, and it does not establish soundness or completeness of the full Relatica language.
