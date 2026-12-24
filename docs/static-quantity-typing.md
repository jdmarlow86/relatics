# Static Typing for Dimensional and Semantic Quantities

**Status:** Finite static type-checking prototype  
**Implementation:** `src/relatica_static_types.py`  
**Tests:** `tests/test_static_quantity_typing.py`

## 1. Declared extensible kinds

Each model signature declares quantity kinds and their physical dimensions. A quantity type is:

\[
\operatorname{Quantity}(\mathbf d,\kappa)
\]

where \(\mathbf d\) is an SI exponent vector and \(\kappa\) is a declared kind name.

Kinds are not drawn from a fixed universal catalogue. A signature may declare domain-specific kinds. A kind declaration associates a name with a dimension; operation behavior is declared separately through operator and function rules.

A kind name alone establishes no compatibility, subtyping, or conversion. Those require explicit rules. The prototype does not yet implement subtyping or implicit kind conversions.

## 2. Static typing judgment

The implementation approximates:

\[
\Gamma\vdash_{\Sigma}e:\operatorname{Quantity}(\mathbf d,\kappa)
\]

where \(\Gamma\) maps variables to quantity types, \(\Sigma\) declares kinds and permitted operation rules, and \(e\) is an expression tree. The checker infers types without evaluating numeric values.

## 3. Formation rules

**Variables:** a variable is well-typed when its context entry refers to a declared kind and its dimension agrees with that declaration.

**Addition and subtraction:** both operands must have identical complete quantity types, including dimension and semantic kind.

\[
\frac{\Gamma\vdash_\Sigma a:Q\quad\Gamma\vdash_\Sigma b:Q}
{\Gamma\vdash_\Sigma a\pm b:Q}
\]

**Multiplication and division:** the signature must declare a unique rule \(\kappa_1\star\kappa_2\to\kappa_3\). The checker combines dimension exponents (addition for multiplication, subtraction for division) and verifies that the declared result kind has exactly that derived dimension. Missing or ambiguous rules are static errors.

**Declared functions:** a function rule declares input and output kinds. For example:

\[
\sin:\operatorname{Angle}\to\operatorname{Ratio}.
\]

The output dimension is obtained from the declared output kind. The same mechanism supports domain-specific functions.

## 4. Pendulum checks

The pendulum signature declares Angle, Ratio, AngularVelocity, AngularAcceleration, LinearAcceleration, Force, Energy, and Torque.

The checker validates that sin(theta) has kind Ratio, theta/time has kind AngularVelocity, gravity/length has kind AngularAcceleration, and mass times gravity times length has kind Energy.

It rejects sine applied to a generic ratio, angle plus ratio, energy plus torque despite their equal dimensions, undeclared variables, context entries with incorrect dimensions, and operations without declared semantic rules.

These checks operate on expression trees. No numerical evaluation is performed.

## 5. Extensibility

A separate signature can declare kinds such as InterestRate and Probability, even if both are dimensionless, and provide domain-specific function and operator rules. There is no fixed global catalogue.

This is signature-local extensibility, not yet a module/import system or a formal theory of kind inheritance.

## 6. Validation

Run:

```bash
python -m unittest discover -s tests -v
```

The tests cover valid pendulum expressions, invalid combinations, missing declarations, dimension mismatches, and custom domain kinds.

## 7. Scope and limitations

This is a finite static checker for a small expression AST, not a parser or a complete Relatica type checker. It does not yet implement subtyping, coercions, polymorphic kinds, generic functions, higher-order expressions, symbolic unit scales, affine units, or proof-producing diagnostics. The finite test suite demonstrates tested prototype behavior, not soundness or completeness of the full Relatica type system.


## 8. Executable evaluation

The static AST is now shared with a finite evaluator described in [Executable Relatica Quantity Expressions](executable-expressions.md). The AST adds typed literals; evaluation uses a typed runtime environment and explicit function registry. Static inference is checked before execution, and each successful reduction is checked to preserve the inferred quantity type.

This is an executable validation mechanism, not a proof of preservation. Progress is conditional on a complete typed environment, implementations for all invoked functions, and nonzero division denominators. Partial-operation semantics remain an open design point.
