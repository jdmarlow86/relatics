# Semantic Quantity Kinds

**Status:** Finite runtime prototype and proposed type-system refinement  
**Implementation:** `src/relatica_units.py`  
**Tests:** `tests/test_dimensional_consistency.py`

## 1. Why dimensions are insufficient

Dimensions classify physical scaling behavior. They do not always capture semantic role. In SI, angle is dimensionless, but an angle is not interchangeable with an arbitrary ratio. Similarly, angular velocity and linear velocity share the same base dimension ((0,1,-1)), yet represent different kinds of quantity.

Relatica therefore distinguishes:

\[
\operatorname{Quantity}(\mathbf d,\kappa)
\]

where \(\mathbf d\) is a physical dimension vector and \(\kappa\) is a semantic quantity kind.

## 2. Compatibility

For addition, subtraction, and unit conversion, the prototype requires both dimension and kind equality:

\[
a+b\text{ defined only if }\mathbf d_a=\mathbf d_b
\land\kappa_a=\kappa_b.
\]

Thus metres and centimetres can be added, as can degrees and radians, but an angle cannot be added to a generic ratio. A linear velocity cannot be converted to an angular-velocity unit merely because the dimensions happen to match.

## 3. Operators and kind propagation

Dimension propagation remains algebraic: multiplication adds exponent vectors, division subtracts them, and integer powers scale them.

Semantic kind propagation is deliberately more conservative. A small explicit rule table recognizes selected products and quotients; unrecognized combinations retain a compound kind such as `Product[A,B]` or `Quotient[A,B]`. The system does not guess semantic equivalence from dimensions alone.

The current rules cover ratios as multiplicative identity, angle/time as angular velocity, linear length/time as linear velocity, and selected force/length energy construction. This finite rule table is implemented and tested in the runtime prototype; its demonstrated cases are implementation evidence, not a general semantic theory. A general kind algebra remains an open design question, including the principled definition of constructors, subkind relations, conversions, and domain-specific extensions.

## 4. Trigonometric functions

The sine and cosine functions require semantic kind `Angle` as well as dimensionless physical dimension:

\[
\sin:\operatorname{Quantity}((0,0,0),\mathsf{Angle})
\rightarrow
\operatorname{Quantity}((0,0,0),\mathsf{Ratio}).
\]

The output is a ratio, not an angle. Degree inputs are converted to SI radians before evaluation.

## 5. Pendulum implications

The pendulum state distinguishes:

- \(\theta\): `Angle`
- \(\omega\): `AngularVelocity`
- \(\alpha\): `AngularAcceleration`

The type checker can reject an arbitrary ratio supplied as a trigonometric argument and can distinguish angular velocity from linear velocity. Dimensional equations and semantic equations are complementary checks.

## 6. Validation and limitations

Run:

```bash
python -m unittest discover -s tests -v
```

Tests cover angle/ratio incompatibility, trigonometric argument checking, angular/linear velocity distinction, unit conversion, and selected kind propagation.

This is a finite runtime prototype. It is not yet integrated into Relatica's static typing judgments. The current kind algebra is intentionally incomplete; compound kinds are retained rather than automatically simplified. It also does not yet model affine units, uncertainty, vector/tensor quantities, or domain-specific kind hierarchies.

A passing test suite demonstrates the behavior of these finite rules, not the completeness or universal suitability of the proposed semantic type system.


## 7. Static typing integration

The runtime quantity prototype is complemented by a finite static expression checker described in [Static Typing for Dimensional and Semantic Quantities](static-quantity-typing.md). It uses signature-declared kinds and explicit operator/function rules to infer expression types before numerical evaluation. Static integration remains a prototype and does not yet constitute a complete Relatica type system.
