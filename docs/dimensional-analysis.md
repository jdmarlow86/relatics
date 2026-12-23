# Dimensional Consistency and Units

**Status:** Executable prototype and proposed type-system extension  
**Implementation:** `src/relatica_units.py`  
**Tests:** `tests/test_dimensional_consistency.py`

## 1. Dimension is not unit

A dimension characterizes the kind of physical quantity; a unit specifies its scale. For example, metres and centimetres share length dimension but differ by a scale factor.

The prototype uses SI base dimensions:

\[
\mathbf d=(M,L,T)
\]

A dimension is an integer exponent vector. Multiplication adds exponent vectors; division subtracts them; integer powers multiply them.

Examples:

\[
[v]=(0,1,-1),\quad [a]=(0,1,-2),\quad [E]=(1,2,-2).
\]

Angles are treated as dimensionless in accordance with SI, while radian and degree units provide conversion scales. This prototype does not yet distinguish angle-kind from other dimensionless quantities at the type level.

## 2. Quantity semantics

A quantity is stored as a finite scalar in SI base units together with its dimension:

\[
q=(v_{SI},\mathbf d).
\]

Unit conversion changes the displayed numerical value, not the underlying quantity. Addition and subtraction require equal dimensions. Multiplication and division combine dimensions by exponent arithmetic. Only integer powers are supported.

The initial unit registry includes kg, g, m, cm, s, ms, rad, deg, m/s, m/s², rad/s, rad/s², and J. It is intentionally finite and extensible.

## 3. Pendulum dimensional checks

The model uses:

\[
\dot\theta=\omega,\qquad
\dot\omega=-\frac{g}{L}\sin\theta.
\]

With radians dimensionless:

- \([\theta]=(0,0,0)\)
- \([\omega]=(0,0,-1)\)
- \([\dot\omega]=(0,0,-2)\)
- \([g]=(0,1,-2)\)
- \([L]=(0,1,0)\)

Therefore:

\[
\left[\frac{g}{L}\sin\theta\right]
=(0,0,-2),
\]

matching angular acceleration. The sine argument must be dimensionless; radian and degree inputs are converted to SI radians before evaluating sine.

Mechanical energy is:

\[
E=\frac12 mL^2\omega^2+mgL(1-\cos\theta).
\]

Both terms have dimension \((1,2,-2)\), equivalent to joules.

## 4. Type-system interpretation

A dimensional type can be viewed as a refinement of a scalar numeric type:

\[
\operatorname{Quantity}(\mathbf d).
\]

An expression is dimensionally well-typed only when its operator rules preserve the required dimension. This is distinct from ordinary structural typing and from model-relative truth.

The prototype currently checks dimensions at runtime through explicit quantity operations. It does not yet integrate dimensional types into the Relatica signature grammar or static type checker.

## 5. Validation

Run:

```bash
python -m unittest discover -s tests -v
```

Tests cover unit conversion, compatible and incompatible addition, derived velocity and acceleration dimensions, pendulum angular acceleration, energy, trigonometric arguments, and invalid unit/value inputs.

## 6. Limitations and open questions

- Only three SI base dimensions (mass, length, time) are implemented.
- Angle is dimensionless; angle-kind safety is not yet a separate type.
- Unit registry is finite; compound units are represented by known entries or dimension vectors.
- Only integer dimension exponents are supported.
- Affine units such as Celsius require special conversion rules and are not included.
- Uncertainty, measurement provenance, and interval-valued quantities are not included.
- Static compile-time dimensional checking and integration with Relatica's grammar remain future work.

A successful finite test suite demonstrates this prototype's behavior, not completeness of a universal dimensional type system.
