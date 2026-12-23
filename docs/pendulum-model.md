# Finite Demonstration: A Pendulum Across Three Model Levels

**Status:** Executable finite demonstration  
**Scope:** One idealized planar pendulum over a finite time interval  
**Implementation:** `examples/pendulum_finite_model.py`  
**Tests:** `tests/test_pendulum_model.py`

This demonstration exercises the proposed Relatica distinctions among a physical system, a mathematical model, and a computational representation. It is deliberately small. It is not a general interpreter, a complete mechanics model, or evidence that the whole Relatica framework is sound.

## 1. Three distinct contexts

### Level 0 — Physical system

The source context contains a bob, suspension, pivot, gravitational environment, and physical motion. The demonstration records:

- bob mass (m=0.2\,\mathrm{kg});
- string length (L=1.0\,\mathrm{m});
- local gravitational acceleration (g=9.81\,\mathrm{m/s^2});
- initial angle (\theta_0=0.2\,\mathrm{rad});
- initial angular velocity (\omega_0=0\,\mathrm{rad/s}).

These values define the example's input data. They are not claimed to be measurements of a particular laboratory apparatus.

### Level 1 — Mathematical idealization

The physical system is abstracted as a planar, point-mass simple pendulum with a massless, inextensible string and frictionless pivot, under uniform gravity, with no damping or external driving.

Its state is (x=(\theta,\omega)), with dynamics:

\[
\dot\theta=\omega,\qquad
\dot\omega=-\frac{g}{L}\sin\theta.
\]

The nonlinear equation is retained; the small-angle approximation (\sin\theta\approx\theta) is not used.

The mass is carried as a model parameter, but it cancels from the ideal angular equation. This is a useful example of a parameter being represented without affecting a particular derived behavior.

### Level 2 — Numerical representation

The computational model stores a finite sequence of states and uses classical fourth-order Runge–Kutta (RK4) with fixed step:

\[
\Delta t=0.01\,\mathrm{s},\qquad 0\leq t\leq 2.0\,\mathrm{s}.
\]

For the two-second run this produces 201 samples, including both endpoints. The numerical trajectory approximates the continuous mathematical solution; it is not identical to it.

## 2. Typed representation profiles

The first mapping is an abstraction:

\[
\rho_{01}:\mathcal P\rightharpoonup\mathcal Q
\]

where \(\mathcal P\) is the physical-system description domain and \(\mathcal Q\) is the idealized mathematical-model domain.

Its declared assumptions are the idealizations listed above. It preserves the selected scalar parameters and initial conditions, while deliberately omitting distributed string mass, bob size, pivot friction, air resistance, out-of-plane motion, and variation in gravity.

The second mapping is numerical discretization:

\[
\rho_{12}:\mathcal Q\times(\Delta t,T)\rightharpoonup\mathcal C
\]

where \(\mathcal C\) is the finite computational trajectory domain. It preserves the model parameters and initial state and approximates the model's evolution at discrete sample times.

The composite map \(\rho_{12}\circ\rho_{01}\) is defined for inputs satisfying both mappings' preconditions. Its validity is purpose-relative: the numerical simulation cannot restore physical effects omitted by the first abstraction.

## 3. Configuration sketch

A Relatica-style unified configuration for the mathematical level can be summarized as:

\[
\mathfrak S_1=(E,R,T,C,P,O,\mathcal I,\mathcal K_1).
\]

- (E): bob, pivot, and idealized Earth/gravity participant.
- (R): suspension and gravitational relations.
- (T): continuous state-evolution schema.
- (C): positive length and mass; fixed length; planar motion; no damping or external torque in this model.
- (P): mass, length, gravity, angle, and angular velocity.
- (O): state samples or measurements, with method and provenance.
- \(\mathcal I\): participant and dependency incidence.
- \(\mathcal K_1\): mathematical context and idealization assumptions.

The computational configuration \(\mathfrak S_2\) represents the numerical method, step size, finite time grid, and computed state records. It is a representation of the mathematical model, not the same configuration.

## 4. Finite validation obligations

The executable example checks:

1. Physical parameters and initial conditions are finite.
2. Mass, length, and gravitational acceleration are positive.
3. The time step is positive and finite.
4. The duration is nonnegative and an integer multiple of the time step.
5. The initial state is carried into the simulation.
6. The zero-angle, zero-velocity state remains an equilibrium.
7. For the stated two-second test, RK4's relative mechanical-energy drift is below (10^{-8}).

The energy check is a numerical regression test for this particular step size, interval, and initial condition. It is not a general error bound or proof of energy conservation by RK4.

Run the suite with:

```bash
python -m unittest discover -s tests -v
```

## 5. What the demonstration establishes — and does not

**Established by this finite example:** the three contexts can be kept distinct; typed parameter values can be mapped between the first two; a finite numerical trajectory can be generated from the mathematical model; and concrete validation obligations can be tested.

**Not established:** a general cross-level representation calculus, a universal error-composition theorem, empirical adequacy for a real pendulum, a general Relatica parser, or soundness/completeness of the proposed type system.

## 6. Questions exposed by the example

- Should approximation obligations be absolute, relative, state-dependent, or observable-specific?
- How should measurement uncertainty enter the physical-to-mathematical mapping?
- How are units represented and checked rather than carried only in field names?
- What conditions allow representation profiles to compose?
- How should model adequacy be stated for a declared purpose?

These are candidates for subsequent formalization. The example supplies a reproducible finite case against which those rules can be tested.
