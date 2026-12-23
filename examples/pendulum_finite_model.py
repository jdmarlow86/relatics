"""Finite three-level Relatica pendulum demonstration.

This is a small executable example, not a general Relatica interpreter.
It separates a physical idealization, a mathematical model, and a numerical
simulation. Run with: python -m unittest discover -s tests -v
"""
from __future__ import annotations

from dataclasses import dataclass
import math


@dataclass(frozen=True)
class PhysicalPendulum:
    mass_kg: float
    length_m: float
    gravity_m_s2: float
    initial_angle_rad: float
    initial_angular_velocity_rad_s: float


@dataclass(frozen=True)
class MathematicalPendulum:
    mass_kg: float
    length_m: float
    gravity_m_s2: float
    initial_angle_rad: float
    initial_angular_velocity_rad_s: float

    def acceleration(self, angle_rad: float, angular_velocity_rad_s: float) -> float:
        # Ideal, planar, undamped simple pendulum.
        return -(self.gravity_m_s2 / self.length_m) * math.sin(angle_rad)


@dataclass(frozen=True)
class PendulumState:
    time_s: float
    angle_rad: float
    angular_velocity_rad_s: float


@dataclass(frozen=True)
class Simulation:
    model: MathematicalPendulum
    time_step_s: float
    states: tuple[PendulumState, ...]


def physical_to_mathematical(
    physical: PhysicalPendulum,
) -> MathematicalPendulum:
    """Apply the declared idealization; preserve listed parameter values."""
    values = (
        physical.mass_kg,
        physical.length_m,
        physical.gravity_m_s2,
        physical.initial_angle_rad,
        physical.initial_angular_velocity_rad_s,
    )
    if not all(math.isfinite(value) for value in values):
        raise ValueError("All physical parameters and initial conditions must be finite.")
    if physical.mass_kg <= 0 or physical.length_m <= 0 or physical.gravity_m_s2 <= 0:
        raise ValueError("Mass, length, and gravitational acceleration must be positive.")
    return MathematicalPendulum(*values)


def _derivative(model: MathematicalPendulum, angle: float, omega: float) -> tuple[float, float]:
    return omega, model.acceleration(angle, omega)


def _rk4_step(
    model: MathematicalPendulum, angle: float, omega: float, dt: float
) -> tuple[float, float]:
    k1_theta, k1_omega = _derivative(model, angle, omega)
    k2_theta, k2_omega = _derivative(
        model, angle + 0.5 * dt * k1_theta, omega + 0.5 * dt * k1_omega
    )
    k3_theta, k3_omega = _derivative(
        model, angle + 0.5 * dt * k2_theta, omega + 0.5 * dt * k2_omega
    )
    k4_theta, k4_omega = _derivative(
        model, angle + dt * k3_theta, omega + dt * k3_omega
    )
    next_angle = angle + (dt / 6.0) * (
        k1_theta + 2 * k2_theta + 2 * k3_theta + k4_theta
    )
    next_omega = omega + (dt / 6.0) * (
        k1_omega + 2 * k2_omega + 2 * k3_omega + k4_omega
    )
    return next_angle, next_omega


def simulate(model: MathematicalPendulum, time_step_s: float, duration_s: float) -> Simulation:
    """Integrate the mathematical model over a finite, evenly stepped horizon."""
    if not math.isfinite(time_step_s) or time_step_s <= 0:
        raise ValueError("Time step must be finite and positive.")
    if not math.isfinite(duration_s) or duration_s < 0:
        raise ValueError("Duration must be finite and nonnegative.")
    steps_float = duration_s / time_step_s
    steps = round(steps_float)
    if not math.isclose(steps_float, steps, rel_tol=0.0, abs_tol=1e-10):
        raise ValueError("Duration must be an integer multiple of the time step.")

    angle = model.initial_angle_rad
    omega = model.initial_angular_velocity_rad_s
    states = [PendulumState(0.0, angle, omega)]
    for index in range(1, steps + 1):
        angle, omega = _rk4_step(model, angle, omega, time_step_s)
        states.append(PendulumState(index * time_step_s, angle, omega))
    return Simulation(model, time_step_s, tuple(states))


def mechanical_energy(model: MathematicalPendulum, state: PendulumState) -> float:
    """Mechanical energy for the ideal point-mass pendulum, relative to its lowest point."""
    return (
        0.5 * model.mass_kg * model.length_m**2 * state.angular_velocity_rad_s**2
        + model.mass_kg * model.gravity_m_s2 * model.length_m * (1 - math.cos(state.angle_rad))
    )
