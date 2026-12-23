"""Small dimensional-analysis layer for Relatica's finite demonstrations.

Dimensions use SI base exponents (mass, length, time). Angles are represented
in radians/degrees as dimensionless SI quantities, consistent with SI.
This is an executable prototype, not a complete unit/type system.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import ClassVar

Dimension = tuple[int, int, int]  # (M, L, T)


@dataclass(frozen=True)
class Unit:
    symbol: str
    dimension: Dimension
    scale_to_si: float = 1.0


UNITS: dict[str, Unit] = {
    "1": Unit("1", (0, 0, 0)),
    "kg": Unit("kg", (1, 0, 0)),
    "g": Unit("g", (1, 0, 0), 1e-3),
    "m": Unit("m", (0, 1, 0)),
    "cm": Unit("cm", (0, 1, 0), 1e-2),
    "s": Unit("s", (0, 0, 1)),
    "ms": Unit("ms", (0, 0, 1), 1e-3),
    "rad": Unit("rad", (0, 0, 0)),
    "deg": Unit("deg", (0, 0, 0), math.pi / 180.0),
    "m/s": Unit("m/s", (0, 1, -1)),
    "m/s^2": Unit("m/s^2", (0, 1, -2)),
    "rad/s": Unit("rad/s", (0, 0, -1)),
    "rad/s^2": Unit("rad/s^2", (0, 0, -2)),
    "J": Unit("J", (1, 2, -2)),
}

_CANONICAL: dict[Dimension, str] = {
    unit.dimension: symbol
    for symbol, unit in UNITS.items()
    if unit.scale_to_si == 1.0
}
# Prefer meaningful SI labels where several units share a dimension.
_CANONICAL.update({
    (0, 0, 0): "1",
    (1, 0, 0): "kg",
    (0, 1, 0): "m",
    (0, 0, 1): "s",
    (0, 1, -1): "m/s",
    (0, 1, -2): "m/s^2",
    (1, 2, -2): "J",
})


class DimensionError(ValueError):
    """Raised when an operation combines incompatible physical dimensions."""


def _add_dims(a: Dimension, b: Dimension) -> Dimension:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore[return-value]


def _sub_dims(a: Dimension, b: Dimension) -> Dimension:
    return tuple(x - y for x, y in zip(a, b))  # type: ignore[return-value]


@dataclass(frozen=True)
class Quantity:
    """A finite scalar quantity stored internally in SI base units."""

    si_value: float
    dimension: Dimension

    @classmethod
    def of(cls, value: float, unit: str) -> "Quantity":
        if unit not in UNITS:
            raise ValueError(f"Unknown unit: {unit}")
        if not math.isfinite(value):
            raise ValueError("Quantity value must be finite.")
        definition = UNITS[unit]
        return cls(value * definition.scale_to_si, definition.dimension)

    def to(self, unit: str) -> float:
        if unit not in UNITS:
            raise ValueError(f"Unknown unit: {unit}")
        definition = UNITS[unit]
        if self.dimension != definition.dimension:
            raise DimensionError(
                f"Cannot convert dimension {self.dimension} to {unit} ({definition.dimension})."
            )
        return self.si_value / definition.scale_to_si

    def _require_same_dimension(self, other: "Quantity") -> None:
        if self.dimension != other.dimension:
            raise DimensionError(
                f"Incompatible dimensions: {self.dimension} and {other.dimension}."
            )

    def __add__(self, other: "Quantity") -> "Quantity":
        self._require_same_dimension(other)
        return Quantity(self.si_value + other.si_value, self.dimension)

    def __sub__(self, other: "Quantity") -> "Quantity":
        self._require_same_dimension(other)
        return Quantity(self.si_value - other.si_value, self.dimension)

    def __mul__(self, other: "Quantity") -> "Quantity":
        return Quantity(
            self.si_value * other.si_value,
            _add_dims(self.dimension, other.dimension),
        )

    def __truediv__(self, other: "Quantity") -> "Quantity":
        if other.si_value == 0:
            raise ZeroDivisionError("Cannot divide by a zero quantity.")
        return Quantity(
            self.si_value / other.si_value,
            _sub_dims(self.dimension, other.dimension),
        )

    def __pow__(self, exponent: int) -> "Quantity":
        if not isinstance(exponent, int):
            raise TypeError("Only integer powers are supported in this prototype.")
        return Quantity(
            self.si_value ** exponent,
            tuple(value * exponent for value in self.dimension),  # type: ignore[arg-type]
        )

    @property
    def canonical_unit(self) -> str:
        return _CANONICAL.get(self.dimension, f"SI{self.dimension}")

    def __neg__(self) -> "Quantity":
        return Quantity(-self.si_value, self.dimension)


def require_dimension(quantity: Quantity, expected: Dimension, name: str) -> None:
    if quantity.dimension != expected:
        raise DimensionError(
            f"{name} must have dimension {expected}; received {quantity.dimension}."
        )


def sin_angle(angle: Quantity) -> Quantity:
    """Sine of a dimensionless angular quantity (rad/deg convert to SI radians)."""
    require_dimension(angle, (0, 0, 0), "sine argument")
    return Quantity.of(math.sin(angle.si_value), "1")


def pendulum_dimensions() -> dict[str, Dimension]:
    """Expected dimensions for the principal pendulum quantities."""
    return {
        "mass": (1, 0, 0),
        "length": (0, 1, 0),
        "time": (0, 0, 1),
        "angle": (0, 0, 0),
        "angular_velocity": (0, 0, -1),
        "angular_acceleration": (0, 0, -2),
        "gravity": (0, 1, -2),
        "energy": (1, 2, -2),
    }
