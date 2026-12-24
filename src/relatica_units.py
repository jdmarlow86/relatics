"""Dimensional quantities with semantic quantity kinds.

Finite prototype: dimensions and semantic kinds are checked independently.
Unknown compound-kind algebra is retained explicitly rather than guessed.
"""
from __future__ import annotations

from dataclasses import dataclass
import math

Dimension = tuple[int, int, int]  # (M, L, T)


class DimensionError(ValueError):
    """Incompatible physical dimensions."""


class KindError(ValueError):
    """Incompatible semantic quantity kinds."""


@dataclass(frozen=True)
class Unit:
    symbol: str
    dimension: Dimension
    scale_to_si: float = 1.0
    kind: str = "Scalar"


UNITS: dict[str, Unit] = {
    "1": Unit("1", (0, 0, 0), kind="Ratio"),
    "kg": Unit("kg", (1, 0, 0), kind="Mass"),
    "g": Unit("g", (1, 0, 0), 1e-3, "Mass"),
    "m": Unit("m", (0, 1, 0), kind="Length"),
    "cm": Unit("cm", (0, 1, 0), 1e-2, "Length"),
    "s": Unit("s", (0, 0, 1), kind="Time"),
    "ms": Unit("ms", (0, 0, 1), 1e-3, "Time"),
    "rad": Unit("rad", (0, 0, 0), kind="Angle"),
    "deg": Unit("deg", (0, 0, 0), math.pi / 180.0, "Angle"),
    "m/s": Unit("m/s", (0, 1, -1), kind="LinearVelocity"),
    "m/s^2": Unit("m/s^2", (0, 1, -2), kind="LinearAcceleration"),
    "rad/s": Unit("rad/s", (0, 0, -1), kind="AngularVelocity"),
    "rad/s^2": Unit("rad/s^2", (0, 0, -2), kind="AngularAcceleration"),
    "J": Unit("J", (1, 2, -2), kind="Energy"),
    "N*m": Unit("N*m", (1, 2, -2), kind="Torque"),
}

_CANONICAL: dict[Dimension, str] = {
    (0, 0, 0): "1", (1, 0, 0): "kg", (0, 1, 0): "m",
    (0, 0, 1): "s", (0, 1, -1): "m/s", (0, 1, -2): "m/s^2",
    (0, 0, -1): "rad/s", (0, 0, -2): "rad/s^2",
    (1, 2, -2): "J",
}

# Explicit semantic-kind algebra. Unlisted products remain compound kinds.
_KIND_PRODUCTS = {
    ("Mass", "LinearAcceleration"): "Force",
    ("Mass", "AngularAcceleration"): "MomentOfInertiaLike",
    ("Force", "Length"): "Energy",
    ("Length", "Force"): "Energy",
    ("Ratio", "Angle"): "Angle",
    ("Angle", "Ratio"): "Angle",
}
_KIND_QUOTIENTS = {
    ("Angle", "Time"): "AngularVelocity",
    ("AngularVelocity", "Time"): "AngularAcceleration",
    ("Length", "Time"): "LinearVelocity",
    ("LinearVelocity", "Time"): "LinearAcceleration",
    ("LinearAcceleration", "Length"): "AngularAcceleration",
}


def _add_dims(a: Dimension, b: Dimension) -> Dimension:
    return tuple(x + y for x, y in zip(a, b))  # type: ignore[return-value]


def _sub_dims(a: Dimension, b: Dimension) -> Dimension:
    return tuple(x - y for x, y in zip(a, b))  # type: ignore[return-value]


def _product_kind(a: str, b: str) -> str:
    if a == "Ratio":
        return b
    if b == "Ratio":
        return a
    return _KIND_PRODUCTS.get((a, b), f"Product[{a},{b}]")


def _quotient_kind(a: str, b: str) -> str:
    if b == "Ratio":
        return a
    if a == b:
        return "Ratio"
    return _KIND_QUOTIENTS.get((a, b), f"Quotient[{a},{b}]")


@dataclass(frozen=True)
class Quantity:
    """Finite scalar stored in SI units, with dimension and semantic kind."""

    si_value: float
    dimension: Dimension
    kind: str = "Scalar"

    @classmethod
    def of(cls, value: float, unit: str) -> "Quantity":
        if unit not in UNITS:
            raise ValueError(f"Unknown unit: {unit}")
        if not math.isfinite(value):
            raise ValueError("Quantity value must be finite.")
        definition = UNITS[unit]
        return cls(value * definition.scale_to_si, definition.dimension, definition.kind)

    def to(self, unit: str) -> float:
        if unit not in UNITS:
            raise ValueError(f"Unknown unit: {unit}")
        definition = UNITS[unit]
        if self.dimension != definition.dimension:
            raise DimensionError(f"Cannot convert dimension {self.dimension} to {unit}.")
        if self.kind != definition.kind:
            raise KindError(f"Cannot convert kind {self.kind} to {definition.kind}.")
        return self.si_value / definition.scale_to_si

    def _require_compatible(self, other: "Quantity") -> None:
        if self.dimension != other.dimension:
            raise DimensionError(f"Incompatible dimensions: {self.dimension} and {other.dimension}.")
        if self.kind != other.kind:
            raise KindError(f"Incompatible quantity kinds: {self.kind} and {other.kind}.")

    def __add__(self, other: "Quantity") -> "Quantity":
        self._require_compatible(other)
        return Quantity(self.si_value + other.si_value, self.dimension, self.kind)

    def __sub__(self, other: "Quantity") -> "Quantity":
        self._require_compatible(other)
        return Quantity(self.si_value - other.si_value, self.dimension, self.kind)

    def __mul__(self, other: "Quantity") -> "Quantity":
        return Quantity(self.si_value * other.si_value,
                        _add_dims(self.dimension, other.dimension),
                        _product_kind(self.kind, other.kind))

    def __truediv__(self, other: "Quantity") -> "Quantity":
        if other.si_value == 0:
            raise ZeroDivisionError("Cannot divide by a zero quantity.")
        return Quantity(self.si_value / other.si_value,
                        _sub_dims(self.dimension, other.dimension),
                        _quotient_kind(self.kind, other.kind))

    def __pow__(self, exponent: int) -> "Quantity":
        if not isinstance(exponent, int):
            raise TypeError("Only integer powers are supported.")
        kind = "Ratio" if exponent == 0 else (
            self.kind if exponent == 1 else f"Power[{self.kind},{exponent}]"
        )
        return Quantity(self.si_value ** exponent,
                        tuple(value * exponent for value in self.dimension),  # type: ignore[arg-type]
                        kind)

    def __neg__(self) -> "Quantity":
        return Quantity(-self.si_value, self.dimension, self.kind)

    @property
    def canonical_unit(self) -> str:
        return _CANONICAL.get(self.dimension, f"SI{self.dimension}")


def require_dimension(quantity: Quantity, expected: Dimension, name: str) -> None:
    if quantity.dimension != expected:
        raise DimensionError(f"{name} must have dimension {expected}; received {quantity.dimension}.")


def require_kind(quantity: Quantity, expected: str, name: str) -> None:
    if quantity.kind != expected:
        raise KindError(f"{name} must have kind {expected}; received {quantity.kind}.")


def sin_angle(angle: Quantity) -> Quantity:
    require_dimension(angle, (0, 0, 0), "sine argument")
    require_kind(angle, "Angle", "sine argument")
    return Quantity(math.sin(angle.si_value), (0, 0, 0), "Ratio")


def cos_angle(angle: Quantity) -> Quantity:
    require_dimension(angle, (0, 0, 0), "cosine argument")
    require_kind(angle, "Angle", "cosine argument")
    return Quantity(math.cos(angle.si_value), (0, 0, 0), "Ratio")


def pendulum_dimensions() -> dict[str, Dimension]:
    return {
        "mass": (1, 0, 0), "length": (0, 1, 0), "time": (0, 0, 1),
        "angle": (0, 0, 0), "angular_velocity": (0, 0, -1),
        "angular_acceleration": (0, 0, -2), "gravity": (0, 1, -2),
        "energy": (1, 2, -2),
    }
