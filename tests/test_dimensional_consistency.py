import math
import unittest

from src.relatica_units import (
    DimensionError,
    Quantity,
    pendulum_dimensions,
    require_dimension,
    sin_angle,
)


class DimensionalConsistencyTests(unittest.TestCase):
    def test_unit_conversion_preserves_dimension_and_value(self):
        self.assertAlmostEqual(Quantity.of(1, "m").to("cm"), 100.0)
        self.assertAlmostEqual(Quantity.of(180, "deg").to("rad"), math.pi)

    def test_addition_accepts_equivalent_units(self):
        result = Quantity.of(1, "m") + Quantity.of(25, "cm")
        self.assertAlmostEqual(result.to("m"), 1.25)

    def test_addition_rejects_incompatible_dimensions(self):
        with self.assertRaises(DimensionError):
            _ = Quantity.of(1, "m") + Quantity.of(1, "s")

    def test_velocity_and_acceleration_dimensions(self):
        velocity = Quantity.of(2, "m") / Quantity.of(1, "s")
        acceleration = velocity / Quantity.of(1, "s")
        self.assertEqual(velocity.dimension, (0, 1, -1))
        self.assertEqual(acceleration.dimension, (0, 1, -2))

    def test_pendulum_gravity_over_length_has_angular_acceleration_dimension(self):
        gravity = Quantity.of(9.81, "m/s^2")
        length = Quantity.of(1, "m")
        angular_acceleration = gravity / length
        self.assertEqual(angular_acceleration.dimension, (0, 0, -2))
        require_dimension(
            angular_acceleration,
            pendulum_dimensions()["angular_acceleration"],
            "pendulum angular acceleration",
        )

    def test_pendulum_energy_has_energy_dimension(self):
        mass = Quantity.of(0.2, "kg")
        length = Quantity.of(1.0, "m")
        gravity = Quantity.of(9.81, "m/s^2")
        energy = mass * gravity * length
        self.assertEqual(energy.dimension, (1, 2, -2))
        self.assertAlmostEqual(energy.to("J"), 1.962)

    def test_sine_accepts_radians_and_degrees(self):
        self.assertAlmostEqual(sin_angle(Quantity.of(180, "deg")).si_value, 0.0, places=14)
        self.assertAlmostEqual(sin_angle(Quantity.of(90, "deg")).si_value, 1.0)

    def test_sine_rejects_a_dimensional_argument(self):
        with self.assertRaises(DimensionError):
            sin_angle(Quantity.of(2, "m"))

    def test_pendulum_state_dimensions(self):
        expected = pendulum_dimensions()
        self.assertEqual(Quantity.of(0.2, "rad").dimension, expected["angle"])
        self.assertEqual(Quantity.of(0.5, "rad/s").dimension, expected["angular_velocity"])
        self.assertEqual(Quantity.of(1.0, "rad/s^2").dimension, expected["angular_acceleration"])

    def test_unknown_units_and_nonfinite_values_are_rejected(self):
        with self.assertRaises(ValueError):
            Quantity.of(1, "furlong-ish")
        with self.assertRaises(ValueError):
            Quantity.of(float("nan"), "m")


if __name__ == "__main__":
    unittest.main()
