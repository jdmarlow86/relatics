import math
import unittest

from src.relatica_units import (
    DimensionError, KindError, Quantity, cos_angle, pendulum_dimensions,
    require_dimension, require_kind, sin_angle,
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

    def test_velocity_and_acceleration_dimensions_and_kinds(self):
        velocity = Quantity.of(2, "m") / Quantity.of(1, "s")
        acceleration = velocity / Quantity.of(1, "s")
        self.assertEqual(velocity.dimension, (0, 1, -1))
        self.assertEqual(velocity.kind, "LinearVelocity")
        self.assertEqual(acceleration.dimension, (0, 1, -2))
        self.assertEqual(acceleration.kind, "LinearAcceleration")

    def test_pendulum_gravity_over_length_has_angular_acceleration_kind(self):
        gravity = Quantity.of(9.81, "m/s^2")
        length = Quantity.of(1, "m")
        angular_acceleration = gravity / length
        self.assertEqual(angular_acceleration.dimension, (0, 0, -2))
        self.assertEqual(angular_acceleration.kind, "AngularAcceleration")
        require_dimension(angular_acceleration, pendulum_dimensions()["angular_acceleration"],
                          "pendulum angular acceleration")

    def test_pendulum_energy_has_energy_dimension_and_kind(self):
        mass = Quantity.of(0.2, "kg")
        gravity = Quantity.of(9.81, "m/s^2")
        length = Quantity.of(1.0, "m")
        force = mass * gravity
        energy = force * length
        self.assertEqual(energy.dimension, (1, 2, -2))
        self.assertEqual(energy.kind, "Energy")
        self.assertAlmostEqual(energy.to("J"), 1.962)

    def test_sine_accepts_radians_and_degrees(self):
        self.assertEqual(sin_angle(Quantity.of(180, "deg")).kind, "Ratio")
        self.assertAlmostEqual(sin_angle(Quantity.of(90, "deg")).si_value, 1.0)
        self.assertAlmostEqual(cos_angle(Quantity.of(60, "deg")).si_value, 0.5)

    def test_sine_rejects_a_dimensional_argument(self):
        with self.assertRaises(DimensionError):
            sin_angle(Quantity.of(2, "m"))

    def test_sine_rejects_generic_dimensionless_ratio(self):
        with self.assertRaises(KindError):
            sin_angle(Quantity.of(0.5, "1"))

    def test_angle_and_ratio_cannot_be_added(self):
        with self.assertRaises(KindError):
            _ = Quantity.of(0.2, "rad") + Quantity.of(0.2, "1")

    def test_energy_and_torque_share_dimensions_but_not_semantic_kind(self):
        energy = Quantity.of(1, "J")
        torque = Quantity.of(1, "N*m")
        self.assertEqual(energy.dimension, torque.dimension)
        self.assertNotEqual(energy.kind, torque.kind)
        with self.assertRaises(KindError):
            energy.to("N*m")
        with self.assertRaises(KindError):
            _ = energy + torque

    def test_kind_is_preserved_by_conversion(self):
        angle = Quantity.of(180, "deg")
        converted = angle.to("rad")
        self.assertAlmostEqual(converted, math.pi)
        self.assertEqual(angle.kind, "Angle")

    def test_pendulum_state_dimensions_and_kinds(self):
        expected = pendulum_dimensions()
        angle = Quantity.of(0.2, "rad")
        omega = Quantity.of(0.5, "rad/s")
        alpha = Quantity.of(1.0, "rad/s^2")
        self.assertEqual(angle.dimension, expected["angle"])
        require_kind(angle, "Angle", "theta")
        require_kind(omega, "AngularVelocity", "omega")
        require_kind(alpha, "AngularAcceleration", "alpha")

    def test_unknown_units_and_nonfinite_values_are_rejected(self):
        with self.assertRaises(ValueError):
            Quantity.of(1, "furlong-ish")
        with self.assertRaises(ValueError):
            Quantity.of(float("nan"), "m")


if __name__ == "__main__":
    unittest.main()
