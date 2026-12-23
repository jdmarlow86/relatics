import math
import unittest

from examples.pendulum_finite_model import (
    PhysicalPendulum,
    mechanical_energy,
    physical_to_mathematical,
    simulate,
)


class PendulumFiniteModelTests(unittest.TestCase):
    def setUp(self):
        self.physical = PhysicalPendulum(
            mass_kg=0.2,
            length_m=1.0,
            gravity_m_s2=9.81,
            initial_angle_rad=0.2,
            initial_angular_velocity_rad_s=0.0,
        )
        self.model = physical_to_mathematical(self.physical)

    def test_representation_preserves_declared_parameters(self):
        self.assertEqual(self.model.mass_kg, self.physical.mass_kg)
        self.assertEqual(self.model.length_m, self.physical.length_m)
        self.assertEqual(self.model.gravity_m_s2, self.physical.gravity_m_s2)
        self.assertEqual(self.model.initial_angle_rad, self.physical.initial_angle_rad)

    def test_invalid_physical_parameters_are_rejected(self):
        invalid = PhysicalPendulum(0.0, 1.0, 9.81, 0.2, 0.0)
        with self.assertRaises(ValueError):
            physical_to_mathematical(invalid)

    def test_zero_angle_and_zero_velocity_are_equilibrium(self):
        equilibrium = physical_to_mathematical(
            PhysicalPendulum(0.2, 1.0, 9.81, 0.0, 0.0)
        )
        result = simulate(equilibrium, 0.01, 1.0)
        self.assertTrue(all(abs(s.angle_rad) < 1e-14 for s in result.states))
        self.assertTrue(all(abs(s.angular_velocity_rad_s) < 1e-14 for s in result.states))

    def test_finite_simulation_has_expected_number_and_end_time(self):
        result = simulate(self.model, 0.01, 1.0)
        self.assertEqual(len(result.states), 101)
        self.assertAlmostEqual(result.states[-1].time_s, 1.0)
        self.assertEqual(result.states[0].angle_rad, self.model.initial_angle_rad)

    def test_rk4_keeps_energy_drift_small_for_this_finite_case(self):
        result = simulate(self.model, 0.01, 2.0)
        initial = mechanical_energy(self.model, result.states[0])
        final = mechanical_energy(self.model, result.states[-1])
        self.assertLess(abs(final - initial) / initial, 1e-8)

    def test_time_grid_must_be_exactly_divisible(self):
        with self.assertRaises(ValueError):
            simulate(self.model, 0.03, 1.0)


if __name__ == "__main__":
    unittest.main()
