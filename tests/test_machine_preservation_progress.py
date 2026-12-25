"""Combined value/effect machine preservation and progress regression tests.

Finite executable checks for the stronger machine judgment. These tests are
not a mechanized proof of the universal theorems.
"""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Literal, MatchResult, Multiply, QuantityType,
    ResultType, Subtract, Variable, infer_type, possible_errors, pendulum_signature,
)
from src.relatica_machine import (
    MachineDone, MachineFailed, MachineRunning, machine_start, machine_step,
    machine_typing_judgment,
)


class MachinePreservationProgressTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
        }
        self.environment = {
            "theta": Quantity.of(math.pi / 6, "rad"),
            "time": Quantity.of(2.0, "s"),
        }
        self.omega = QuantityType((0, 0, -1), "AngularVelocity")

    def run_checked(self, expression, environment=None):
        env = self.environment if environment is None else environment
        expected = infer_type(expression, self.context, self.signature)
        allowed = possible_errors(expression, self.context, self.signature)
        state = machine_start(expression, self.context, env, self.signature)
        steps = 0
        while isinstance(state, MachineRunning):
            self.assertTrue(machine_typing_judgment(state))
            successor = machine_step(state)
            self.assertNotEqual(successor, state, "running state must take a step")
            if isinstance(successor, MachineRunning):
                self.assertTrue(machine_typing_judgment(successor))
            state = successor
            steps += 1
            self.assertLess(steps, 1000, "finite test expression should terminate")
        if isinstance(state, MachineFailed):
            self.assertIn(state.failure.code, allowed)
        else:
            self.assertIsInstance(state, MachineDone)
            if isinstance(expected, ResultType):
                self.assertTrue(hasattr(state.value, "is_success"))
                if state.value.is_success:
                    self.assertEqual(
                        QuantityType(state.value.value.dimension, state.value.value.kind),
                        expected.value_type)
                else:
                    self.assertIn(state.value.error_code, expected.errors)
            else:
                self.assertEqual(
                    QuantityType(state.value.dimension, state.value.kind), expected)
        return state, steps

    def test_preservation_and_progress_for_expression_constructors(self):
        mass = Literal(2.0, QuantityType((1, 0, 0), "Mass"))
        acceleration = Literal(3.0, QuantityType((0, 1, -2), "LinearAcceleration"))
        expressions = (
            Literal(0.2, self.context["theta"]),
            Variable("theta"),
            Add(Variable("theta"), Literal(0.1, self.context["theta"])),
            Subtract(Variable("theta"), Literal(0.1, self.context["theta"])),
            Multiply(mass, acceleration),
            Divide(Variable("theta"), Variable("time")),
            Apply("sin", Variable("theta")),
            Attempt(Divide(Variable("theta"), Variable("time"))),
        )
        for expression in expressions:
            with self.subTest(expression=type(expression).__name__):
                terminal, steps = self.run_checked(expression)
                self.assertGreater(steps, 0)
                self.assertIsInstance(terminal, MachineDone)

    def test_unhandled_failure_is_in_original_effect_set(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0.0, "s")
        expression = Divide(Variable("theta"), Variable("time"))
        terminal, _ = self.run_checked(expression, env)
        self.assertIsInstance(terminal, MachineFailed)
        self.assertEqual(terminal.failure.code, "DivisionByZero")

    def test_attempt_captured_failure_is_result_data_not_escaping_effect(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0.0, "s")
        expression = Attempt(Divide(Variable("theta"), Variable("time")))
        terminal, _ = self.run_checked(expression, env)
        self.assertIsInstance(terminal, MachineDone)
        self.assertFalse(terminal.value.is_success)
        self.assertEqual(terminal.value.error_code, "DivisionByZero")
        self.assertEqual(possible_errors(expression, self.context, self.signature), frozenset())

    def test_match_result_progresses_through_success_and_failure_handlers(self):
        attempted = Attempt(Divide(Variable("theta"), Variable("time")))
        expression = MatchResult(
            attempted, "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        success, success_steps = self.run_checked(expression)
        self.assertIsInstance(success, MachineDone)
        self.assertGreater(success_steps, 0)
        env = dict(self.environment)
        env["time"] = Quantity.of(0.0, "s")
        failure, failure_steps = self.run_checked(expression, env)
        self.assertIsInstance(failure, MachineDone)
        self.assertAlmostEqual(failure.value.si_value, -1.0)
        self.assertGreater(failure_steps, 0)

    def test_progress_is_deterministic_for_representative_well_typed_states(self):
        expression = Add(Variable("theta"), Literal(0.1, self.context["theta"]))
        state = machine_start(expression, self.context, self.environment, self.signature)
        for _ in range(20):
            if not isinstance(state, MachineRunning):
                break
            self.assertTrue(machine_typing_judgment(state))
            first = machine_step(state)
            second = machine_step(state)
            self.assertEqual(first, second)
            self.assertNotEqual(first, state)
            state = first
        self.assertIsInstance(state, MachineDone)


if __name__ == "__main__":
    unittest.main()
