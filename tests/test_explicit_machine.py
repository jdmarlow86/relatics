"""Tests for Relatica's explicit abstract machine."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Attempt, Divide, Literal, MatchResult, QuantityType, Variable,
    pendulum_signature,
)
from src.relatica_evaluation_result import EvaluationResult, ResultValue
from src.relatica_outcomes import evaluate_result as evaluate_recursive
from src.relatica_machine import (
    MachineDone, MachineFailed, MachineRunning, machine_evaluate,
    machine_start, machine_step,
)


class ExplicitMachineTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
        }
        self.environment = {
            "theta": Quantity.of(math.pi / 6, "rad"),
            "time": Quantity.of(2, "s"),
        }
        self.omega_type = QuantityType((0, 0, -1), "AngularVelocity")

    def run_to_terminal(self, expression, environment=None):
        state = machine_start(
            expression, self.context,
            self.environment if environment is None else environment,
            self.signature)
        trace = [state]
        for _ in range(1000):
            if isinstance(state, (MachineDone, MachineFailed)):
                return state, trace
            state = machine_step(state)
            trace.append(state)
        self.fail("Machine did not terminate within the test bound.")

    def assert_same_quantity(self, left, right):
        self.assertEqual(left.dimension, right.dimension)
        self.assertEqual(left.kind, right.kind)
        self.assertAlmostEqual(left.si_value, right.si_value)

    def test_success_reaches_explicit_done_state(self):
        expression = Add(Variable("theta"), Literal(
            0.25, QuantityType((0, 0, 0), "Angle")))
        terminal, trace = self.run_to_terminal(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertGreater(len(trace), 1)
        recursive = evaluate_recursive(expression, self.context,
                                        self.environment, self.signature)
        self.assertTrue(recursive.is_success)
        self.assert_same_quantity(terminal.value, recursive.value)

    def test_unhandled_declared_failure_reaches_explicit_failed_state(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expression = Divide(Variable("theta"), Variable("time"))
        terminal, _ = self.run_to_terminal(expression, env)
        self.assertIsInstance(terminal, MachineFailed)
        self.assertEqual(terminal.failure.code, "DivisionByZero")
        recursive = evaluate_recursive(expression, self.context, env, self.signature)
        self.assertFalse(recursive.is_success)
        self.assertEqual(terminal.failure.code, recursive.failure.code)

    def test_attempt_captures_failure_in_explicit_continuation(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expression = Attempt(Divide(Variable("theta"), Variable("time")))
        terminal, trace = self.run_to_terminal(expression, env)
        self.assertIsInstance(terminal, MachineDone)
        self.assertIsInstance(terminal.value, ResultValue)
        self.assertEqual(terminal.value.error_code, "DivisionByZero")
        self.assertTrue(any(isinstance(s, MachineRunning) and
                            any(type(f).__name__ == "AttemptFrame"
                                for f in s.continuation) for s in trace))

    def test_attempt_success_returns_successful_result_value(self):
        expression = Attempt(Divide(Variable("theta"), Variable("time")))
        terminal, _ = self.run_to_terminal(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertIsInstance(terminal.value, ResultValue)
        self.assertTrue(terminal.value.is_success)
        recursive = evaluate_recursive(expression, self.context,
                                        self.environment, self.signature)
        self.assertTrue(recursive.is_success)
        self.assertAlmostEqual(terminal.value.value.si_value,
                               recursive.value.value.si_value)

    def test_match_result_success_branch_binding_is_scoped(self):
        expression = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega",
            Add(Variable("omega"), Literal(1.0, self.omega_type)),
            (("DivisionByZero", Literal(-1.0, self.omega_type)),),
            Literal(-2.0, self.omega_type))
        terminal, _ = self.run_to_terminal(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertAlmostEqual(terminal.value.si_value,
                               math.pi / 12 + 1.0)
        self.assertNotIn("omega", self.environment)

    def test_match_result_failure_handler(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expression = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega_type)),),
            Literal(-2.0, self.omega_type))
        terminal, _ = self.run_to_terminal(expression, env)
        self.assertIsInstance(terminal, MachineDone)
        self.assertAlmostEqual(terminal.value.si_value, -1.0)

    def test_public_machine_api_returns_shared_evaluation_result(self):
        expression = Add(Variable("theta"), Variable("theta"))
        result = machine_evaluate(expression, self.context,
                                  self.environment, self.signature)
        self.assertIsInstance(result, EvaluationResult)
        self.assertTrue(result.is_success)

    def test_transition_is_deterministic(self):
        expression = Add(Variable("theta"), Variable("theta"))
        initial = machine_start(expression, self.context,
                                self.environment, self.signature)
        self.assertEqual(machine_step(initial), machine_step(initial))


if __name__ == "__main__":
    unittest.main()
