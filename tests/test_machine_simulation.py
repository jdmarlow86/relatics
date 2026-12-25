"""Determinism and recursive/explicit-machine simulation regression tests.

Finite executable evidence; not a mechanized proof of the universal theorems.
"""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Literal, MatchResult, Multiply,
    QuantityType, Subtract, Variable, pendulum_signature,
)
from src.relatica_outcomes import evaluate_result as evaluate_recursive
from src.relatica_machine import (
    MachineRunning, machine_start, machine_step, machine_evaluate,
    machine_typing_judgment,
)


class MachineSimulationTests(unittest.TestCase):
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

    def assert_outcomes_equal(self, left, right):
        self.assertEqual(left.is_success, right.is_success)
        if not left.is_success:
            self.assertEqual(left.failure.code, right.failure.code)
            self.assertEqual(left.failure.message, right.failure.message)
            return
        a, b = left.value, right.value
        self.assertEqual(type(a), type(b))
        if hasattr(a, "is_success"):
            self.assertEqual(a.is_success, b.is_success)
            self.assertEqual(a.error_code, b.error_code)
            self.assertEqual(a.message, b.message)
            if a.is_success:
                self.assert_quantity_equal(a.value, b.value)
        else:
            self.assert_quantity_equal(a, b)

    def assert_quantity_equal(self, a, b):
        self.assertEqual(a.dimension, b.dimension)
        self.assertEqual(a.kind, b.kind)
        self.assertAlmostEqual(a.si_value, b.si_value)

    def trace(self, expression, environment=None):
        env = self.environment if environment is None else environment
        state = machine_start(expression, self.context, env, self.signature)
        seen = 0
        while isinstance(state, MachineRunning):
            self.assertTrue(machine_typing_judgment(state))
            first = machine_step(state)
            second = machine_step(state)
            self.assertEqual(first, second, "one machine state must have one successor")
            self.assertNotEqual(first, state, "running machine must not stutter")
            state = first
            seen += 1
            self.assertLess(seen, 1000, "finite test expression should terminate")
        return state, seen

    def test_machine_step_is_deterministic_along_constructor_family(self):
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
                _terminal, steps = self.trace(expression)
                self.assertGreater(steps, 0)

    def test_explicit_machine_simulates_recursive_success(self):
        expression = Add(Divide(Variable("theta"), Variable("time")),
                         Divide(Variable("theta"), Variable("time")))
        machine = machine_evaluate(expression, self.context, self.environment, self.signature)
        recursive = evaluate_recursive(expression, self.context, self.environment, self.signature)
        self.assert_outcomes_equal(machine, recursive)

    def test_explicit_machine_simulates_unhandled_failure(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0.0, "s")
        expression = Divide(Variable("theta"), Variable("time"))
        machine = machine_evaluate(expression, self.context, env, self.signature)
        recursive = evaluate_recursive(expression, self.context, env, self.signature)
        self.assert_outcomes_equal(machine, recursive)

    def test_explicit_machine_simulates_attempt_capture(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0.0, "s")
        expression = Attempt(Divide(Variable("theta"), Variable("time")))
        machine = machine_evaluate(expression, self.context, env, self.signature)
        recursive = evaluate_recursive(expression, self.context, env, self.signature)
        self.assert_outcomes_equal(machine, recursive)

    def test_explicit_machine_simulates_matchresult_success_and_failure(self):
        attempted = Attempt(Divide(Variable("theta"), Variable("time")))
        expression = MatchResult(
            attempted, "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega),
        )
        for denominator, expected in ((2.0, 1), (0.0, -1)):
            env = dict(self.environment)
            env["time"] = Quantity.of(denominator, "s")
            with self.subTest(denominator=denominator):
                machine = machine_evaluate(expression, self.context, env, self.signature)
                recursive = evaluate_recursive(expression, self.context, env, self.signature)
                self.assert_outcomes_equal(machine, recursive)
                self.assertAlmostEqual(machine.value.si_value, expected * math.pi / 6 / denominator
                                       if denominator else -1.0)

    def test_bounded_nested_family_has_machine_recursive_outcome_parity(self):
        angles = [Variable("theta")]
        for depth in range(1, 5):
            prior = angles[-1]
            angles.append(Add(prior, Variable("theta")))
            angles.append(Subtract(prior, Literal(depth / 10, self.context["theta"])))
        expressions = []
        for angle in angles:
            expressions.extend((angle, Divide(angle, Variable("time")),
                                Attempt(Divide(angle, Variable("time"))),
                                Apply("sin", angle)))
        for expression in expressions:
            with self.subTest(expression=repr(expression)):
                machine = machine_evaluate(expression, self.context, self.environment, self.signature)
                recursive = evaluate_recursive(expression, self.context, self.environment, self.signature)
                self.assert_outcomes_equal(machine, recursive)



    def test_machine_trace_includes_explicit_success_terminal(self):
        from src.relatica_machine import MachineDone, machine_trace
        trace = machine_trace(Variable('theta'), self.context, self.environment, self.signature)
        self.assertIsInstance(trace[0], MachineRunning)
        self.assertIsInstance(trace[-1], MachineDone)
        self.assertEqual(len(trace), 3)
        for before, after in zip(trace, trace[1:]):
            self.assertEqual(machine_step(before), after)

    def test_machine_trace_includes_explicit_failure_terminal(self):
        from src.relatica_machine import MachineFailed, machine_trace
        env = dict(self.environment)
        env['time'] = Quantity.of(0.0, 's')
        trace = machine_trace(Divide(Variable('theta'), Variable('time')),
                              self.context, env, self.signature)
        self.assertIsInstance(trace[-1], MachineFailed)
        self.assertEqual(trace[-1].failure.code, 'DivisionByZero')
        for before, after in zip(trace, trace[1:]):
            self.assertEqual(machine_step(before), after)

    def test_attempt_trace_captures_failure_before_success_terminal(self):
        from src.relatica_machine import MachineDone, machine_trace
        env = dict(self.environment)
        env['time'] = Quantity.of(0.0, 's')
        trace = machine_trace(Attempt(Divide(Variable('theta'), Variable('time'))),
                              self.context, env, self.signature)
        self.assertTrue(any(
            getattr(state, 'control', None).__class__.__name__ == 'ResultValue'
            for state in trace[:-1]))
        self.assertIsInstance(trace[-1], MachineDone)
        self.assertFalse(trace[-1].value.is_success)

    def test_machine_trace_rejects_nonpositive_transition_budget(self):
        from src.relatica_machine import machine_trace
        with self.assertRaises(ValueError):
            machine_trace(Variable('theta'), self.context, self.environment,
                          self.signature, max_steps=0)

if __name__ == "__main__":
    unittest.main()
