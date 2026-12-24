"""Continuation typing and preservation tests for the explicit machine."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Attempt, Divide, Literal, MatchResult, QuantityType, Variable,
    pendulum_signature,
)
from src.relatica_machine import (
    MachineDone, MachineFailed, machine_start, machine_step,
    machine_typing_judgment, validate_machine_state,
)
from src.relatica_outcomes import InterpreterContractError


class ContinuationTypingTests(unittest.TestCase):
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
        self.omega = QuantityType((0, 0, -1), "AngularVelocity")

    def assert_trace_well_typed(self, expression, environment=None):
        state = machine_start(expression, self.context,
                              self.environment if environment is None else environment,
                              self.signature)
        count = 0
        while not isinstance(state, (MachineDone, MachineFailed)):
            self.assertTrue(machine_typing_judgment(state))
            next_state = machine_step(state)
            if isinstance(next_state, type(state)) and next_state == state:
                self.fail("A running state did not make progress.")
            state = next_state
            count += 1
            self.assertLess(count, 1000)
        return state

    def test_arithmetic_trace_preserves_machine_typing(self):
        expr = Add(Variable("theta"), Literal(0.5, self.context["theta"]))
        self.assertIsInstance(self.assert_trace_well_typed(expr), MachineDone)

    def test_attempt_failure_trace_preserves_machine_typing(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        terminal = self.assert_trace_well_typed(expr, env)
        self.assertIsInstance(terminal, MachineDone)

    def test_unhandled_failure_trace_preserves_machine_typing(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Divide(Variable("theta"), Variable("time"))
        terminal = self.assert_trace_well_typed(expr, env)
        self.assertIsInstance(terminal, MachineFailed)

    def test_match_success_branch_and_scope_restore_are_well_typed(self):
        expr = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega",
            Add(Variable("omega"), Literal(1.0, self.omega)),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        terminal = self.assert_trace_well_typed(expr)
        self.assertIsInstance(terminal, MachineDone)

    def test_match_failure_branch_is_well_typed(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        terminal = self.assert_trace_well_typed(expr, env)
        self.assertIsInstance(terminal, MachineDone)

    def test_malformed_control_frame_pair_is_rejected(self):
        state = machine_start(Add(Variable("theta"), Variable("theta")),
                              self.context, self.environment, self.signature)
        # After decomposition, the left operand is expected to be an Angle.
        state = machine_step(state)
        bad = type(state)(
            control=Literal(1.0, self.omega),
            context=state.context, environment=state.environment,
            signature=state.signature, functions=state.functions,
            continuation=state.continuation, expected_type=state.expected_type)
        with self.assertRaises(InterpreterContractError):
            validate_machine_state(bad)

    def test_each_running_transition_preserves_typing(self):
        expr = Add(
            Divide(Variable("theta"), Variable("time")),
            Literal(0.25, self.omega))
        self.assertIsInstance(self.assert_trace_well_typed(expr), MachineDone)


if __name__ == "__main__":
    unittest.main()
