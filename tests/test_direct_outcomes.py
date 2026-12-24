"""Conformance tests for direct result-producing evaluation."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, FailureKind, Literal, MatchResult,
    QuantityType, ResultLiteral, ResultType, Variable, infer_type,
    pendulum_signature,
)
from src.relatica_outcomes import (
    InterpreterContractError, Outcome, evaluate_outcome,
)


class DirectOutcomeTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
            "time2": QuantityType((0, 0, 1), "Time"),
        }
        self.environment = {
            "theta": Quantity.of(math.pi / 6, "rad"),
            "time": Quantity.of(2, "s"),
            "time2": Quantity.of(4, "s"),
        }

    def test_successful_division_returns_outcome_quantity(self):
        result = evaluate_outcome(
            Divide(Variable("theta"), Variable("time")), self.context,
            self.environment, self.signature)
        self.assertTrue(result.is_success)
        self.assertAlmostEqual(result.value.to("rad/s"), math.pi / 12)

    def test_zero_division_returns_failure_without_exception(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        result = evaluate_outcome(
            Divide(Variable("theta"), Variable("time")), self.context,
            env, self.signature)
        self.assertFalse(result.is_success)
        self.assertEqual(result.failure.code, "DivisionByZero")

    def test_attempt_converts_declared_failure_to_result_value(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        result = evaluate_outcome(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            self.context, env, self.signature)
        self.assertTrue(result.is_success)
        self.assertIsNotNone(result.value)
        self.assertEqual(result.value.error_code, "DivisionByZero")

    def test_attempt_wraps_successful_value(self):
        result = evaluate_outcome(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            self.context, self.environment, self.signature)
        self.assertTrue(result.is_success)
        self.assertTrue(result.value.is_success)
        self.assertAlmostEqual(result.value.value.to("rad/s"), math.pi / 12)

    def test_nested_failure_propagates_to_outer_attempt(self):
        expr = Attempt(Add(
            Divide(Variable("theta"), Variable("time")),
            Divide(Variable("theta"), Variable("time2"))))
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        result = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertTrue(result.is_success)
        self.assertEqual(result.value.error_code, "DivisionByZero")

    def test_match_result_selects_failure_branch(self):
        expr = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega",
            Variable("omega"),
            (("DivisionByZero", Literal(-1.0, QuantityType((0, 0, -1), "AngularVelocity"))),),
            Literal(-2.0, QuantityType((0, 0, -1), "AngularVelocity")))
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        result = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertTrue(result.is_success)
        self.assertEqual(result.value.si_value, -1.0)

    def test_match_result_selects_success_branch(self):
        expr = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, QuantityType((0, 0, -1), "AngularVelocity"))),),
            Literal(-2.0, QuantityType((0, 0, -1), "AngularVelocity")))
        result = evaluate_outcome(expr, self.context, self.environment, self.signature)
        self.assertTrue(result.is_success)
        self.assertAlmostEqual(result.value.to("rad/s"), math.pi / 12)

    def test_missing_implementation_is_contract_error_not_declared_failure(self):
        with self.assertRaises(InterpreterContractError):
            evaluate_outcome(Apply("sin", Variable("theta")), self.context,
                             self.environment, self.signature, functions={})

    def test_runtime_type_mismatch_is_contract_error(self):
        env = dict(self.environment)
        env["theta"] = Quantity.of(1, "m")
        with self.assertRaises(InterpreterContractError):
            evaluate_outcome(Variable("theta"), self.context, env, self.signature)

    def test_result_literal_evaluates_directly(self):
        typ = ResultType(QuantityType((0, 0, -1), "AngularVelocity"), ("DivisionByZero",))
        expr = ResultLiteral(typ, None, "DivisionByZero", "zero denominator")
        result = evaluate_outcome(expr, {}, {}, self.signature)
        self.assertTrue(result.is_success)
        self.assertEqual(result.value.error_code, "DivisionByZero")

    def test_arithmetic_failure_propagates_without_being_reclassified(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Add(Divide(Variable("theta"), Variable("time")),
                   Divide(Variable("theta"), Variable("time2")))
        result = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertFalse(result.is_success)
        self.assertEqual(result.failure.code, "DivisionByZero")

    def test_static_type_error_is_not_captured(self):
        with self.assertRaises(Exception):
            evaluate_outcome(Apply("sin", Literal(1.0, QuantityType((0, 0, 0), "Ratio"))),
                             {}, {}, self.signature)


if __name__ == "__main__":
    unittest.main()
