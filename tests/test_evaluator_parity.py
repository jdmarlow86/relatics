"""Cross-evaluator parity tests over the shared primitive outcome contract."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Attempt, Divide, Literal, MatchResult, QuantityType, Variable,
    infer_type, pendulum_signature,
)
from src.relatica_interpreter import EvaluationError, ResultValue, evaluate
from src.relatica_outcomes import evaluate_outcome


class EvaluatorParityTests(unittest.TestCase):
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

    def assert_quantity_equal(self, left, right):
        self.assertEqual(left.dimension, right.dimension)
        self.assertEqual(left.kind, right.kind)
        self.assertAlmostEqual(left.si_value, right.si_value)

    def test_successful_arithmetic_matches(self):
        expr = Add(Divide(Variable("theta"), Variable("time")),
                   Divide(Variable("theta"), Variable("time")))
        small = evaluate(expr, self.context, self.environment, self.signature)
        direct = evaluate_outcome(expr, self.context, self.environment, self.signature)
        self.assertTrue(direct.is_success)
        self.assert_quantity_equal(small, direct.value)

    def test_attempted_division_failure_matches(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        small = evaluate(expr, self.context, env, self.signature)
        direct = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertTrue(direct.is_success)
        self.assertIsInstance(small, ResultValue)
        self.assertIsInstance(direct.value, ResultValue)
        self.assertEqual(small.error_code, direct.value.error_code)
        self.assertEqual(small.message, direct.value.message)

    def test_unhandled_division_failure_has_same_code(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Divide(Variable("theta"), Variable("time"))
        with self.assertRaises(EvaluationError) as caught:
            evaluate(expr, self.context, env, self.signature)
        direct = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertFalse(direct.is_success)
        self.assertEqual(caught.exception.code, direct.failure.code)

    def test_match_result_recovery_matches(self):
        angular_velocity = QuantityType((0, 0, -1), "AngularVelocity")
        expr = MatchResult(
            Attempt(Divide(Variable("theta"), Variable("time"))),
            "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, angular_velocity)),),
            Literal(-2.0, angular_velocity),
        )
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        small = evaluate(expr, self.context, env, self.signature)
        direct = evaluate_outcome(expr, self.context, env, self.signature)
        self.assertTrue(direct.is_success)
        self.assert_quantity_equal(small, direct.value)

    def test_static_type_judgment_agrees(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        inferred = infer_type(expr, self.context, self.signature)
        direct = evaluate_outcome(expr, self.context, self.environment, self.signature)
        self.assertTrue(direct.is_success)
        self.assertEqual(inferred.value_type.kind, direct.value.value.kind)


if __name__ == "__main__":
    unittest.main()
