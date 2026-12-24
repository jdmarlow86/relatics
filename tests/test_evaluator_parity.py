"""Cross-evaluator parity tests over the shared primitive outcome contract."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Attempt, Divide, Literal, MatchResult, QuantityType, Variable,
    infer_type, pendulum_signature,
)
from src.relatica_interpreter import evaluate_result as evaluate_small_step
from src.relatica_outcomes import evaluate_result as evaluate_recursive
from src.relatica_evaluation_result import EvaluationResult, ResultValue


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
        small = evaluate_small_step(expr, self.context, self.environment, self.signature)
        direct = evaluate_recursive(expr, self.context, self.environment, self.signature)
        self.assertIsInstance(small, EvaluationResult)
        self.assertIsInstance(direct, EvaluationResult)
        self.assertTrue(small.is_success and direct.is_success)
        self.assert_quantity_equal(small.value, direct.value)

    def test_attempted_division_failure_matches(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        small = evaluate_small_step(expr, self.context, env, self.signature)
        direct = evaluate_recursive(expr, self.context, env, self.signature)
        self.assertTrue(small.is_success and direct.is_success)
        self.assertIsInstance(small.value, ResultValue)
        self.assertIsInstance(direct.value, ResultValue)
        self.assertEqual(small.value.error_code, direct.value.error_code)
        self.assertEqual(small.value.message, direct.value.message)

    def test_unhandled_division_failure_has_same_code(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Divide(Variable("theta"), Variable("time"))
        small = evaluate_small_step(expr, self.context, env, self.signature)
        direct = evaluate_recursive(expr, self.context, env, self.signature)
        self.assertFalse(small.is_success or direct.is_success)
        self.assertEqual(small.failure.code, direct.failure.code)
        self.assertEqual(small.failure.message, direct.failure.message)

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
        small = evaluate_small_step(expr, self.context, env, self.signature)
        direct = evaluate_recursive(expr, self.context, env, self.signature)
        self.assertTrue(small.is_success and direct.is_success)
        self.assert_quantity_equal(small.value, direct.value)

    def test_static_type_judgment_agrees(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        inferred = infer_type(expr, self.context, self.signature)
        direct = evaluate_recursive(expr, self.context, self.environment, self.signature)
        self.assertTrue(direct.is_success)
        self.assertEqual(inferred.value_type.kind, direct.value.value.kind)


    def test_bounded_expression_family_has_identical_public_results(self):
        # Deterministic generated family of well-typed Angle expressions.
        angles = [Variable("theta")]
        for depth in range(1, 5):
            previous = angles[-1]
            angles.append(Add(previous, Variable("theta")))
            angles.append(Add(previous, Literal(depth / 10, QuantityType((0, 0, 0), "Angle"))))
        expressions = []
        for angle in angles:
            expressions.extend([angle, Divide(angle, Variable("time")),
                                Attempt(Divide(angle, Variable("time")))])
        for expression in expressions:
            with self.subTest(expression=expression):
                left = evaluate_small_step(expression, self.context, self.environment, self.signature)
                right = evaluate_recursive(expression, self.context, self.environment, self.signature)
                self.assertEqual(left.is_success, right.is_success)
                if left.is_success:
                    if isinstance(left.value, ResultValue):
                        self.assertIsInstance(right.value, ResultValue)
                        self.assertEqual(left.value.error_code, right.value.error_code)
                        if left.value.is_success:
                            self.assert_quantity_equal(left.value.value, right.value.value)
                    else:
                        self.assert_quantity_equal(left.value, right.value)
                else:
                    self.assertEqual(left.failure, right.failure)

    def test_both_public_apis_return_same_failure_for_zero_denominator(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expression = Divide(Variable("theta"), Variable("time"))
        left = evaluate_small_step(expression, self.context, env, self.signature)
        right = evaluate_recursive(expression, self.context, env, self.signature)
        self.assertIsInstance(left, EvaluationResult)
        self.assertIsInstance(right, EvaluationResult)
        self.assertEqual(left, right)

if __name__ == "__main__":
    unittest.main()
