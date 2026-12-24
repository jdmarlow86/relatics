"""Cross-evaluator parity tests over the shared primitive outcome contract."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Attempt, Divide, Literal, MatchResult, QuantityType, Variable,
    infer_type, pendulum_signature,
)
from src.relatica_interpreter import (evaluate_result as evaluate_small_step, step, is_final_value, EvaluationError)
from src.relatica_outcomes import evaluate_result as evaluate_recursive
from src.relatica_evaluation_result import EvaluationResult, ResultValue
from src.relatica_static_types import ResultLiteral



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


    def run_small_step_trace(self, expression, environment):
        current = expression
        trace = [current]
        for _ in range(10000):
            if is_final_value(current):
                if isinstance(current, Literal):
                    return EvaluationResult.success(Quantity(
                        current.value, current.quantity_type.dimension,
                        current.quantity_type.kind)), trace
                if isinstance(current, ResultLiteral):
                    if current.value is not None:
                        value = Quantity(current.value,
                                         current.result_type.value_type.dimension,
                                         current.result_type.value_type.kind)
                        return EvaluationResult.success(ResultValue(value=value)), trace
                    return EvaluationResult.success(ResultValue(
                        error_code=current.error_code, message=current.message)), trace
            try:
                following = step(current, self.context, environment, self.signature)
            except EvaluationError as exc:
                if exc.code not in (self.signature.failure_kinds or {}):
                    raise
                return EvaluationResult.failed(exc.code, str(exc)), trace
            if following is None:
                raise AssertionError("Non-final expression returned no transition.")
            current = following
            trace.append(current)
        raise AssertionError("Small-step trace exceeded the test bound.")

    def test_small_step_traces_agree_with_recursive_results(self):
        env_ok = dict(self.environment)
        env_zero = dict(self.environment)
        env_zero["time"] = Quantity.of(0, "s")
        angle = Add(Variable("theta"), Literal(
            0.25, QuantityType((0, 0, 0), "Angle")))
        expressions = [
            angle,
            Divide(angle, Variable("time")),
            Attempt(Divide(angle, Variable("time"))),
            MatchResult(
                Attempt(Divide(angle, Variable("time"))), "omega",
                Variable("omega"),
                (("DivisionByZero", Literal(
                    -1.0, QuantityType((0, 0, -1), "AngularVelocity"))),),
                Literal(-2.0, QuantityType((0, 0, -1), "AngularVelocity"))),
        ]
        for expression in expressions:
            for env in (env_ok, env_zero):
                with self.subTest(expression=expression, environment=env):
                    trace_result, trace = self.run_small_step_trace(expression, env)
                    recursive = evaluate_recursive(
                        expression, self.context, env, self.signature)
                    self.assertEqual(trace_result.is_success, recursive.is_success)
                    if trace_result.is_success:
                        if isinstance(trace_result.value, ResultValue):
                            self.assertIsInstance(recursive.value, ResultValue)
                            self.assertEqual(trace_result.value.error_code,
                                             recursive.value.error_code)
                            if trace_result.value.is_success:
                                self.assert_quantity_equal(
                                    trace_result.value.value, recursive.value.value)
                        else:
                            self.assert_quantity_equal(trace_result.value,
                                                       recursive.value)
                    else:
                        self.assertEqual(trace_result.failure, recursive.failure)
                    # Each ordinary reduction preserves its inferred type.
                    for before, after in zip(trace, trace[1:]):
                        self.assertEqual(
                            infer_type(before, self.context, self.signature),
                            infer_type(after, self.context, self.signature))

if __name__ == "__main__":
    unittest.main()
