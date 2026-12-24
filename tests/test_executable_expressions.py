import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, FailureKind, FunctionRule, Literal, MatchResult, Multiply, OperatorRule, QuantityKind, QuantitySignature, QuantityType, ResultLiteral,
    ResultType, StaticTypeError,
    Variable, infer_type, pendulum_signature,
)
from src.relatica_interpreter import (
    EvaluationError, ResultValue, evaluate, is_final_value, step, step_checked,
)


class ExecutableExpressionTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "theta2": QuantityType((0, 0, 0), "Angle"),
            "ratio": QuantityType((0, 0, 0), "Ratio"),
            "omega": QuantityType((0, 0, -1), "AngularVelocity"),
            "time": QuantityType((0, 0, 1), "Time"),
            "gravity": QuantityType((0, 1, -2), "LinearAcceleration"),
            "length": QuantityType((0, 1, 0), "Length"),
            "mass": QuantityType((1, 0, 0), "Mass"),
        }
        self.environment = {
            "theta": Quantity.of(math.pi / 6, "rad"),
            "theta2": Quantity.of(math.pi / 3, "rad"),
            "ratio": Quantity.of(0.5, "1"),
            "omega": Quantity.of(2, "rad/s"),
            "time": Quantity.of(4, "s"),
            "gravity": Quantity.of(9.81, "m/s^2"),
            "length": Quantity.of(2, "m"),
            "mass": Quantity.of(0.2, "kg"),
        }

    def test_literal_is_a_well_typed_final_value(self):
        expr = Literal(3.0, QuantityType((0, 0, 0), "Ratio"))
        self.assertEqual(infer_type(expr, self.context, self.signature).kind, "Ratio")
        self.assertTrue(is_final_value(expr))
        self.assertIsNone(step(expr, self.context, self.environment, self.signature))

    def test_variable_reduces_to_environment_literal(self):
        expr = Variable("theta")
        result = step(expr, self.context, self.environment, self.signature)
        self.assertEqual(result, Literal(math.pi / 6, QuantityType((0, 0, 0), "Angle")))

    def test_sine_evaluates_in_radians_and_returns_ratio(self):
        result = evaluate(Apply("sin", Variable("theta")), self.context,
                          self.environment, self.signature)
        self.assertAlmostEqual(result.si_value, 0.5)
        self.assertEqual(result.kind, "Ratio")

    def test_cosine_evaluates(self):
        result = evaluate(Apply("cos", Variable("theta")), self.context,
                          self.environment, self.signature)
        self.assertAlmostEqual(result.si_value, math.sqrt(3) / 2)
        self.assertEqual(result.kind, "Ratio")

    def test_angle_divided_by_time_evaluates_angular_velocity(self):
        expr = Divide(Variable("theta"), Variable("time"))
        result = evaluate(expr, self.context, self.environment, self.signature)
        self.assertAlmostEqual(result.to("rad/s"), math.pi / 24)
        self.assertEqual(result.kind, "AngularVelocity")

    def test_gravity_over_length_evaluates_angular_acceleration(self):
        expr = Divide(Variable("gravity"), Variable("length"))
        result = evaluate(expr, self.context, self.environment, self.signature)
        self.assertAlmostEqual(result.si_value, 4.905)
        self.assertEqual(result.kind, "AngularAcceleration")

    def test_energy_expression_evaluates(self):
        expr = Multiply(Multiply(Variable("mass"), Variable("gravity")),
                        Variable("length"))
        result = evaluate(expr, self.context, self.environment, self.signature)
        self.assertAlmostEqual(result.to("J"), 3.924)
        self.assertEqual(result.kind, "Energy")

    def test_addition_evaluates_after_left_to_right_reduction(self):
        expr = Add(Variable("theta"), Variable("theta2"))
        result = evaluate(expr, self.context, self.environment, self.signature)
        self.assertAlmostEqual(result.to("rad"), math.pi / 2)

    def test_static_type_error_prevents_evaluation(self):
        expr = Apply("sin", Variable("ratio"))
        with self.assertRaises(StaticTypeError):
            evaluate(expr, self.context, self.environment, self.signature)

    def test_runtime_environment_must_match_static_context(self):
        bad = dict(self.environment)
        bad["theta"] = Quantity.of(1, "m")
        with self.assertRaises(EvaluationError):
            evaluate(Variable("theta"), self.context, bad, self.signature)

    def test_missing_runtime_function_is_reported(self):
        custom_sig = self.signature
        expr = Apply("cos", Variable("theta"))
        with self.assertRaises(EvaluationError):
            evaluate(expr, self.context, self.environment, custom_sig, functions={})

    def test_division_by_zero_is_a_defined_runtime_error(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Divide(Variable("theta"), Variable("time"))
        with self.assertRaises(EvaluationError):
            evaluate(expr, self.context, env, self.signature)

    def test_checked_step_preserves_type(self):
        expr = Add(Variable("theta"), Variable("theta2"))
        before = infer_type(expr, self.context, self.signature)
        once = step_checked(expr, self.context, self.environment, self.signature)
        self.assertEqual(infer_type(once, self.context, self.signature), before)

    def test_literal_with_undeclared_or_wrong_dimension_kind_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Literal(1.0, QuantityType((0, 0, 0), "Mystery")),
                       self.context, self.signature)
        with self.assertRaises(StaticTypeError):
            infer_type(Literal(1.0, QuantityType((1, 0, 0), "Angle")),
                       self.context, self.signature)


class ExplicitPartialityTests(unittest.TestCase):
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

    def test_attempt_of_successful_division_returns_success_result(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        result = evaluate(expr, self.context, self.environment, self.signature)
        self.assertTrue(result.is_success)
        self.assertIsNone(result.error_code)
        self.assertAlmostEqual(result.value.to("rad/s"), math.pi / 12)

    def test_attempt_of_zero_division_returns_declared_failure(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        result = evaluate(expr, self.context, env, self.signature)
        self.assertFalse(result.is_success)
        self.assertIsNone(result.value)
        self.assertEqual(result.error_code, "DivisionByZero")

    def test_attempt_has_result_type_with_inner_quantity_type(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        inferred = infer_type(expr, self.context, self.signature)
        self.assertIsInstance(inferred, ResultType)
        self.assertEqual(inferred.value_type, QuantityType((0, 0, -1), "AngularVelocity"))
        self.assertIn("DivisionByZero", inferred.errors)

    def test_result_literal_is_a_final_expression_value(self):
        result_type = ResultType(QuantityType((0, 0, -1), "AngularVelocity"),
                                 ("DivisionByZero",))
        value = ResultLiteral(result_type, None, "DivisionByZero", "zero denominator")
        self.assertTrue(is_final_value(value))
        self.assertEqual(infer_type(value, {}, self.signature), result_type)

    def test_attempt_does_not_hide_undeclared_failures(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        with self.assertRaises(StaticTypeError):
            evaluate(expr, {"theta": QuantityType((0, 0, 0), "Angle")},
                     {"theta": self.environment["theta"]}, self.signature)



class ResultMatchingTests(unittest.TestCase):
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
        self.expr = Attempt(Divide(Variable("theta"), Variable("time")))
        self.angular_velocity = QuantityType((0, 0, -1), "AngularVelocity")

    def handlers(self, success_branch=None):
        return MatchResult(
            self.expr, "computed",
            success_branch or Variable("computed"),
            (("DivisionByZero", Literal(-1.0, self.angular_velocity)),),
            Literal(-2.0, self.angular_velocity),
        )

    def test_success_branch_receives_bound_quantity(self):
        result = evaluate(self.handlers(), self.context, self.environment, self.signature)
        self.assertAlmostEqual(result.to("rad/s"), math.pi / 12)

    def test_declared_failure_selects_matching_handler(self):
        env = dict(self.environment)
        env["time"] = Quantity.of(0, "s")
        result = evaluate(self.handlers(), self.context, env, self.signature)
        self.assertAlmostEqual(result.si_value, -1.0)

    def test_default_branch_handles_unlisted_declared_failures(self):
        expr = MatchResult(
            self.expr, "computed", Variable("computed"),
            (("DivisionByZero", Literal(-1.0, self.angular_velocity)),),
            Literal(-2.0, self.angular_velocity),
        )
        # NonFiniteResult is covered by the explicit default branch.
        self.assertEqual(infer_type(expr, self.context, self.signature), self.angular_velocity)

    def test_missing_failure_handler_is_rejected_statically(self):
        expr = MatchResult(self.expr, "computed", Variable("computed"),
                           (("DivisionByZero", Literal(-1.0, self.angular_velocity)),))
        with self.assertRaises(StaticTypeError):
            infer_type(expr, self.context, self.signature)

    def test_mismatched_branch_types_are_rejected(self):
        expr = MatchResult(
            self.expr, "computed", Variable("computed"),
            (("DivisionByZero", Literal(1.0, QuantityType((0, 0, 0), "Ratio"))),),
            Literal(-2.0, self.angular_velocity),
        )
        with self.assertRaises(StaticTypeError):
            infer_type(expr, self.context, self.signature)

    def test_duplicate_and_undeclared_handlers_are_rejected(self):
        duplicate = MatchResult(
            self.expr, "computed", Variable("computed"),
            (("DivisionByZero", Literal(-1.0, self.angular_velocity)),
             ("DivisionByZero", Literal(-1.0, self.angular_velocity))),
            Literal(-2.0, self.angular_velocity),
        )
        with self.assertRaises(StaticTypeError):
            infer_type(duplicate, self.context, self.signature)
        unknown = MatchResult(
            self.expr, "computed", Variable("computed"),
            (("UnknownFailure", Literal(-1.0, self.angular_velocity)),),
            Literal(-2.0, self.angular_velocity),
        )
        with self.assertRaises(StaticTypeError):
            infer_type(unknown, self.context, self.signature)


class SignatureFailureDeclarationTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
        }

    def test_division_result_failures_come_from_operator_signature(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        inferred = infer_type(expr, self.context, self.signature)
        self.assertEqual(
            set(inferred.errors), {"DivisionByZero", "NonFiniteResult"}
        )

    def test_function_result_failures_come_from_function_signature(self):
        expr = Attempt(Apply("sin", Variable("theta")))
        inferred = infer_type(expr, self.context, self.signature)
        self.assertEqual(set(inferred.errors), {"NonFiniteResult"})

    def test_custom_function_can_declare_domain_failure(self):
        kinds = dict(self.signature.kinds)
        failures = dict(self.signature.failure_kinds or {})
        failures["OutsideDomain"] = FailureKind("OutsideDomain", "Input is outside function domain.")
        functions = self.signature.function_rules + (
            FunctionRule("custom", "Angle", "Ratio", ("OutsideDomain",)),
        )
        custom = QuantitySignature(kinds, self.signature.operator_rules, functions, failures)
        expr = Attempt(Apply("custom", Variable("theta")))
        self.assertEqual(infer_type(expr, self.context, custom).errors, ("OutsideDomain",))

    def test_signature_rejects_undeclared_failure_reference(self):
        broken = QuantitySignature(
            dict(self.signature.kinds),
            self.signature.operator_rules + (
                OperatorRule("div", "Angle", "Time", "AngularVelocity", ("NotDeclared",)),
            ),
            self.signature.function_rules,
            self.signature.failure_kinds,
        )
        with self.assertRaises(StaticTypeError):
            broken.validate()

    def test_failure_kinds_are_extensible_without_checker_changes(self):
        failures = dict(self.signature.failure_kinds or {})
        failures["ConvergenceFailure"] = FailureKind("ConvergenceFailure", "Numerical method did not converge.")
        extended = QuantitySignature(
            dict(self.signature.kinds), self.signature.operator_rules,
            self.signature.function_rules, failures,
        )
        extended.validate()
        self.assertIn("ConvergenceFailure", extended.failure_kinds)


if __name__ == "__main__":
    unittest.main()
