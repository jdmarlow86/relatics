"""Finite regression evidence for expression-level effect inference.

These tests exercise the structural cases used by the paper induction. They
are executable checks, not a universal proof over all signatures or values.
"""
import unittest

from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Literal, MatchResult, Multiply,
    QuantityType, ResultLiteral, ResultType, Subtract, Variable,
    infer_type, pendulum_signature, possible_errors,
)


class ExpressionEffectSoundnessTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
        }
        self.angle = Literal(0.5, self.context["theta"])
        self.time = Literal(2.0, self.context["time"])
        self.zero_time = Literal(0.0, self.context["time"])

    def test_literals_and_variables_have_no_effects(self):
        self.assertEqual(possible_errors(self.angle, self.context, self.signature), frozenset())
        self.assertEqual(possible_errors(Variable("theta"), self.context, self.signature), frozenset())

    def test_each_binary_constructor_has_only_declared_effects(self):
        mass = Literal(2.0, QuantityType((1, 0, 0), "Mass"))
        acceleration = Literal(3.0, QuantityType((0, 1, -2), "LinearAcceleration"))
        expressions = (
            Add(self.angle, self.angle),
            Subtract(self.angle, self.angle),
            Multiply(mass, acceleration),
            Divide(self.angle, self.time),
        )
        for expression in expressions:
            with self.subTest(expression=type(expression).__name__):
                infer_type(expression, self.context, self.signature)
                effects = possible_errors(expression, self.context, self.signature)
                self.assertTrue(effects.issubset(set(self.signature.failure_kinds)))

    def test_division_includes_operand_and_operator_effects(self):
        expression = Divide(self.angle, self.zero_time)
        self.assertEqual(possible_errors(expression, self.context, self.signature),
                         frozenset({"DivisionByZero", "NonFiniteResult"}))

    def test_function_application_includes_function_rule_effects(self):
        expression = Apply("sin", self.angle)
        self.assertEqual(possible_errors(expression, self.context, self.signature),
                         frozenset({"NonFiniteResult"}))

    def test_attempt_consumes_inner_effects_and_records_them_in_result_type(self):
        expression = Attempt(Divide(self.angle, self.zero_time))
        self.assertEqual(possible_errors(expression, self.context, self.signature), frozenset())
        result_type = infer_type(expression, self.context, self.signature)
        self.assertIsInstance(result_type, ResultType)
        self.assertEqual(set(result_type.errors), {"DivisionByZero", "NonFiniteResult"})

    def test_match_result_effects_are_branch_effects(self):
        attempted = Attempt(Divide(self.angle, self.time))
        ratio = QuantityType((0, 0, 0), "Ratio")
        result_value = ResultLiteral(ResultType(ratio, ("NonFiniteResult",)), value=0.25)
        expression = MatchResult(attempted, "omega", result_value,
                                 (("DivisionByZero", result_value),),
                                 default_failure_branch=result_value)
        self.assertEqual(possible_errors(expression, self.context, self.signature), frozenset())

    def test_nested_expression_effects_are_compositional(self):
        expression = Add(Divide(self.angle, self.zero_time),
                         Divide(self.angle, self.time))
        self.assertEqual(possible_errors(expression, self.context, self.signature),
                         frozenset({"DivisionByZero", "NonFiniteResult"}))

    def test_add_subtract_require_unique_signature_rules(self):
        from dataclasses import replace
        from src.relatica_static_types import StaticTypeError
        signature = replace(self.signature, operator_rules=tuple(
            rule for rule in self.signature.operator_rules
            if not (rule.operator == "add" and rule.left_kind == "Angle")))
        with self.assertRaises(StaticTypeError):
            infer_type(Add(self.angle, self.angle), self.context, signature)


if __name__ == "__main__":
    unittest.main()
