"""Finite executable evidence for primitive failure-effect soundness."""
import math
import unittest

from src.relatica_primitives import (
    PrimitiveContractError, PrimitiveOutcome, apply_binary, apply_function,
)
from src.relatica_static_types import (
    Add, Apply, Divide, Multiply, Subtract, pendulum_signature,
)
from src.relatica_units import Quantity


class PrimitiveEffectSoundnessTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()

    def quantity(self, kind, value):
        dimension = self.signature.kinds[kind].dimension
        return Quantity(value, dimension, kind)

    def test_every_operator_rule_returns_only_declared_failure_codes(self):
        expressions = {
            "add": Add,
            "sub": Subtract,
            "mul": Multiply,
            "div": Divide,
        }
        for rule in self.signature.operator_rules:
            with self.subTest(rule=rule):
                if rule.operator == "div":
                    left, right = self.quantity(rule.left_kind, 1.0), self.quantity(rule.right_kind, 0.0)
                elif rule.operator == "mul":
                    left, right = self.quantity(rule.left_kind, 1e308), self.quantity(rule.right_kind, 1e308)
                elif rule.operator == "add":
                    left, right = self.quantity(rule.left_kind, 1e308), self.quantity(rule.right_kind, 1e308)
                else:
                    left, right = self.quantity(rule.left_kind, 1e308), self.quantity(rule.right_kind, -1e308)
                outcome = apply_binary(expressions[rule.operator](None, None), left, right, self.signature)
                if not outcome.is_success:
                    self.assertIn(outcome.failure.code, rule.failures)
                    self.assertIn(outcome.failure.code, self.signature.failure_kinds)

    def test_every_default_function_failure_is_declared(self):
        angle = Quantity.of(1e308, "rad")
        for rule in self.signature.function_rules:
            with self.subTest(function=rule.name):
                outcome = apply_function(rule.name, angle, self.signature)
                if not outcome.is_success:
                    self.assertIn(outcome.failure.code, rule.failures)
                    self.assertIn(outcome.failure.code, self.signature.failure_kinds)
                else:
                    self.assertTrue(math.isfinite(outcome.value.si_value))

    def test_custom_function_cannot_emit_an_undeclared_failure(self):
        rule = self.signature.function_rules[0]
        argument = self.quantity(rule.input_kind, 0.5)
        functions = {rule.name: lambda _value: PrimitiveOutcome.failed("InventedFailure", "no")}
        with self.assertRaises(PrimitiveContractError):
            apply_function(rule.name, argument, self.signature, functions)

    def test_custom_function_declared_failure_is_returned_as_data(self):
        rule = self.signature.function_rules[0]
        declared = rule.failures[0]
        argument = self.quantity(rule.input_kind, 0.5)
        functions = {rule.name: lambda _value: PrimitiveOutcome.failed(declared, "declared")}
        outcome = apply_function(rule.name, argument, self.signature, functions)
        self.assertFalse(outcome.is_success)
        self.assertEqual(outcome.failure.code, declared)

    def test_signature_rejects_undeclared_primitive_failure_names(self):
        from dataclasses import replace
        from src.relatica_static_types import OperatorRule, StaticTypeError
        bad = replace(
            self.signature,
            operator_rules=self.signature.operator_rules + (
                OperatorRule("mul", "Mass", "LinearAcceleration", "Force",
                             ("InventedFailure",)),
            ),
        )
        with self.assertRaises(StaticTypeError):
            bad.validate()


if __name__ == "__main__":
    unittest.main()
