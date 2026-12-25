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


    def test_binary_rejects_wrong_runtime_input_type_before_execution(self):
        from src.relatica_static_types import Divide
        wrong_left = Quantity(1.0, self.signature.kinds["Time"].dimension, "Time")
        right = self.quantity("Time", 2.0)
        with self.assertRaises(PrimitiveContractError):
            apply_binary(Divide(None, None), wrong_left, right, self.signature)

    def test_binary_rejects_wrong_runtime_result_kind(self):
        from dataclasses import replace
        from src.relatica_static_types import OperatorRule, Divide
        # A deliberately inconsistent runtime kind algebra must be caught
        # at the primitive boundary rather than leak as a typed success.
        signature = replace(
            self.signature,
            operator_rules=tuple(
                OperatorRule(r.operator, r.left_kind, r.right_kind,
                             "Ratio" if r.operator == "div" and
                             r.left_kind == "Angle" and r.right_kind == "Time"
                             else r.result_kind, r.failures)
                for r in self.signature.operator_rules
            ),
        )
        left = self.quantity("Angle", 1.0)
        right = self.quantity("Time", 2.0)
        with self.assertRaises(PrimitiveContractError):
            apply_binary(Divide(None, None), left, right, signature)

    def test_function_rejects_wrong_runtime_argument_type(self):
        rule = self.signature.function_rules[0]
        wrong = self.quantity("Time", 1.0)
        with self.assertRaises(PrimitiveContractError):
            apply_function(rule.name, wrong, self.signature)

    def test_function_rejects_wrong_runtime_output_type(self):
        rule = self.signature.function_rules[0]
        argument = self.quantity(rule.input_kind, 0.5)
        wrong_output = self.quantity("Angle", 0.25)
        with self.assertRaises(PrimitiveContractError):
            apply_function(rule.name, argument, self.signature,
                           {rule.name: lambda _value: wrong_output})

    def test_custom_function_host_exception_is_not_misreported_as_declared_failure(self):
        rule = self.signature.function_rules[0]
        argument = self.quantity(rule.input_kind, 0.5)
        def broken(_value):
            raise RuntimeError("implementation defect")
        with self.assertRaises(RuntimeError):
            apply_function(rule.name, argument, self.signature, {rule.name: broken})

    def test_every_operator_rule_has_a_typed_finite_success_case(self):
        expressions = {
            "add": Add,
            "sub": Subtract,
            "mul": Multiply,
            "div": Divide,
        }
        for rule in self.signature.operator_rules:
            with self.subTest(rule=rule):
                left = self.quantity(rule.left_kind, 6.0)
                right = self.quantity(rule.right_kind, 2.0)
                outcome = apply_binary(
                    expressions[rule.operator](None, None),
                    left, right, self.signature)
                self.assertTrue(outcome.is_success)
                expected_kind = (rule.left_kind if rule.operator in {"add", "sub"}
                                 else rule.result_kind)
                self.assertEqual(outcome.value.kind, expected_kind)
                self.assertEqual(outcome.value.dimension,
                                 self.signature.kinds[expected_kind].dimension)
                self.assertTrue(math.isfinite(outcome.value.si_value))

if __name__ == "__main__":
    unittest.main()
