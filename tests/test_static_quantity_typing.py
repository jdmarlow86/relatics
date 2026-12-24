import unittest
from src.relatica_static_types import (
    Add, Apply, Divide, FunctionRule, Multiply, QuantityKind, QuantitySignature,
    QuantityType, StaticTypeError, Variable, infer_type, pendulum_signature,
)

class StaticQuantityTypingTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "ratio": QuantityType((0, 0, 0), "Ratio"),
            "omega": QuantityType((0, 0, -1), "AngularVelocity"),
            "time": QuantityType((0, 0, 1), "Time"),
            "gravity": QuantityType((0, 1, -2), "LinearAcceleration"),
            "length": QuantityType((0, 1, 0), "Length"),
            "mass": QuantityType((1, 0, 0), "Mass"),
            "energy": QuantityType((1, 2, -2), "Energy"),
            "torque": QuantityType((1, 2, -2), "Torque"),
        }

    def test_sine_of_angle_returns_ratio(self):
        self.assertEqual(infer_type(Apply("sin", Variable("theta")), self.context, self.signature),
                         QuantityType((0, 0, 0), "Ratio"))

    def test_cosine_of_angle_returns_ratio(self):
        self.assertEqual(infer_type(Apply("cos", Variable("theta")), self.context, self.signature).kind,
                         "Ratio")

    def test_sine_of_ratio_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Apply("sin", Variable("ratio")), self.context, self.signature)

    def test_angle_plus_ratio_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Add(Variable("theta"), Variable("ratio")), self.context, self.signature)

    def test_energy_plus_torque_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Add(Variable("energy"), Variable("torque")), self.context, self.signature)

    def test_angle_over_time_is_angular_velocity(self):
        expr = Divide(Variable("theta"), Variable("time"))
        self.assertEqual(infer_type(expr, self.context, self.signature),
                         QuantityType((0, 0, -1), "AngularVelocity"))

    def test_gravity_over_length_is_angular_acceleration(self):
        expr = Divide(Variable("gravity"), Variable("length"))
        self.assertEqual(infer_type(expr, self.context, self.signature),
                         QuantityType((0, 0, -2), "AngularAcceleration"))

    def test_mass_times_gravity_times_length_is_energy(self):
        expr = Multiply(Multiply(Variable("mass"), Variable("gravity")), Variable("length"))
        self.assertEqual(infer_type(expr, self.context, self.signature),
                         QuantityType((1, 2, -2), "Energy"))

    def test_energy_and_torque_share_dimension_not_type(self):
        e = infer_type(Variable("energy"), self.context, self.signature)
        tau = infer_type(Variable("torque"), self.context, self.signature)
        self.assertEqual(e.dimension, tau.dimension)
        self.assertNotEqual(e.kind, tau.kind)

    def test_unbound_variable_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Variable("missing"), self.context, self.signature)

    def test_wrong_context_dimension_is_rejected(self):
        context = dict(self.context)
        context["theta"] = QuantityType((1, 0, 0), "Angle")
        with self.assertRaises(StaticTypeError):
            infer_type(Variable("theta"), context, self.signature)

    def test_missing_operator_rule_is_rejected(self):
        with self.assertRaises(StaticTypeError):
            infer_type(Multiply(Variable("energy"), Variable("time")), self.context, self.signature)

    def test_custom_kinds_are_signature_extensible(self):
        signature = QuantitySignature(
            kinds={"InterestRate": QuantityKind("InterestRate", (0, 0, 0)),
                   "Probability": QuantityKind("Probability", (0, 0, 0))},
            function_rules=(FunctionRule("annualize", "InterestRate", "InterestRate"),),
        )
        context = {"rate": QuantityType((0, 0, 0), "InterestRate")}
        result = infer_type(Apply("annualize", Variable("rate")), context, signature)
        self.assertEqual(result.kind, "InterestRate")
        with self.assertRaises(StaticTypeError):
            infer_type(Apply("annualize", Variable("rate")),
                       {"rate": QuantityType((0, 0, 0), "Probability")}, signature)

if __name__ == "__main__":
    unittest.main()
