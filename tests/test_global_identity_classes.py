import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import unittest
from relatica_reference import (
    IdentityMember, IdentityEquation, DistinctnessConstraint,
    GlobalIdentityPlan, validate_global_identity_plan
)


class GlobalIdentityClassTests(unittest.TestCase):
    def setUp(self):
        self.members = (
            IdentityMember("A::x", "Node"),
            IdentityMember("B::y", "Node"),
            IdentityMember("C::z", "Node"),
        )
        self.separation = (DistinctnessConstraint("A::x", "C::z"),)

    def test_each_pairwise_identification_is_individually_acceptable(self):
        ab = GlobalIdentityPlan(
            self.members,
            (IdentityEquation("A::x", "B::y"),),
            self.separation,
        )
        bc = GlobalIdentityPlan(
            self.members,
            (IdentityEquation("B::y", "C::z"),),
            self.separation,
        )
        self.assertEqual(validate_global_identity_plan(ab), ())
        self.assertEqual(validate_global_identity_plan(bc), ())

    def test_transitive_identity_class_violates_global_separation(self):
        plan = GlobalIdentityPlan(
            self.members,
            (
                IdentityEquation("A::x", "B::y"),
                IdentityEquation("B::y", "C::z"),
            ),
            self.separation,
        )
        diagnostics = validate_global_identity_plan(plan)
        self.assertEqual(len(diagnostics), 1)
        self.assertEqual(
            diagnostics[0].code,
            "global_identity_separation_conflict",
        )

    def test_transitive_identity_is_valid_without_separation_conflict(self):
        plan = GlobalIdentityPlan(
            self.members,
            (
                IdentityEquation("A::x", "B::y"),
                IdentityEquation("B::y", "C::z"),
            ),
        )
        self.assertEqual(validate_global_identity_plan(plan), ())


if __name__ == "__main__":
    unittest.main()
