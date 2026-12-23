import sys
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import unittest
from relatica_reference import (
    IdentityMember, IdentityEquation, DistinctnessConstraint,
    GlobalIdentityPlan, validate_global_identity_plan
)


class ConvergingGlobalIdentityTests(unittest.TestCase):
    def setUp(self):
        self.members = (
            IdentityMember("A::x", "Node"),
            IdentityMember("B::hub", "Node"),
            IdentityMember("C::z", "Node"),
            IdentityMember("D::w", "Node"),
        )
        # Three independently declared identity paths converge on B::hub.
        self.equations = (
            IdentityEquation("A::x", "B::hub", "Interface_AB@1"),
            IdentityEquation("C::z", "B::hub", "Interface_CB@1"),
            IdentityEquation("D::w", "B::hub", "Interface_DB@1"),
        )
        # Separation obligations originate from different interfaces.
        self.distinctness = (
            DistinctnessConstraint("A::x", "C::z", "Interface_AC@1"),
            DistinctnessConstraint("C::z", "D::w", "Interface_CD@1"),
        )

    def test_each_converging_identity_path_is_pairwise_valid(self):
        for equation in self.equations:
            with self.subTest(interface=equation.declared_by):
                plan = GlobalIdentityPlan(
                    self.members, (equation,), self.distinctness
                )
                self.assertEqual(validate_global_identity_plan(plan), ())

    def test_converging_paths_detect_all_cross_interface_conflicts(self):
        plan = GlobalIdentityPlan(
            self.members, self.equations, self.distinctness
        )
        diagnostics = validate_global_identity_plan(plan)
        self.assertEqual(
            [item.code for item in diagnostics],
            [
                "global_identity_separation_conflict",
                "global_identity_separation_conflict",
            ],
        )
        self.assertIn("Interface_AC@1", diagnostics[0].message)
        self.assertIn("Interface_CD@1", diagnostics[1].message)

    def test_conflict_detection_is_independent_of_equation_order(self):
        expected = None
        for ordering in permutations(self.equations):
            plan = GlobalIdentityPlan(
                self.members, ordering, self.distinctness
            )
            actual = tuple(
                (item.code, item.message)
                for item in validate_global_identity_plan(plan)
            )
            if expected is None:
                expected = actual
            self.assertEqual(actual, expected)

    def test_converging_paths_are_valid_when_no_separation_is_declared(self):
        plan = GlobalIdentityPlan(self.members, self.equations)
        self.assertEqual(validate_global_identity_plan(plan), ())


if __name__ == "__main__":
    unittest.main()
