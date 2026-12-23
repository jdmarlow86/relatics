import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import unittest
from relatica_reference import (
    Node, Edge, GraphConfig, Identification, InterfaceVersion, Status, compose
)


def identify(name, left_id, right_id):
    return InterfaceVersion(
        name, "1.0.0", (),
        identifications=(Identification(left_id, right_id),)
    )


class IdentityCoherenceTests(unittest.TestCase):
    def setUp(self):
        # A and B agree on the type of the shared boundary node.
        self.a = GraphConfig("A", (Node("a", "Node"), Node("x", "Node")),
                             (Edge("a", "x"),))
        self.b = GraphConfig("B", (Node("b", "Node"), Node("y", "Node")),
                             (Edge("b", "y"),))
        # C attempts to identify a Temperature node with B.y, which is Node.
        self.c = GraphConfig("C", (Node("c", "Temperature"), Node("z", "Node")),
                             (Edge("c", "z"),))

    def test_conflict_rejected_left_associated(self):
        ab = compose(self.a, self.b, identify("AB", "x", "b"))
        self.assertEqual(ab.status, Status.VALID)

        result = compose(ab.configuration, self.c,
                         identify("(AB)C", "B::y", "c"))
        self.assertEqual(result.status, Status.INVALID)
        self.assertTrue(any(d.code == "identity_type_mismatch"
                            for d in result.diagnostics))

    def test_conflict_rejected_right_associated(self):
        bc = compose(self.b, self.c, identify("BC", "y", "c"))
        self.assertEqual(bc.status, Status.INVALID)
        self.assertTrue(any(d.code == "identity_type_mismatch"
                            for d in bc.diagnostics))

    def test_conflict_is_rejected_under_both_parenthesizations(self):
        ab = compose(self.a, self.b, identify("AB", "x", "b"))
        left = compose(ab.configuration, self.c,
                       identify("(AB)C", "B::y", "c"))
        bc = compose(self.b, self.c, identify("BC", "y", "c"))
        right = compose(self.a, bc.configuration,
                        identify("A(BC)", "x", "A::b"))

        self.assertEqual(left.status, Status.INVALID)
        self.assertEqual(right.status, Status.INVALID)
        self.assertIsNone(left.configuration)
        self.assertIsNone(right.configuration)


if __name__ == "__main__":
    unittest.main()
