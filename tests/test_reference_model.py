import unittest
from relatica_reference import (
    Node, Edge, GraphConfig, Port, Identification, InterfaceVersion,
    CrossEdge, Truth, Status, OutDegreeAtMost, compose
)


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.a = GraphConfig("A", (Node("a"), Node("h")), (Edge("a", "h"),))
        self.b = GraphConfig("B", (Node("h"), Node("c")), (Edge("h", "c"),))

    def interface(self, **kwargs):
        return InterfaceVersion("join", "1.0.0", (
            Port("A", "h"), Port("B", "h")
        ), **kwargs)

    def test_disjoint_composition(self):
        result = compose(self.a, self.b, InterfaceVersion("disjoint", "1.0.0", ()))
        self.assertEqual(result.status, Status.VALID)
        self.assertEqual(len(result.configuration.nodes), 4)

    def test_explicit_shared_identity(self):
        result = compose(self.a, self.b, self.interface(
            identifications=(Identification("h", "h"),)))
        self.assertEqual(result.status, Status.VALID)
        self.assertEqual(len(result.configuration.nodes), 3)
        self.assertEqual(len(result.configuration.edges), 2)

    def test_constraint_violation_is_preserved(self):
        b = GraphConfig("B", (Node("h"), Node("c"), Node("d")),
                        (Edge("h", "c"), Edge("h", "d")),
                        (OutDegreeAtMost(1),))
        a = GraphConfig("A", self.a.nodes, self.a.edges, (OutDegreeAtMost(1),))
        result = compose(a, b, self.interface(
            identifications=(Identification("h", "h"),)))
        self.assertEqual(result.status, Status.INADMISSIBLE)
        self.assertIsNotNone(result.configuration)
        self.assertEqual(len(result.configuration.edges), 3)

    def test_type_mismatch_is_invalid(self):
        b = GraphConfig("B", (Node("h", "Temperature"),))
        result = compose(self.a, b, self.interface())
        self.assertEqual(result.status, Status.INVALID)

    def test_false_guard_blocks(self):
        result = compose(self.a, self.b, self.interface(guard=Truth.FALSE))
        self.assertEqual(result.status, Status.BLOCKED)

    def test_unknown_guard_is_not_true(self):
        result = compose(self.a, self.b, self.interface(guard=Truth.UNKNOWN))
        self.assertEqual(result.status, Status.UNDETERMINED)


if __name__ == "__main__":
    unittest.main()
