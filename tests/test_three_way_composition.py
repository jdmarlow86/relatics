import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

import unittest
from relatica_reference import (
    Node, Edge, GraphConfig, Identification, InterfaceVersion, Status, compose
)


def interface(name, left_id, right_id):
    return InterfaceVersion(
        name, "1.0.0", (),
        identifications=(Identification(left_id, right_id),)
    )


def chain_signature(config):
    """Degree signature sufficient for the directed-path example used here."""
    indegree = {node.id: 0 for node in config.nodes}
    outdegree = {node.id: 0 for node in config.nodes}
    for edge in config.edges:
        outdegree[edge.source] += 1
        indegree[edge.target] += 1
    return (
        len(config.nodes),
        len(config.edges),
        tuple(sorted(
            (node.type_name, indegree[node.id], outdegree[node.id])
            for node in config.nodes
        )),
    )


class ThreeWayCompositionTests(unittest.TestCase):
    def setUp(self):
        self.a = GraphConfig("A", (Node("a"), Node("x")), (Edge("a", "x"),))
        self.b = GraphConfig("B", (Node("b"), Node("y")), (Edge("b", "y"),))
        self.c = GraphConfig("C", (Node("c"), Node("z")), (Edge("c", "z"),))

    def test_transitive_identity_left_associated(self):
        ab = compose(self.a, self.b, interface("AB", "x", "b"))
        self.assertEqual(ab.status, Status.VALID)
        abc = compose(ab.configuration, self.c, interface("(AB)C", "B::y", "c"))
        self.assertEqual(abc.status, Status.VALID)
        self.assertEqual(len(abc.configuration.nodes), 4)
        self.assertEqual(len(abc.configuration.edges), 3)

    def test_transitive_identity_right_associated(self):
        bc = compose(self.b, self.c, interface("BC", "y", "c"))
        self.assertEqual(bc.status, Status.VALID)
        abc = compose(self.a, bc.configuration, interface("A(BC)", "x", "A::b"))
        self.assertEqual(abc.status, Status.VALID)
        self.assertEqual(len(abc.configuration.nodes), 4)
        self.assertEqual(len(abc.configuration.edges), 3)

    def test_two_parenthesizations_are_isomorphic_for_chain_case(self):
        ab = compose(self.a, self.b, interface("AB", "x", "b"))
        left = compose(ab.configuration, self.c, interface("(AB)C", "B::y", "c"))
        bc = compose(self.b, self.c, interface("BC", "y", "c"))
        right = compose(self.a, bc.configuration, interface("A(BC)", "x", "A::b"))
        self.assertEqual(left.status, Status.VALID)
        self.assertEqual(right.status, Status.VALID)
        self.assertEqual(chain_signature(left.configuration), chain_signature(right.configuration))


if __name__ == "__main__":
    unittest.main()
