"""Small executable reference model for Relatica configuration composition.

This is a finite graph prototype, not a complete Relatica interpreter.
"""
from dataclasses import dataclass
from enum import Enum
from typing import Optional


class Status(str, Enum):
    INVALID = "invalid"
    INCOMPATIBLE = "incompatible"
    BLOCKED = "blocked"
    UNDETERMINED = "undetermined"
    INADMISSIBLE = "well_formed_but_inadmissible"
    VALID = "valid_and_admissible"


class Truth(str, Enum):
    TRUE = "true"
    FALSE = "false"
    UNKNOWN = "unknown"


@dataclass(frozen=True)
class Node:
    id: str
    type_name: str = "Node"


@dataclass(frozen=True)
class Edge:
    source: str
    target: str
    introduced_by: str = "internal"


@dataclass(frozen=True)
class OutDegreeAtMost:
    limit: int
    name: str = "out_degree_limit"

    def violations(self, nodes: tuple[Node, ...], edges: tuple[Edge, ...]) -> tuple[str, ...]:
        degree = {node.id: 0 for node in nodes}
        for edge in edges:
            degree[edge.source] = degree.get(edge.source, 0) + 1
        return tuple(sorted(node_id for node_id, count in degree.items() if count > self.limit))


@dataclass(frozen=True)
class GraphConfig:
    name: str
    nodes: tuple[Node, ...]
    edges: tuple[Edge, ...] = ()
    constraints: tuple[OutDegreeAtMost, ...] = ()


@dataclass(frozen=True)
class Port:
    side: str
    local_id: str
    type_name: str = "Node"
    mode: str = "read"


@dataclass(frozen=True)
class Identification:
    left: str
    right: str


@dataclass(frozen=True)
class CrossEdge:
    source: str
    target: str


@dataclass(frozen=True)
class InterfaceVersion:
    interface_id: str
    version: str
    ports: tuple[Port, ...]
    identifications: tuple[Identification, ...] = ()
    cross_edges: tuple[CrossEdge, ...] = ()
    guard: Truth = Truth.TRUE

    @property
    def exact_id(self) -> str:
        return f"{self.interface_id}@{self.version}"


@dataclass(frozen=True)
class Diagnostic:
    code: str
    message: str


@dataclass(frozen=True)
class CompositionResult:
    status: Status
    configuration: Optional[GraphConfig]
    interface_version: str
    diagnostics: tuple[Diagnostic, ...] = ()


@dataclass(frozen=True)
class IdentityMember:
    """A globally addressable entity participating in a composition plan."""
    ref: str
    type_name: str = "Node"


@dataclass(frozen=True)
class IdentityEquation:
    """An intended identity, with its declaring interface recorded."""
    left: str
    right: str
    declared_by: str = "unspecified"


@dataclass(frozen=True)
class DistinctnessConstraint:
    """A separation requirement, with its declaring interface recorded."""
    left: str
    right: str
    declared_by: str = "unspecified"


@dataclass(frozen=True)
class GlobalIdentityPlan:
    """The complete identity declarations for a multi-configuration composition."""
    members: tuple[IdentityMember, ...]
    identifications: tuple[IdentityEquation, ...] = ()
    distinctness: tuple[DistinctnessConstraint, ...] = ()


def validate_global_identity_plan(plan: GlobalIdentityPlan) -> tuple[Diagnostic, ...]:
    """Validate identity closure against global distinctness requirements.

    Pairwise equations are checked for exact type agreement, then closed
    transitively. A distinctness constraint is violated when its endpoints
    land in the same equivalence class.
    """
    members = {member.ref: member for member in plan.members}
    diagnostics = []
    if len(members) != len(plan.members):
        diagnostics.append(Diagnostic(
            "duplicate_identity_member",
            "Global identity member references must be unique."
        ))

    parent = {ref: ref for ref in members}

    def find(ref):
        while parent[ref] != ref:
            parent[ref] = parent[parent[ref]]
            ref = parent[ref]
        return ref

    for equation in plan.identifications:
        left = members.get(equation.left)
        right = members.get(equation.right)
        if left is None or right is None:
            diagnostics.append(Diagnostic(
                "unresolved_global_identity",
                f"Cannot identify {equation.left} with {equation.right}: reference not found."
            ))
            continue
        if left.type_name != right.type_name:
            diagnostics.append(Diagnostic(
                "identity_type_mismatch",
                f"Cannot identify {left.type_name} with {right.type_name}."
            ))
            continue
        root_left, root_right = find(equation.left), find(equation.right)
        parent[root_right] = root_left

    for requirement in plan.distinctness:
        if requirement.left not in members or requirement.right not in members:
            diagnostics.append(Diagnostic(
                "unresolved_global_distinctness",
                f"Cannot enforce distinctness between {requirement.left} and {requirement.right}: reference not found."
            ))
            continue
        if find(requirement.left) == find(requirement.right):
            diagnostics.append(Diagnostic(
                "global_identity_separation_conflict",
                f"{requirement.left} and {requirement.right} are required to be distinct by {requirement.declared_by} but belong to the same identity class."
            ))

    return tuple(diagnostics)


def _node_map(config: GraphConfig) -> dict[str, Node]:
    return {node.id: node for node in config.nodes}


def validate_interface(a: GraphConfig, b: GraphConfig, interface: InterfaceVersion) -> tuple[Diagnostic, ...]:
    diagnostics = []
    maps = {"A": _node_map(a), "B": _node_map(b)}
    if len(maps["A"]) != len(a.nodes) or len(maps["B"]) != len(b.nodes):
        diagnostics.append(Diagnostic("duplicate_node_id", "Node identifiers must be unique within each configuration."))
    for port in interface.ports:
        if port.side not in maps or port.local_id not in maps[port.side]:
            diagnostics.append(Diagnostic("unresolved_port", f"Unresolved port: {port.side}.{port.local_id}."))
            continue
        actual = maps[port.side][port.local_id].type_name
        if actual != port.type_name:
            diagnostics.append(Diagnostic("port_type_mismatch", f"{port.side}.{port.local_id} declares {port.type_name}, actual type is {actual}."))
        if port.mode not in {"read", "write", "invoke"}:
            diagnostics.append(Diagnostic("invalid_port_mode", f"Unsupported port mode: {port.mode}."))
    for pair in interface.identifications:
        left = maps["A"].get(pair.left)
        right = maps["B"].get(pair.right)
        if left is None or right is None:
            diagnostics.append(Diagnostic("unresolved_identification", f"Cannot identify A.{pair.left} with B.{pair.right}: reference not found."))
        elif left.type_name != right.type_name:
            diagnostics.append(Diagnostic("identity_type_mismatch", f"Cannot identify {left.type_name} with {right.type_name}."))
    for cross in interface.cross_edges:
        if cross.source not in maps["A"] and cross.source not in maps["B"]:
            diagnostics.append(Diagnostic("unresolved_cross_edge", f"Unknown cross-edge source: {cross.source}."))
        if cross.target not in maps["A"] and cross.target not in maps["B"]:
            diagnostics.append(Diagnostic("unresolved_cross_edge", f"Unknown cross-edge target: {cross.target}."))
    return tuple(diagnostics)


def compose(a: GraphConfig, b: GraphConfig, interface: InterfaceVersion) -> CompositionResult:
    """Compose two finite graphs through one exact immutable interface version."""
    errors = validate_interface(a, b, interface)
    if errors:
        return CompositionResult(Status.INVALID, None, interface.exact_id, errors)
    if interface.guard is Truth.FALSE:
        return CompositionResult(Status.BLOCKED, None, interface.exact_id,
                                 (Diagnostic("guard_false", "The interface guard is false; composition is blocked."),))
    if interface.guard is Truth.UNKNOWN:
        return CompositionResult(Status.UNDETERMINED, None, interface.exact_id,
                                 (Diagnostic("guard_unknown", "The interface guard is unknown; no implicit permission is granted."),))

    # Tag all identifiers, then apply only explicitly declared identifications.
    rename = {("A", n.id): f"A::{n.id}" for n in a.nodes}
    rename.update({("B", n.id): f"B::{n.id}" for n in b.nodes})
    parent = {qualified: qualified for qualified in rename.values()}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for pair in interface.identifications:
        x, y = find(rename[("A", pair.left)]), find(rename[("B", pair.right)])
        parent[y] = x

    nodes_by_root = {}
    for side, config in (("A", a), ("B", b)):
        for node in config.nodes:
            root = find(rename[(side, node.id)])
            nodes_by_root.setdefault(root, Node(root, node.type_name))

    def root(side, local_id):
        return find(rename[(side, local_id)])

    edges = []
    for side, config in (("A", a), ("B", b)):
        for edge in config.edges:
            edges.append(Edge(root(side, edge.source), root(side, edge.target), f"{side}:{config.name}"))
    for cross in interface.cross_edges:
        source = root("A", cross.source) if ("A", cross.source) in rename else root("B", cross.source)
        target = root("A", cross.target) if ("A", cross.target) in rename else root("B", cross.target)
        edges.append(Edge(source, target, interface.exact_id))

    # Duplicate edges are retained: this prototype treats edges as occurrences.
    result = GraphConfig(
        name=f"{a.name}+{b.name}",
        nodes=tuple(nodes_by_root.values()),
        edges=tuple(edges),
        constraints=a.constraints + b.constraints,
    )
    violations = []
    for constraint in result.constraints:
        for node_id in constraint.violations(result.nodes, result.edges):
            violations.append(Diagnostic("constraint_violation",
                f"{constraint.name}: {node_id} exceeds out-degree limit {constraint.limit}."))
    if violations:
        return CompositionResult(Status.INADMISSIBLE, result, interface.exact_id, tuple(violations))
    return CompositionResult(Status.VALID, result, interface.exact_id)
