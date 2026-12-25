"""Static typing for expressions over declared dimensional quantity kinds."""
from __future__ import annotations
from dataclasses import dataclass
import math
from typing import TypeAlias

Dimension: TypeAlias = tuple[int, int, int]

class StaticTypeError(TypeError):
    """An expression violates its declared static quantity types."""

@dataclass(frozen=True)
class QuantityKind:
    name: str
    dimension: Dimension

@dataclass(frozen=True)
class QuantityType:
    dimension: Dimension
    kind: str

@dataclass(frozen=True)
class FailureKind:
    name: str
    description: str = ""

@dataclass(frozen=True)
class OperatorRule:
    operator: str
    left_kind: str
    right_kind: str
    result_kind: str
    failures: tuple[str, ...] = ()

@dataclass(frozen=True)
class FunctionRule:
    name: str
    input_kind: str
    output_kind: str
    failures: tuple[str, ...] = ()

@dataclass(frozen=True)
class QuantitySignature:
    kinds: dict[str, QuantityKind]
    operator_rules: tuple[OperatorRule, ...] = ()
    function_rules: tuple[FunctionRule, ...] = ()
    failure_kinds: dict[str, FailureKind] | None = None

    def validate(self) -> None:
        failures = self.failure_kinds or {}
        for key, declaration in failures.items():
            if key != declaration.name:
                raise StaticTypeError(f"Failure registry key {key!r} does not match declaration.")
        for key, declaration in self.kinds.items():
            if key != declaration.name:
                raise StaticTypeError(f"Kind registry key {key!r} does not match declaration.")
        for rule in self.operator_rules:
            if rule.operator not in {"mul", "div", "add", "sub"}:
                raise StaticTypeError(f"Unsupported operator rule: {rule.operator}")
            for kind in (rule.left_kind, rule.right_kind, rule.result_kind):
                if kind not in self.kinds:
                    raise StaticTypeError(f"Operator rule references undeclared kind {kind!r}.")
            for failure in rule.failures:
                if failure not in failures:
                    raise StaticTypeError(f"Operator rule references undeclared failure {failure!r}.")
        for rule in self.function_rules:
            for kind in (rule.input_kind, rule.output_kind):
                if kind not in self.kinds:
                    raise StaticTypeError(f"Function rule references undeclared kind {kind!r}.")
            for failure in rule.failures:
                if failure not in failures:
                    raise StaticTypeError(f"Function rule references undeclared failure {failure!r}.")

class Expr:
    """Base class for the finite executable expression language."""

@dataclass(frozen=True)
class ResultType:
    value_type: QuantityType
    errors: tuple[str, ...]

@dataclass(frozen=True)
class Attempt(Expr):
    expression: Expr


@dataclass(frozen=True)
class MatchResult(Expr):
    """Exhaustively inspect a Result and select a typed recovery branch."""
    result: Expr
    success_name: str
    success_branch: Expr
    failure_branches: tuple[tuple[str, Expr], ...]
    default_failure_branch: Expr | None = None

@dataclass(frozen=True)
class ResultLiteral(Expr):
    result_type: ResultType
    value: float | None = None
    error_code: str | None = None
    message: str | None = None

@dataclass(frozen=True)
class Literal(Expr):
    value: float
    quantity_type: QuantityType

@dataclass(frozen=True)
class Variable(Expr):
    name: str

@dataclass(frozen=True)
class Add(Expr):
    left: Expr
    right: Expr

@dataclass(frozen=True)
class Subtract(Expr):
    left: Expr
    right: Expr

@dataclass(frozen=True)
class Multiply(Expr):
    left: Expr
    right: Expr

@dataclass(frozen=True)
class Divide(Expr):
    left: Expr
    right: Expr

@dataclass(frozen=True)
class Apply(Expr):
    function: str
    argument: Expr

def _combine_dimensions(left: Dimension, right: Dimension, operator: str) -> Dimension:
    if operator == "mul":
        return tuple(a + b for a, b in zip(left, right))  # type: ignore[return-value]
    return tuple(a - b for a, b in zip(left, right))  # type: ignore[return-value]

def _kind(signature: QuantitySignature, name: str) -> QuantityKind:
    try:
        return signature.kinds[name]
    except KeyError as exc:
        raise StaticTypeError(f"Undeclared quantity kind {name!r}.") from exc

def _possible_errors(expression: Expr, context: dict[str, QuantityType],
                    signature: QuantitySignature) -> set[str]:
    errors: set[str] = set()
    if isinstance(expression, (Add, Subtract, Multiply, Divide)):
        left = infer_type(expression.left, context, signature)
        right = infer_type(expression.right, context, signature)
        op = ("add" if isinstance(expression, Add) else
              "sub" if isinstance(expression, Subtract) else
              "mul" if isinstance(expression, Multiply) else "div")
        errors.update(f for rule in signature.operator_rules
                      if rule.operator == op and rule.left_kind == left.kind
                      and rule.right_kind == right.kind for f in rule.failures)
        errors.update(_possible_errors(expression.left, context, signature))
        errors.update(_possible_errors(expression.right, context, signature))
    elif isinstance(expression, Apply):
        argument = infer_type(expression.argument, context, signature)
        errors.update(f for rule in signature.function_rules
                      if rule.name == expression.function
                      and rule.input_kind == argument.kind for f in rule.failures)
        errors.update(_possible_errors(expression.argument, context, signature))
    elif isinstance(expression, Attempt):
        # Attempt converts every admitted inner failure into a Result value.
        pass
    elif isinstance(expression, MatchResult):
        # The scrutinee must first produce a Result value, but evaluating that
        # expression can itself fail. Such failures escape before any branch
        # is selected, so include them as well as the selected-branch effects.
        errors.update(_possible_errors(expression.result, context, signature))
        branches = [expression.success_branch]
        branches.extend(branch for _, branch in expression.failure_branches)
        if expression.default_failure_branch is not None:
            branches.append(expression.default_failure_branch)
        for branch in branches:
            errors.update(_possible_errors(branch, context, signature))
    return errors

def possible_errors(expression: Expr, context: dict[str, QuantityType],
                    signature: QuantitySignature) -> frozenset[str]:
    """Return the signature-derived set of failures an expression may raise."""
    return frozenset(_possible_errors(expression, context, signature))


def infer_type(expression: Expr, context: dict[str, QuantityType],
               signature: QuantitySignature) -> QuantityType:
    """Infer a quantity or Result type without evaluating numerical values."""
    signature.validate()
    if isinstance(expression, MatchResult):
        result_type = infer_type(expression.result, context, signature)
        if not isinstance(result_type, ResultType):
            raise StaticTypeError("MatchResult requires a Result-valued expression.")
        if not expression.success_name:
            raise StaticTypeError("MatchResult success binding must have a non-empty name.")
        success_context = dict(context)
        success_context[expression.success_name] = result_type.value_type
        branch_types = [infer_type(expression.success_branch, success_context, signature)]
        seen: set[str] = set()
        for code, branch in expression.failure_branches:
            if code in seen:
                raise StaticTypeError(f"Duplicate failure handler for {code!r}.")
            if code not in result_type.errors:
                raise StaticTypeError(f"Handler provided for undeclared failure {code!r}.")
            seen.add(code)
            branch_types.append(infer_type(branch, context, signature))
        missing = set(result_type.errors) - seen
        if missing and expression.default_failure_branch is None:
            raise StaticTypeError(f"Missing failure handlers: {sorted(missing)}.")
        if expression.default_failure_branch is not None:
            branch_types.append(infer_type(expression.default_failure_branch, context, signature))
        if any(branch_type != branch_types[0] for branch_type in branch_types[1:]):
            raise StaticTypeError("All MatchResult branches must have the same type.")
        return branch_types[0]
    if isinstance(expression, ResultLiteral):
        if (expression.error_code is None) == (expression.value is None):
            raise StaticTypeError("ResultLiteral must contain exactly one of value or error_code.")
        if expression.error_code is not None and expression.error_code not in expression.result_type.errors:
            raise StaticTypeError("Failure is not declared by this Result type.")
        if expression.value is not None and not math.isfinite(expression.value):
            raise StaticTypeError("Successful Result values must be finite.")
        declared = _kind(signature, expression.result_type.value_type.kind)
        if declared.dimension != expression.result_type.value_type.dimension:
            raise StaticTypeError("Result value type has an invalid kind dimension.")
        return expression.result_type
    if isinstance(expression, Attempt):
        inner = infer_type(expression.expression, context, signature)
        if not isinstance(inner, QuantityType):
            raise StaticTypeError("Nested Result expressions are not yet supported.")
        return ResultType(inner, tuple(sorted(_possible_errors(expression.expression, context, signature))))
    if isinstance(expression, Literal):
        if not isinstance(expression.value, (int, float)) or not math.isfinite(expression.value):
            raise StaticTypeError("Literal values must be finite real numbers.")
        declared = _kind(signature, expression.quantity_type.kind)
        if expression.quantity_type.dimension != declared.dimension:
            raise StaticTypeError("Literal dimension does not match its declared kind.")
        return expression.quantity_type
    if isinstance(expression, Variable):
        if expression.name not in context:
            raise StaticTypeError(f"Unbound variable {expression.name!r}.")
        result = context[expression.name]
        declared = _kind(signature, result.kind)
        if result.dimension != declared.dimension:
            raise StaticTypeError(
                f"{expression.name!r} has dimension {result.dimension}, "
                f"but {result.kind!r} declares {declared.dimension}."
            )
        return result
    if isinstance(expression, (Add, Subtract)):
        left = infer_type(expression.left, context, signature)
        right = infer_type(expression.right, context, signature)
        if left != right:
            raise StaticTypeError(
                f"{type(expression).__name__} requires identical quantity types; "
                f"received {left} and {right}."
            )
        operator = "add" if isinstance(expression, Add) else "sub"
        matches = [
            rule for rule in signature.operator_rules
            if rule.operator == operator
            and rule.left_kind == left.kind
            and rule.right_kind == right.kind
        ]
        if len(matches) != 1:
            raise StaticTypeError(
                f"No unique declared {operator} rule for ({left.kind}, {right.kind})."
            )
        if matches[0].result_kind != left.kind:
            raise StaticTypeError(
                f"{operator} rule must preserve the common operand kind {left.kind!r}."
            )
        return left
    if isinstance(expression, (Multiply, Divide)):
        left = infer_type(expression.left, context, signature)
        right = infer_type(expression.right, context, signature)
        op = "mul" if isinstance(expression, Multiply) else "div"
        matches = [r for r in signature.operator_rules
                   if r.operator == op and r.left_kind == left.kind
                   and r.right_kind == right.kind]
        if len(matches) != 1:
            raise StaticTypeError(f"No unique declared {op} rule for ({left.kind}, {right.kind}).")
        result_kind = matches[0].result_kind
        result_decl = _kind(signature, result_kind)
        result_dim = _combine_dimensions(left.dimension, right.dimension, op)
        if result_decl.dimension != result_dim:
            raise StaticTypeError(
                f"Rule result {result_kind!r} declares {result_decl.dimension}; "
                f"operation derives {result_dim}."
            )
        return QuantityType(result_dim, result_kind)
    if isinstance(expression, Apply):
        argument = infer_type(expression.argument, context, signature)
        matches = [r for r in signature.function_rules
                   if r.name == expression.function and r.input_kind == argument.kind]
        if len(matches) != 1:
            raise StaticTypeError(
                f"No unique declared function rule for {expression.function!r} "
                f"with input kind {argument.kind!r}."
            )
        result_kind = matches[0].output_kind
        result_decl = _kind(signature, result_kind)
        return QuantityType(result_decl.dimension, result_kind)
    raise StaticTypeError(f"Unsupported expression node: {type(expression).__name__}")

def pendulum_signature() -> QuantitySignature:
    kinds = {
        "Mass": QuantityKind("Mass", (1, 0, 0)),
        "Length": QuantityKind("Length", (0, 1, 0)),
        "Time": QuantityKind("Time", (0, 0, 1)),
        "Angle": QuantityKind("Angle", (0, 0, 0)),
        "Ratio": QuantityKind("Ratio", (0, 0, 0)),
        "LinearAcceleration": QuantityKind("LinearAcceleration", (0, 1, -2)),
        "AngularAcceleration": QuantityKind("AngularAcceleration", (0, 0, -2)),
        "AngularVelocity": QuantityKind("AngularVelocity", (0, 0, -1)),
        "Force": QuantityKind("Force", (1, 1, -2)),
        "Energy": QuantityKind("Energy", (1, 2, -2)),
        "Torque": QuantityKind("Torque", (1, 2, -2)),
    }
    operators = (
        OperatorRule("div", "Angle", "Time", "AngularVelocity"),
        OperatorRule("div", "AngularVelocity", "Time", "AngularAcceleration"),
        OperatorRule("div", "LinearAcceleration", "Length", "AngularAcceleration"),
        OperatorRule("mul", "Mass", "LinearAcceleration", "Force"),
        OperatorRule("mul", "Force", "Length", "Energy"),
    )
    # Finite machine arithmetic can overflow for every arithmetic operator.
    operators = tuple(
        OperatorRule(r.operator, r.left_kind, r.right_kind, r.result_kind,
                     ("NonFiniteResult",))
        if r.operator == "mul" else r
        for r in operators
    )
    for kind_name in kinds:
        operators += (
            OperatorRule("add", kind_name, kind_name, kind_name, ("NonFiniteResult",)),
            OperatorRule("sub", kind_name, kind_name, kind_name, ("NonFiniteResult",)),
        )
    functions = (FunctionRule("sin", "Angle", "Ratio", ("NonFiniteResult",)),
                 FunctionRule("cos", "Angle", "Ratio", ("NonFiniteResult",)))
    failure_kinds = {
        "DivisionByZero": FailureKind("DivisionByZero", "A divisor is zero."),
        "NonFiniteResult": FailureKind("NonFiniteResult", "A finite numeric representation was exceeded."),
    }
    operators = tuple(OperatorRule(
        r.operator, r.left_kind, r.right_kind, r.result_kind,
        (("DivisionByZero", "NonFiniteResult") if r.operator == "div" else r.failures)
    ) for r in operators)
    signature = QuantitySignature(kinds, operators, functions, failure_kinds)
    signature.validate()
    return signature
