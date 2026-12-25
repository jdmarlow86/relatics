"""Shared primitive outcome contract used by both Relatica evaluators.

Primitive execution is independent of evaluation strategy. It returns either a
Quantity or a declared FailureValue; evaluator-specific control flow decides
how that outcome is represented in its own execution model.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Callable

from src.relatica_units import Quantity, cos_angle, sin_angle
from src.relatica_static_types import (
    Add, Apply, Divide, Expr, Multiply, OperatorRule, QuantitySignature,
    QuantityType, Subtract, FunctionRule,
)


@dataclass(frozen=True)
class FailureValue:
    code: str
    message: str


@dataclass(frozen=True)
class PrimitiveOutcome:
    value: Quantity | None = None
    failure: FailureValue | None = None

    def __post_init__(self) -> None:
        if (self.value is None) == (self.failure is None):
            raise ValueError("PrimitiveOutcome must contain exactly one of value or failure.")

    @property
    def is_success(self) -> bool:
        return self.failure is None

    @classmethod
    def success(cls, value: Quantity) -> "PrimitiveOutcome":
        return cls(value=value)

    @classmethod
    def failed(cls, code: str, message: str) -> "PrimitiveOutcome":
        return cls(failure=FailureValue(code, message))


class PrimitiveContractError(RuntimeError):
    """A primitive implementation violates its declared signature contract."""


RuntimeFunction = Callable[[Quantity], Quantity | PrimitiveOutcome]


def default_functions() -> dict[str, RuntimeFunction]:
    return {"sin": sin_angle, "cos": cos_angle}


def _runtime_type(value: Quantity) -> QuantityType:
    return QuantityType(value.dimension, value.kind)


def _validate_quantity(value: Quantity, kind: str, signature: QuantitySignature,
                         label: str) -> None:
    declaration = signature.kinds.get(kind)
    if declaration is None:
        raise PrimitiveContractError(f"{label} uses undeclared quantity kind {kind!r}.")
    if not math.isfinite(value.si_value):
        raise PrimitiveContractError(f"{label} must be finite at the primitive boundary.")
    if value.kind != kind or value.dimension != declaration.dimension:
        raise PrimitiveContractError(
            f"{label} has type {_runtime_type(value)}, expected "
            f"{QuantityType(declaration.dimension, kind)}."
        )


def _operator_rule(expression: Expr, left: Quantity, right: Quantity,
                   signature: QuantitySignature) -> OperatorRule:
    op = ("add" if isinstance(expression, Add) else
          "sub" if isinstance(expression, Subtract) else
          "mul" if isinstance(expression, Multiply) else "div")
    matches = [rule for rule in signature.operator_rules
               if rule.operator == op
               and rule.left_kind == left.kind
               and rule.right_kind == right.kind]
    if len(matches) != 1:
        raise PrimitiveContractError(f"Expected exactly one {op!r} rule for operand kinds.")
    rule = matches[0]
    _validate_quantity(left, rule.left_kind, signature, "Left operand")
    _validate_quantity(right, rule.right_kind, signature, "Right operand")
    return rule


def apply_binary(expression: Expr, left: Quantity, right: Quantity,
                 signature: QuantitySignature) -> PrimitiveOutcome:
    """Execute one already-typed binary primitive under its declared effects."""
    if not isinstance(expression, (Add, Subtract, Multiply, Divide)):
        raise PrimitiveContractError("Expected a binary expression.")
    rule = _operator_rule(expression, left, right, signature)
    try:
        if isinstance(expression, Add):
            value = left + right
        elif isinstance(expression, Subtract):
            value = left - right
        elif isinstance(expression, Multiply):
            value = left * right
        else:
            value = left / right
    except ZeroDivisionError as exc:
        if "DivisionByZero" not in rule.failures:
            raise PrimitiveContractError("Undeclared DivisionByZero outcome.") from exc
        return PrimitiveOutcome.failed("DivisionByZero", str(exc))
    except (ArithmeticError, ValueError) as exc:
        if "NonFiniteResult" not in rule.failures:
            raise PrimitiveContractError("Undeclared NonFiniteResult outcome.") from exc
        return PrimitiveOutcome.failed("NonFiniteResult", str(exc))
    if not math.isfinite(value.si_value):
        if "NonFiniteResult" not in rule.failures:
            raise PrimitiveContractError("Non-finite result without declared effect.")
        return PrimitiveOutcome.failed("NonFiniteResult", "Operation produced a non-finite quantity.")
    result_kind = (left.kind if isinstance(expression, (Add, Subtract))
                   else rule.result_kind)
    result_declaration = signature.kinds[result_kind]
    if value.kind != result_kind or value.dimension != result_declaration.dimension:
        raise PrimitiveContractError(
            f"Binary primitive produced {_runtime_type(value)}, expected "
            f"{QuantityType(result_declaration.dimension, result_kind)}."
        )
    return PrimitiveOutcome.success(value)


def apply_function(name: str, argument: Quantity, signature: QuantitySignature,
                   functions: dict[str, RuntimeFunction] | None = None) -> PrimitiveOutcome:
    """Execute one registered function and enforce its declared result/effects."""
    matches = [rule for rule in signature.function_rules
               if rule.name == name and rule.input_kind == argument.kind]
    if len(matches) != 1:
        raise PrimitiveContractError("Expected exactly one applicable function rule.")
    rule: FunctionRule = matches[0]
    _validate_quantity(argument, rule.input_kind, signature, "Function argument")
    registry = default_functions() if functions is None else functions
    try:
        function = registry[name]
    except KeyError as exc:
        raise PrimitiveContractError(f"No runtime implementation for {name!r}.") from exc
    try:
        result = function(argument)
    except (ArithmeticError, ValueError) as exc:
        if "NonFiniteResult" not in rule.failures:
            raise PrimitiveContractError("Function produced an undeclared failure.") from exc
        return PrimitiveOutcome.failed("NonFiniteResult", str(exc))
    if isinstance(result, PrimitiveOutcome):
        if not result.is_success:
            if result.failure.code not in rule.failures:
                raise PrimitiveContractError(
                    f"Function returned undeclared failure {result.failure.code!r}."
                )
            return result
        result = result.value
    if not isinstance(result, Quantity):
        raise PrimitiveContractError("Runtime function must return Quantity or PrimitiveOutcome.")
    if not math.isfinite(result.si_value):
        if "NonFiniteResult" not in rule.failures:
            raise PrimitiveContractError("Non-finite function result without declared effect.")
        return PrimitiveOutcome.failed("NonFiniteResult", "Function produced a non-finite quantity.")
    output_declaration = signature.kinds[rule.output_kind]
    if result.kind != rule.output_kind or result.dimension != output_declaration.dimension:
        raise PrimitiveContractError(
            f"Function produced {_runtime_type(result)}, expected "
            f"{QuantityType(output_declaration.dimension, rule.output_kind)}."
        )
    return PrimitiveOutcome.success(result)
