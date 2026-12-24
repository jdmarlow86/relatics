"""Direct result-producing evaluator for the finite Relatica expression language.

Declared computational failures are returned as Outcome.failure values.
Programming defects and contract violations remain exceptions.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Callable

from src.relatica_units import Quantity, cos_angle, sin_angle
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Expr, Literal, MatchResult, Multiply,
    QuantitySignature, QuantityType, ResultLiteral, ResultType, StaticTypeError,
    Subtract, Variable, infer_type,
)
from src.relatica_interpreter import ResultValue


@dataclass(frozen=True)
class FailureValue:
    code: str
    message: str


@dataclass(frozen=True)
class Outcome:
    """Exactly one successful value or one declared computational failure."""
    value: Quantity | ResultValue | None = None
    failure: FailureValue | None = None

    def __post_init__(self) -> None:
        if (self.value is None) == (self.failure is None):
            raise ValueError("Outcome must contain exactly one of value or failure.")

    @property
    def is_success(self) -> bool:
        return self.failure is None

    @classmethod
    def success(cls, value: Quantity | ResultValue) -> "Outcome":
        return cls(value=value)

    @classmethod
    def failed(cls, code: str, message: str) -> "Outcome":
        return cls(failure=FailureValue(code, message))


class InterpreterContractError(RuntimeError):
    """A runtime environment or implementation violates its declared contract."""


RuntimeEnvironment = dict[str, Quantity]
RuntimeFunction = Callable[[Quantity], Quantity | Outcome]


def default_functions() -> dict[str, RuntimeFunction]:
    return {"sin": sin_angle, "cos": cos_angle}


def _quantity(literal: Literal) -> Quantity:
    return Quantity(literal.value, literal.quantity_type.dimension, literal.quantity_type.kind)


def _runtime_type(value: Quantity) -> QuantityType:
    return QuantityType(value.dimension, value.kind)


def _check_environment(context: dict[str, QuantityType],
                       environment: RuntimeEnvironment) -> None:
    for name, expected in context.items():
        if name not in environment:
            raise InterpreterContractError(f"Missing runtime value for {name!r}.")
        value = environment[name]
        if not math.isfinite(value.si_value):
            raise InterpreterContractError(f"Runtime value for {name!r} is not finite.")
        if _runtime_type(value) != expected:
            raise InterpreterContractError(
                f"Runtime value for {name!r} has type {_runtime_type(value)}, expected {expected}."
            )


def _declared_effects(expression: Expr, signature: QuantitySignature) -> set[str]:
    """Return effects declared by the uniquely applicable primitive rules."""
    effects: set[str] = set()
    if isinstance(expression, (Add, Subtract, Multiply, Divide)):
        op = ("add" if isinstance(expression, Add) else
              "sub" if isinstance(expression, Subtract) else
              "mul" if isinstance(expression, Multiply) else "div")
        left_type = infer_type(expression.left, {}, signature) if isinstance(expression.left, Literal) else None
        right_type = infer_type(expression.right, {}, signature) if isinstance(expression.right, Literal) else None
        if left_type is not None and right_type is not None:
            for rule in signature.operator_rules:
                if rule.operator == op and rule.left_kind == left_type.kind and rule.right_kind == right_type.kind:
                    effects.update(rule.failures)
    return effects


def evaluate_outcome(
    expression: Expr,
    context: dict[str, QuantityType],
    environment: RuntimeEnvironment,
    signature: QuantitySignature,
    functions: dict[str, RuntimeFunction] | None = None,
) -> Outcome:
    """Evaluate directly to an Outcome; declared failures are data, not exceptions.

    Static type errors and runtime contract defects intentionally remain exceptions.
    """
    expected = infer_type(expression, context, signature)
    _check_environment(context, environment)
    runtime_functions = default_functions() if functions is None else functions

    if isinstance(expression, Literal):
        return Outcome.success(_quantity(expression))

    if isinstance(expression, Variable):
        value = environment[expression.name]
        if _runtime_type(value) != expected:
            raise InterpreterContractError("Runtime variable type changed after validation.")
        return Outcome.success(value)

    if isinstance(expression, ResultLiteral):
        if expression.value is not None:
            value = Quantity(expression.value, expression.result_type.value_type.dimension,
                             expression.result_type.value_type.kind)
            return Outcome.success(ResultValue(value=value))
        return Outcome.success(ResultValue(error_code=expression.error_code,
                                           message=expression.message))

    if isinstance(expression, Attempt):
        inner = evaluate_outcome(expression.expression, context, environment,
                                 signature, runtime_functions)
        result_type = expected
        if not isinstance(result_type, ResultType):
            raise InterpreterContractError("Attempt did not infer a Result type.")
        if inner.is_success:
            if isinstance(inner.value, ResultValue):
                raise InterpreterContractError("Nested Result values are not supported.")
            return Outcome.success(ResultValue(value=inner.value))
        if inner.failure.code not in result_type.errors:
            raise InterpreterContractError(
                f"Undeclared failure {inner.failure.code!r} escaped its primitive contract."
            )
        return Outcome.success(ResultValue(error_code=inner.failure.code,
                                           message=inner.failure.message))

    if isinstance(expression, MatchResult):
        matched = evaluate_outcome(expression.result, context, environment,
                                   signature, runtime_functions)
        if not matched.is_success:
            return matched
        result = matched.value
        if not isinstance(result, ResultValue):
            raise InterpreterContractError("MatchResult did not receive a Result value.")
        if result.is_success:
            if result.value is None:
                raise InterpreterContractError("Successful Result has no quantity.")
            branch_context = dict(context)
            branch_context[expression.success_name] = _runtime_type(result.value)
            branch_environment = dict(environment)
            branch_environment[expression.success_name] = result.value
            return evaluate_outcome(expression.success_branch, branch_context,
                                    branch_environment, signature, runtime_functions)
        for code, branch in expression.failure_branches:
            if code == result.error_code:
                return evaluate_outcome(branch, context, environment,
                                        signature, runtime_functions)
        if expression.default_failure_branch is not None:
            return evaluate_outcome(expression.default_failure_branch, context,
                                    environment, signature, runtime_functions)
        raise InterpreterContractError("Statically exhaustive MatchResult had no selected handler.")

    if isinstance(expression, (Add, Subtract, Multiply, Divide)):
        op_name = ("add" if isinstance(expression, Add) else "sub" if isinstance(expression, Subtract) else "mul" if isinstance(expression, Multiply) else "div")
        left_type = infer_type(expression.left, context, signature)
        right_type = infer_type(expression.right, context, signature)
        matching_rules = [rule for rule in signature.operator_rules if rule.operator == op_name and rule.left_kind == left_type.kind and rule.right_kind == right_type.kind]
        if op_name in {"add", "sub"}:
            declared_failures = set()
        else:
            if len(matching_rules) != 1:
                raise InterpreterContractError("Expected exactly one applicable operator rule.")
            declared_failures = set(matching_rules[0].failures)
        left = evaluate_outcome(expression.left, context, environment, signature, runtime_functions)
        if not left.is_success:
            return left
        right = evaluate_outcome(expression.right, context, environment, signature, runtime_functions)
        if not right.is_success:
            return right
        if not isinstance(left.value, Quantity) or not isinstance(right.value, Quantity):
            raise InterpreterContractError("Arithmetic operands must evaluate to quantities.")
        a, b = left.value, right.value
        try:
            if isinstance(expression, Add):
                value = a + b
            elif isinstance(expression, Subtract):
                value = a - b
            elif isinstance(expression, Multiply):
                value = a * b
            else:
                value = a / b
        except ZeroDivisionError as exc:
            if "DivisionByZero" not in declared_failures:
                raise InterpreterContractError("Undeclared DivisionByZero outcome.") from exc
            return Outcome.failed("DivisionByZero", str(exc))
        except (ArithmeticError, ValueError) as exc:
            if "NonFiniteResult" not in declared_failures:
                raise InterpreterContractError("Undeclared NonFiniteResult outcome.") from exc
            return Outcome.failed("NonFiniteResult", str(exc))
        if not math.isfinite(value.si_value):
            if "NonFiniteResult" not in declared_failures:
                raise InterpreterContractError("Non-finite result without declared effect.")
            return Outcome.failed("NonFiniteResult", "Operation produced a non-finite quantity.")
        if _runtime_type(value) != expected:
            raise InterpreterContractError(
                f"Primitive returned {_runtime_type(value)}, declared result is {expected}."
            )
        return Outcome.success(value)

    if isinstance(expression, Apply):
        argument = evaluate_outcome(expression.argument, context, environment,
                                     signature, runtime_functions)
        if not argument.is_success:
            return argument
        if not isinstance(argument.value, Quantity):
            raise InterpreterContractError("Function argument must evaluate to a quantity.")
        argument_type = infer_type(expression.argument, context, signature)
        matching_rules = [rule for rule in signature.function_rules if rule.name == expression.function and rule.input_kind == argument_type.kind]
        if len(matching_rules) != 1:
            raise InterpreterContractError("Expected exactly one applicable function rule.")
        declared_failures = set(matching_rules[0].failures)
        try:
            function = runtime_functions[expression.function]
        except KeyError as exc:
            raise InterpreterContractError(
                f"No runtime implementation for {expression.function!r}."
            ) from exc
        try:
            value = function(argument.value)
        except (ArithmeticError, ValueError) as exc:
            if "NonFiniteResult" not in declared_failures:
                raise InterpreterContractError("Function produced an undeclared failure.") from exc
            return Outcome.failed("NonFiniteResult", str(exc))
        if isinstance(value, Outcome):
            if value.is_success:
                if not isinstance(value.value, Quantity):
                    raise InterpreterContractError("Function Outcome success must contain a Quantity.")
                value = value.value
            else:
                if value.failure.code not in declared_failures:
                    raise InterpreterContractError(f"Function returned undeclared failure {value.failure.code!r}.")
                return value
        if not isinstance(value, Quantity):
            raise InterpreterContractError("Runtime function must return Quantity or Outcome.")
        if not math.isfinite(value.si_value):
            if "NonFiniteResult" not in declared_failures:
                raise InterpreterContractError("Non-finite function result without declared effect.")
            return Outcome.failed("NonFiniteResult", "Function produced a non-finite quantity.")
        if _runtime_type(value) != expected:
            raise InterpreterContractError(
                f"Function returned {_runtime_type(value)}, declared result is {expected}."
            )
        return Outcome.success(value)

    raise StaticTypeError(f"Unsupported expression node: {type(expression).__name__}")
