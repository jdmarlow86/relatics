"""Small-step operational semantics and evaluator for Relatica quantity expressions.

The executable subset shares its AST and static rules with relatica_static_types.
Runtime values are finite SI-scalars paired with declared dimensions and kinds.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Callable

from src.relatica_units import Quantity, cos_angle, sin_angle
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Expr, Literal, MatchResult, Multiply, QuantitySignature,
    QuantityType, ResultLiteral, ResultType, StaticTypeError, Subtract, Variable, infer_type,
    _possible_errors,
)
from src.relatica_primitives import PrimitiveContractError, apply_binary, apply_function
from src.relatica_evaluation_result import EvaluationResult, ResultValue

class EvaluationError(RuntimeError):
    """A well-typed expression cannot produce a runtime value in this environment."""
    def __init__(self, message: str, code: str = "EvaluationError"):
        super().__init__(message)
        self.code = code

RuntimeEnvironment = dict[str, Quantity]
RuntimeFunction = Callable[[Quantity], Quantity]


def default_functions() -> dict[str, RuntimeFunction]:
    return {"sin": sin_angle, "cos": cos_angle}


def _as_literal(value: Quantity) -> Literal:
    if not math.isfinite(value.si_value):
        raise EvaluationError("Evaluation produced a non-finite quantity.", "NonFiniteResult")
    return Literal(value.si_value, QuantityType(value.dimension, value.kind))


def _quantity(value: Literal) -> Quantity:
    return Quantity(value.value, value.quantity_type.dimension, value.quantity_type.kind)


def _runtime_type(value: Quantity) -> QuantityType:
    return QuantityType(value.dimension, value.kind)


def _check_environment(context: dict[str, QuantityType],
                       environment: RuntimeEnvironment) -> None:
    for name, expected in context.items():
        if name not in environment:
            raise EvaluationError(f"Missing runtime value for {name!r}.")
        value = environment[name]
        if not math.isfinite(value.si_value):
            raise EvaluationError(f"Runtime value for {name!r} is not finite.")
        if _runtime_type(value) != expected:
            raise EvaluationError(
                f"Runtime value for {name!r} has type {_runtime_type(value)}, expected {expected}."
            )


def _attempt_to_literal(expression: Attempt, context: dict[str, QuantityType],
                        environment: RuntimeEnvironment, signature: QuantitySignature,
                        functions: dict[str, RuntimeFunction]) -> ResultLiteral:
    inner_type = infer_type(expression.expression, context, signature)
    if not isinstance(inner_type, QuantityType):
        raise EvaluationError("Attempt currently supports quantity expressions only.")
    result_type = ResultType(inner_type, tuple(sorted(_possible_errors(expression.expression, context, signature))))
    try:
        value = evaluate(expression.expression, context, environment, signature, functions)
        assert isinstance(value, Quantity)
        return ResultLiteral(result_type, value.si_value)
    except EvaluationError as exc:
        if exc.code not in result_type.errors:
            raise EvaluationError(f"Undeclared failure escaped Attempt: {exc.code}") from exc
        return ResultLiteral(result_type, None, exc.code, str(exc))

def _apply_binary(expression: Expr, signature: QuantitySignature) -> Literal:
    if not isinstance(expression, (Add, Subtract, Multiply, Divide)):
        raise EvaluationError("Expected a binary expression.")
    if not isinstance(expression.left, Literal) or not isinstance(expression.right, Literal):
        raise EvaluationError("Binary operands have not both reduced to values.")
    try:
        outcome = apply_binary(expression, _quantity(expression.left),
                               _quantity(expression.right), signature)
    except PrimitiveContractError as exc:
        raise EvaluationError(str(exc), "PrimitiveContractViolation") from exc
    if not outcome.is_success:
        raise EvaluationError(outcome.failure.message, outcome.failure.code)
    return _as_literal(outcome.value)

def _apply_function(expression: Apply, signature: QuantitySignature,
                    functions: dict[str, RuntimeFunction]) -> Literal:
    if not isinstance(expression.argument, Literal):
        raise EvaluationError("Function argument has not reduced to a value.")
    try:
        outcome = apply_function(expression.function, _quantity(expression.argument),
                                 signature, functions)
    except PrimitiveContractError as exc:
        raise EvaluationError(str(exc), "PrimitiveContractViolation") from exc
    if not outcome.is_success:
        raise EvaluationError(outcome.failure.message, outcome.failure.code)
    return _as_literal(outcome.value)

def _substitute(expression: Expr, name: str, value: Expr) -> Expr:
    """Capture-avoiding substitution for this non-function expression subset."""
    if isinstance(expression, Variable):
        return value if expression.name == name else expression
    if isinstance(expression, (Literal, ResultLiteral)):
        return expression
    if isinstance(expression, (Add, Subtract, Multiply, Divide)):
        return type(expression)(_substitute(expression.left, name, value),
                                _substitute(expression.right, name, value))
    if isinstance(expression, Apply):
        return Apply(expression.function, _substitute(expression.argument, name, value))
    if isinstance(expression, Attempt):
        return Attempt(_substitute(expression.expression, name, value))
    if isinstance(expression, MatchResult):
        success = expression.success_branch
        if expression.success_name != name:
            success = _substitute(success, name, value)
        failures = tuple((code, _substitute(branch, name, value))
                         for code, branch in expression.failure_branches)
        fallback = (None if expression.default_failure_branch is None else
                    _substitute(expression.default_failure_branch, name, value))
        return MatchResult(_substitute(expression.result, name, value),
                           expression.success_name, success, failures, fallback)
    raise EvaluationError(f"Cannot substitute into {type(expression).__name__}.")


def step(expression: Expr, context: dict[str, QuantityType],
         environment: RuntimeEnvironment, signature: QuantitySignature,
         functions: dict[str, RuntimeFunction] | None = None) -> Expr | None:
    """Perform one left-to-right call-by-value reduction step.

    Returns None exactly when expression is a final value. Variables
    reduce to their environment values. Static typing is checked before stepping.
    """
    infer_type(expression, context, signature)
    _check_environment(context, environment)
    runtime_functions = default_functions() if functions is None else functions

    if isinstance(expression, (Literal, ResultLiteral)):
        return None
    if isinstance(expression, MatchResult):
        if not isinstance(expression.result, ResultLiteral):
            following = step(expression.result, context, environment, signature, runtime_functions)
            if following is None:
                raise EvaluationError("MatchResult operand did not reduce to a Result value.")
            return MatchResult(following, expression.success_name, expression.success_branch,
                               expression.failure_branches, expression.default_failure_branch)
        result = expression.result
        if result.value is not None:
            return _substitute(expression.success_branch, expression.success_name,
                               Literal(result.value, result.result_type.value_type))
        for code, branch in expression.failure_branches:
            if code == result.error_code:
                return branch
        if expression.default_failure_branch is not None:
            return expression.default_failure_branch
        raise EvaluationError(f"No handler for Result failure {result.error_code!r}.")
    if isinstance(expression, Attempt):
        return _attempt_to_literal(expression, context, environment, signature, runtime_functions)
    if isinstance(expression, Variable):
        return _as_literal(environment[expression.name])
    if isinstance(expression, (Add, Subtract, Multiply, Divide)):
        if not isinstance(expression.left, Literal):
            next_left = step(expression.left, context, environment, signature, runtime_functions)
            if next_left is None:
                raise EvaluationError("Internal reduction error: non-value left operand did not step.")
            return type(expression)(next_left, expression.right)
        if not isinstance(expression.right, Literal):
            next_right = step(expression.right, context, environment, signature, runtime_functions)
            if next_right is None:
                raise EvaluationError("Internal reduction error: non-value right operand did not step.")
            return type(expression)(expression.left, next_right)
        return _apply_binary(expression, signature)
    if isinstance(expression, Apply):
        if not isinstance(expression.argument, Literal):
            next_argument = step(expression.argument, context, environment, signature, runtime_functions)
            if next_argument is None:
                raise EvaluationError("Internal reduction error: non-value function argument did not step.")
            return Apply(expression.function, next_argument)
        return _apply_function(expression, signature, runtime_functions)
    raise EvaluationError(f"Unsupported expression node: {type(expression).__name__}")


def step_checked(expression: Expr, context: dict[str, QuantityType],
                 environment: RuntimeEnvironment, signature: QuantitySignature,
                 functions: dict[str, RuntimeFunction] | None = None) -> Expr | None:
    """Step once and assert the prototype preservation property."""
    before = infer_type(expression, context, signature)
    result = step(expression, context, environment, signature, functions)
    if result is not None:
        after = infer_type(result, context, signature)
        if before != after:
            raise EvaluationError(f"Preservation failure: {before} became {after}.")
    return result


def evaluate(expression: Expr, context: dict[str, QuantityType],
             environment: RuntimeEnvironment, signature: QuantitySignature,
             functions: dict[str, RuntimeFunction] | None = None,
             max_steps: int = 10000) -> Quantity | ResultValue:
    """Evaluate to a runtime quantity, checking static/runtime type agreement."""
    expected = infer_type(expression, context, signature)
    _check_environment(context, environment)
    current = expression
    runtime_functions = default_functions() if functions is None else functions
    for _ in range(max_steps):
        following = step_checked(current, context, environment, signature, runtime_functions)
        if following is None:
            if isinstance(current, ResultLiteral):
                if not isinstance(expected, ResultType):
                    raise EvaluationError("Unexpected Result value for a non-Result expression.")
                if current.value is None:
                    return ResultValue(None, current.error_code, current.message)
                result = Quantity(current.value, expected.value_type.dimension, expected.value_type.kind)
                if _runtime_type(result) != expected.value_type:
                    raise EvaluationError("Successful Result value has an unexpected quantity type.")
                return ResultValue(result)
            if not isinstance(current, Literal):
                raise EvaluationError("Only literal expressions are final values.")
            result = _quantity(current)
            if _runtime_type(result) != expected:
                raise EvaluationError(f"Final value type {_runtime_type(result)} does not match {expected}.")
            return result
        current = following
    raise EvaluationError(f"Evaluation exceeded the {max_steps}-step limit.")


def is_final_value(expression: Expr) -> bool:
    return isinstance(expression, (Literal, ResultLiteral))


def evaluate_result(expression: Expr, context: dict[str, QuantityType],
                    environment: RuntimeEnvironment, signature: QuantitySignature,
                    functions: dict[str, RuntimeFunction] | None = None,
                    max_steps: int = 10000) -> EvaluationResult:
    """Public small-step API returning the shared EvaluationResult contract.

    Declared language failures become EvaluationResult.failure. Static typing,
    environment defects, missing implementations, and contract violations
    remain exceptions and are never mislabeled as declared failures.
    """
    try:
        value = evaluate(expression, context, environment, signature, functions, max_steps)
        return EvaluationResult.success(value)
    except EvaluationError as exc:
        declared = set((signature.failure_kinds or {}).keys())
        if exc.code not in declared:
            raise
        return EvaluationResult.failed(exc.code, str(exc))
