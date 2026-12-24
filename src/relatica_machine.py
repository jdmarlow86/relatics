"""Explicit abstract machine for Relatica's finite executable expression language.

The machine represents successful and failed termination as distinct states.
Attempt is evaluated through an explicit continuation frame, not by recursively
invoking the legacy evaluator.
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Callable, TypeAlias

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Expr, Literal, MatchResult, Multiply,
    QuantitySignature, QuantityType, ResultLiteral, ResultType, Subtract,
    Variable, infer_type,
)
from src.relatica_evaluation_result import EvaluationResult, FailureValue, ResultValue
from src.relatica_primitives import (
    PrimitiveContractError, apply_binary, apply_function, default_functions,
)
from src.relatica_outcomes import InterpreterContractError, RuntimeEnvironment, RuntimeFunction


@dataclass(frozen=True)
class BinaryLeftFrame:
    operator: Expr
    right: Expr


@dataclass(frozen=True)
class BinaryRightFrame:
    operator: Expr
    left: Quantity


@dataclass(frozen=True)
class FunctionArgumentFrame:
    expression: Apply


@dataclass(frozen=True)
class AttemptFrame:
    result_type: ResultType


@dataclass(frozen=True)
class MatchResultFrame:
    expression: MatchResult


@dataclass(frozen=True)
class RestoreContextFrame:
    previous_context: dict[str, QuantityType]
    previous_environment: RuntimeEnvironment
    expected_type: QuantityType


Frame: TypeAlias = (BinaryLeftFrame | BinaryRightFrame | FunctionArgumentFrame |
                    AttemptFrame | MatchResultFrame | RestoreContextFrame)
Control: TypeAlias = Expr | Quantity | ResultValue | FailureValue


@dataclass(frozen=True)
class MachineRunning:
    control: Control
    context: dict[str, QuantityType]
    environment: RuntimeEnvironment
    signature: QuantitySignature
    functions: dict[str, RuntimeFunction]
    continuation: tuple[Frame, ...]
    expected_type: QuantityType | ResultType


@dataclass(frozen=True)
class MachineDone:
    value: Quantity | ResultValue


@dataclass(frozen=True)
class MachineFailed:
    failure: FailureValue


MachineState: TypeAlias = MachineRunning | MachineDone | MachineFailed


def _runtime_type(value: Quantity) -> QuantityType:
    return QuantityType(value.dimension, value.kind)


def machine_start(expression: Expr, context: dict[str, QuantityType],
                  environment: RuntimeEnvironment, signature: QuantitySignature,
                  functions: dict[str, RuntimeFunction] | None = None) -> MachineRunning:
    """Validate the initial judgment and construct the initial machine state."""
    expected = infer_type(expression, context, signature)
    for name, typ in context.items():
        if name not in environment:
            raise InterpreterContractError(f"Missing runtime value for {name!r}.")
        if (not math.isfinite(environment[name].si_value) or
                _runtime_type(environment[name]) != typ):
            raise InterpreterContractError(f"Runtime type mismatch or non-finite value for {name!r}.")
    return MachineRunning(expression, dict(context), dict(environment), signature,
                          default_functions() if functions is None else dict(functions),
                          (), expected)


def _replace(state: MachineRunning, control: Control,
             continuation: tuple[Frame, ...] | None = None,
             context: dict[str, QuantityType] | None = None,
             environment: RuntimeEnvironment | None = None) -> MachineRunning:
    return MachineRunning(
        control,
        state.context if context is None else context,
        state.environment if environment is None else environment,
        state.signature, state.functions,
        state.continuation if continuation is None else continuation,
        state.expected_type,
    )


def machine_step(state: MachineState) -> MachineState:
    """Perform exactly one abstract-machine transition.

    Terminal states are absorbing at the semantic level and are returned
    unchanged. Every nonterminal, well-formed state has one deterministic
    successor.
    """
    if isinstance(state, (MachineDone, MachineFailed)):
        return state

    control = state.control
    stack = state.continuation

    # Expression decomposition: choose the unique left-to-right evaluation context.
    if isinstance(control, Literal):
        return _replace(state, Quantity(control.value, control.quantity_type.dimension,
                                         control.quantity_type.kind))
    if isinstance(control, ResultLiteral):
        if control.value is None:
            value = ResultValue(error_code=control.error_code, message=control.message)
        else:
            value = ResultValue(value=Quantity(
                control.value, control.result_type.value_type.dimension,
                control.result_type.value_type.kind))
        return _replace(state, value)
    if isinstance(control, Variable):
        try:
            return _replace(state, state.environment[control.name])
        except KeyError as exc:
            raise InterpreterContractError(f"Missing runtime value for {control.name!r}.") from exc
    if isinstance(control, (Add, Subtract, Multiply, Divide)):
        return _replace(
            state, control.left,
            stack + (BinaryLeftFrame(control, control.right),))
    if isinstance(control, Apply):
        return _replace(state, control.argument,
                        stack + (FunctionArgumentFrame(control),))
    if isinstance(control, Attempt):
        result_type = infer_type(control, state.context, state.signature)
        if not isinstance(result_type, ResultType):
            raise InterpreterContractError("Attempt did not infer a Result type.")
        return _replace(state, control.expression, stack + (AttemptFrame(result_type),))
    if isinstance(control, MatchResult):
        return _replace(state, control.result,
                        stack + (MatchResultFrame(control),))

    # A runtime value or declared failure is delivered to the top continuation.
    if not stack:
        if isinstance(control, FailureValue):
            return MachineFailed(control)
        if isinstance(control, Quantity):
            if _runtime_type(control) != state.expected_type:
                raise InterpreterContractError("Final machine value violates inferred type.")
            return MachineDone(control)
        if isinstance(control, ResultValue):
            if not isinstance(state.expected_type, ResultType):
                raise InterpreterContractError("Unexpected Result value at machine termination.")
            if control.is_success and (
                control.value is None or
                _runtime_type(control.value) != state.expected_type.value_type
            ):
                raise InterpreterContractError("Final Result value violates inferred type.")
            return MachineDone(control)
        raise InterpreterContractError(f"Invalid terminal control: {type(control).__name__}.")

    frame, rest = stack[-1], stack[:-1]

    # Declared failures unwind ordinary frames and are captured only by Attempt.
    if isinstance(control, FailureValue):
        if isinstance(frame, AttemptFrame):
            if control.code not in frame.result_type.errors:
                raise InterpreterContractError(
                    f"Undeclared failure {control.code!r} escaped Attempt.")
            captured = ResultValue(error_code=control.code, message=control.message)
            return _replace(state, captured, rest)
        if isinstance(frame, RestoreContextFrame):
            return _replace(state, control, rest, context=frame.previous_context,
                            environment=frame.previous_environment)
        return _replace(state, control, rest)

    if isinstance(frame, BinaryLeftFrame):
        if not isinstance(control, Quantity):
            raise InterpreterContractError("Binary left operand is not a Quantity.")
        return _replace(state, frame.right,
                        rest + (BinaryRightFrame(frame.operator, control),))
    if isinstance(frame, BinaryRightFrame):
        if not isinstance(control, Quantity):
            raise InterpreterContractError("Binary right operand is not a Quantity.")
        try:
            outcome = apply_binary(frame.operator, frame.left, control, state.signature)
        except PrimitiveContractError as exc:
            raise InterpreterContractError(str(exc)) from exc
        next_control: Control = (outcome.value if outcome.is_success else
                                 FailureValue(outcome.failure.code, outcome.failure.message))
        return _replace(state, next_control, rest)
    if isinstance(frame, FunctionArgumentFrame):
        if not isinstance(control, Quantity):
            raise InterpreterContractError("Function argument is not a Quantity.")
        try:
            outcome = apply_function(frame.expression.function, control, state.signature, state.functions)
        except PrimitiveContractError as exc:
            raise InterpreterContractError(str(exc)) from exc
        next_control = (outcome.value if outcome.is_success else
                        FailureValue(outcome.failure.code, outcome.failure.message))
        return _replace(state, next_control, rest)
    if isinstance(frame, AttemptFrame):
        if not isinstance(control, Quantity):
            raise InterpreterContractError("Attempt operand did not produce a Quantity.")
        return _replace(state, ResultValue(value=control), rest)
    if isinstance(frame, MatchResultFrame):
        if not isinstance(control, ResultValue):
            raise InterpreterContractError("MatchResult operand did not produce a Result value.")
        expression = frame.expression
        if control.is_success:
            if control.value is None:
                raise InterpreterContractError("Successful Result has no quantity.")
            branch_context = dict(state.context)
            branch_environment = dict(state.environment)
            branch_context[expression.success_name] = _runtime_type(control.value)
            branch_environment[expression.success_name] = control.value
            return _replace(
                state, expression.success_branch,
                rest + (RestoreContextFrame(dict(state.context), dict(state.environment),
                                           infer_type(expression.success_branch, branch_context, state.signature)),),
                context=branch_context, environment=branch_environment)
        for code, branch in expression.failure_branches:
            if code == control.error_code:
                return _replace(state, branch, rest)
        if expression.default_failure_branch is not None:
            return _replace(state, expression.default_failure_branch, rest)
        raise InterpreterContractError("No MatchResult handler for statically admitted failure.")
    if isinstance(frame, RestoreContextFrame):
        return _replace(state, control, rest, context=frame.previous_context,
                        environment=frame.previous_environment)

    raise InterpreterContractError(f"Unknown continuation frame: {type(frame).__name__}.")


def machine_evaluate(expression: Expr, context: dict[str, QuantityType],
                     environment: RuntimeEnvironment, signature: QuantitySignature,
                     functions: dict[str, RuntimeFunction] | None = None,
                     max_steps: int = 100000) -> EvaluationResult:
    """Run the explicit machine and expose the shared public result contract."""
    state: MachineState = machine_start(expression, context, environment, signature, functions)
    for _ in range(max_steps):
        if isinstance(state, MachineDone):
            return EvaluationResult.success(state.value)
        if isinstance(state, MachineFailed):
            return EvaluationResult.failed(state.failure.code, state.failure.message)
        state = machine_step(state)
    raise InterpreterContractError(f"Machine exceeded the {max_steps}-transition limit.")
