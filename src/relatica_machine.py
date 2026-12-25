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
    Variable, infer_type, possible_errors,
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


def _frame_input_type(frame: Frame, context: dict[str, QuantityType],
                      signature: QuantitySignature) -> QuantityType | ResultType:
    if isinstance(frame, BinaryLeftFrame):
        return infer_type(frame.operator.left, context, signature)
    if isinstance(frame, BinaryRightFrame):
        return infer_type(frame.operator.right, context, signature)
    if isinstance(frame, FunctionArgumentFrame):
        return infer_type(frame.expression.argument, context, signature)
    if isinstance(frame, AttemptFrame):
        return frame.result_type.value_type
    if isinstance(frame, MatchResultFrame):
        return infer_type(frame.expression.result, context, signature)
    if isinstance(frame, RestoreContextFrame):
        return frame.expected_type
    raise InterpreterContractError(f"Unknown continuation frame: {type(frame).__name__}.")


def _frame_output_type(frame: Frame, context: dict[str, QuantityType],
                       signature: QuantitySignature) -> QuantityType | ResultType:
    if isinstance(frame, (BinaryLeftFrame, BinaryRightFrame)):
        return infer_type(frame.operator, context, signature)
    if isinstance(frame, FunctionArgumentFrame):
        return infer_type(frame.expression, context, signature)
    if isinstance(frame, AttemptFrame):
        return frame.result_type
    if isinstance(frame, MatchResultFrame):
        return infer_type(frame.expression, context, signature)
    if isinstance(frame, RestoreContextFrame):
        return frame.expected_type
    raise InterpreterContractError(f"Unknown continuation frame: {type(frame).__name__}.")


@dataclass(frozen=True)
class ContinuationType:
    """The normal-value input/output contract of a continuation stack."""
    input_type: QuantityType | ResultType
    output_type: QuantityType | ResultType



@dataclass(frozen=True)
class FailureEffect:
    """Failure transformation for one continuation frame.

    Failures in handled are captured/consumed by the frame. Failures in
    generated may arise after the input value has been received.
    """
    input_failures: frozenset[str] | None
    handled_failures: frozenset[str]
    generated_failures: frozenset[str]

    def apply(self, incoming: frozenset[str]) -> frozenset[str]:
        unexpected = (incoming - self.input_failures
                      if self.input_failures is not None else frozenset())
        if unexpected:
            raise InterpreterContractError(
                f"Continuation received undeclared failure effects: {sorted(unexpected)}.")
        return (incoming - self.handled_failures) | self.generated_failures


@dataclass(frozen=True)
class EffectContinuationType:
    """Combined normal-value and failure-effect contract for a continuation."""
    input_type: QuantityType | ResultType
    output_type: QuantityType | ResultType
    input_failures: frozenset[str]
    output_failures: frozenset[str]


def _frame_failure_effect(frame: Frame, context: dict[str, QuantityType],
                          signature: QuantitySignature) -> FailureEffect:
    if isinstance(frame, BinaryLeftFrame):
        left = possible_errors(frame.operator.left, context, signature)
        right = possible_errors(frame.right, context, signature)
        total = possible_errors(frame.operator, context, signature)
        return FailureEffect(left, frozenset(), total - left)
    if isinstance(frame, BinaryRightFrame):
        right = possible_errors(frame.operator.right, context, signature)
        total = possible_errors(frame.operator, context, signature)
        return FailureEffect(right, frozenset(), total - right)
    if isinstance(frame, FunctionArgumentFrame):
        argument = possible_errors(frame.expression.argument, context, signature)
        total = possible_errors(frame.expression, context, signature)
        return FailureEffect(argument, frozenset(), total - argument)
    if isinstance(frame, AttemptFrame):
        admitted = frozenset(frame.result_type.errors)
        return FailureEffect(admitted, admitted, frozenset())
    if isinstance(frame, MatchResultFrame):
        scrutinee_type = infer_type(frame.expression.result, context, signature)
        if not isinstance(scrutinee_type, ResultType):
            raise InterpreterContractError("MatchResult frame has a non-Result scrutinee.")
        success_context = dict(context)
        success_context[frame.expression.success_name] = scrutinee_type.value_type
        branch_effects = [
            possible_errors(frame.expression.success_branch, success_context, signature)
        ]
        branch_effects.extend(
            possible_errors(branch, context, signature)
            for _, branch in frame.expression.failure_branches
        )
        if frame.expression.default_failure_branch is not None:
            branch_effects.append(possible_errors(
                frame.expression.default_failure_branch, context, signature))
        branch_failures = frozenset().union(*branch_effects)
        # While a selected branch is running, its failures arrive through
        # the continuation. The MatchResult frame propagates them unchanged.
        return FailureEffect(branch_failures, frozenset(), frozenset())
    if isinstance(frame, RestoreContextFrame):
        # Scope restoration is transparent to every declared failure effect.
        return FailureEffect(None, frozenset(), frozenset())
    raise InterpreterContractError(f"Unknown continuation frame: {type(frame).__name__}.")


def infer_effect_continuation_type(
    continuation: tuple[Frame, ...],
    context: dict[str, QuantityType],
    signature: QuantitySignature,
) -> EffectContinuationType | None:
    """Infer the composed value and failure contract for a continuation stack."""
    value_contract = infer_continuation_type(continuation, context, signature)
    if value_contract is None:
        return None
    effects = [_frame_failure_effect(frame, context, signature)
               for frame in continuation]
    # Frames are outermost-to-innermost; execute effects from inner to outer.
    # Transparent frames (input_failures=None) impose no boundary.
    # The composed input effect is determined by the first constraining frame
    # encountered from the innermost end of the stack.
    input_failures = next(
        (effect.input_failures for effect in reversed(effects)
         if effect.input_failures is not None),
        frozenset(),
    )
    escaping = input_failures
    for effect in reversed(effects):
        escaping = effect.apply(escaping)
    return EffectContinuationType(
        value_contract.input_type, value_contract.output_type,
        input_failures, escaping,
    )


def infer_continuation_type(
    continuation: tuple[Frame, ...],
    context: dict[str, QuantityType],
    signature: QuantitySignature,
) -> ContinuationType | None:
    """Infer a stack contract using the continuation composition rules.

    Frames are stored outermost-to-innermost; the last frame is the next
    frame to receive control. An empty stack has no intermediate contract.
    """
    if not continuation:
        return None
    contracts = [
        (_frame_input_type(frame, context, signature),
         _frame_output_type(frame, context, signature))
        for frame in continuation
    ]
    for index in range(len(contracts) - 1):
        outer_input, _outer_output = contracts[index]
        _inner_input, inner_output = contracts[index + 1]
        if inner_output != outer_input:
            raise InterpreterContractError(
                f"Continuation composition mismatch: inner produces {inner_output}, "
                f"outer expects {outer_input}.")
    return ContinuationType(
        input_type=contracts[-1][0],
        output_type=contracts[0][1],
    )


def validate_machine_state(state: MachineState) -> None:
    """Check the executable approximation of the machine-typing judgment.

    The check validates the current control against the top continuation's
    input type and checks adjacent continuation input/output types. A declared
    failure may unwind ordinary frames; an Attempt frame must admit its code.
    """
    if isinstance(state, (MachineDone, MachineFailed)):
        return
    state.signature.validate()
    for name, typ in state.context.items():
        if name not in state.environment:
            raise InterpreterContractError(f"Missing runtime value for {name!r}.")
        value = state.environment[name]
        if not math.isfinite(value.si_value) or _runtime_type(value) != typ:
            raise InterpreterContractError(f"Invalid runtime binding for {name!r}.")

    control = state.control
    if isinstance(control, FailureValue):
        failures = state.signature.failure_kinds or {}
        if control.code not in failures:
            raise InterpreterContractError(f"Undeclared runtime failure {control.code!r}.")
        if state.continuation and isinstance(state.continuation[-1], AttemptFrame):
            if control.code not in state.continuation[-1].result_type.errors:
                raise InterpreterContractError(
                    f"Attempt does not admit failure {control.code!r}.")
    else:
        if isinstance(control, Expr):
            control_type = infer_type(control, state.context, state.signature)
        elif isinstance(control, Quantity):
            control_type = _runtime_type(control)
        elif isinstance(control, ResultValue):
            if state.continuation:
                expected = _frame_input_type(state.continuation[-1],
                                             state.context, state.signature)
            else:
                expected = state.expected_type
            if not isinstance(expected, ResultType):
                raise InterpreterContractError("Result value occurs in a quantity-typed position.")
            if control.is_success:
                if control.value is None or _runtime_type(control.value) != expected.value_type:
                    raise InterpreterContractError("Result payload violates its declared value type.")
            elif control.error_code not in expected.errors:
                raise InterpreterContractError("Result contains an undeclared failure.")
            control_type = expected
        else:
            raise InterpreterContractError(f"Unknown machine control: {type(control).__name__}.")

        expected = (_frame_input_type(state.continuation[-1], state.context, state.signature)
                    if state.continuation else state.expected_type)
        if control_type != expected:
            raise InterpreterContractError(
                f"Machine typing mismatch: control has {control_type}, continuation expects {expected}.")

    infer_effect_continuation_type(state.continuation, state.context, state.signature)


def machine_typing_judgment(state: MachineState) -> bool:
    """Return whether the executable machine-typing judgment is satisfied."""
    try:
        validate_machine_state(state)
    except (InterpreterContractError, TypeError, ValueError):
        return False
    return True


def machine_step(state: MachineState) -> MachineState:
    """Perform exactly one abstract-machine transition.

    Terminal states are absorbing at the semantic level and are returned
    unchanged. Every nonterminal, well-formed state has one deterministic
    successor.
    """
    if isinstance(state, (MachineDone, MachineFailed)):
        return state
    validate_machine_state(state)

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


def machine_trace(expression: Expr, context: dict[str, QuantityType],
                  environment: RuntimeEnvironment, signature: QuantitySignature,
                  functions: dict[str, RuntimeFunction] | None = None,
                  max_steps: int = 100000) -> tuple[MachineState, ...]:
    """Return the complete small-step trace, including its terminal transition.

    The first item is the initial running configuration. The final item is
    MachineDone or MachineFailed. Every adjacent pair is one machine_step.
    """
    if max_steps < 1:
        raise ValueError("max_steps must be positive.")
    state: MachineState = machine_start(expression, context, environment, signature, functions)
    trace: list[MachineState] = [state]
    transitions = 0
    while isinstance(state, MachineRunning):
        if transitions >= max_steps:
            raise InterpreterContractError(
                f"Machine exceeded the {max_steps}-transition limit.")
        state = machine_step(state)
        trace.append(state)
        transitions += 1
    return tuple(trace)


def machine_evaluate(expression: Expr, context: dict[str, QuantityType],
                     environment: RuntimeEnvironment, signature: QuantitySignature,
                     functions: dict[str, RuntimeFunction] | None = None,
                     max_steps: int = 100000) -> EvaluationResult:
    """Run the normalized explicit machine and expose the shared result contract."""
    terminal = machine_trace(
        expression, context, environment, signature, functions, max_steps)[-1]
    if isinstance(terminal, MachineDone):
        return EvaluationResult.success(terminal.value)
    if isinstance(terminal, MachineFailed):
        return EvaluationResult.failed(terminal.failure.code, terminal.failure.message)
    raise InterpreterContractError("Machine trace ended without a terminal state.")
