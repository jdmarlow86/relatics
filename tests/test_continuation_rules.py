"""Executable checks for the formal continuation typing contracts."""
import math
import unittest

from src.relatica_units import Quantity
from src.relatica_static_types import (
    Add, Apply, Attempt, Divide, Literal, MatchResult, QuantityType,
    ResultType, Variable, infer_type, pendulum_signature,
)
from src.relatica_machine import (
    AttemptFrame, BinaryLeftFrame, BinaryRightFrame, FunctionArgumentFrame,
    MatchResultFrame, RestoreContextFrame, _frame_input_type,
    _frame_output_type, infer_continuation_type, infer_effect_continuation_type,
    machine_start, machine_step,
)
from src.relatica_outcomes import InterpreterContractError


class ContinuationRuleTests(unittest.TestCase):
    def setUp(self):
        self.signature = pendulum_signature()
        self.context = {
            "theta": QuantityType((0, 0, 0), "Angle"),
            "time": QuantityType((0, 0, 1), "Time"),
        }
        self.environment = {
            "theta": Quantity.of(math.pi / 6, "rad"),
            "time": Quantity.of(2, "s"),
        }
        self.angle = self.context["theta"]
        self.omega = QuantityType((0, 0, -1), "AngularVelocity")

    def test_binary_left_frame_rule(self):
        expr = Divide(Variable("theta"), Variable("time"))
        frame = BinaryLeftFrame(expr, expr.right)
        self.assertEqual(_frame_input_type(frame, self.context, self.signature), self.angle)
        self.assertEqual(_frame_output_type(frame, self.context, self.signature), self.omega)

    def test_binary_right_frame_rule(self):
        expr = Divide(Variable("theta"), Variable("time"))
        frame = BinaryRightFrame(expr, Quantity.of(math.pi / 6, "rad"))
        self.assertEqual(_frame_input_type(frame, self.context, self.signature),
                         self.context["time"])
        self.assertEqual(_frame_output_type(frame, self.context, self.signature), self.omega)

    def test_function_argument_frame_rule(self):
        expr = Apply("sin", Variable("theta"))
        frame = FunctionArgumentFrame(expr)
        self.assertEqual(_frame_input_type(frame, self.context, self.signature), self.angle)
        self.assertEqual(_frame_output_type(frame, self.context, self.signature),
                         QuantityType((0, 0, 0), "Ratio"))

    def test_attempt_frame_rule_includes_exact_declared_effect_set(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        result_type = infer_type(expr, self.context, self.signature)
        self.assertIsInstance(result_type, ResultType)
        frame = AttemptFrame(result_type)
        self.assertEqual(_frame_input_type(frame, self.context, self.signature),
                         result_type.value_type)
        self.assertEqual(_frame_output_type(frame, self.context, self.signature),
                         result_type)
        self.assertEqual(set(result_type.errors), {"DivisionByZero", "NonFiniteResult"})

    def test_match_result_frame_rule(self):
        attempted = Attempt(Divide(Variable("theta"), Variable("time")))
        expr = MatchResult(
            attempted, "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        frame = MatchResultFrame(expr)
        self.assertEqual(_frame_input_type(frame, self.context, self.signature),
                         infer_type(attempted, self.context, self.signature))
        self.assertEqual(_frame_output_type(frame, self.context, self.signature), self.omega)

    def test_restore_context_frame_is_type_preserving(self):
        frame = RestoreContextFrame(dict(self.context), dict(self.environment), self.omega)
        self.assertEqual(_frame_input_type(frame, self.context, self.signature), self.omega)
        self.assertEqual(_frame_output_type(frame, self.context, self.signature), self.omega)

    def test_continuation_composition_matches_adjacent_frame_contracts(self):
        expr = Divide(Variable("theta"), Variable("time"))
        state = machine_start(expr, self.context, self.environment, self.signature)
        state = machine_step(state)
        # The top BinaryLeft frame accepts Angle and produces AngularVelocity.
        top = state.continuation[-1]
        self.assertEqual(_frame_input_type(top, state.context, self.signature), self.angle)
        self.assertEqual(_frame_output_type(top, state.context, self.signature),
                         state.expected_type)

    def test_incompatible_frame_composition_is_rejected_by_machine_judgment(self):
        expr = Divide(Variable("theta"), Variable("time"))
        state = machine_start(expr, self.context, self.environment, self.signature)
        state = machine_step(state)
        wrong_frame = RestoreContextFrame(dict(self.context), dict(self.environment),
                                          QuantityType((0, 0, 1), "Time"))
        malformed = type(state)(
            control=state.control, context=state.context,
            environment=state.environment, signature=state.signature,
            functions=state.functions,
            continuation=(wrong_frame,), expected_type=state.expected_type)
        with self.assertRaises(InterpreterContractError):
            from src.relatica_machine import validate_machine_state
            validate_machine_state(malformed)


    def test_continuation_stack_has_composed_input_output_contract(self):
        expr = Divide(Variable("theta"), Variable("time"))
        state = machine_start(expr, self.context, self.environment, self.signature)
        state = machine_step(state)
        contract = infer_continuation_type(
            state.continuation, state.context, state.signature)
        self.assertEqual(contract.input_type, self.angle)
        self.assertEqual(contract.output_type, self.omega)

    def test_empty_continuation_has_no_intermediate_contract(self):
        self.assertIsNone(infer_continuation_type((), self.context, self.signature))


    def test_attempt_effect_contract_captures_all_admitted_failures(self):
        expr = Attempt(Divide(Variable("theta"), Variable("time")))
        state = machine_start(expr, self.context, self.environment, self.signature)
        state = machine_step(state)
        contract = infer_effect_continuation_type(
            state.continuation, state.context, state.signature)
        self.assertEqual(contract.input_failures,
                         frozenset({"DivisionByZero", "NonFiniteResult"}))
        self.assertEqual(contract.output_failures, frozenset())

    def test_binary_frame_adds_later_operand_and_operator_failures(self):
        expr = Divide(Variable("theta"), Variable("time"))
        frame = BinaryLeftFrame(expr, expr.right)
        from src.relatica_machine import _frame_failure_effect
        effect = _frame_failure_effect(frame, self.context, self.signature)
        self.assertEqual(effect.input_failures, frozenset())
        self.assertEqual(effect.handled_failures, frozenset())
        self.assertEqual(effect.generated_failures,
                         frozenset({"DivisionByZero", "NonFiniteResult"}))

    def test_match_result_exposes_branch_failures_not_captured_scrutinee_failures(self):
        attempted = Attempt(Divide(Variable("theta"), Variable("time")))
        expr = MatchResult(
            attempted, "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        frame = MatchResultFrame(expr)
        from src.relatica_machine import _frame_failure_effect
        effect = _frame_failure_effect(frame, self.context, self.signature)
        self.assertEqual(effect.input_failures, frozenset())
        self.assertEqual(effect.generated_failures, frozenset())

    def test_attempt_consumes_failures_before_outer_continuation(self):
        inner = Attempt(Divide(Variable("theta"), Variable("time")))
        match = MatchResult(
            inner, "omega", Variable("omega"),
            (("DivisionByZero", Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        state = machine_start(match, self.context, self.environment, self.signature)
        state = machine_step(state)
        # The current scrutinee is evaluated under MatchResult; its Attempt
        # captures arithmetic failures before they reach this outer frame.
        contract = infer_effect_continuation_type(
            state.continuation, state.context, state.signature)
        self.assertEqual(contract.output_failures, frozenset())

if __name__ == "__main__":
    unittest.main()

    def _assert_typed_trace(self, expression):
        from src.relatica_machine import (
            MachineDone, MachineFailed, machine_typing_judgment,
            infer_effect_continuation_type,
        )
        state = machine_start(expression, self.context, self.environment, self.signature)
        for _ in range(100):
            if isinstance(state, (MachineDone, MachineFailed)):
                return state
            self.assertTrue(machine_typing_judgment(state))
            if state.continuation:
                # Every intermediate stack must admit a compositional
                # value/effect contract, not merely a final matching value.
                contract = infer_effect_continuation_type(
                    state.continuation, state.context, state.signature)
                self.assertIsNotNone(contract)
            state = machine_step(state)
        self.fail('machine trace did not reach a terminal state')

    def test_effect_contract_survives_binary_success_trace(self):
        from src.relatica_machine import MachineDone
        expression = Divide(Variable('theta'), Variable('time'))
        terminal = self._assert_typed_trace(expression)
        self.assertIsInstance(terminal, MachineDone)

    def test_effect_contract_survives_binary_failure_unwinding(self):
        from src.relatica_machine import MachineFailed
        expression = Divide(Variable('theta'), Literal(0.0, self.context['time']))
        terminal = self._assert_typed_trace(expression)
        self.assertIsInstance(terminal, MachineFailed)
        self.assertEqual(terminal.failure.code, 'DivisionByZero')

    def test_attempt_capture_preserves_effect_contract_through_trace(self):
        from src.relatica_machine import MachineDone
        expression = Attempt(Divide(Variable('theta'), Literal(0.0, self.context['time'])))
        terminal = self._assert_typed_trace(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertFalse(terminal.value.is_success)
        self.assertEqual(terminal.value.error_code, 'DivisionByZero')

    def test_match_result_success_branch_restoration_preserves_contract(self):
        from src.relatica_machine import MachineDone
        attempted = Attempt(Divide(Variable('theta'), Variable('time')))
        expression = MatchResult(
            attempted, 'omega', Variable('omega'),
            (('DivisionByZero', Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        terminal = self._assert_typed_trace(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertEqual(terminal.value.kind, 'AngularVelocity')

    def test_match_result_failure_branch_preserves_contract(self):
        from src.relatica_machine import MachineDone
        attempted = Attempt(Divide(Variable('theta'), Literal(0.0, self.context['time'])))
        expression = MatchResult(
            attempted, 'omega', Variable('omega'),
            (('DivisionByZero', Literal(-1.0, self.omega)),),
            Literal(-2.0, self.omega))
        terminal = self._assert_typed_trace(expression)
        self.assertIsInstance(terminal, MachineDone)
        self.assertEqual(terminal.value.si_value, -1.0)

    def test_function_frame_preserves_effect_contract_through_trace(self):
        from src.relatica_machine import MachineDone
        terminal = self._assert_typed_trace(Apply('sin', Variable('theta')))
        self.assertIsInstance(terminal, MachineDone)