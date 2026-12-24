"""Shared public result types for every Relatica evaluation strategy."""
from __future__ import annotations
from dataclasses import dataclass
from typing import Generic, TypeVar

T = TypeVar("T")

@dataclass(frozen=True)
class FailureValue:
    code: str
    message: str

@dataclass(frozen=True)
class EvaluationResult(Generic[T]):
    """Exactly one successful value or one declared language failure."""
    value: T | None = None
    failure: FailureValue | None = None

    def __post_init__(self) -> None:
        if (self.value is None) == (self.failure is None):
            raise ValueError("EvaluationResult must contain exactly one of value or failure.")

    @property
    def is_success(self) -> bool:
        return self.failure is None

    @classmethod
    def success(cls, value: T) -> "EvaluationResult[T]":
        return cls(value=value)

    @classmethod
    def failed(cls, code: str, message: str) -> "EvaluationResult[T]":
        return cls(failure=FailureValue(code, message))

@dataclass(frozen=True)
class ResultValue:
    """A language-level Result value produced by Attempt."""
    value: object | None = None
    error_code: str | None = None
    message: str | None = None

    @property
    def is_success(self) -> bool:
        return self.error_code is None
