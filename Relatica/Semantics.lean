import Std

namespace Relatica

/-- Semantic quantity kinds are declared identifiers, not a closed enumeration. -/
inductive Ty where
  | quantity (dimension : List Int) (kind : Nat)
  | result (payload : Ty) (errors : List Nat)
  deriving DecidableEq, Repr

abbrev Context := List (Nat × Ty)

/-- Exact rational payloads. A positive denominator excludes invalid numeric
    values at construction time. Equivalent fractions need not be structurally
    equal; use Rational.Equivalent for mathematical equality. -/
structure Rational where
  numerator : Int
  denominator : Nat
  denominator_pos : 0 < denominator
  deriving DecidableEq

instance : Repr Rational where
  reprPrec q _ :=
    repr "(" ++ repr q.numerator ++ repr " / " ++
      repr q.denominator ++ repr ")"

namespace Rational

def ofInt (n : Int) : Rational :=
  ⟨n, 1, by decide⟩

def zero : Rational := ofInt 0
def one : Rational := ofInt 1

def Equivalent (a b : Rational) : Prop :=
  a.numerator * Int.ofNat b.denominator =
    b.numerator * Int.ofNat a.denominator

def add (a b : Rational) : Rational :=
  ⟨a.numerator * Int.ofNat b.denominator +
      b.numerator * Int.ofNat a.denominator,
    a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def multiply (a b : Rational) : Rational :=
  ⟨a.numerator * b.numerator,
    a.denominator * b.denominator,
    Nat.mul_pos a.denominator_pos b.denominator_pos⟩

def negate (a : Rational) : Rational :=
  ⟨-a.numerator, a.denominator, a.denominator_pos⟩

theorem equivalent_refl (q : Rational) : Equivalent q q := by
  simp [Equivalent]

theorem equivalent_symm {a b : Rational} (h : Equivalent a b) :
    Equivalent b a := h.symm

theorem equivalent_trans {a b c : Rational}
    (hab : Equivalent a b) (hbc : Equivalent b c) :
    Equivalent a c := by
  have hb : Int.ofNat b.denominator ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt b.denominator_pos)
  have h1 := congrArg
    (fun z : Int => z * Int.ofNat c.denominator) hab
  have h2 := congrArg
    (fun z : Int => z * Int.ofNat a.denominator) hbc
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    (a.numerator * Int.ofNat c.denominator) *
        Int.ofNat b.denominator
        = (a.numerator * Int.ofNat b.denominator) *
            Int.ofNat c.denominator := by
              simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (b.numerator * Int.ofNat a.denominator) *
          Int.ofNat c.denominator := h1
    _ = (b.numerator * Int.ofNat c.denominator) *
          Int.ofNat a.denominator := by
            simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (c.numerator * Int.ofNat b.denominator) *
          Int.ofNat a.denominator := h2
    _ = (c.numerator * Int.ofNat a.denominator) *
          Int.ofNat b.denominator := by
            simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem add_respects_equivalence
    {a a' b b' : Rational}
    (ha : Equivalent a a') (hb : Equivalent b b') :
    Equivalent (add a b) (add a' b') := by
  change
    (a.numerator * Int.ofNat b.denominator +
      b.numerator * Int.ofNat a.denominator) *
        (Int.ofNat a'.denominator * Int.ofNat b'.denominator) =
    (a'.numerator * Int.ofNat b'.denominator +
      b'.numerator * Int.ofNat a'.denominator) *
        (Int.ofNat a.denominator * Int.ofNat b.denominator)
  calc
    _ =
      (a.numerator * Int.ofNat a'.denominator) *
          (Int.ofNat b.denominator * Int.ofNat b'.denominator) +
      (b.numerator * Int.ofNat b'.denominator) *
          (Int.ofNat a.denominator * Int.ofNat a'.denominator) := by
            simp [Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ =
      (a'.numerator * Int.ofNat a.denominator) *
          (Int.ofNat b.denominator * Int.ofNat b'.denominator) +
      (b'.numerator * Int.ofNat b.denominator) *
          (Int.ofNat a.denominator * Int.ofNat a'.denominator) := by
            rw [ha, hb]
    _ = _ := by
          simp [Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem multiply_respects_equivalence
    {a a' b b' : Rational}
    (ha : Equivalent a a') (hb : Equivalent b b') :
    Equivalent (multiply a b) (multiply a' b') := by
  change
    (a.numerator * b.numerator) *
        (Int.ofNat a'.denominator * Int.ofNat b'.denominator) =
    (a'.numerator * b'.numerator) *
        (Int.ofNat a.denominator * Int.ofNat b.denominator)
  calc
    _ =
      (a.numerator * Int.ofNat a'.denominator) *
        (b.numerator * Int.ofNat b'.denominator) := by
          simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ =
      (a'.numerator * Int.ofNat a.denominator) *
        (b'.numerator * Int.ofNat b.denominator) := by
          rw [ha, hb]
    _ = _ := by
          simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem negate_respects_equivalence
    {a b : Rational} (h : Equivalent a b) :
    Equivalent (negate a) (negate b) := by
  simpa [Equivalent, negate] using congrArg Neg.neg h

theorem zero_add (a : Rational) :
    Equivalent (add zero a) a := by
  simp [Equivalent, add, zero, ofInt, Int.mul_assoc]

theorem add_zero (a : Rational) :
    Equivalent (add a zero) a := by
  simp [Equivalent, add, zero, ofInt, Int.mul_assoc]

theorem one_multiply (a : Rational) :
    Equivalent (multiply one a) a := by
  simp [Equivalent, multiply, one, ofInt, Int.mul_assoc]

theorem multiply_one (a : Rational) :
    Equivalent (multiply a one) a := by
  simp [Equivalent, multiply, one, ofInt, Int.mul_assoc]

/-- Addition is associative up to mathematical rational equivalence. -/
theorem add_assoc (a b c : Rational) :
    Equivalent (add (add a b) c) (add a (add b c)) := by
  simp [Equivalent, add, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Multiplication is associative up to mathematical rational equivalence. -/
theorem multiply_assoc (a b c : Rational) :
    Equivalent (multiply (multiply a b) c)
      (multiply a (multiply b c)) := by
  simp [Equivalent, multiply, Int.mul_assoc]

/-- Addition is commutative up to mathematical rational equivalence. -/
theorem add_comm (a b : Rational) :
    Equivalent (add a b) (add b a) := by
  simp [Equivalent, add, Int.mul_comm, Int.add_comm,
    Int.mul_assoc, Int.mul_left_comm]

/-- Multiplication is commutative up to mathematical rational equivalence. -/
theorem multiply_comm (a b : Rational) :
    Equivalent (multiply a b) (multiply b a) := by
  simp [Equivalent, multiply, Int.mul_comm, Int.mul_assoc]

/-- Multiplication distributes over addition. -/
theorem multiply_add_distrib (a b c : Rational) :
    Equivalent (multiply a (add b c))
      (add (multiply a b) (multiply a c)) := by
  simp [Equivalent, add, multiply, Int.mul_add, Int.add_mul,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Every rational has an additive inverse. -/
theorem add_negate (a : Rational) :
    Equivalent (add a (negate a)) zero := by
  simp [Equivalent, add, negate, zero, ofInt,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- The additive inverse also works on the left. -/
theorem negate_add (a : Rational) :
    Equivalent (add (negate a) a) zero := by
  simpa [add_comm] using add_negate a

/-- A nonzero rational has a reciprocal with positive denominator.
    The sign of the reciprocal is carried by its numerator. -/
def inverse (a : Rational) (h : a.numerator ≠ 0) : Rational :=
  ⟨if a.numerator < 0 then -(Int.ofNat a.denominator)
    else Int.ofNat a.denominator,
    a.numerator.natAbs,
    Int.natAbs_pos.mpr h⟩

theorem add_denominator_positive (a b : Rational) :
    0 < (add a b).denominator := by
  exact (add a b).denominator_pos

theorem multiply_denominator_positive (a b : Rational) :
    0 < (multiply a b).denominator := by
  exact (multiply a b).denominator_pos

theorem negate_denominator_positive (a : Rational) :
    0 < (negate a).denominator := by
  exact (negate a).denominator_pos

end Rational

/-- Result success stores a typed value, allowing Result payloads to be
    quantities or other values. Both alternatives retain the exact error set. -/
inductive Value where
  | quantity (dimension : List Int) (kind : Nat) (payload : Rational)
  | resultSuccess (payloadTy : Ty) (errors : List Nat) (payload : Value)
  | resultFailure (payloadTy : Ty) (errors : List Nat) (code : Nat)
  deriving DecidableEq, Repr

abbrev Environment := List (Nat × Value)

inductive Expr where
  | literal (dimension : List Int) (kind : Nat) (payload : Rational)
  | variable (name : Nat)
  | binary (operator : Nat) (left right : Expr)
  | apply (function : Nat) (argument : Expr)
  | attempt (expression : Expr)
  | matchResult (scrutinee : Expr) (successName : Nat)
      (successBranch failureBranch : Expr)
  deriving DecidableEq, Repr

structure BinarySpec where
  leftTy : Ty
  rightTy : Ty
  resultTy : Ty
  failures : List Nat
  deriving DecidableEq, Repr

structure FunctionSpec where
  inputTy : Ty
  outputTy : Ty
  failures : List Nat
  deriving DecidableEq, Repr

structure Signature where
  binaryRules : Nat → Option BinarySpec
  functionRules : Nat → Option FunctionSpec
  declaredFailures : List Nat

def lookupTy : Context → Nat → Option Ty
  | [], _ => none
  | (name, ty) :: rest, target =>
      if name = target then some ty else lookupTy rest target

def lookupValue : Environment → Nat → Option Value
  | [], _ => none
  | (name, value) :: rest, target =>
      if name = target then some value else lookupValue rest target

def extendContext (Γ : Context) (name : Nat) (ty : Ty) : Context :=
  (name, ty) :: Γ

def extendEnvironment (ρ : Environment) (name : Nat) (value : Value) : Environment :=
  (name, value) :: ρ

def AllDeclared (sig : Signature) (codes : List Nat) : Prop :=
  ∀ code, code ∈ codes → code ∈ sig.declaredFailures

/-- Expression typing carries both its normal result type and failure effects. -/
inductive HasType (Γ : Context) (sig : Signature) : Expr → Ty → List Nat → Prop where
  | literal (dimension : List Int) (kind : Nat) (payload : Rational) :
      HasType Γ sig (.literal dimension kind payload)
        (.quantity dimension kind) []
  | variable (name : Nat) (ty : Ty) :
      lookupTy Γ name = some ty →
      HasType Γ sig (.variable name) ty []
  | binary (operator : Nat) (left right : Expr) (spec : BinarySpec)
      (leftEffects rightEffects : List Nat) :
      sig.binaryRules operator = some spec →
      HasType Γ sig left spec.leftTy leftEffects →
      HasType Γ sig right spec.rightTy rightEffects →
      AllDeclared sig spec.failures →
      HasType Γ sig (.binary operator left right) spec.resultTy
        (leftEffects ++ rightEffects ++ spec.failures)
  | apply (function : Nat) (argument : Expr) (spec : FunctionSpec)
      (argumentEffects : List Nat) :
      sig.functionRules function = some spec →
      HasType Γ sig argument spec.inputTy argumentEffects →
      AllDeclared sig spec.failures →
      HasType Γ sig (.apply function argument) spec.outputTy
        (argumentEffects ++ spec.failures)
  | attempt (expression : Expr) (payloadTy : Ty) (effects : List Nat) :
      HasType Γ sig expression payloadTy effects →
      AllDeclared sig effects →
      HasType Γ sig (.attempt expression) (.result payloadTy effects) []
  | matchResult (scrutinee : Expr) (successName : Nat)
      (successBranch failureBranch : Expr) (payloadTy resultTy : Ty)
      (scrutineeErrors scrutineeEffects successEffects failureEffects : List Nat) :
      HasType Γ sig scrutinee (.result payloadTy scrutineeErrors) scrutineeEffects →
      AllDeclared sig scrutineeErrors →
      HasType (extendContext Γ successName payloadTy) sig
        successBranch resultTy successEffects →
      HasType Γ sig failureBranch resultTy failureEffects →
      HasType Γ sig
        (.matchResult scrutinee successName successBranch failureBranch)
        resultTy (scrutineeEffects ++ successEffects ++ failureEffects)

/-- Runtime values carry an explicit semantic type. Result alternatives retain
    the payload type and the declared error-code set. -/
inductive ValueHasType (sig : Signature) : Value → Ty → Prop where
  | quantity (dimension : List Int) (kind : Nat) (payload : Rational) :
      ValueHasType sig (.quantity dimension kind payload)
        (.quantity dimension kind)
  | resultSuccess (payloadTy : Ty) (errors : List Nat) (payload : Value) :
      ValueHasType sig payload payloadTy →
      AllDeclared sig errors →
      ValueHasType sig (.resultSuccess payloadTy errors payload)
        (.result payloadTy errors)
  | resultFailure (payloadTy : Ty) (errors : List Nat) (code : Nat) :
      code ∈ errors →
      AllDeclared sig errors →
      ValueHasType sig (.resultFailure payloadTy errors code)
        (.result payloadTy errors)

/-- Runtime environments must agree pointwise with their static contexts. -/
inductive EnvironmentHasTypes (sig : Signature) :
    Context → Environment → Prop where
  | nil : EnvironmentHasTypes sig [] []
  | cons (name : Nat) (ty : Ty) (value : Value)
      (Γ : Context) (ρ : Environment) :
      ValueHasType sig value ty →
      EnvironmentHasTypes sig Γ ρ →
      EnvironmentHasTypes sig ((name, ty) :: Γ) ((name, value) :: ρ)

/-- The continuation frame vocabulary mirrors the executable machine. -/
inductive FrameKind where
  | binaryLeft
  | binaryRight
  | functionArgument
  | attempt
  | matchResult
  | restoreContext
  deriving DecidableEq, Repr

structure Frame where
  kind : FrameKind
  inputTy : Ty
  outputTy : Ty
  inputFailures : List Nat
  handledFailures : List Nat
  generatedFailures : List Nat
  deriving DecidableEq, Repr

/-- Effect transformation: handled failures become Result data; generated
    failures are added by the frame's pending computation. -/
def escapeEffects (incoming handled generated : List Nat) : List Nat :=
  (incoming.filter (fun code => !(handled.contains code))) ++ generated

/-- A frame contract is admissible only when it handles declared incoming
    failures and generates only signature-declared failures. Each constructor
    names the corresponding continuation role explicitly. -/
inductive FrameHasContract (sig : Signature) : Frame → Prop where
  | binaryLeft (f : Frame) :
      f.kind = .binaryLeft →
      AllDeclared sig f.inputFailures →
      AllDeclared sig f.generatedFailures →
      FrameHasContract sig f
  | binaryRight (f : Frame) :
      f.kind = .binaryRight →
      AllDeclared sig f.inputFailures →
      AllDeclared sig f.generatedFailures →
      FrameHasContract sig f
  | functionArgument (f : Frame) :
      f.kind = .functionArgument →
      AllDeclared sig f.inputFailures →
      AllDeclared sig f.generatedFailures →
      FrameHasContract sig f
  | attempt (f : Frame) :
      f.kind = .attempt →
      f.handledFailures = f.inputFailures →
      f.generatedFailures = [] →
      AllDeclared sig f.inputFailures →
      FrameHasContract sig f
  | matchResult (f : Frame) :
      f.kind = .matchResult →
      f.handledFailures = [] →
      AllDeclared sig f.inputFailures →
      AllDeclared sig f.generatedFailures →
      FrameHasContract sig f
  | restoreContext (f : Frame) :
      f.kind = .restoreContext →
      f.handledFailures = [] →
      f.generatedFailures = [] →
      AllDeclared sig f.inputFailures →
      FrameHasContract sig f

/-- A stack is stored outermost-to-innermost: the last frame receives control
    first. Its input/output types and effects compose from inner to outer. -/
inductive ContinuationHasContract (sig : Signature) :
    List Frame → Ty → Ty → List Nat → List Nat → Prop where
  | empty (ty : Ty) (effects : List Nat) :
      ContinuationHasContract sig [] ty ty effects effects
  | compose (outer : Frame) (inner : List Frame)
      (inputTy middleTy outputTy : Ty)
      (inputEffects middleEffects outputEffects : List Nat) :
      FrameHasContract sig outer →
      ContinuationHasContract sig inner inputTy middleTy
        inputEffects middleEffects →
      outer.inputTy = middleTy →
      outer.outputTy = outputTy →
      outer.inputFailures = middleEffects →
      escapeEffects middleEffects outer.handledFailures
        outer.generatedFailures = outputEffects →
      ContinuationHasContract sig (outer :: inner) inputTy outputTy
        inputEffects outputEffects

inductive Control where
  | expression (expression : Expr)
  | value (value : Value)
  | failure (code : Nat)
  deriving DecidableEq, Repr

inductive ControlHasType (Γ : Context) (sig : Signature) :
    Control → Ty → List Nat → Prop where
  | expression (e : Expr) (ty : Ty) (effects : List Nat) :
      HasType Γ sig e ty effects →
      ControlHasType Γ sig (.expression e) ty effects
  | value (v : Value) (ty : Ty) :
      ValueHasType sig v ty →
      ControlHasType Γ sig (.value v) ty []
  | failure (code : Nat) (ty : Ty) (effects : List Nat) :
      code ∈ effects →
      code ∈ sig.declaredFailures →
      ControlHasType Γ sig (.failure code) ty [code]

structure RunningConfig where
  control : Control
  context : Context
  environment : Environment
  continuation : List Frame
  expectedTy : Ty
  escapingFailures : List Nat

inductive MachineState where
  | running (config : RunningConfig)
  | done (value : Value)
  | failed (code : Nat)
  deriving Repr

/-- Combined configuration judgment: environment consistency, typed control,
    composable continuation, expected final type, and bounded escaping effects. -/
inductive ConfigurationWellFormed (sig : Signature) :
    RunningConfig → Prop where
  | intro (config : RunningConfig) (activeTy : Ty)
      (activeEffects finalEffects : List Nat) :
      EnvironmentHasTypes sig config.context config.environment →
      ControlHasType config.context sig config.control activeTy activeEffects →
      ContinuationHasContract sig config.continuation activeTy
        config.expectedTy activeEffects finalEffects →
      AllDeclared sig config.escapingFailures →
      (∀ code, code ∈ finalEffects → code ∈ config.escapingFailures) →
      ConfigurationWellFormed sig config

/-- Terminal typing is a separate judgment from running-configuration typing. -/
inductive TerminalHasType (sig : Signature) :
    Ty → List Nat → MachineState → Prop where
  | success (expectedTy : Ty) (effects : List Nat) (value : Value) :
      ValueHasType sig value expectedTy →
      TerminalHasType sig expectedTy effects (.done value)
  | failure (expectedTy : Ty) (effects : List Nat) (code : Nat) :
      code ∈ effects →
      code ∈ sig.declaredFailures →
      TerminalHasType sig expectedTy effects (.failed code)

/-- State typing distinguishes running configurations from typed terminals. -/
inductive StateWellFormed (sig : Signature) :
    Ty → List Nat → MachineState → Prop where
  | running (config : RunningConfig) :
      ConfigurationWellFormed sig config →
      StateWellFormed sig config.expectedTy config.escapingFailures
        (.running config)
  | terminal (expectedTy : Ty) (effects : List Nat) (state : MachineState) :
      TerminalHasType sig expectedTy effects state →
      StateWellFormed sig expectedTy effects state

/-- The first operational kernel makes terminal delivery explicit. The full
    expression/frame transition relation is the next extension of this file. -/
inductive MachineStep (sig : Signature) :
    MachineState → MachineState → Prop where
  | deliverValue (config : RunningConfig) (value : Value) :
      config.continuation = [] →
      config.control = .value value →
      ValueHasType sig value config.expectedTy →
      MachineStep sig (.running config) (.done value)
  | deliverFailure (config : RunningConfig) (code : Nat) :
      config.continuation = [] →
      config.control = .failure code →
      code ∈ config.escapingFailures →
      code ∈ sig.declaredFailures →
      MachineStep sig (.running config) (.failed code)
  | doneAbsorbs (value : Value) :
      MachineStep sig (.done value) (.done value)
  | failedAbsorbs (code : Nat) :
      MachineStep sig (.failed code) (.failed code)

/-- Every terminally well-formed value is accepted by its terminal judgment. -/
theorem terminal_success_typed
    (sig : Signature) (ty : Ty) (effects : List Nat) (value : Value)
    (h : ValueHasType sig value ty) :
    TerminalHasType sig ty effects (.done value) :=
  TerminalHasType.success ty effects value h

/-- Every terminal failure is bounded by the declared escaping effect set. -/
theorem terminal_failure_typed
    (sig : Signature) (ty : Ty) (effects : List Nat) (code : Nat)
    (hEffect : code ∈ effects)
    (hDeclared : code ∈ sig.declaredFailures) :
    TerminalHasType sig ty effects (.failed code) :=
  TerminalHasType.failure ty effects code hEffect hDeclared


/-- Distinct fraction encodings can denote the same mathematical rational. -/
theorem rational_equivalent_one_half_two_fourths :
    Rational.Equivalent
      ⟨1, 2, by decide⟩
      ⟨2, 4, by decide⟩ := by
  decide

/-- Exact rational addition agrees with cross-multiplied mathematical equality. -/
theorem rational_add_one_and_one :
    Rational.Equivalent
      (Rational.add (Rational.ofInt 1) (Rational.ofInt 1))
      (Rational.ofInt 2) := by
  decide

/-- Exact rational multiplication agrees with cross-multiplied equality. -/
theorem rational_multiply_two_and_three :
    Rational.Equivalent
      (Rational.multiply (Rational.ofInt 2) (Rational.ofInt 3))
      (Rational.ofInt 6) := by
  decide

/-- A minimal signature used to exercise nested typed Result values. -/
def rationalTestSignature : Signature where
  binaryRules := fun _ => none
  functionRules := fun _ => none
  declaredFailures := [7, 9]

/-- Result success must contain a value of its declared payload type and keeps
    the precise error set in the resulting type. -/
theorem nested_result_success_typed :
    ValueHasType rationalTestSignature
      (.resultSuccess (.quantity [] 42) [7, 9]
        (.quantity [] 42 (Rational.ofInt 3)))
      (.result (.quantity [] 42) [7, 9]) := by
  apply ValueHasType.resultSuccess
  · exact ValueHasType.quantity [] 42 (Rational.ofInt 3)
  · intro code h
    simp at h
    rcases h with h | h
    · subst code
      simp [rationalTestSignature]
    · subst code
      simp [rationalTestSignature]

/-- A failure code outside the exact Result error set is rejected by the
    constructor premises, even if it is globally declared. -/
theorem result_failure_requires_membership
    (payloadTy : Ty) (errors : List Nat) (code : Nat)
    (hNotMember : code ∉ errors) :
    ¬ ValueHasType rationalTestSignature
      (.resultFailure payloadTy errors code) (.result payloadTy errors) := by
  intro h
  cases h with
  | resultFailure _ _ _ hMember _ =>
      exact hNotMember hMember


end Relatica
