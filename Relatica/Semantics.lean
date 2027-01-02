import Mathlib

namespace Relatica

/-- Semantic quantity kinds are declared identifiers, not a closed enumeration. -/
inductive Ty where
  | quantity (dimension : List Int) (kind : Nat)
  | result (payload : Ty) (errors : List Nat)
  deriving DecidableEq, Repr

abbrev Context := List (Nat × Ty)

/-- Canonical exact rational values are backed by Mathlib's field `Rat`.
    This removes representational ambiguity from arithmetic while preserving
    Rational as Relatica's public numeric wrapper. -/
structure Rational where
  value : Rat
  deriving DecidableEq, Repr

namespace Rational

def ofInt (n : Int) : Rational := ⟨n⟩
def zero : Rational := ⟨0⟩
def one : Rational := ⟨1⟩

/-- Equality in the canonical rational field. -/
def Equivalent (a b : Rational) : Prop := a.value = b.value

def add (a b : Rational) : Rational := ⟨a.value + b.value⟩
def multiply (a b : Rational) : Rational := ⟨a.value * b.value⟩
def negate (a : Rational) : Rational := ⟨-a.value⟩
def subtract (a b : Rational) : Rational := ⟨a.value - b.value⟩
def divide (a b : Rational) (h : b.value ≠ 0) : Rational :=
  ⟨a.value / b.value⟩

/-- Reciprocal is defined only with evidence that the value is nonzero. -/
def inverse (a : Rational) (h : a.value ≠ 0) : Rational :=
  ⟨a.value⁻¹⟩

theorem equivalent_refl (a : Rational) : Equivalent a a := rfl

theorem equivalent_symm {a b : Rational} (h : Equivalent a b) :
    Equivalent b a := h.symm

theorem equivalent_trans {a b c : Rational}
    (hab : Equivalent a b) (hbc : Equivalent b c) :
    Equivalent a c := hab.trans hbc

theorem add_respects_equivalence
    {a a' b b' : Rational}
    (ha : Equivalent a a') (hb : Equivalent b b') :
    Equivalent (add a b) (add a' b') := by
  simp [Equivalent, add, ha, hb]

theorem multiply_respects_equivalence
    {a a' b b' : Rational}
    (ha : Equivalent a a') (hb : Equivalent b b') :
    Equivalent (multiply a b) (multiply a' b') := by
  simp [Equivalent, multiply, ha, hb]

theorem negate_respects_equivalence
    {a b : Rational} (h : Equivalent a b) :
    Equivalent (negate a) (negate b) := by
  simp [Equivalent, negate, h]

theorem zero_add (a : Rational) :
    Equivalent (add zero a) a := by
  simp [Equivalent, add, zero]

theorem add_zero (a : Rational) :
    Equivalent (add a zero) a := by
  simp [Equivalent, add, zero]

theorem one_multiply (a : Rational) :
    Equivalent (multiply one a) a := by
  simp [Equivalent, multiply, one]

theorem multiply_one (a : Rational) :
    Equivalent (multiply a one) a := by
  simp [Equivalent, multiply, one]

theorem add_assoc (a b c : Rational) :
    Equivalent (add (add a b) c) (add a (add b c)) := by
  change (a.value + b.value) + c.value =
    a.value + (b.value + c.value)
  exact _root_.add_assoc _ _ _

theorem multiply_assoc (a b c : Rational) :
    Equivalent (multiply (multiply a b) c)
      (multiply a (multiply b c)) := by
  change (a.value * b.value) * c.value =
    a.value * (b.value * c.value)
  exact _root_.mul_assoc _ _ _

theorem add_comm (a b : Rational) :
    Equivalent (add a b) (add b a) := by
  change a.value + b.value = b.value + a.value
  exact _root_.add_comm _ _

theorem multiply_comm (a b : Rational) :
    Equivalent (multiply a b) (multiply b a) := by
  change a.value * b.value = b.value * a.value
  exact _root_.mul_comm _ _

theorem multiply_add_distrib (a b c : Rational) :
    Equivalent (multiply a (add b c))
      (add (multiply a b) (multiply a c)) := by
  change a.value * (b.value + c.value) =
    a.value * b.value + a.value * c.value
  exact _root_.mul_add _ _ _

theorem add_negate (a : Rational) :
    Equivalent (add a (negate a)) zero := by
  change a.value + -a.value = 0
  exact add_neg_cancel a.value

theorem negate_add (a : Rational) :
    Equivalent (add (negate a) a) zero := by
  change -a.value + a.value = 0
  exact neg_add_cancel a.value

theorem multiply_inverse (a : Rational) (h : a.value ≠ 0) :
    Equivalent (multiply a (inverse a h)) one := by
  change a.value * a.value⁻¹ = 1
  exact mul_inv_cancel₀ h

theorem inverse_multiply (a : Rational) (h : a.value ≠ 0) :
    Equivalent (multiply (inverse a h) a) one := by
  change a.value⁻¹ * a.value = 1
  exact inv_mul_cancel₀ h

theorem zero_ne_one : ¬ Equivalent zero one := by
  simp [Equivalent, zero, one]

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

/-- Dimension behavior for a quantity operator. -/
inductive DimensionRule where
  | preserve
  | multiply
  | divide
  deriving DecidableEq, Repr

/-- Semantic-kind policy is separate from dimensional arithmetic. A
    declared mapping supports domain-specific transformations (including
    affine quantity rules); sameKind is a reusable homogeneous policy;
    distinctOperands requires different operand kinds. -/
inductive SemanticKindPolicy where
  | declaredMapping
  | sameKind
  | distinctOperands
  deriving DecidableEq, Repr

def semanticKindsAllowed (policy : SemanticKindPolicy)
    (leftKind rightKind resultKind : Nat) : Prop :=
  match policy with
  | .declaredMapping => True
  | .sameKind => leftKind = rightKind ∧ rightKind = resultKind
  | .distinctOperands => leftKind ≠ rightKind

/-- A signature declares which semantic kinds an operator accepts and
    produces, independently of its dimension calculation. -/
structure QuantityOperatorSpec where
  leftKind : Nat
  rightKind : Nat
  resultKind : Nat
  semanticPolicy : SemanticKindPolicy
  dimensionRule : DimensionRule
  deriving DecidableEq, Repr

/-- Combine equal-length exponent vectors componentwise. -/
def combineDimensionVectors (subtract : Bool) :
    List Int → List Int → Option (List Int)
  | [], [] => some []
  | left :: leftRest, right :: rightRest => do
      let rest ← combineDimensionVectors subtract leftRest rightRest
      let head := if subtract then left - right else left + right
      pure (head :: rest)
  | _, _ => none

/-- Apply the dimensional behavior declared for an operator. -/
def applyDimensionRule (rule : DimensionRule)
    (left right : List Int) : Option (List Int) :=
  match rule with
  | .preserve => if left = right then some left else none
  | .multiply => combineDimensionVectors false left right
  | .divide => combineDimensionVectors true left right

structure FunctionSpec where
  inputTy : Ty
  outputTy : Ty
  failures : List Nat
  deriving DecidableEq, Repr

/-- A semantic quantity kind is declared by a signature and fixes its
    dimension vector. The identifier remains open-ended: signatures may add
    kinds without changing Relatica's core syntax. -/
structure QuantityKindSpec where
  dimension : List Int
  deriving DecidableEq, Repr

/-- Unit modes distinguish ordinary linear quantities, absolute affine
    points, and affine differences. Differences scale but never translate. -/
inductive UnitMode where
  | linear
  | affinePoint
  | affineDelta
  deriving DecidableEq, Repr

/-- A unit maps a displayed magnitude to a canonical magnitude by
    canonical = displayed * scale + offset. Scale must be nonzero. -/
structure UnitSpec where
  semanticKind : Nat
  mode : UnitMode
  scale : Rational
  offset : Rational
  scaleNonzero : scale.value ≠ 0

structure Signature where
  dimensionArity : Nat
  quantityKinds : Nat → Option QuantityKindSpec
  units : Nat → Option UnitSpec
  /-- Each semantic-kind/mode family may designate one canonical unit. -/
  canonicalUnits : Nat → UnitMode → Option Nat
  quantityOperators : Nat → Option QuantityOperatorSpec
  binaryRules : Nat → Option BinarySpec
  functionRules : Nat → Option FunctionSpec
  declaredFailures : List Nat

/-- Dimension vectors must use the signature's declared basis arity. -/
def DimensionWellFormed (sig : Signature) (dimension : List Int) : Prop :=
  dimension.length = sig.dimensionArity

/-- A quantity is well formed exactly when its semantic kind is declared,
    its dimension vector has the signature's arity, and that vector agrees
    with the dimension fixed by the kind declaration. Its magnitude is an
    exact rational, so it is already a valid finite mathematical value. -/
inductive QuantityWellFormed (sig : Signature) :
    Rational → List Int → Nat → Prop where
  | declared (magnitude : Rational) (dimension : List Int) (kind : Nat)
      (spec : QuantityKindSpec) :
      sig.quantityKinds kind = some spec →
      DimensionWellFormed sig dimension →
      spec.dimension = dimension →
      QuantityWellFormed sig magnitude dimension kind

/-- Only absolute affine points carry an origin offset. Linear values
    and affine differences are translated by zero. -/
def effectiveUnitOffset (unit : UnitSpec) : Rat :=
  match unit.mode with
  | .affinePoint => unit.offset.value
  | .linear => 0
  | .affineDelta => 0

/-- Convert a magnitude using exact rational arithmetic:
    (magnitude * source scale + source offset - target offset) / target scale.
    Offsets are active only for absolute affine points. -/
def convertMagnitude (source target : UnitSpec) (magnitude : Rational) : Rational :=
  ⟨(magnitude.value * source.scale.value +
      effectiveUnitOffset source - effectiveUnitOffset target) /
      target.scale.value⟩

/-- Converting a unit to itself is the identity transformation. -/
theorem convertMagnitude_identity (unit : UnitSpec) (magnitude : Rational) :
    convertMagnitude unit unit magnitude = magnitude := by
  unfold convertMagnitude
  have hscale : unit.scale.value ≠ 0 := unit.scaleNonzero
  field_simp
  <;> ring

/-- A conversion followed by its inverse recovers the original exact value.
    The source and target must share the same unit mode. -/
theorem convertMagnitude_roundTrip
    (source target : UnitSpec) (magnitude : Rational)
    (hMode : source.mode = target.mode) :
    convertMagnitude target source
      (convertMagnitude source target magnitude) = magnitude := by
  cases hMode
  cases source.mode <;>
    simp [convertMagnitude, effectiveUnitOffset] <;>
    field_simp [source.scaleNonzero, target.scaleNonzero] <;> ring

/-- Conversion is compositional: A → B → C equals direct A → C,
    provided all three units have the same affine/linear mode. -/
theorem convertMagnitude_compose
    (a b c : UnitSpec) (magnitude : Rational)
    (hab : a.mode = b.mode) (hbc : b.mode = c.mode) :
    convertMagnitude b c (convertMagnitude a b magnitude) =
      convertMagnitude a c magnitude := by
  cases hab
  cases hbc
  cases a.mode <;>
    simp [convertMagnitude, effectiveUnitOffset] <;>
    field_simp [a.scaleNonzero, b.scaleNonzero, c.scaleNonzero] <;> ring

/-- Units are convertible only when their semantic kind and mode agree,
    both units are declared, and their kind has a declared dimension. -/
inductive UnitConversionCompatible (sig : Signature) (sourceId targetId : Nat) : Prop where
  | declared (source target : UnitSpec) (kindSpec : QuantityKindSpec) :
      sig.units sourceId = some source →
      sig.units targetId = some target →
      source.semanticKind = target.semanticKind →
      source.mode = target.mode →
      sig.quantityKinds source.semanticKind = some kindSpec →
      source.scaleNonzero →
      target.scaleNonzero →
      UnitConversionCompatible sig sourceId targetId

/-- Normalize a displayed magnitude into a designated canonical unit. -/
def normalizeMagnitude (source canonical : UnitSpec)
    (magnitude : Rational) : Rational :=
  convertMagnitude source canonical magnitude

/-- A canonical unit is a declared unit selected by the signature for a
    semantic kind and unit mode. Its kind must itself be declared. -/
inductive CanonicalUnitDeclared (sig : Signature)
    (kind : Nat) (mode : UnitMode) (unitId : Nat) : Prop where
  | declared (unit kindSpec : UnitSpec) (quantitySpec : QuantityKindSpec) :
      sig.canonicalUnits kind mode = some unitId →
      sig.units unitId = some unit →
      unit.semanticKind = kind →
      unit.mode = mode →
      sig.quantityKinds kind = some quantitySpec →
      unit.scaleNonzero →
      CanonicalUnitDeclared sig kind mode unitId

/-- Canonical quantity values retain semantic identity and dimension while
    storing their magnitude in the signature's designated canonical unit. -/
structure CanonicalQuantity where
  magnitude : Rational
  dimension : List Int
  semanticKind : Nat
  mode : UnitMode
  canonicalUnitId : Nat
  deriving DecidableEq, Repr

/-- Normalize a quantity's magnitude while retaining its kind and dimension. -/
def normalizeQuantity (source canonical : UnitSpec)
    (canonicalUnitId : Nat) (dimension : List Int) (magnitude : Rational)
    (hKind : source.semanticKind = canonical.semanticKind)
    : CanonicalQuantity where
  magnitude := normalizeMagnitude source canonical magnitude
  dimension := dimension
  semanticKind := source.semanticKind
  mode := source.mode
  canonicalUnitId := canonicalUnitId

theorem normalizeQuantity_preserves_semantic_kind
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (magnitude : Rational)
    (hKind : source.semanticKind = canonical.semanticKind) :
    (normalizeQuantity source canonical unitId dimension magnitude hKind).semanticKind =
      source.semanticKind := rfl

theorem normalizeQuantity_preserves_dimension
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (magnitude : Rational)
    (hKind : source.semanticKind = canonical.semanticKind) :
    (normalizeQuantity source canonical unitId dimension magnitude hKind).dimension =
      dimension := rfl

/-- Canonical quantities are semantically equivalent when their exact
    normalized magnitudes, dimensions, semantic kinds, unit modes, and
    canonical-unit identities agree. -/
def CanonicalQuantityEquivalent (a b : CanonicalQuantity) : Prop :=
  a.magnitude = b.magnitude ∧
  a.dimension = b.dimension ∧
  a.semanticKind = b.semanticKind ∧
  a.mode = b.mode ∧
  a.canonicalUnitId = b.canonicalUnitId

theorem canonicalQuantityEquivalent_refl (a : CanonicalQuantity) :
    CanonicalQuantityEquivalent a a := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem canonicalQuantityEquivalent_symm {a b : CanonicalQuantity}
    (h : CanonicalQuantityEquivalent a b) :
    CanonicalQuantityEquivalent b a := by
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm,
    h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem canonicalQuantityEquivalent_trans
    {a b c : CanonicalQuantity}
    (hab : CanonicalQuantityEquivalent a b)
    (hbc : CanonicalQuantityEquivalent b c) :
    CanonicalQuantityEquivalent a c := by
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
    hab.2.2.1.trans hbc.2.2.1,
    hab.2.2.2.1.trans hbc.2.2.2.1,
    hab.2.2.2.2.trans hbc.2.2.2.2⟩

/-- Semantic equivalence classes of normalized quantities form a setoid. -/
def canonicalQuantitySetoid : Setoid CanonicalQuantity where
  r := CanonicalQuantityEquivalent
  iseqv := ⟨canonicalQuantityEquivalent_refl,
    canonicalQuantityEquivalent_symm, canonicalQuantityEquivalent_trans⟩

/-- Equivalent canonical quantities have identical exact normalized
    magnitudes, so clients may safely compare these magnitudes directly. -/
theorem canonical_equivalence_implies_equal_magnitude
    {a b : CanonicalQuantity}
    (h : CanonicalQuantityEquivalent a b) :
    a.magnitude = b.magnitude := h.1

/-- Equality of all canonical fields is sufficient for semantic equivalence. -/
theorem canonical_quantity_ext
    (a b : CanonicalQuantity)
    (hMagnitude : a.magnitude = b.magnitude)
    (hDimension : a.dimension = b.dimension)
    (hKind : a.semanticKind = b.semanticKind)
    (hMode : a.mode = b.mode)
    (hUnit : a.canonicalUnitId = b.canonicalUnitId) :
    CanonicalQuantityEquivalent a b :=
  ⟨hMagnitude, hDimension, hKind, hMode, hUnit⟩

/-- Canonical quantities are comparable only when their semantic
    dimensions, kinds, unit modes, and canonical unit identities agree. -/
def CanonicalQuantitiesComparable (a b : CanonicalQuantity) : Prop :=
  a.dimension = b.dimension ∧
  a.semanticKind = b.semanticKind ∧
  a.mode = b.mode ∧
  a.canonicalUnitId = b.canonicalUnitId

/-- Strict ordering is defined only within one canonical semantic family. -/
def CanonicalQuantityLT (a b : CanonicalQuantity) : Prop :=
  CanonicalQuantitiesComparable a b ∧ a.magnitude.value < b.magnitude.value

theorem canonicalQuantityLT_irrefl (a : CanonicalQuantity) :
    ¬ CanonicalQuantityLT a a := by
  intro h
  exact (lt_irrefl a.magnitude.value) h.2

theorem canonicalQuantityLT_trans
    {a b c : CanonicalQuantity}
    (hab : CanonicalQuantityLT a b)
    (hbc : CanonicalQuantityLT b c) :
    CanonicalQuantityLT a c := by
  refine ⟨?_, lt_trans hab.2 hbc.2⟩
  exact ⟨hab.1.1.trans hbc.1.1,
    hab.1.2.1.trans hbc.1.2.1,
    hab.1.2.2.1.trans hbc.1.2.2.1,
    hab.1.2.2.2.trans hbc.1.2.2.2⟩

/-- For positive source and target scales, conversion preserves strict
    order. The affine offsets cancel in the difference. -/
theorem convertMagnitude_strictMono
    (source target : UnitSpec) (x y : Rational)
    (hSourcePositive : 0 < source.scale.value)
    (hTargetPositive : 0 < target.scale.value)
    (hxy : x.value < y.value) :
    (convertMagnitude source target x).value <
      (convertMagnitude source target y).value := by
  unfold convertMagnitude
  have hmul : x.value * source.scale.value <
      y.value * source.scale.value :=
    mul_lt_mul_of_pos_right hxy hSourcePositive
  have hdiv :
      (x.value * source.scale.value +
        effectiveUnitOffset source - effectiveUnitOffset target) /
          target.scale.value <
      (y.value * source.scale.value +
        effectiveUnitOffset source - effectiveUnitOffset target) /
          target.scale.value := by
    exact (div_lt_div_iff_of_pos_right hTargetPositive).2 (by
      nlinarith)
  exact hdiv

/-- Normalization into a positive-scale canonical unit preserves strict
    ordering of magnitudes. -/
theorem normalizeMagnitude_strictMono
    (source canonical : UnitSpec) (x y : Rational)
    (hSourcePositive : 0 < source.scale.value)
    (hCanonicalPositive : 0 < canonical.scale.value)
    (hxy : x.value < y.value) :
    (normalizeMagnitude source canonical x).value <
      (normalizeMagnitude source canonical y).value :=
  convertMagnitude_strictMono source canonical x y
    hSourcePositive hCanonicalPositive hxy

/-- Normalized ordering is reflected as well as preserved: positive-scale
    conversion is strictly monotone and therefore order-reflecting. -/
theorem normalizeMagnitude_orderEmbedding
    (source canonical : UnitSpec)
    (hSourcePositive : 0 < source.scale.value)
    (hCanonicalPositive : 0 < canonical.scale.value) :
    ∀ x y : Rational,
      ((normalizeMagnitude source canonical x).value <
        (normalizeMagnitude source canonical y).value) ↔
      x.value < y.value := by
  intro x y
  constructor
  · intro h
    by_contra hnot
    have hreverse : y.value ≤ x.value := le_of_not_gt hnot
    rcases lt_or_eq_of_le hreverse with hlt | heq
    · have := normalizeMagnitude_strictMono source canonical y x
        hSourcePositive hCanonicalPositive hlt
      exact (not_lt_of_ge (le_of_lt h)) this
    · subst y
      exact (lt_irrefl _) h
  · exact normalizeMagnitude_strictMono source canonical x y
      hSourcePositive hCanonicalPositive

/-- Equality of canonical magnitudes and matching semantic metadata gives
    a valid non-strict comparison in both directions. -/
theorem canonicalQuantityEquivalent_comparison
    {a b : CanonicalQuantity}
    (h : CanonicalQuantityEquivalent a b) :
    CanonicalQuantitiesComparable a b ∧
      a.magnitude.value = b.magnitude.value := by
  exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    congrArg Rational.value h.1⟩

/-- Normalizing a value already expressed in the canonical unit is identity. -/
theorem normalizeMagnitude_identity (canonical : UnitSpec) (x : Rational) :
    normalizeMagnitude canonical canonical x = x :=
  convertMagnitude_identity canonical x

/-- Normalization is independent of the chosen intermediate representation:
    convert A → B, then normalize B → C, equals normalize A → C. -/
theorem normalizeMagnitude_invariant
    (a b canonical : UnitSpec) (x : Rational)
    (hab : UnitFamilyEquivalent a b)
    (hbc : UnitFamilyEquivalent b canonical) :
    normalizeMagnitude b canonical (convertMagnitude a b x) =
      normalizeMagnitude a canonical x := by
  exact convertMagnitude_compose a b canonical x hab.2 hbc.2

/-- Two unit declarations are in the same conversion family when they
    share a semantic kind and conversion mode. The kind declaration in a
    signature fixes the physical dimension. -/
def UnitFamilyEquivalent (a b : UnitSpec) : Prop :=
  a.semanticKind = b.semanticKind ∧ a.mode = b.mode


/-- A source representation records a displayed magnitude together with
    the unit in which it is expressed. The canonical target is supplied
    when defining normalization equivalence. -/
structure SourceQuantityRepresentation where
  sourceUnit : UnitSpec
  displayedMagnitude : Rational

/-- Two source representations are normalization-equivalent relative to a
    canonical target when they belong to the same semantic unit family and
    normalize to exactly the same rational magnitude. -/
def NormalizationEquivalent
    (canonical : UnitSpec)
    (a b : SourceQuantityRepresentation) : Prop :=
  UnitFamilyEquivalent a.sourceUnit b.sourceUnit ∧
  normalizeMagnitude a.sourceUnit canonical a.displayedMagnitude =
    normalizeMagnitude b.sourceUnit canonical b.displayedMagnitude

theorem normalizationEquivalent_refl
    (canonical : UnitSpec) (a : SourceQuantityRepresentation) :
    NormalizationEquivalent canonical a a := by
  exact ⟨unitFamilyEquivalent_refl a.sourceUnit, rfl⟩

theorem normalizationEquivalent_symm
    (canonical : UnitSpec) {a b : SourceQuantityRepresentation}
    (h : NormalizationEquivalent canonical a b) :
    NormalizationEquivalent canonical b a := by
  exact ⟨unitFamilyEquivalent_symm h.1, h.2.symm⟩

theorem normalizationEquivalent_trans
    (canonical : UnitSpec) {a b c : SourceQuantityRepresentation}
    (hab : NormalizationEquivalent canonical a b)
    (hbc : NormalizationEquivalent canonical b c) :
    NormalizationEquivalent canonical a c := by
  exact ⟨unitFamilyEquivalent_trans hab.1 hbc.1,
    hab.2.trans hbc.2⟩

/-- For a fixed canonical target, normalization equivalence is a setoid
    over source-unit representations. -/
def normalizationSetoid (canonical : UnitSpec) :
    Setoid SourceQuantityRepresentation where
  r := NormalizationEquivalent canonical
  iseqv := ⟨normalizationEquivalent_refl canonical,
    normalizationEquivalent_symm canonical,
    normalizationEquivalent_trans canonical⟩


/-- The quotient type identifies source representations that have the same
    canonical meaning within the same semantic unit family. -/
abbrev NormalizationClass (canonical : UnitSpec) :=
  Quotient (normalizationSetoid canonical)

/-- Normalization descends to the quotient: its result is independent of
    which representative of an equivalence class is chosen. -/
def normalizeMagnitudeOnClass (canonical : UnitSpec) :
    NormalizationClass canonical → Rational :=
  Quotient.lift
    (fun representation =>
      normalizeMagnitude representation.sourceUnit canonical
        representation.displayedMagnitude)
    (by
      intro a b hab
      exact congrArg Rational.value hab.2 ▸ rfl)

/-- The quotient-level normalization map agrees with normalization of
    every representative used to construct the class. -/
theorem normalizeMagnitudeOnClass_mk
    (canonical : UnitSpec) (a : SourceQuantityRepresentation) :
    normalizeMagnitudeOnClass canonical (Quotient.mk
      (normalizationSetoid canonical) a) =
        normalizeMagnitude a.sourceUnit canonical a.displayedMagnitude := by
  rfl

/-- Equivalent representatives determine the same quotient class. -/
theorem normalizationEquivalent_quotient_eq
    (canonical : UnitSpec) {a b : SourceQuantityRepresentation}
    (h : NormalizationEquivalent canonical a b) :
    (Quotient.mk (normalizationSetoid canonical) a) =
      Quotient.mk (normalizationSetoid canonical) b :=
  Quotient.sound h

/-- Equality of quotient classes implies equality of their canonical
    normalized magnitudes. -/
theorem normalizeMagnitudeOnClass_respects_class_equality
    (canonical : UnitSpec) (a b : NormalizationClass canonical)
    (h : a = b) :
    normalizeMagnitudeOnClass canonical a =
      normalizeMagnitudeOnClass canonical b := by
  exact congrArg (normalizeMagnitudeOnClass canonical) h

/-- The quotient map is surjective: every normalization class has a source
    representation. -/
theorem normalizationClass_surjective
    (canonical : UnitSpec) :
    Function.Surjective
      (Quotient.mk (normalizationSetoid canonical)) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩


/-- Construct the canonical quantity represented by one source-unit
    representation. The caller supplies the shared dimension and canonical
    unit identity; source semantic metadata is retained. -/
def canonicalQuantityOfRepresentation
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (representation : SourceQuantityRepresentation) : CanonicalQuantity where
  magnitude := normalizeMagnitude representation.sourceUnit canonical
    representation.displayedMagnitude
  dimension := dimension
  semanticKind := representation.sourceUnit.semanticKind
  mode := representation.sourceUnit.mode
  canonicalUnitId := unitId

/-- Canonical quantity construction descends to normalization classes.
    Equivalent representatives produce exactly the same canonical record. -/
def canonicalQuantityOnClass
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int) :
    NormalizationClass canonical → CanonicalQuantity :=
  Quotient.lift
    (canonicalQuantityOfRepresentation canonical unitId dimension)
    (by
      intro a b hab
      cases a with
      | mk aUnit aMagnitude =>
        cases b with
        | mk bUnit bMagnitude =>
          simp only [NormalizationEquivalent, UnitFamilyEquivalent] at hab
          cases hab.1.1
          cases hab.1.2
          have hMagnitude :
              normalizeMagnitude aUnit canonical aMagnitude =
                normalizeMagnitude bUnit canonical bMagnitude := hab.2
          cases aUnit
          cases bUnit
          simp [canonicalQuantityOfRepresentation, hMagnitude])

/-- The quotient-level canonical quantity agrees with the canonical
    construction from any chosen representative. -/
theorem canonicalQuantityOnClass_mk
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (representation : SourceQuantityRepresentation) :
    canonicalQuantityOnClass canonical unitId dimension
      (Quotient.mk (normalizationSetoid canonical) representation) =
        canonicalQuantityOfRepresentation canonical unitId dimension
          representation := by
  rfl

/-- Choosing another representative of the same quotient class cannot
    change its canonical quantity. -/
theorem canonicalQuantityOnClass_representative_independent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : SourceQuantityRepresentation)
    (h : NormalizationEquivalent canonical a b) :
    canonicalQuantityOfRepresentation canonical unitId dimension a =
      canonicalQuantityOfRepresentation canonical unitId dimension b := by
  have hq := normalizationEquivalent_quotient_eq canonical h
  exact (congrArg (canonicalQuantityOnClass canonical unitId dimension) hq).symm.trans
    (by rfl)

/-- Quotient-level canonical quantity equality is equivalent to equality
    of the normalized magnitude and the shared source metadata. -/
theorem canonicalQuantityOnClass_eq_iff
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical) :
    canonicalQuantityOnClass canonical unitId dimension a =
      canonicalQuantityOnClass canonical unitId dimension b ↔
    normalizeMagnitudeOnClass canonical a =
      normalizeMagnitudeOnClass canonical b ∧
    (canonicalQuantityOnClass canonical unitId dimension a).semanticKind =
      (canonicalQuantityOnClass canonical unitId dimension b).semanticKind ∧
    (canonicalQuantityOnClass canonical unitId dimension a).mode =
      (canonicalQuantityOnClass canonical unitId dimension b).mode := by
  constructor
  · intro h
    exact ⟨congrArg CanonicalQuantity.magnitude h, congrArg CanonicalQuantity.semanticKind h,
      congrArg CanonicalQuantity.mode h⟩
  · rintro ⟨hm, hk, hmode⟩
    cases canonicalQuantityOnClass canonical unitId dimension a with
    | mk am ad ak ao au =>
      cases canonicalQuantityOnClass canonical unitId dimension b with
      | mk bm bd bk bo bu =>
        simp_all [normalizeMagnitudeOnClass, canonicalQuantityOnClass]

/-- If a class is represented by a source unit compatible with the
    canonical target, the quotient-level record agrees with normalizeQuantity. -/
theorem canonicalQuantityOnClass_agrees_with_normalizeQuantity
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (representation : SourceQuantityRepresentation)
    (hKind : representation.sourceUnit.semanticKind = canonical.semanticKind) :
    canonicalQuantityOnClass canonical unitId dimension
      (Quotient.mk (normalizationSetoid canonical) representation) =
    normalizeQuantity representation.sourceUnit canonical unitId dimension
      representation.displayedMagnitude hKind := by
  rfl


/-- Equality of normalization classes implies semantic equivalence of the
    canonical quantities they denote. -/
theorem normalizationClass_eq_implies_canonical_equivalent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (h : a = b) :
    CanonicalQuantityEquivalent
      (canonicalQuantityOnClass canonical unitId dimension a)
      (canonicalQuantityOnClass canonical unitId dimension b) := by
  subst b
  exact canonicalQuantityEquivalent_refl
    (canonicalQuantityOnClass canonical unitId dimension a)

/-- For canonical quantities produced by the quotient map, semantic
    equivalence is exactly equality of normalization classes. The fixed
    dimension and canonical unit identity are supplied uniformly. -/
theorem normalizationClass_eq_iff_canonical_equivalent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical) :
    a = b ↔
      CanonicalQuantityEquivalent
        (canonicalQuantityOnClass canonical unitId dimension a)
        (canonicalQuantityOnClass canonical unitId dimension b) := by
  constructor
  · exact normalizationClass_eq_implies_canonical_equivalent
      canonical unitId dimension a b
  · intro h
    apply Quotient.inductionOn₂ a b
    intro ra rb hEq
    apply Quotient.sound
    constructor
    · constructor
      · simpa [canonicalQuantityOfRepresentation] using
          congrArg CanonicalQuantity.semanticKind hEq
      · simpa [canonicalQuantityOfRepresentation] using
          congrArg CanonicalQuantity.mode hEq
    · simpa [canonicalQuantityOfRepresentation] using
        congrArg CanonicalQuantity.magnitude hEq

 /-- Map each normalization class to the semantic equivalence class
    of its canonical quantity. This makes the quotient-to-canonical bridge
    explicit at the level of mathematical identity, rather than requiring
    clients to compare concrete canonical records structurally. -/
def canonicalQuantityClassOnClass
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int) :
    NormalizationClass canonical → Quotient canonicalQuantitySetoid :=
  fun q => Quotient.mk canonicalQuantitySetoid
    (canonicalQuantityOnClass canonical unitId dimension q)

/-- Equality after mapping into canonical semantic classes is exactly
    equality of the original normalization classes. Thus the bridge neither
    collapses distinct normalization classes nor distinguishes equivalent
    representatives. -/
theorem normalizationClass_eq_iff_canonicalQuantityClass_eq
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical) :
    a = b ↔
      canonicalQuantityClassOnClass canonical unitId dimension a =
        canonicalQuantityClassOnClass canonical unitId dimension b := by
  constructor
  · intro h
    subst b
    rfl
  · intro h
    apply (normalizationClass_eq_iff_canonical_equivalent
      canonical unitId dimension a b).2
    exact Quotient.exact h

/-- The canonical semantic-class bridge is injective: a canonical
    equivalence class identifies exactly one normalization class. -/
theorem canonicalQuantityClassOnClass_injective
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int) :
    Function.Injective
      (canonicalQuantityClassOnClass canonical unitId dimension) := by
  intro a b h
  exact (normalizationClass_eq_iff_canonicalQuantityClass_eq
    canonical unitId dimension a b).2 h

 /-- Quotient-level addition is admissible when the two represented
    canonical quantities are compatible and the shared canonical target has
    the same semantic kind and mode. The target-alignment conditions ensure
    the result can be represented in the fixed canonical unit. -/
def NormalizationClassAdditionCompatible
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical) : Prop :=
  CanonicalQuantityAdditionCompatible
    (canonicalQuantityOnClass canonical unitId dimension a)
    (canonicalQuantityOnClass canonical unitId dimension b) ∧
  (canonicalQuantityOnClass canonical unitId dimension a).semanticKind =
    canonical.semanticKind ∧
  (canonicalQuantityOnClass canonical unitId dimension a).mode =
    canonical.mode

/-- Add normalization classes by adding their already-normalized magnitudes
    and choosing the fixed canonical unit as the result representation.
    The operation is therefore independent of the source units selected
    for either input class. -/
def normalizationClassAdd
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (_h : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    NormalizationClass canonical :=
  Quotient.mk (normalizationSetoid canonical)
    { sourceUnit := canonical
      displayedMagnitude := Rational.add
        (normalizeMagnitudeOnClass canonical a)
        (normalizeMagnitudeOnClass canonical b) }

/-- The normalized magnitude of quotient addition is exactly the sum of
    the normalized operand magnitudes. -/
theorem normalizeMagnitudeOnClass_add
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    normalizeMagnitudeOnClass canonical
      (normalizationClassAdd canonical unitId dimension a b h) =
        Rational.add (normalizeMagnitudeOnClass canonical a)
          (normalizeMagnitudeOnClass canonical b) := by
  simp [normalizationClassAdd, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]

/-- Quotient addition is invariant under equality of either input class.
    Since its implementation consumes only quotient-level normalized
    magnitudes, changing representatives cannot change the result. -/
theorem normalizationClassAdd_respects_class_equality
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    {a a' b b' : NormalizationClass canonical}
    (ha : a = a') (hb : b = b')
    (h : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    normalizationClassAdd canonical unitId dimension a b h =
      normalizationClassAdd canonical unitId dimension a' b'
        (by simpa [ha, hb] using h) := by
  subst a'
  subst b'
  rfl

/-- The canonical projection of quotient addition has the summed canonical
    magnitude and the shared canonical metadata. -/
theorem canonicalQuantityOnClass_add_magnitude
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    (canonicalQuantityOnClass canonical unitId dimension
      (normalizationClassAdd canonical unitId dimension a b h)).magnitude =
      Rational.add
        (canonicalQuantityOnClass canonical unitId dimension a).magnitude
        (canonicalQuantityOnClass canonical unitId dimension b).magnitude := by
  simp [normalizationClassAdd, canonicalQuantityOnClass_mk,
    canonicalQuantityOfRepresentation, normalizeMagnitude_identity,
    normalizeMagnitudeOnClass_mk]

 /-- The quotient addition result is semantically equivalent to
    canonical addition of its projected operands. The explicit unit-alignment
    premise ensures the canonical operation and quotient target use the same
    canonical unit identity. -/
theorem normalizationClassAdd_canonical_equivalent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical unitId dimension a b)
    (hUnit :
      (canonicalQuantityOnClass canonical unitId dimension a).canonicalUnitId =
        unitId) :
    CanonicalQuantityEquivalent
      (canonicalQuantityOnClass canonical unitId dimension
        (normalizationClassAdd canonical unitId dimension a b h))
      (canonicalQuantityAdd
        (canonicalQuantityOnClass canonical unitId dimension a)
        (canonicalQuantityOnClass canonical unitId dimension b)
        h.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Rational.ext
    exact congrArg Rational.value
      (canonicalQuantityOnClass_add_magnitude canonical unitId dimension a b h)
  · exact rfl
  · exact h.2.1
  · exact h.2.2
  · exact hUnit.symm

/-- Canonical addition is associative up to semantic equivalence. The
    compatibility premises make both parenthesizations admissible. -/
theorem canonicalQuantityAdd_assoc
    (a b c : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b)
    (hbc : CanonicalQuantityAdditionCompatible b c)
    (hLeft : CanonicalQuantityAdditionCompatible
      (canonicalQuantityAdd a b hab) c)
    (hRight : CanonicalQuantityAdditionCompatible
      a (canonicalQuantityAdd b c hbc)) :
    CanonicalQuantityEquivalent
      (canonicalQuantityAdd (canonicalQuantityAdd a b hab) c hLeft)
      (canonicalQuantityAdd a (canonicalQuantityAdd b c hbc) hRight) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Rational.ext
    change (a.magnitude.value + b.magnitude.value) +
        c.magnitude.value =
      a.magnitude.value +
        (b.magnitude.value + c.magnitude.value)
    exact _root_.add_assoc _ _ _
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

/-- Canonical addition is commutative up to semantic equivalence whenever
    the operands are compatible. -/
theorem canonicalQuantityAdd_comm
    (a b : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b) :
    CanonicalQuantityEquivalent
      (canonicalQuantityAdd a b hab)
      (canonicalQuantityAdd b a
        (canonicalQuantityAdditionCompatible_congr
          (canonicalQuantityEquivalent_refl b)
          (canonicalQuantityEquivalent_refl a)
          (by
            rcases hab with ⟨hComparable, hNotPoint⟩
            exact ⟨⟨hComparable.1.symm, hComparable.2.1.symm,
              hComparable.2.2.1.symm, hComparable.2.2.2.symm⟩,
              hNotPoint⟩)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Rational.ext
    change a.magnitude.value + b.magnitude.value =
      b.magnitude.value + a.magnitude.value
    exact _root_.add_comm _ _
  · exact hab.1.1.symm
  · exact hab.1.2.1.symm
  · exact hab.1.2.2.1.symm
  · exact hab.1.2.2.2.symm

/-- Quotient addition compatibility is symmetric. The canonical
    comparability relation is symmetric, and the shared target metadata
    conditions transfer across that comparison. -/
theorem normalizationClassAdditionCompatible_symm
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    NormalizationClassAdditionCompatible canonical unitId dimension b a := by
  rcases h with ⟨hCompat, hKind, hMode⟩
  rcases hCompat with ⟨hComparable, hNotPoint⟩
  refine ⟨⟨⟨hComparable.1.symm, hComparable.2.1.symm,
      hComparable.2.2.1.symm, hComparable.2.2.2.symm⟩, ?_⟩,
    ?_, ?_⟩
  · intro hPoint
    apply hNotPoint
    exact hComparable.2.2.1.trans hPoint
  · exact hComparable.2.1.symm.trans hKind
  · exact hComparable.2.2.1.symm.trans hMode

/-- Quotient addition is associative as an equality of normalization
    classes. Both parenthesizations must be admissible; the proof uses
    associativity of exact rational addition on their canonical
    representatives. -/
theorem normalizationClassAdd_assoc
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b c : NormalizationClass canonical)
    (hab : NormalizationClassAdditionCompatible canonical unitId dimension a b)
    (hbc : NormalizationClassAdditionCompatible canonical unitId dimension b c)
    (hLeft : NormalizationClassAdditionCompatible canonical unitId dimension
      (normalizationClassAdd canonical unitId dimension a b hab) c)
    (hRight : NormalizationClassAdditionCompatible canonical unitId dimension
      a (normalizationClassAdd canonical unitId dimension b c hbc)) :
    normalizationClassAdd canonical unitId dimension
      (normalizationClassAdd canonical unitId dimension a b hab) c hLeft =
    normalizationClassAdd canonical unitId dimension
      a (normalizationClassAdd canonical unitId dimension b c hbc) hRight := by
  apply Quotient.sound
  refine ⟨unitFamilyEquivalent_refl canonical, ?_⟩
  simp only [normalizationClassAdd, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]
  apply Rational.ext
  change (normalizeMagnitudeOnClass canonical a +
      normalizeMagnitudeOnClass canonical b) +
      normalizeMagnitudeOnClass canonical c =
    normalizeMagnitudeOnClass canonical a +
      (normalizeMagnitudeOnClass canonical b +
        normalizeMagnitudeOnClass canonical c)
  exact _root_.add_assoc _ _ _

/-- Quotient addition is commutative as an equality of normalization
    classes. Reversed compatibility is derived from symmetry, so callers
    need only provide the original operand compatibility proof. -/
theorem normalizationClassAdd_comm
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical)
    (hab : NormalizationClassAdditionCompatible canonical unitId dimension a b) :
    normalizationClassAdd canonical unitId dimension a b hab =
      normalizationClassAdd canonical unitId dimension b a
        (normalizationClassAdditionCompatible_symm
          canonical unitId dimension a b hab) := by
  apply Quotient.sound
  refine ⟨unitFamilyEquivalent_refl canonical, ?_⟩
  simp only [normalizationClassAdd, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]
  apply Rational.ext
  change normalizeMagnitudeOnClass canonical a +
      normalizeMagnitudeOnClass canonical b =
    normalizeMagnitudeOnClass canonical b +
      normalizeMagnitudeOnClass canonical a
  exact _root_.add_comm _ _

/-- The zero normalization class is represented in the fixed canonical
    unit. This is the neutral magnitude for the quotient's normalized
    arithmetic; membership in a particular semantic family is checked by
    the additive-domain predicate below. -/
def normalizationClassZero (canonical : UnitSpec) :
    NormalizationClass canonical :=
  Quotient.mk (normalizationSetoid canonical)
    { sourceUnit := canonical, displayedMagnitude := Rational.zero }

/-- Negation of a normalization class is represented in the canonical
    unit, so it is independent of the source representative. -/
def normalizationClassNegate (canonical : UnitSpec)
    (a : NormalizationClass canonical) : NormalizationClass canonical :=
  Quotient.mk (normalizationSetoid canonical)
    { sourceUnit := canonical
      displayedMagnitude := Rational.negate (normalizeMagnitudeOnClass canonical a) }

/-- The normalized magnitude of the quotient zero is rational zero. -/
theorem normalizeMagnitudeOnClass_zero (canonical : UnitSpec) :
    normalizeMagnitudeOnClass canonical (normalizationClassZero canonical) =
      Rational.zero := by
  simp [normalizationClassZero, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]

/-- Negation descends to normalization classes and negates their
    normalized magnitude exactly. -/
theorem normalizeMagnitudeOnClass_negate
    (canonical : UnitSpec) (a : NormalizationClass canonical) :
    normalizeMagnitudeOnClass canonical
      (normalizationClassNegate canonical a) =
        Rational.negate (normalizeMagnitudeOnClass canonical a) := by
  simp [normalizationClassNegate, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]

/-- Zero is a left identity at the normalized-magnitude level. -/
theorem normalizeMagnitudeOnClass_zero_add
    (canonical : UnitSpec) (a : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical 0 [] 
      (normalizationClassZero canonical) a) :
    normalizeMagnitudeOnClass canonical
      (normalizationClassAdd canonical 0 [] (normalizationClassZero canonical) a h) =
        normalizeMagnitudeOnClass canonical a := by
  rw [normalizeMagnitudeOnClass_add, normalizeMagnitudeOnClass_zero]
  exact Rational.zero_add _

/-- Zero is a right identity at the normalized-magnitude level. -/
theorem normalizeMagnitudeOnClass_add_zero
    (canonical : UnitSpec) (a : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical 0 []
      a (normalizationClassZero canonical)) :
    normalizeMagnitudeOnClass canonical
      (normalizationClassAdd canonical 0 [] a (normalizationClassZero canonical) h) =
        normalizeMagnitudeOnClass canonical a := by
  rw [normalizeMagnitudeOnClass_add, normalizeMagnitudeOnClass_zero]
  exact Rational.add_zero _

/-- A class and its canonical negation sum to zero at the
    normalized-magnitude level. Full quotient equality additionally
    requires both operands to inhabit the same additive semantic fiber. -/
theorem normalizeMagnitudeOnClass_add_negate
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical)
    (h : NormalizationClassAdditionCompatible canonical unitId dimension
      a (normalizationClassNegate canonical a)) :
    normalizeMagnitudeOnClass canonical
      (normalizationClassAdd canonical unitId dimension a
        (normalizationClassNegate canonical a) h) = Rational.zero := by
  rw [normalizeMagnitudeOnClass_add, normalizeMagnitudeOnClass_negate]
  exact Rational.add_negate _

/-- A normalization class belongs to the fixed additive semantic
    fiber when its canonical projection has the requested dimension and
    canonical-unit identity, and the canonical target's semantic kind and
    mode. The mode restriction excludes affine points from ordinary
    addition; linear quantities and affine differences remain eligible. -/
def NormalizationClassAdditiveFiber
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical) : Prop :=
  (canonicalQuantityOnClass canonical unitId dimension a).dimension = dimension ∧
  (canonicalQuantityOnClass canonical unitId dimension a).semanticKind =
    canonical.semanticKind ∧
  (canonicalQuantityOnClass canonical unitId dimension a).mode =
    canonical.mode ∧
  (canonicalQuantityOnClass canonical unitId dimension a).canonicalUnitId =
    unitId ∧
  canonical.mode ≠ UnitMode.affinePoint

/-- Any two members of one additive semantic fiber are compatible for
    quotient addition. -/
theorem normalizationClassAdditiveFiber_add_compatible
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    {a b : NormalizationClass canonical}
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a)
    (hb : NormalizationClassAdditiveFiber canonical unitId dimension b) :
    NormalizationClassAdditionCompatible canonical unitId dimension a b := by
  refine ⟨?_, ha.2.1, ha.2.2.1⟩
  refine ⟨?_, ha.2.2.2.2⟩
  exact ⟨ha.1.trans hb.1.symm,
    ha.2.1.trans hb.2.1.symm,
    ha.2.2.1.trans hb.2.2.1.symm,
    ha.2.2.2.1.trans hb.2.2.2.1.symm⟩

/-- The canonical zero class belongs to every non-point additive fiber
    whose semantic metadata is supplied by the canonical target. -/
theorem normalizationClassZero_mem_additiveFiber
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (hMode : canonical.mode ≠ UnitMode.affinePoint) :
    NormalizationClassAdditiveFiber canonical unitId dimension
      (normalizationClassZero canonical) := by
  simp [NormalizationClassAdditiveFiber, normalizationClassZero,
    canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation,
    normalizeMagnitude_identity, hMode]

/-- Canonical negation preserves membership in the fixed additive fiber. -/
theorem normalizationClassNegate_mem_additiveFiber
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical)
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a) :
    NormalizationClassAdditiveFiber canonical unitId dimension
      (normalizationClassNegate canonical a) := by
  simp [NormalizationClassAdditiveFiber, normalizationClassNegate,
    canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation,
    normalizeMagnitude_identity, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.2]

/-- Addition is closed within the fixed additive semantic fiber. Its
    result is represented in the canonical target unit and therefore
    retains the fiber's dimension, kind, mode, and unit identity. -/
theorem normalizationClassAdd_mem_additiveFiber
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    {a b : NormalizationClass canonical}
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a)
    (hb : NormalizationClassAdditiveFiber canonical unitId dimension b) :
    NormalizationClassAdditiveFiber canonical unitId dimension
      (normalizationClassAdd canonical unitId dimension a b
        (normalizationClassAdditiveFiber_add_compatible
          canonical unitId dimension ha hb)) := by
  simp [NormalizationClassAdditiveFiber, normalizationClassAdd,
    canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation,
    normalizeMagnitude_identity, ha.2.2.2.2]

/-- Full quotient equality for the left identity. The additive-fiber
    premise supplies the semantic-family equality that magnitude-only
    identity laws cannot establish. -/
theorem normalizationClassAdd_zero_left
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical)
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a) :
    normalizationClassAdd canonical unitId dimension
      (normalizationClassZero canonical) a
      (normalizationClassAdditiveFiber_add_compatible canonical unitId dimension
        (normalizationClassZero_mem_additiveFiber canonical unitId dimension
          ha.2.2.2.2)
        ha) = a := by
  refine Quotient.inductionOn a ?_
  intro rep
  apply Quotient.sound
  constructor
  · simp [UnitFamilyEquivalent, NormalizationClassAdditiveFiber,
      canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation] at ha
    exact ⟨ha.2.1, ha.2.2.1⟩
  · simp [normalizationClassAdd, normalizationClassZero,
      normalizeMagnitudeOnClass_mk, normalizeMagnitude_identity,
      Rational.zero_add]

/-- Full quotient equality for the right identity. -/
theorem normalizationClassAdd_zero_right
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical)
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a) :
    normalizationClassAdd canonical unitId dimension a
      (normalizationClassZero canonical)
      (normalizationClassAdditiveFiber_add_compatible canonical unitId dimension
        ha
        (normalizationClassZero_mem_additiveFiber canonical unitId dimension
          ha.2.2.2.2)) = a := by
  refine Quotient.inductionOn a ?_
  intro rep
  apply Quotient.sound
  constructor
  · simp [UnitFamilyEquivalent, NormalizationClassAdditiveFiber,
      canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation] at ha
    exact ⟨ha.2.1, ha.2.2.1⟩
  · simp [normalizationClassAdd, normalizationClassZero,
      normalizeMagnitudeOnClass_mk, normalizeMagnitude_identity,
      Rational.add_zero]

/-- Full quotient equality for additive inverses. Both the sum and zero
    are represented in the same canonical unit, so the quotient relation
    is witnessed by identical unit-family metadata and zero magnitude. -/
theorem normalizationClassAdd_negate
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical)
    (ha : NormalizationClassAdditiveFiber canonical unitId dimension a) :
    normalizationClassAdd canonical unitId dimension a
      (normalizationClassNegate canonical a)
      (normalizationClassAdditiveFiber_add_compatible canonical unitId dimension
        ha
        (normalizationClassNegate_mem_additiveFiber canonical unitId dimension a ha)) =
      normalizationClassZero canonical := by
  apply Quotient.sound
  constructor
  · exact unitFamilyEquivalent_refl canonical
  · simp [normalizationClassAdd, normalizationClassZero,
      normalizeMagnitudeOnClass_mk, normalizeMagnitude_identity,
      normalizeMagnitudeOnClass_negate, Rational.add_negate]

/-- A small reusable algebraic interface for Relatica's additive
    semantic fibers. This is intentionally explicit rather than an instance
    of a global typeclass: addition is meaningful only within a declared
    compatible semantic fiber. -/
structure RelaticaCommutativeAdditiveGroup (α : Type) where
  zero : α
  add : α → α → α
  neg : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a

/-- A non-unital ring (rng): a commutative additive group equipped with
    associative multiplication that distributes over addition on both sides.
    A multiplicative identity is intentionally not assumed. -/
structure RelaticaNonUnitalRing (α : Type) where
  additive : RelaticaCommutativeAdditiveGroup α
  mul : α → α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_add_distrib_left :
    ∀ a b c, mul (additive.add a b) c =
      additive.add (mul a c) (mul b c)
  mul_add_distrib_right :
    ∀ a b c, mul a (additive.add b c) =
      additive.add (mul a b) (mul a c)


/-- A unital ring extends Relatica's non-unital ring structure with a
    distinguished multiplicative identity and its two-sided identity laws.
    Keeping this as an extension preserves the general non-unital theory. -/
structure RelaticaUnitalRing (α : Type)
    extends RelaticaNonUnitalRing α where
  one : α
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- The carrier of a fixed normalization-class additive fiber. The subtype
    keeps dimension, semantic kind, mode, and canonical unit identity
    attached to every element. -/
abbrev NormalizationClassFiber
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int) :=
  { a : NormalizationClass canonical //
      NormalizationClassAdditiveFiber canonical unitId dimension a }

/-- Package one fixed non-affine-point normalization fiber as a
    commutative additive group. Zero and inverses are always represented in
    the designated canonical unit; the subtype proof prevents them from
    escaping the selected semantic family. -/
def normalizationClassAdditiveGroup
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (hMode : canonical.mode ≠ UnitMode.affinePoint) :
    RelaticaCommutativeAdditiveGroup
      (NormalizationClassFiber canonical unitId dimension) where
  zero :=
    ⟨normalizationClassZero canonical,
      normalizationClassZero_mem_additiveFiber canonical unitId dimension hMode⟩
  add a b :=
    ⟨normalizationClassAdd canonical unitId dimension a.1 b.1
        (normalizationClassAdditiveFiber_add_compatible
          canonical unitId dimension a.2 b.2),
      normalizationClassAdd_mem_additiveFiber
        canonical unitId dimension a.2 b.2⟩
  neg a :=
    ⟨normalizationClassNegate canonical a.1,
      normalizationClassNegate_mem_additiveFiber
        canonical unitId dimension a.1 a.2⟩
  add_assoc a b c := by
    apply Subtype.ext
    let hab := normalizationClassAdditiveFiber_add_compatible
      canonical unitId dimension a.2 b.2
    let hbc := normalizationClassAdditiveFiber_add_compatible
      canonical unitId dimension b.2 c.2
    let leftClass := normalizationClassAdd canonical unitId dimension a.1 b.1 hab
    let leftFiber := normalizationClassAdd_mem_additiveFiber
      canonical unitId dimension a.2 b.2
    let hLeft := normalizationClassAdditiveFiber_add_compatible
      canonical unitId dimension leftFiber c.2
    let rightClass := normalizationClassAdd canonical unitId dimension b.1 c.1 hbc
    let rightFiber := normalizationClassAdd_mem_additiveFiber
      canonical unitId dimension b.2 c.2
    let hRight := normalizationClassAdditiveFiber_add_compatible
      canonical unitId dimension a.2 rightFiber
    exact normalizationClassAdd_assoc canonical unitId dimension
      a.1 b.1 c.1 hab hbc hLeft hRight
  zero_add a := by
    apply Subtype.ext
    exact normalizationClassAdd_zero_left canonical unitId dimension
      a.1 a.2
  add_zero a := by
    apply Subtype.ext
    exact normalizationClassAdd_zero_right canonical unitId dimension
      a.1 a.2
  add_neg a := by
    apply Subtype.ext
    exact normalizationClassAdd_negate canonical unitId dimension
      a.1 a.2
  add_comm a b := by
    apply Subtype.ext
    exact normalizationClassAdd_comm canonical unitId dimension
      a.1 b.1
      (normalizationClassAdditiveFiber_add_compatible
        canonical unitId dimension a.2 b.2)

/-- The packaged group exposes the expected underlying quotient carrier. -/
theorem normalizationClassAdditiveGroup_carrier
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (hMode : canonical.mode ≠ UnitMode.affinePoint) :
    (normalizationClassAdditiveGroup canonical unitId dimension hMode).zero.1 =
      normalizationClassZero canonical := rfl

/-- A typed multiplication rule connects two input semantic fibers
    to an explicitly declared output fiber. Unlike addition, multiplication
    may change both dimension and semantic kind. The result unit is fixed
    up front, and affine points are excluded because multiplying absolute
    affine coordinates is not an origin-independent operation. -/
structure NormalizationClassMultiplicationRule where
  leftCanonical : UnitSpec
  rightCanonical : UnitSpec
  resultCanonical : UnitSpec
  leftUnitId : Nat
  rightUnitId : Nat
  resultUnitId : Nat
  leftDimension : List Int
  rightDimension : List Int
  resultDimension : List Int
  dimensionRule :
    combineDimensionVectors false leftDimension rightDimension =
      some resultDimension
  leftMode : leftCanonical.mode ≠ UnitMode.affinePoint
  rightMode : rightCanonical.mode ≠ UnitMode.affinePoint
  resultMode : resultCanonical.mode ≠ UnitMode.affinePoint

/-- Multiplication inputs must inhabit the exact declared input fibers.
    Semantic-kind mapping is represented by the rule's canonical units;
    the signature-level operator declaration can be used to construct
    such a rule after checking its kind and dimension constraints. -/
def NormalizationClassMultiplicationInput
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a : NormalizationClass canonical) : Prop :=
  (canonicalQuantityOnClass canonical unitId dimension a).dimension = dimension ∧
  (canonicalQuantityOnClass canonical unitId dimension a).semanticKind =
    canonical.semanticKind ∧
  (canonicalQuantityOnClass canonical unitId dimension a).mode =
    canonical.mode ∧
  (canonicalQuantityOnClass canonical unitId dimension a).canonicalUnitId =
    unitId ∧
  canonical.mode ≠ UnitMode.affinePoint

/-- Typed multiplication computes the product of normalized magnitudes
    and constructs it in the declared output canonical unit. This is a
    map between fibers, not an endomorphism of either input additive group. -/
def normalizationClassMultiply
    (rule : NormalizationClassMultiplicationRule)
    (a : NormalizationClass rule.leftCanonical)
    (b : NormalizationClass rule.rightCanonical)
    (_ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (_hb : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b) :
    NormalizationClass rule.resultCanonical :=
  Quotient.mk (normalizationSetoid rule.resultCanonical)
    { sourceUnit := rule.resultCanonical
      displayedMagnitude := Rational.multiply
        (normalizeMagnitudeOnClass rule.leftCanonical a)
        (normalizeMagnitudeOnClass rule.rightCanonical b) }

/-- The typed product's normalized magnitude is exactly the product of
    its normalized input magnitudes. -/
theorem normalizeMagnitudeOnClass_multiply
    (rule : NormalizationClassMultiplicationRule)
    (a : NormalizationClass rule.leftCanonical)
    (b : NormalizationClass rule.rightCanonical)
    (ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (hb : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b) :
    normalizeMagnitudeOnClass rule.resultCanonical
      (normalizationClassMultiply rule a b ha hb) =
        Rational.multiply
          (normalizeMagnitudeOnClass rule.leftCanonical a)
          (normalizeMagnitudeOnClass rule.rightCanonical b) := by
  simp [normalizationClassMultiply, normalizeMagnitudeOnClass_mk,
    normalizeMagnitude_identity]

/-- The typed multiplication rule records dimensional closure: the
    output exponents are the componentwise sum of input exponents. -/
theorem normalizationClassMultiplicationRule_dimension
    (rule : NormalizationClassMultiplicationRule) :
    combineDimensionVectors false rule.leftDimension rule.rightDimension =
      some rule.resultDimension :=
  rule.dimensionRule

/-- Typed multiplication is independent of the chosen quotient
    representatives. Equal input classes have equal normalized magnitudes,
    and the result is constructed in one fixed output unit family. -/
theorem normalizationClassMultiply_respects_class_equality
    (rule : NormalizationClassMultiplicationRule)
    {a a' : NormalizationClass rule.leftCanonical}
    {b b' : NormalizationClass rule.rightCanonical}
    (haEq : a = a') (hbEq : b = b')
    (ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (hb : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b)
    (ha' : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a')
    (hb' : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b') :
    normalizationClassMultiply rule a b ha hb =
      normalizationClassMultiply rule a' b' ha' hb' := by
  subst a'
  subst b'
  rfl

/-- Left distributivity for typed multiplication, provided the sum is a
    valid left input and both products inhabit one additive output fiber.
    This explicitly separates dimensional typing from additive closure. -/
theorem normalizationClassMultiply_add_distrib_left
    (rule : NormalizationClassMultiplicationRule)
    (leftUnitId rightUnitId resultUnitId : Nat)
    (leftDimension resultDimension : List Int)
    (a b : NormalizationClass rule.leftCanonical)
    (c : NormalizationClass rule.rightCanonical)
    (hab : NormalizationClassAdditionCompatible rule.leftCanonical
      leftUnitId leftDimension a b)
    (ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (hb : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension b)
    (hc : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension c)
    (hSum : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension
      (normalizationClassAdd rule.leftCanonical leftUnitId leftDimension a b hab))
    (hProducts : NormalizationClassAdditionCompatible rule.resultCanonical
      resultUnitId resultDimension
      (normalizationClassMultiply rule a c ha hc)
      (normalizationClassMultiply rule b c hb hc)) :
    normalizationClassMultiply rule
      (normalizationClassAdd rule.leftCanonical leftUnitId leftDimension a b hab)
      c hSum hc =
    normalizationClassAdd rule.resultCanonical resultUnitId resultDimension
      (normalizationClassMultiply rule a c ha hc)
      (normalizationClassMultiply rule b c hb hc) hProducts := by
  apply Quotient.sound
  refine ⟨unitFamilyEquivalent_refl rule.resultCanonical, ?_⟩
  apply Rational.ext
  change
    (normalizeMagnitudeOnClass rule.leftCanonical
      (normalizationClassAdd rule.leftCanonical leftUnitId leftDimension a b hab)).value *
      (normalizeMagnitudeOnClass rule.rightCanonical c).value =
    (normalizeMagnitudeOnClass rule.leftCanonical a).value *
      (normalizeMagnitudeOnClass rule.rightCanonical c).value +
    (normalizeMagnitudeOnClass rule.leftCanonical b).value *
      (normalizeMagnitudeOnClass rule.rightCanonical c).value
  rw [normalizeMagnitudeOnClass_add]
  exact _root_.mul_add _ _ _

/-- Right distributivity follows by applying left distributivity after
    swapping the two input fibers. The rule's input fields must be swapped
    accordingly; this theorem is stated only for an explicitly supplied
    reversed multiplication rule. -/
theorem normalizationClassMultiply_add_distrib_right
    (rule : NormalizationClassMultiplicationRule)
    (leftUnitId rightUnitId resultUnitId : Nat)
    (rightDimension resultDimension : List Int)
    (a : NormalizationClass rule.leftCanonical)
    (b c : NormalizationClass rule.rightCanonical)
    (hbc : NormalizationClassAdditionCompatible rule.rightCanonical
      rightUnitId rightDimension b c)
    (ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (hb : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b)
    (hc : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension c)
    (hSum : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension
      (normalizationClassAdd rule.rightCanonical rightUnitId rightDimension b c hbc))
    (hProducts : NormalizationClassAdditionCompatible rule.resultCanonical
      resultUnitId resultDimension
      (normalizationClassMultiply rule a b ha hb)
      (normalizationClassMultiply rule a c ha hc)) :
    normalizationClassMultiply rule a
      (normalizationClassAdd rule.rightCanonical rightUnitId rightDimension b c hbc)
      ha hSum =
    normalizationClassAdd rule.resultCanonical resultUnitId resultDimension
      (normalizationClassMultiply rule a b ha hb)
      (normalizationClassMultiply rule a c ha hc) hProducts := by
  apply Quotient.sound
  refine ⟨unitFamilyEquivalent_refl rule.resultCanonical, ?_⟩
  apply Rational.ext
  change
    (normalizeMagnitudeOnClass rule.leftCanonical a).value *
      (normalizeMagnitudeOnClass rule.rightCanonical
        (normalizationClassAdd rule.rightCanonical rightUnitId rightDimension b c hbc)).value =
    (normalizeMagnitudeOnClass rule.leftCanonical a).value *
      (normalizeMagnitudeOnClass rule.rightCanonical b).value +
    (normalizeMagnitudeOnClass rule.leftCanonical a).value *
      (normalizeMagnitudeOnClass rule.rightCanonical c).value
  rw [normalizeMagnitudeOnClass_add]
  exact _root_.mul_add _ _ _

/-- A reversed typed multiplication rule witnesses that swapping
    operands is semantically permitted. Both rules must target the same
    semantic result family; this is deliberately not inferred from matching
    dimensions alone. -/
structure NormalizationClassMultiplicationSymmetry
    (forward reverse : NormalizationClassMultiplicationRule) : Prop where
  resultKind : forward.resultCanonical.semanticKind =
    reverse.resultCanonical.semanticKind
  resultMode : forward.resultCanonical.mode =
    reverse.resultCanonical.mode
  resultDimension : forward.resultDimension = reverse.resultDimension
  resultUnitId : forward.resultUnitId = reverse.resultUnitId

/-- Commutativity across typed input fibers, expressed as equivalence of
    normalized output magnitudes. The reverse rule explicitly authorizes
    the reversed semantic-kind and unit mapping. -/
theorem normalizationClassMultiply_comm_magnitude
    (forward reverse : NormalizationClassMultiplicationRule)
    (hsym : NormalizationClassMultiplicationSymmetry forward reverse)
    (a : NormalizationClass forward.leftCanonical)
    (b : NormalizationClass forward.rightCanonical)
    (ha : NormalizationClassMultiplicationInput forward.leftCanonical
      forward.leftUnitId forward.leftDimension a)
    (hb : NormalizationClassMultiplicationInput forward.rightCanonical
      forward.rightUnitId forward.rightDimension b)
    (ha' : NormalizationClassMultiplicationInput reverse.leftCanonical
      reverse.leftUnitId reverse.leftDimension b)
    (hb' : NormalizationClassMultiplicationInput reverse.rightCanonical
      reverse.rightUnitId reverse.rightDimension a) :
    Rational.Equivalent
      (normalizeMagnitudeOnClass forward.resultCanonical
        (normalizationClassMultiply forward a b ha hb))
      (normalizeMagnitudeOnClass reverse.resultCanonical
        (normalizationClassMultiply reverse b a ha' hb')) := by
  rw [normalizeMagnitudeOnClass_multiply, normalizeMagnitudeOnClass_multiply]
  exact Rational.multiply_comm
    (normalizeMagnitudeOnClass forward.leftCanonical a)
    (normalizeMagnitudeOnClass forward.rightCanonical b)

/-- Associativity of the scalar operation underlying every typed
    multiplication chain. Typed composition supplies the intermediate
    fibers; once those rules align, the normalized magnitudes obey the
    field associativity law. -/
theorem normalizationClassMultiply_assoc_magnitude
    (a b c : Rational) :
    Rational.Equivalent
      (Rational.multiply (Rational.multiply a b) c)
      (Rational.multiply a (Rational.multiply b c)) :=
  Rational.multiply_assoc a b c

/-- Typed multiplication preserves its output magnitude when its operands
    are replaced by equivalent quotient classes, including across distinct
    source representatives. -/
theorem normalizationClassMultiply_respects_normalized_inputs
    (rule : NormalizationClassMultiplicationRule)
    (a a' : NormalizationClass rule.leftCanonical)
    (b b' : NormalizationClass rule.rightCanonical)
    (haEq : normalizeMagnitudeOnClass rule.leftCanonical a =
      normalizeMagnitudeOnClass rule.leftCanonical a')
    (hbEq : normalizeMagnitudeOnClass rule.rightCanonical b =
      normalizeMagnitudeOnClass rule.rightCanonical b')
    (ha : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a)
    (hb : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b)
    (ha' : NormalizationClassMultiplicationInput rule.leftCanonical
      rule.leftUnitId rule.leftDimension a')
    (hb' : NormalizationClassMultiplicationInput rule.rightCanonical
      rule.rightUnitId rule.rightDimension b') :
    Rational.Equivalent
      (normalizeMagnitudeOnClass rule.resultCanonical
        (normalizationClassMultiply rule a b ha hb))
      (normalizeMagnitudeOnClass rule.resultCanonical
        (normalizationClassMultiply rule a' b' ha' hb')) := by
  rw [normalizeMagnitudeOnClass_multiply, normalizeMagnitudeOnClass_multiply]
  simp [Rational.Equivalent, Rational.multiply, haEq, hbEq]

/-- Semantic equivalence of canonical quantities preserves and reflects
    strict canonical ordering. -/
theorem canonicalQuantityEquivalent_lt_iff
    {a a' b b' : CanonicalQuantity}
    (ha : CanonicalQuantityEquivalent a a')
    (hb : CanonicalQuantityEquivalent b b') :
    CanonicalQuantityLT a b ↔ CanonicalQuantityLT a' b' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact ⟨ha.2.1.trans (h.1.1.trans hb.2.1.symm),
        ha.2.2.1.trans (h.1.2.1.trans hb.2.2.1.symm),
        ha.2.2.2.1.trans (h.1.2.2.1.trans hb.2.2.2.1.symm),
        ha.2.2.2.2.trans (h.1.2.2.2.trans hb.2.2.2.2.symm)⟩
    · have hmagA : a.magnitude.value = a'.magnitude.value :=
        congrArg Rational.value ha.1
      have hmagB : b.magnitude.value = b'.magnitude.value :=
        congrArg Rational.value hb.1
      rw [← hmagA, ← hmagB]
      exact h.2
  · intro h
    exact (canonicalQuantityEquivalent_lt_iff hb.symm ha.symm).mp h

/-- Strict order on quotient classes is independent of representatives:
    it is exactly the canonical strict order between their quotient-level
    canonical quantities. -/
def NormalizationClassLT
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : NormalizationClass canonical) : Prop :=
  CanonicalQuantityLT
    (canonicalQuantityOnClass canonical unitId dimension a)
    (canonicalQuantityOnClass canonical unitId dimension b)

/-- Replacing either class by an equal quotient representative cannot
    change its strict comparison result. -/
theorem normalizationClassLT_representative_independent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    {a a' b b' : NormalizationClass canonical}
    (ha : a = a') (hb : b = b') :
    NormalizationClassLT canonical unitId dimension a b ↔
      NormalizationClassLT canonical unitId dimension a' b' := by
  subst a'
  subst b'
  rfl

/-- Comparison is also independent of the chosen source representations:
    normalization-equivalent representatives yield the same strict-order
    judgment against any fixed quotient class. -/
theorem normalizationClassLT_source_representative_independent
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a a' b : SourceQuantityRepresentation)
    (h : NormalizationEquivalent canonical a a')
    (q : NormalizationClass canonical) :
    NormalizationClassLT canonical unitId dimension
      (Quotient.mk (normalizationSetoid canonical) a) q ↔
    NormalizationClassLT canonical unitId dimension
      (Quotient.mk (normalizationSetoid canonical) a') q := by
  apply normalizationClassLT_representative_independent
  · exact normalizationEquivalent_quotient_eq canonical h
  · rfl




/-- Normalization-equivalent representations yield semantically equivalent
    canonical quantities when they share the same dimension and canonical
    unit identity. -/
theorem normalizationEquivalent_canonicalQuantity
    (canonical : UnitSpec) (unitId : Nat) (dimension : List Int)
    (a b : SourceQuantityRepresentation)
    (haKind : a.sourceUnit.semanticKind = canonical.semanticKind)
    (hMode : a.sourceUnit.mode = canonical.mode)
    (h : NormalizationEquivalent canonical a b) :
    CanonicalQuantityEquivalent
      (normalizeQuantity a.sourceUnit canonical unitId dimension
        a.displayedMagnitude haKind)
      (normalizeQuantity b.sourceUnit canonical unitId dimension
        b.displayedMagnitude (h.1.1.trans haKind)) := by
  refine ⟨?_, rfl, h.1.1, h.1.2, rfl⟩
  exact congrArg Rational.value h.2


theorem unitFamilyEquivalent_refl (a : UnitSpec) :
    UnitFamilyEquivalent a a := by
  exact ⟨rfl, rfl⟩

theorem unitFamilyEquivalent_symm {a b : UnitSpec}
    (h : UnitFamilyEquivalent a b) : UnitFamilyEquivalent b a := by
  exact ⟨h.1.symm, h.2.symm⟩

theorem unitFamilyEquivalent_trans {a b c : UnitSpec}
    (hab : UnitFamilyEquivalent a b) (hbc : UnitFamilyEquivalent b c) :
    UnitFamilyEquivalent a c := by
  exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

 /-- Normalizing the same represented physical quantity from two source
    units in one semantic family yields exactly the same canonical quantity.
    The second source magnitude is obtained by converting the first into the
    second source unit; conversion composition identifies both paths. -/
theorem normalizeQuantity_multiple_source_units
    (a b canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x : Rational)
    (hab : UnitFamilyEquivalent a b)
    (hbc : UnitFamilyEquivalent b canonical)
    (hKindA : a.semanticKind = canonical.semanticKind) :
    normalizeQuantity a canonical unitId dimension x hKindA =
      normalizeQuantity b canonical unitId dimension
        (convertMagnitude a b x) (hab.1.trans hKindA) := by
  have hMagnitude :
      normalizeMagnitude a canonical x =
        normalizeMagnitude b canonical (convertMagnitude a b x) := by
    exact (convertMagnitude_compose a b canonical x hab.2 hbc.2).symm
  cases a with
  | mk aKind aMode aScale aOffset aScaleNonzero =>
    cases b with
    | mk bKind bMode bScale bOffset bScaleNonzero =>
      cases canonical with
      | mk cKind cMode cScale cOffset cScaleNonzero =>
        simp only [normalizeQuantity, normalizeMagnitude] at *
        simp [CanonicalQuantity.mk.injEq, hMagnitude, hab.1, hab.2]

/-- Unit families form equivalence classes by semantic kind and mode. -/
def unitFamilySetoid : Setoid UnitSpec where
  r := UnitFamilyEquivalent
  iseqv := ⟨unitFamilyEquivalent_refl, unitFamilyEquivalent_symm,
    unitFamilyEquivalent_trans⟩

/-- Conversion compatibility is symmetric: a declared conversion can be
    traversed in either direction. -/
theorem unitConversionCompatible_symm
    {sig : Signature} {a b : Nat}
    (h : UnitConversionCompatible sig a b) :
    UnitConversionCompatible sig b a := by
  cases h with
  | declared source target kindSpec hs ht hk hm hkind hsource htarget =>
      exact UnitConversionCompatible.declared target source kindSpec
        ht hs hk.symm hm.symm hkind htarget hsource

/-- Compatible conversion edges compose transitively. -/
theorem unitConversionCompatible_trans
    {sig : Signature} {a b c : Nat}
    (hab : UnitConversionCompatible sig a b)
    (hbc : UnitConversionCompatible sig b c) :
    UnitConversionCompatible sig a c := by
  cases hab with
  | declared source middle kindSpec hs hm hk hmode hkind hsource hmiddle =>
    cases hbc with
    | declared middle' target kindSpec' hm' ht hk' hmode' hkind' hmiddle' htarget =>
      have hmiddleEq : middle = middle' := Option.some.inj (hm.symm.trans hm')
      subst middle'
      exact UnitConversionCompatible.declared source target kindSpec
        hs ht hk (hmode.trans hmode') hkind hsource htarget

/-- A two-edge path A → B → C agrees exactly with the direct A → C
    conversion. This is the local path-independence law for a conversion graph. -/
theorem conversion_triangle_path_consistent
    (a b c : UnitSpec) (x : Rational)
    (hab : UnitFamilyEquivalent a b)
    (hbc : UnitFamilyEquivalent b c) :
    convertMagnitude b c (convertMagnitude a b x) =
      convertMagnitude a c x := by
  exact convertMagnitude_compose a b c x hab.2 hbc.2

/-- A quantity operator is dimensionally and semantically admissible when
    its operand kinds and dimensions match their declarations, the operator
    accepts those kinds, and its computed result matches a declared result kind. -/
inductive QuantityOperatorCompatible (sig : Signature) (operator : Nat) :
    List Int → Nat → List Int → Nat → List Int → Nat → Prop where
  | declared (leftDimension rightDimension resultDimension : List Int)
      (leftKind rightKind resultKind : Nat)
      (operatorSpec : QuantityOperatorSpec)
      (leftSpec rightSpec resultSpec : QuantityKindSpec) :
      sig.quantityOperators operator = some operatorSpec →
      operatorSpec.leftKind = leftKind →
      operatorSpec.rightKind = rightKind →
      operatorSpec.resultKind = resultKind →
      semanticKindsAllowed operatorSpec.semanticPolicy
        leftKind rightKind resultKind →
      sig.quantityKinds leftKind = some leftSpec →
      sig.quantityKinds rightKind = some rightSpec →
      sig.quantityKinds resultKind = some resultSpec →
      leftSpec.dimension = leftDimension →
      rightSpec.dimension = rightDimension →
      resultSpec.dimension = resultDimension →
      DimensionWellFormed sig leftDimension →
      DimensionWellFormed sig rightDimension →
      DimensionWellFormed sig resultDimension →
      applyDimensionRule operatorSpec.dimensionRule
        leftDimension rightDimension = some resultDimension →
      QuantityOperatorCompatible sig operator
        leftDimension leftKind rightDimension rightKind
        resultDimension resultKind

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
      QuantityWellFormed sig payload dimension kind →
      HasType Γ sig (.literal dimension kind payload)
        (.quantity dimension kind) []
  | variable (name : Nat) (ty : Ty) :
      lookupTy Γ name = some ty →
      HasType Γ sig (.variable name) ty []
  | binary (operator : Nat) (left right : Expr) (spec : BinarySpec)
      (leftEffects rightEffects : List Nat) :
      sig.binaryRules operator = some spec →
      (∀ dimension kind, spec.resultTy ≠ .quantity dimension kind) →
      HasType Γ sig left spec.leftTy leftEffects →
      HasType Γ sig right spec.rightTy rightEffects →
      AllDeclared sig spec.failures →
      HasType Γ sig (.binary operator left right) spec.resultTy
        (leftEffects ++ rightEffects ++ spec.failures)
  | quantityBinary (operator : Nat) (left right : Expr)
      (leftDimension rightDimension resultDimension : List Int)
      (leftKind rightKind resultKind : Nat)
      (leftEffects rightEffects : List Nat) :
      QuantityOperatorCompatible sig operator
        leftDimension leftKind rightDimension rightKind
        resultDimension resultKind →
      HasType Γ sig left (.quantity leftDimension leftKind) leftEffects →
      HasType Γ sig right (.quantity rightDimension rightKind) rightEffects →
      HasType Γ sig (.binary operator left right)
        (.quantity resultDimension resultKind) (leftEffects ++ rightEffects)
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
      QuantityWellFormed sig payload dimension kind →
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
      ⟨(1 : Rat) / 2⟩
      ⟨(2 : Rat) / 4⟩ := by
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
  dimensionArity := 3
  quantityKinds := fun kind =>
    if kind = 42 then some ⟨[1, 0, 0]⟩
    else if kind = 43 then some ⟨[2, 0, 0]⟩
    else if kind = 44 then some ⟨[0, 0, 0]⟩
    else if kind = 50 then some ⟨[0, 0, 1]⟩
    else if kind = 51 then some ⟨[0, 0, 1]⟩
    else none
  units := fun unit =>
    if unit = 100 then some ⟨50, .affinePoint, Rational.one, ⟨27315 / 100⟩, by norm_num⟩
    else if unit = 101 then some ⟨50, .affinePoint, Rational.one, Rational.zero, by norm_num⟩
    else if unit = 102 then some ⟨51, .affineDelta, Rational.one, Rational.zero, by norm_num⟩
    else if unit = 103 then some ⟨51, .affineDelta, Rational.one, Rational.zero, by norm_num⟩
    else if unit = 104 then some ⟨50, .affinePoint, ⟨5 / 9⟩, ⟨45967 / 180⟩, by norm_num⟩
    else if unit = 105 then some ⟨42, .linear, ⟨1 / 100⟩, Rational.zero, by norm_num⟩
    else if unit = 106 then some ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩
    else none
  canonicalUnits := fun kind mode =>
    if kind = 42 && mode = .linear then some 106
    else if kind = 50 && mode = .affinePoint then some 101
    else if kind = 51 && mode = .affineDelta then some 103
    else none
  quantityOperators := fun operator =>
    if operator = 1 then some ⟨42, 42, 42, .sameKind, .preserve⟩
    else if operator = 2 then some ⟨42, 42, 43, .declaredMapping, .multiply⟩
    else if operator = 3 then some ⟨42, 42, 44, .declaredMapping, .divide⟩
    else if operator = 4 then some ⟨50, 51, 50, .declaredMapping, .preserve⟩
    else if operator = 5 then some ⟨50, 50, 51, .declaredMapping, .preserve⟩
    else if operator = 6 then some ⟨50, 51, 50, .sameKind, .preserve⟩
    else none
  binaryRules := fun _ => none
  functionRules := fun _ => none
  declaredFailures := [7, 9]

/-- The signature selects metre (unit 106) as the canonical linear
    representation for length quantities. -/
theorem metre_is_declared_canonical_length_unit :
    CanonicalUnitDeclared rationalTestSignature 42 .linear 106 := by
  apply CanonicalUnitDeclared.declared
    (unit := ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
    (kindSpec := ⟨[1, 0, 0]⟩)
    (quantitySpec := ⟨[1, 0, 0]⟩)
  all_goals simp [rationalTestSignature, Rational.one, Rational.zero,
    DimensionWellFormed]

/-- 100 centimetres and 1 metre normalize to the same exact canonical
    magnitude in the signature's metre-based length representation. -/
theorem centimetre_and_metre_normalize_equally :
    normalizeMagnitude
      (Option.getD (rationalTestSignature.units 105)
        ⟨42, .linear, ⟨1 / 100⟩, Rational.zero, by norm_num⟩)
      (Option.getD (rationalTestSignature.units 106)
        ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
      ⟨100⟩ =
    normalizeMagnitude
      (Option.getD (rationalTestSignature.units 106)
        ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
      (Option.getD (rationalTestSignature.units 106)
        ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
      ⟨1⟩ := by
  norm_num [normalizeMagnitude, convertMagnitude, effectiveUnitOffset,
    rationalTestSignature, Rational.one, Rational.zero]

/-- Canonical normalization of a canonical unit is idempotent. -/
theorem canonical_normalization_idempotent
    (canonical : UnitSpec) (x : Rational) :
    normalizeMagnitude canonical canonical
      (normalizeMagnitude canonical canonical x) = x := by
  simp [normalizeMagnitude, convertMagnitude_identity]

/-- 100 centimetres and 1 metre denote semantically equivalent
    canonical quantities after normalization. -/
theorem centimetre_metre_canonical_quantity_equivalent :
    CanonicalQuantityEquivalent
      (normalizeQuantity
        (Option.getD (rationalTestSignature.units 105)
          ⟨42, .linear, ⟨1 / 100⟩, Rational.zero, by norm_num⟩)
        (Option.getD (rationalTestSignature.units 106)
          ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
        106 [1, 0, 0] ⟨100⟩ rfl)
      (normalizeQuantity
        (Option.getD (rationalTestSignature.units 106)
          ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
        (Option.getD (rationalTestSignature.units 106)
          ⟨42, .linear, Rational.one, Rational.zero, by norm_num⟩)
        106 [1, 0, 0] ⟨1⟩ rfl) := by
  apply canonical_quantity_ext
  · norm_num [normalizeQuantity, normalizeMagnitude, convertMagnitude,
      effectiveUnitOffset, rationalTestSignature, Rational.one, Rational.zero]
  · rfl
  · rfl
  · rfl
  · rfl

/-- A declared kind admits a quantity with its exact declared dimensions. -/
/-- Multiplying two length dimensions produces an area dimension. -/
theorem length_times_length_dimension :
    applyDimensionRule .multiply [1, 0, 0] [1, 0, 0] =
      some [2, 0, 0] := by
  rfl

/-- Dividing length by length produces a dimensionless result. -/
theorem length_divided_by_length_dimension :
    applyDimensionRule .divide [1, 0, 0] [1, 0, 0] =
      some [0, 0, 0] := by
  rfl

/-- Addition-style preservation requires identical dimensions. -/
theorem preserve_rejects_mismatched_dimensions :
    applyDimensionRule .preserve [1, 0, 0] [0, 1, 0] = none := by
  rfl

/-- Componentwise dimensional arithmetic rejects vectors with different
    basis arities instead of silently truncating or padding them. -/
theorem multiplication_rejects_dimension_arity_mismatch :
    applyDimensionRule .multiply [1, 0] [0, 1, 0] = none := by
  rfl

/-- The signature's declared multiplication operator accepts length × length
    and returns the declared area kind. -/
theorem length_multiplication_operator_compatible :
    QuantityOperatorCompatible rationalTestSignature 2
      [1, 0, 0] 42 [1, 0, 0] 42 [2, 0, 0] 43 := by
  apply QuantityOperatorCompatible.declared
  all_goals simp [rationalTestSignature, DimensionWellFormed,
    applyDimensionRule, combineDimensionVectors]

/-- The signature's declared division operator accepts length ÷ length
    and returns the declared dimensionless kind. -/
theorem length_division_operator_compatible :
    QuantityOperatorCompatible rationalTestSignature 3
      [1, 0, 0] 42 [1, 0, 0] 42 [0, 0, 0] 44 := by
  apply QuantityOperatorCompatible.declared
  all_goals simp [rationalTestSignature, DimensionWellFormed,
    applyDimensionRule, combineDimensionVectors]

/-- An explicit semantic mapping can express affine addition:
    absolute temperature plus a temperature difference is absolute temperature. -/
theorem absolute_plus_delta_temperature_allowed :
    QuantityOperatorCompatible rationalTestSignature 4
      [0, 0, 1] 50 [0, 0, 1] 51 [0, 0, 1] 50 := by
  apply QuantityOperatorCompatible.declared
  all_goals simp [rationalTestSignature, DimensionWellFormed,
    applyDimensionRule, combineDimensionVectors, semanticKindsAllowed]

/-- An explicit semantic mapping can express affine subtraction:
    absolute temperature minus absolute temperature is a temperature difference. -/
theorem absolute_minus_absolute_temperature_allowed :
    QuantityOperatorCompatible rationalTestSignature 5
      [0, 0, 1] 50 [0, 0, 1] 50 [0, 0, 1] 51 := by
  apply QuantityOperatorCompatible.declared
  all_goals simp [rationalTestSignature, DimensionWellFormed,
    applyDimensionRule, combineDimensionVectors, semanticKindsAllowed]

/-- The same-kind policy rejects adding two absolute temperatures when
    the declared operator expects a temperature difference on the right. -/
theorem affine_operator_rejects_wrong_right_kind :
    ¬ QuantityOperatorCompatible rationalTestSignature 4
      [0, 0, 1] 50 [0, 0, 1] 50 [0, 0, 1] 50 := by
  intro h
  cases h with
  | declared _ _ _ _ _ _ _ _ hOperator hLeft hRight hResult hPolicy _ _ _ _ _ _ _ _ _ =>
      simp [rationalTestSignature] at hRight

/-- The homogeneous same-kind policy rejects an operator declaration
    that mixes distinct operand kinds. -/
theorem same_kind_policy_rejects_mixed_operands :
    ¬ QuantityOperatorCompatible rationalTestSignature 6
      [0, 0, 1] 50 [0, 0, 1] 51 [0, 0, 1] 50 := by
  intro h
  cases h with
  | declared _ _ _ _ _ _ _ _ _ _ _ _ hPolicy _ _ _ _ _ _ _ _ _ =>
      simp [semanticKindsAllowed] at hPolicy

/-- Zero Celsius converts exactly to 273.15 Kelvin. -/
theorem celsius_zero_to_kelvin :
    convertMagnitude
      (Option.getD (rationalTestSignature.units 100)
        ⟨50, .affinePoint, Rational.one, ⟨27315 / 100⟩, by norm_num⟩)
      (Option.getD (rationalTestSignature.units 101)
        ⟨50, .affinePoint, Rational.one, Rational.zero, by norm_num⟩)
      Rational.zero = ⟨27315 / 100⟩ := by
  norm_num [convertMagnitude, rationalTestSignature, Rational.zero,
    Rational.one, Rational.add, Rational.multiply, Rational.subtract,
    Rational.divide]

/-- 273.15 Kelvin converts exactly back to zero Celsius. -/
theorem kelvin_273_15_to_celsius_zero :
    convertMagnitude
      (Option.getD (rationalTestSignature.units 101)
        ⟨50, .affinePoint, Rational.one, Rational.zero, by norm_num⟩)
      (Option.getD (rationalTestSignature.units 100)
        ⟨50, .affinePoint, Rational.one, ⟨27315 / 100⟩, by norm_num⟩)
      ⟨27315 / 100⟩ = Rational.zero := by
  norm_num [convertMagnitude, rationalTestSignature, Rational.zero,
    Rational.one, Rational.add, Rational.multiply, Rational.subtract,
    Rational.divide]

/-- Temperature differences convert by scale only: a ten-degree Celsius
    difference remains ten kelvin, with no affine offset applied. -/
theorem delta_celsius_to_delta_kelvin :
    convertMagnitude
      (Option.getD (rationalTestSignature.units 102)
        ⟨51, .affineDelta, Rational.one, Rational.zero, by norm_num⟩)
      (Option.getD (rationalTestSignature.units 103)
        ⟨51, .affineDelta, Rational.one, Rational.zero, by norm_num⟩)
      ⟨10⟩ = ⟨10⟩ := by
  norm_num [convertMagnitude, rationalTestSignature, Rational.one,
    Rational.zero, Rational.multiply, Rational.divide]

/-- Celsius and Fahrenheit absolute temperatures are compatible units of
    the same semantic kind and affine mode. -/
theorem celsius_fahrenheit_units_compatible :
    UnitConversionCompatible rationalTestSignature 100 104 := by
  apply UnitConversionCompatible.declared
    (source := ⟨50, .affinePoint, Rational.one, ⟨27315 / 100⟩, by norm_num⟩)
    (target := ⟨50, .affinePoint, ⟨5 / 9⟩, ⟨45967 / 180⟩, by norm_num⟩)
    (kindSpec := ⟨[0, 0, 1]⟩)
  all_goals simp [rationalTestSignature, Rational.one, Rational.zero]

theorem declared_quantity_well_formed :
    QuantityWellFormed rationalTestSignature (Rational.ofInt 3)
      [1, 0, 0] 42 := by
  apply QuantityWellFormed.declared
  · simp [rationalTestSignature]
  · simp [DimensionWellFormed, rationalTestSignature]
  · rfl

/-- An undeclared semantic kind cannot be used to construct a quantity. -/
theorem undeclared_quantity_kind_rejected :
    ¬ QuantityWellFormed rationalTestSignature (Rational.ofInt 3)
      [1, 0, 0] 99 := by
  intro h
  cases h with
  | declared _ _ _ _ hKind _ _ =>
      simp [rationalTestSignature] at hKind

/-- A declared kind cannot be paired with a different dimension vector. -/
theorem mismatched_quantity_dimension_rejected :
    ¬ QuantityWellFormed rationalTestSignature (Rational.ofInt 3)
      [0, 1, 0] 42 := by
  intro h
  cases h with
  | declared _ _ _ spec hKind _ hDimension =>
      simp [rationalTestSignature] at hKind
      subst spec
      simp at hDimension

/-- Result success must contain a value of its declared payload type and keeps
    the precise error set in the resulting type. -/
theorem nested_result_success_typed :
    ValueHasType rationalTestSignature
      (.resultSuccess (.quantity [] 42) [7, 9]
        (.quantity [] 42 (Rational.ofInt 3)))
      (.result (.quantity [] 42) [7, 9]) := by
  apply ValueHasType.resultSuccess
  · apply ValueHasType.quantity
    exact declared_quantity_well_formed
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



/-- Non-strict ordering is defined only within one canonical semantic
    family, just like strict ordering. -/
def CanonicalQuantityLE (a b : CanonicalQuantity) : Prop :=
  CanonicalQuantitiesComparable a b ∧ a.magnitude.value ≤ b.magnitude.value

theorem canonicalQuantityComparable_refl (a : CanonicalQuantity) :
    CanonicalQuantitiesComparable a a := ⟨rfl, rfl, rfl, rfl⟩

theorem canonicalQuantityLE_refl (a : CanonicalQuantity) :
    CanonicalQuantityLE a a :=
  ⟨canonicalQuantityComparable_refl a, le_rfl⟩

theorem canonicalQuantityLE_trans
    {a b c : CanonicalQuantity}
    (hab : CanonicalQuantityLE a b)
    (hbc : CanonicalQuantityLE b c) :
    CanonicalQuantityLE a c := by
  refine ⟨?_, le_trans hab.2 hbc.2⟩
  exact ⟨hab.1.1.trans hbc.1.1,
    hab.1.2.1.trans hbc.1.2.1,
    hab.1.2.2.1.trans hbc.1.2.2.1,
    hab.1.2.2.2.trans hbc.1.2.2.2⟩

/-- Antisymmetry: mutually non-strictly ordered quantities are
    canonically semantically equivalent. -/
theorem canonicalQuantityLE_antisymm
    {a b : CanonicalQuantity}
    (hab : CanonicalQuantityLE a b)
    (hba : CanonicalQuantityLE b a) :
    CanonicalQuantityEquivalent a b := by
  exact ⟨le_antisymm hab.2 hba.2,
    hab.1.1, hab.1.2.1, hab.1.2.2.1, hab.1.2.2.2⟩

/-- Within a compatible canonical family, either a ≤ b or b ≤ a. -/
theorem canonicalQuantityLE_total
    {a b : CanonicalQuantity}
    (hComparable : CanonicalQuantitiesComparable a b) :
    CanonicalQuantityLE a b ∨ CanonicalQuantityLE b a := by
  rcases le_total a.magnitude.value b.magnitude.value with h | h
  · exact Or.inl ⟨hComparable, h⟩
  · exact Or.inr ⟨⟨hComparable.1.symm, hComparable.2.1.symm,
      hComparable.2.2.1.symm, hComparable.2.2.2.symm⟩, h⟩

/-- Non-strict ordering decomposes into strict ordering or semantic equality. -/
theorem canonicalQuantityLE_iff_LT_or_equivalent
    (a b : CanonicalQuantity) :
    CanonicalQuantityLE a b ↔
      CanonicalQuantityLT a b ∨ CanonicalQuantityEquivalent a b := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h.2 with hlt | heq
    · exact Or.inl ⟨h.1, hlt⟩
    · exact Or.inr ⟨heq, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩
  · intro h
    rcases h with hlt | heq
    · exact ⟨hlt.1, le_of_lt hlt.2⟩
    · exact ⟨⟨heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩,
        le_of_eq heq.1⟩

/-- Equality interaction: a and b are semantically equivalent exactly
    when each is non-strictly ordered below the other. -/
theorem canonicalQuantityEquivalent_iff_mutual_LE
    (a b : CanonicalQuantity) :
    CanonicalQuantityEquivalent a b ↔
      CanonicalQuantityLE a b ∧ CanonicalQuantityLE b a := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
        le_of_eq h.1⟩
    · exact ⟨⟨h.2.1.symm, h.2.2.1.symm,
        h.2.2.2.1.symm, h.2.2.2.2.symm⟩, le_of_eq h.1.symm⟩
  · rintro ⟨hab, hba⟩
    exact canonicalQuantityLE_antisymm hab hba

/-- Strict order implies non-strict order. -/
theorem canonicalQuantityLT_implies_LE
    {a b : CanonicalQuantity} (h : CanonicalQuantityLT a b) :
    CanonicalQuantityLE a b :=
  ⟨h.1, le_of_lt h.2⟩

/-- A non-strict comparison in both directions cannot be strict. -/
theorem canonicalQuantityLE_not_both_strict
    {a b : CanonicalQuantity}
    (hab : CanonicalQuantityLE a b)
    (hba : CanonicalQuantityLE b a) :
    ¬ CanonicalQuantityLT a b := by
  intro hlt
  exact (lt_irrefl a.magnitude.value)
    (lt_of_lt_of_le hlt.2 hba.2)



/-! ## Quantity arithmetic and order interaction -/

/-- Exact rational addition is monotone in either operand. -/
theorem Rational.add_left_mono (a : Rational) :
    Monotone (fun b : Rational => (Rational.add a b).value) := by
  intro b c h
  exact add_le_add_left h a.value

theorem Rational.add_right_mono (a : Rational) :
    Monotone (fun b : Rational => (Rational.add b a).value) := by
  intro b c h
  exact add_le_add_right h a.value

/-- Subtraction is monotone in its left operand. -/
theorem Rational.subtract_left_mono (a : Rational) :
    Monotone (fun b : Rational => (Rational.subtract b a).value) := by
  intro b c h
  exact sub_le_sub_right h a.value

/-- Subtraction reverses order in its right operand. -/
theorem Rational.subtract_right_antitone (a : Rational) :
    Antitone (fun b : Rational => (Rational.subtract a b).value) := by
  intro b c h
  exact sub_le_sub_left h a.value

/-- Multiplication by a nonnegative rational preserves order. -/
theorem Rational.multiply_left_mono_of_nonneg
    (a : Rational) (ha : 0 ≤ a.value) :
    Monotone (fun b : Rational => (Rational.multiply a b).value) := by
  intro b c h
  exact mul_le_mul_of_nonneg_left h ha

/-- Multiplication by a nonpositive rational reverses order. -/
theorem Rational.multiply_left_antitone_of_nonpos
    (a : Rational) (ha : a.value ≤ 0) :
    Antitone (fun b : Rational => (Rational.multiply a b).value) := by
  intro b c h
  exact mul_le_mul_of_nonpos_left h ha

/-- Multiplication by a nonzero rational is strictly monotone when positive. -/
theorem Rational.multiply_left_strictMono_of_pos
    (a : Rational) (ha : 0 < a.value) :
    StrictMono (fun b : Rational => (Rational.multiply a b).value) := by
  intro b c h
  exact mul_lt_mul_of_pos_left h ha

/-- Multiplication by a negative rational is strictly order reversing. -/
theorem Rational.multiply_left_strictAnti_of_neg
    (a : Rational) (ha : a.value < 0) :
    StrictAnti (fun b : Rational => (Rational.multiply a b).value) := by
  intro b c h
  exact mul_lt_mul_of_neg_left h ha

 /-- Addition is admissible only within one canonical semantic family.
    Absolute affine points are excluded: adding two temperatures, for
    example, is not a well-defined affine operation. Linear quantities and
    affine differences remain addable within their own family. -/
def CanonicalQuantityAdditionCompatible
    (a b : CanonicalQuantity) : Prop :=
  CanonicalQuantitiesComparable a b ∧ a.mode ≠ UnitMode.affinePoint

/-- Compatibility is preserved when either operand is replaced by a
    semantically equivalent canonical quantity. -/
theorem canonicalQuantityAdditionCompatible_congr
    {a a' b b' : CanonicalQuantity}
    (ha : CanonicalQuantityEquivalent a a')
    (hb : CanonicalQuantityEquivalent b b')
    (h : CanonicalQuantityAdditionCompatible a b) :
    CanonicalQuantityAdditionCompatible a' b' := by
  rcases h with ⟨hComparable, hNotPoint⟩
  refine ⟨?_, ?_⟩
  · exact ⟨ha.2.1.symm.trans (hComparable.1.trans hb.2.1),
      ha.2.2.1.symm.trans (hComparable.2.1.trans hb.2.2.1),
      ha.2.2.2.1.symm.trans (hComparable.2.2.1.trans hb.2.2.2.1),
      ha.2.2.2.2.symm.trans (hComparable.2.2.2.2.trans hb.2.2.2.2)⟩
  · intro hPoint
    apply hNotPoint
    exact ha.2.2.2.1.symm.trans hPoint

/-- Canonical addition retains the shared family metadata and adds exact
    normalized magnitudes. -/
def canonicalQuantityAdd (a b : CanonicalQuantity)
    (_h : CanonicalQuantityAdditionCompatible a b) : CanonicalQuantity where
  magnitude := Rational.add a.magnitude b.magnitude
  dimension := a.dimension
  semanticKind := a.semanticKind
  mode := a.mode
  canonicalUnitId := a.canonicalUnitId

/-- Canonical addition respects semantic equivalence of both operands.
    Therefore its result depends on the quantities, not their records'
    incidental representation. -/
theorem canonicalQuantityAdd_respects_equivalence
    {a a' b b' : CanonicalQuantity}
    (ha : CanonicalQuantityEquivalent a a')
    (hb : CanonicalQuantityEquivalent b b')
    (hab : CanonicalQuantityAdditionCompatible a b) :
    CanonicalQuantityEquivalent
      (canonicalQuantityAdd a b hab)
      (canonicalQuantityAdd a' b'
        (canonicalQuantityAdditionCompatible_congr ha hb hab)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Rational.add_respects_equivalence ha.1 hb.1
  · exact ha.2.1
  · exact ha.2.2.1
  · exact ha.2.2.2.1
  · exact ha.2.2.2.2

/-- Canonical addition retains the shared family metadata and adds exact
    normalized magnitudes. -/
def canonicalQuantityAdd (a b : CanonicalQuantity)
    (_h : CanonicalQuantityAdditionCompatible a b) : CanonicalQuantity where
  magnitude := Rational.add a.magnitude b.magnitude
  dimension := a.dimension
  semanticKind := a.semanticKind
  mode := a.mode
  canonicalUnitId := a.canonicalUnitId

theorem canonicalQuantityAdd_order_preserving_left
    (a b c : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b)
    (hac : CanonicalQuantityAdditionCompatible a c)
    (hbc : CanonicalQuantitiesComparable b c)
    (hOrder : b.magnitude.value ≤ c.magnitude.value) :
    (canonicalQuantityAdd a b hab).magnitude.value ≤
      (canonicalQuantityAdd a c hac).magnitude.value := by
  exact add_le_add_left hOrder a.magnitude.value

theorem canonicalQuantityAdd_strict_order_preserving_left
    (a b c : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b)
    (hac : CanonicalQuantityAdditionCompatible a c)
    (hOrder : b.magnitude.value < c.magnitude.value) :
    (canonicalQuantityAdd a b hab).magnitude.value <
      (canonicalQuantityAdd a c hac).magnitude.value := by
  exact add_lt_add_left hOrder a.magnitude.value

/-- Subtracting a fixed compatible quantity preserves order in the
    minuend. -/
theorem canonicalQuantitySubtract_order_preserving_left
    (a b c : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b)
    (hac : CanonicalQuantityAdditionCompatible a c)
    (hOrder : b.magnitude.value ≤ c.magnitude.value) :
    (Rational.subtract b.magnitude a.magnitude).value ≤
      (Rational.subtract c.magnitude a.magnitude).value := by
  exact sub_le_sub_right hOrder a.magnitude.value

/-- Increasing the subtrahend reverses the order of the difference. -/
theorem canonicalQuantitySubtract_order_reversing_right
    (a b c : CanonicalQuantity)
    (hab : CanonicalQuantityAdditionCompatible a b)
    (hac : CanonicalQuantityAdditionCompatible a c)
    (hOrder : b.magnitude.value ≤ c.magnitude.value) :
    (Rational.subtract a.magnitude c.magnitude).value ≤
      (Rational.subtract a.magnitude b.magnitude).value := by
  exact sub_le_sub_left hOrder a.magnitude.value

/-- The declared operator compatibility judgment remains the gate for
    operations whose result kind or dimensions differ from their operands. -/
theorem quantityOperatorCompatibility_is_required
    {sig : Signature} {operator : Nat}
    {ld rd resultD : List Int} {lk rk resultK : Nat}
    (h : QuantityOperatorCompatible sig operator ld lk rd rk resultD resultK) :
    ∃ spec, sig.quantityOperators operator = some spec ∧
      spec.leftKind = lk ∧ spec.rightKind = rk ∧
      spec.resultKind = resultK := by
  cases h with
  | declared _ _ _ _ _ _ spec _ hSpec hLeft hRight hResult _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨spec, hSpec, hLeft, hRight, hResult⟩



/-! ## Signed multiplication and division order laws -/

namespace Rational

/-- Multiplication by a positive rational is strictly order preserving. -/
theorem multiply_left_strictMono_of_pos
    (a : Rational) (ha : 0 < a.value) :
    StrictMono (fun b : Rational => (multiply a b).value) := by
  intro b c h
  change a.value * b.value < a.value * c.value
  exact mul_lt_mul_of_pos_left h ha

/-- Multiplication by a negative rational strictly reverses order. -/
theorem multiply_left_strictAnti_of_neg
    (a : Rational) (ha : a.value < 0) :
    StrictAnti (fun b : Rational => (multiply a b).value) := by
  intro b c h
  change a.value * c.value < a.value * b.value
  exact mul_lt_mul_of_neg_left h ha

/-- A nonnegative multiplier preserves non-strict order. -/
theorem multiply_left_mono_of_nonneg
    (a : Rational) (ha : 0 ≤ a.value) :
    Monotone (fun b : Rational => (multiply a b).value) := by
  intro b c h
  change a.value * b.value ≤ a.value * c.value
  exact mul_le_mul_of_nonneg_left h ha

/-- A nonpositive multiplier reverses non-strict order. -/
theorem multiply_left_antitone_of_nonpos
    (a : Rational) (ha : a.value ≤ 0) :
    Antitone (fun b : Rational => (multiply a b).value) := by
  intro b c h
  change a.value * c.value ≤ a.value * b.value
  exact mul_le_mul_of_nonpos_left h ha

/-- Multiplication by zero collapses every pair to equal results. -/
theorem multiply_zero_left (a : Rational) :
    multiply zero a = zero := by
  apply Rational.ext
  simp [multiply, zero]

/-- Division is defined only with explicit evidence that the divisor is
    nonzero; this wrapper theorem exposes that precondition to callers. -/
theorem divide_requires_nonzero (a b : Rational) (h : b.value ≠ 0) :
    (divide a b h).value = a.value / b.value := rfl

/-- Division by a positive fixed rational preserves non-strict order. -/
theorem divide_right_mono_of_pos
    (d : Rational) (hd : 0 < d.value) :
    Monotone (fun n : Rational => (divide n d (ne_of_gt hd)).value) := by
  intro a b hab
  change a.value / d.value ≤ b.value / d.value
  exact div_le_div_of_nonneg_right hab (le_of_lt hd)

/-- Division by a positive fixed rational preserves strict order. -/
theorem divide_right_strictMono_of_pos
    (d : Rational) (hd : 0 < d.value) :
    StrictMono (fun n : Rational => (divide n d (ne_of_gt hd)).value) := by
  intro a b hab
  change a.value / d.value < b.value / d.value
  exact div_lt_div_of_pos_right hab hd

/-- Division by a negative fixed rational reverses non-strict order. -/
theorem divide_right_antitone_of_neg
    (d : Rational) (hd : d.value < 0) :
    Antitone (fun n : Rational => (divide n d (ne_of_gt (ne_of_lt hd))).value) := by
  intro a b hab
  change b.value / d.value ≤ a.value / d.value
  exact div_le_div_of_nonpos_right hab (le_of_lt hd)

/-- Division by a negative fixed rational strictly reverses order. -/
theorem divide_right_strictAnti_of_neg
    (d : Rational) (hd : d.value < 0) :
    StrictAnti (fun n : Rational => (divide n d (ne_of_lt hd)).value) := by
  intro a b hab
  change b.value / d.value < a.value / d.value
  exact div_lt_div_of_neg_right hab hd

end Rational

/-- A signed multiplication/division law is only used after the
    operator's signature declaration has established operand and result
    semantic kinds and dimensional behavior. -/
theorem signedArithmetic_requires_declared_operator
    {sig : Signature} {operator : Nat}
    {ld rd resultD : List Int} {lk rk resultK : Nat}
    (h : QuantityOperatorCompatible sig operator ld lk rd rk resultD resultK) :
    ∃ spec, sig.quantityOperators operator = some spec ∧
      spec.leftKind = lk ∧ spec.rightKind = rk ∧ spec.resultKind = resultK := by
  cases h with
  | declared _ _ _ _ _ _ spec _ hSpec hLeft hRight hResult _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨spec, hSpec, hLeft, hRight, hResult⟩



/-! ## Exact rational intervals and sign inference -/

/-- A closed interval over exact rationals. The proof carried by the
    structure rules out malformed intervals. -/
structure RationalInterval where
  lower : Rat
  upper : Rat
  ordered : lower ≤ upper
  deriving Repr

namespace RationalInterval

def Contains (i : RationalInterval) (x : Rat) : Prop :=
  i.lower ≤ x ∧ x ≤ i.upper

def IsStrictlyPositive (i : RationalInterval) : Prop := 0 < i.lower
def IsNonnegative (i : RationalInterval) : Prop := 0 ≤ i.lower
def IsStrictlyNegative (i : RationalInterval) : Prop := i.upper < 0
def IsNonpositive (i : RationalInterval) : Prop := i.upper ≤ 0
def IsExactlyZero (i : RationalInterval) : Prop :=
  i.lower = 0 ∧ i.upper = 0
def ContainsZero (i : RationalInterval) : Prop :=
  i.lower ≤ 0 ∧ 0 ≤ i.upper

/-- Sign classification is evidence-bearing: each result carries the
    corresponding mathematical condition, rather than relying on a
    potentially unsound guess from sampled values. -/
inductive SignEvidence (i : RationalInterval) : Type where
  | positive (h : 0 < i.lower)
  | nonnegative (h : 0 ≤ i.lower)
  | negative (h : i.upper < 0)
  | nonpositive (h : i.upper ≤ 0)
  | zero (h : i.lower = 0 ∧ i.upper = 0)
  | indeterminate (h : i.lower < 0 ∧ 0 < i.upper)

def SignEvidence.SoundAt {i : RationalInterval}
    (e : SignEvidence i) (x : Rat) : Prop :=
  match e with
  | .positive _ => 0 < x
  | .nonnegative _ => 0 ≤ x
  | .negative _ => x < 0
  | .nonpositive _ => x ≤ 0
  | .zero _ => x = 0
  | .indeterminate _ => True

def inferSign (i : RationalInterval) : SignEvidence i := by
  by_cases hp : 0 < i.lower
  · exact .positive hp
  · by_cases hn : i.upper < 0
    · exact .negative hn
    · by_cases hz : i.lower = 0 ∧ i.upper = 0
      · exact .zero hz
      · by_cases hnn : 0 ≤ i.lower
        · exact .nonnegative hnn
        · by_cases hnp : i.upper ≤ 0
          · exact .nonpositive hnp
          · have hlo : i.lower < 0 := lt_of_not_ge hnn
            have hup : 0 < i.upper := lt_of_not_ge hnp
            exact .indeterminate ⟨hlo, hup⟩

 /-- Every sign classification returned by inferSign is sound for
    every value contained in its interval. Indeterminate evidence makes no
    unsupported claim about the sign of an individual contained value. -/
theorem inferSign_sound (i : RationalInterval) (x : Rat)
    (hx : Contains i x) :
    (inferSign i).SoundAt x := by
  cases inferSign i with
  | positive h => exact lt_of_lt_of_le h hx.1
  | nonnegative h => exact le_trans h hx.1
  | negative h => exact lt_of_le_of_lt hx.2 h
  | nonpositive h => exact le_trans hx.2 h
  | zero h =>
      have hlo : 0 ≤ x := by simpa [h.1] using hx.1
      have hup : x ≤ 0 := by simpa [h.2] using hx.2
      exact le_antisymm hup hlo
  | indeterminate h => trivial

inductive OrderEvidence (a b : RationalInterval) : Type where
  | less (h : a.upper < b.lower)
  | greater (h : b.upper < a.lower)
  | lessOrEqual (h : a.upper ≤ b.lower)
  | greaterOrEqual (h : b.upper ≤ a.lower)
  | overlap (h₁ : ¬ a.upper ≤ b.lower) (h₂ : ¬ b.upper ≤ a.lower)

/-- The relation guaranteed for every pair of values represented by the
    two intervals. Overlap deliberately carries no ordering claim. -/
def OrderEvidence.SoundAt {a b : RationalInterval}
    (e : OrderEvidence a b) (x y : Rat) : Prop :=
  match e with
  | .less _ => x < y
  | .greater _ => y < x
  | .lessOrEqual _ => x ≤ y
  | .greaterOrEqual _ => y ≤ x
  | .overlap _ _ => True

/-- Infer only order relations justified by separated interval bounds.
    Strict comparisons are preferred; overlapping intervals remain
    inconclusive unless a non-strict separation is established. -/
def inferOrder (a b : RationalInterval) : OrderEvidence a b := by
  by_cases hlt : a.upper < b.lower
  · exact .less hlt
  · by_cases hgt : b.upper < a.lower
    · exact .greater hgt
    · by_cases hle : a.upper ≤ b.lower
      · exact .lessOrEqual hle
      · by_cases hge : b.upper ≤ a.lower
        · exact .greaterOrEqual hge
        · exact .overlap hle hge

/-- Every inferred interval-order relation is true for all values
    contained in the compared intervals. -/
theorem inferOrder_sound (a b : RationalInterval) (x y : Rat)
    (hx : Contains a x) (hy : Contains b y) :
    (inferOrder a b).SoundAt x y := by
  cases inferOrder a b with
  | less h => exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le h hy.1)
  | greater h => exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le h hx.1)
  | lessOrEqual h => exact le_trans hx.2 (le_trans h hy.1)
  | greaterOrEqual h => exact le_trans hy.2 (le_trans h hx.1)
  | overlap h₁ h₂ => trivial

inductive ComparisonEvidence (a b : RationalInterval) : Type where
  | less (h : a.upper < b.lower)
  | equal (h₁ : a.lower = a.upper) (h₂ : b.lower = b.upper)
      (h₃ : a.lower = b.lower)
  | greater (h : b.upper < a.lower)
  | indeterminate

/-- A comparison result states the relation shared by every represented
    pair. Equality therefore requires both intervals to be singletons. -/
def ComparisonEvidence.SoundAt {a b : RationalInterval}
    (e : ComparisonEvidence a b) (x y : Rat) : Prop :=
  match e with
  | .less _ => x < y
  | .equal _ _ _ => x = y
  | .greater _ => y < x
  | .indeterminate => True

/-- Compare two intervals using only universally valid conclusions:
    strict separation, equality of matching singleton intervals, or
    indeterminate when no such conclusion is justified. -/
def inferComparison (a b : RationalInterval) : ComparisonEvidence a b := by
  by_cases hlt : a.upper < b.lower
  · exact .less hlt
  · by_cases hgt : b.upper < a.lower
    · exact .greater hgt
    · by_cases ha : a.lower = a.upper
      · by_cases hb : b.lower = b.upper
        · by_cases hab : a.lower = b.lower
          · exact .equal ha hb hab
          · exact .indeterminate
        · exact .indeterminate
      · exact .indeterminate

/-- Soundness of all four comparison outcomes for arbitrary contained
    values. -/
theorem inferComparison_sound (a b : RationalInterval) (x y : Rat)
    (hx : Contains a x) (hy : Contains b y) :
    (inferComparison a b).SoundAt x y := by
  cases inferComparison a b with
  | less h => exact lt_of_le_of_lt hx.2 (lt_of_lt_of_le h hy.1)
  | equal ha hb hab =>
      have hxEq : x = a.lower := le_antisymm
        (le_trans hx.2 ha) hx.1
      have hyEq : y = b.lower := le_antisymm
        (le_trans hy.2 hb) hy.1
      calc
        x = a.lower := hxEq
        _ = b.lower := hab
        _ = y := hyEq.symm
  | greater h => exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le h hx.1)
  | indeterminate => trivial

/-- Strict interval separation is transitive. -/
theorem definitelyLess_trans (a b c : RationalInterval)
    (hab : a.upper < b.lower) (hbc : b.upper < c.lower) :
    a.upper < c.lower :=
  lt_trans hab (lt_of_le_of_lt b.ordered hbc)

/-- Strict interval separation cannot hold in both directions. -/
theorem definitelyLess_asymm (a b : RationalInterval)
    (hab : a.upper < b.lower) : ¬ b.upper < a.lower := by
  intro hba
  exact (not_lt_of_ge (le_trans (le_trans b.ordered hba.le) hab.le)) hba

/-- Equality of singleton intervals is transitive. -/
theorem singletonEquality_trans (a b c : RationalInterval)
    (ha : a.lower = a.upper) (hb : b.lower = b.upper)
    (hc : c.lower = c.upper)
    (hab : a.lower = b.lower) (hbc : b.lower = c.lower) :
    a.lower = c.lower :=
  hab.trans hbc

theorem positive_interval_excludes_zero (i : RationalInterval)
    (h : IsStrictlyPositive i) (x : Rat) (hx : Contains i x) : 0 < x :=
  lt_of_lt_of_le h hx.1

theorem negative_interval_excludes_zero (i : RationalInterval)
    (h : IsStrictlyNegative i) (x : Rat) (hx : Contains i x) : x < 0 :=
  lt_of_le_of_lt hx.2 h

/-- Addition of closed intervals uses the exact endpoint sums. -/
def add (a b : RationalInterval) : RationalInterval where
  lower := a.lower + b.lower
  upper := a.upper + b.upper
  ordered := add_le_add a.ordered b.ordered

theorem add_sound (a b : RationalInterval) (x y : Rat)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x + y) := by
  constructor
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

/-- Subtraction uses lower(a)-upper(b) and upper(a)-lower(b). -/
def subtract (a b : RationalInterval) : RationalInterval where
  lower := a.lower - b.upper
  upper := a.upper - b.lower
  ordered := sub_le_sub a.ordered b.ordered

theorem subtract_sound (a b : RationalInterval) (x y : Rat)
    (hx : Contains a x) (hy : Contains b y) :
    Contains (subtract a b) (x - y) := by
  constructor
  · exact sub_le_sub hx.1 hy.2
  · exact sub_le_sub hx.2 hy.1

/-- Division is admitted only when the divisor interval is proved to
    exclude zero. This predicate is the gate for later interval division. -/
def DivisionSafe (i : RationalInterval) : Prop :=
  i.upper < 0 ∨ 0 < i.lower

theorem divisionSafe_excludes_zero (i : RationalInterval)
    (h : DivisionSafe i) : ¬ ContainsZero i := by
  intro hz
  rcases h with hn | hp
  · exact (not_lt_of_ge hz.2) hn
  · exact (not_lt_of_ge hz.1) hp

end RationalInterval

/-- A canonical quantity is represented by the singleton interval containing
    its exact normalized magnitude. Semantic metadata remains on the quantity
    and is checked separately before comparisons are admitted. -/
def canonicalQuantityInterval (q : CanonicalQuantity) : RationalInterval where
  lower := q.magnitude.value
  upper := q.magnitude.value
  ordered := le_rfl


/-- Equivalent source-unit representations normalize to identical interval
    representations. This closes the path from unit conversion composition
    to exact interval identity. -/
theorem normalizeQuantity_multiple_source_units_interval
    (a b canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x : Rational)
    (hab : UnitFamilyEquivalent a b)
    (hbc : UnitFamilyEquivalent b canonical)
    (hKindA : a.semanticKind = canonical.semanticKind) :
    canonicalQuantityInterval
        (normalizeQuantity a canonical unitId dimension x hKindA) =
      canonicalQuantityInterval
        (normalizeQuantity b canonical unitId dimension
          (convertMagnitude a b x) (hab.1.trans hKindA)) := by
  exact congrArg canonicalQuantityInterval
    (normalizeQuantity_multiple_source_units
      a b canonical unitId dimension x hab hbc hKindA)

/-- Both endpoints agree when the same quantity is normalized through
    different compatible source units. -/
theorem normalizeQuantity_multiple_source_units_interval_bounds
    (a b canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x : Rational)
    (hab : UnitFamilyEquivalent a b)
    (hbc : UnitFamilyEquivalent b canonical)
    (hKindA : a.semanticKind = canonical.semanticKind) :
    (canonicalQuantityInterval
        (normalizeQuantity a canonical unitId dimension x hKindA)).lower =
      (canonicalQuantityInterval
        (normalizeQuantity b canonical unitId dimension
          (convertMagnitude a b x) (hab.1.trans hKindA))).lower ∧
    (canonicalQuantityInterval
        (normalizeQuantity a canonical unitId dimension x hKindA)).upper =
      (canonicalQuantityInterval
        (normalizeQuantity b canonical unitId dimension
          (convertMagnitude a b x) (hab.1.trans hKindA))).upper := by
  have h := normalizeQuantity_multiple_source_units_interval
    a b canonical unitId dimension x hab hbc hKindA
  exact ⟨congrArg RationalInterval.lower h,
    congrArg RationalInterval.upper h⟩

/-- Canonical comparison evidence couples numerical interval comparison
    with the semantic-family compatibility requirement. -/
inductive CanonicalComparisonEvidence (a b : CanonicalQuantity) : Type where
  | less (hComparable : CanonicalQuantitiesComparable a b)
      (hMagnitude : a.magnitude.value < b.magnitude.value)
  | equal (hComparable : CanonicalQuantitiesComparable a b)
      (hMagnitude : a.magnitude.value = b.magnitude.value)
  | greater (hComparable : CanonicalQuantitiesComparable a b)
      (hMagnitude : b.magnitude.value < a.magnitude.value)
  | incomparable (h : ¬ CanonicalQuantitiesComparable a b)

/-- Compare canonical quantities only within a shared semantic family.
    Singleton interval bounds make each numerical outcome definitive. -/
def inferCanonicalComparison (a b : CanonicalQuantity) :
    CanonicalComparisonEvidence a b := by
  by_cases hComparable : CanonicalQuantitiesComparable a b
  · by_cases hlt : a.magnitude.value < b.magnitude.value
    · exact .less hComparable hlt
    · by_cases hgt : b.magnitude.value < a.magnitude.value
      · exact .greater hComparable hgt
      · have heq : a.magnitude.value = b.magnitude.value :=
          le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        exact .equal hComparable heq
  · exact .incomparable hComparable

/-- Soundness connects canonical comparison evidence to the existing
    canonical strict order and semantic equivalence judgments. -/
def CanonicalComparisonEvidence.Sound
    {a b : CanonicalQuantity}
    (e : CanonicalComparisonEvidence a b) : Prop :=
  match e with
  | .less hComparable hMagnitude =>
      CanonicalQuantityLT a b
  | .equal hComparable hMagnitude =>
      CanonicalQuantityEquivalent a b
  | .greater hComparable hMagnitude =>
      CanonicalQuantityLT b a
  | .incomparable _ => True

theorem inferCanonicalComparison_sound (a b : CanonicalQuantity) :
    (inferCanonicalComparison a b).Sound := by
  cases inferCanonicalComparison a b with
  | less hComparable hMagnitude =>
      exact ⟨hComparable, hMagnitude⟩
  | equal hComparable hMagnitude =>
      have hMagnitudeEq : a.magnitude = b.magnitude := by
        apply Rational.ext
        exact hMagnitude
      exact ⟨hMagnitudeEq, hComparable.1, hComparable.2.1,
        hComparable.2.2.1, hComparable.2.2.2⟩
  | greater hComparable hMagnitude =>
      exact ⟨hComparable, hMagnitude⟩
  | incomparable h => trivial

/-- The singleton interval representation preserves the exact magnitude
    comparison used by canonical quantity ordering. -/
theorem canonicalQuantityInterval_comparison_sound
    (a b : CanonicalQuantity) :
    (RationalInterval.inferComparison
      (canonicalQuantityInterval a) (canonicalQuantityInterval b)).SoundAt
        a.magnitude.value b.magnitude.value := by
  apply RationalInterval.inferComparison_sound
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩



/-- Strict canonical ordering is exactly strict separation of the
    singleton intervals, together with semantic-family compatibility. -/
theorem canonicalQuantityLT_iff_interval_strict_order
    (a b : CanonicalQuantity) :
    CanonicalQuantityLT a b ↔
      CanonicalQuantitiesComparable a b ∧
        (canonicalQuantityInterval a).upper <
          (canonicalQuantityInterval b).lower := by
  rfl

/-- Non-strict canonical ordering is exactly the corresponding non-strict
    singleton-interval bound, with the same compatibility guard. -/
theorem canonicalQuantityLE_iff_interval_non_strict_order
    (a b : CanonicalQuantity) :
    CanonicalQuantityLE a b ↔
      CanonicalQuantitiesComparable a b ∧
        (canonicalQuantityInterval a).upper ≤
          (canonicalQuantityInterval b).lower := by
  rfl

/-- Semantic equivalence decomposes into matching normalized magnitude
    and matching semantic-family metadata. -/
theorem canonicalQuantityEquivalent_iff_comparable_and_same_magnitude
    (a b : CanonicalQuantity) :
    CanonicalQuantityEquivalent a b ↔
      CanonicalQuantitiesComparable a b ∧ a.magnitude = b.magnitude := by
  constructor
  · intro h
    exact ⟨⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, h.1⟩
  · intro h
    exact ⟨h.2, h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

/-- Normalization and interval embedding commute definitionally: the
    singleton interval stores precisely the normalized magnitude. -/
theorem normalizeQuantity_interval_bounds
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (magnitude : Rational)
    (hKind : source.semanticKind = canonical.semanticKind) :
    (canonicalQuantityInterval
      (normalizeQuantity source canonical unitId dimension magnitude hKind)).lower =
        (convertMagnitude source canonical magnitude).value ∧
    (canonicalQuantityInterval
      (normalizeQuantity source canonical unitId dimension magnitude hKind)).upper =
        (convertMagnitude source canonical magnitude).value := by
  exact ⟨rfl, rfl⟩

/-- For compatible normalized quantities, interval strict-order evidence
    and the canonical strict-order judgment are interchangeable. -/
theorem canonical_interval_order_iff_canonical_LT
    (a b : CanonicalQuantity)
    (h : CanonicalQuantitiesComparable a b) :
    (canonicalQuantityInterval a).upper <
        (canonicalQuantityInterval b).lower ↔
      CanonicalQuantityLT a b := by
  constructor
  · intro hlt
    exact ⟨h, hlt⟩
  · exact fun hlt => hlt.2

/-- Strict order of source magnitudes is preserved and reflected by
    normalization into a compatible positive-scale canonical unit. -/
theorem normalizeQuantity_strictOrderEmbedding
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x y : Rational)
    (hKind : source.semanticKind = canonical.semanticKind)
    (hMode : source.mode = canonical.mode)
    (hSourcePositive : 0 < source.scale.value)
    (hCanonicalPositive : 0 < canonical.scale.value) :
    CanonicalQuantityLT
      (normalizeQuantity source canonical unitId dimension x hKind)
      (normalizeQuantity source canonical unitId dimension y hKind) ↔
        x.value < y.value := by
  constructor
  · intro h
    exact (normalizeMagnitude_orderEmbedding source canonical
      hSourcePositive hCanonicalPositive x y).mp h.2
  · intro h
    apply And.intro
    · exact ⟨rfl, rfl, hMode, rfl⟩
    · exact normalizeMagnitude_strictMono source canonical x y
        hSourcePositive hCanonicalPositive h

/-- Non-strict order is likewise preserved and reflected by compatible
    positive-scale normalization. -/
theorem normalizeQuantity_nonStrictOrderEmbedding
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x y : Rational)
    (hKind : source.semanticKind = canonical.semanticKind)
    (hMode : source.mode = canonical.mode)
    (hSourcePositive : 0 < source.scale.value)
    (hCanonicalPositive : 0 < canonical.scale.value) :
    CanonicalQuantityLE
      (normalizeQuantity source canonical unitId dimension x hKind)
      (normalizeQuantity source canonical unitId dimension y hKind) ↔
        x.value ≤ y.value := by
  constructor
  · intro h
    by_contra hnot
    have hreverse : y.value < x.value := lt_of_not_ge hnot
    have hnormalized := normalizeMagnitude_strictMono source canonical y x
      hSourcePositive hCanonicalPositive hreverse
    exact (not_lt_of_ge h.2) hnormalized
  · intro h
    exact ⟨⟨rfl, rfl, hMode, rfl⟩,
      (normalizeMagnitude_strictMono source canonical x y
        hSourcePositive hCanonicalPositive h) |>.le⟩

/-- Interval endpoint comparison after normalization is equivalent to
    the original source-magnitude ordering. This closes the chain from
    source units through canonical quantities to interval reasoning. -/
theorem normalizeQuantity_interval_orderEmbedding
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x y : Rational)
    (hKind : source.semanticKind = canonical.semanticKind)
    (hMode : source.mode = canonical.mode)
    (hSourcePositive : 0 < source.scale.value)
    (hCanonicalPositive : 0 < canonical.scale.value) :
    (canonicalQuantityInterval
      (normalizeQuantity source canonical unitId dimension x hKind)).upper <
    (canonicalQuantityInterval
      (normalizeQuantity source canonical unitId dimension y hKind)).lower
      ↔ x.value < y.value := by
  simpa [canonicalQuantityInterval, normalizeQuantity] using
    (normalizeMagnitude_orderEmbedding source canonical
      hSourcePositive hCanonicalPositive x y)

/-- The normalized quantities retain the declared semantic family used
    by the comparison guard. -/
theorem normalizeQuantity_comparable
    (source canonical : UnitSpec) (unitId : Nat)
    (dimension : List Int) (x y : Rational)
    (hKind : source.semanticKind = canonical.semanticKind)
    (hMode : source.mode = canonical.mode) :
    CanonicalQuantitiesComparable
      (normalizeQuantity source canonical unitId dimension x hKind)
      (normalizeQuantity source canonical unitId dimension y hKind) := by
  exact ⟨rfl, rfl, hMode, rfl⟩

/-- The lower hull of the four corner products. For a bilinear
    function on a rectangle, extrema occur at rectangle corners. -/
def multiplyLower (a b : RationalInterval) : Rat :=
  min (min (a.lower * b.lower) (a.lower * b.upper))
      (min (a.upper * b.lower) (a.upper * b.upper))

/-- The upper hull of the four corner products. -/
def multiplyUpper (a b : RationalInterval) : Rat :=
  max (max (a.lower * b.lower) (a.lower * b.upper))
      (max (a.upper * b.lower) (a.upper * b.upper))

/-- Exact interval multiplication, with no assumption on operand signs. -/
def multiply (a b : RationalInterval) : RationalInterval where
  lower := multiplyLower a b
  upper := multiplyUpper a b
  ordered := by
    unfold multiplyLower multiplyUpper
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

/-- A product of two values from closed rational intervals lies between
    the minimum and maximum of the four endpoint products. The proof first
    bounds the product in the first operand, then bounds those endpoint
    products in the second operand. -/
private theorem multiply_mem_Icc_min_max
    {l₁ u₁ l₂ u₂ x y : Rat}
    (hx1 : l₁ ≤ x) (hx2 : x ≤ u₁)
    (hy1 : l₂ ≤ y) (hy2 : y ≤ u₂) :
    min (min (l₁ * l₂) (l₁ * u₂))
        (min (u₁ * l₂) (u₁ * u₂)) ≤ x * y ∧
    x * y ≤
      max (max (l₁ * l₂) (l₁ * u₂))
          (max (u₁ * l₂) (u₁ * u₂)) := by
  have hxy : min (l₁ * y) (u₁ * y) ≤ x * y ∧
      x * y ≤ max (l₁ * y) (u₁ * y) := by
    by_cases hy : 0 ≤ y
    · exact ⟨(min_le_left _ _).trans
          (mul_le_mul_of_nonneg_right hx1 hy),
        (mul_le_mul_of_nonneg_right hx2 hy).trans
          (le_max_right _ _)⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy
      exact ⟨(min_le_right _ _).trans
          (mul_le_mul_of_nonpos_right hx2 hy'),
        (mul_le_mul_of_nonpos_right hx1 hy').trans
          (le_max_left _ _)⟩
  have hleft (c : Rat) :
      min (c * l₂) (c * u₂) ≤ c * y ∧
      c * y ≤ max (c * l₂) (c * u₂) := by
    by_cases hc : 0 ≤ c
    · exact ⟨(min_le_left _ _).trans
          (mul_le_mul_of_nonneg_left hy1 hc),
        (mul_le_mul_of_nonneg_left hy2 hc).trans
          (le_max_right _ _)⟩
    · have hc' : c ≤ 0 := le_of_not_ge hc
      exact ⟨(min_le_right _ _).trans
          (mul_le_mul_of_nonpos_left hy2 hc'),
        (mul_le_mul_of_nonpos_left hy1 hc').trans
          (le_max_left _ _)⟩
  exact ⟨(min_le_min (hleft l₁).1 (hleft u₁).1).trans hxy.1,
    hxy.2.trans (max_le_max (hleft l₁).2 (hleft u₁).2)⟩

/-- Multiplication enclosure: every product of values contained in the
    input intervals is contained in their four-corner product hull. -/
theorem multiply_sound (a b : RationalInterval) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    RationalInterval.Contains (multiply a b) (x * y) := by
  change multiplyLower a b ≤ x * y ∧
    x * y ≤ multiplyUpper a b
  exact multiply_mem_Icc_min_max hx.1 hx.2 hy.1 hy.2

private theorem one_div_antitone_of_mul_pos
    {a b : Rat} (hab : a ≤ b) (hprod : 0 < a * b) :
    1 / b ≤ 1 / a := by
  have ha : a ≠ 0 := by
    intro h
    rw [h] at hprod
    norm_num at hprod
  have hb : b ≠ 0 := by
    intro h
    rw [h] at hprod
    norm_num at hprod
  have hdiff : 0 ≤ (b - a) / (a * b) :=
    div_nonneg (sub_nonneg.mpr hab) (le_of_lt hprod)
  have heq : 1 / a - 1 / b = (b - a) / (a * b) := by
    field_simp [ha, hb]
    <;> ring
  nlinarith

/-- Reciprocal interval for an interval proved to exclude zero.
    Endpoint reciprocals are sorted explicitly, so this definition works
    for both positive and negative divisor intervals. -/
def reciprocal (i : RationalInterval) (h : DivisionSafe i) :
    RationalInterval where
  lower := min (1 / i.lower) (1 / i.upper)
  upper := max (1 / i.lower) (1 / i.upper)
  ordered := min_le_max

/-- Interval division is multiplication by a reciprocal interval.
    The nonzero-side proof is mandatory and carried into the result. -/
def divide (a b : RationalInterval) (h : DivisionSafe b) :
    RationalInterval :=
  multiply a (reciprocal b h)

theorem reciprocal_sound (i : RationalInterval)
    (h : RationalInterval.DivisionSafe i) (x : Rat)
    (hx : RationalInterval.Contains i x) :
    RationalInterval.Contains (reciprocal i h) (1 / x) := by
  have hxNonzero : x ≠ 0 := by
    rcases h with hn | hp
    · have hxneg : x < 0 := lt_of_le_of_lt hx.2 hn
      exact ne_of_lt hxneg
    · have hxpos : 0 < x := lt_of_lt_of_le hp hx.1
      exact ne_of_gt hxpos
  have hLower : 1 / x ≤ 1 / i.lower := by
    rcases h with hn | hp
    · have hlowerNeg : i.lower < 0 := lt_of_le_of_lt i.ordered hn
      have hxNeg : x < 0 := lt_of_le_of_lt hx.2 hn
      exact one_div_antitone_of_mul_pos hx.1
        (mul_pos_of_neg_of_neg hlowerNeg hxNeg)
    · have hlowerPos : 0 < i.lower := hp
      have hxPos : 0 < x := lt_of_lt_of_le hp hx.1
      exact one_div_antitone_of_mul_pos hx.1
        (mul_pos hlowerPos hxPos)
  have hUpper : 1 / i.upper ≤ 1 / x := by
    rcases h with hn | hp
    · have hxNeg : x < 0 := lt_of_le_of_lt hx.2 hn
      exact one_div_antitone_of_mul_pos hx.2
        (mul_pos_of_neg_of_neg hxNeg hn)
    · have hupperPos : 0 < i.upper := lt_of_lt_of_le hp i.ordered
      have hxPos : 0 < x := lt_of_lt_of_le hp hx.1
      exact one_div_antitone_of_mul_pos hx.2
        (mul_pos hxPos hupperPos)
  constructor
  · exact (min_le_right _ _).trans hUpper
  · exact hLower.trans (le_max_left _ _)

theorem reciprocal_endpoints_nonzero (i : RationalInterval)
    (h : DivisionSafe i) :
    i.lower ≠ 0 ∧ i.upper ≠ 0 := by
  rcases h with hn | hp
  · constructor
    · intro heq
      rw [heq] at hn
      exact (lt_irrefl 0) hn
    · intro heq
      rw [heq] at hn
      exact (lt_irrefl 0) hn
  · constructor
    · intro heq
      rw [heq] at hp
      exact (lt_irrefl 0) hp
    · intro heq
      have hle : i.lower ≤ i.upper := i.ordered
      rw [heq] at hle
      exact (not_le_of_gt hp) hle

 /-- Interval division is sound whenever the divisor interval excludes zero.
    The result follows compositionally from reciprocal and multiplication
    enclosure soundness. -/
theorem divide_sound (a b : RationalInterval)
    (h : RationalInterval.DivisionSafe b) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    RationalInterval.Contains (divide a b h) (x / y) := by
  have hreciprocal :
      RationalInterval.Contains (reciprocal b h) (1 / y) :=
    reciprocal_sound b h y hy
  have hproduct :
      RationalInterval.Contains (multiply a (reciprocal b h))
        (x * (1 / y)) :=
    multiply_sound a (reciprocal b h) x (1 / y) hx hreciprocal
  simpa [divide, div_eq_mul_inv] using hproduct

 /-- Sign inference propagates soundly through interval addition:
    every sum of represented operands satisfies the sign evidence inferred
    for the resulting interval. -/
theorem add_sign_propagation (a b : RationalInterval) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    (RationalInterval.inferSign (RationalInterval.add a b)).SoundAt
      (x + y) := by
  apply RationalInterval.inferSign_sound
  exact RationalInterval.add_sound a b x y hx hy

/-- Sign inference propagates soundly through interval subtraction:
    every difference of represented operands satisfies the sign evidence
    inferred for the resulting interval. -/
theorem subtract_sign_propagation (a b : RationalInterval) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    (RationalInterval.inferSign (RationalInterval.subtract a b)).SoundAt
      (x - y) := by
  apply RationalInterval.inferSign_sound
  exact RationalInterval.subtract_sound a b x y hx hy

 /-- Sign inference propagates soundly through interval multiplication:
    every product of represented operands satisfies the sign evidence
    inferred for the product interval. -/
theorem multiply_sign_propagation (a b : RationalInterval) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    (RationalInterval.inferSign (multiply a b)).SoundAt (x * y) := by
  apply RationalInterval.inferSign_sound
  exact multiply_sound a b x y hx hy

/-- Sign inference propagates soundly through interval division whenever
    the divisor interval is certified to exclude zero. -/
theorem divide_sign_propagation (a b : RationalInterval)
    (h : RationalInterval.DivisionSafe b) (x y : Rat)
    (hx : RationalInterval.Contains a x)
    (hy : RationalInterval.Contains b y) :
    (RationalInterval.inferSign (divide a b h)).SoundAt (x / y) := by
  apply RationalInterval.inferSign_sound
  exact divide_sound a b h x y hx hy

theorem multiply_interval_ordered (a b : RationalInterval) :
    (multiply a b).lower ≤ (multiply a b).upper :=
  (multiply a b).ordered

theorem divide_interval_ordered (a b : RationalInterval)
    (h : DivisionSafe b) :
    (divide a b h).lower ≤ (divide a b h).upper :=
  (divide a b h).ordered


/-- A grade records the multiplicative composition law for semantic
    fibers. The grade operation is deliberately separate from the
    quantity representation: dimensions, semantic kinds, and other
    signature-declared indices can all contribute to a grade. -/
structure RelaticaGrading where
  Grade : Type
  one : Grade
  multiply : Grade → Grade → Grade
  multiply_assoc : ∀ a b c,
    multiply (multiply a b) c = multiply a (multiply b c)
  multiply_comm : ∀ a b,
    multiply a b = multiply b a

/-- A unital grading is an ordinary Relatica grading whose distinguished
    grade acts as a two-sided identity for grade multiplication.

    This is kept as an extension rather than strengthening RelaticaGrading,
    so existing graded families do not acquire an unnecessary identity
    requirement. -/
structure RelaticaUnitalGrading extends RelaticaGrading where
  one_mul : ∀ g, multiply one g = g
  mul_one : ∀ g, multiply g one = g


/-- A graded algebraic family has an additive carrier at each grade and
    typed multiplication from grades g and h into grade g⋆h.

    This is intentionally a graded-family interface, not yet a conventional
    ring: addition is fiberwise, while a full graded ring additionally needs
    a direct-sum construction that permits finite sums across distinct grades. -/
structure RelaticaGradedAlgebraicFamily (G : RelaticaGrading) where
  Carrier : G.Grade → Type
  zero : ∀ g, Carrier g
  add : ∀ g, Carrier g → Carrier g → Carrier g
  neg : ∀ g, Carrier g → Carrier g
  mul : ∀ g h, Carrier g → Carrier h → Carrier (G.multiply g h)
  add_assoc : ∀ g (a b c : Carrier g),
    add g (add g a b) c = add g a (add g b c)
  zero_add : ∀ g (a : Carrier g), add g (zero g) a = a
  add_zero : ∀ g (a : Carrier g), add g a (zero g) = a
  add_neg : ∀ g (a : Carrier g), add g a (neg g a) = zero g
  add_comm : ∀ g (a b : Carrier g), add g a b = add g b a
  mul_assoc : ∀ g h k (a : Carrier g) (b : Carrier h)
    (c : Carrier k),
    cast (congrArg Carrier (G.multiply_assoc g h k))
      (mul (G.multiply g h) k (mul g h a b) c) =
      mul g (G.multiply h k) a (mul h k b c)
  mul_comm : ∀ g h (a : Carrier g) (b : Carrier h),
    cast (congrArg Carrier (G.multiply_comm g h))
      (mul g h a b) = mul h g b a
  left_distrib : ∀ g h (a b : Carrier g) (c : Carrier h),
    mul g h (add g a b) c =
      add (G.multiply g h) (mul g h a c) (mul g h b c)
  right_distrib : ∀ g h (a : Carrier g) (b c : Carrier h),
    mul g h a (add h b c) =
      add (G.multiply g h) (mul g h a b) (mul g h a c)

/-- A unital homogeneous family extends a graded algebraic family with
    a distinguished element in the identity-grade fiber and coherent
    left/right unit laws. The casts transport products along the grading's
    proved identity equations. Existing families remain non-unital unless
    they explicitly provide this additional structure. -/
structure RelaticaUnitalGradedAlgebraicFamily
    (G : RelaticaUnitalGrading)
    extends RelaticaGradedAlgebraicFamily G.toRelaticaGrading where
  one : Carrier G.toRelaticaGrading.one
  one_mul : ∀ g (a : Carrier g),
    cast (congrArg Carrier (G.toRelaticaGrading.one_mul g))
      (mul G.toRelaticaGrading.one g one a) = a
  mul_one : ∀ g (a : Carrier g),
    cast (congrArg Carrier (G.toRelaticaGrading.mul_one g))
      (mul g G.toRelaticaGrading.one a one) = a


namespace RelaticaGradedAlgebraicFamily

/-- Addition in each homogeneous fiber admits cancellation, derived from
    the declared commutative additive-group laws. -/
theorem add_left_cancel
    {G : RelaticaGrading} (A : RelaticaGradedAlgebraicFamily G)
    {g : G.Grade} {a b c : A.Carrier g}
    (h : A.add g a b = A.add g a c) : b = c := by
  have h' := congrArg (fun x => A.add g (A.neg g a) x) h
  calc
    b = A.add g (A.zero g) b := (A.zero_add g b).symm
    _ = A.add g (A.add g (A.neg g a) a) b := by
      rw [A.add_neg]
    _ = A.add g (A.neg g a) (A.add g a b) :=
      (A.add_assoc g (A.neg g a) a b).symm
    _ = A.add g (A.neg g a) (A.add g a c) := h'
    _ = A.add g (A.add g (A.neg g a) a) c :=
      A.add_assoc g (A.neg g a) a c
    _ = A.add g (A.zero g) c := by rw [A.add_neg]
    _ = c := A.zero_add g c

/-- Right multiplication by a homogeneous zero is zero. -/
theorem mul_zero
    {G : RelaticaGrading} (A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) (a : A.Carrier g) :
    A.mul g h a (A.zero h) = A.zero (G.multiply g h) := by
  apply A.add_left_cancel (g := G.multiply g h) (a := A.mul g h a (A.zero h))
  calc
    A.add (G.multiply g h) (A.mul g h a (A.zero h))
        (A.zero (G.multiply g h)) =
      A.mul g h a (A.zero h) := A.add_zero _ _
    _ = A.mul g h a
        (A.add h (A.zero h) (A.zero h)) := by rw [A.zero_add]
    _ = A.add (G.multiply g h)
        (A.mul g h a (A.zero h)) (A.mul g h a (A.zero h)) :=
      A.right_distrib g h a (A.zero h) (A.zero h)

/-- Left multiplication by a homogeneous zero is zero. -/
theorem zero_mul
    {G : RelaticaGrading} (A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) (b : A.Carrier h) :
    A.mul g h (A.zero g) b = A.zero (G.multiply g h) := by
  apply A.add_left_cancel (g := G.multiply g h)
    (a := A.mul g h (A.zero g) b)
  calc
    A.add (G.multiply g h) (A.mul g h (A.zero g) b)
        (A.zero (G.multiply g h)) =
      A.mul g h (A.zero g) b := A.add_zero _ _
    _ = A.mul g h (A.add g (A.zero g) (A.zero g)) b := by
      rw [A.zero_add]
    _ = A.add (G.multiply g h)
        (A.mul g h (A.zero g) b) (A.mul g h (A.zero g) b) :=
      A.left_distrib g h (A.zero g) (A.zero g) b

end RelaticaGradedAlgebraicFamily

/-- The grade of a product is determined by the declared grading law. -/
def RelaticaGradedAlgebraicFamily.productGrade
    {G : RelaticaGrading} (_A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) : G.Grade :=
  G.multiply g h


 /-- A parameterized composition law for one semantic-grade component.

    The carrier is supplied by the model: it may be a semantic-kind
    identifier, a unit mode, or a dimension representation. Its operation
    and identity are declared together with the commutative-monoid laws.
    This prevents Relatica from assigning arbitrary meaning to identifiers
    or modes merely to manufacture a grade identity. -/
structure RelaticaSemanticComponentComposition (α : Type) where
  compose : α → α → α
  identity : α
  compose_assoc : ∀ a b c,
    compose (compose a b) c = compose a (compose b c)
  compose_comm : ∀ a b,
    compose a b = compose b a
  identity_compose : ∀ a, compose identity a = a
  compose_identity : ∀ a, compose a identity = a

 /-- Dimension vectors have a fixed basis arity. Representing them as
    functions on `Fin arity` makes the zero vector available at every
    arity, unlike the empty list, which only represents the zero vector
    when the arity itself is zero. -/
abbrev RelaticaDimensionVector (arity : Nat) := Fin arity → Int

/-- Componentwise addition gives each fixed-arity dimension-vector space
    a canonical commutative-monoid composition. -/
def RelaticaDimensionVector.composition (arity : Nat) :
    RelaticaSemanticComponentComposition (RelaticaDimensionVector arity) where
  compose := fun left right index => left index + right index
  identity := fun _ => 0
  compose_assoc := by
    intro left middle right
    funext index
    exact Int.add_assoc (left index) (middle index) (right index)
  compose_comm := by
    intro left right
    funext index
    exact Int.add_comm (left index) (right index)
  identity_compose := by
    intro vector
    funext index
    exact Int.zero_add (vector index)
  compose_identity := by
    intro vector
    funext index
    exact Int.add_zero (vector index)

 /-- Convert a fixed-arity dimension vector to the list representation
    used by the existing quantity semantics. -/
def RelaticaDimensionVector.toList {arity : Nat}
    (dimension : RelaticaDimensionVector arity) : List Int :=
  List.ofFn dimension

/-- The existing list-based dimensional multiplication is exactly
    componentwise addition when both input vectors have the same arity. -/
theorem combineDimensionVectors_add_eq_zipWith
    (left right : List Int) (h : left.length = right.length) :
    combineDimensionVectors false left right =
      some (List.zipWith (fun x y => x + y) left right) := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons head tail => simp at h
  | cons head tail ih =>
      cases right with
      | nil => simp at h
      | cons otherHead otherTail =>
          have htail : tail.length = otherTail.length := by
            simpa using h
          simp [combineDimensionVectors, ih otherTail htail]

/-- Converting two fixed-arity vectors to lists and applying the existing
    dimensional multiplication gives the list of their vector composition. -/
theorem RelaticaDimensionVector.toList_compose
    (arity : Nat) (left right : RelaticaDimensionVector arity) :
    combineDimensionVectors false left.toList right.toList =
      some ((RelaticaDimensionVector.composition arity).compose left right).toList := by
  apply combineDimensionVectors_add_eq_zipWith
  · simp [RelaticaDimensionVector.toList]
  · simp [RelaticaDimensionVector.toList,
      RelaticaDimensionVector.composition, List.zipWith, List.ofFn]

/-- The list-based dimensional identity at a fixed arity is the list
    representation of the fixed-arity zero vector. -/
theorem RelaticaDimensionVector.zero_toList (arity : Nat) :
    (RelaticaDimensionVector.zero arity).toList = List.replicate arity 0 := by
  simp [RelaticaDimensionVector.toList, RelaticaDimensionVector.zero,
    List.ofFn, List.replicate]

/-- The identity dimension vector is the all-zero vector at the signature's
    declared arity. -/
def RelaticaDimensionVector.zero (arity : Nat) :
    RelaticaDimensionVector arity :=
  fun _ => 0

 /-- A dimension component packages the fixed-arity commutative-monoid
    together with its faithful encoding into Relatica's established list
    representation. The compatibility laws make this the canonical bridge
    between the new algebraic carrier and existing dimensional semantics. -/
structure RelaticaDimensionSemanticComponent (arity : Nat) where
  composition :
    RelaticaSemanticComponentComposition (RelaticaDimensionVector arity)
  toList : RelaticaDimensionVector arity → List Int
  compose_compatible : ∀ left right,
    combineDimensionVectors false (toList left) (toList right) =
      some (toList (composition.compose left right))
  identity_compatible :
    toList composition.identity = List.replicate arity 0

/-- The canonical dimension component uses pointwise integer addition and
    the existing list conversion. Its compatibility obligations follow from
    the established list/vector correspondence. -/
def RelaticaDimensionSemanticComponent.canonical (arity : Nat) :
    RelaticaDimensionSemanticComponent arity where
  composition := RelaticaDimensionVector.composition arity
  toList := RelaticaDimensionVector.toList
  compose_compatible := by
    intro left right
    exact RelaticaDimensionVector.toList_compose arity left right
  identity_compatible := by
    exact RelaticaDimensionVector.zero_toList arity

/-- The canonical dimension component's identity is the all-zero vector. -/
theorem RelaticaDimensionSemanticComponent.identity_eq_zero (arity : Nat) :
    (RelaticaDimensionSemanticComponent.canonical arity).composition.identity =
      RelaticaDimensionVector.zero arity := rfl

/-- The canonical dimension component preserves the existing list-based
    multiplication rule under composition. -/
theorem RelaticaDimensionSemanticComponent.canonical_compose_compatible
    (arity : Nat) (left right : RelaticaDimensionVector arity) :
    combineDimensionVectors false
      ((RelaticaDimensionSemanticComponent.canonical arity).toList left)
      ((RelaticaDimensionSemanticComponent.canonical arity).toList right) =
      some ((RelaticaDimensionSemanticComponent.canonical arity).toList
        ((RelaticaDimensionSemanticComponent.canonical arity).composition.compose left right)) :=
  (RelaticaDimensionSemanticComponent.canonical arity).compose_compatible left right

 /-- The carrier of semantic kinds declared by a signature.
    Membership records an actual declaration; an arbitrary natural number
    is not silently treated as a valid semantic kind. -/
abbrev RelaticaDeclaredSemanticKind (sig : Signature) :=
  { kind : Nat // ∃ spec : QuantityKindSpec, sig.quantityKinds kind = some spec }

/-- A signature-parameterized semantic-kind component. Its composition
    is supplied by the signature's semantic model, not inferred from the
    numeric representation of kind identifiers. The dimension obligations
    ensure that kind composition agrees with the established dimensional
    multiplication semantics and that the identity kind is dimensionless. -/
structure RelaticaSemanticKindComponent (sig : Signature) where
  composition :
    RelaticaSemanticComponentComposition (RelaticaDeclaredSemanticKind sig)
  dimension : RelaticaDeclaredSemanticKind sig → List Int
  dimension_well_formed : ∀ kind,
    (dimension kind).length = sig.dimensionArity
  compose_compatible : ∀ left right,
    combineDimensionVectors false (dimension left) (dimension right) =
      some (dimension (composition.compose left right))
  identity_compatible :
    dimension composition.identity = List.replicate sig.dimensionArity 0

/-- The semantic-kind component's composition preserves the declared
    dimension calculation. -/
theorem RelaticaSemanticKindComponent.dimension_compose
    (sig : Signature) (K : RelaticaSemanticKindComponent sig)
    (left right : RelaticaDeclaredSemanticKind sig) :
    combineDimensionVectors false (K.dimension left) (K.dimension right) =
      some (K.dimension (K.composition.compose left right)) :=
  K.compose_compatible left right

/-- The identity semantic kind is dimensionless at the signature's
    declared dimension arity. -/
theorem RelaticaSemanticKindComponent.identity_dimension
    (sig : Signature) (K : RelaticaSemanticKindComponent sig) :
    K.dimension K.composition.identity =
      List.replicate sig.dimensionArity 0 :=
  K.identity_compatible

 /-- Unit modes eligible for ordinary multiplicative composition.
    Absolute affine points are excluded; linear quantities and affine
    differences remain eligible. -/
def UnitMode.MultiplicationAdmissible (mode : UnitMode) : Prop :=
  mode ≠ UnitMode.affinePoint

/-- The unit-mode component supplies a signature/model-declared
    commutative-monoid operation. Its identity is required to be linear,
    and admissible multiplicative modes must compose to an admissible mode.
    The operation itself is deliberately not hard-coded: mode semantics
    must be chosen by the declaring model. -/
structure RelaticaUnitModeComponent where
  composition : RelaticaSemanticComponentComposition UnitMode
  identity_is_linear : composition.identity = UnitMode.linear
  preserves_multiplication_admissibility :
    ∀ left right,
      left.MultiplicationAdmissible →
      right.MultiplicationAdmissible →
      (composition.compose left right).MultiplicationAdmissible

/-- The unit-mode component's identity is the linear mode. -/
theorem RelaticaUnitModeComponent.identity_linear
    (M : RelaticaUnitModeComponent) :
    M.composition.identity = UnitMode.linear :=
  M.identity_is_linear

/-- Composing two multiplication-admissible modes preserves the affine
    point exclusion required by ordinary quantity multiplication. -/
theorem RelaticaUnitModeComponent.compose_admissible
    (M : RelaticaUnitModeComponent) (left right : UnitMode)
    (hleft : left.MultiplicationAdmissible)
    (hright : right.MultiplicationAdmissible) :
    (M.composition.compose left right).MultiplicationAdmissible :=
  M.preserves_multiplication_admissibility left right hleft hright

/-- The unit-mode composition is associative. -/
theorem RelaticaUnitModeComponent.compose_assoc
    (M : RelaticaUnitModeComponent) (a b c : UnitMode) :
    M.composition.compose (M.composition.compose a b) c =
      M.composition.compose a (M.composition.compose b c) :=
  M.composition.compose_assoc a b c

/-- The unit-mode composition is commutative. -/
theorem RelaticaUnitModeComponent.compose_comm
    (M : RelaticaUnitModeComponent) (a b : UnitMode) :
    M.composition.compose a b = M.composition.compose b a :=
  M.composition.compose_comm a b

/-- The linear unit mode is a two-sided identity for the declared
    unit-mode composition. -/
theorem RelaticaUnitModeComponent.linear_identity
    (M : RelaticaUnitModeComponent) (mode : UnitMode) :
    M.composition.compose UnitMode.linear mode = mode ∧
      M.composition.compose mode UnitMode.linear = mode := by
  constructor
  · rw [← M.identity_is_linear]
    exact M.composition.identity_compose mode
  · rw [← M.identity_is_linear]
    exact M.composition.compose_identity mode

 /-- A semantic grade assembled from the three declared components.
    Its dimension vector, declared semantic kind, and unit mode remain
    separate typed fields. The alignment proof ensures the dimension
    component and semantic-kind component describe the same dimension. -/
structure RelaticaParameterizedSemanticGrade (sig : Signature)
    (D : RelaticaDimensionSemanticComponent sig.dimensionArity)
    (K : RelaticaSemanticKindComponent sig) where
  dimension : RelaticaDimensionVector sig.dimensionArity
  semanticKind : RelaticaDeclaredSemanticKind sig
  mode : UnitMode
  dimension_matches_kind : D.toList dimension = K.dimension semanticKind

/-- The assembled semantic composition is parameterized by its dimension,
    semantic-kind, and unit-mode components. Composition is componentwise;
    the resulting grade remains aligned because both dimension components
    preserve the same established dimensional multiplication rule. -/
structure RelaticaParameterizedSemanticComposition (sig : Signature) where
  dimensions : RelaticaDimensionSemanticComponent sig.dimensionArity
  kinds : RelaticaSemanticKindComponent sig
  modes : RelaticaUnitModeComponent

namespace RelaticaParameterizedSemanticComposition

/-- Componentwise composition of complete semantic grades. -/
def compose (C : RelaticaParameterizedSemanticComposition sig)
    (left right : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds where
  dimension := C.dimensions.composition.compose left.dimension right.dimension
  semanticKind := C.kinds.composition.compose left.semanticKind right.semanticKind
  mode := C.modes.composition.compose left.mode right.mode
  dimension_matches_kind := by
    have hDimensions := C.dimensions.compose_compatible left.dimension right.dimension
    have hKinds := C.kinds.compose_compatible left.semanticKind right.semanticKind
    rw [left.dimension_matches_kind, right.dimension_matches_kind] at hDimensions
    rw [hDimensions] at hKinds
    exact Option.some.inj hKinds

/-- The assembled semantic-grade identity consists of the three component
    identities and inherits their dimension alignment. -/
def identity (C : RelaticaParameterizedSemanticComposition sig) :
    RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds where
  dimension := C.dimensions.composition.identity
  semanticKind := C.kinds.composition.identity
  mode := C.modes.composition.identity
  dimension_matches_kind := by
    rw [C.dimensions.identity_compatible, C.kinds.identity_compatible]

/-- Associativity is inherited componentwise by the assembled grade. -/
theorem compose_assoc (C : RelaticaParameterizedSemanticComposition sig)
    (a b c : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    compose C (compose C a b) c = compose C a (compose C b c) := by
  cases a
  cases b
  cases c
  apply RelaticaParameterizedSemanticGrade.ext
  · exact C.dimensions.composition.compose_assoc _ _ _
  · exact C.kinds.composition.compose_assoc _ _ _
  · exact C.modes.composition.compose_assoc _ _ _

/-- Commutativity is inherited componentwise by the assembled grade. -/
theorem compose_comm (C : RelaticaParameterizedSemanticComposition sig)
    (a b : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    compose C a b = compose C b a := by
  cases a
  cases b
  apply RelaticaParameterizedSemanticGrade.ext
  · exact C.dimensions.composition.compose_comm _ _
  · exact C.kinds.composition.compose_comm _ _
  · exact C.modes.composition.compose_comm _ _

/-- The assembled identity is a left identity. -/
theorem identity_compose (C : RelaticaParameterizedSemanticComposition sig)
    (a : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    compose C (identity C) a = a := by
  cases a
  apply RelaticaParameterizedSemanticGrade.ext
  · exact C.dimensions.composition.identity_compose _
  · exact C.kinds.composition.identity_compose _
  · exact C.modes.composition.identity_compose _

/-- The assembled identity is a right identity. -/
theorem compose_identity (C : RelaticaParameterizedSemanticComposition sig)
    (a : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    compose C a (identity C) = a := by
  cases a
  apply RelaticaParameterizedSemanticGrade.ext
  · exact C.dimensions.composition.compose_identity _
  · exact C.kinds.composition.compose_identity _
  · exact C.modes.composition.compose_identity _

/-- Admissible component modes remain admissible after grade composition. -/
theorem compose_multiplication_admissible
    (C : RelaticaParameterizedSemanticComposition sig)
    (a b : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds)
    (ha : a.mode.MultiplicationAdmissible)
    (hb : b.mode.MultiplicationAdmissible) :
    (compose C a b).mode.MultiplicationAdmissible :=
  C.modes.compose_admissible a.mode b.mode ha hb

/-- The assembled grade composition agrees with the existing list-based
    dimensional multiplication rule. -/
theorem dimension_compatibility
    (C : RelaticaParameterizedSemanticComposition sig)
    (a b : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    combineDimensionVectors false
      (C.dimensions.toList a.dimension)
      (C.dimensions.toList b.dimension) =
      some (C.dimensions.toList (compose C a b).dimension) :=
  C.dimensions.compose_compatible a.dimension b.dimension

end RelaticaParameterizedSemanticComposition

/-- The assembled parameterized semantic composition induces Relatica's
    existing unital grading interface. Its distinguished grade is exactly
    the componentwise identity, and the unital laws are inherited from
    the three component identity proofs. -/
def RelaticaParameterizedSemanticComposition.toRelaticaUnitalGrading
    (C : RelaticaParameterizedSemanticComposition sig) :
    RelaticaUnitalGrading where
  toRelaticaGrading :=
    { Grade := RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds
      one := RelaticaParameterizedSemanticComposition.identity C
      multiply := RelaticaParameterizedSemanticComposition.compose C
      multiply_assoc :=
        RelaticaParameterizedSemanticComposition.compose_assoc C
      multiply_comm :=
        RelaticaParameterizedSemanticComposition.compose_comm C }
  one_mul := RelaticaParameterizedSemanticComposition.identity_compose C
  mul_one := RelaticaParameterizedSemanticComposition.compose_identity C

/-- The distinguished grade of the induced unital grading is the assembled
    dimension, semantic-kind, and unit-mode identity. -/
theorem RelaticaParameterizedSemanticComposition.toRelaticaUnitalGrading_one
    (C : RelaticaParameterizedSemanticComposition sig) :
    C.toRelaticaUnitalGrading.toRelaticaGrading.one =
      RelaticaParameterizedSemanticComposition.identity C := rfl

/-- The induced unital grading's left identity law is the assembled
    componentwise left identity theorem. -/
theorem RelaticaParameterizedSemanticComposition.unital_one_mul
    (C : RelaticaParameterizedSemanticComposition sig)
    (g : C.toRelaticaUnitalGrading.toRelaticaGrading.Grade) :
    C.toRelaticaUnitalGrading.toRelaticaGrading.multiply
      C.toRelaticaUnitalGrading.toRelaticaGrading.one g = g :=
  C.toRelaticaUnitalGrading.one_mul g

/-- The induced unital grading's right identity law is the assembled
    componentwise right identity theorem. -/
theorem RelaticaParameterizedSemanticComposition.unital_mul_one
    (C : RelaticaParameterizedSemanticComposition sig)
    (g : C.toRelaticaUnitalGrading.toRelaticaGrading.Grade) :
    C.toRelaticaUnitalGrading.toRelaticaGrading.multiply
      g C.toRelaticaUnitalGrading.toRelaticaGrading.one = g :=
  C.toRelaticaUnitalGrading.mul_one g

/-- The identity grade's unit mode is linear, inherited from the declared
    unit-mode component identity requirement. -/
theorem RelaticaParameterizedSemanticComposition.identity_mode_linear
    (C : RelaticaParameterizedSemanticComposition sig) :
    (RelaticaParameterizedSemanticComposition.identity C).mode =
      UnitMode.linear := by
  exact C.modes.identity_is_linear

/-- A concrete semantic grade for quantity fibers. It retains the
    extensible semantic-kind identifier, dimension vector, and unit mode.
    The kind identifier is not a closed enumeration. -/
structure RelaticaSemanticGrade where
  dimension : List Int
  semanticKind : Nat
  mode : UnitMode
  deriving DecidableEq, Repr

 /-- Forget the proof-bearing fixed-arity representation while retaining
    the concrete grade data used by the existing normalization-class
    semantic-grade family. The semantic-kind subtype is projected to its
    declared numeric identifier; its declaration remains guaranteed by the
    source grade's type. -/
def RelaticaParameterizedSemanticGrade.toSemanticGrade
    {sig : Signature}
    {D : RelaticaDimensionSemanticComponent sig.dimensionArity}
    {K : RelaticaSemanticKindComponent sig}
    (grade : RelaticaParameterizedSemanticGrade sig D K) :
    RelaticaSemanticGrade where
  dimension := D.toList grade.dimension
  semanticKind := grade.semanticKind.val
  mode := grade.mode

/-- The legacy semantic-grade projection preserves the dimension declared
    by the semantic-kind component. -/
theorem RelaticaParameterizedSemanticGrade.toSemanticGrade_dimension_alignment
    {sig : Signature}
    {D : RelaticaDimensionSemanticComponent sig.dimensionArity}
    {K : RelaticaSemanticKindComponent sig}
    (grade : RelaticaParameterizedSemanticGrade sig D K) :
    grade.toSemanticGrade.dimension =
      K.dimension grade.semanticKind := by
  exact grade.dimension_matches_kind

/-- Projection of the assembled identity yields the expected legacy grade
    data: zero dimensions, the declared identity kind, and linear mode. -/
theorem RelaticaParameterizedSemanticComposition.identity_toSemanticGrade
    (C : RelaticaParameterizedSemanticComposition sig) :
    (RelaticaParameterizedSemanticComposition.identity C).toSemanticGrade =
      { dimension := List.replicate sig.dimensionArity 0
        semanticKind := C.kinds.composition.identity.val
        mode := UnitMode.linear } := by
  apply RelaticaSemanticGrade.ext
  · exact C.dimensions.identity_compatible
  · rfl
  · exact C.modes.identity_is_linear

/-- Projection commutes with assembled semantic-grade composition. This
    gives existing normalization-class families a stable grade description
    without discarding the parameterized composition proofs. -/
theorem RelaticaParameterizedSemanticComposition.compose_toSemanticGrade
    (C : RelaticaParameterizedSemanticComposition sig)
    (left right : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    (RelaticaParameterizedSemanticComposition.compose C left right).toSemanticGrade =
      { dimension := C.dimensions.toList
          (C.dimensions.composition.compose left.dimension right.dimension)
        semanticKind :=
          (C.kinds.composition.compose left.semanticKind right.semanticKind).val
        mode := C.modes.composition.compose left.mode right.mode } := by
  rfl

/-- Signature-declared composition of semantic grades. The composition
    laws are explicit because dimensionally valid multiplication does not,
    by itself, determine the result semantic kind or affine mode. -/
structure RelaticaSemanticGrading where
  compose : RelaticaSemanticGrade → RelaticaSemanticGrade →
    RelaticaSemanticGrade
  compose_assoc : ∀ a b c,
    compose (compose a b) c = compose a (compose b c)
  compose_comm : ∀ a b,
    compose a b = compose b a
  /-- Whenever dimension-vector multiplication is defined, the grade's
      output dimension must agree with that dimensional calculation. -/
  dimension_sound : ∀ a b result,
    combineDimensionVectors false a.dimension b.dimension = some result →
    (compose a b).dimension = result

/-- A grading view keeps a parameterized semantic-grade carrier while
    exposing its legacy grade representation. Unlike RelaticaSemanticGrading,
    this interface does not pretend that every arbitrary legacy Nat kind is
    declared by a particular signature. -/
structure RelaticaSemanticGradingView (Grade : Type) where
  toSemanticGrade : Grade → RelaticaSemanticGrade
  compose : Grade → Grade → Grade
  compose_assoc : ∀ a b c,
    compose (compose a b) c = compose a (compose b c)
  compose_comm : ∀ a b,
    compose a b = compose b a
  dimension_sound : ∀ a b result,
    combineDimensionVectors false
      (toSemanticGrade a).dimension
      (toSemanticGrade b).dimension = some result →
    (toSemanticGrade (compose a b)).dimension = result
  preserves_multiplication_admissibility : ∀ a b,
    (toSemanticGrade a).mode ≠ UnitMode.affinePoint →
    (toSemanticGrade b).mode ≠ UnitMode.affinePoint →
    (toSemanticGrade (compose a b)).mode ≠ UnitMode.affinePoint

/-- The parameterized composition induces a grading view whose legacy
    projection preserves the established dimension operation and affine
    admissibility contract. The carrier remains signature-restricted. -/
def RelaticaParameterizedSemanticComposition.toSemanticGradingView
    (C : RelaticaParameterizedSemanticComposition sig) :
    RelaticaSemanticGradingView
      (RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) where
  toSemanticGrade := RelaticaParameterizedSemanticGrade.toSemanticGrade
  compose := RelaticaParameterizedSemanticComposition.compose C
  compose_assoc := RelaticaParameterizedSemanticComposition.compose_assoc C
  compose_comm := RelaticaParameterizedSemanticComposition.compose_comm C
  dimension_sound := by
    intro a b result h
    have hcompat :=
      RelaticaParameterizedSemanticComposition.dimension_compatibility C a b
    have hresult :
        some (C.dimensions.toList
          (RelaticaParameterizedSemanticComposition.compose C a b).dimension) =
          some result := hcompat.symm.trans h
    exact Option.some.inj hresult
  preserves_multiplication_admissibility := by
    intro a b ha hb
    exact RelaticaParameterizedSemanticComposition.compose_multiplication_admissible
      C a b ha hb

/-- The grading view's projection is exactly the established semantic-grade
    conversion, so clients can reuse legacy grade-indexed normalization
    families without discarding the parameterized carrier's proof invariants. -/
theorem RelaticaParameterizedSemanticComposition.toSemanticGradingView_projection
    (C : RelaticaParameterizedSemanticComposition sig)
    (g : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    C.toSemanticGradingView.toSemanticGrade g = g.toSemanticGrade := rfl

/-- Forget the semantic labels while retaining the declared grade
    composition law, yielding the generic graded-algebra interface. -/
def RelaticaSemanticGrading.toRelaticaGrading
    (G : RelaticaSemanticGrading) : RelaticaGrading where
  Grade := RelaticaSemanticGrade
  one := ⟨[], 0, .linear⟩
  multiply := G.compose
  multiply_assoc := G.compose_assoc
  multiply_comm := G.compose_comm

/-- The concrete grade composition agrees with Relatica's dimensional
    multiplication rule whenever the latter is defined. -/
theorem RelaticaSemanticGrading.dimension_compose
    (G : RelaticaSemanticGrading)
    (a b : RelaticaSemanticGrade) (result : List Int)
    (h : combineDimensionVectors false a.dimension b.dimension = some result) :
    (G.compose a b).dimension = result :=
  G.dimension_sound a b result h

/-- Absolute affine points cannot be used as multiplicative inputs in
    the ordinary typed-quantity multiplication model. -/
def RelaticaSemanticGrade.MultiplicationAdmissible
    (g : RelaticaSemanticGrade) : Prop :=
  g.mode ≠ UnitMode.affinePoint

/-- A declared semantic grading must preserve the affine-point exclusion:
    admissible inputs produce an admissible result. -/
def RelaticaSemanticGrading.PreservesMultiplicationAdmissibility
    (G : RelaticaSemanticGrading) : Prop :=
  ∀ a b, a.MultiplicationAdmissible →
    b.MultiplicationAdmissible →
    (G.compose a b).MultiplicationAdmissible


/-- A semantic-grade family selects the canonical unit representation
    for each grade. The alignment proofs ensure that the selected unit
    really represents the grade's declared semantic kind and mode.
    Affine points are excluded from these additive carriers. -/
structure NormalizationClassSemanticGradeFamily
    (Grade : Type) [DecidableEq Grade]
    (gradeOf : Grade → RelaticaSemanticGrade) where
  canonicalUnit : Grade → UnitSpec
  canonicalUnitId : Grade → Nat
  kind_alignment : ∀ g,
    (canonicalUnit g).semanticKind = (gradeOf g).semanticKind
  mode_alignment : ∀ g,
    (canonicalUnit g).mode = (gradeOf g).mode
  nonAffine : ∀ g,
    (canonicalUnit g).mode ≠ UnitMode.affinePoint

/-- The actual quotient carrier at a semantic grade. This reuses the
    established NormalizationClassFiber subtype, so its elements retain
    the full additive-fiber invariant rather than only a grade label. -/
abbrev NormalizationClassSemanticGradeFamily.Carrier
    {Grade : Type} [DecidableEq Grade]
    {gradeOf : Grade → RelaticaSemanticGrade}
    (F : NormalizationClassSemanticGradeFamily Grade gradeOf)
    (g : Grade) :=
  NormalizationClassFiber (F.canonicalUnit g) (F.canonicalUnitId g)
    (gradeOf g).dimension

/-- Every member of a grade-indexed carrier has exactly the dimension,
    semantic kind, mode, and canonical unit identity declared by its grade
    family. -/
theorem NormalizationClassSemanticGradeFamily.member_alignment
    {Grade : Type} [DecidableEq Grade]
    {gradeOf : Grade → RelaticaSemanticGrade}
    (F : NormalizationClassSemanticGradeFamily Grade gradeOf)
    (g : Grade) (a : F.Carrier g) :
    (canonicalQuantityOnClass (F.canonicalUnit g)
      (F.canonicalUnitId g) (gradeOf g).dimension a.1).dimension =
        (gradeOf g).dimension ∧
    (canonicalQuantityOnClass (F.canonicalUnit g)
      (F.canonicalUnitId g) (gradeOf g).dimension a.1).semanticKind =
        (gradeOf g).semanticKind ∧
    (canonicalQuantityOnClass (F.canonicalUnit g)
      (F.canonicalUnitId g) (gradeOf g).dimension a.1).mode =
        (gradeOf g).mode ∧
    (canonicalQuantityOnClass (F.canonicalUnit g)
      (F.canonicalUnitId g) (gradeOf g).dimension a.1).canonicalUnitId =
        F.canonicalUnitId g := by
  rcases a.2 with ⟨hd, hk, hm, hu, hmode⟩
  exact ⟨hd, hk.trans (F.kind_alignment g).symm,
    hm.trans (F.mode_alignment g).symm, hu⟩

/-- Each concrete semantic-grade carrier inherits its commutative
    additive group from the already verified normalization-class fiber.
    The non-affine proof is supplied by the grade-family declaration. -/
def NormalizationClassSemanticGradeFamily.additiveGroup
    {Grade : Type} [DecidableEq Grade]
    {gradeOf : Grade → RelaticaSemanticGrade}
    (F : NormalizationClassSemanticGradeFamily Grade gradeOf)
    (g : Grade) :
    RelaticaCommutativeAdditiveGroup (F.Carrier g) :=
  normalizationClassAdditiveGroup (F.canonicalUnit g)
    (F.canonicalUnitId g) (gradeOf g).dimension (F.nonAffine g)


/-- Canonical-unit data for the signature-restricted parameterized
    grades. This is the only additional information needed to index the
    existing normalization-class fibers; grade semantics themselves are
    supplied by the parameterized composition. -/
structure RelaticaParameterizedNormalizationClassUnits
    (C : RelaticaParameterizedSemanticComposition sig) where
  canonicalUnit :
    RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds → UnitSpec
  canonicalUnitId :
    RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds → Nat
  kind_alignment : ∀ g,
    (canonicalUnit g).semanticKind = g.toSemanticGrade.semanticKind
  mode_alignment : ∀ g,
    (canonicalUnit g).mode = g.toSemanticGrade.mode
  nonAffine : ∀ g,
    (canonicalUnit g).mode ≠ UnitMode.affinePoint

/-- Turn declared canonical-unit data into the established normalization-
    class semantic-grade family. The grade carrier remains the parameterized
    grade type, so signature-declared semantic kinds are not widened. -/
def RelaticaParameterizedNormalizationClassUnits.toSemanticGradeFamily
    (C : RelaticaParameterizedSemanticComposition sig)
    (U : RelaticaParameterizedNormalizationClassUnits C) :
    NormalizationClassSemanticGradeFamily
      (RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds)
      RelaticaParameterizedSemanticGrade.toSemanticGrade where
  canonicalUnit := U.canonicalUnit
  canonicalUnitId := U.canonicalUnitId
  kind_alignment := U.kind_alignment
  mode_alignment := U.mode_alignment
  nonAffine := U.nonAffine

/-- Every parameterized grade now indexes the existing normalization-class
    fiber with the declared canonical unit, unit identifier, and projected
    dimension. -/
abbrev RelaticaParameterizedNormalizationClassUnits.Carrier
    (C : RelaticaParameterizedSemanticComposition sig)
    (U : RelaticaParameterizedNormalizationClassUnits C)
    (g : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :=
  (U.toSemanticGradeFamily C).Carrier g

/-- The specialized family retains the existing member-alignment theorem:
    dimensions, semantic kind, unit mode, and canonical unit identity all
    agree with the parameterized grade. -/
theorem RelaticaParameterizedNormalizationClassUnits.member_alignment
    (C : RelaticaParameterizedSemanticComposition sig)
    (U : RelaticaParameterizedNormalizationClassUnits C)
    (g : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds)
    (a : U.Carrier C g) :
    (canonicalQuantityOnClass (U.canonicalUnit g) (U.canonicalUnitId g)
      g.toSemanticGrade.dimension a.1).dimension = g.toSemanticGrade.dimension ∧
    (canonicalQuantityOnClass (U.canonicalUnit g) (U.canonicalUnitId g)
      g.toSemanticGrade.dimension a.1).semanticKind =
        g.toSemanticGrade.semanticKind ∧
    (canonicalQuantityOnClass (U.canonicalUnit g) (U.canonicalUnitId g)
      g.toSemanticGrade.dimension a.1).mode = g.toSemanticGrade.mode ∧
    (canonicalQuantityOnClass (U.canonicalUnit g) (U.canonicalUnitId g)
      g.toSemanticGrade.dimension a.1).canonicalUnitId = U.canonicalUnitId g :=
  (U.toSemanticGradeFamily C).member_alignment g a

/-- Each parameterized grade fiber inherits the established commutative
    additive group, using the declared non-affine canonical unit. -/
def RelaticaParameterizedNormalizationClassUnits.additiveGroup
    (C : RelaticaParameterizedSemanticComposition sig)
    (U : RelaticaParameterizedNormalizationClassUnits C)
    (g : RelaticaParameterizedSemanticGrade sig C.dimensions C.kinds) :
    RelaticaCommutativeAdditiveGroup (U.Carrier C g) :=
  (U.toSemanticGradeFamily C).additiveGroup g

/-- The canonical unit selected for the parameterized identity grade is
    non-affine; this follows from its projected linear identity mode. -/
theorem RelaticaParameterizedNormalizationClassUnits.identity_nonAffine
    (C : RelaticaParameterizedSemanticComposition sig)
    (U : RelaticaParameterizedNormalizationClassUnits C) :
    (U.canonicalUnit (RelaticaParameterizedSemanticComposition.identity C)).mode
      ≠ UnitMode.affinePoint :=
  U.nonAffine (RelaticaParameterizedSemanticComposition.identity C)

/-- A multiplication rule is aligned with a semantic grading when its
    input and output canonical units, unit identifiers, and dimensions
    agree with the corresponding grade-indexed carriers. This is the
    explicit compatibility contract needed before transporting products
    into the graded family. -/
structure NormalizationClassGradedMultiplicationCompatibility
    {Grade : Type} [DecidableEq Grade]
    (G : RelaticaSemanticGrading)
    (F : NormalizationClassSemanticGradeFamily Grade gradeOf)
    (gradeOf : Grade → RelaticaSemanticGrade)
    (left right : Grade) where
  rule : NormalizationClassMultiplicationRule
  left_canonical : rule.leftCanonical = F.canonicalUnit left
  right_canonical : rule.rightCanonical = F.canonicalUnit right
  result_canonical :
    rule.resultCanonical = F.canonicalUnit (G.compose (gradeOf left) (gradeOf right))
  left_unit_id : rule.leftUnitId = F.canonicalUnitId left
  right_unit_id : rule.rightUnitId = F.canonicalUnitId right
  result_unit_id :
    rule.resultUnitId =
      F.canonicalUnitId (G.compose (gradeOf left) (gradeOf right))
  left_dimension : rule.leftDimension = (gradeOf left).dimension
  right_dimension : rule.rightDimension = (gradeOf right).dimension
  result_dimension :
    rule.resultDimension =
      (G.compose (gradeOf left) (gradeOf right)).dimension

/-- The compatibility contract exposes the dimensional multiplication
    equation for the exact grades selected by the semantic grading. -/
theorem NormalizationClassGradedMultiplicationCompatibility.dimension_closed
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {F : NormalizationClassSemanticGradeFamily Grade
      (fun g => (G.toRelaticaGrading).Grade)}
    {gradeOf : Grade → RelaticaSemanticGrade}
    {left right : Grade}
    (C : NormalizationClassGradedMultiplicationCompatibility
      G F gradeOf left right) :
    combineDimensionVectors false (gradeOf left).dimension
      (gradeOf right).dimension =
      some (G.compose (gradeOf left) (gradeOf right)).dimension := by
  rw [← C.left_dimension, ← C.right_dimension, ← C.result_dimension]
  exact C.rule.dimensionRule

/-- A graded multiplication signature assigns one compatible typed
    multiplication rule to every ordered pair of grades. This is the
    signature-level assembly point; the algebraic laws remain separate
    proof obligations and are not inferred from dimensional closure. -/
structure NormalizationClassGradedMultiplicationSignature
    {Grade : Type} [DecidableEq Grade]
    (G : RelaticaSemanticGrading)
    (F : NormalizationClassSemanticGradeFamily Grade gradeOf)
    (gradeOf : Grade → RelaticaSemanticGrade) where
  compatibility : ∀ left right,
    NormalizationClassGradedMultiplicationCompatibility
      G F gradeOf left right

/-- A concrete graded-family package combines the actual quotient
    carriers, their additive groups, and a fully grade-aligned
    multiplication signature. Associativity, commutativity, and
    distributivity are intentionally left as explicit algebraic
    obligations for the next proof layer. -/
structure NormalizationClassGradedAlgebraicPackage
    {Grade : Type} [DecidableEq Grade]
    (G : RelaticaSemanticGrading)
    (gradeOf : Grade → RelaticaSemanticGrade) where
  fibers : NormalizationClassSemanticGradeFamily Grade gradeOf
  multiplication :
    NormalizationClassGradedMultiplicationSignature
      G fibers gradeOf

/-- Every grade in the package carries its previously established
    commutative additive group. -/
def NormalizationClassGradedAlgebraicPackage.additiveGroup
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (g : Grade) :
    RelaticaCommutativeAdditiveGroup (P.fibers.Carrier g) :=
  P.fibers.additiveGroup g


/-- Multiplication on the actual grade-indexed quotient carriers. The
    compatibility witness supplies the typed rule, while the carrier
    invariants supply the input-admissibility proofs. The result is packaged
    directly in the carrier indexed by the composed semantic grade. -/
def NormalizationClassGradedAlgebraicPackage.multiply
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier right) :
    P.fibers.Carrier (G.compose (gradeOf left) (gradeOf right)) := by
  let C := P.multiplication.compatibility left right
  have ha : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension a.1 := by
    simpa [NormalizationClassMultiplicationInput,
      NormalizationClassAdditiveFiber, C.left_canonical,
      C.left_unit_id, C.left_dimension] using a.2
  have hb : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension b.1 := by
    simpa [NormalizationClassMultiplicationInput,
      NormalizationClassAdditiveFiber, C.right_canonical,
      C.right_unit_id, C.right_dimension] using b.2
  refine ⟨normalizationClassMultiply C.rule a.1 b.1 ha hb, ?_⟩
  simp [NormalizationClassAdditiveFiber, normalizationClassMultiply,
    canonicalQuantityOnClass_mk, canonicalQuantityOfRepresentation,
    normalizeMagnitude_identity, C.result_canonical, C.result_unit_id,
    C.result_dimension, P.fibers.kind_alignment,
    P.fibers.mode_alignment, P.fibers.nonAffine]

/-- The canonical magnitude of packaged graded multiplication is the
    product of the canonical magnitudes of its operands. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_magnitude
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier right) :
    normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
      (P.multiply left right a b).1 =
    Rational.multiply
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1)
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) b.1) := by
  let C := P.multiplication.compatibility left right
  have ha : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension a.1 := by
    simpa [NormalizationClassMultiplicationInput,
      NormalizationClassAdditiveFiber, C.left_canonical,
      C.left_unit_id, C.left_dimension] using a.2
  have hb : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension b.1 := by
    simpa [NormalizationClassMultiplicationInput,
      NormalizationClassAdditiveFiber, C.right_canonical,
      C.right_unit_id, C.right_dimension] using b.2
  simpa [NormalizationClassGradedAlgebraicPackage.multiply,
    C.result_canonical, C.result_unit_id, C.result_dimension] using
    normalizeMagnitudeOnClass_multiply C.rule a.1 b.1 ha hb


/-- Packaged multiplication is extensional in both grade-indexed inputs.
    This lifts quotient-class equality through the subtype carriers and
    confirms that the admissibility witnesses do not affect the product. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_respects_equality
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    {a a' : P.fibers.Carrier left}
    {b b' : P.fibers.Carrier right}
    (ha : a = a') (hb : b = b') :
    P.multiply left right a b = P.multiply left right a' b' := by
  subst a'
  subst b'
  rfl

/-- Replacing either operand by a quotient class with the same normalized
    magnitude leaves the scalar result of packaged multiplication unchanged.
    This is the magnitude-level extensionality bridge used when proving
    algebraic laws across independently chosen representatives. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_magnitude_ext
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a a' : P.fibers.Carrier left)
    (b b' : P.fibers.Carrier right)
    (ha : normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1 =
      normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a'.1)
    (hb : normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) b.1 =
      normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) b'.1) :
    normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
      (P.multiply left right a b).1 =
    normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
      (P.multiply left right a' b').1 := by
  rw [P.multiply_magnitude, P.multiply_magnitude]
  simp [Rational.multiply, ha, hb]


/-- Packaged multiplication is commutative at the normalized-magnitude
    level. The result carrier is transported along the grading's declared
    commutativity equality, so both sides are compared in one output fiber. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_comm_magnitude
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier right) :
    Rational.Equivalent
      (normalizeMagnitudeOnClass
        (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
        (P.multiply left right a b).1)
      (normalizeMagnitudeOnClass
        (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
        (cast (congrArg P.fibers.Carrier
          (G.compose_comm (gradeOf left) (gradeOf right)))
          (P.multiply right left b a)).1) := by
  have hgrade := G.compose_comm (gradeOf left) (gradeOf right)
  cases hgrade
  rw [P.multiply_magnitude, P.multiply_magnitude]
  exact Rational.multiply_comm
    (normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1)
    (normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) b.1)

/-- Packaged multiplication is associative at the normalized-magnitude
    level. The left-associated result is transported to the right-associated
    output grade using the grading's associativity equality. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_assoc_magnitude
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left middle right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier middle)
    (c : P.fibers.Carrier right) :
    Rational.Equivalent
      (normalizeMagnitudeOnClass
        (P.fibers.canonicalUnit
          (G.compose (G.compose (gradeOf left) (gradeOf middle))
            (gradeOf right)))
        (cast (congrArg P.fibers.Carrier
          (G.compose_assoc (gradeOf left) (gradeOf middle)
            (gradeOf right)))
          (P.multiply (G.compose (gradeOf left) (gradeOf middle))
            right (P.multiply left middle a b) c)).1)
      (normalizeMagnitudeOnClass
        (P.fibers.canonicalUnit
          (G.compose (gradeOf left)
            (G.compose (gradeOf middle) (gradeOf right))))
        (P.multiply left (G.compose middle right) a
          (P.multiply middle right b c)).1) := by
  have hgrade := G.compose_assoc (gradeOf left) (gradeOf middle)
    (gradeOf right)
  cases hgrade
  rw [P.multiply_magnitude, P.multiply_magnitude,
    P.multiply_magnitude, P.multiply_magnitude]
  exact Rational.multiply_assoc
    (normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1)
    (normalizeMagnitudeOnClass (P.fibers.canonicalUnit middle) b.1)
    (normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) c.1)


/-- The rational wrapper is extensional in its stored exact rational value.
    This converts value-level equivalence into equality when a quotient
    construction requires equality of normalized magnitudes. -/
theorem Rational.equivalent_eq {a b : Rational}
    (h : Rational.Equivalent a b) : a = b := by
  cases a with
  | mk av =>
    cases b with
    | mk bv =>
      change av = bv at h
      cases h
      rfl

/-- Packaged multiplication is commutative as an equality of quotient
    carrier elements, not merely as an equivalence of scalar magnitudes.
    The output grade is aligned using the grading's commutativity law. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_comm
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier right) :
    P.multiply left right a b =
      cast (congrArg P.fibers.Carrier
        (G.compose_comm (gradeOf left) (gradeOf right)))
        (P.multiply right left b a) := by
  have hgrade := G.compose_comm (gradeOf left) (gradeOf right)
  cases hgrade
  apply Subtype.ext
  apply Quotient.sound
  constructor
  · exact unitFamilyEquivalent_refl
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
  · have hm := P.multiply_magnitude left right a b
    have hn := P.multiply_magnitude right left b a
    change normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
      (P.multiply left right a b).1 =
      normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit (G.compose (gradeOf left) (gradeOf right)))
      (P.multiply right left b a).1
    rw [hm, hn]
    exact Rational.equivalent_eq (Rational.multiply_comm
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1)
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) b.1))

/-- Packaged multiplication is associative as an equality of quotient
    carrier elements. The grading's associativity equality identifies the
    two output grades, and quotient soundness reduces the result to exact
    associativity of normalized rational multiplication. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_assoc
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left middle right : Grade)
    (a : P.fibers.Carrier left)
    (b : P.fibers.Carrier middle)
    (c : P.fibers.Carrier right) :
    cast (congrArg P.fibers.Carrier
      (G.compose_assoc (gradeOf left) (gradeOf middle) (gradeOf right)))
      (P.multiply (G.compose (gradeOf left) (gradeOf middle))
        right (P.multiply left middle a b) c) =
      P.multiply left (G.compose middle right) a
        (P.multiply middle right b c) := by
  have hgrade := G.compose_assoc (gradeOf left) (gradeOf middle)
    (gradeOf right)
  cases hgrade
  apply Subtype.ext
  apply Quotient.sound
  constructor
  · exact unitFamilyEquivalent_refl
      (P.fibers.canonicalUnit
        (G.compose (G.compose (gradeOf left) (gradeOf middle))
          (gradeOf right)))
  · have hLeftInner := P.multiply_magnitude left middle a b
    have hRightInner := P.multiply_magnitude middle right b c
    have hLeft := P.multiply_magnitude
      (G.compose (gradeOf left) (gradeOf middle)) right
      (P.multiply left middle a b) c
    have hRight := P.multiply_magnitude left
      (G.compose middle right) a (P.multiply middle right b c)
    change normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit
        (G.compose (G.compose (gradeOf left) (gradeOf middle))
          (gradeOf right)))
      (P.multiply (G.compose (gradeOf left) (gradeOf middle))
        right (P.multiply left middle a b) c).1 =
      normalizeMagnitudeOnClass
      (P.fibers.canonicalUnit
        (G.compose (gradeOf left)
          (G.compose (gradeOf middle) (gradeOf right))))
      (P.multiply left (G.compose middle right) a
        (P.multiply middle right b c)).1
    rw [hLeft, hRight, hLeftInner, hRightInner]
    exact Rational.equivalent_eq (Rational.multiply_assoc
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit left) a.1)
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit middle) b.1)
      (normalizeMagnitudeOnClass (P.fibers.canonicalUnit right) c.1))


/-- Addition on a fixed grade is the already established quotient additive
    group operation. Multiplication remains grade-changing, so this operation
    is deliberately indexed by one grade rather than defined globally. -/
def NormalizationClassGradedAlgebraicPackage.add
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (g : Grade) (a b : P.fibers.Carrier g) :
    P.fibers.Carrier g :=
  (P.additiveGroup g).add a b

/-- Left distributivity for the concrete graded quotient package. The
    input sum is formed in its original additive fiber; both products land
    in the same composed grade, where their sum is defined. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_add_distrib_left
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a b : P.fibers.Carrier left)
    (c : P.fibers.Carrier right) :
    P.multiply left right (P.add left a b) c =
      P.add (G.compose (gradeOf left) (gradeOf right))
        (P.multiply left right a c) (P.multiply left right b c) := by
  let C := P.multiplication.compatibility left right
  have hab : NormalizationClassAdditionCompatible
      (P.fibers.canonicalUnit left) (P.fibers.canonicalUnitId left)
      (gradeOf left).dimension a.1 b.1 :=
    normalizationClassAdditiveFiber_add_compatible
      (P.fibers.canonicalUnit left) (P.fibers.canonicalUnitId left)
      (gradeOf left).dimension a.2 b.2
  have ha : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension a.1 := by
    simpa [NormalizationClassMultiplicationInput, C.left_canonical,
      C.left_unit_id, C.left_dimension] using a.2
  have hb : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension b.1 := by
    simpa [NormalizationClassMultiplicationInput, C.left_canonical,
      C.left_unit_id, C.left_dimension] using b.2
  have hc : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension c.1 := by
    simpa [NormalizationClassMultiplicationInput, C.right_canonical,
      C.right_unit_id, C.right_dimension] using c.2
  have hSumFiber := (P.additiveGroup left).add a b
  have hSum : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension
      (P.add left a b).1 := by
    simpa [NormalizationClassMultiplicationInput, C.left_canonical,
      C.left_unit_id, C.left_dimension] using hSumFiber.2
  have hProducts :
      NormalizationClassAdditionCompatible C.rule.resultCanonical
        (P.fibers.canonicalUnitId
          (G.compose (gradeOf left) (gradeOf right)))
        (G.compose (gradeOf left) (gradeOf right)).dimension
        (P.multiply left right a c).1
        (P.multiply left right b c).1 := by
    exact normalizationClassAdditiveFiber_add_compatible
      C.rule.resultCanonical C.rule.resultUnitId C.rule.resultDimension
      (by simpa [NormalizationClassAdditiveFiber, C.result_canonical,
        C.result_unit_id, C.result_dimension] using
          (P.multiply left right a c).2)
      (by simpa [NormalizationClassAdditiveFiber, C.result_canonical,
        C.result_unit_id, C.result_dimension] using
          (P.multiply left right b c).2)
  apply Subtype.ext
  change normalizationClassMultiply C.rule
      (normalizationClassAdd (P.fibers.canonicalUnit left)
        (P.fibers.canonicalUnitId left) (gradeOf left).dimension
        a.1 b.1 hab) c.1 hSum hc =
    normalizationClassAdd C.rule.resultCanonical C.rule.resultUnitId
      C.rule.resultDimension
      (normalizationClassMultiply C.rule a.1 c.1 ha hc)
      (normalizationClassMultiply C.rule b.1 c.1 hb hc) hProducts
  exact normalizationClassMultiply_add_distrib_left C.rule
    (P.fibers.canonicalUnitId left) (P.fibers.canonicalUnitId right)
    C.rule.resultUnitId (gradeOf left).dimension C.rule.resultDimension
    a.1 b.1 c.1 hab ha hb hc hSum hProducts

/-- Right distributivity for the concrete graded quotient package. -/
theorem NormalizationClassGradedAlgebraicPackage.multiply_add_distrib_right
    {Grade : Type} [DecidableEq Grade]
    {G : RelaticaSemanticGrading}
    {gradeOf : Grade → RelaticaSemanticGrade}
    (P : NormalizationClassGradedAlgebraicPackage G gradeOf)
    (left right : Grade)
    (a : P.fibers.Carrier left)
    (b c : P.fibers.Carrier right) :
    P.multiply left right a (P.add right b c) =
      P.add (G.compose (gradeOf left) (gradeOf right))
        (P.multiply left right a b) (P.multiply left right a c) := by
  let C := P.multiplication.compatibility left right
  have hbc : NormalizationClassAdditionCompatible
      (P.fibers.canonicalUnit right) (P.fibers.canonicalUnitId right)
      (gradeOf right).dimension b.1 c.1 :=
    normalizationClassAdditiveFiber_add_compatible
      (P.fibers.canonicalUnit right) (P.fibers.canonicalUnitId right)
      (gradeOf right).dimension b.2 c.2
  have ha : NormalizationClassMultiplicationInput
      C.rule.leftCanonical C.rule.leftUnitId C.rule.leftDimension a.1 := by
    simpa [NormalizationClassMultiplicationInput, C.left_canonical,
      C.left_unit_id, C.left_dimension] using a.2
  have hb : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension b.1 := by
    simpa [NormalizationClassMultiplicationInput, C.right_canonical,
      C.right_unit_id, C.right_dimension] using b.2
  have hc : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension c.1 := by
    simpa [NormalizationClassMultiplicationInput, C.right_canonical,
      C.right_unit_id, C.right_dimension] using c.2
  have hSumFiber := (P.additiveGroup right).add b c
  have hSum : NormalizationClassMultiplicationInput
      C.rule.rightCanonical C.rule.rightUnitId C.rule.rightDimension
      (P.add right b c).1 := by
    simpa [NormalizationClassMultiplicationInput, C.right_canonical,
      C.right_unit_id, C.right_dimension] using hSumFiber.2
  have hProducts :
      NormalizationClassAdditionCompatible C.rule.resultCanonical
        C.rule.resultUnitId C.rule.resultDimension
        (P.multiply left right a b).1
        (P.multiply left right a c).1 := by
    exact normalizationClassAdditiveFiber_add_compatible
      C.rule.resultCanonical C.rule.resultUnitId C.rule.resultDimension
      (by simpa [NormalizationClassAdditiveFiber, C.result_canonical,
        C.result_unit_id, C.result_dimension] using
          (P.multiply left right a b).2)
      (by simpa [NormalizationClassAdditiveFiber, C.result_canonical,
        C.result_unit_id, C.result_dimension] using
          (P.multiply left right a c).2)
  apply Subtype.ext
  change normalizationClassMultiply C.rule a.1
      (normalizationClassAdd (P.fibers.canonicalUnit right)
        (P.fibers.canonicalUnitId right) (gradeOf right).dimension
        b.1 c.1 hbc) ha hSum =
    normalizationClassAdd C.rule.resultCanonical C.rule.resultUnitId
      C.rule.resultDimension
      (normalizationClassMultiply C.rule a.1 b.1 ha hb)
      (normalizationClassMultiply C.rule a.1 c.1 ha hc) hProducts
  exact normalizationClassMultiply_add_distrib_right C.rule
    (P.fibers.canonicalUnitId left) (P.fibers.canonicalUnitId right)
    C.rule.resultUnitId (gradeOf right).dimension C.rule.resultDimension
    a.1 b.1 c.1 hbc ha hb hc hSum hProducts


/-- A finite-support element of the direct sum of a graded algebraic
    family. Each grade retains its own carrier, while only finitely many
    components may differ from that grade's additive zero. The support
    witness is explicit, avoiding any assumption that the grade space itself
    is finite. -/
structure RelaticaGradedDirectSum
    {G : RelaticaGrading}
    [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) where
  component : (g : G.Grade) → A.Carrier g
  support : Finset G.Grade
  outside_support : ∀ g, g ∉ support → component g = A.zero g

namespace RelaticaGradedDirectSum

/-- The zero element has no nonzero graded components. -/
def zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    RelaticaGradedDirectSum A where
  component := A.zero
  support := ∅
  outside_support := by
    intro g hg
    exact A.zero_add g (A.zero g) |>.symm

/-- Embed one homogeneous element into the direct sum, with every other
    grade set to its additive zero. -/
def single
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g : G.Grade) (a : A.Carrier g) :
    RelaticaGradedDirectSum A where
  component := fun h => if h = g then
    cast (congrArg A.Carrier (by rfl)) a else A.zero h
  support := {g}
  outside_support := by
    intro h hh
    have hne : h ≠ g := by
      intro heq
      exact hh (Finset.mem_singleton.mpr heq)
    simp [hne]

/-- Projection onto a selected homogeneous component. -/
def project
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x : RelaticaGradedDirectSum A) (g : G.Grade) :
    A.Carrier g :=
  x.component g

@[simp] theorem project_single_same
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g : G.Grade) (a : A.Carrier g) :
    (single A g a).project g = a := by
  simp [project, single]


/-- The finite-support identity candidate for a unital homogeneous family.
    It is the singleton direct-sum element supported at the identity grade,
    with the family's distinguished homogeneous identity as its component. -/
def unitalOne
    {G : RelaticaUnitalGrading} [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G) :
    RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily :=
  single A.toRelaticaGradedAlgebraicFamily
    G.toRelaticaGrading.one A.one

@[simp] theorem project_unitalOne_identity
    {G : RelaticaUnitalGrading} [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G) :
    (unitalOne A).project G.toRelaticaGrading.one = A.one := by
  exact project_single_same A.toRelaticaGradedAlgebraicFamily
    G.toRelaticaGrading.one A.one

@[simp] theorem project_unitalOne_other
    {G : RelaticaUnitalGrading} [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (g : G.toRelaticaGrading.Grade)
    (h : g ≠ G.toRelaticaGrading.one) :
    (unitalOne A).project g =
      A.toRelaticaGradedAlgebraicFamily.zero g := by
  exact project_single_other A.toRelaticaGradedAlgebraicFamily
    G.toRelaticaGrading.one g A.one h


@[simp] theorem project_single_other
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) (a : A.Carrier g) (hne : h ≠ g) :
    (single A g a).project h = A.zero h := by
  simp [project, single, hne]


/-- Two direct-sum records are extensionally equivalent when every
    homogeneous projection agrees. This deliberately ignores the chosen
    finite-support witness: support sets are certificates, not semantic
    data, and need not be unique. -/
def Equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) : Prop :=
  ∀ g, x.project g = y.project g

theorem equivalent_refl
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x : RelaticaGradedDirectSum A) : Equivalent x x := by
  intro g
  rfl

theorem equivalent_symm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x y : RelaticaGradedDirectSum A}
    (h : Equivalent x y) : Equivalent y x := by
  intro g
  exact (h g).symm

theorem equivalent_trans
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x y z : RelaticaGradedDirectSum A}
    (hxy : Equivalent x y) (hyz : Equivalent y z) :
    Equivalent x z := by
  intro g
  exact (hxy g).trans (hyz g)

/-- Componentwise addition preserves finite support by taking the union
    of the two support certificates. -/
def add
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) :
    RelaticaGradedDirectSum A where
  component := fun g => A.add g (x.project g) (y.project g)
  support := x.support ∪ y.support
  outside_support := by
    intro g hg
    have hx : g ∉ x.support := fun h => hg (Finset.mem_union.mpr (Or.inl h))
    have hy : g ∉ y.support := fun h => hg (Finset.mem_union.mpr (Or.inr h))
    rw [x.outside_support g hx, y.outside_support g hy]
    exact A.zero_add g (A.zero g)

/-- Negation preserves finite support. The fact that the additive inverse
    of zero is zero follows from the additive-group laws in each grade. -/
def neg
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) :
    RelaticaGradedDirectSum A where
  component := fun g => A.neg g (x.project g)
  support := x.support
  outside_support := by
    intro g hg
    rw [x.outside_support g hg]
    have hnegzero : A.neg g (A.zero g) = A.zero g := by
      calc
        A.neg g (A.zero g) =
            A.add g (A.zero g) (A.neg g (A.zero g)) :=
          (A.zero_add g (A.neg g (A.zero g))).symm
        _ = A.zero g := A.add_neg g (A.zero g)
    exact hnegzero

@[simp] theorem project_add
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    (add A x y).project g = A.add g (x.project g) (y.project g) := rfl

@[simp] theorem project_neg
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) (g : G.Grade) :
    (neg A x).project g = A.neg g (x.project g) := rfl

theorem add_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y z : RelaticaGradedDirectSum A) :
    Equivalent (add A (add A x y) z) (add A x (add A y z)) := by
  intro g
  simp only [project_add]
  exact A.add_assoc g (x.project g) (y.project g) (z.project g)

theorem zero_add
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) :
    Equivalent (add A (zero A) x) x := by
  intro g
  simp only [project_add, project]
  exact A.zero_add g (x.project g)

theorem add_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) :
    Equivalent (add A x (zero A)) x := by
  intro g
  simp only [project_add, project]
  exact A.add_zero g (x.project g)

theorem add_neg
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) :
    Equivalent (add A x (neg A x)) (zero A) := by
  intro g
  simp only [project_add, project_neg, project]
  exact A.add_neg g (x.project g)

theorem add_comm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) :
    Equivalent (add A x y) (add A y x) := by
  intro g
  simp only [project_add]
  exact A.add_comm g (x.project g) (y.project g)


/-- The componentwise relation is a setoid: it is reflexive, symmetric,
    and transitive, so it can safely identify direct-sum records that differ
    only in their finite-support certificates. -/
def setoid
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    Setoid (RelaticaGradedDirectSum A) where
  r := Equivalent
  iseqv := ⟨equivalent_refl, equivalent_symm, equivalent_trans⟩

/-- Equivalent direct-sum records have identical homogeneous components. -/
theorem equivalent_iff_components
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) :
    Equivalent x y ↔ ∀ g, x.component g = y.component g := Iff.rfl

/-- Componentwise addition respects direct-sum equivalence in both inputs. -/
theorem add_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y') :
    Equivalent (add A x y) (add A x' y') := by
  intro g
  simp only [project_add]
  rw [hx g, hy g]

/-- Componentwise negation respects direct-sum equivalence. -/
theorem neg_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    {x y : RelaticaGradedDirectSum A}
    (h : Equivalent x y) :
    Equivalent (neg A x) (neg A y) := by
  intro g
  simp only [project_neg]
  rw [h g]

/-- The semantic direct sum: quotient finite-support records by
    componentwise equality, so support certificates are erased from
    mathematical identity. -/
abbrev QuotientCarrier
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :=
  Quotient (setoid A)

/-- The zero element of the semantic direct sum. -/
def quotientZero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    QuotientCarrier A :=
  Quotient.mk (setoid A) (zero A)

/-- Addition on the semantic direct sum is lifted from componentwise
    addition; well-definedness follows from add_respects_equivalent. -/
def quotientAdd
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    QuotientCarrier A → QuotientCarrier A → QuotientCarrier A :=
  Quotient.lift₂ (fun x y => Quotient.mk (setoid A) (add A x y))
    (by
      intro x x' y y' hx hy
      exact Quotient.sound (add_respects_equivalent A hx hy))

/-- Negation on the semantic direct sum is lifted from componentwise
    negation and is independent of the chosen finite-support record. -/
def quotientNeg
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    QuotientCarrier A → QuotientCarrier A :=
  Quotient.lift (fun x => Quotient.mk (setoid A) (neg A x))
    (by
      intro x y h
      exact Quotient.sound (neg_respects_equivalent A h))

/-- A homogeneous projection is well-defined on semantic direct-sum
    classes because equivalent records agree in every grade. -/
def quotientProject
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g : G.Grade) :
    QuotientCarrier A → A.Carrier g :=
  Quotient.lift (fun x => x.project g)
    (by
      intro x y h
      exact h g)

@[simp] theorem quotientProject_mk
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g : G.Grade) (x : RelaticaGradedDirectSum A) :
    quotientProject A g (Quotient.mk (setoid A) x) = x.project g := rfl

@[simp] theorem quotientAdd_mk
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) :
    quotientAdd A (Quotient.mk (setoid A) x)
      (Quotient.mk (setoid A) y) =
      Quotient.mk (setoid A) (add A x y) := rfl

@[simp] theorem quotientNeg_mk
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A) :
    quotientNeg A (Quotient.mk (setoid A) x) =
      Quotient.mk (setoid A) (neg A x) := rfl


/-- Associativity descends to the semantic quotient because it holds
    componentwise on every finite-support representative. -/
theorem quotientAdd_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y z : QuotientCarrier A) :
    quotientAdd A (quotientAdd A x y) z =
      quotientAdd A x (quotientAdd A y z) := by
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b
  refine Quotient.inductionOn z ?_
  intro c
  rw [quotientAdd_mk, quotientAdd_mk, quotientAdd_mk, quotientAdd_mk]
  exact Quotient.sound (add_assoc A a b c)

/-- The zero class is a left identity for quotient addition. -/
theorem quotientZero_add
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : QuotientCarrier A) :
    quotientAdd A (quotientZero A) x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  change Quotient.mk (setoid A) (add A (zero A) a) =
    Quotient.mk (setoid A) a
  exact Quotient.sound (zero_add A a)

/-- The zero class is a right identity for quotient addition. -/
theorem quotientAdd_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : QuotientCarrier A) :
    quotientAdd A x (quotientZero A) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  change Quotient.mk (setoid A) (add A a (zero A)) =
    Quotient.mk (setoid A) a
  exact Quotient.sound (add_zero A a)

/-- Every semantic direct-sum class has an additive inverse. -/
theorem quotientAdd_neg
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x : QuotientCarrier A) :
    quotientAdd A x (quotientNeg A x) = quotientZero A := by
  refine Quotient.inductionOn x ?_
  intro a
  change Quotient.mk (setoid A) (add A a (neg A a)) =
    Quotient.mk (setoid A) (zero A)
  exact Quotient.sound (add_neg A a)

/-- Addition on the semantic quotient is commutative. -/
theorem quotientAdd_comm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : QuotientCarrier A) :
    quotientAdd A x y = quotientAdd A y x := by
  refine Quotient.inductionOn x ?_
  intro a
  refine Quotient.inductionOn y ?_
  intro b
  rw [quotientAdd_mk, quotientAdd_mk]
  exact Quotient.sound (add_comm A a b)

/-- The finite-support semantic quotient is a commutative additive group.
    This is the unified additive structure assembled from the grade fibers. -/
def quotientAdditiveGroup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    RelaticaCommutativeAdditiveGroup (QuotientCarrier A) where
  zero := quotientZero A
  add := quotientAdd A
  neg := quotientNeg A
  add_assoc := quotientAdd_assoc A
  zero_add := quotientZero_add A
  add_zero := quotientAdd_zero A
  add_neg := quotientAdd_neg A
  add_comm := quotientAdd_comm A


/-- The finite set of grades that can occur in a product of two
    finite-support graded elements. It is the image of the Cartesian product
    of their supports under the declared grade multiplication. -/
def productSupport
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (x y : RelaticaGradedDirectSum A) : Finset G.Grade :=
  (x.support ×ˢ y.support).image (fun p => G.multiply p.1 p.2)

/-- A pair of supported input grades contributes to the output grade
    precisely when the grading law maps that pair to the requested grade. -/
theorem mem_productSupport_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    g ∈ productSupport x y ↔
      ∃ a ∈ x.support, ∃ b ∈ y.support, G.multiply a b = g := by
  simp [productSupport, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩

/-- Each supported grade pair has a typed product in the grade prescribed
    by the grading law. This is the summand from which convolution at an
    output grade will be assembled. -/
def productTerm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A)
    (a b : G.Grade) :
    A.Carrier (G.multiply a b) :=
  A.mul a b (x.project a) (y.project b)


/-- At each homogeneous grade pair, multiplication of a left componentwise
    sum splits into the sum of the two homogeneous products. This is the
    pointwise algebraic law needed on the overlap of the pair-set union. -/
theorem productTerm_add_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (a b : G.Grade) :
    productTerm A (add A x y) z a b =
      A.add (G.multiply a b)
        (productTerm A x z a b) (productTerm A y z a b) := by
  simp only [productTerm, project_add]
  exact A.left_distrib a b (x.project a) (y.project a) (z.project b)

/-- At each homogeneous grade pair, multiplication of a right componentwise
    sum splits into the sum of the two homogeneous products. -/
theorem productTerm_add_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (a b : G.Grade) :
    productTerm A x (add A y z) a b =
      A.add (G.multiply a b)
        (productTerm A x y a b) (productTerm A x z a b) := by
  simp only [productTerm, project_add]
  exact A.right_distrib a b (x.project a) (y.project b) (z.project b)

/-- Every nonzero convolution contribution is indexed by a pair from the
    finite Cartesian product of the two input supports. -/
theorem productTerm_zero_of_left_outside
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A)
    {a b : G.Grade} (ha : a ∉ x.support) :
    productTerm A x y a b = A.zero (G.multiply a b) := by
  simp [productTerm, x.outside_support a ha, A.zero_add]

theorem productTerm_zero_of_right_outside
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A)
    {a b : G.Grade} (hb : b ∉ y.support) :
    productTerm A x y a b = A.zero (G.multiply a b) := by
  simp [productTerm, y.outside_support b hb, A.zero_add]


/-- The finite set of supported grade pairs whose product has a specified
    output grade. Attaching membership proofs lets each summand retain the
    equality needed for dependent transport into that output fiber. -/
def productPairs
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    Finset (G.Grade × G.Grade) :=
  (x.support ×ˢ y.support).filter
    (fun p => G.multiply p.1 p.2 = g)


/-- The grade-pair enumeration for a sum in the left input is the union
    of the two individual enumerations. Pairs in the overlap are retained
    once by the finite-set union; their summand is handled by homogeneous
    distributivity in the subsequent fold argument. -/
theorem productPairs_add_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    productPairs (add A x y) z g =
      productPairs x z g ∪ productPairs y z g := by
  ext p
  simp [productPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_union]

/-- The corresponding grade-pair enumeration for a sum in the right
    input is the union of the two individual enumerations. -/
theorem productPairs_add_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    productPairs x (add A y z) g =
      productPairs x y g ∪ productPairs x z g := by
  ext p
  simp [productPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_union]

/-- A homogeneous product transported into the requested output fiber.
    The pair's membership proof supplies the grade equality. -/
def productSummand
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : {p : G.Grade × G.Grade // p ∈ productPairs x y g}) :
    A.Carrier g := by
  have hp := Finset.mem_filter.mp p.property
  exact cast (congrArg A.Carrier hp.2)
    (productTerm A x y p.val.1 p.val.2)

/-- Multiplication by the finite-support identity candidate on the
    left reproduces each homogeneous component before the convolution fold.
    The grade transport is exactly the left identity law of the unital
    homogeneous family. -/
theorem productTerm_unitalOne_left
    {G : RelaticaUnitalGrading} [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily)
    (g : G.toRelaticaGrading.Grade) :
    cast (congrArg A.Carrier (G.toRelaticaGrading.one_mul g))
      (productTerm A.toRelaticaGradedAlgebraicFamily
        (unitalOne A) x G.toRelaticaGrading.one g) = x.project g := by
  change cast (congrArg A.Carrier (G.toRelaticaGrading.one_mul g))
    (A.toRelaticaGradedAlgebraicFamily.mul
      G.toRelaticaGrading.one g A.one (x.project g)) = x.project g
  exact A.one_mul g (x.project g)

/-- Multiplication by the finite-support identity candidate on the right
    reproduces each homogeneous component before the convolution fold. -/
theorem productTerm_unitalOne_right
    {G : RelaticaUnitalGrading} [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily)
    (g : G.toRelaticaGrading.Grade) :
    cast (congrArg A.Carrier (G.toRelaticaGrading.mul_one g))
      (productTerm A.toRelaticaGradedAlgebraicFamily
        x (unitalOne A) g G.toRelaticaGrading.one) = x.project g := by
  change cast (congrArg A.Carrier (G.toRelaticaGrading.mul_one g))
    (A.toRelaticaGradedAlgebraicFamily.mul
      g G.toRelaticaGrading.one (x.project g) A.one) = x.project g
  exact A.mul_one g (x.project g)

/-- Convolution at one output grade: fold the finite list of supported
    grade pairs, adding every transported homogeneous product. The fixed
    Finset order makes this definition executable without requiring an
    additional global additive typeclass. -/
def convolutionComponent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    A.Carrier g :=
  ((productPairs x y g).attach.toList).foldl
    (fun acc p => A.add g acc (productSummand x y g p))
    (A.zero g)

/-- The convolution of two finite-support graded elements. Its support is
    bounded by the image of the Cartesian product of the input supports. -/
def convolution
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) :
    RelaticaGradedDirectSum A where
  component := convolutionComponent A x y
  support := productSupport x y
  outside_support := by
    intro g hg
    have hpairs : productPairs x y g = ∅ := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        have hp' := Finset.mem_filter.mp hp
        have hpair := Finset.mem_product.mp hp'.1
        have hmem : g ∈ productSupport x y :=
          (mem_productSupport_iff x y g).2
            ⟨p.1, hpair.1, p.2, hpair.2, hp'.2⟩
        exact False.elim (hg hmem)
      · intro hp
        simp at hp
    simp [convolutionComponent, hpairs]

/-- Projection of convolution is exactly its finite homogeneous-product
    fold, providing the component-level specification of multiplication. -/
@[simp] theorem project_convolution
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolution A x y).project g = convolutionComponent A x y g := rfl


/-- Left convolution by the finite-support identity candidate reproduces
    every homogeneous component. The product-pair fold has at most the
    single contributing pair (identity grade, g); outside the input support
    both sides are zero. -/
theorem convolutionComponent_unitalOne_left
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily)
    (g : G.toRelaticaGrading.Grade) :
    convolutionComponent A.toRelaticaGradedAlgebraicFamily
      (unitalOne A) x g = x.project g := by
  by_cases hg : g ∈ x.support
  · simp [convolutionComponent, productPairs, unitalOne,
      RelaticaGradedDirectSum.single, hg,
      G.toRelaticaGrading.one_mul, productSummand, productTerm,
      A.one_mul]
  · have hx : x.project g =
        A.toRelaticaGradedAlgebraicFamily.zero g :=
      x.outside_support g hg
    simp [convolutionComponent, productPairs, unitalOne,
      RelaticaGradedDirectSum.single, hg,
      G.toRelaticaGrading.one_mul, productSummand, productTerm, hx]

/-- Right convolution by the finite-support identity candidate reproduces
    every homogeneous component. -/
theorem convolutionComponent_unitalOne_right
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily)
    (g : G.toRelaticaGrading.Grade) :
    convolutionComponent A.toRelaticaGradedAlgebraicFamily
      x (unitalOne A) g = x.project g := by
  by_cases hg : g ∈ x.support
  · simp [convolutionComponent, productPairs, unitalOne,
      RelaticaGradedDirectSum.single, hg,
      G.toRelaticaGrading.mul_one, productSummand, productTerm,
      A.mul_one]
  · have hx : x.project g =
        A.toRelaticaGradedAlgebraicFamily.zero g :=
      x.outside_support g hg
    simp [convolutionComponent, productPairs, unitalOne,
      RelaticaGradedDirectSum.single, hg,
      G.toRelaticaGrading.mul_one, productSummand, productTerm, hx]

/-- The left convolution identity law on the finite-support direct
    sum, stated using semantic equivalence because support certificates are
    not part of the represented mathematical element. -/
theorem convolution_unitalOne_left_equivalent
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily) :
    Equivalent
      (convolution A.toRelaticaGradedAlgebraicFamily (unitalOne A) x) x := by
  intro g
  rw [project_convolution]
  exact convolutionComponent_unitalOne_left A x g

/-- The right convolution identity law on the finite-support direct sum. -/
theorem convolution_unitalOne_right_equivalent
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : RelaticaGradedDirectSum A.toRelaticaGradedAlgebraicFamily) :
    Equivalent
      (convolution A.toRelaticaGradedAlgebraicFamily x (unitalOne A)) x := by
  intro g
  rw [project_convolution]
  exact convolutionComponent_unitalOne_right A x g



/-- Homogeneous multiplication depends only on the represented components,
    not on the finite-support certificates carried by the direct-sum records. -/
theorem productTerm_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (a b : G.Grade) :
    productTerm A x y a b = productTerm A x' y' a b := by
  simp [productTerm, hx a, hy b]

/-- For a fixed supported grade pair and output-grade witness, the
    transported homogeneous summand is independent of the representatives'
    component functions. -/
theorem productSummand_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade)
    (p : {p : G.Grade × G.Grade // p ∈ productPairs x y g})
    (p' : {p : G.Grade × G.Grade // p ∈ productPairs x' y' g})
    (hp : p.val = p'.val) :
    productSummand x y g p =
      productSummand x' y' g p' := by
  subst hp
  simp [productSummand, productTerm, hx, hy]



/-- A nonzero homogeneous product forces its grade pair to occur in every
    support certificate for componentwise-equivalent inputs. Thus two
    equivalent input pairs can differ in productPairs only at pairs whose
    homogeneous contribution is zero. -/
theorem productPairs_mem_iff_of_productTerm_ne_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    {a b g : G.Grade}
    (hgrade : G.multiply a b = g)
    (hnz : productTerm A x y a b ≠ A.zero (G.multiply a b)) :
    (a, b) ∈ productPairs x y g ↔
      (a, b) ∈ productPairs x' y' g := by
  have hxa : x.project a ≠ A.zero a := by
    intro hz
    exact hnz (productTerm_zero_of_left_component_zero A x y hz)
  have hyb : y.project b ≠ A.zero b := by
    intro hz
    exact hnz (productTerm_zero_of_right_component_zero A x y hz)
  have hxa' : x'.project a ≠ A.zero a := by
    intro hz
    apply hxa
    rw [hx a, hz]
  have hyb' : y'.project b ≠ A.zero b := by
    intro hz
    apply hyb
    rw [hy b, hz]
  have hxs : a ∈ x.support := by
    by_contra hnot
    exact hxa (x.outside_support a hnot)
  have hys : b ∈ y.support := by
    by_contra hnot
    exact hyb (y.outside_support b hnot)
  have hxs' : a ∈ x'.support := by
    by_contra hnot
    exact hxa' (x'.outside_support a hnot)
  have hys' : b ∈ y'.support := by
    by_contra hnot
    exact hyb' (y'.outside_support b hnot)
  simp [productPairs, hgrade, hxs, hys, hxs', hys']

/-- When the finite-support certificates agree, componentwise-equivalent
    inputs produce the same convolution component. This isolates the
    remaining support-independence problem: removing the equal-support
    hypothesis requires proving that extra supported pairs contribute zero
    to the finite fold. -/
theorem convolutionComponent_respects_equivalent_of_support_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (hxs : x.support = x'.support)
    (hys : y.support = y'.support)
    (g : G.Grade) :
    convolutionComponent A x y g =
      convolutionComponent A x' y' g := by
  subst hxs
  subst hys
  simp [convolutionComponent, productPairs, productSummand,
    productTerm, hx, hy]

/-- Under equal support certificates, convolution is componentwise
    equivalent. The unrestricted theorem is deliberately left for the
    subsequent zero-contribution fold argument. -/
theorem convolution_respects_equivalent_of_support_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (hxs : x.support = x'.support)
    (hys : y.support = y'.support) :
    Equivalent (convolution A x y) (convolution A x' y') := by
  intro g
  exact convolutionComponent_respects_equivalent_of_support_eq
    hx hy hxs hys g



/-- Apply finite-fold extensionality to actual convolution components when
    their filtered grade-pair finsets coincide. The attached lists then
    enumerate the same subtype, and componentwise equivalence identifies
    each transported homogeneous contribution. -/
theorem convolutionComponent_respects_equivalent_of_productPairs_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade)
    (hpairs : productPairs x y g = productPairs x' y' g) :
    convolutionComponent A x y g =
      convolutionComponent A x' y' g := by
  subst hpairs
  simp [convolutionComponent, productSummand, productTerm, hx, hy]

/-- The corresponding direct-sum convolution result is componentwise
    equivalent whenever the actual output-grade pair sets agree. -/
theorem convolution_respects_equivalent_of_productPairs_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (hpairs : ∀ g, productPairs x y g = productPairs x' y' g) :
    Equivalent (convolution A x y) (convolution A x' y') := by
  intro g
  exact convolutionComponent_respects_equivalent_of_productPairs_eq
    hx hy g (hpairs g)



/-- Every grade pair present in one convolution pair set but absent from
    an equivalent pair set has zero homogeneous product. This states the
    symmetric-difference fact directly for the actual filtered pair sets,
    before the dependent transport into the output fiber. -/
theorem productTerm_zero_on_pair_set_difference
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    {g : G.Grade} {p : G.Grade × G.Grade}
    (hp : p ∈ productPairs x y g)
    (hnot : p ∉ productPairs x' y' g) :
    productTerm A x y p.1 p.2 =
      A.zero (G.multiply p.1 p.2) := by
  have hgrade : G.multiply p.1 p.2 = g :=
    (Finset.mem_filter.mp hp).2
  apply productTerm_zero_when_pair_omitted (A := A) hx hy
  intro hother
  apply hnot
  simpa [productPairs, hgrade] using hother

/-- The same symmetric-difference zero law in the reverse direction. -/
theorem productTerm_zero_on_pair_set_difference_rev
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y')
    {g : G.Grade} {p : G.Grade × G.Grade}
    (hp : p ∈ productPairs x' y' g)
    (hnot : p ∉ productPairs x y g) :
    productTerm A x' y' p.1 p.2 =
      A.zero (G.multiply p.1 p.2) := by
  have hgrade : G.multiply p.1 p.2 = g :=
    (Finset.mem_filter.mp hp).2
  apply productTerm_zero_when_pair_omitted (A := A)
    (x := x') (x' := x) (y := y') (y' := y)
    (Equivalent.symm hx) (Equivalent.symm hy)
  intro hother
  apply hnot
  simpa [productPairs, hgrade] using hother



/-- The nonzero-contribution sub-finsets of equivalent convolution pair
    sets are identical. Thus all support-certificate differences are
    confined to pairs whose homogeneous product is zero. -/
theorem productPairs_nonzero_filter_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y')
    (g : G.Grade) :
    (productPairs x y g).filter
        (fun p => productTerm A x y p.1 p.2 ≠
          A.zero (G.multiply p.1 p.2)) =
      (productPairs x' y' g).filter
        (fun p => productTerm A x' y' p.1 p.2 ≠
          A.zero (G.multiply p.1 p.2)) := by
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hnz⟩
    have hgrade : G.multiply p.1 p.2 = g :=
      (Finset.mem_filter.mp hp).2
    have hp' :=
      (productPairs_mem_iff_of_productTerm_ne_zero
        (A := A) hx hy hgrade hnz).mp hp
    refine ⟨hp', ?_⟩
    simpa [productTerm_respects_equivalent (A := A) hx hy p.1 p.2] using hnz
  · rintro ⟨hp, hnz⟩
    have hgrade : G.multiply p.1 p.2 = g :=
      (Finset.mem_filter.mp hp).2
    have hterm : productTerm A x y p.1 p.2 =
        productTerm A x' y' p.1 p.2 :=
      productTerm_respects_equivalent (A := A) hx hy p.1 p.2
    have hp' :=
      (productPairs_mem_iff_of_productTerm_ne_zero
        (A := A) (hx := Equivalent.symm hx)
        (hy := Equivalent.symm hy) hgrade
        (by simpa [hterm] using hnz)).mpr hp
    exact ⟨hp', by simpa [hterm] using hnz⟩

/-- Any pair in the symmetric difference of equivalent convolution pair
    sets lies outside the common nonzero-contribution sub-finset. -/
theorem pair_not_in_nonzero_filter_of_pair_set_difference
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y')
    {g : G.Grade} {p : G.Grade × G.Grade}
    (hp : p ∈ productPairs x y g)
    (hnot : p ∉ productPairs x' y' g) :
    p ∉ (productPairs x y g).filter
      (fun q => productTerm A x y q.1 q.2 ≠
        A.zero (G.multiply q.1 q.2)) := by
  intro hfiltered
  have hnz := (Finset.mem_filter.mp hfiltered).2
  have hgrade : G.multiply p.1 p.2 = g :=
    (Finset.mem_filter.mp hp).2
  have hp' :=
    (productPairs_mem_iff_of_productTerm_ne_zero
      (A := A) hx hy hgrade hnz).mp hp
  exact hnot hp'


/-- Right cancellation follows from the additive-group axioms. -/
theorem add_right_cancel
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g : G.Grade) {a b c : A.Carrier g}
    (h : A.add g a c = A.add g b c) : a = b := by
  have h' := congrArg (fun t => A.add g t (A.neg g c)) h
  calc
    a = A.add g (A.add g a c) (A.neg g c) := by
      rw [A.add_assoc, A.add_neg, A.add_zero]
    _ = A.add g (A.add g b c) (A.neg g c) := h'
    _ = b := by
      rw [A.add_assoc, A.add_neg, A.add_zero]

/-- Multiplication by a homogeneous additive zero on the left is zero.
    This is derived from distributivity and additive cancellation rather
    than assumed as an extra field of the graded algebra package. -/
theorem mul_zero_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) (b : A.Carrier h) :
    A.mul g h (A.zero g) b = A.zero (G.multiply g h) := by
  apply add_right_cancel A (G.multiply g h)
    (a := A.mul g h (A.zero g) b)
    (b := A.zero (G.multiply g h))
    (c := A.mul g h (A.zero g) b)
  calc
    A.add (G.multiply g h)
        (A.mul g h (A.zero g) b)
        (A.mul g h (A.zero g) b) =
      A.mul g h (A.add g (A.zero g) (A.zero g)) b :=
        (A.left_distrib g h (A.zero g) (A.zero g) b).symm
    _ = A.mul g h (A.zero g) b := by rw [A.zero_add]
    _ = A.add (G.multiply g h)
        (A.zero (G.multiply g h))
        (A.mul g h (A.zero g) b) := by rw [A.zero_add]

/-- Multiplication by a homogeneous additive zero on the right is zero. -/
theorem mul_zero_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (g h : G.Grade) (a : A.Carrier g) :
    A.mul g h a (A.zero h) = A.zero (G.multiply g h) := by
  apply add_right_cancel A (G.multiply g h)
    (a := A.mul g h a (A.zero h))
    (b := A.zero (G.multiply g h))
    (c := A.mul g h a (A.zero h))
  calc
    A.add (G.multiply g h)
        (A.mul g h a (A.zero h))
        (A.mul g h a (A.zero h)) =
      A.mul g h a (A.add h (A.zero h) (A.zero h)) :=
        (A.right_distrib g h a (A.zero h) (A.zero h)).symm
    _ = A.mul g h a (A.zero h) := by rw [A.zero_add]
    _ = A.add (G.multiply g h)
        (A.zero (G.multiply g h))
        (A.mul g h a (A.zero h)) := by rw [A.zero_add]

/-- A convolution contribution vanishes whenever its left homogeneous
    component is zero. -/
theorem productTerm_zero_of_left_component_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A)
    {a b : G.Grade} (ha : x.project a = A.zero a) :
    productTerm A x y a b = A.zero (G.multiply a b) := by
  simp [productTerm, ha, mul_zero_left]

/-- A convolution contribution vanishes whenever its right homogeneous
    component is zero. -/
theorem productTerm_zero_of_right_component_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A)
    {a b : G.Grade} (hb : y.project b = A.zero b) :
    productTerm A x y a b = A.zero (G.multiply a b) := by
  simp [productTerm, hb, mul_zero_right]


 /-- If an equivalent representation omits a supported grade pair, the
    corresponding homogeneous product is zero. This is the key bridge
    between differing support certificates: omitted pairs cannot affect
    the convolution value. -/
theorem productTerm_zero_when_pair_omitted
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    {a b : G.Grade}
    (hnot : (a, b) ∉ productPairs x' y' (G.multiply a b)) :
    productTerm A x y a b = A.zero (G.multiply a b) := by
  have hnot' : ¬ (a ∈ x'.support ∧ b ∈ y'.support) := by
    simpa [productPairs] using hnot
  rcases not_and_or.mp hnot' with ha | hb
  · have hz : x.project a = A.zero a := by
      rw [hx a, x'.outside_support a ha]
    exact productTerm_zero_of_left_component_zero A x y hz
  · have hz : y.project b = A.zero b := by
      rw [hy b, y'.outside_support b hb]
    exact productTerm_zero_of_right_component_zero A x y hz


/-- When a supported pair in one representation is absent from an
    equivalent representation, its transported convolution summand is
    zero in the exact output fiber. This turns the product-term zero law
    into a statement directly about the finite convolution fold. -/
theorem productSummand_zero_when_other_omits
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    {a b : G.Grade}
    (ha : a ∈ x.support) (hb : b ∈ y.support)
    (hnot : (a, b) ∉ productPairs x' y' (G.multiply a b)) :
    productSummand x y (G.multiply a b)
      ⟨(a, b), by
        simp [productPairs, ha, hb]⟩ =
      A.zero (G.multiply a b) := by
  simp only [productSummand]
  simpa using productTerm_zero_when_pair_omitted
    (A := A) hx hy hnot


/-- Folding a finite list of zero contributions leaves an accumulator
    unchanged. This is the basic insertion/deletion lemma needed to compare
    convolution folds whose support certificates differ. -/
theorem foldl_add_zero_terms
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) (terms : List (G.Grade × G.Grade))
    (summand : G.Grade × G.Grade → A.Carrier g)
    (hzero : ∀ p, p ∈ terms → summand p = A.zero g)
    (acc : A.Carrier g) :
    terms.foldl
      (fun current p => A.add g current (summand p)) acc = acc := by
  induction terms generalizing acc with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.foldl_cons]
      rw [hzero p (by simp)]
      exact ih (by
        intro q hq
        exact hzero q (by simp [hq]))

/-- Appending any finite block of zero-valued contributions does not
    change a convolution fold. This makes explicit that support certificates
    may safely contain additional zero terms. -/
theorem foldl_add_append_zero_terms
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) (prefix suffix : List (G.Grade × G.Grade))
    (summand : G.Grade × G.Grade → A.Carrier g)
    (hzero : ∀ p, p ∈ suffix → summand p = A.zero g) :
    (prefix ++ suffix).foldl
      (fun current p => A.add g current (summand p)) (A.zero g) =
    prefix.foldl
      (fun current p => A.add g current (summand p)) (A.zero g) := by
  simp only [List.foldl_append]
  exact foldl_add_zero_terms g suffix summand hzero
    (prefix.foldl
      (fun current p => A.add g current (summand p)) (A.zero g))


/-- A finite additive fold is invariant under swapping two adjacent
    contributions. Associativity moves the accumulator aside, and
    commutativity exchanges the two contributions. -/
theorem foldl_add_adjacent_swap
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) (f : α → A.Carrier g)
    (acc : A.Carrier g) (a b : α) (tail : List α) :
    (a :: b :: tail).foldl
      (fun current item => A.add g current (f item)) acc =
    (b :: a :: tail).foldl
      (fun current item => A.add g current (f item)) acc := by
  simp only [List.foldl_cons]
  have hswap :
      A.add g (A.add g acc (f a)) (f b) =
        A.add g (A.add g acc (f b)) (f a) := by
    calc
      A.add g (A.add g acc (f a)) (f b) =
          A.add g acc (A.add g (f a) (f b)) :=
        A.add_assoc g acc (f a) (f b)
      _ = A.add g acc (A.add g (f b) (f a)) := by
        rw [A.add_comm g (f a) (f b)]
      _ = A.add g (A.add g acc (f b)) (f a) :=
        (A.add_assoc g acc (f b) (f a)).symm
  exact congrArg
    (fun seed => tail.foldl
      (fun current item => A.add g current (f item)) seed) hswap

/-- Finite additive folds depend only on the multiset of their
    contributions, not on the enumeration order. This is the permutation
    invariance needed when two support certificates enumerate the same
    grade pairs differently. -/
theorem foldl_add_perm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (f : α → A.Carrier g) {left right : List α}
    (hperm : left.Perm right) (acc : A.Carrier g) :
    left.foldl
      (fun current item => A.add g current (f item)) acc =
    right.foldl
      (fun current item => A.add g current (f item)) acc := by
  induction hperm with
  | nil => rfl
  | cons a h ih =>
      simp only [List.foldl_cons]
      exact congrArg
        (fun seed => seed) ih
  | swap a b tail =>
      exact foldl_add_adjacent_swap g f acc a b tail
  | trans h₁ h₂ ih₁ ih₂ =>
      exact ih₁.trans ih₂


 /-- A finite additive fold distributes over pointwise addition when
    both contribution functions are accumulated over the same ordered list.
    The proof keeps independent accumulators for the two summands and uses
    associativity and commutativity only to regroup each next contribution. -/
theorem foldl_add_pointwise_add
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (left right : α → A.Carrier g) (terms : List α)
    (leftSeed rightSeed : A.Carrier g) :
    terms.foldl
      (fun acc a => A.add g acc (A.add g (left a) (right a)))
      (A.add g leftSeed rightSeed) =
    A.add g
      (terms.foldl (fun acc a => A.add g acc (left a)) leftSeed)
      (terms.foldl (fun acc a => A.add g acc (right a)) rightSeed) := by
  induction terms generalizing leftSeed rightSeed with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have hseed :
          A.add g (A.add g leftSeed rightSeed)
              (A.add g (left a) (right a)) =
            A.add g (A.add g leftSeed (left a))
              (A.add g rightSeed (right a)) := by
        calc
          A.add g (A.add g leftSeed rightSeed)
              (A.add g (left a) (right a)) =
            A.add g leftSeed
              (A.add g rightSeed (A.add g (left a) (right a))) :=
                A.add_assoc g leftSeed rightSeed
                  (A.add g (left a) (right a))
          _ = A.add g leftSeed
              (A.add g (A.add g rightSeed (left a)) (right a)) := by
                rw [← A.add_assoc g rightSeed (left a) (right a)]
          _ = A.add g leftSeed
              (A.add g (A.add g (left a) rightSeed) (right a)) := by
                rw [A.add_comm g rightSeed (left a)]
          _ = A.add g leftSeed
              (A.add g (left a) (A.add g rightSeed (right a))) := by
                rw [A.add_assoc g (left a) rightSeed (right a)]
          _ = A.add g (A.add g leftSeed (left a))
              (A.add g rightSeed (right a)) :=
                (A.add_assoc g leftSeed (left a)
                  (A.add g rightSeed (right a))).symm
      rw [hseed]
      exact ih (A.add g leftSeed (left a))
        (A.add g rightSeed (right a))


/-- Combined finite-fold invariance: if two lists enumerate the same
    contributions up to permutation, and the second list has only
    zero-valued extra terms appended, then their additive folds agree.
    This packages order independence and zero-term elimination into one
    reusable theorem for finite convolution comparisons. -/
theorem foldl_add_perm_append_zero_terms
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (summand : α → A.Carrier g)
    {left right extra : List α}
    (hperm : left.Perm right)
    (hextra : ∀ a, a ∈ extra → summand a = A.zero g) :
    left.foldl
      (fun current a => A.add g current (summand a)) (A.zero g) =
    (right ++ extra).foldl
      (fun current a => A.add g current (summand a)) (A.zero g) := by
  calc
    left.foldl
        (fun current a => A.add g current (summand a)) (A.zero g) =
      right.foldl
        (fun current a => A.add g current (summand a)) (A.zero g) :=
      foldl_add_perm g summand hperm (A.zero g)
    _ = (right ++ extra).foldl
        (fun current a => A.add g current (summand a)) (A.zero g) :=
      (foldl_add_append_zero_terms g right extra summand hextra).symm


/-- Finite-fold extensibility: two enumerations may differ by a
    permutation of their shared contributions, and each may independently
    contain a finite extension consisting only of zero-valued terms. The
    resulting additive folds are equal. -/
theorem foldl_add_extensible
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (summand : α → A.Carrier g)
    {left right leftExtra rightExtra : List α}
    (hperm : left.Perm right)
    (hleftZero : ∀ a, a ∈ leftExtra → summand a = A.zero g)
    (hrightZero : ∀ a, a ∈ rightExtra → summand a = A.zero g) :
    (left ++ leftExtra).foldl
      (fun current a => A.add g current (summand a)) (A.zero g) =
    (right ++ rightExtra).foldl
      (fun current a => A.add g current (summand a)) (A.zero g) := by
  calc
    (left ++ leftExtra).foldl
        (fun current a => A.add g current (summand a)) (A.zero g) =
      left.foldl
        (fun current a => A.add g current (summand a)) (A.zero g) :=
      foldl_add_append_zero_terms g left leftExtra summand hleftZero
    _ = right.foldl
        (fun current a => A.add g current (summand a)) (A.zero g) :=
      foldl_add_perm g summand hperm (A.zero g)
    _ = (right ++ rightExtra).foldl
        (fun current a => A.add g current (summand a)) (A.zero g) :=
      (foldl_add_append_zero_terms g right rightExtra summand
        hrightZero).symm


/-- Convolution-specific finite-fold principle. Once homogeneous grade
    pairs have been transported into a fixed output fiber, permutation of
    the common pairs and insertion of pairs whose products are zero do not
    change their accumulated contribution. The caller supplies the
    grade-pair enumeration and its zero proof, keeping dependent grade
    transport explicit at the boundary. -/
theorem convolution_pair_fold_invariant
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade)
    (term : G.Grade × G.Grade → A.Carrier g)
    {common leftExtra rightExtra :
      List (G.Grade × G.Grade)}
    (hcommon : common.Perm common)
    (hleftZero : ∀ p, p ∈ leftExtra → term p = A.zero g)
    (hrightZero : ∀ p, p ∈ rightExtra → term p = A.zero g) :
    (common ++ leftExtra).foldl
        (fun acc p => A.add g acc (term p)) (A.zero g) =
    (common ++ rightExtra).foldl
        (fun acc p => A.add g acc (term p)) (A.zero g) := by
  calc
    (common ++ leftExtra).foldl
        (fun acc p => A.add g acc (term p)) (A.zero g) =
      common.foldl
        (fun acc p => A.add g acc (term p)) (A.zero g) := by
          exact foldl_add_append_zero_terms g common leftExtra term hleftZero
    _ =
      (common ++ rightExtra).foldl
        (fun acc p => A.add g acc (term p)) (A.zero g) := by
          symm
          exact foldl_add_append_zero_terms g common rightExtra term hrightZero


/-- Filtering zero-valued entries out of a finite additive fold does not
    change its value. This is the list-level bridge between convolution's
    actual attached-pair enumeration and the common nonzero pair finset. -/
theorem foldl_add_eq_foldl_filter_nonzero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (terms : List α) (summand : α → A.Carrier g)
    (keep : α → Prop) [DecidablePred keep]
    (hzero : ∀ a, ¬ keep a → summand a = A.zero g)
    (acc : A.Carrier g) :
    terms.foldl
        (fun current a => A.add g current (summand a)) acc =
      (terms.filter keep).foldl
        (fun current a => A.add g current (summand a)) acc := by
  induction terms generalizing acc with
  | nil => rfl
  | cons a rest ih =>
      by_cases hk : keep a
      · simp only [List.filter_cons, hk, List.foldl_cons]
        exact ih (A.add g acc (summand a))
      · simp only [List.filter_cons, hk, if_false, List.foldl_cons]
        rw [hzero a hk, A.add_zero]
        exact ih acc

 /-- A pointwise sum fold can be split into two independently filtered
     finite folds. Each contribution function may have its own finite support:
     outside its predicate it is required to vanish. This is the aggregation
     principle needed when the two convolution inputs have different supports. -/
theorem foldl_add_pointwise_add_filter
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (terms : List α)
    (left right : α → A.Carrier g)
    (keepLeft keepRight : α → Prop)
    [DecidablePred keepLeft] [DecidablePred keepRight]
    (hleftZero : ∀ a, ¬ keepLeft a → left a = A.zero g)
    (hrightZero : ∀ a, ¬ keepRight a → right a = A.zero g) :
    terms.foldl
        (fun acc a => A.add g acc (A.add g (left a) (right a)))
        (A.zero g) =
      A.add g
        ((terms.filter keepLeft).foldl
          (fun acc a => A.add g acc (left a)) (A.zero g))
        ((terms.filter keepRight).foldl
          (fun acc a => A.add g acc (right a)) (A.zero g)) := by
  calc
    terms.foldl
        (fun acc a => A.add g acc (A.add g (left a) (right a)))
        (A.zero g) =
      A.add g
        (terms.foldl (fun acc a => A.add g acc (left a)) (A.zero g))
        (terms.foldl (fun acc a => A.add g acc (right a)) (A.zero g)) := by
          simpa [A.zero_add] using
            (foldl_add_pointwise_add (A := A) g left right terms
              (A.zero g) (A.zero g))
    _ =
      A.add g
        ((terms.filter keepLeft).foldl
          (fun acc a => A.add g acc (left a)) (A.zero g))
        ((terms.filter keepRight).foldl
          (fun acc a => A.add g acc (right a)) (A.zero g)) := by
          rw [foldl_add_eq_foldl_filter_nonzero g terms left
            keepLeft hleftZero (A.zero g)]
          rw [foldl_add_eq_foldl_filter_nonzero g terms right
            keepRight hrightZero (A.zero g)]


/-- The common nonzero-filter theorem therefore applies to every actual
    convolution fold after zero-valued attached pairs have been removed.
    This formulation leaves the dependent pair-to-output transport visible
    in the summand function, rather than hiding it behind a scalar proxy. -/
theorem convolutionComponent_eq_filtered_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade)
    (keep :
      {p : G.Grade × G.Grade // p ∈ productPairs x y g} → Prop)
    [DecidablePred keep]
    (hzero : ∀ p, ¬ keep p →
      productSummand x y g p = A.zero g) :
    convolutionComponent A x y g =
      ((productPairs x y g).attach.toList.filter keep).foldl
        (fun acc p => A.add g acc (productSummand x y g p))
        (A.zero g) := by
  exact foldl_add_eq_foldl_filter_nonzero g
    (productPairs x y g).attach.toList
    (productSummand x y g) keep hzero (A.zero g)


 /-- Filtering the raw enumeration of a finite union by membership
     in the left operand gives exactly that operand's enumeration, up to
     permutation. The attached subtype proofs are erased before comparing
     the duplicate-free lists. -/
theorem finset_union_attach_values_filter_left_perm
    {α : Type} [DecidableEq α] (s t : Finset α) :
    ((s ∪ t).attach.toList.map Subtype.val).filter
        (fun a => a ∈ s) ~
      s.attach.toList.map Subtype.val := by
  apply List.Perm.of_nodup_iff.mpr
  · apply List.Nodup.filter
    apply List.Nodup.map
    · intro a b h
      exact Subtype.ext h
    · exact (s ∪ t).attach.nodup_toList
  · apply List.Nodup.map
    · intro a b h
      exact Subtype.ext h
    · exact s.attach.nodup_toList
  · apply Finset.ext_iff.mp
    apply Finset.ext
    intro a
    simp only [List.mem_toFinset, List.mem_filter, List.mem_map,
      Function.comp_apply]
    constructor
    · rintro ⟨⟨b, hb⟩, hba, has⟩
      cases hba
      exact ⟨⟨a, has⟩, rfl⟩
    · rintro ⟨⟨b, hb⟩, hba⟩
      cases hba
      exact ⟨⟨a, Finset.mem_union.mpr (Or.inl hb)⟩, rfl,
        Finset.mem_union.mpr (Or.inl hb)⟩

/-- The symmetric filtered-union enumeration for the right operand. -/
theorem finset_union_attach_values_filter_right_perm
    {α : Type} [DecidableEq α] (s t : Finset α) :
    ((s ∪ t).attach.toList.map Subtype.val).filter
        (fun a => a ∈ t) ~
      t.attach.toList.map Subtype.val := by
  simpa [Finset.union_comm] using
    (finset_union_attach_values_filter_left_perm (s := t) (t := s))

 /-- Finite-union fold decomposition. A fold over the union's
     duplicate-free enumeration, with pointwise-added summands, splits into
     the two individual folds. Overlapping elements occur once in the union
     enumeration, while their two contributions are both retained by the
     pointwise sum. -/
theorem foldl_add_finite_union
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type} [DecidableEq α]
    (s t : Finset α)
    (left right : α → A.Carrier g)
    (hleftZero : ∀ a, a ∉ s → left a = A.zero g)
    (hrightZero : ∀ a, a ∉ t → right a = A.zero g) :
    ((s ∪ t).attach.toList.map Subtype.val).foldl
        (fun acc a => A.add g acc (A.add g (left a) (right a)))
        (A.zero g) =
      A.add g
        ((s.attach.toList.map Subtype.val).foldl
          (fun acc a => A.add g acc (left a)) (A.zero g))
        ((t.attach.toList.map Subtype.val).foldl
          (fun acc a => A.add g acc (right a)) (A.zero g)) := by
  calc
    ((s ∪ t).attach.toList.map Subtype.val).foldl
        (fun acc a => A.add g acc (A.add g (left a) (right a)))
        (A.zero g) =
      A.add g
        ((((s ∪ t).attach.toList.map Subtype.val).filter
          (fun a => a ∈ s)).foldl
            (fun acc a => A.add g acc (left a)) (A.zero g))
        ((((s ∪ t).attach.toList.map Subtype.val).filter
          (fun a => a ∈ t)).foldl
            (fun acc a => A.add g acc (right a)) (A.zero g)) := by
          apply foldl_add_pointwise_add_filter
          · intro a ha
            exact hleftZero a ha
          · intro a ha
            exact hrightZero a ha
    _ =
      A.add g
        ((s.attach.toList.map Subtype.val).foldl
          (fun acc a => A.add g acc (left a)) (A.zero g))
        ((t.attach.toList.map Subtype.val).foldl
          (fun acc a => A.add g acc (right a)) (A.zero g)) := by
          congr 1
          · exact foldl_add_perm g left
              (finset_union_attach_values_filter_left_perm s t)
              (A.zero g)
          · exact foldl_add_perm g right
              (finset_union_attach_values_filter_right_perm s t)
              (A.zero g)

/-- Left convolution distributivity at each output grade. The finite
    pair support is the union of the two component pair supports, and the
    raw homogeneous summand splits pointwise. The finite-union fold theorem
    then separates the two contributions, including on overlapping pairs. -/
theorem convolutionComponent_add_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A (add A x y) z g =
      A.add g (convolutionComponent A x z g)
        (convolutionComponent A y z g) := by
  rw [convolutionComponent_eq_raw_pair_fold,
    productPairs_add_left]
  rw [convolutionComponent_eq_raw_pair_fold,
    convolutionComponent_eq_raw_pair_fold]
  apply foldl_add_finite_union
  · intro p hp
    by_cases hgrade : G.multiply p.1 p.2 = g
    · have hout :
          p.1 ∉ x.support ∨ p.2 ∉ z.support := by
        by_contra hn
        push_neg at hn
        apply hp
        simp [productPairs, hgrade, hn.1, hn.2]
      rcases hout with ha | hb
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_left_outside A x z ha]
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_right_outside A x z hb]
    · simp [productSummandOnPair, hgrade]
  · intro p hp
    by_cases hgrade : G.multiply p.1 p.2 = g
    · have hout :
          p.1 ∉ y.support ∨ p.2 ∉ z.support := by
        by_contra hn
        push_neg at hn
        apply hp
        simp [productPairs, hgrade, hn.1, hn.2]
      rcases hout with ha | hb
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_left_outside A y z ha]
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_right_outside A y z hb]
    · simp [productSummandOnPair, hgrade]

/-- Right convolution distributivity at each output grade. The proof is
    symmetric to left distributivity, using the right-input pair-set union
    and the pointwise right homogeneous distributivity law. -/
theorem convolutionComponent_add_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x (add A y z) g =
      A.add g (convolutionComponent A x y g)
        (convolutionComponent A x z g) := by
  rw [convolutionComponent_eq_raw_pair_fold,
    productPairs_add_right]
  rw [convolutionComponent_eq_raw_pair_fold,
    convolutionComponent_eq_raw_pair_fold]
  apply foldl_add_finite_union
  · intro p hp
    by_cases hgrade : G.multiply p.1 p.2 = g
    · have hout :
          p.1 ∉ x.support ∨ p.2 ∉ y.support := by
        by_contra hn
        push_neg at hn
        apply hp
        simp [productPairs, hgrade, hn.1, hn.2]
      rcases hout with ha | hb
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_left_outside A x y ha]
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_right_outside A x y hb]
    · simp [productSummandOnPair, hgrade]
  · intro p hp
    by_cases hgrade : G.multiply p.1 p.2 = g
    · have hout :
          p.1 ∉ x.support ∨ p.2 ∉ z.support := by
        by_contra hn
        push_neg at hn
        apply hp
        simp [productPairs, hgrade, hn.1, hn.2]
      rcases hout with ha | hb
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_left_outside A x z ha]
      · simp [productSummandOnPair, hgrade,
          productTerm_zero_of_right_outside A x z hb]
    · simp [productSummandOnPair, hgrade]

/-- The actual convolution component can be reduced to precisely those
    attached grade pairs whose homogeneous product is nonzero. The omitted
    attached terms vanish after transport into the requested output fiber. -/
theorem convolutionComponent_eq_nonzero_filtered_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x y g =
      (((productPairs x y g).attach.toList).filter
        (fun p => productTerm A x y p.val.1 p.val.2 ≠
          A.zero (G.multiply p.val.1 p.val.2))).foldl
        (fun acc p => A.add g acc (productSummand x y g p))
        (A.zero g) := by
  apply convolutionComponent_eq_filtered_fold (A := A) x y g
    (keep := fun p =>
      productTerm A x y p.val.1 p.val.2 ≠
        A.zero (G.multiply p.val.1 p.val.2))
  intro p hnot
  have hterm :
      productTerm A x y p.val.1 p.val.2 =
        A.zero (G.multiply p.val.1 p.val.2) := by
    by_contra hnz
    exact hnot hnz
  simp [productSummand, hterm]


/-- A homogeneous product expressed directly in the raw grade-pair
    coordinates. The conditional grade check makes this definition
    independent of any attached-finset membership proof. -/
def productSummandOnPair
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : G.Grade × G.Grade) : A.Carrier g :=
  if h : G.multiply p.1 p.2 = g then
    cast (congrArg A.Carrier h)
      (productTerm A x y p.1 p.2)
  else
    A.zero g


/-- The proof-independent raw-pair summand also distributes when the
    left input is a componentwise sum. The conditional grade transport is
    shared by all three terms, so the homogeneous distributivity law lifts
    directly into the output fiber. -/
theorem productSummandOnPair_add_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : G.Grade × G.Grade) :
    productSummandOnPair A (add A x y) z g p =
      A.add g
        (productSummandOnPair A x z g p)
        (productSummandOnPair A y z g p) := by
  by_cases h : G.multiply p.1 p.2 = g
  · simp only [productSummandOnPair, dif_pos h]
    rw [productTerm_add_left]
    simp
  · simp [productSummandOnPair, h]


/-- The raw-pair summand distributes when the right input is a
    componentwise sum, with the same conditional grade transport shared
    by all terms. -/
theorem productSummandOnPair_add_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : G.Grade × G.Grade) :
    productSummandOnPair A x (add A y z) g p =
      A.add g
        (productSummandOnPair A x y g p)
        (productSummandOnPair A x z g p) := by
  by_cases h : G.multiply p.1 p.2 = g
  · simp only [productSummandOnPair, dif_pos h]
    rw [productTerm_add_right]
    simp
  · simp [productSummandOnPair, h]

/-- On an attached convolution pair, the raw-pair summand agrees with the
    dependent summand. The latter's membership proof supplies the grade
    equality used by the former. -/
theorem productSummand_eq_productSummandOnPair
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : {p : G.Grade × G.Grade // p ∈ productPairs x y g}) :
    productSummand x y g p =
      productSummandOnPair A x y g p.val := by
  have hgrade : G.multiply p.val.1 p.val.2 = g :=
    (Finset.mem_filter.mp p.property).2
  simp [productSummand, productSummandOnPair, hgrade]

/-- Mapping a finite fold's indices to raw grade pairs commutes with the
    fold when its summand depends only on those raw pairs. -/
theorem foldl_add_map_indices
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α β : Type}
    (indices : List α) (value : α → β)
    (summand : β → A.Carrier g) (acc : A.Carrier g) :
    indices.foldl
      (fun current a => A.add g current (summand (value a))) acc =
    (indices.map value).foldl
      (fun current b => A.add g current (summand b)) acc := by
  induction indices generalizing acc with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons, List.map_cons]
      exact ih (A.add g acc (summand (value a)))

/-- The nonzero-filtered convolution component can be evaluated as a fold
    over raw grade pairs, with no dependent membership proofs in its index
    type. This prepares the two representatives' folds for direct alignment. -/
theorem convolutionComponent_eq_nonzero_raw_pair_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x y g =
      ((((productPairs x y g).filter
        (fun p => productTerm A x y p.1 p.2 ≠
          A.zero (G.multiply p.1 p.2))).attach.toList.map Subtype.val).foldl
        (fun acc p => A.add g acc (productSummandOnPair A x y g p))
        (A.zero g)) := by
  rw [convolutionComponent_eq_nonzero_filtered_fold]
  rw [foldl_add_map_indices]
  apply congrArg
  apply List.foldl_congr
  intro p hp
  exact productSummand_eq_productSummandOnPair A x y g p


 /-- The convolution component also has a raw-pair fold over its full
     finite pair set. Unlike the nonzero-filtered version, this form retains
     zero contributions, making it suitable for finite-union aggregation:
     a pair outside either input's support contributes zero. -/
theorem convolutionComponent_eq_raw_pair_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x y g =
      ((productPairs x y g).attach.toList.map Subtype.val).foldl
        (fun acc p => A.add g acc (productSummandOnPair A x y g p))
        (A.zero g) := by
  unfold convolutionComponent
  rw [foldl_add_map_indices]
  apply congrArg
  apply List.foldl_congr
  intro p hp
  exact productSummand_eq_productSummandOnPair A x y g p


/-- Equivalent inputs have the same proof-independent enumeration of
    nonzero convolution grade pairs. Mapping attached elements to their
    underlying pairs removes the membership-proof component, leaving a
    canonical finite list that can be used to align the actual folds. -/
theorem productPairs_nonzero_attach_values_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade) :
    ((productPairs x y g).filter
        (fun p => productTerm A x y p.1 p.2 ≠
          A.zero (G.multiply p.1 p.2))).attach.toList.map Subtype.val =
    ((productPairs x' y' g).filter
        (fun p => productTerm A x' y' p.1 p.2 ≠
          A.zero (G.multiply p.1 p.2))).attach.toList.map Subtype.val := by
  exact congrArg
    (fun s : Finset (G.Grade × G.Grade) =>
      s.attach.toList.map Subtype.val)
    (productPairs_nonzero_filter_eq (A := A) hx hy g)


/-- For every pair in the common nonzero-contribution finset, the two
    dependent attached summands agree after their membership proofs are
    supplied by the respective pair sets. This is the pointwise bridge
    from the shared raw-pair enumeration back into the output-grade fiber. -/
theorem productSummand_eq_on_common_nonzero_pair
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade) (p : G.Grade × G.Grade)
    (hp : p ∈ (productPairs x y g).filter
      (fun q => productTerm A x y q.1 q.2 ≠
        A.zero (G.multiply q.1 q.2))) :
    productSummand x y g
        ⟨p, (Finset.mem_filter.mp hp).1⟩ =
      productSummand x' y' g
        ⟨p, (Finset.mem_filter.mp
          ((productPairs_nonzero_filter_eq (A := A) hx hy g).mp hp)).1⟩ := by
  exact productSummand_respects_equivalent
    (A := A) hx hy g
    ⟨p, (Finset.mem_filter.mp hp).1⟩
    ⟨p, (Finset.mem_filter.mp
      ((productPairs_nonzero_filter_eq (A := A) hx hy g).mp hp)).1⟩
    rfl


/-- The raw-pair summand depends only on the represented homogeneous
    components. Its conditional grade transport is identical for equivalent
    inputs, and the transported product terms agree by extensionality. -/
theorem productSummandOnPair_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade) (p : G.Grade × G.Grade) :
    productSummandOnPair A x y g p =
      productSummandOnPair A x' y' g p := by
  simp [productSummandOnPair,
    productTerm_respects_equivalent (A := A) hx hy p.1 p.2]

/-- Convolution components are independent of the chosen finite-support
    representatives. Both folds reduce to the same raw nonzero grade-pair
    list, and their summands agree pointwise on that list. -/
theorem convolutionComponent_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y')
    (g : G.Grade) :
    convolutionComponent A x y g =
      convolutionComponent A x' y' g := by
  have hlist := productPairs_nonzero_attach_values_eq
    (A := A) hx hy g
  calc
    convolutionComponent A x y g =
        (((productPairs x y g).filter
          (fun p => productTerm A x y p.1 p.2 ≠
            A.zero (G.multiply p.1 p.2))).attach.toList.map
          Subtype.val).foldl
          (fun acc p => A.add g acc
            (productSummandOnPair A x y g p)) (A.zero g) :=
      convolutionComponent_eq_nonzero_raw_pair_fold A x y g
    _ =
        (((productPairs x' y' g).filter
          (fun p => productTerm A x' y' p.1 p.2 ≠
            A.zero (G.multiply p.1 p.2))).attach.toList.map
          Subtype.val).foldl
          (fun acc p => A.add g acc
            (productSummandOnPair A x' y' g p)) (A.zero g) := by
      rw [hlist]
      apply List.foldl_congr
      intro p hp
      exact productSummandOnPair_respects_equivalent
        (A := A) hx hy g p
    _ = convolutionComponent A x' y' g :=
      (convolutionComponent_eq_nonzero_raw_pair_fold A x' y' g).symm

/-- Convolution is well defined on componentwise-equivalent finite-support
    representatives. This is the representative-independence theorem
    required to lift multiplication to the semantic quotient. -/
theorem convolution_respects_equivalent
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {x x' y y' : RelaticaGradedDirectSum A}
    (hx : Equivalent x x') (hy : Equivalent y y') :
    Equivalent (convolution A x y) (convolution A x' y') := by
  intro g
  exact convolutionComponent_respects_equivalent
    (A := A) hx hy g


/-- Multiplication on the semantic graded direct-sum quotient. The
    representative-level convolution is lifted through the quotient because
    convolution_respects_equivalent proves compatibility in both inputs. -/
def quotientMul
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    QuotientCarrier A → QuotientCarrier A → QuotientCarrier A :=
  Quotient.lift₂
    (fun x y => Quotient.mk (setoid A) (convolution A x y))
    (by
      intro x x' y y' hx hy
      exact Quotient.sound (convolution_respects_equivalent
        (A := A) hx hy))

/-- Quotient multiplication agrees with finite convolution on
    representatives. -/
@[simp] theorem quotientMul_mk
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y : RelaticaGradedDirectSum A) :
    quotientMul A (Quotient.mk (setoid A) x)
      (Quotient.mk (setoid A) y) =
      Quotient.mk (setoid A) (convolution A x y) := rfl


/-- The semantic quotient's distinguished identity is the equivalence
    class of the finite-support singleton identity representative. -/
def quotientUnitalOne
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G) :
    QuotientCarrier A.toRelaticaGradedAlgebraicFamily :=
  Quotient.mk (setoid A.toRelaticaGradedAlgebraicFamily)
    (unitalOne A)

/-- Left multiplication by the quotient identity fixes every semantic
    quotient element. The proof reduces an arbitrary class to a
    representative and applies the direct-sum equivalence theorem. -/
theorem quotientMul_unitalOne_left
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : QuotientCarrier A.toRelaticaGradedAlgebraicFamily) :
    quotientMul A.toRelaticaGradedAlgebraicFamily
      (quotientUnitalOne A) x = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rw [quotientMul_mk]
  exact Quotient.sound (convolution_unitalOne_left_equivalent A a)

/-- Right multiplication by the quotient identity fixes every semantic
    quotient element. -/
theorem quotientMul_unitalOne_right
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G)
    (x : QuotientCarrier A.toRelaticaGradedAlgebraicFamily) :
    quotientMul A.toRelaticaGradedAlgebraicFamily
      x (quotientUnitalOne A) = x := by
  refine Quotient.inductionOn x ?_
  intro a
  rw [quotientMul_mk]
  exact Quotient.sound (convolution_unitalOne_right_equivalent A a)



/-- The finite grade triples contributing to output grade g.  The
    enumeration uses the left-associated grading expression; associativity
    lets the same finite set describe the right-associated convolution. -/
def convolutionTriples
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    Finset (G.Grade × G.Grade × G.Grade) :=
  (x.support ×ˢ (y.support ×ˢ z.support)).filter
    (fun p => G.multiply (G.multiply p.1 p.2.1) p.2.2 = g)


/-- Membership in the common triple enumeration records precisely three
    supported input grades whose left-associated product has output grade g. -/
theorem mem_convolutionTriples_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A)
    (g a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriples x y z g ↔
      a ∈ x.support ∧ b ∈ y.support ∧ c ∈ z.support ∧
        G.multiply (G.multiply a b) c = g := by
  simp [convolutionTriples]


/-- The common finite triple enumeration is unchanged when its output-grade
    constraint is written using the right-associated grading product. -/
theorem convolutionTriples_eq_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionTriples x y z g =
      (x.support ×ˢ (y.support ×ˢ z.support)).filter
        (fun p => G.multiply p.1 (G.multiply p.2.1 p.2.2) = g) := by
  apply Finset.ext
  intro p
  simp [convolutionTriples, G.multiply_assoc]


/-- The outer grade pairs in the left-parenthesized convolution are
    exactly the images of common grade triples under (a,b,c) ↦ (a⋆b,c). -/
theorem convolutionTriples_leftPairs
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolutionTriples x y z g).image
        (fun p => (G.multiply p.1 p.2.1, p.2.2)) =
      productPairs (convolution A x y) z g := by
  apply Finset.ext
  intro q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hmem := (mem_convolutionTriples_iff x y z g p.1 p.2.1 p.2.2).mp hp
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨(mem_productSupport_iff x y (G.multiply p.1 p.2.1)).mpr
          ⟨p.1, hmem.1, p.2.1, hmem.2.1, rfl⟩, hmem.2.2.1⟩
    · exact hmem.2.2.2
  · intro hq
    have hq' := Finset.mem_filter.mp hq
    have hprod := Finset.mem_product.mp hq'.1
    rcases (mem_productSupport_iff x y q.1).mp hprod.1 with
      ⟨a, ha, b, hb, hab⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨(a, b, q.2), ?_, ?_⟩
    · exact (mem_convolutionTriples_iff x y z g a b q.2).mpr
        ⟨ha, hb, hprod.2, ?_⟩
      · simpa [hab]
    · simp [hab]


/-- The outer grade pairs in the right-parenthesized convolution are
    exactly the images of common grade triples under (a,b,c) ↦ (a,b⋆c). -/
theorem convolutionTriples_rightPairs
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolutionTriples x y z g).image
        (fun p => (p.1, G.multiply p.2.1 p.2.2)) =
      productPairs x (convolution A y z) g := by
  rw [convolutionTriples_eq_right]
  apply Finset.ext
  intro q
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hmem : p.1 ∈ x.support ∧ p.2.1 ∈ y.support ∧
        p.2.2 ∈ z.support ∧
        G.multiply p.1 (G.multiply p.2.1 p.2.2) = g := by
      simpa using (mem_convolutionTriples_iff x y z g p.1 p.2.1 p.2.2).mp hp
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨hmem.1, (mem_productSupport_iff y z
          (G.multiply p.2.1 p.2.2)).mpr
            ⟨p.2.1, hmem.2.1, p.2.2, hmem.2.2.1, rfl⟩⟩
    · exact hmem.2.2.2
  · intro hq
    have hq' := Finset.mem_filter.mp hq
    have hprod := Finset.mem_product.mp hq'.1
    rcases (mem_productSupport_iff y z q.2).mp hprod.2 with
      ⟨b, hb, c, hc, hbc⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨(q.1, b, c), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_product.mpr ⟨hprod.1, Finset.mem_product.mpr ⟨hb, hc⟩⟩
      · simpa [hbc] using hq'.2
    · simp [hbc]


/-- The left fiber of the common triple enumeration at intermediate
    grade m.  Every triple in this fiber has its first two grades
    composing to m, so fibers retain distinct (a,b,c) contributions even
    when several triples share the same outer pair (m,c). -/
def convolutionTriplesLeftFiber
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g m : G.Grade) :
    Finset (G.Grade × G.Grade × G.Grade) :=
  (convolutionTriples x y z g).filter
    (fun p => G.multiply p.1 p.2.1 = m)

/-- Membership in a left fiber records the common triple conditions and
    the chosen intermediate grade exactly. -/
theorem mem_convolutionTriplesLeftFiber_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A)
    (g m a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesLeftFiber x y z g m ↔
      a ∈ x.support ∧ b ∈ y.support ∧ c ∈ z.support ∧
        G.multiply (G.multiply a b) c = g ∧
        G.multiply a b = m := by
  simp [convolutionTriplesLeftFiber, mem_convolutionTriples_iff]

/-- Left fibers are pairwise disjoint: a triple determines exactly one
    intermediate grade through the grading multiplication. -/
theorem convolutionTriplesLeftFiber_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g m n : G.Grade)
    (hmn : m ≠ n) :
    Disjoint (convolutionTriplesLeftFiber x y z g m)
      (convolutionTriplesLeftFiber x y z g n) := by
  rw [Finset.disjoint_left]
  intro p hp hn
  have hleft := (Finset.mem_filter.mp hp).2
  have hright := (Finset.mem_filter.mp hn).2
  exact hmn (hleft.symm.trans hright)

/-- The common triple enumeration is exactly the union of its left fibers
    over the finite support of the first convolution.  This is a genuine
    partition, not merely an image equality, and therefore preserves
    multiplicity of distinct grade triples. -/
theorem convolutionTriples_eq_biUnion_leftFibers
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (productSupport x y).biUnion
      (fun m => convolutionTriplesLeftFiber x y z g m) =
        convolutionTriples x y z g := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨m, hm, hfiber⟩
    exact (Finset.mem_filter.mp hfiber).1
  · intro hp
    have htriple :=
      (mem_convolutionTriples_iff x y z g p.1 p.2.1 p.2.2).mp hp
    have hm : G.multiply p.1 p.2.1 ∈ productSupport x y :=
      (mem_productSupport_iff x y (G.multiply p.1 p.2.1)).mpr
        ⟨p.1, htriple.1, p.2.1, htriple.2.1, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨G.multiply p.1 p.2.1, hm, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp, rfl⟩


/-- The right fiber of the common triple enumeration at intermediate
    grade n. Every triple in this fiber has its final two grades composing
    to n, retaining distinct (a,b,c) contributions even when multiple
    triples share the same outer pair (a,n). -/
def convolutionTriplesRightFiber
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g n : G.Grade) :
    Finset (G.Grade × G.Grade × G.Grade) :=
  (convolutionTriples x y z g).filter
    (fun p => G.multiply p.2.1 p.2.2 = n)

/-- Membership in a right fiber records the common triple conditions and
    the chosen intermediate grade exactly. -/
theorem mem_convolutionTriplesRightFiber_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A)
    (g n a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesRightFiber x y z g n ↔
      a ∈ x.support ∧ b ∈ y.support ∧ c ∈ z.support ∧
        G.multiply a (G.multiply b c) = g ∧
        G.multiply b c = n := by
  rw [convolutionTriplesRightFiber, Finset.mem_filter]
  constructor
  · intro h
    have htriple :=
      (mem_convolutionTriples_iff x y z g a b c).mp h.1
    exact ⟨htriple.1, htriple.2.1, htriple.2.2.1,
      (G.multiply_assoc a b c).symm ▸ htriple.2.2.2, h.2⟩
  · rintro ⟨ha, hb, hc, hgrade, hbc⟩
    refine ⟨?_, hbc⟩
    exact (mem_convolutionTriples_iff x y z g a b c).mpr
      ⟨ha, hb, hc, (G.multiply_assoc a b c) ▸ hgrade⟩

/-- Right fibers are pairwise disjoint: a triple determines exactly one
    intermediate grade through the grading multiplication. -/
theorem convolutionTriplesRightFiber_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g m n : G.Grade)
    (hmn : m ≠ n) :
    Disjoint (convolutionTriplesRightFiber x y z g m)
      (convolutionTriplesRightFiber x y z g n) := by
  rw [Finset.disjoint_left]
  intro p hp hn
  have hleft := (Finset.mem_filter.mp hp).2
  have hright := (Finset.mem_filter.mp hn).2
  exact hmn (hleft.symm.trans hright)

/-- The common triple enumeration is exactly the union of its right fibers
    over the finite support of the second convolution. This partition
    preserves distinct grade triples rather than identifying their images. -/
theorem convolutionTriples_eq_biUnion_rightFibers
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (productSupport y z).biUnion
      (fun n => convolutionTriplesRightFiber x y z g n) =
        convolutionTriples x y z g := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hfiber⟩
    exact (Finset.mem_filter.mp hfiber).1
  · intro hp
    have htriple :=
      (mem_convolutionTriples_iff x y z g p.1 p.2.1 p.2.2).mp hp
    have hn : G.multiply p.2.1 p.2.2 ∈ productSupport y z :=
      (mem_productSupport_iff y z (G.multiply p.2.1 p.2.2)).mpr
        ⟨p.2.1, htriple.2.1, p.2.2, htriple.2.2.1, rfl⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨G.multiply p.2.1 p.2.2, hn, ?_⟩
    exact Finset.mem_filter.mpr ⟨hp, rfl⟩


/-- Left multiplication distributes over a finite additive fold.
    The initial accumulator is preserved through multiplication, and each
    list contribution is multiplied in the corresponding output fiber. -/
theorem mul_left_distributes_over_foldl
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g h : G.Grade) (a : A.Carrier g)
    {α : Type} (terms : List α) (f : α → A.Carrier h)
    (seed : A.Carrier h) :
    A.mul g h a
        (terms.foldl (fun acc item => A.add h acc (f item)) seed) =
      terms.foldl
        (fun acc item =>
          A.add (G.multiply g h) acc (A.mul g h a (f item)))
        (A.mul g h a seed) := by
  induction terms generalizing seed with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [A.right_distrib]
      
      
/-- Right multiplication distributes over a finite additive fold.
    The initial accumulator is preserved through multiplication, and each
    list contribution is multiplied in the corresponding output fiber. -/
theorem mul_right_distributes_over_foldl
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g h : G.Grade) (b : A.Carrier h)
    {α : Type} (terms : List α) (f : α → A.Carrier g)
    (seed : A.Carrier g) :
    A.mul g h
        (terms.foldl (fun acc item => A.add g acc (f item)) seed) b =
      terms.foldl
        (fun acc item =>
          A.add (G.multiply g h) acc (A.mul g h (f item) b))
        (A.mul g h seed b) := by
  induction terms generalizing seed with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [A.left_distrib]


/-- Fixing both the left intermediate grade m and the outer
    right grade c isolates exactly the inner pairs (a,b) with a*b=m.
    The output-grade condition is retained in the definition so this
    slice is a fiber of the common triple enumeration. -/
def convolutionTriplesLeftSlice
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g m c : G.Grade) :
    Finset (G.Grade × G.Grade × G.Grade) :=
  (convolutionTriplesLeftFiber x y z g m).filter
    (fun p => p.2.2 = c)

/-- A left slice is precisely an inner convolution pair together with
    the fixed outer grade c, subject to the outer output-grade equation. -/
theorem mem_convolutionTriplesLeftSlice_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A)
    (g m c a b : G.Grade) :
    (a, b, c) ∈ convolutionTriplesLeftSlice x y z g m c ↔
      (a, b) ∈ productPairs x y m ∧
        c ∈ z.support ∧ G.multiply m c = g := by
  simp [convolutionTriplesLeftSlice, convolutionTriplesLeftFiber,
    mem_convolutionTriples_iff, productPairs]
  
/-- For a fixed outer grade pair (m,c), the left triple slice is the
    image of the inner pair set under (a,b) ↦ (a,b,c). This identifies
    the exact finite index set used by the inner convolution fold. -/
theorem convolutionTriplesLeftSlice_eq_image
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g m c : G.Grade)
    (hc : c ∈ z.support) (hmc : G.multiply m c = g) :
    convolutionTriplesLeftSlice x y z g m c =
      (productPairs x y m).image (fun p => (p.1, p.2, c)) := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have h := (mem_convolutionTriplesLeftSlice_iff
      x y z g m c p.1 p.2.1).mp hp
    rcases p with ⟨a, b, c'⟩
    simp only at h
    subst c'
    apply Finset.mem_image.mpr
    exact ⟨(a, b), h.1, rfl⟩
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact (mem_convolutionTriplesLeftSlice_iff
      x y z g m c q.1 q.2).mpr ⟨hq, hc, hmc⟩


/-- The right slice fixes the left outer grade a and the right
    intermediate grade n, leaving exactly the inner pairs (b,c). -/
def convolutionTriplesRightSlice
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g a n : G.Grade) :
    Finset (G.Grade × G.Grade × G.Grade) :=
  (convolutionTriplesRightFiber x y z g n).filter
    (fun p => p.1 = a)

/-- A right slice is precisely an inner convolution pair together with
    the fixed outer grade a, subject to the outer output-grade equation. -/
theorem mem_convolutionTriplesRightSlice_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A)
    (g a n b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesRightSlice x y z g a n ↔
      (b, c) ∈ productPairs y z n ∧
        a ∈ x.support ∧ G.multiply a n = g := by
  simp [convolutionTriplesRightSlice, convolutionTriplesRightFiber,
    convolutionTriples_eq_right, productPairs]
  
/-- For a fixed outer grade pair (a,n), the right triple slice is the
    image of the inner pair set under (b,c) ↦ (a,b,c). -/
theorem convolutionTriplesRightSlice_eq_image
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g a n : G.Grade)
    (ha : a ∈ x.support) (han : G.multiply a n = g) :
    convolutionTriplesRightSlice x y z g a n =
      (productPairs y z n).image (fun p => (a, p.1, p.2)) := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    have h := (mem_convolutionTriplesRightSlice_iff
      x y z g a n p.2.1 p.2.2).mp hp
    rcases p with ⟨a', b, c⟩
    simp only at h
    subst a'
    apply Finset.mem_image.mpr
    exact ⟨(b, c), h.1, rfl⟩
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact (mem_convolutionTriplesRightSlice_iff
      x y z g a n q.1 q.2).mpr ⟨hq, ha, han⟩


/-- Ordered enumeration of a left triple slice.  Its order is inherited
    directly from the inner pair set used by the left convolution component;
    no ordering is inferred from a Finset image. -/
def convolutionTriplesLeftSliceList
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (m c : G.Grade) :
    List (G.Grade × G.Grade × G.Grade) :=
  ((productPairs x y m).attach.toList).map
    (fun p => (p.1.1, p.1.2, c))

/-- Membership in the ordered left slice list is exactly membership in
    the inner pair enumeration, with the fixed outer grade appended. -/
theorem mem_convolutionTriplesLeftSliceList_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y : RelaticaGradedDirectSum A) (m c a b : G.Grade) :
    (a, b, c) ∈ convolutionTriplesLeftSliceList x y m c ↔
      (a, b) ∈ productPairs x y m := by
  simp [convolutionTriplesLeftSliceList, List.mem_map]

/-- Ordered enumeration of a right triple slice.  Its order is inherited
    directly from the inner pair set used by the right convolution component. -/
def convolutionTriplesRightSliceList
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    List (G.Grade × G.Grade × G.Grade) :=
  ((productPairs y z n).attach.toList).map
    (fun p => (a, p.1.1, p.1.2))

/-- Membership in the ordered right slice list is exactly membership in
    the inner pair enumeration, with the fixed outer grade prefixed. -/
theorem mem_convolutionTriplesRightSliceList_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedDirectSum A}
    (y z : RelaticaGradedDirectSum A) (a n b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesRightSliceList y z a n ↔
      (b, c) ∈ productPairs y z n := by
  simp [convolutionTriplesRightSliceList, List.mem_map]

/-- The left slice constructor is injective on inner grade pairs.
    Fixing the final grade cannot identify two distinct pairs. -/
theorem convolutionTriplesLeftSliceList_pair_injective
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (m c : G.Grade) :
    Function.Injective
      (fun p : G.Grade × G.Grade => (p.1, p.2, c)) := by
  intro p q h
  cases p with
  | mk a b =>
    cases q with
    | mk a' b' =>
      simp_all

/-- The right slice constructor is injective on inner grade pairs.
    Fixing the first grade cannot identify two distinct pairs. -/
theorem convolutionTriplesRightSliceList_pair_injective
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    Function.Injective
      (fun p : G.Grade × G.Grade => (a, p.1, p.2)) := by
  intro p q h
  cases p with
  | mk b c =>
    cases q with
    | mk b' c' =>
      simp_all

/-- The ordered left slice list has no repeated triples because its
    pair-to-triple map is injective and its source is a Finset enumeration. -/
theorem convolutionTriplesLeftSliceList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y : RelaticaGradedDirectSum A) (m c : G.Grade) :
    (convolutionTriplesLeftSliceList x y m c).Nodup := by
  unfold convolutionTriplesLeftSliceList
  apply List.Nodup.map
  · exact convolutionTriplesLeftSliceList_pair_injective x y m c
  · exact (productPairs x y m).nodup_toList

/-- The ordered right slice list has no repeated triples because its
    pair-to-triple map is injective and its source is a Finset enumeration. -/
theorem convolutionTriplesRightSliceList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    (convolutionTriplesRightSliceList y z a n).Nodup := by
  unfold convolutionTriplesRightSliceList
  apply List.Nodup.map
  · exact convolutionTriplesRightSliceList_pair_injective y z a n
  · exact (productPairs y z n).nodup_toList

/-- Multiplying a left convolution component by one homogeneous
    right input is exactly the fold of the corresponding homogeneous
    triple contributions. This connects the left inner convolution to
    actual algebraic summands, before the output-grade transport is applied. -/
theorem productTerm_convolution_left_eq_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (m c : G.Grade) :
    productTerm A (convolution A x y) z m c =
      ((productPairs x y m).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply m c) acc
            (A.mul m c (productSummand x y m p) (z.project c)))
        (A.mul m c (A.zero m) (z.project c)) := by
  change A.mul m c (convolutionComponent A x y m) (z.project c) = _
  unfold convolutionComponent
  exact mul_right_distributes_over_foldl
    (A := A) m c (z.project c)
    (productPairs x y m).attach.toList
    (productSummand x y m) (A.zero m)

/-- Multiplying one homogeneous left input by a right convolution
    component is exactly the fold of the corresponding homogeneous
    triple contributions. This is the symmetric bridge for the
    right-parenthesized convolution. -/
theorem productTerm_convolution_right_eq_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    productTerm A x (convolution A y z) a n =
      ((productPairs y z n).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply a n) acc
            (A.mul a n (x.project a) (productSummand y z n p)))
        (A.mul a n (x.project a) (A.zero n)) := by
  change A.mul a n (x.project a) (convolutionComponent A y z n) = _
  unfold convolutionComponent
  exact mul_left_distributes_over_foldl
    (A := A) a n (x.project a)
    (productPairs y z n).attach.toList
    (productSummand y z n) (A.zero n)


/-- The left-parenthesized product fold has the canonical zero accumulator:
    multiplying the inner convolution's zero component contributes zero
    in the outer output grade. -/
theorem productTerm_convolution_left_eq_fold_zero_seed
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (m c : G.Grade) :
    productTerm A (convolution A x y) z m c =
      ((productPairs x y m).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply m c) acc
            (A.mul m c (productSummand x y m p) (z.project c)))
        (A.zero (G.multiply m c)) := by
  simpa only [mul_zero_left] using
    (productTerm_convolution_left_eq_fold
      (A := A) x y z m c)

/-- The right-parenthesized product fold has the canonical zero accumulator:
    multiplying the inner convolution's zero component contributes zero
    in the outer output grade. -/
theorem productTerm_convolution_right_eq_fold_zero_seed
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    productTerm A x (convolution A y z) a n =
      ((productPairs y z n).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply a n) acc
            (A.mul a n (x.project a) (productSummand y z n p)))
        (A.zero (G.multiply a n)) := by
  simpa only [mul_zero_right] using
    (productTerm_convolution_right_eq_fold
      (A := A) x y z a n)


 /-- Reindex the left inner convolution fold by its ordered triple slice.
    This removes attached membership proofs from the summand index while
    retaining the fixed outer grade as the third coordinate. -/
theorem productTerm_convolution_left_eq_slice_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (m c : G.Grade) :
    productTerm A (convolution A x y) z m c =
      (convolutionTriplesLeftSliceList x y m c).foldl
        (fun acc t =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummandOnPair A x y m (t.1, t.2.1))
              (z.project c)))
        (A.zero (G.multiply m c)) := by
  rw [productTerm_convolution_left_eq_fold_zero_seed]
  calc
    ((productPairs x y m).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummand x y m p)
              (z.project c)))
        (A.zero (G.multiply m c)) =
      ((productPairs x y m).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummandOnPair A x y m p.1)
              (z.project c)))
        (A.zero (G.multiply m c)) := by
          apply List.foldl_congr
          intro p hp
          rw [productSummand_eq_productSummandOnPair]
    _ = (((productPairs x y m).attach.toList).map
          (fun p => (p.1.1, p.1.2, c))).foldl
        (fun acc t =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummandOnPair A x y m (t.1, t.2.1))
              (z.project c)))
        (A.zero (G.multiply m c)) := by
          exact foldl_add_map_indices (A := A) (G.multiply m c)
            (productPairs x y m).attach.toList
            (fun p => (p.1.1, p.1.2, c))
            (fun t =>
              A.mul m c
                (productSummandOnPair A x y m (t.1, t.2.1))
                (z.project c))
            (A.zero (G.multiply m c))
    _ = (convolutionTriplesLeftSliceList x y m c).foldl
        (fun acc t =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummandOnPair A x y m (t.1, t.2.1))
              (z.project c)))
        (A.zero (G.multiply m c)) := by
          rfl

/-- Reindex the right inner convolution fold by its ordered triple slice.
    This removes attached membership proofs from the summand index while
    retaining the fixed outer grade as the first coordinate. -/
theorem productTerm_convolution_right_eq_slice_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (a n : G.Grade) :
    productTerm A x (convolution A y z) a n =
      (convolutionTriplesRightSliceList y z a n).foldl
        (fun acc t =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummandOnPair A y z n (t.2.1, t.2.2))))
        (A.zero (G.multiply a n)) := by
  rw [productTerm_convolution_right_eq_fold_zero_seed]
  calc
    ((productPairs y z n).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummand y z n p)))
        (A.zero (G.multiply a n)) =
      ((productPairs y z n).attach.toList).foldl
        (fun acc p =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummandOnPair A y z n p.1)))
        (A.zero (G.multiply a n)) := by
          apply List.foldl_congr
          intro p hp
          rw [productSummand_eq_productSummandOnPair]
    _ = (((productPairs y z n).attach.toList).map
          (fun p => (a, p.1.1, p.1.2))).foldl
        (fun acc t =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummandOnPair A y z n (t.2.1, t.2.2))))
        (A.zero (G.multiply a n)) := by
          exact foldl_add_map_indices (A := A) (G.multiply a n)
            (productPairs y z n).attach.toList
            (fun p => (a, p.1.1, p.1.2))
            (fun t =>
              A.mul a n
                (x.project a)
                (productSummandOnPair A y z n (t.2.1, t.2.2)))
            (A.zero (G.multiply a n))
    _ = (convolutionTriplesRightSliceList y z a n).foldl
        (fun acc t =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummandOnPair A y z n (t.2.1, t.2.2))))
        (A.zero (G.multiply a n)) := by
          rfl

/-- Each left outer convolution summand is the transported value of
    its corresponding ordered triple-slice fold. The outer pair's
    membership proof supplies exactly the grade equality for the cast. -/
theorem convolutionLeftOuterSummand_eq_transported_slice_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : {p : G.Grade × G.Grade //
      p ∈ productPairs (convolution A x y) z g}) :
    productSummand (convolution A x y) z g p =
      cast (congrArg A.Carrier
        ((Finset.mem_filter.mp p.property).2))
        ((convolutionTriplesLeftSliceList x y p.val.1 p.val.2).foldl
          (fun acc t =>
            A.add (G.multiply p.val.1 p.val.2) acc
              (A.mul p.val.1 p.val.2
                (productSummandOnPair A x y p.val.1
                  (t.1, t.2.1))
                (z.project p.val.2)))
          (A.zero (G.multiply p.val.1 p.val.2))) := by
  unfold productSummand
  rw [productTerm_convolution_left_eq_slice_fold]

/-- Each right outer convolution summand is the transported value of
    its corresponding ordered triple-slice fold. The outer pair's
    membership proof supplies exactly the grade equality for the cast. -/
theorem convolutionRightOuterSummand_eq_transported_slice_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : {p : G.Grade × G.Grade //
      p ∈ productPairs x (convolution A y z) g}) :
    productSummand x (convolution A y z) g p =
      cast (congrArg A.Carrier
        ((Finset.mem_filter.mp p.property).2))
        ((convolutionTriplesRightSliceList y z p.val.1 p.val.2).foldl
          (fun acc t =>
            A.add (G.multiply p.val.1 p.val.2) acc
              (A.mul p.val.1 p.val.2
                (x.project p.val.1)
                (productSummandOnPair A y z p.val.2
                  (t.2.1, t.2.2))))
          (A.zero (G.multiply p.val.1 p.val.2))) := by
  unfold productSummand
  rw [productTerm_convolution_right_eq_slice_fold]

 /-- Transporting an additive fold across an equality of grades is
    equivalent to transporting its seed and every summand. The proof is
    by eliminating the grade equality, so no additional algebraic
    compatibility assumption is hidden in the cast. -/
theorem cast_foldl_add_eq_foldl_cast_summands
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    {g h : G.Grade} (e : g = h)
    {α : Type} (items : List α)
    (summand : α → A.Carrier g) (seed : A.Carrier g) :
    cast (congrArg A.Carrier e)
        (items.foldl
          (fun acc item => A.add g acc (summand item)) seed) =
      items.foldl
        (fun acc item =>
          A.add h acc
            (cast (congrArg A.Carrier e) (summand item)))
        (cast (congrArg A.Carrier e) seed) := by
  cases e
  rfl

 /-- A transported left nested contribution is the corresponding
    homogeneous triple product in the same output fiber. The inner pair
    determines its intermediate grade, while the outer pair determines the
    final grade; composing those equalities removes the intermediate
    support witness without changing the contribution. -/
theorem transportedLeftTripleContribution_eq_homogeneous
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (a b m c g : G.Grade)
    (hinner : G.multiply a b = m)
    (houter : G.multiply m c = g) :
    cast (congrArg A.Carrier houter)
        (A.mul m c
          (productSummandOnPair A x y m (a, b))
          (z.project c)) =
      cast (congrArg A.Carrier
        ((congrArg (fun q => G.multiply q c) hinner).trans houter))
        (A.mul (G.multiply a b) c
          (A.mul a b (x.project a) (y.project b))
          (z.project c)) := by
  cases hinner
  cases houter
  rfl

/-- A transported right nested contribution is the corresponding
    homogeneous triple product in the same output fiber. The inner pair
    determines its intermediate grade, and the outer pair determines the
    final grade; composing those equalities removes the intermediate
    support witness without changing the contribution. -/
theorem transportedRightTripleContribution_eq_homogeneous
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (a n b c g : G.Grade)
    (hinner : G.multiply b c = n)
    (houter : G.multiply a n = g) :
    cast (congrArg A.Carrier houter)
        (A.mul a n
          (x.project a)
          (productSummandOnPair A y z n (b, c))) =
      cast (congrArg A.Carrier
        ((congrArg (fun q => G.multiply a q) hinner).trans houter))
        (A.mul a (G.multiply b c)
          (x.project a)
          (A.mul b c (y.project b) (z.project c))) := by
  cases hinner
  cases houter
  rfl

/-- A left nested contribution, transported through its two
    support-grade equalities, agrees with the right-associated homogeneous
    triple product transported directly into the final output grade. This
    combines the local support witnesses with graded multiplication
    associativity at the contribution level. -/
theorem transportedLeftTripleContribution_eq_rightAssociated
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (a b m c g : G.Grade)
    (hinner : G.multiply a b = m)
    (houter : G.multiply m c = g) :
    cast (congrArg A.Carrier houter)
        (A.mul m c
          (productSummandOnPair A x y m (a, b))
          (z.project c)) =
      cast (congrArg A.Carrier
        ((G.multiply_assoc a b c).symm.trans
          ((congrArg (fun q => G.multiply q c) hinner).trans houter)))
        (A.mul a (G.multiply b c)
          (x.project a)
          (A.mul b c (y.project b) (z.project c))) := by
  cases hinner
  cases houter
  simpa [productSummandOnPair, productTerm] using
    (A.mul_assoc a b c
      (x.project a) (y.project b) (z.project c)).symm

/-- A right nested contribution, transported through its two
    support-grade equalities, agrees with the left-associated homogeneous
    triple product transported directly into the final output grade. -/
theorem transportedRightTripleContribution_eq_leftAssociated
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (a n b c g : G.Grade)
    (hinner : G.multiply b c = n)
    (houter : G.multiply a n = g) :
    cast (congrArg A.Carrier houter)
        (A.mul a n
          (x.project a)
          (productSummandOnPair A y z n (b, c))) =
      cast (congrArg A.Carrier
        ((G.multiply_assoc a b c).trans
          ((congrArg (fun q => G.multiply a q) hinner).trans houter)))
        (A.mul (G.multiply a b) c
          (A.mul a b (x.project a) (y.project b))
          (z.project c)) := by
  cases hinner
  cases houter
  simpa [productSummandOnPair, productTerm] using
    (A.mul_assoc a b c
      (x.project a) (y.project b) (z.project c))

 /-- A complete left slice fold can be transported into the final
    output fiber and rewritten pointwise as right-associated homogeneous
    triple products. The outer grade witness is retained throughout the
    fold, while each slice member supplies its own inner grade witness. -/
theorem convolutionLeftSliceFold_eq_rightAssociated
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (m c g : G.Grade) (houter : G.multiply m c = g) :
    cast (congrArg A.Carrier houter)
      ((convolutionTriplesLeftSliceList x y m c).foldl
        (fun acc t =>
          A.add (G.multiply m c) acc
            (A.mul m c
              (productSummandOnPair A x y m (t.1, t.2.1))
              (z.project c)))
        (A.zero (G.multiply m c))) =
    (convolutionTriplesLeftSliceList x y m c).foldl
      (fun acc t =>
        A.add g acc
          (if hinner : G.multiply t.1 t.2.1 = m then
            cast (congrArg A.Carrier
              ((G.multiply_assoc t.1 t.2.1 c).symm.trans
                ((congrArg (fun q => G.multiply q c) hinner).trans houter)))
              (A.mul t.1 (G.multiply t.2.1 c)
                (x.project t.1)
                (A.mul t.2.1 c (y.project t.2.1) (z.project c)))
          else A.zero g))
      (A.zero g) := by
  rw [cast_foldl_add_eq_foldl_cast_summands
    (A := A) houter
    (convolutionTriplesLeftSliceList x y m c)
    (fun t =>
      A.mul m c
        (productSummandOnPair A x y m (t.1, t.2.1))
        (z.project c))
    (A.zero (G.multiply m c))]
  have hzero : cast (congrArg A.Carrier houter)
      (A.zero (G.multiply m c)) = A.zero g := by
    cases houter
    rfl
  rw [hzero]
  apply List.foldl_congr
  intro acc t ht
  rcases t with ⟨a, b, c'⟩
  have hinner : G.multiply a b = m :=
    convolutionTriplesLeftSliceList_grade_determined x y m c a b c' ht
  simp only [dif_pos hinner]
  exact congrArg (A.add g acc)
    (transportedLeftTripleContribution_eq_rightAssociated
      x y z a b m c g hinner houter)

/-- A complete right slice fold can be transported into the final
    output fiber and rewritten pointwise as left-associated homogeneous
    triple products, symmetrically to the left slice result. -/
theorem convolutionRightSliceFold_eq_leftAssociated
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (a n g : G.Grade) (houter : G.multiply a n = g) :
    cast (congrArg A.Carrier houter)
      ((convolutionTriplesRightSliceList y z a n).foldl
        (fun acc t =>
          A.add (G.multiply a n) acc
            (A.mul a n
              (x.project a)
              (productSummandOnPair A y z n (t.2.1, t.2.2))))
        (A.zero (G.multiply a n))) =
    (convolutionTriplesRightSliceList y z a n).foldl
      (fun acc t =>
        A.add g acc
          (if hinner : G.multiply t.2.1 t.2.2 = n then
            cast (congrArg A.Carrier
              ((G.multiply_assoc a t.2.1 t.2.2).trans
                ((congrArg (fun q => G.multiply a q) hinner).trans houter)))
              (A.mul (G.multiply a t.2.1) t.2.2
                (A.mul a t.2.1 (x.project a) (y.project t.2.1))
                (z.project t.2.2))
          else A.zero g))
      (A.zero g) := by
  rw [cast_foldl_add_eq_foldl_cast_summands
    (A := A) houter
    (convolutionTriplesRightSliceList y z a n)
    (fun t =>
      A.mul a n
        (x.project a)
        (productSummandOnPair A y z n (t.2.1, t.2.2)))
    (A.zero (G.multiply a n))]
  have hzero : cast (congrArg A.Carrier houter)
      (A.zero (G.multiply a n)) = A.zero g := by
    cases houter
    rfl
  rw [hzero]
  apply List.foldl_congr
  intro acc t ht
  rcases t with ⟨a', b, c⟩
  have hinner : G.multiply b c = n :=
    convolutionTriplesRightSliceList_grade_determined y z a n b c ht
  simp only [dif_pos hinner]
  exact congrArg (A.add g acc)
    (transportedRightTripleContribution_eq_leftAssociated
      x y z a' n b c g hinner houter)

/-- The left convolution component is the outer fold of its
    transported ordered triple-slice contributions. This aggregates the
    individual left outer-summand identities without yet changing the
    dependent grade transports inside each slice. -/
theorem convolutionComponent_left_eq_transported_slice_folds
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A (convolution A x y) z g =
      ((productPairs (convolution A x y) z g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            (convolutionTriplesLeftSliceList x y p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (cast (congrArg A.Carrier
                    ((Finset.mem_filter.mp p.property).2))
                    (A.mul p.1.1 p.1.2
                      (productSummandOnPair A x y p.1.1
                        (t.1, t.2.1))
                      (z.project p.1.2))))
              (cast (congrArg A.Carrier
                ((Finset.mem_filter.mp p.property).2))
                (A.zero (G.multiply p.1.1 p.1.2)))))
                (A.zero g) := by
  unfold convolutionComponent
  apply List.foldl_congr
  intro acc p hp
  exact congrArg (A.add g acc)
    (convolutionLeftOuterSummand_eq_transported_slice_fold x y z g p |>.trans
      (cast_foldl_add_eq_foldl_cast_summands
        (A := A) ((Finset.mem_filter.mp p.property).2)
        (convolutionTriplesLeftSliceList x y p.1.1 p.1.2)
        (fun t =>
          A.mul p.1.1 p.1.2
            (productSummandOnPair A x y p.1.1 (t.1, t.2.1))
            (z.project p.1.2))
        (A.zero (G.multiply p.1.1 p.1.2))))

/-- The right convolution component is the symmetric outer fold of its
    transported ordered triple-slice contributions. -/
theorem convolutionComponent_right_eq_transported_slice_folds
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x (convolution A y z) g =
      ((productPairs x (convolution A y z) g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            (convolutionTriplesRightSliceList y z p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (cast (congrArg A.Carrier
                    ((Finset.mem_filter.mp p.property).2))
                    (A.mul p.1.1 p.1.2
                      (x.project p.1.1)
                      (productSummandOnPair A y z p.1.2
                        (t.2.1, t.2.2))))
              (cast (congrArg A.Carrier
                ((Finset.mem_filter.mp p.property).2))
                (A.zero (G.multiply p.1.1 p.1.2)))))
                (A.zero g) := by
  unfold convolutionComponent
  apply List.foldl_congr
  intro acc p hp
  exact congrArg (A.add g acc)
    (convolutionRightOuterSummand_eq_transported_slice_fold x y z g p |>.trans
      (cast_foldl_add_eq_foldl_cast_summands
        (A := A) ((Finset.mem_filter.mp p.property).2)
        (convolutionTriplesRightSliceList y z p.1.1 p.1.2)
        (fun t =>
          A.mul p.1.1 p.1.2
            (x.project p.1.1)
            (productSummandOnPair A y z p.1.2 (t.2.1, t.2.2)))
        (A.zero (G.multiply p.1.1 p.1.2))))


/-- Flattening a finite family of additive folds into one fold over
    the concatenated contribution list preserves the accumulated result.
    This is the additive reindexing lemma needed when nested convolution
    sums are expanded into a single finite triple enumeration. -/
theorem foldl_add_flatMap
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α β : Type}
    (outer : List α) (inner : α → List β)
    (summand : β → A.Carrier g) (seed : A.Carrier g) :
    (outer.flatMap inner).foldl
        (fun acc item => A.add g acc (summand item)) seed =
      outer.foldl
        (fun acc a =>
          (inner a).foldl
            (fun current item => A.add g current (summand item)) acc)
        seed := by
  induction outer generalizing seed with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      rw [ih]


 /-- A finite additive fold with an arbitrary seed is the seed
    added to the same fold accumulated from zero. This isolates the
    additive identity and associativity needed to fuse independently
    zero-seeded nested folds. -/
theorem foldl_add_seed_eq_add_foldl_zero
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α : Type}
    (items : List α) (summand : α → A.Carrier g)
    (seed : A.Carrier g) :
    items.foldl
        (fun acc item => A.add g acc (summand item)) seed =
      A.add g seed
        (items.foldl
          (fun acc item => A.add g acc (summand item)) (A.zero g)) := by
  induction items generalizing seed with
  | nil =>
      exact (A.add_zero g seed).symm
  | cons item rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      rw [A.add_assoc]
      congr 1
      exact (A.zero_add g (summand item)).symm


/-- Fuse a family of independently zero-seeded additive folds into
    one fold over the concatenated list. The seed-decomposition lemma
    converts each inner zero-seeded result into accumulation from the
    current outer seed. -/
theorem foldl_add_zeroSeed_flatMap
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (g : G.Grade) {α β : Type}
    (outer : List α) (inner : α → List β)
    (summand : β → A.Carrier g) (seed : A.Carrier g) :
    outer.foldl
        (fun acc a =>
          A.add g acc
            ((inner a).foldl
              (fun current item => A.add g current (summand item))
              (A.zero g)))
        seed =
      (outer.flatMap inner).foldl
        (fun acc item => A.add g acc (summand item)) seed := by
  induction outer generalizing seed with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      rw [← foldl_add_seed_eq_add_foldl_zero
        (A := A) g (inner a) summand seed]
      exact ih _


/-- Flatten the left-parenthesized outer convolution-pair enumeration
    into the ordered common triple enumeration.  For each outer pair (m,c),
    the inner list is the ordered left slice generated from productPairs x y m. -/
def convolutionTriplesLeftFlattenedList
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    List (G.Grade × G.Grade × G.Grade) :=
  ((productPairs (convolution A x y) z g).attach.toList).flatMap
    (fun p => convolutionTriplesLeftSliceList x y p.1.1 p.1.2)

/-- Flatten the right-parenthesized outer convolution-pair enumeration
    into the ordered common triple enumeration. -/
def convolutionTriplesRightFlattenedList
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    List (G.Grade × G.Grade × G.Grade) :=
  ((productPairs x (convolution A y z) g).attach.toList).flatMap
    (fun p => convolutionTriplesRightSliceList y z p.1.1 p.1.2)

/-- Membership in the left flattened list is equivalent to choosing an
    actual outer pair (m,c) and an actual inner pair (a,b) for that m. -/
theorem mem_convolutionTriplesLeftFlattenedList_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesLeftFlattenedList x y z g ↔
      ∃ m : G.Grade,
        (m, c) ∈ productPairs (convolution A x y) z g ∧
        (a, b) ∈ productPairs x y m := by
  simp [convolutionTriplesLeftFlattenedList,
    convolutionTriplesLeftSliceList, List.mem_flatMap]

/-- Every triple in the left flattened enumeration has the
    right-associated output grade required by the common homogeneous
    triple summand. The intermediate grade is eliminated using grading
    associativity. -/
theorem convolutionTriplesLeftFlattenedList_grade_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade)
    (hmem : (a, b, c) ∈ convolutionTriplesLeftFlattenedList x y z g) :
    G.multiply a (G.multiply b c) = g := by
  obtain ⟨m, houter, hinner⟩ :=
    (mem_convolutionTriplesLeftFlattenedList_iff x y z g a b c).mp hmem
  have hinnerGrade := (Finset.mem_filter.mp hinner).2
  have houterGrade := (Finset.mem_filter.mp houter).2
  calc
    G.multiply a (G.multiply b c) =
        G.multiply (G.multiply a b) c :=
      (G.multiply_assoc a b c).symm
    _ = G.multiply m c := by rw [hinnerGrade]
    _ = g := houterGrade

/-- Membership in the right flattened list is equivalent to choosing an
    actual outer pair (a,n) and an actual inner pair (b,c) for that n. -/
theorem mem_convolutionTriplesRightFlattenedList_iff
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesRightFlattenedList x y z g ↔
      ∃ n : G.Grade,
        (a, n) ∈ productPairs x (convolution A y z) g ∧
        (b, c) ∈ productPairs y z n := by
  simp [convolutionTriplesRightFlattenedList,
    convolutionTriplesRightSliceList, List.mem_flatMap]

/-- Every triple in the right flattened enumeration has the
    left-associated output grade required by the common homogeneous
    triple summand. The intermediate grade is eliminated using grading
    associativity. -/
theorem convolutionTriplesRightFlattenedList_grade_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade)
    (hmem : (a, b, c) ∈ convolutionTriplesRightFlattenedList x y z g) :
    G.multiply (G.multiply a b) c = g := by
  obtain ⟨n, houter, hinner⟩ :=
    (mem_convolutionTriplesRightFlattenedList_iff x y z g a b c).mp hmem
  have hinnerGrade := (Finset.mem_filter.mp hinner).2
  have houterGrade := (Finset.mem_filter.mp houter).2
  calc
    G.multiply (G.multiply a b) c =
        G.multiply a (G.multiply b c) :=
      G.multiply_assoc a b c
    _ = G.multiply a n := by rw [hinnerGrade]
    _ = g := houterGrade

/-- A total homogeneous summand for the left-flattened enumeration.
    Membership supplies the grade equality needed to transport the
    right-associated triple product into the requested output fiber.
    Nonmembers contribute zero, making the summand total on all triples. -/
def convolutionTriplesLeftHomogeneousSummand
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (t : G.Grade × G.Grade × G.Grade) : A.Carrier g :=
  if hmem : t ∈ convolutionTriplesLeftFlattenedList x y z g then
    cast (congrArg A.Carrier
      (convolutionTriplesLeftFlattenedList_grade_eq
        x y z g t.1 t.2.1 t.2.2 hmem))
      (A.mul t.1 (G.multiply t.2.1 t.2.2)
        (x.project t.1)
        (A.mul t.2.1 t.2.2
          (y.project t.2.1) (z.project t.2.2)))
  else
    A.zero g

/-- A total homogeneous summand for the right-flattened enumeration.
    Membership supplies the grade equality needed to transport the
    left-associated triple product into the requested output fiber.
    Nonmembers contribute zero, making the summand total on all triples. -/
def convolutionTriplesRightHomogeneousSummand
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (t : G.Grade × G.Grade × G.Grade) : A.Carrier g :=
  if hmem : t ∈ convolutionTriplesRightFlattenedList x y z g then
    cast (congrArg A.Carrier
      (convolutionTriplesRightFlattenedList_grade_eq
        x y z g t.1 t.2.1 t.2.2 hmem))
      (A.mul (G.multiply t.1 t.2.1) t.2.2
        (A.mul t.1 t.2.1
          (x.project t.1) (y.project t.2.1))
        (z.project t.2.2))
  else
    A.zero g

/-- The intermediate grade witnessing membership in the left flattened
    list is unique: it must equal the product of the first two grades. -/
theorem convolutionTriplesLeftFlattenedList_witness_unique
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c m n : G.Grade)
    (hm : (a, b) ∈ productPairs x y m)
    (hn : (a, b) ∈ productPairs x y n) :
    m = n := by
  have hm' := (Finset.mem_filter.mp hm).2
  have hn' := (Finset.mem_filter.mp hn).2
  exact hm'.symm.trans hn'

/-- The intermediate grade witnessing membership in the right flattened
    list is unique: it must equal the product of the final two grades. -/
theorem convolutionTriplesRightFlattenedList_witness_unique
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c m n : G.Grade)
    (hm : (b, c) ∈ productPairs y z m)
    (hn : (b, c) ∈ productPairs y z n) :
    m = n := by
  have hm' := (Finset.mem_filter.mp hm).2
  have hn' := (Finset.mem_filter.mp hn).2
  exact hm'.symm.trans hn'

/-- The left flattened list enumerates exactly the common triple
    relation.  Its intermediate witness is forced by the inner pair grade. -/
theorem mem_convolutionTriplesLeftFlattenedList_iff_mem_triples
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesLeftFlattenedList x y z g ↔
      (a, b, c) ∈ convolutionTriples x y z g := by
  rw [mem_convolutionTriplesLeftFlattenedList_iff,
    mem_convolutionTriples_iff]
  constructor
  · rintro ⟨m, houter, hinner⟩
    have hout := Finset.mem_filter.mp houter
    have houterPair := Finset.mem_product.mp hout.1
    have hin := Finset.mem_filter.mp hinner
    have hpairs := Finset.mem_product.mp hin.1
    refine ⟨hpairs.1, hpairs.2, houterPair.2, ?_⟩
    calc
      G.multiply (G.multiply a b) c = G.multiply m c := by rw [hin.2]
      _ = g := hout.2
  · rintro ⟨ha, hb, hc, hgrade⟩
    let m := G.multiply a b
    have hm : m ∈ productSupport x y :=
      (mem_productSupport_iff x y m).mpr ⟨a, ha, b, hb, rfl⟩
    refine ⟨m, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hm, hc⟩, hgrade⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- The right flattened list enumerates exactly the common triple
    relation.  Its intermediate witness is forced by the final pair grade. -/
theorem mem_convolutionTriplesRightFlattenedList_iff_mem_triples
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y z : RelaticaGradedDirectSum A) (g a b c : G.Grade) :
    (a, b, c) ∈ convolutionTriplesRightFlattenedList x y z g ↔
      (a, b, c) ∈ convolutionTriples x y z g := by
  rw [mem_convolutionTriplesRightFlattenedList_iff,
    mem_convolutionTriples_iff]
  constructor
  · rintro ⟨n, houter, hinner⟩
    have hout := Finset.mem_filter.mp houter
    have houterPair := Finset.mem_product.mp hout.1
    have hin := Finset.mem_filter.mp hinner
    have hpairs := Finset.mem_product.mp hin.1
    refine ⟨houterPair.1, hpairs.1, hpairs.2, ?_⟩
    calc
      G.multiply (G.multiply a b) c =
          G.multiply a (G.multiply b c) :=
        G.multiply_assoc a b c
      _ = G.multiply a n := by rw [hin.2]
      _ = g := hout.2
  · rintro ⟨ha, hb, hc, hgrade⟩
    let n := G.multiply b c
    have hn : n ∈ productSupport y z :=
      (mem_productSupport_iff y z n).mpr ⟨b, hb, c, hc, rfl⟩
    refine ⟨n, ?_, ?_⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha, hn⟩, ?_⟩
      simpa [n] using hgrade
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hb, hc⟩, rfl⟩

/-- Any two left-flattening witnesses for the same triple have
    the same outer intermediate grade. -/
theorem convolutionTriplesLeftFlattenedList_witness_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c m n : G.Grade)
    (hm : (m, c) ∈ productPairs (convolution A x y) z g)
    (habm : (a, b) ∈ productPairs x y m)
    (hn : (n, c) ∈ productPairs (convolution A x y) z g)
    (habn : (a, b) ∈ productPairs x y n) :
    (m, c) = (n, c) := by
  have hmn := convolutionTriplesLeftFlattenedList_witness_unique
    x y z g a b c m n habm habn
  simp [hmn]

/-- Any two right-flattening witnesses for the same triple have
    the same outer intermediate grade. -/
theorem convolutionTriplesRightFlattenedList_witness_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g a b c m n : G.Grade)
    (ham : (a, m) ∈ productPairs x (convolution A y z) g)
    (hbcm : (b, c) ∈ productPairs y z m)
    (han : (a, n) ∈ productPairs x (convolution A y z) g)
    (hbcn : (b, c) ∈ productPairs y z n) :
    (a, m) = (a, n) := by
  have hmn := convolutionTriplesRightFlattenedList_witness_unique
    x y z g a b c m n hbcm hbcn
  simp [hmn]

/-- On a left slice, the total flattened summand agrees with the
    locally transported right-associated contribution. The slice's inner
    witness and outer witness jointly establish flattened membership; the
    resulting grade transports agree by proof irrelevance. -/
theorem convolutionTriplesLeftHomogeneousSummand_eq_slice
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (g m c a b : G.Grade)
    (houter : (m, c) ∈ productPairs (convolution A x y) z g)
    (hinner : (a, b) ∈ productPairs x y m) :
    convolutionTriplesLeftHomogeneousSummand x y z g (a, b, c) =
      cast (congrArg A.Carrier
        ((G.multiply_assoc a b c).symm.trans
          ((congrArg (fun q => G.multiply q c)
            ((Finset.mem_filter.mp hinner).2)).trans
            ((Finset.mem_filter.mp houter).2)))
        (A.mul a (G.multiply b c)
          (x.project a)
          (A.mul b c (y.project b) (z.project c))) := by
  have hmem :
      (a, b, c) ∈ convolutionTriplesLeftFlattenedList x y z g :=
    (mem_convolutionTriplesLeftFlattenedList_iff x y z g a b c).2
      ⟨m, houter, hinner⟩
  unfold convolutionTriplesLeftHomogeneousSummand
  rw [dif_pos hmem]
  have hgrade := convolutionTriplesLeftFlattenedList_grade_eq
    x y z g a b c hmem
  have hlocal :
      ((G.multiply_assoc a b c).symm.trans
        ((congrArg (fun q => G.multiply q c)
          ((Finset.mem_filter.mp hinner).2)).trans
          ((Finset.mem_filter.mp houter).2))) =
        convolutionTriplesLeftFlattenedList_grade_eq
          x y z g a b c hmem :=
    Subsingleton.elim _ _
  rw [hlocal]

/-- On a right slice, the total flattened summand agrees with the
    locally transported left-associated contribution. The inner and outer
    witnesses establish flattened membership, and proof irrelevance aligns
    the two equivalent grade transports. -/
theorem convolutionTriplesRightHomogeneousSummand_eq_slice
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (g a n b c : G.Grade)
    (houter : (a, n) ∈ productPairs x (convolution A y z) g)
    (hinner : (b, c) ∈ productPairs y z n) :
    convolutionTriplesRightHomogeneousSummand x y z g (a, b, c) =
      cast (congrArg A.Carrier
        ((G.multiply_assoc a b c).trans
          ((congrArg (fun q => G.multiply a q)
            ((Finset.mem_filter.mp hinner).2)).trans
            ((Finset.mem_filter.mp houter).2)))
        (A.mul (G.multiply a b) c
          (A.mul a b (x.project a) (y.project b))
          (z.project c)) := by
  have hmem :
      (a, b, c) ∈ convolutionTriplesRightFlattenedList x y z g :=
    (mem_convolutionTriplesRightFlattenedList_iff x y z g a b c).2
      ⟨n, houter, hinner⟩
  unfold convolutionTriplesRightHomogeneousSummand
  rw [dif_pos hmem]
  have hgrade := convolutionTriplesRightFlattenedList_grade_eq
    x y z g a b c hmem
  have hlocal :
      ((G.multiply_assoc a b c).trans
        ((congrArg (fun q => G.multiply a q)
          ((Finset.mem_filter.mp hinner).2)).trans
          ((Finset.mem_filter.mp houter).2))) =
        convolutionTriplesRightFlattenedList_grade_eq
          x y z g a b c hmem :=
    Subsingleton.elim _ _
  rw [hlocal]

/-- The left convolution component is exactly the fold of its
    total homogeneous summand over the flattened left triple enumeration.
    This combines slice transport, slice/global summand compatibility,
    and zero-seeded fold fusion. -/
theorem convolutionComponent_left_eq_flattened_homogeneous_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A (convolution A x y) z g =
      (convolutionTriplesLeftFlattenedList x y z g).foldl
        (fun acc t =>
          A.add g acc
            (convolutionTriplesLeftHomogeneousSummand x y z g t))
        (A.zero g) := by
  rw [convolutionComponent_left_eq_transported_slice_folds]
  calc
    ((productPairs (convolution A x y) z g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            ((convolutionTriplesLeftSliceList x y p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (cast (congrArg A.Carrier
                    ((Finset.mem_filter.mp p.property).2))
                    (A.mul p.1.1 p.1.2
                      (productSummandOnPair A x y p.1.1
                        (t.1, t.2.1))
                      (z.project p.1.2))))
              (cast (congrArg A.Carrier
                ((Finset.mem_filter.mp p.property).2))
                (A.zero (G.multiply p.1.1 p.1.2)))))
                (A.zero g) =
      ((productPairs (convolution A x y) z g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            ((convolutionTriplesLeftSliceList x y p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (convolutionTriplesLeftHomogeneousSummand x y z g t))
              (A.zero g)))
        (A.zero g) := by
      apply List.foldl_congr
      intro acc p hp
      have houter : G.multiply p.1.1 p.1.2 = g :=
        (Finset.mem_filter.mp p.property).2
      exact congrArg (A.add g acc)
        ((convolutionLeftSliceFold_eq_rightAssociated
          x y z p.1.1 p.1.2 g houter).trans
          (by
            apply List.foldl_congr
            intro innerAcc t ht
            rcases t with ⟨a, b, c⟩
            have hinner :
                (a, b) ∈ productPairs x y p.1.1 :=
              (mem_convolutionTriplesLeftSliceList_iff
                x y p.1.1 p.1.2 a b c).mp ht
            have hsum :=
              convolutionTriplesLeftHomogeneousSummand_eq_slice
                x y z g p.1.1 p.1.2 a b houter hinner
            simp only [dif_pos
              ((Finset.mem_filter.mp hinner).2)]
            exact congrArg (A.add g innerAcc) hsum.symm))
    _ = (convolutionTriplesLeftFlattenedList x y z g).foldl
        (fun acc t =>
          A.add g acc
            (convolutionTriplesLeftHomogeneousSummand x y z g t))
        (A.zero g) :=
      convolutionTriplesLeftFlattenedList_foldl_eq_zeroSeed_nested
        x y z g (convolutionTriplesLeftHomogeneousSummand x y z g)
        (A.zero g)

/-- The right convolution component is exactly the fold of its
    total homogeneous summand over the flattened right triple enumeration.
    This is the symmetric component-level result for right slices. -/
theorem convolutionComponent_right_eq_flattened_homogeneous_fold
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A x (convolution A y z) g =
      (convolutionTriplesRightFlattenedList x y z g).foldl
        (fun acc t =>
          A.add g acc
            (convolutionTriplesRightHomogeneousSummand x y z g t))
        (A.zero g) := by
  rw [convolutionComponent_right_eq_transported_slice_folds]
  calc
    ((productPairs x (convolution A y z) g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            ((convolutionTriplesRightSliceList y z p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (cast (congrArg A.Carrier
                    ((Finset.mem_filter.mp p.property).2))
                    (A.mul p.1.1 p.1.2
                      (x.project p.1.1)
                      (productSummandOnPair A y z p.1.2
                        (t.2.1, t.2.2))))
              (cast (congrArg A.Carrier
                ((Finset.mem_filter.mp p.property).2))
                (A.zero (G.multiply p.1.1 p.1.2)))))
                (A.zero g) =
      ((productPairs x (convolution A y z) g).attach.toList).foldl
        (fun acc p =>
          A.add g acc
            ((convolutionTriplesRightSliceList y z p.1.1 p.1.2).foldl
              (fun innerAcc t =>
                A.add g innerAcc
                  (convolutionTriplesRightHomogeneousSummand x y z g t))
              (A.zero g)))
        (A.zero g) := by
      apply List.foldl_congr
      intro acc p hp
      have houter : G.multiply p.1.1 p.1.2 = g :=
        (Finset.mem_filter.mp p.property).2
      exact congrArg (A.add g acc)
        ((convolutionRightSliceFold_eq_leftAssociated
          x y z p.1.1 p.1.2 g houter).trans
          (by
            apply List.foldl_congr
            intro innerAcc t ht
            rcases t with ⟨a, b, c⟩
            have hinner :
                (b, c) ∈ productPairs y z p.1.2 :=
              (mem_convolutionTriplesRightSliceList_iff
                y z p.1.1 p.1.2 b c).mp ht
            have hsum :=
              convolutionTriplesRightHomogeneousSummand_eq_slice
                x y z g p.1.1 p.1.2 b c houter hinner
            simp only [dif_pos
              ((Finset.mem_filter.mp hinner).2)]
            exact congrArg (A.add g innerAcc) hsum.symm))
    _ = (convolutionTriplesRightFlattenedList x y z g).foldl
        (fun acc t =>
          A.add g acc
            (convolutionTriplesRightHomogeneousSummand x y z g t))
        (A.zero g) :=
      convolutionTriplesRightFlattenedList_foldl_eq_zeroSeed_nested
        x y z g (convolutionTriplesRightHomogeneousSummand x y z g)
        (A.zero g)

/-- The outer left convolution-pair enumeration is duplicate-free.
    This is one of the two independent ingredients needed for a
    duplicate-free flatMap enumeration. -/
theorem convolutionTriplesLeftOuterList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    ((productPairs (convolution A x y) z g).attach.toList).Nodup := by
  exact (productPairs (convolution A x y) z g).nodup_toList

/-- The outer right convolution-pair enumeration is duplicate-free. -/
theorem convolutionTriplesRightOuterList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    ((productPairs x (convolution A y z) g).attach.toList).Nodup := by
  exact (productPairs x (convolution A y z) g).nodup_toList

/-- Every inner list used by the left flatMap is duplicate-free. -/
theorem convolutionTriplesLeftFlattenedList_inner_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : G.Grade × G.Grade) :
    (convolutionTriplesLeftSliceList x y p.1 p.2).Nodup := by
  exact convolutionTriplesLeftSliceList_nodup x y p.1 p.2

/-- Every inner list used by the right flatMap is duplicate-free. -/
theorem convolutionTriplesRightFlattenedList_inner_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (p : G.Grade × G.Grade) :
    (convolutionTriplesRightSliceList y z p.1 p.2).Nodup := by
  exact convolutionTriplesRightSliceList_nodup y z p.1 p.2

/-- If a triple occurs in a left slice, its fixed intermediate
    grade is determined by its first two coordinates. -/
theorem convolutionTriplesLeftSliceList_grade_determined
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y : RelaticaGradedDirectSum A) (m c a b : G.Grade)
    (h : (a, b, c) ∈ convolutionTriplesLeftSliceList x y m c) :
    G.multiply a b = m := by
  have hp := (mem_convolutionTriplesLeftSliceList_iff x y m c a b c).mp h
  exact (Finset.mem_filter.mp hp).2.symm

/-- If a triple occurs in a right slice, its fixed intermediate
    grade is determined by its final two coordinates. -/
theorem convolutionTriplesRightSliceList_grade_determined
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (y z : RelaticaGradedDirectSum A) (a n b c : G.Grade)
    (h : (a, b, c) ∈ convolutionTriplesRightSliceList y z a n) :
    G.multiply b c = n := by
  have hp := (mem_convolutionTriplesRightSliceList_iff y z a n b c).mp h
  exact (Finset.mem_filter.mp hp).2.symm

/-- Distinct left intermediate grades yield disjoint ordered slices.
    A common triple would force both grades to equal a*b. -/
theorem convolutionTriplesLeftSliceList_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (x y : RelaticaGradedDirectSum A) (m n c d : G.Grade)
    (hmn : m ≠ n) :
    List.Disjoint
      (convolutionTriplesLeftSliceList x y m c)
      (convolutionTriplesLeftSliceList x y n d) := by
  apply List.disjoint_left.mpr
  intro t ht hs
  rcases t with ⟨a, b, c'⟩
  have hmc := convolutionTriplesLeftSliceList_grade_determined x y m c a b ht
  have hnc := convolutionTriplesLeftSliceList_grade_determined x y n d a b hs
  exact hmn (hmc.symm.trans hnc)

/-- Distinct right intermediate grades yield disjoint ordered slices.
    A common triple would force both grades to equal b*c. -/
theorem convolutionTriplesRightSliceList_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily}
    (y z : RelaticaGradedDirectSum A) (a e n p : G.Grade)
    (hnp : n ≠ p) :
    List.Disjoint
      (convolutionTriplesRightSliceList y z a n)
      (convolutionTriplesRightSliceList y z e p) := by
  apply List.disjoint_left.mpr
  intro t ht hs
  rcases t with ⟨a', b, c⟩
  have hnp₁ := convolutionTriplesRightSliceList_grade_determined y z a n b c ht
  have hnp₂ := convolutionTriplesRightSliceList_grade_determined y z e p b c hs
  exact hnp (hnp₁.symm.trans hnp₂)

/-- Every triple in a left slice retains that slice's fixed
    third coordinate. -/
theorem convolutionTriplesLeftSliceList_fixed_third
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (m c : G.Grade)
    (t : G.Grade × G.Grade × G.Grade)
    (h : t ∈ convolutionTriplesLeftSliceList x y m c) :
    t.2.2 = c := by
  simp only [convolutionTriplesLeftSliceList, List.mem_map] at h
  rcases h with ⟨p, hp, hpt⟩
  have hcoord := congrArg
    (fun q : G.Grade × G.Grade × G.Grade => q.2.2) hpt
  simpa using hcoord.symm

/-- Every triple in a right slice retains that slice's fixed
    first coordinate. -/
theorem convolutionTriplesRightSliceList_fixed_first
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (y z : RelaticaGradedDirectSum A) (a n : G.Grade)
    (t : G.Grade × G.Grade × G.Grade)
    (h : t ∈ convolutionTriplesRightSliceList y z a n) :
    t.1 = a := by
  simp only [convolutionTriplesRightSliceList, List.mem_map] at h
  rcases h with ⟨p, hp, hpt⟩
  have hcoord := congrArg
    (fun q : G.Grade × G.Grade × G.Grade => q.1) hpt
  simpa using hcoord.symm

/-- Any two distinct left outer indices generate disjoint slices.
    If their intermediate grades differ, the inner product grade separates
    them; otherwise their fixed third coordinates separate them. -/
theorem convolutionTriplesLeftSliceList_pairwise_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y : RelaticaGradedDirectSum A) (m c n d : G.Grade)
    (h : (m, c) ≠ (n, d)) :
    List.Disjoint
      (convolutionTriplesLeftSliceList x y m c)
      (convolutionTriplesLeftSliceList x y n d) := by
  by_cases hmn : m = n
  · have hcd : c ≠ d := by
      intro hcd
      apply h
      simp [hmn, hcd]
    apply List.disjoint_left.mpr
    intro t ht hs
    have htc := convolutionTriplesLeftSliceList_fixed_third x y m c t ht
    have htd := convolutionTriplesLeftSliceList_fixed_third x y n d t hs
    exact hcd (htc.symm.trans htd)
  · exact convolutionTriplesLeftSliceList_disjoint x y m n c d hmn

/-- Any two distinct right outer indices generate disjoint slices.
    If their intermediate grades differ, the inner product grade separates
    them; otherwise their fixed first coordinates separate them. -/
theorem convolutionTriplesRightSliceList_pairwise_disjoint
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (y z : RelaticaGradedDirectSum A) (a n e p : G.Grade)
    (h : (a, n) ≠ (e, p)) :
    List.Disjoint
      (convolutionTriplesRightSliceList y z a n)
      (convolutionTriplesRightSliceList y z e p) := by
  by_cases hnp : n = p
  · have hae : a ≠ e := by
      intro hae
      apply h
      simp [hae, hnp]
    apply List.disjoint_left.mpr
    intro t ht hs
    have hta := convolutionTriplesRightSliceList_fixed_first y z a n t ht
    have hte := convolutionTriplesRightSliceList_fixed_first y z e p t hs
    exact hae (hta.symm.trans hte)
  · exact convolutionTriplesRightSliceList_disjoint y z a e n p hnp

/-- The left flattened triple enumeration is duplicate-free.
    This follows from duplicate-free outer indices, duplicate-free slices,
    and pairwise disjointness of slices at distinct outer indices. -/
theorem convolutionTriplesLeftFlattenedList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolutionTriplesLeftFlattenedList x y z g).Nodup := by
  unfold convolutionTriplesLeftFlattenedList
  apply (List.nodup_flatMap).2
  constructor
  · intro p hp
    exact convolutionTriplesLeftFlattenedList_inner_nodup x y z g p.1
  · have houter := convolutionTriplesLeftOuterList_nodup x y z g
    apply houter.pairwise_of_forall_ne
    intro p hp q hq hpq
    have hpq' : p.1 ≠ q.1 := by
      intro hval
      apply hpq
      exact Subtype.ext hval
    exact convolutionTriplesLeftSliceList_pairwise_disjoint
      x y p.1.1 p.1.2 q.1.1 q.1.2 hpq'

/-- The right flattened triple enumeration is duplicate-free.
    The proof is symmetric: distinct outer indices yield disjoint slices. -/
theorem convolutionTriplesRightFlattenedList_nodup
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolutionTriplesRightFlattenedList x y z g).Nodup := by
  unfold convolutionTriplesRightFlattenedList
  apply (List.nodup_flatMap).2
  constructor
  · intro p hp
    exact convolutionTriplesRightFlattenedList_inner_nodup x y z g p.1
  · have houter := convolutionTriplesRightOuterList_nodup x y z g
    apply houter.pairwise_of_forall_ne
    intro p hp q hq hpq
    have hpq' : p.1 ≠ q.1 := by
      intro hval
      apply hpq
      exact Subtype.ext hval
    exact convolutionTriplesRightSliceList_pairwise_disjoint
      y z p.1.1 p.1.2 q.1.1 q.1.2 hpq'

/-- The two duplicate-free flattened enumerations determine the same
    finite set of triples. The membership equivalences identify the common
    triple relation, while the Nodup results ensure that neither enumeration
    carries hidden multiplicity. -/
theorem convolutionTriplesFlattenedLists_toFinset_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    (convolutionTriplesLeftFlattenedList x y z g).toFinset =
      (convolutionTriplesRightFlattenedList x y z g).toFinset := by
  apply Finset.ext
  intro t
  rcases t with ⟨a, b, c⟩
  simp only [List.mem_toFinset]
  rw [mem_convolutionTriplesLeftFlattenedList_iff_mem_triples,
    mem_convolutionTriplesRightFlattenedList_iff_mem_triples]

/-- The left and right flattened enumerations are permutations.
    Equal finite supports become an actual list permutation because both
    enumerations are duplicate-free. -/
theorem convolutionTriplesFlattenedLists_perm
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionTriplesLeftFlattenedList x y z g ~
      convolutionTriplesRightFlattenedList x y z g := by
  apply List.Perm.of_nodup_iff.mpr
  · exact convolutionTriplesLeftFlattenedList_nodup x y z g
  · exact convolutionTriplesRightFlattenedList_nodup x y z g
  · exact convolutionTriplesFlattenedLists_toFinset_eq x y z g

/-- Additive folds over the two flattened triple enumerations agree
    for any common triple contribution function. This is the direct
    finite-fold consequence of the actual list permutation. -/
theorem convolutionTriplesFlattenedLists_foldl_add_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (summand : G.Grade × G.Grade × G.Grade → A.Carrier g)
    (seed : A.Carrier g) :
    (convolutionTriplesLeftFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed =
    (convolutionTriplesRightFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed := by
  exact foldl_add_perm g summand
    (convolutionTriplesFlattenedLists_perm x y z g) seed

/-- The flattened triple folds agree when instantiated with the
    actual homogeneous products. The left contribution is transported
    across grading associativity into the right output fiber, and the
    pointwise equality is precisely homogeneousProduct_assoc. -/
theorem convolutionTriplesFlattenedLists_homogeneous_fold_eq
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (seed : A.Carrier g) :
    (convolutionTriplesLeftFlattenedList x y z g).foldl
      (fun acc t =>
        A.add g acc
          (cast (congrArg A.Carrier (G.multiply_assoc t.1 t.2.1 t.2.2))
            (A.mul (G.multiply t.1 t.2.1) t.2.2
              (A.mul t.1 t.2.1 (x.project t.1) (y.project t.2.1))
              (z.project t.2.2)))) seed =
    (convolutionTriplesRightFlattenedList x y z g).foldl
      (fun acc t =>
        A.add g acc
          (A.mul t.1 (G.multiply t.2.1 t.2.2)
            (x.project t.1)
            (A.mul t.2.1 t.2.2
              (y.project t.2.1) (z.project t.2.2)))) seed := by
  let leftSummand : G.Grade × G.Grade × G.Grade → A.Carrier g :=
    fun t =>
      cast (congrArg A.Carrier (G.multiply_assoc t.1 t.2.1 t.2.2))
        (A.mul (G.multiply t.1 t.2.1) t.2.2
          (A.mul t.1 t.2.1 (x.project t.1) (y.project t.2.1))
          (z.project t.2.2))
  let rightSummand : G.Grade × G.Grade × G.Grade → A.Carrier g :=
    fun t =>
      A.mul t.1 (G.multiply t.2.1 t.2.2)
        (x.project t.1)
        (A.mul t.2.1 t.2.2
          (y.project t.2.1) (z.project t.2.2))
  calc
    (convolutionTriplesLeftFlattenedList x y z g).foldl
        (fun acc t => A.add g acc (leftSummand t)) seed =
      (convolutionTriplesRightFlattenedList x y z g).foldl
        (fun acc t => A.add g acc (leftSummand t)) seed :=
      convolutionTriplesFlattenedLists_foldl_add_eq
        x y z g leftSummand seed
    _ = (convolutionTriplesRightFlattenedList x y z g).foldl
        (fun acc t => A.add g acc (rightSummand t)) seed := by
      apply List.foldl_congr
      intro t ht
      rcases t with ⟨a, b, c⟩
      exact homogeneousProduct_assoc x y z a b c

/-- The left flattened triple fold is exactly the nested fold over
    outer convolution pairs and their ordered left slices. This makes the
    flattening identity available with the concrete left enumeration. -/
theorem convolutionTriplesLeftFlattenedList_foldl_eq_nested
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (summand : G.Grade × G.Grade × G.Grade → A.Carrier g)
    (seed : A.Carrier g) :
    (convolutionTriplesLeftFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed =
    ((productPairs (convolution A x y) z g).attach.toList).foldl
      (fun acc p =>
        (convolutionTriplesLeftSliceList x y p.1.1 p.1.2).foldl
          (fun innerAcc t => A.add g innerAcc (summand t)) acc)
      seed := by
  simpa [convolutionTriplesLeftFlattenedList] using
    (foldl_add_flatMap (A := A) g
      ((productPairs (convolution A x y) z g).attach.toList)
      (fun p => convolutionTriplesLeftSliceList x y p.1.1 p.1.2)
      summand seed)

/-- The right flattened triple fold is exactly the nested fold over
    outer convolution pairs and their ordered right slices. -/
theorem convolutionTriplesRightFlattenedList_foldl_eq_nested
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (summand : G.Grade × G.Grade × G.Grade → A.Carrier g)
    (seed : A.Carrier g) :
    (convolutionTriplesRightFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed =
    ((productPairs x (convolution A y z) g).attach.toList).foldl
      (fun acc p =>
        (convolutionTriplesRightSliceList y z p.1.1 p.1.2).foldl
          (fun innerAcc t => A.add g innerAcc (summand t)) acc)
      seed := by
  simpa [convolutionTriplesRightFlattenedList] using
    (foldl_add_flatMap (A := A) g
      ((productPairs x (convolution A y z) g).attach.toList)
      (fun p => convolutionTriplesRightSliceList y z p.1.1 p.1.2)
      summand seed)

/-- The left flattened triple fold agrees with the outer fold of
    independently zero-seeded left-slice folds. This is the concrete
    left-convolution instance of additive zero-seed fold fusion. -/
theorem convolutionTriplesLeftFlattenedList_foldl_eq_zeroSeed_nested
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (summand : G.Grade × G.Grade × G.Grade → A.Carrier g)
    (seed : A.Carrier g) :
    ((productPairs (convolution A x y) z g).attach.toList).foldl
      (fun acc p =>
        A.add g acc
          ((convolutionTriplesLeftSliceList x y p.1.1 p.1.2).foldl
            (fun innerAcc t => A.add g innerAcc (summand t))
            (A.zero g)))
      seed =
    (convolutionTriplesLeftFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed := by
  exact foldl_add_zeroSeed_flatMap (A := A) g
    ((productPairs (convolution A x y) z g).attach.toList)
    (fun p => convolutionTriplesLeftSliceList x y p.1.1 p.1.2)
    summand seed

/-- The right flattened triple fold agrees with the outer fold of
    independently zero-seeded right-slice folds. This is the symmetric
    right-convolution instance of additive zero-seed fold fusion. -/
theorem convolutionTriplesRightFlattenedList_foldl_eq_zeroSeed_nested
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade)
    (summand : G.Grade × G.Grade × G.Grade → A.Carrier g)
    (seed : A.Carrier g) :
    ((productPairs x (convolution A y z) g).attach.toList).foldl
      (fun acc p =>
        A.add g acc
          ((convolutionTriplesRightSliceList y z p.1.1 p.1.2).foldl
            (fun innerAcc t => A.add g innerAcc (summand t))
            (A.zero g)))
      seed =
    (convolutionTriplesRightFlattenedList x y z g).foldl
      (fun acc t => A.add g acc (summand t)) seed := by
  exact foldl_add_zeroSeed_flatMap (A := A) g
    ((productPairs x (convolution A y z) g).attach.toList)
    (fun p => convolutionTriplesRightSliceList y z p.1.1 p.1.2)
    summand seed


/-- The homogeneous triple product is associative with exactly the grade
    transport prescribed by the grading law. This is the pointwise algebraic
    identity that the finite convolution associativity proof must aggregate
    over its finite support indices. -/
theorem homogeneousProduct_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A)
    (g h k : G.Grade) :
    cast (congrArg A.Carrier (G.multiply_assoc g h k))
      (A.mul (G.multiply g h) k
        (A.mul g h (x.project g) (y.project h))
        (z.project k)) =
      A.mul g (G.multiply h k)
        (x.project g)
        (A.mul h k (y.project h) (z.project k)) :=
  A.mul_assoc g h k (x.project g) (y.project h) (z.project k)


/-- The finite output-grade support bound is independent of how three
    convolution factors are parenthesized. This identifies the common
    finite set of possible output grades before comparing their component
    contributions. -/
theorem convolution_productSupport_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (x y z : RelaticaGradedDirectSum A) :
    productSupport (convolution A x y) z =
      productSupport x (convolution A y z) := by
  apply Finset.ext
  intro g
  rw [mem_productSupport_iff, mem_productSupport_iff]
  constructor
  · rintro ⟨ab, hab, c, hc, hleft⟩
    rcases (mem_productSupport_iff x y ab).mp hab with
      ⟨a, ha, b, hb, habgrade⟩
    refine ⟨a, ha, G.multiply b c, ?_, ?_⟩
    · exact (mem_productSupport_iff y z (G.multiply b c)).mpr
        ⟨b, hb, c, hc, rfl⟩
    · calc
        G.multiply a (G.multiply b c) =
            G.multiply (G.multiply a b) c :=
          (G.multiply_assoc a b c).symm
        _ = G.multiply ab c := by rw [habgrade]
        _ = g := hleft
  · rintro ⟨a, ha, bc, hbc, hright⟩
    rcases (mem_productSupport_iff y z bc).mp hbc with
      ⟨b, hb, c, hc, bcgrade⟩
    refine ⟨G.multiply a b, ?_, c, hc, ?_⟩
    · exact (mem_productSupport_iff x y (G.multiply a b)).mpr
        ⟨a, ha, b, hb, rfl⟩
    · calc
        G.multiply (G.multiply a b) c =
            G.multiply a (G.multiply b c) :=
          G.multiply_assoc a b c
        _ = G.multiply a bc := by rw [bcgrade]
        _ = g := hright


/-- The two convolution components agree at every output grade.
    The component-to-flattened-fold theorems reduce both parenthesizations
    to their ordered triple enumerations; membership identifies the total
    summands with the canonical homogeneous products, and the common
    flattened-fold theorem completes the comparison. -/
theorem convolutionComponent_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) (g : G.Grade) :
    convolutionComponent A (convolution A x y) z g =
      convolutionComponent A x (convolution A y z) g := by
  calc
    convolutionComponent A (convolution A x y) z g =
        (convolutionTriplesLeftFlattenedList x y z g).foldl
          (fun acc t =>
            A.add g acc
              (convolutionTriplesLeftHomogeneousSummand x y z g t))
          (A.zero g) :=
      convolutionComponent_left_eq_flattened_homogeneous_fold x y z g
    _ =
        (convolutionTriplesLeftFlattenedList x y z g).foldl
          (fun acc t =>
            A.add g acc
              (cast (congrArg A.Carrier
                (G.multiply_assoc t.1 t.2.1 t.2.2))
                (A.mul (G.multiply t.1 t.2.1) t.2.2
                  (A.mul t.1 t.2.1
                    (x.project t.1) (y.project t.2.1))
                  (z.project t.2.2))))
          (A.zero g) := by
      apply List.foldl_congr
      intro t ht
      unfold convolutionTriplesLeftHomogeneousSummand
      rw [dif_pos ht]
      have heq :
          convolutionTriplesLeftFlattenedList_grade_eq
            x y z g t.1 t.2.1 t.2.2 ht =
          G.multiply_assoc t.1 t.2.1 t.2.2 :=
        Subsingleton.elim _ _
      rw [heq]
    _ =
        (convolutionTriplesRightFlattenedList x y z g).foldl
          (fun acc t =>
            A.add g acc
              (A.mul t.1 (G.multiply t.2.1 t.2.2)
                (x.project t.1)
                (A.mul t.2.1 t.2.2
                  (y.project t.2.1) (z.project t.2.2))))
          (A.zero g) :=
      convolutionTriplesFlattenedLists_homogeneous_fold_eq x y z g
        (A.zero g)
    _ =
        (convolutionTriplesRightFlattenedList x y z g).foldl
          (fun acc t =>
            A.add g acc
              (convolutionTriplesRightHomogeneousSummand x y z g t))
          (A.zero g) := by
      apply List.foldl_congr
      intro t ht
      unfold convolutionTriplesRightHomogeneousSummand
      rw [dif_pos ht]
      have heq :
          convolutionTriplesRightFlattenedList_grade_eq
            x y z g t.1 t.2.1 t.2.2 ht =
          G.multiply_assoc t.1 t.2.1 t.2.2 :=
        Subsingleton.elim _ _
      rw [heq]
    _ = convolutionComponent A x (convolution A y z) g :=
      (convolutionComponent_right_eq_flattened_homogeneous_fold
        x y z g).symm

/-- Finite convolution is associative up to the direct-sum equivalence
    that compares every homogeneous projection. -/
theorem convolution_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) :
    Equivalent (convolution A (convolution A x y) z)
      (convolution A x (convolution A y z)) := by
  intro g
  exact convolutionComponent_assoc x y z g

/-- Representative-level left distributivity of finite-support
    convolution. Componentwise distributivity at every grade is exactly
    extensional equivalence of the resulting direct-sum records. -/
theorem convolution_add_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) :
    Equivalent (convolution A (add A x y) z)
      (add A (convolution A x z) (convolution A y z)) := by
  intro g
  simp only [project_convolution, project_add]
  exact convolutionComponent_add_left x y z g

/-- Representative-level right distributivity of finite-support
    convolution, obtained by extensionality from its grade components. -/
theorem convolution_add_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    {A : RelaticaGradedAlgebraicFamily G}
    (x y z : RelaticaGradedDirectSum A) :
    Equivalent (convolution A x (add A y z))
      (add A (convolution A x y) (convolution A x z)) := by
  intro g
  simp only [project_convolution, project_add]
  exact convolutionComponent_add_right x y z g

/-- Associativity on the semantic quotient follows from associativity of
    representative-level convolution. This isolates the quotient-lifting
    step from the finite reindexing and distributivity argument still needed
    to establish convolution associativity itself. -/
theorem quotientMul_assoc_of_convolution_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (hconvolution :
      ∀ x y z : RelaticaGradedDirectSum A,
        Equivalent (convolution A (convolution A x y) z)
          (convolution A x (convolution A y z))) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A (quotientMul A a b) c =
        quotientMul A a (quotientMul A b c) := by
  intro a b c
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  refine Quotient.inductionOn c ?_
  intro z
  change Quotient.mk (setoid A)
      (convolution A (convolution A x y) z) =
    Quotient.mk (setoid A)
      (convolution A x (convolution A y z))
  exact Quotient.sound (hconvolution x y z)


/-- Left distributivity descends to the semantic quotient once it
    is established for representative-level convolution. This isolates the
    quotient-induction step from the finite-support fold argument. -/
theorem quotientMul_add_distrib_left_of_convolution_distrib
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (hconvolution :
      ∀ x y z : RelaticaGradedDirectSum A,
        Equivalent (convolution A (add A x y) z)
          (add A (convolution A x z) (convolution A y z))) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A (quotientAdd A a b) c =
        quotientAdd A (quotientMul A a c) (quotientMul A b c) := by
  intro a b c
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  refine Quotient.inductionOn c ?_
  intro z
  change Quotient.mk (setoid A) (convolution A (add A x y) z) =
    Quotient.mk (setoid A)
      (add A (convolution A x z) (convolution A y z))
  exact Quotient.sound (hconvolution x y z)

/-- Right distributivity descends to the semantic quotient once it
    is established for representative-level convolution. -/
theorem quotientMul_add_distrib_right_of_convolution_distrib
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G)
    (hconvolution :
      ∀ x y z : RelaticaGradedDirectSum A,
        Equivalent (convolution A x (add A y z))
          (add A (convolution A x y) (convolution A x z))) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A a (quotientAdd A b c) =
        quotientAdd A (quotientMul A a b) (quotientMul A a c) := by
  intro a b c
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y
  refine Quotient.inductionOn c ?_
  intro z
  change Quotient.mk (setoid A) (convolution A x (add A y z)) =
    Quotient.mk (setoid A)
      (add A (convolution A x y) (convolution A x z))
  exact Quotient.sound (hconvolution x y z)

/-- Multiplication on the semantic quotient is associative. This closes
    the quotient-level algebraic bridge by instantiating the representative
    lifting theorem with the proved finite-convolution associativity result. -/
theorem quotientMul_assoc
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A (quotientMul A a b) c =
        quotientMul A a (quotientMul A b c) := by
  exact quotientMul_assoc_of_convolution_assoc A
    (fun x y z => convolution_assoc (A := A) x y z)


/-- Left distributivity of multiplication on the semantic quotient.
    This instantiates the quotient-lifting theorem with the proved
    representative-level finite-support convolution distributivity. -/
theorem quotientMul_add_distrib_left
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A (quotientAdd A a b) c =
        quotientAdd A (quotientMul A a c) (quotientMul A b c) := by
  exact quotientMul_add_distrib_left_of_convolution_distrib A
    (fun x y z => convolution_add_left (A := A) x y z)

/-- Right distributivity of multiplication on the semantic quotient,
    obtained by instantiating the representative-level lifting theorem. -/
theorem quotientMul_add_distrib_right
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    ∀ a b c : QuotientCarrier A,
      quotientMul A (quotientAdd A b c) =
        quotientAdd A (quotientMul A b) (quotientMul A c) := by
  exact quotientMul_add_distrib_right_of_convolution_distrib A
    (fun x y z => convolution_add_right (A := A) x y z)

/-- The semantic quotient of a finite-support graded family forms
    a non-unital ring under quotient addition and convolution multiplication.
    This packages the additive group, associativity, and both distributive
    laws already established independently above. -/
def quotientConvolutionNonUnitalRing
    {G : RelaticaGrading} [DecidableEq G.Grade]
    (A : RelaticaGradedAlgebraicFamily G) :
    RelaticaNonUnitalRing (QuotientCarrier A) where
  additive := quotientAdditiveGroup A
  mul := quotientMul A
  mul_assoc := quotientMul_assoc A
  mul_add_distrib_left := quotientMul_add_distrib_left A
  mul_add_distrib_right := quotientMul_add_distrib_right A

/-- Package the semantic quotient convolution algebra as a unital ring.
    The inherited non-unital ring laws are reused unchanged; the identity
    and its two-sided laws are supplied by the quotient lifting theorems. -/
def quotientConvolutionUnitalRing
    {G : RelaticaUnitalGrading}
    [DecidableEq G.toRelaticaGrading.Grade]
    (A : RelaticaUnitalGradedAlgebraicFamily G) :
    RelaticaUnitalRing
      (QuotientCarrier A.toRelaticaGradedAlgebraicFamily) where
  toRelaticaNonUnitalRing :=
    quotientConvolutionNonUnitalRing A.toRelaticaGradedAlgebraicFamily
  one := quotientUnitalOne A
  one_mul := quotientMul_unitalOne_left A
  mul_one := quotientMul_unitalOne_right A

end RelaticaGradedDirectSum


end Relatica
