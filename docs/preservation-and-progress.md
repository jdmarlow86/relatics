# Preservation and Progress for the Executable Subset

**Status:** Formal specification draft with a proved substitution lemma and a preservation theorem under explicit semantic assumptions. Progress is stated conditionally; the implementation is not yet a verified realization of the entire specification.

This document formalizes a deliberately small fragment of Relatica's executable expression language. It is not a proof about the whole Relatica framework, nor does it establish consistency or completeness of the wider type system.

## 1. Scope and design boundary

The fragment contains:

- finite, typed quantity literals and variables;
- addition, subtraction, multiplication, and division where a unique signature rule exists;
- unary functions declared in the signature;
- Attempt, which converts a declared computation failure into a typed Result;
- MatchResult, which inspects a result and selects a success or failure branch.

The proof treats quantity kinds as nominal semantic types whose dimensions are checked against the signature. A quantity type is written \(Q=(k,d)\), where \(k\) is a declared kind and \(d\) its dimension vector.

The result type is:

\[
\operatorname{Result}(Q,F)
\]

where \(F\subseteq\mathcal E_\Sigma\) is a finite set of failure kinds declared in signature \(\Sigma\).

**Deliberate restriction:** this first proof covers result branches whose common branch type is a quantity type. Nested Result values, effect subtyping, polymorphism, mutable state, and general user-defined binders are outside this proof fragment.

The mathematical semantics is specified independently of Python exceptions. The Python evaluator is an implementation candidate to be checked against these rules, not the definition of the language.

## 2. Syntax

Let \(x\) range over variables, \(f\) over declared functions, \(op\) over declared binary operators, and \(c\) over finite real constants.

\[
\begin{aligned}
e ::= {}& c:Q \mid x \mid e+e \mid e-e \mid e\times e \mid e/e\\
       &\mid f(e) \mid \operatorname{Attempt}(e)\\
       &\mid \operatorname{Match}(e,x.e,\{f_i\mapsto e_i\},e_d?)
\end{aligned}
\]

The success variable \(x\) is bound only in the success branch \(x.e\). It is not bound in the scrutinee, failure branches, or default branch.

Runtime result values are:

\[
r ::= \operatorname{Success}(v:Q)
\mid \operatorname{Failure}(f,d)
\]

where \(f\in F\) and \(d\) is diagnostic data. Diagnostics are not used to select handlers in this first fragment; handlers are selected by failure kind.

A quantity value is a finite typed literal \(v=c:Q\).

## 3. Signatures and effects

A well-formed signature \(\Sigma\) contains:

1. a registry of quantity kinds and their dimensions;
2. a registry \(\mathcal E_\Sigma\) of failure kinds;
3. unique operator rules;
4. unique function rules.

An operator rule has the form:

\[
op:Q_1\times Q_2\longrightarrow Q_3\;!\;F_{op}
\]

A function rule has the form:

\[
f:Q_1\longrightarrow Q_2\;!\;F_f
\]

with \(F_{op},F_f\subseteq\mathcal E_\Sigma\).

For expressions, effects are computed compositionally:

\[
\begin{aligned}
\operatorname{Eff}_\Sigma(c:Q)&=\varnothing\\
\operatorname{Eff}_\Sigma(x)&=\varnothing\\
\operatorname{Eff}_\Sigma(e_1\ op\ e_2)
 &=\operatorname{Eff}_\Sigma(e_1)\cup
   \operatorname{Eff}_\Sigma(e_2)\cup F_{op}\\
\operatorname{Eff}_\Sigma(f(e))
 &=\operatorname{Eff}_\Sigma(e)\cup F_f
\end{aligned}
\]

The effect set of an Attempt expression is locally handled by that constructor. This draft does not yet define general effect propagation through nested result-producing expressions; such nesting is excluded from the proof fragment.

For every primitive operation, its semantic implementation must satisfy its signature contract:

- on success, it returns a value of the declared result type;
- on declared failure, it returns only a failure kind listed in that rule's effect set;
- it does not produce an undeclared language-level failure.

This contract is an assumption of the metatheory and a separate implementation-conformance obligation.

## 4. Static typing

Typing contexts \(\Gamma\) map variables to quantity types. The judgment is:

\[
\Gamma\vdash_\Sigma e:T
\]

where \(T\) is either a quantity type \(Q\) or a result type.

### Variables and literals

\[
\frac{\Gamma(x)=Q}{\Gamma\vdash_\Sigma x:Q}
\quad(\textsc{T-Var})
\]

\[
\frac{\operatorname{Finite}(c)\quad Q\in\Sigma}
{\Gamma\vdash_\Sigma c:Q}
\quad(\textsc{T-Lit})
\]

The literal's declared kind must have exactly the dimension recorded in \(\Sigma\).

### Operators and functions

For a unique rule \(op:Q_1\times Q_2\to Q_3\;!\;F\):

\[
\frac{
\Gamma\vdash_\Sigma e_1:Q_1\quad
\Gamma\vdash_\Sigma e_2:Q_2
}{
\Gamma\vdash_\Sigma e_1\ op\ e_2:Q_3
}
\quad(\textsc{T-Op})
\]

For a unique rule \(f:Q_1\to Q_2\;!\;F\):

\[
\frac{
\Gamma\vdash_\Sigma e:Q_1
}{
\Gamma\vdash_\Sigma f(e):Q_2
}
\quad(\textsc{T-Fun})
\]

The rule's effect set is used by \(\operatorname{Eff}_\Sigma\), even though the ordinary quantity result type remains \(Q_3\) or \(Q_2\).

### Attempt

\[
\frac{
\Gamma\vdash_\Sigma e:Q
}{
\Gamma\vdash_\Sigma
\operatorname{Attempt}(e):
\operatorname{Result}(Q,\operatorname{Eff}_\Sigma(e))
}
\quad(\textsc{T-Attempt})
\]

### Result values

\[
\frac{\Gamma\vdash_\Sigma v:Q}
{\Gamma\vdash_\Sigma\operatorname{Success}(v):
\operatorname{Result}(Q,F)}
\quad(\textsc{T-Success})
\]

\[
\frac{f\in F\subseteq\mathcal E_\Sigma}
{\Gamma\vdash_\Sigma\operatorname{Failure}(f,d):
\operatorname{Result}(Q,F)}
\quad(\textsc{T-Failure})
\]

### MatchResult

Suppose the scrutinee has type \(\operatorname{Result}(Q,F)\). Let \(H\subseteq F\) be the explicitly handled failure kinds. Matching is exhaustive when either \(H=F\), or a default branch is supplied.

\[
\frac{
\begin{gathered}
\Gamma\vdash_\Sigma r:\operatorname{Result}(Q,F)\\
\Gamma,x:Q\vdash_\Sigma e_s:T\\
\forall f\in H.\;\Gamma\vdash_\Sigma e_f:T\\
\big(H=F\ \lor\ \Gamma\vdash_\Sigma e_d:T\big)
\end{gathered}
}{
\Gamma\vdash_\Sigma
\operatorname{Match}(r,x.e_s,\{f\mapsto e_f\}_{f\in H},e_d?):
T
}
\quad(\textsc{T-Match})
\]

For this first proof, \(T\) is restricted to a quantity type. Duplicate handlers and handlers for \(f\notin F\) are rejected as malformed syntax.

## 5. Substitution

Substitution \(e[v/x]\) replaces free occurrences of \(x\) by the closed quantity value \(v\). The only binder in this fragment is the success binder of MatchResult.

The substitution operation:
- substitutes in a MatchResult scrutinee, failure branches, and default branch;
- does not substitute into its success branch when that match binds the same variable \(x\);
- otherwise substitutes into the success branch.

Because the substituted value is a closed literal, no free variable can be captured. A future language with open replacement expressions or additional binders must use full alpha-renaming-based capture-avoiding substitution.

### Lemma 1 — Quantity-value substitution

If:

\[
\Gamma,x:Q\vdash_\Sigma e:T
\qquad
\varnothing\vdash_\Sigma v:Q
\]

where \(v\) is a closed quantity value, then:

\[
\boxed{\Gamma\vdash_\Sigma e[v/x]:T}
\]

**Proof.** By structural induction on the derivation of \(\Gamma,x:Q\vdash_\Sigma e:T\).

- **Variable.** If \(e=x\), then \(e[v/x]=v\), which has type \(Q\) under the empty context and therefore under \(\Gamma\). If \(e=y\ne x\), its context assignment is unchanged.
- **Literal.** Substitution leaves the literal unchanged; its typing rule is unchanged.
- **Binary operator.** Apply the induction hypothesis to each operand. The same unique operator rule still applies, so the result type remains \(Q_3\).
- **Function application.** Apply the induction hypothesis to the argument. The same function rule yields the same output type.
- **Attempt.** The induction hypothesis preserves the operand's quantity type. The signature and its operator/function effect declarations are unchanged, so \(\operatorname{Eff}_\Sigma(e)\) is unchanged and the resulting Result type is unchanged.
- **MatchResult.** Apply the induction hypothesis to the scrutinee, every failure branch, and the default branch. For the success branch, if its binder is \(x\), substitution stops at that binder and its typing derivation remains valid. If its binder is a different variable, apply the induction hypothesis under the correspondingly extended context. Since \(v\) is closed, it introduces no free variable that could be captured by the nested binder. The common branch type \(T\) is therefore preserved.

These are all constructors in the fragment. \(\square\)



### Lemma 2 — Effect stability under quantity-value substitution

Under the hypotheses of Lemma 1:

\[
\operatorname{Eff}_\Sigma(e[v/x])=
\operatorname{Eff}_\Sigma(e)
\]

**Proof.** By structural induction on \(e\). A variable contributes the empty effect set whether it is \(x\) or another variable; a literal contributes the empty set. Each operator and function combines the effects of its immediate subexpressions with a fixed effect set from the unchanged signature rule, so the induction hypotheses give equality. Attempt and MatchResult preserve the effect sets of their recursively occurring expressions; the success binder case either stops substitution or applies the induction hypothesis under the nested context. Since \(v\) is a quantity value, it introduces no computation effects. \(\square\)

This lemma justifies the Attempt case of substitution: replacing a variable with a same-typed quantity value cannot change the Result failure set.

### Corollary 1 — Environment substitution

An environment \(\rho\) is well-typed for \(\Gamma\), written \(\rho\models_\Sigma\Gamma\), when every \(x:Q\in\Gamma\) is mapped to a closed quantity value of type \(Q\).

If \(\Gamma\vdash_\Sigma e:T\) and \(\rho\models_\Sigma\Gamma\), then simultaneous substitution of the environment values yields a closed expression of type \(T\).

**Proof.** Repeated application of Lemma 1, one variable at a time. \(\square\)

## 6. Operational semantics

The mathematical semantics uses a primitive outcome relation, independent of Python exceptions:

\[
\delta_\Sigma(op,v_1,v_2)
\in
\{\operatorname{Success}(v),\operatorname{Failure}(f,d)\}
\]

and similarly for declared functions. The signature contract requires successful values and failure kinds to agree with their declared rule.

Evaluation contexts impose deterministic left-to-right, call-by-value evaluation. They evaluate operator operands and function arguments, but do not enter an unselected MatchResult branch.

Write \(e\rightarrow e'\) for an ordinary computation step.

### Primitive computation

When operands are values and the primitive operation succeeds:

\[
\frac{\delta_\Sigma(op,v_1,v_2)=\operatorname{Success}(v)}
{v_1\ op\ v_2\rightarrow v}
\quad(\textsc{E-Op})
\]

Function application has the analogous rule.

A declared failure is not an ordinary quantity value. It propagates to the nearest enclosing Attempt:

\[
\frac{\delta_\Sigma(op,v_1,v_2)=\operatorname{Failure}(f,d)}
{\operatorname{Attempt}(E[v_1\ op\ v_2])
\rightarrow
\operatorname{Failure}(f,d)}
\quad(\textsc{E-Catch-Op})
\]

provided \(f\in\operatorname{Eff}_\Sigma(E[v_1\ op\ v_2])\). Function failures are handled analogously. Evaluation-context closure propagates the failure from the active left-to-right evaluation position; it does not evaluate later operands after a failure.

### Attempt success

\[
\frac{e\rightarrow^*v}
{\operatorname{Attempt}(e)\rightarrow^*
\operatorname{Success}(v)}
\quad(\textsc{E-Attempt-Success})
\]

This notation abbreviates the sequence of ordinary evaluation steps followed by wrapping the final quantity value.

### Match success

\[
\operatorname{Match}(\operatorname{Success}(v),x.e_s,H,e_d?)
\rightarrow e_s[v/x]
\quad(\textsc{E-Match-Success})
\]

### Match failure

If \(f\mapsto e_f\) is present:

\[
\operatorname{Match}(\operatorname{Failure}(f,d),x.e_s,H,e_d?)
\rightarrow e_f
\quad(\textsc{E-Match-Failure})
\]

Otherwise the exhaustive default branch is selected:

\[
\operatorname{Match}(\operatorname{Failure}(f,d),x.e_s,H,e_d)
\rightarrow e_d
\quad(\textsc{E-Match-Default})
\]

There is no transition that silently discards a declared failure. Static exhaustiveness guarantees that one of the failure rules applies.

## 7. Preservation

### Assumptions

The theorem depends on these explicit conditions:

**P1 — Signature well-formedness.** Every kind, operator rule, function rule, and failure reference is declared; applicable rules are unique.

**P2 — Primitive soundness.** Each primitive operator/function implementation obeys its signature contract: a successful result has the declared type, and any declared failure belongs to the rule's effect set.

**P3 — Finite-value discipline.** Every quantity value in the formal fragment is finite. If a finite-machine representation can overflow, the corresponding primitive rule must declare that failure and the semantics must return it as a declared outcome.

**P4 — Well-typed runtime environment.** For environment-based evaluation, \(\rho\models_\Sigma\Gamma\).

### Theorem 1 — Preservation

If:

\[
\Gamma\vdash_\Sigma e:T
\qquad\text{and}\qquad
e\rightarrow e'
\]

then:

\[
\boxed{\Gamma\vdash_\Sigma e':T}
\]

**Proof.** By induction on the derivation of \(e\rightarrow e'\), with inversion on the typing derivation for \(e\).

- **Operand congruence.** If the left or right operand steps, the induction hypothesis preserves that operand's type. The enclosing operator's premises remain satisfied, so T-Op reconstructs the same result type. The function-argument case is identical using T-Fun.
- **Primitive operator step.** By inversion, the expression was typed using the unique declared operator rule. By P2, a successful primitive result has exactly the rule's output quantity type. Therefore the reduct has the same type.
- **Primitive function step.** By inversion and P2, the returned quantity has the declared output type; the result type is preserved.
- **Attempt success/capture.** By inversion, the operand has quantity type \(Q\), and Attempt has type \(\operatorname{Result}(Q,F)\), with \(F=\operatorname{Eff}_\Sigma(e)\). A successful outcome is a value of type \(Q\), so T-Success gives the same result type. For a captured failure, P2 and the effect definition give \(f\in F\); T-Failure gives \(\operatorname{Result}(Q,F)\).
- **Match success.** By inversion of T-Match, the success branch has type \(T\) under \(\Gamma,x:Q\). The scrutinee's successful value has type \(Q\). Lemma 1 therefore gives \(\Gamma\vdash_\Sigma e_s[v/x]:T\).
- **Match failure/default.** By inversion of T-Match, every explicit handler and the default branch, when present, has the common type \(T\). The selected branch therefore has type \(T\).

No other reduction rules exist in the fragment. \(\square\)

### What the theorem establishes

Preservation says that evaluation does not change an expression's assigned type. It does not say that evaluation terminates, that every expression has a value, that a model is physically correct, or that the implementation conforms to the abstract semantics.

## 8. Progress

A conventional progress theorem says that a well-typed expression is either a value or can take a step. That statement is too strong for a language whose well-typed primitive operations may fail. For example, a well-typed division expression can have a zero denominator at runtime.

We therefore state an effect-aware theorem first, then derive ordinary progress for the effect-free subset.

### 8.1 Evaluation contexts and failure frontiers

Evaluation is left-to-right and call-by-value. The ordinary evaluation contexts are:

\[
E ::= [\,]\mid E\ op\ e\mid v\ op\ E\mid f(E)
\]

These contexts do not cross an Attempt boundary or enter an unselected MatchResult branch.

A primitive redex \(p\) is either \(op(v_1,v_2)\) or \(f(v)\). Its primitive outcome is supplied by \(\delta_\Sigma\).

Define a failure frontier \(e\Downarrow_{\mathrm{front}}(f,d)\) when:

\[
e=E[p]
\qquad
\delta_\Sigma(p)=\operatorname{Failure}(f,d)
\]

and \(E\) is the active evaluation context, containing no intervening Attempt. The signature contract entails that \(f\) belongs to the declared effect set of the primitive rule and hence to the expression's accumulated, unhandled effects at that frontier.

If the frontier is enclosed by an Attempt, the catch rule applies:

\[
\frac{
\delta_\Sigma(p)=\operatorname{Failure}(f,d)
}{
\operatorname{Attempt}(E[p])
\rightarrow
\operatorname{Failure}(f,d)
}
\quad(\textsc{E-Attempt-Failure})
\]

The enclosing ordinary evaluation contexts propagate this step outward. If there is no enclosing Attempt, the frontier is an explicit language-level failure outcome, not an undeclared evaluator defect. A later language-design decision may choose whether top-level evaluation exposes this outcome as a diagnostic or requires callers to use Attempt; this theorem does not silently turn it into a quantity value.

For success, once the operand expression reaches a quantity value \(v\):

\[
\operatorname{Attempt}(v)\rightarrow\operatorname{Success}(v)
\quad(\textsc{E-Attempt-Value})
\]

Ordinary congruence rules evaluate inside Attempt until either this rule or the failure-capture rule applies.

### 8.2 Canonical forms

**Lemma 3 — Quantity canonical forms.** If \(\varnothing\vdash_\Sigma v:Q\) and \(v\) is a value, then \(v\) is a finite typed quantity literal of type \(Q\).

**Lemma 4 — Result canonical forms.** If \(\varnothing\vdash_\Sigma r:\operatorname{Result}(Q,F)\) and \(r\) is a result value, then either:

\[
r=\operatorname{Success}(v),\quad \varnothing\vdash_\Sigma v:Q
\]

or:

\[
r=\operatorname{Failure}(f,d),\quad f\in F.
\]

**Proofs.** Immediate by inspection of the value grammar and inversion of the corresponding typing rules. \(\square\)

### 8.3 Theorem 2 — Effect-aware progress

Assume P1–P3 from Section 7 and that every declared primitive operation has a total outcome specification: for every correctly typed tuple of value arguments, \(\delta_\Sigma\) returns either a successful value of the declared output type or a declared failure from that rule's effect set.

If:

\[
\varnothing\vdash_\Sigma e:T
\]

then one of the following broad cases applies:

1. \(e\) is a final value;
2. there exists \(e'\) such that \(e\rightarrow e'\);
3. there exist \(f,d\) such that \(e\Downarrow_{\mathrm{front}}(f,d)\), with no enclosing Attempt available to capture that failure.

In particular, when a failure frontier occurs inside an enclosing Attempt, the failure-capture rule provides a valid next transition, so case 2 applies rather than case 3.

**Proof.** By induction on the typing derivation, with inversion on the final typing rule.

- **Literal.** A typed quantity literal is a value by definition; case 1.
- **Variable.** A closed expression cannot be a free variable, so this case is impossible.
- **Binary operator.** By inversion, both operands are closed and have the input types required by a unique operator rule. By the induction hypothesis, evaluate the left operand first. If it can step, the left congruence rule steps the whole expression. If it is a failure frontier, that declared failure is the current outcome; an enclosing Attempt, if present, captures it by E-Attempt-Failure. If the left operand is a value, apply the induction hypothesis to the right operand and use the right congruence rule when it steps. If both operands are values, totality of \(\delta_\Sigma\) gives either a correctly typed successful result, which steps by E-Op, or a declared failure frontier. Thus the operator is never stuck for an undeclared reason.
- **Function application.** By inversion, its argument has the declared input type. The induction hypothesis either supplies a step, a declared failure frontier, or a value. For a value argument, totality of the function outcome specification gives either a typed successful result step or a declared failure frontier.
- **Attempt.** Its operand has quantity type. By the induction hypothesis, the operand is a value, can step, or has a declared failure frontier. In the first case, E-Attempt-Value steps to Success. In the second, congruence steps the operand under Attempt. In the third, the failure-capture rule steps to Failure; the failure is admitted by the Attempt result effect set.
- **MatchResult.** By inversion, the scrutinee has type Result(Q,F). If it can step, the scrutinee congruence rule steps the whole match. A closed well-typed scrutinee cannot be a variable. If it is a result value, Lemma 4 gives either Success(v) with v:Q, or Failure(f,d) with f in F. In the success case, the success rule steps by substitution; Lemma 1 ensures the selected branch has the match's result type. In the failure case, exhaustiveness in T-Match guarantees either an explicit handler for f or a default branch, so the corresponding match rule steps.
- **Result values.** Success(v) and Failure(f,d) are final values by definition; case 1.

These cases exhaust the fragment's expression constructors. A failure frontier without an enclosing Attempt is an explicitly declared computation outcome; it is not an unexplained stuck state. \(\square\)

### 8.4 Corollary 2 — Ordinary progress for effect-free expressions

If:

\[
\varnothing\vdash_\Sigma e:Q
\qquad\text{and}\qquad
\operatorname{Eff}_\Sigma(e)=\varnothing
\]

then either \(e\) is a quantity value or there exists \(e'\) such that:

\[
e\rightarrow e'.
\]

**Proof.** Apply Theorem 2. A failure frontier is impossible because primitive soundness requires every primitive failure to belong to its declared effect set, while the expression's accumulated effect set is empty. The remaining cases are a value or a step. \(\square\)

### 8.5 Type safety for the restricted fragment

The preservation theorem (Theorem 1) and effect-aware progress theorem (Theorem 2) together establish the following restricted type-safety property:

- evaluation preserves the assigned type at every ordinary transition;
- a closed, well-typed expression does not become stuck due to a missing typing rule, impossible branch, or undeclared primitive failure;
- a declared failure is either captured by an enclosing Attempt and represented as a typed Failure result, or exposed as an explicit failure outcome at the evaluation boundary.

This is not a termination theorem. It also does not establish Python implementation conformance or cover constructs excluded from the fragment.

## 9. Prototype conformance gaps

The current repository implementation is a finite experiment, and several gaps must remain visible:

1. The Python evaluator captures failures by catching EvaluationError; the formal semantics uses direct primitive outcome values.
2. Division rules declare DivisionByZero and NonFiniteResult, but not every arithmetic rule currently declares finite-representation failure. A multiplication/addition overflow can therefore escape Attempt as an undeclared failure.
3. Function rules declare NonFiniteResult, while arbitrary runtime function exceptions are not yet mapped to a signature-declared failure.
4. The current AST's infer_type return annotation is quantity-only even though MatchResult can structurally return the type of its branches; the proof fragment deliberately restricts match branches to a common quantity type.
5. Nested Result values and their effect propagation are not specified here.
6. step_checked compares inferred types after a step. This is a useful executable assertion, not a proof of Theorem 1.
7. No mechanized proof assistant verification has been performed.

These are implementation and specification tasks, not reasons to weaken the theorem's assumptions.

## 10. Next obligations

- [ ] Align every primitive rule's declared effects with its actual finite-runtime behavior.
- [ ] Specify direct result-producing semantics in the interpreter, without exception-mediated capture.
- [ ] Make the AST typing API distinguish quantity types from result types explicitly.
- [x] State and prove effect-aware progress for the closed, well-typed fragment; derive ordinary progress for the effect-free quantity subset.
- [ ] Add executable conformance tests for each formal reduction rule.
- [ ] Consider mechanizing the metatheory in Lean, Coq, or another proof assistant only after the definitions stabilize.

**Current conclusion:** the closed quantity-value substitution lemma, conditional preservation theorem, and effect-aware progress theorem are documented as paper proofs for the stated fragment and assumptions. Ordinary progress follows for the effect-free quantity subset. The Python prototype is not yet certified as an implementation of this semantics.
