# Graded Algebra, Finite Convolution, and Quotient Multiplication

**Status: completed Lean-checked results**  
**Primary implementation:** `Relatica/Semantics.lean`  
**Verification:** GitHub Actions — `Relatica Lean proofs` and `Relatica Python tests` both completed successfully for the documentation baseline commit `ce9165b5822c3414daaa98bffd66d6b4e6a8afcc`.

This document records the completed formal results in the graded-algebra development. It distinguishes unconditional theorems from conditional quotient-lifting lemmas. A theorem is described as established only when its Lean declaration proves the stated result from the assumptions shown in its type.

## 1. Mathematical setting

Let \\(G\\) be a grading structure. Its grades have an associative multiplication
\[
  (a \cdot b) \cdot c = a \cdot (b \cdot c).
\]
A graded algebraic family assigns a carrier \\(A_g\\) to each grade \\(g\\in G\\), together with grade-indexed zero, addition, and multiplication operations. Multiplication has the grade-respecting form
\[
  A_a \\times A_b \\longrightarrow A_{a\\cdot b}.
\]

The family interface records the algebraic laws needed by the constructions, including additive laws within each fiber, associativity of homogeneous multiplication with the required grade transport, and distributivity of multiplication over finite additive folds. The formal development deliberately keeps the fiberwise family distinct from the direct sum: addition in one fiber alone does not yet provide addition across arbitrary grades.

The direct-sum construction represents a finitely supported family of homogeneous components. Its support is finite; projection at a grade returns that component, and projections outside support are zero. This makes product support finite and allows products to be defined by finite sums rather than unrestricted infinite summation.

## 2. Direct-sum construction

For finitely supported graded elements \\(x\\) and \\(y\\), the product support is the finite set of grades that can be written as \\(a\\cdot b\\), where \\(a\\) is in the support of (x) and \\(b\\) is in the support of (y).

For an output grade \\(g\\), the contributing pairs are
\[
  P_g(x,y)=\{(a,b)\mid a\in\operatorname{supp}(x),
  b\in\operatorname{supp}(y),\ a\cdot b=g\}.
\]
The homogeneous component of convolution is the finite additive fold of the corresponding products:
\[
  (x*y)_g=\sum_{(a,b)\in P_g(x,y)} x_a\,y_b.
\]
The implementation uses explicit finite sets and list folds. The zero seed is part of the definition, and every summand is transported into the exact output fiber using the grade equality carried by the support witness.

This representation avoids assuming that the grading is finite. Only the support of each input and the resulting product support need to be finite.

## 3. Finite-fold foundations

The associativity proof depends on general finite-fold results, proved before they are applied to convolution.

### Permutation invariance

`foldl_add_adjacent_swap` proves that swapping two adjacent contributions does not change an additive fold. The proof uses associativity to regroup the accumulator and commutativity to exchange the two contributions.

`foldl_add_perm` lifts adjacent-swap invariance to arbitrary list permutations by induction over the list-permutation relation. Thus an additive fold depends on the multiset of contributions, not the order in which a finite support was enumerated.

### Zero-term elimination and finite extensibility

`foldl_add_zero_terms` proves that folding a list whose contributions are all zero leaves the accumulator unchanged.

`foldl_add_append_zero_terms` extends this to a finite suffix of zero-valued terms.

`foldl_add_perm_append_zero_terms` combines permutation invariance with zero-suffix elimination.

`foldl_add_extensible` gives the symmetric, two-sided form: two finite enumerations may differ by a permutation of their shared contributions and may each contain their own finite extension of zero-valued terms, yet their zero-seeded additive folds agree.

These results justify changing finite support certificates without changing the represented algebraic value.

### Flattening nested finite sums

`foldl_add_flatMap` and `foldl_add_zeroSeed_flatMap` establish the fold/flattening bridge. In particular, independently zero-seeded inner folds can be combined into an outer fold and compared with the fold over the flattened list. The latter theorem is the exact mechanism used by the left- and right-associated convolution component proofs.

## 4. Finite convolution: common triple indexing

For three finitely supported inputs \\(x,y,z\\), both parenthesizations enumerate the same mathematical triples \\((a,b,c)\\) satisfying
\[
  a\in\operatorname{supp}(x),\quad
  b\in\operatorname{supp}(y),\quad
  c\in\operatorname{supp}(z),\quad
  \\(a\\cdot b\\)\cdot c=g.
\]
Associativity of grade multiplication identifies this condition with
\\(a\\cdot(b\\cdot c)=g\\).

The implementation constructs two explicit finite lists:

- `convolutionTriplesLeftFlattenedList`: outer pairs from the left-parenthesized product, followed by the corresponding left slices.
- `convolutionTriplesRightFlattenedList`: outer pairs from the right-parenthesized product, followed by the corresponding right slices.

The following results establish that these are faithful enumerations of one common triple relation:

- `mem_convolutionTriplesLeftFlattenedList_iff_mem_triples` and `mem_convolutionTriplesRightFlattenedList_iff_mem_triples`: membership in either flattened list is equivalent to membership in the common triple relation.
- `convolutionTriplesLeftFlattenedList_nodup` and `convolutionTriplesRightFlattenedList_nodup`: each enumeration contains no duplicate triples. The proofs combine duplicate-free outer pair lists, duplicate-free inner slices, and pairwise disjointness of distinct slices.
- `convolutionTriplesFlattenedLists_toFinset_eq`: both lists have exactly the same finite support.
- `convolutionTriplesFlattenedLists_perm`: because both lists are duplicate-free and have equal finite support, they are permutations of one another.

Consequently, `convolutionTriplesFlattenedLists_foldl_add_eq` proves equality of additive folds for any common triple-contribution function and any common seed.

## 5. Matching the algebraic summands

Equality of the index sets alone is not enough: the two parenthesizations must also contribute the same value for each triple.

`homogeneousProduct_assoc` proves the pointwise identity. It is the family multiplication-associativity law, with the necessary cast along the grading associativity equality:
\[
  (x_a y_b)z_c = x_a(y_b z_c).
\]

The left and right slice lemmas,
`convolutionTriplesLeftHomogeneousSummand_eq_slice` and
`convolutionTriplesRightHomogeneousSummand_eq_slice`, show that locally computed slice contributions agree with the corresponding globally indexed homogeneous triple summands. Grade equalities supplied by the inner and outer support witnesses determine the transports; proof irrelevance aligns the resulting proofs of the same grade equality.

The component-fold bridge is then established by:

- `convolutionComponent_left_eq_flattened_homogeneous_fold`
- `convolutionComponent_right_eq_flattened_homogeneous_fold`

Each theorem rewrites its nested convolution component into a fold over its flattened triple list. The proof uses the slice-transport identities and `foldl_add_zeroSeed_flatMap`.

Finally, `convolutionTriplesFlattenedLists_homogeneous_fold_eq` combines the permutation result with `homogeneousProduct_assoc`. The index order can be changed because the lists are permutations; the summands can be changed because they are pointwise equal after the prescribed grade transport.

## 6. Associativity of finite convolution

### Common output support

`convolution_productSupport_assoc` proves
\[
  \operatorname{support}((x*y)*z)
  =\operatorname{support}(x*(y*z)).
\]
The proof expands membership in each finite product support, extracts the witnessing grades, and uses associativity of grade multiplication to construct the witness on the other side.

### Equality at every homogeneous component

`convolutionComponent_assoc` proves
\[
  ((x*y)*z)_g=(x*(y*z))_g
\]
for every output grade \\(g\\). Its proof chain is explicit:

1. Rewrite the left component as its left flattened homogeneous fold.
2. Replace its transported summands with the canonical left-associated homogeneous products.
3. Use `convolutionTriplesFlattenedLists_homogeneous_fold_eq` to move to the right enumeration and right-associated products.
4. Rewrite the right summands using the right flattened-fold theorem.

### Direct-sum equality

`convolution_assoc` packages componentwise equality into the direct-sum equivalence:
\[
  \boxed{\operatorname{Equivalent}((x*y)*z,\ x*(y*z)).}
\]
The proof is pointwise in the grade and invokes `convolutionComponent_assoc`. This is a completed theorem, not a finite example or an informal argument.

## 7. Semantic quotient multiplication

The semantic quotient identifies direct-sum representatives under the established equivalence relation. Quotient addition and multiplication are defined on equivalence classes, with compatibility proofs ensuring that changing representatives does not change the quotient result.

The theorem `quotientMul_assoc_of_convolution_assoc` is the general quotient-lifting step: if representative-level convolution is associative up to direct-sum equivalence, then the induced quotient multiplication is associative. Its proof performs quotient induction on the three arguments and closes the representative equality with `Quotient.sound`.

The unconditional theorem for the implemented construction is:

\[
  \boxed{(a\,\overline{*}\,b)\,\overline{*}\,c
  =a\,\overline{*}\,(b\,\overline{*}\,c).}
\]

Its Lean declaration is `quotientMul_assoc`. It instantiates the quotient-lifting theorem with the completed `convolution_assoc` proof. Thus associativity has been established at both representative and semantic-quotient levels.

## 8. Quotient distributivity: exact proof status

Two additional theorems are present:

- `quotientMul_add_distrib_left_of_convolution_distrib`
- `quotientMul_add_distrib_right_of_convolution_distrib`

They prove that left- or right-distributivity of representative-level convolution descends to the semantic quotient. Each is conditional on the corresponding representative-level distributivity hypothesis.

**These lemmas do not prove representative-level convolution distributivity.** They are quotient-lifting bridges only. Accordingly, this document does not claim that quotient multiplication is distributive, or that the quotient has been proved to be a ring. The representative-level distributivity proof remains a separate obligation.

## 9. Verified theorem inventory

| Area | Completed Lean results |
|---|---|
| Finite folds | `foldl_add_adjacent_swap`, `foldl_add_perm` |
| Zero extensions | `foldl_add_zero_terms`, `foldl_add_append_zero_terms`, `foldl_add_perm_append_zero_terms`, `foldl_add_extensible` |
| Nested folds | `foldl_add_flatMap`, `foldl_add_zeroSeed_flatMap` |
| Triple enumeration | Left/right membership equivalences, slice uniqueness, flattened-list `Nodup` |
| Common finite index set | `convolutionTriplesFlattenedLists_toFinset_eq`, `convolutionTriplesFlattenedLists_perm` |
| Homogeneous products | `homogeneousProduct_assoc` |
| Component bridge | Left/right component-to-flattened-homogeneous-fold theorems |
| Finite convolution | `convolution_productSupport_assoc`, `convolutionComponent_assoc`, `convolution_assoc` |
| Quotient multiplication | `quotientMul_assoc_of_convolution_assoc`, `quotientMul_assoc` |
| Conditional quotient bridges | Left/right quotient distributivity lifting lemmas; hypotheses remain explicit |

The authoritative statements and proof terms are in [`Relatica/Semantics.lean`](../Relatica/Semantics.lean). The Lean kernel checks the declarations as part of the repository's Lean CI workflow.

## 10. Scope and limitations

The results above establish associativity of finite convolution and of the induced semantic quotient multiplication under the graded-family and grading assumptions encoded in the Lean definitions.

They do **not** by themselves establish:

- representative-level distributivity of convolution;
- a complete ring or field structure on the semantic quotient;
- a universal algebraic structure for every possible Relatica domain;
- empirical or physical adequacy of the broader Relatica framework.

Those claims require their own definitions, assumptions, and proofs. The present page records only the completed theorems listed above.
