# Relatica

**An exploratory universal mathematical-language project.**

Relatica investigates a unified formal language in which **entities (E), relations (R), and transformations (T)** are co-fundamental. Its intended scope is universal: mathematical structures, physical reality, and complex or computational systems.

> What if mathematics described not only what things are, but what they can become through their relationships?

## Research library

This repository includes a responsive, searchable document-library website and its Markdown source documents.

- [Open the Relatica research library](https://jdmarlow86.github.io/relatics/)
- [Project charter](docs/charter.md)
- [Unified foundations](docs/foundations.md)
- [Grammar and syntax](docs/grammar.md)
- [Provisional axioms](docs/axioms.md)
- [States and configurations](docs/configurations.md)
- [Configuration composition](docs/composition.md)
- [Interface evolution and tests](docs/interface-evolution-tests.md)
- [Executable reference model](docs/reference-model.md)
- [Formal type system](docs/type-system.md)
- [Research roadmap](docs/roadmap.md)
- [Theoretical roadmap](docs/theoretical-roadmap.md)
- [Graded algebra and quotient proofs](docs/graded-algebra.md)

## Current status

**Research status — multiple tracks at different maturity levels.** The conceptual language, type architecture, configuration composition, and evaluator work remain research and implementation tracks with their own stated proof limitations. Separately, the graded-algebra development now contains Lean-checked results establishing finite convolution associativity and both distributive laws, together with associativity and both distributive laws on the semantic quotient. These results are packaged as a non-unital ring for general graded families. An optional unital grading and unital homogeneous-family extension now support a proved finite-support identity, its lift to the semantic quotient, and a unital ring construction. Multiplicative commutativity and field structure are not claimed. The exact assumptions, theorem statements, and proof boundaries are documented in [Graded Algebra & Quotient Proofs](docs/graded-algebra.md).

## Website deployment

The site is a static HTML/CSS/JavaScript application and can be hosted with GitHub Pages:

1. Open the repository's **Settings → Pages**.
2. Under **Build and deployment**, choose **Deploy from a branch**.
3. Select **main** and the **/ (root)** folder, then save.
4. Wait for the Pages deployment to complete.

The published site URL is expected to be https://jdmarlow86.github.io/relatics/ once Pages is enabled.

## Repository structure

```text
/
├── index.html
├── assets/
│   ├── app.js
│   └── style.css
├── docs/
│   ├── charter.md
│   ├── foundations.md
│   ├── grammar.md
│   ├── axioms.md
│   ├── configurations.md
│   ├── type-system.md
│   └── roadmap.md
└── README.md
```

## Research principles

1. Define every symbol and operator precisely.
2. Separate syntax, typing, semantics, and inference.
3. Treat axioms as provisional until formally tested.
4. Compare new constructs with established mathematics.
5. Demonstrate any claimed advantage with reproducible examples.

Relatica is an open research project. Contributions, criticism, and formal counterexamples are welcome.
