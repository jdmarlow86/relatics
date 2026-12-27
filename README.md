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

## Current status

**Version 0.3 — configuration composition proposal.** The project now includes a proposed contextual, many-sorted type architecture, with signatures, contexts, models, typed relation profiles, transformations, and configurations. These remain provisional and have not yet been verified as a consistent or novel type theory. The current work adds typed, interface-dependent configuration composition and an initial executable finite-graph reference model. The prototype is deliberately limited and its tests are examples, not proofs of general laws.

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
