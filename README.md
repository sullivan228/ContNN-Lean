# ContNN-Lean

**Article:** [Neural networks in contact geometry — arXiv version 1](ContNN.pdf)

Mark Lowell, Kevin Sackel, and Michael Sullivan.

This repository contains the Lean 4 formalization of Theorem 1.1, the universal approximation theorem for contact neural networks. The main formal theorem is `ContactNN.paperTheorem`. It establishes uniform C^r approximation on compact subsets of Euclidean space for smooth coorientation-preserving contactomorphisms, including the restricted one-hidden-unit architecture, and the converse.

## Formal proof and reproduction

- [Complete standalone Lean source](ContNNPaper.lean)
- [Reproducible Lean project](ContNN-Paper.zip)

The ZIP contains all Lean modules, pinned dependencies, verification script, checksums, and reference outputs. It does not contain the earlier manuscript. Download the ZIP, unzip it, open the extracted ContNN-Paper directory in a terminal with Lean installed through elan, and run:

```bash
bash verify.sh --all
```

The package pins Lean 4.24.0 and Mathlib 4.24.0. The first run requires access to the dependency repositories and Mathlib cache. The verification script checks the package integrity, compiles the modular source, checks the standalone proof, prints the theorem and its axioms, and audits definitions and Mathlib inputs.

## Independent verification

On December 27, 2026, an author reproduced the Lean verification on a Mac. The main theorem and audited results depend on the three standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` reported.

- [Full verification log](verification.log)
- [Main theorem and axioms](local-check.txt)
- [Standalone proof output](local-single.txt)
- [Definitions and theorem audit](local-audit.txt)
- [Mathlib inputs](local-inputs.txt)

The logs record the original run, which included integrity checks of the earlier manuscript. The public ZIP omits that manuscript and its listing-comparison script, and has revised packaging checksums. The Lean sources, pinned dependencies and all four reference outputs are unchanged (byte-for-byte); the public archive was checked for integrity and equivalence of source files, not freshly compiled at preparation. Readers can repeat the complete Lean check with the command above.

Public ZIP SHA-256: `6a07d5e654fb2c98a07f4f22e2e3692f0782afe57644435dabb33597d5446c20`.

## Mathematical correspondence

An author confirmed the following correspondence checks between the formal theorem and the mathematical statement:

- **H1 — Spaces and hypotheses:** Euclidean phase space, positive integers n and r, nonaffine C^(r+1) activation, smooth target diffeomorphisms and C^r network diffeomorphisms.
- **H2 — Contact condition:** Pullback of the standard contact form is a positive multiple of that form.
- **H3 — Network architecture:** General layers, scalar networks, finite compositions and the two restricted width-one layer types agree with the definitions in the article.
- **H4 — Approximation:** The formal theorem uses a common strict uniform error bound for values and all coordinate derivatives up to order r on bounded sets, equivalently on compact sets in finite-dimensional Euclidean space. It proves both directions, for both architectures.

The conventional proof is not automatically certified by the formal theorem. For definitions, see the audit and the Lean-proof section of the article.
