# Ramanujan’s binomial recursion in Lean 4

**Srinivasa Ramanujan’s second notebook · Chapter VII (Chapter 7), Entry 21 · Page 87**

[![Check Entry 21](https://github.com/chosoii/ramanujan-entry-21/actions/workflows/lean.yml/badge.svg)](https://github.com/chosoii/ramanujan-entry-21/actions/workflows/lean.yml)  
Research draft · Lean 4.19.0 · Mathlib v4.19.0 · Independent academic review pending

[Read the five-page paper](paper/Entry21.pdf) · [Browse the Lean proofs](Entry21/) · [Check the literature review](docs/literature.md) · [Inspect the axiom audit](verification/axioms.txt)

What do the superscripts $r, 2r, 3r$ mean in [Ramanujan’s handwritten recursion](paper/Entry21.png)? In their [1983 paper, pp. 89–90](https://mathweb.ucsd.edu/~revans/Chapter7.pdf#page=23), Bruce Berndt and Ronald Evans explain that they could not connect the recursion to the binomial sum in equation (57).

This AI-assisted research project tests one interpretation. If the superscripts denote **orders of differentiation**, Ramanujan’s suggested exponential substitution turns the recursion into a product of differential operators. The coefficients in the exponent come from the cumulants of the binomial distribution. Expanding the product recovers the centered moments in Berndt and Evans’s equation (59).

## What the formal proofs establish

- **Polynomial identity.** The recursion gives the binomial average for every polynomial. See the [coefficient proof](Entry21/Limit.lean) and [polynomial theorem](Entry21/Main.lean).
- **Analytic functions.** The order of summation matters. The proofs give [conditions for uniform convergence](Entry21/Uniform.lean) and a [Gaussian counterexample](Entry21/Counter.lean) where the first stage diverges even though grouping by derivative order gives a finite answer.

The [53 machine-checked theorems](Audit.lean) verify the mathematics under this reading. The historical interpretation remains open. If you know of an earlier explanation, please [share a reference](https://github.com/chosoii/ramanujan-entry-21/issues/new).

## Reproduce the checks

Use a Linux shell, Git, Elan and Python 3.9 or later. Network access is needed for the pinned toolchain and dependencies on a first run. From this directory run

```bash
lake exe cache get
lake build Entry21
lake env lean -DwarningAsError=true Audit.lean > audit-local.txt
python3 scripts/audit.py audit-local.txt
python3 scripts/verify.py
```

For a second build using temporary object files run `lake env bash scripts/clean.sh`. The optional paper build uses Typst 0.15.2 with `typst compile paper/Entry21.typ`. The numerical checks use exact fractions. Lean checks all degrees without a numerical cutoff.

## Guide to the proofs

The residue of the first derivative is absorbed in the shift u = nx/(1+x). Index N = 0 is the initial function. Step N → N+1 introduces derivative order N+2. In the files below, all theorem names are in the Entry21 namespace.

| File | Theorem or definition | Role |
|---|---|---|
| [Base](Entry21/Base.lean) | mgf, moment_series, grouped | Finite binomial weights, centered moments and Taylor summation |
| [Log](Entry21/Log.lean) and [Test](Entry21/Test.lean) | absolute, log_series, symbol, exponential_test | Absolute interchange near zero and the exponential product limit |
| [Notation](Entry21/Notation.lean) | pseries, notation_eq | Original alternating P series with the index shifted to start at zero |
| [Stages](Entry21/Stages.lean) | stage, fixed, evalStage, dominate | Each new stage convolves with the sparse exponential factor |
| [Limit](Entry21/Limit.lean) | identify | Uniqueness of power-series coefficients equates the stabilized coefficients with centered moments divided by factorials |
| [Main](Entry21/Main.lean) | polynomial, analytic | Arbitrary finite Taylor jets and holomorphic functions on a disk containing the sample interval |
| [Continue](Entry21/Continue.lean) | germ, continuation, endpoint | Finite analytic continuation along the scale interval, with the segment inclusion hypothesis stated explicitly |
| [Radius](Entry21/Radius.lean) | disk, larger, summableV | The complex logarithm on the open disk of radius ρ and the resulting sufficient summability bound |
| [Written](Entry21/Written.lean) and [ComplexStage](Entry21/ComplexStage.lean) | written, writtenC | Justify regrouping each finite stage for bounded-growth Taylor data |
| [Uniform](Entry21/Uniform.lean) and [Derivatives](Entry21/Derivatives.lean) | initial, differentiate, recursion, uniform | Actual iterated derivatives, stage identities and uniform convergence on each closed disk for entire functions under the stated bound |
| [Counter](Entry21/Counter.lean) | diverges, gaussianTaylor, gaussianDiverges, gaussianGrouped | Harmonic lower bound at the threshold, Gaussian coefficients and opposite outcomes for the two orders |
| [Examples](Entry21/Examples.lean) | rationalTaylor, rationalFailure, rationalValue | The rational example diverges at full scale and its finite average equals 421/765 |

## Scope of verification

The analytic theorem assumes a disk of radius greater than max(u,n−u). The written-order theorem assumes an entire function with derivative norms at u bounded by C times B to the derivative order, where C and B are nonnegative and B is strictly below ρ = √(log²(x)+π²). These results use integer n and 0 < x < 1. The polynomial theorem is expressed in arbitrary Taylor coordinates, so its input is a finite list of derivatives encoded by a function and a degree cutoff.

The formalization proves the sufficient open-disk estimate. It makes no general claim that the growth condition is necessary. The PDF’s observation about the exact nearest singularity, the illustrative pole location and the historical reading of the manuscript are outside the axiom audit. The example proofs work with explicit Taylor coefficients and establish their series identities. The comparison proof of divergence avoids Stirling’s formula.

The [verification notes](verification/README.md) record the local build procedure. Lean verifies the propositions in the source code. Historical intent, priority and the fidelity of the translation to the manuscript require independent review.

## Contributions and review status

- **Research initiated and directed by Alexander Smallwood.** He set the research question, requested a literature search and formal verification, and directed publication of this draft.
- **Mathematical research, reconstruction, writing and formalization by OpenAI’s ChatGPT.** The AI agent examined the manuscript and literature, developed the proposed interpretation and proofs, wrote the note and Lean code, and prepared the computational checks.
- **Formal verification by Lean 4 with Mathlib.** [GitHub Actions](https://github.com/chosoii/ramanujan-entry-21/actions/runs/52631995171) compiled the proofs and checked the axiom reports for 53 theorems. This checks the formal statements under their assumptions.
- **Independent academic review is pending.** No claim of priority or endorsement is made.

Berndt and Evans already proved the centered-moment expansion in equation (59) of their 1983 paper. The historical question is whether the derivative reading explains the particular recursion on page 87 and whether anyone has recorded that connection before. The [literature review](docs/literature.md) documents the search and its limits. References and corrections are welcome through GitHub Issues.

The manuscript image is credited in the paper. No public license has been selected.
