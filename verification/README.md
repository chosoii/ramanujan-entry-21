# Verification record

Local checks on 29 December 2026, Linux x86-64.

- The Lean toolchain came from the official 4.19.0 Linux release. The pinned Mathlib commit is c44e0c8ee63ca166450922a373c7409c5d26b00b. The remaining versions come from its Lake manifest.
- Git HTTPS certificate verification failed in this environment. The local build used source archives and Lake path overrides for the pinned packages. Mathlib oleans came from its cache. The ProofWidgets v0.0.57 release archive supplied the widget assets. The local cache bootstrap skipped the network widget-fetch step. No theorem or proof was replaced.
- lake-build.txt records the successful project build and subsequent rebuild after adding the rational example module. The original 14 modules were additionally recompiled to a fresh temporary directory with warnings treated as errors. The final project has 15 modules. The committed workflow for a network checkout has not run on GitHub.
- Audit.lean requests the dependencies of every named theorem. The audit script checks coverage and permits only propext, Classical.choice and Quot.sound. These are ordinary Lean foundations. It rejects missing reports and placeholder declarations. No extra axioms were present.
- The independent Python script evaluates the stage coefficients, moments and binomial averages with rational arithmetic. It tests 156 combinations of n, p and degree and checks both example parameters.

Run the README commands to reproduce the checks rather than relying on these logs. The SHA-256 list covers sources and the accompanying research materials.
