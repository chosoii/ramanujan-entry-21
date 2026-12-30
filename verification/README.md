# Verification record

Local checks on 29 December 2026, Linux x86-64.

- The Lean toolchain came from the official 4.19.0 Linux release. The pinned Mathlib commit is c44e0c8ee63ca166450922a373c7409c5d26b00b. The remaining versions come from its Lake manifest.
- Git HTTPS certificate verification failed in this environment. The local build used source archives and Lake path overrides for the pinned packages. Mathlib oleans came from its cache. The ProofWidgets v0.0.57 release archive supplied the widget assets. The local cache bootstrap skipped the network widget-fetch step. No theorem or proof was replaced.
- [GitHub Actions](https://github.com/chosoii/ramanujan-entry-21/actions/workflows/lean.yml) has run. [This earlier run](https://github.com/chosoii/ramanujan-entry-21/actions/runs/52631995171) covers the original project only. Check the workflow at the relevant commit for remote status. lake-build.txt is an archived original build log.
- For this extension the pinned toolchain compiled the first 18 modules into a temporary directory with warnings as errors. Entire.lean was compiled separately with warnings as errors, followed by the aggregate import and audit. The updated clean.sh reproduces the complete sequence. The cache bootstrap used pinned archives and direct Lean paths. The network certificate limitation described above still applied.
- The optional mpmath check compares a degree-six complex polynomial evaluated by successive derivative factors with 1,250 weighted samples for each of 21 parameter pairs. Its discrepancies are empirical and do not certify the infinite tails.
- Audit.lean requests the dependencies of every named theorem. The audit script checks coverage and permits only propext, Classical.choice and Quot.sound. These are ordinary Lean foundations. It rejects missing reports and placeholder declarations. No extra axioms were present.
- The independent Python script evaluates the stage coefficients, moments and binomial averages with rational arithmetic. It tests 156 combinations of n, p and degree and checks both example parameters.

Run the README commands to reproduce the checks rather than relying on these logs. The SHA-256 list covers sources and the accompanying research materials.
