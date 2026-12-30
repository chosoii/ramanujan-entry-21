#!/usr/bin/env bash
set -euo pipefail
# Invoke under lake env or set LEAN_PATH to a matching Mathlib installation.
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/Entry21"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for name in Base Log Test Stages Limit Radius Written Counter Main Uniform ComplexStage Derivatives Notation Continue Examples Weights Extension Normalization Entire PolynomialStep; do
  echo "Checking $name"
  lean -DwarningAsError=true -o "$out/Entry21/$name.olean" "Entry21/$name.lean"
done
lean -DwarningAsError=true -o "$out/Entry21.olean" Entry21.lean
lean -DwarningAsError=true Audit.lean
