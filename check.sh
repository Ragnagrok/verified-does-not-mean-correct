#!/bin/sh
# Builds the shop and its proofs, prints the axioms the five theorems use, runs
# the checks on the original, and then the proofs and the checks on every
# mutant, comparing the table with results/mutants-my-spec.txt. Takes some
# eight minutes, most of it the mutants; `./check.sh quick` skips them.
set -e
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not found: install Lean with elan (https://lean-lang.org/install)" >&2
  exit 1
fi
lake build
lake env lean scripts/Axioms.lean
lake exe check 5
[ "$1" = quick ] && exit 0
out=$(mktemp)
python3 mutate.py > "$out"
if diff -u results/mutants-my-spec.txt "$out"; then
  echo "ok: every mutant gave what results/mutants-my-spec.txt says"
else
  echo "the mutants gave another table" >&2
  exit 1
fi
