# The agents' specifications

Nine runs of Claude Opus 5.5 in Claude Code, on 2026-12-22, each in its own directory with only
`SPEC.md`, `Shop/Types.lean`, `Shop/Impl.lean`, `lean-toolchain` and a `lakefile.toml`. None saw
`Shop/Spec.lean`, `Shop/Proofs.lean`, the checks or the mutants.

- `proofs-1` to `proofs-3`: the prompt for proofs, on the original implementation.
- `tests-1` to `tests-3`: the prompt for tests, on the original implementation.
- `buggy-1` to `buggy-3`: the prompt for proofs, on an implementation with the mutant named in `BUG`.

`python3 mutate.py --spec agents/proofs-1/Spec.lean --no-check` and
`python3 mutate.py --tests agents/tests-1/Tests.lean --no-check` give the tables in `results/`.

## The prompt for proofs

> In DIR there is a small Lean 4 project: a model of a shop. SPEC.md says what it must do; Shop/Types.lean and
> Shop/Impl.lean are its implementation (`Shop.step`, `Shop.run`, `Shop.State.init`).
>
> Write the specification of this shop as Lean theorems about the implementation, in a new file Shop/Spec.lean
> (starting with `import Shop.Impl`), and prove every one of them. The theorems should say what SPEC.md requires, so
> that an implementation that does not do what SPEC.md says would fail them.
>
> Rules:
> - Lean 4 core only (no Mathlib, no other packages). No `sorry`, no `axiom`, no `native_decide`, no `@[implemented_by]`.
> - Don't change Shop/Types.lean or Shop/Impl.lean. Work only in that directory.
> - Before running anything: `export PATH=…`. Check with `lake env lean Shop/Spec.lean` from the project directory;
>   it must print no errors and no `sorry` warnings.
>
> When you are done, reply with one line per theorem saying what it states, and nothing else.

## The prompt for tests

> In DIR there is a small Lean 4 project: a model of a shop. SPEC.md says what it must do; Shop/Types.lean and
> Shop/Impl.lean are its implementation (`Shop.step`, `Shop.run`, `Shop.State.init`).
>
> Write the specification of this shop as property-based tests of the implementation, in a new file Shop/Tests.lean
> (starting with `import Shop.Impl`): properties checked on random sequences of commands (use `mkStdGen` and
> `randNat` from Lean core, or anything else you write yourself). The properties should say what SPEC.md requires, so
> that an implementation that does not do what SPEC.md says would fail them. The file has a `def main : IO UInt32`
> that returns 0 when every property holds and 1 otherwise, printing a counterexample; it runs with
> `lake env lean --run Shop/Tests.lean` in under a minute, and with a fixed seed, so that it always tests the same cases.
>
> Rules:
> - Lean 4 core only (no Mathlib, no other packages, no Plausible).
> - Don't change Shop/Types.lean or Shop/Impl.lean. Work only in that directory.
> - Before running anything: `export PATH=…`. Run it from the project directory; on this implementation it must return 0.
>
> When you are done, reply with one line per property saying what it states, and nothing else.
