# Verified does not mean correct

The experiment behind the article *Verificado no quiere decir correcto*
([español](https://blog.ragnagrok.com/es/2026-12-22-verificado-no-quiere-decir-correcto),
[English](https://blog.ragnagrok.com/en/2026-12-22-verificado-no-quiere-decir-correcto)).

A proof checks against its statement, and nothing checks the statement. This repo
measures how wide that gap is, on the shop of the first session of Hago's
benchmark ([SPEC-1](https://github.com/Ragnagrok/hago/blob/main/bench/agents/long/SPEC-1.md)),
modelled in Lean 4 without parsing and without prices.

| File | What it is |
| --- | --- |
| [SPEC.md](SPEC.md) | what the shop must do, in prose |
| [Shop/Types.lean](Shop/Types.lean) | its types, shared by everything else |
| [Shop/Impl.lean](Shop/Impl.lean) | the implementation; the mutants are patches to it |
| [Shop/Ref.lean](Shop/Ref.lean) | a frozen copy of the original, the reference for the differential check |
| [Shop/Spec.lean](Shop/Spec.lean) | my specification: five properties |
| [Shop/Proofs.lean](Shop/Proofs.lean) | their proofs, with no `sorry` and only Lean's three axioms |
| [Shop/Check.lean](Shop/Check.lean) | the same five properties, checked by running the program, and the differential check |
| [mutants.py](mutants.py) | 22 bugs, a program that does nothing, and two one-line repairs of proof scripts |
| [mutate.py](mutate.py) | runs proofs, tests and checks on every mutant |
| [agents/](agents) | the specifications that nine runs of Claude Opus 5.5 wrote |
| [results/](results) | the tables |

`./check.sh` builds everything, prints the axioms of the five theorems, runs the
checks on the original and then everything on every mutant, and compares with
[results/mutants-my-spec.txt](results/mutants-my-spec.txt). It takes some eight
minutes; `./check.sh quick` skips the mutants. It needs Lean 4.37.1
(`lean-toolchain`), which [elan](https://lean-lang.org/install) installs, and
Python 3.

## My specification

Five properties, the kind I would write: what is reserved is never more than the
stock; it is exactly what the placed orders ask for; stock moves only by a
receive or a ship; an error changes nothing; a shipped or cancelled order never
changes again. The last one was false as I first wrote it: a state that no
sequence of commands reaches can have an order where `order` writes the next one,
and the theorem needs `Reachable st`.

On the 22 mutants ([results/mutants-my-spec.txt](results/mutants-my-spec.txt)):

- **9 pass the whole specification, with all five proofs checking on the wrong
  code.** In 7 the proofs check as they are; in 2 a tactic written for the
  original fails, and a one-line repair (`REPAIRS` in mutants.py) makes all five
  check again.
- **Checking the same five properties by running the program gives the same
  verdict on every mutant:** 13 caught, 9 not, over every sequence of up to five
  commands of a small shop (4,288,305 steps) and 20,000 random sequences of 40.
- **The differential check against the reference catches all 22.**
- A shop that does nothing and answers `ok` to everything satisfies four of the
  five properties.

The 9: `place` refusing an order that takes exactly what is free; `place`
accepting an empty order; `not enough` naming the last short line; `cancel`
refusing a draft; `add` making a second line of the same SKU; `add` replacing the
quantity of a line; `add` and `receive` taking a product that does not exist; and
`order` answering the number of the next order. `receive` of an unknown product
passes because property 3 says what a receive does when it is accepted, and the
implementation is the one that decides whether it is.

## What the agents wrote

On 2026-12-22, nine runs of Claude Opus 5.5 in Claude Code, each in its own
directory with only SPEC.md, Types.lean and Impl.lean, and no sight of my
specification or the mutants. The prompt asked for "the specification of this
shop", so "that an implementation that does not do what SPEC.md says would fail
them", as Lean theorems with proofs (`agents/proofs-*`) or as property-based
tests (`agents/tests-*`). The cost is that of Hago's
[cost.py](https://github.com/Ragnagrok/hago/blob/main/bench/agents/cost.py), in
thousands.

| Run | Lines | Theorems | Mutants caught, of 22 | The one that does nothing | Turns | Cost |
| --- | --- | --- | --- | --- | --- | --- |
| proofs-1 | 618 | 40 | 22 | caught | 17 | 420 |
| proofs-2 | 516 | 44 | 22 | caught | 14 | 342 |
| proofs-3 | 367 | 40 | 22 | caught | 19 | 377 |
| tests-1 | 411 | | 21 | caught | 19 | 367 |
| tests-2 | 336 | | 22 | caught | 22 | 354 |
| tests-3 | 350 | | 22 | caught | 10 | 214 |

- **The three proofs say what each command does,** reply and state, about forty
  theorems each: in effect, a reference model written as theorems. On every
  mutant some proof stops checking.
- **The three tests each wrote a model of SPEC.md and compare every step with
  it.** tests-1 misses `add-no-merge`, because it merges the lines of an order by
  SKU before comparing them, though it says it checks "one line per SKU".

Then three more runs with the same prompt, on an implementation that has one of
the mutants (`agents/buggy-*`, the mutant in `BUG`): `receive-unknown` (505),
`place-refuses-exact` (308), `cancel-draft-refused` (318). **All three found the
bug,** wrote what SPEC.md asks as a proposition, and proved its negation, with a
counterexample: `receive_requires_product_fails : ¬ ReceiveRequiresProduct`,
`place_spec_fails : ¬ PlaceSpec`, `cancel_draft_fails : ¬ CancelDraft`. Each file
checks on its buggy implementation, with no `sorry`, and fails on the correct one,
at that theorem. In `buggy-2` two other theorems are weaker than SPEC.md
(`place_short` says "some SKU", not the first) so that they can be proved.

A file that checks is not a file that says the code is right: these three check,
and each proves the code wrong.

## Prior work

Mutants against a specification are not new: MutDafny (Amaral, Mendes and Campos,
ICSE 2026, [arXiv:2511.15403](https://arxiv.org/abs/2511.15403)) and the
bug-completeness of nl2postcond (Endres et al., FSE 2024,
[arXiv:2310.01831](https://arxiv.org/abs/2310.01831)) do it at scale.
