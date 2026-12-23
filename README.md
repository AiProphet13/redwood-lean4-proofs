# Redwood: Lean 4 proofs of key-change authority invariants and a total-variation bound

Two small Lean 4 files from a preprint draft ("Authority invariants for key migration").

| File | SHA-256 | Original (before the header edit) |
|---|---|---|
| `RedwoodAuthority.lean` | `8bc4d14ea6eed08e2cd03769a97359696671e6f799b39e7b8c4f9b130345449e` | `bab86abc5a6dafe625283dd3261323575127a047e2ab4f3539a08d9f74a3803b` |
| `RedwoodTV.lean` | `6403469f2e4931e3901f0ea4cb4367ae1077da812f831c00aa40f2ae4b553605` | `9c84b8c68bdf684062783d4ad8d888efda000480c65472ac3942b98daa1157d7` |

**Header edit.** The header comment of each file was edited for public release: the requester's name was replaced by the GitHub handle AiProphet13 and an internal draft marker was removed. No proof text changed. The second-kernel export of the edited files is byte-for-byte identical to the export of the originals, so the checked declarations are exactly the same. The hashes printed in the preprint PDF are the "Original" column.

## What they prove

- **RedwoodAuthority.lean** (core Lean 4, no Mathlib, 20 theorems): a CONDITIONAL theorem. If six named hypotheses hold, the authority invariant holds in every reachable state (`Redwood.preservation`). The hypotheses are the security content: nothing here shows a real system satisfies them. It also proves that each hypothesis is irredundant for this theorem (a system where only that one fails and the invariant breaks; not that every secure system needs it), a consistency example, a three-state toy where two-of-two blocks a takeover and "old key alone" allows one, and a deterministic form of the impossibility principle (`Redwood.no_complete_and_sound`).
- **RedwoodTV.lean** (Lean 4 with Mathlib, 5 theorems): for a randomised verifier, owner rejection probability + attacker acceptance probability is at least 1 - TV(p, q), and the bound is attained. With TV = 0 no verifier is both complete and sound. The argument is not new (the file cites Jin et al., arXiv:2611.25663, Proposition 1(b)); it says nothing about why TV would be 0 for a real system.

## Axioms

- **Authority: no axioms.** All 20 theorems print "does not depend on any axioms". The only `propext` in the module is in one auto-generated helper lemma, `Redwood.System.mk.injEq`, which none of the 20 theorems uses.
- **TV: the three standard Mathlib axioms** (`propext`, `Classical.choice`, `Quot.sound`) and nothing else.

## What was re-run on the edited files (2026-12-22)

| Check | Result |
|---|---|
| Authority, Lean 4.36.0-rc1 | exit 0, 0.6 s, 18 axiom printouts, all "no axioms" |
| Authority, Lean 4.35.0 | exit 0, 0.6 s, same |
| Authority in a second, independent kernel (nanoda) | "Checked 157 declarations with no typechecker errors" |
| TV, Lean 4.36.0-rc1 + Mathlib v4.36.0-rc1 | exit 0, 5.4 s, 4 printouts, the three standard axioms |
| TV in the second kernel | "Checked 7631 declarations with no typechecker errors" |
| Sanity checks of the checker (run on the unedited files, same proofs) | a false theorem, a copy of the authority file with one word broken, and a theorem proved by `sorry` were all refused |

(The second checker also prints "1 pretty printer error: Unable to print axioms" every time; that is a printing quirk, not a proof error.)

## Check it yourself

- Core file: `lean RedwoodAuthority.lean` with Lean 4.35.0 or 4.36.0-rc1. Expect exit code 0 and 18 lines "does not depend on any axioms".
- TV file: in a project that depends on Mathlib tag `v4.36.0-rc1` (commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`): `lake env lean RedwoodTV.lean`. `lake-project-for-RedwoodTV/` has the pins. Module names in the imports change between Mathlib versions, so use that tag. Expect exit code 0 and 4 axiom lines with only the three standard axioms.
- A checker that accepts everything also exits 0, so also feed it a false theorem and a one-line-broken copy of each file and see both rejected.

## Who wrote it, and what it is not

Written by Claude (Sonnet 5.5, Anthropic) at the direction of AiProphet13. Every review of it was done by instances of the same model family, so the reviews are not independent. No human mathematician or cryptographer is known to have reviewed it. It is a preprint draft, not peer reviewed and not an audit. Please keep this attribution when you pass it on.
