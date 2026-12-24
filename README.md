# Redwood: Lean 4 proofs of key-change authority invariants and a total-variation bound

Two small Lean 4 files and the preprint draft they belong to ("Authority invariants for key migration", in `paper/`).

| File | SHA-256 | Original (before the header edit) |
|---|---|---|
| `RedwoodAuthority.lean` | `8bc4d14ea6eed08e2cd03769a97359696671e6f799b39e7b8c4f9b130345449e` | `bab86abc5a6dafe625283dd3261323575127a047e2ab4f3539a08d9f74a3803b` |
| `RedwoodTV.lean` | `6403469f2e4931e3901f0ea4cb4367ae1077da812f831c00aa40f2ae4b553605` | `9c84b8c68bdf684062783d4ad8d888efda000480c65472ac3942b98daa1157d7` |

**Header edit.** One comment line in the header of each file was edited for public release: in `RedwoodAuthority.lean` the requester's name was replaced by the GitHub handle AiProphet13 and an internal draft marker was removed; in `RedwoodTV.lean` an internal draft marker was removed. No proof text changed. The second-kernel export of the edited files is byte-for-byte identical to the export of the originals, so the checked declarations are exactly the same. The hashes printed in the preprint PDF are the "Original" column.

## What they prove

- **RedwoodAuthority.lean** (core Lean 4, no Mathlib, 20 theorems): a CONDITIONAL theorem. If six named hypotheses hold, the authority invariant holds in every reachable state (`Redwood.preservation`). The hypotheses are the security content: nothing here shows a real system satisfies them. It also proves that each hypothesis is irredundant for this theorem (a system where only that one fails and the invariant breaks; not that every secure system needs it), a consistency example, a three-state toy where two-of-two blocks a takeover and "old key alone" allows one, and a deterministic form of the impossibility principle (`Redwood.no_complete_and_sound`).
- **RedwoodTV.lean** (Lean 4 with Mathlib, 5 theorems): for a randomised verifier, owner rejection probability + attacker acceptance probability is at least 1 - TV(p, q), and the bound is attained. With TV = 0 no verifier is both complete and sound. The argument is not new (the file cites Jin et al., arXiv:2611.25663, Proposition 1(b)); it says nothing about why TV would be 0 for a real system.

## Axioms

- **Authority: no axioms.** The file prints 18 lines, each "does not depend on any axioms". Two of the 20 theorems (`Redwood.violation_refutes_hyp`, `Redwood.twoOfTwo_hyp`) have no print line in the file; on a copy with those two print lines added (run 2026-12-22, and again 2026-12-24 UTC with Lean 4.35.0 and 4.36.0-rc1) they print the same, so all 20 are axiom-free. The only `propext` in the module is in one auto-generated helper lemma, `Redwood.System.mk.injEq`, which none of the 20 theorems uses.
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
- TV file: in a project that depends on Mathlib tag `v4.36.0-rc1` (commit `625d8914199bc567cca9b91f90e8e5afafa5ae51`): `lake env lean RedwoodTV.lean`. The pin files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`) are in the top folder, next to `RedwoodTV.lean`: run `lake exe cache get` there first. They were copied from the project in which the file was compiled, with only the project name changed; the paper says a build from the pin project itself was not done, and none is reported here either. Module names in the imports change between Mathlib versions, so use that tag. Expect exit code 0 and 4 axiom lines with only the three standard axioms.
- A checker that accepts everything also exits 0, so also feed it a false theorem and a one-line-broken copy of each file and see both rejected.

## The paper

`paper/authority-invariants-for-key-migration.pdf` (12 pages, draft of 2026-12-11) is the preprint draft the two Lean files belong to: *Authority invariants for key migration: a conditional state-machine model and a total-variation bound, with Lean checks*.

What it says about itself: it is not peer reviewed and not an audit; it was written by an AI model and reviewed only by instances of the same model family, and its last edits were made after the final review round ("read by the editor only", section 6.4; the paper does not say who the editor was); it claims no new mathematics beyond a proposed repair of the abstract state of a model, machine-checked statements of standard facts, and a packaging of ideas stated elsewhere; nothing is shown about any real system; the six hypotheses carry the security content.

The paper was written for an evidence pack that is not published here, so its text and this repository differ in these points:

- **File layout.** The paper names `lean/RedwoodAuthority.lean`, `lean/RedwoodTV.lean` and `lean/lake-project/`. Here the two Lean files and the three pin files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`) are all in the top folder.
- **Not included.** Everything the paper cites under `evidence/` (compile outputs, control records, the compiled copy of the TV file) and the review files (`evidence/reviews/`, `reviews/`, `reviews/round2/`) are not in this repository. What was run again on the files that are here is listed above under "What was re-run on the edited files"; those are separate runs, so times and controls differ from the ones in the paper's section 6.3.
- **"Shipped byte for byte as compiled".** That sentence, and "byte-identical to the shipped file", in section 6.3 describe the original files, whose hashes the paper prints. The copies here differ from them in one header comment line each (see "Header edit" above); the "Original" column of the table at the top gives the paper's hashes.
- **Name.** This copy of the PDF was printed on 2026-12-24 (UTC) from the same HTML source as the draft, with the requester's name replaced by the handle AiProphet13 (byline and section 6.4). Nothing else was changed: the text extracted from the two PDFs was compared word for word.

**Cited works.** The paper's summaries of other people's work were written by the AI model. For this release the 13 entries of the reference list were looked up in public records by an AI reader on 2026-12-24 (UTC): each was found with the printed authors and title (four of them only through search or catalogue listings). What the paper reports those works as saying was not checked by a person; where the paper and a source differ, the source is right.

sha256 of the PDF: `39fa434601fe26d4f41e5244b9ca6497730f49989e3a1ef9f90a86dc01983307`

## Who wrote it, and what it is not

Written by Claude (Sonnet 5.5, Anthropic) at the direction of AiProphet13. Every review of it was done by instances of the same model family, so the reviews are not independent. No human mathematician or cryptographer is known to have reviewed it. It is a preprint draft, not peer reviewed and not an audit. Please keep this attribution when you pass it on.

Anthropic and OpenAI are named in the paper only as the makers of the AI models used. Neither company took part in, reviewed or endorses this work.

Comments inside the Lean files were written during the work and are looser than the paper in places: for example, the header of `RedwoodAuthority.lean` speaks of "an independent skeptic", while the paper says that all reviewers were instances of the same model family (section 6.2, item 6). Where the comments and the paper differ, the paper's wording governs (paper, section 6.3).
