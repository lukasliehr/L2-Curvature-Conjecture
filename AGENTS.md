# Continuing the Lean 4 formalization

For a formalization session, continue the existing project. Read the
[formalization guide](README.md#formalization), [section index](review/README.md),
[mathematical review](review/third-assessment.md), [dependency schedule](review/order.tsv),
[Lean instructions](LeanCode/README.md) and [current handoff](LeanCode/HANDOFF.md).
The [session prompt](LeanCode/RESUME.md) can be used in a new account.
The review example below applies to review assignments only.

Run `git config --local --bool --get l2c.worldstream` to identify a remote
build checkout. When it prints `true`, **all agents** must follow the
[Worldstream workflow](LeanCode/WORLDSTREAM.md). Edit and use Git on
Xeonhetzner. From `LeanCode/`, use `python3 scripts/worldstream.py build`
for Lake and `python3 scripts/worldstream.py check` with the usual check
flags. Run scratch Lean through the same wrapper. Only the coordinator
records the report. The local summary, TeX and review commands stay on
Xeonhetzner. In other checkouts use the local commands below.

## Team and architecture

* Use Astra 6.3 (`gpt-6.3-astra`) at Max (`max`) for the coordinator. Use
  up to eight concurrent Astra 6.3 subagents. Default to XHigh (`xhigh`).
  Use Max for foundational architecture, important shared definitions,
  particularly difficult mathematical arguments and closing gaps. Reassign
  agents and change effort as difficulty and remaining allowance warrant.
  Report any unavailable model or effort setting accurately. Only the
  coordinator assigns agents. Subagents work within their assigned files
  and return proof status, verification results and remaining obligations.
* The coordinator owns shared interfaces, the root import list, ledger,
  generated report, handoff and integration commits. Assign disjoint files
  and independent tasks. Parallelize compilation and verification when
  beneficial. Keep a single writer for each file and for project-wide
  verification reports. Reuse Lake's compiled imports.
* Investigate foundational choices at Max before extending them, especially
  tensors, Sobolev spaces, manifolds, measures and differential operators.
  Read the relevant [design notes](LeanCode/docs/), prefer pinned mathlib
  abstractions and test important choices with representative proofs.
  Avoid premature generalization and duplicate definitions.

## Mathematical and verification requirements

* Formalize all scheduled arguments. Start at the first unfinished ledger
  entry. Check implicit hypotheses and dependencies independently. Preserve
  both main theorems exactly, including quantifiers, allowed dependencies,
  uniform constants and separate scopes. Keep their proof routes independent.
* Give self-contained proofs based on mathlib. No custom axioms, `sorry`,
  `admit`, hidden placeholders, unproved assumptions, strengthened hypotheses
  or weakened conclusions. Prove intermediate results with their actual
  hypotheses. Keep a label partial until its entire mathematical content
  is covered. Check statements against TeX as well as running the kernel.
* Repair mathematical gaps and simplify arguments where this reduces Lean
  work while preserving rigor. Update TeX for substantive corrections and
  improvements. Follow the editing and caller checks below.
* Keep **all Lean code** under `LeanCode/`, including experiments in
  `LeanCode/.lake/`. Run Lean and Lake from `LeanCode/`. Keep the committed
  Lean 4.32.1 toolchain and mathlib revision
  `520045ab14e26149ee970e2e617ca04b09bde5d6`. Preserve the manifest.
* Compile continuously with `lake build` and the module being edited,
  for example `lake build Curvature.Harmonic.WeakMetric`. Integrate every completed module into
  `Curvature.lean`. Check the mathematics and callers against TeX.
  Keep `ledger.tsv` current. At a checkpoint pause source edits and
  run `python3 scripts/check.py --checkpoint` to build the whole root
  and regenerate `verified.tsv` in one pass. On Worldstream use
  `python3 scripts/worldstream.py check --checkpoint` instead.
  Inspect the changes. Skip separate comparison runs and axiom audits.
  Reserve full kernel replay for the end after both main theorems build.
  Never count unintegrated files or use `--imports-only` for signoff.

## Persistence

Work autonomously and efficiently until the entire formalization is complete
or the **active account** has 3% of its weekly allowance left. Check the
live weekly meter, including the cost of parallel work. Allow time to
verify, commit and leave a clean handoff. If the meter is unavailable,
say so and avoid inventing a percentage. Keep the TeX-to-Lean ledger,
verified dependencies, outstanding obligations, design notes and
`LeanCode/HANDOFF.md` current. Commit verified work locally about every
90 minutes and at major milestones. Report coverage periodically and at
handoff using `python3 scripts/check.py --summary` after verification.
Count fully verified labels divided by all 2,533 scheduled labels.
Partial labels contribute zero. Record the exact next steps for resuming.

# Reviewing the curvature blueprint

Start with [the two scopes and part map](README.md) and [the section index](review/README.md). Work from `main.tex` and the twenty root-level `partNN.tex` files. Treat this as a fresh review. Keep `Historic_Old/` outside the search path unless explicitly comparing editions.

## Assign a part

A useful assignment for a new session is

> Review Part 8 in full, one packet at a time. Check mathematical rigor, the hypotheses of each application, clarity of the TeX split and what is missing for a Lean formalization. Trace inputs from other parts. Report findings with labels and file lines, and distinguish confirmed errors from missing detail and optional simplifications. State exactly what you covered.

Substitute the requested part number. Use disjoint parts or packet ranges for parallel review. When reporting a cross-part issue, name both the caller and the supplying label. A review of a caller may be conditional on a separate check of the cited result.

1. Run `git status --short`. Read the part heading, opening conventions and standing assumptions in context. List its packets with `python3 review/review.py part 8`. The output includes the other parts it cites.
2. Run `python3 review/review.py packet 08.01`. Read the supplied declarations, then the selected text. Continue through the last packet. `python3 review/review.py export 8` writes the same excerpts to `build/part08/`. Track the range actually checked.
3. For an individual argument, use `python3 review/review.py unit LABEL` and `python3 review/review.py refs LABEL`. Inspect references in the statement, Uses block and proof. Look up each supplier in its own context, including its proof when relying on a choice made there. Check introductory prose and unlabelled hypotheses separately.
4. For a prerequisite-first review, use `python3 review/review.py batch 1` and proceed through [the schedule](review/order.tsv). A smaller batch number does not certify a result. The order follows explicit TeX citations and does not settle implicit dependencies.
5. Check every intended external result against the pinned source. `python3 review/review.py library LABEL` gives location hints. The documented basis is Lean `v4.32.1` with mathlib `520045ab14e26149ee970e2e617ca04b09bde5d6`.

## What to verify

- **Scope.** Keep `thm:main` and `thm:given-development` independent. The former assumes finiteness at all intrinsic orders. The latter is an estimate on a prescribed smooth admissible solution with order-specific initial finiteness. Check that the proof does not use a conclusion to establish a hypothesis.
- **Quantifiers.** Record the types, domains, regularity, signs and measures. Identify which constants are chosen before the data, which are uniform and which witnesses must coincide at different uses. Verify zero data, empty families, singleton windows, both caps and unattained endpoints.
- **Analysis.** Check weak versus classical derivatives, representatives of equivalence classes, operator domains and extensions, limits of finite sums, orientation, tensor slots and changes between coordinate and geometric measures.
- **Lean preparation.** Specify the proposed lemma signature, relevant structures, coercions and missing auxiliary results. Distinguish library lookup, TeX reasoning and actual kernel verification. A successful build or an acyclic graph cannot replace a proof.
- **Reporting.** For each issue give the label, current file and lines, the precise inference at risk, the required hypothesis or corrected calculation, and the affected callers. Report remaining unverified inputs even when no error was found.

## If editing is requested

Preserve the existing monochrome `amsart` style and stable labels. Keep each statement, its inputs and its proof together. Explain any proposed change of assumptions or conclusions. Recheck all callers of a changed result. Keep both main theorem statements and proofs in Part 1 and the final assembly in Part 20.

Run `make` to update the PDF and generated indexes, then `make check` and `make verify`. Check the part map and cited source lines in the root README after pagination changes. Update `review/mathlib.tsv` for a new external name after checking the exact source. The optional `make compare` checks for equality with the reorganization baseline and is expected to flag future changes to the mathematics.
