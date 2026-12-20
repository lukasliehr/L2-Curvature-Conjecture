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
