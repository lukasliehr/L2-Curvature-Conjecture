# Working on the curvature blueprint

## Start with the current text

Read [the latest audit](audit/READINESS.md) and [the two theorem scopes](audit/GIVEN.md). The working text is [manuscript/main.tex](manuscript/main.tex) and its included splits. The original [SPLIT-CLEAN/](SPLIT-CLEAN/) is a frozen source snapshot. Keep its file bytes intact.

The two roots are `thm:main` and `thm:given-development`. The second is an independent estimate on a prescribed solution. Preserve that distinction. Explain any proposed change to a theorem's assumptions or conclusions.

## Inspect one argument at a time

From the repository root, run

```sh
python3 scripts/extract.py st:p1-signed:theorem --inputs --hypotheses
python3 scripts/extract.py thm:given-development --closure --after thm:main
python3 scripts/extract.py --batch 1 --inputs
```

Look up current TeX ranges in [page-index.tsv](audit/page-index.tsv). Trace both suppliers and callers in [working-edges.tsv](audit/working-edges.tsv). The `from` column names the user of a result, and `requires` names its input. The reduced scheduling graph is for ordering only. Check chapter conventions and standing hypotheses in the surrounding text. Some citations occur only in the proof.

## Edit and test

1. Run `git status --short`. For a draft, edit the affected `manuscript/S*.tex` files and keep labels stable. Keep each statement, its inputs and its proof together. Preserve the same constants and witnesses at every use. Check zero data, boundary times, domains of operators, and changes of measure where applicable.
2. Run `make pdf` to compile the draft without replacing the checked PDFs. Generated readers and line indexes describe the last indexed edition. Direct edits can make those indexes stale.
3. For reproducible regeneration, record changes under [repairs/](repairs/). Original line edits use `apply.tsv`. Later whole-unit replacements use [the readiness manifest](repairs/readiness/changes.tsv) with old and new SHA-256 digests. Check [working.py](scripts/working.py) and [readiness_patch.py](scripts/readiness_patch.py) before changing either layer. Save direct edits before regeneration. **Running `python3 scripts/working.py` overwrites generated splits.**
4. Follow [GUIDE.md](GUIDE.md) to refresh the readers and indexes. Recheck affected callers and update the evidence when changing an argument. Keep historical baselines intact. A failed hash or coverage assertion calls for reviewing the altered unit and updating the relevant record.
5. On a synchronized edition run `make check` and `make verify`. They check the recorded dependencies, selected arithmetic, files and builds. They do not prove the mathematics. Keep temporary files under `tmp/`.

## Later formalization

The current task is TeX review. Start Lean work when requested. The documented basis is mathlib `520045ab14e26149ee970e2e617ca04b09bde5d6` with Lean `v4.32.1`. The [sphere argument](reader/sphere/sphere.tex) is a small self-contained starting point for the recorded references. Treat [source notes](audit/foundation-review.tsv) as guidance for checking exact hypotheses and types. Keep proof-assistant verification status separate from the TeX review.
