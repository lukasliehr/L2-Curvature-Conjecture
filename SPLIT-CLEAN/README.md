# SPLIT-CLEAN

The text of `new_version.tex` (the bounded L2 curvature theorem, detailed proof on the foundation of mathlib), divided along its arguments into 361 files that can each be read on their own. Generated 2026-12-13 19:04 by `work/splitclean.py` from the working copies `work/chunks/`. **Do not edit here**: the folder is deleted and written again on every run; changes go to `work/chunks/SNNN.tex`.

## What is here

| File | Content |
|---|---|
| `SNNN-KK.tex` | File KK of section SNNN (171 sections), followed by its context. |
| `INDEX.md` | All files in reading order, by part and section: what each holds, how it begins, sizes, number of statements, first and last label, notes. |
| `files.tsv` | The same table for scripts, one row per file (one row = one reading task). |
| `labels.tsv` | Every `\label` of the text (11677): label, file, line in that file, kind, title, the statement it stands in, whether it is below the main theorem, number of statements citing it. |
| `main.tex` | Preamble (all macros and theorem environments), title page, the `\part` headings and one `\input` per file, in reading order. `pdflatex main.tex` gives the same document as `new_version.tex`. |
| `BIBLIOGRAPHY.tex` | The bibliography. |

## How the text is divided

Along the arguments of each section, not by length.

1. **Breaks.** Inside a section the breaks are the `\subsection` headings and the *seams*: places inside a subsection where the statements just before are not used again at once, for example after the theorem that a group of lemmas was written for, when the next statement starts a new group. (Measured by *tight links*: a statement that is used again within 6 statements of where it stands is a tight link across every gap in between; a use further away counts less, and nothing from 20 statements on. A gap crossed by at most 1.5 tight links is a seam.)
2. **Units and files.** The pieces between two breaks are the units of the section. A file is a run of whole units, as many as fit into about 2500 lines of text (140 kB) and about 400 kB together with the context; where the run ends is chosen among the breaks so that the fewest tight links are cut. A section that fits is one file: 78 sections. Of the other files, 93 begin with their section, 115 with a subsection heading and 59 at a seam inside a subsection.
3. **Long units.** A unit that is longer than that by itself (a long chain of lemmas for one theorem) is divided inside, at the gaps crossed by the fewest tight links; a file may exceed the limits by a quarter (up to 3125 lines) to avoid this. 15 files begin this way, inside a running argument: `S027-03`, `S029-04`, `S034-06`, `S057-02`, `S110-03`, `S115-04`, `S144-02`, `S147-05`, `S147-06`, `S147-07`, `S180-06`, `S180-07`, `S188-02`, `S190-03`, `S208-04`. Their first line says so and says about how many of the statements just before are used again at once; these are in the context.

A statement is always in one file together with its `\uses` line, its open points and its proof. Text of the files: one in ten below 1047 lines, median 2055, nine in ten below 2716, longest 3017.

## How a file is built

1. **Four comment lines** `%% SPLIT-CLEAN ...`:
   - what the file holds (which subsections, or which part of a subsection) and how it begins;
   - `results`: how many statements it has, and which of them are cited from other files (with the number of citing files): these are what the file is for;
   - which lines are the text, and which lines of `work/chunks/SNNN.tex` they are;
   - which lines are the context.
2. **The text**: a piece of the section, byte for byte as in `new_version.tex`.
3. **`\endinput`, then the context** (TeX does not read it; median 1859 lines):
   - `PREAMBLE`: the theorem environments and macros of the text;
   - `SETTING`: the opening paragraphs of the section, and of the subsection if the file starts in the middle of one;
   - `CITED <label>`: every statement, definition or remark that the text of the file cites from **another** file, copied in full without its proof, in the order of the document, with the file and lines where it stands and whether it is below the main theorem. `\label` is written `\citedlabel` in these copies, so `grep -n '\\label{st:name}' S*.tex` finds only the home of a label. For a "Background ..." remark that the text cites by item numbers, only the cited items are copied (the line says so).

So every `\ref` in the text of a file is answered in the same file: of the 101503 references in the text, 60383 point to another file and 0 of these are left without a copy (16003 copies of statements in all; 214 background remarks cut to the cited items). **What is not in a file:** the proofs of the copied statements, and whatever the copied statements cite in turn. To go one step further, look the label up in `labels.tsv` (`grep -P '^st:name\t' labels.tsv`) and open that file.

Sizes of the whole files (text and context): median 202 kB, nine in ten below 329 kB, largest 493 kB; 77 MB in all (699961 lines of text, 779176 lines of context).

## Reading the text

- The main theorem is `thm:main` in `S001-01.tex` (line 1534); its proof cites the statements it rests on, and so on downwards. 8626 of the 9084 labelled statements, definitions and remarks are below it (column `below_main_theorem` of `labels.tsv`). The conventions of the whole text are in `S003-01.tex`.
- The order of `INDEX.md` (and of the file names) is the order of the document, as in `new_version.pdf`. It is **not an order of dependence**, and the files have none: 4494 of the 54307 dependencies between statements (about one in 12) point forward, to a statement that stands later in the same file, in a later file or in a later section, and almost all files use each other in circles. Single statements do not: no statement depends on itself through others. So the files can be read in any order, each on its own: the context of a file holds the statements it cites from other files, and they are to be taken as given there (their proofs belong to the file they stand in).
- A statement is a `theorem`, `lemma`, `proposition`, `corollary` or `definition` environment (all environments: claim, corollary, definition, lemma, proposition, remark, theorem) with a `\label`; the line `\uses{...}` after it lists what its proof cites; the `proof` environment follows.
- `\mathlib{Name}` names a declaration of mathlib (Lean). Remarks titled "Background ..." collect the facts taken from mathlib or proved elsewhere in the text.
- `\openpoint{...}` marks something NOT proved. This version has 28 open point(s), 0 of them in statements below the main theorem. Files: `S029-05` (1), `S032-02` (2), `S036-01` (1), `S094-01` (1), `S100-01` (5), `S101-01` (1), `S108-01` (2), `S112-01` (1), `S119-01` (2), `S121-01` (3), `S135-02` (1), `S158-01` (1), `S178-01` (1), `S180-02` (1), `S190-03` (1), `S198-01` (1), `S199-01` (1), `S217-01` (2).
- `\removedref{label}` (printed "(moved to Removed)") marks a sentence that still mentions a statement moved to `Removed/` because the proof of the main theorem does not use it. This version has 204 such mark(s) in 37 files. Files: `S002-01` (1), `S019-03` (2), `S029-01` (10), `S029-05` (1), `S042-01` (2), `S057-01` (2), `S065-01` (2), `S071-01` (6), `S076-01` (1), `S086-01` (1), `S094-01` (10), `S096-01` (1), `S100-01` (9), `S101-01` (2), `S102-01` (2), `S109-01` (10), `S110-01` (1), `S115-01` (12), `S116-01` (7), `S118-01` (2), `S119-01` (4), `S129-01` (20), `S133-02` (4), `S135-02` (2), `S140-01` (4), `S148-01` (6), `S159-01` (12), `S160-01` (4), `S161-01` (9), `S161-03` (2), `S172-01` (8), `S177-01` (20), `S178-01` (2), `S189-01` (3), `S190-03` (2), `S195-01` (3), `S203-01` (15).

## State of this version

This is the text as it stood on 2026-12-13 at 11:06, when the author paused Round 21 (the targeted round). It is a working version in the middle of that round, not a finished one.

What holds for this version (checked mechanically):
- 8,626 statements, definitions and remarks are below the main theorem `thm:main`. None of them carries an open point, none is without a proof, and there is no citation cycle.
- No duplicate label and no undefined reference; the split compiles to the same 6,655 pages as `new_version.tex`.
- All 3,525 cited mathlib names exist; 69 of them only in a mathlib newer than October 2026 (`work/gaps/formal/mathlib-unknown-2026-10-13.txt`).

What has NOT been done:
- **Consistency after the last changes of statements.** In Round 21 many statements were restated; the statements citing them were then re-checked in three levels. The last level ran for 114 of its 121 packages. For 142 statements in 15 files of sections S178, S179, S180, S188 and S208 it did not run: their proofs may still use a cited statement in the form it had before its last change. `INDEX.md` and `files.tsv` mark these files ("not re-checked"); list of the statements: `work/gaps/formal/UH-notrun-statements.tsv`.
- **Clean-up edits.** The `\removedref` marks and the open points in items that are not below the main theorem (see above) are still in the text. Section 92 (S108) contains eight empty anchors of removed subsections, so its third subsection prints as 92.11. 224 `\subsection` headings in 102 sections have nothing under them (their content was removed or moved); they print as empty subsections.
- **The third audit** of readiness for formalization. The last measurement is from before this round (`work/gaps/FORMALIZATION-AUDIT-2.md`): 58% of the sampled statements could be formalized as they stood by the first auditor, 34% by the second. Whether Round 21 improved this has not been measured.

The record of the work is `work/LEDGER.md` (the last entries).
