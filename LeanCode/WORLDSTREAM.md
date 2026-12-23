# Xeonhetzner editing and Worldstream builds

| Location | Role |
|---|---|
| Xeonhetzner, `/home/lukas/L2C-Lean-Astra-V2` | Run Codex here. Edit the sources, TeX, ledger and notes. Review changes and commit with Git. |
| Worldstream, `/home/lukas/L2C-Lean-Astra-V2` | Dedicated build mirror. Lean, Lake, mathlib, verification and compiled imports live here. |
| [GitHub main](https://github.com/lukasliehr/L2-Curvature-Conjecture/tree/main) | Shared history of pushed checkpoints, including the ledger and dependency report. |

## Start a session

On Xeonhetzner open the repository root, read [the handoff](HANDOFF.md)
and use the [remote restart prompt](RESUME.md#xeonhetzner-with-worldstream-builds).
The configured checkout already has this setup.

```sh
cd /home/lukas/L2C-Lean-Astra-V2
git status --short --branch
git fetch origin
git log -1 --oneline
git config --local --bool --get l2c.worldstream
cd LeanCode
python3 scripts/check.py --summary
python3 scripts/worldstream.py status
```

Preserve local work. If the branch is clean and behind, fast-forward with
`git pull --ff-only origin main` before editing. The configuration flag
must print `true`. The status command checks the builder path, Lean version
and mathlib revision. Read pinned library sources on Xeonhetzner under
`LeanCode/.lake/packages/`. This copy is for searches. The checker verifies
the actual dependencies on Worldstream against the committed manifest.

## Work from LeanCode on Xeonhetzner

```sh
python3 scripts/worldstream.py build Curvature.DivCurl.Recovery.Gauss
python3 scripts/worldstream.py build Curvature
python3 scripts/worldstream.py lean .lake/scratch/Probe.lean
```

Pass several module names to one build for parallel Lake jobs. The
[wrapper](scripts/worldstream.py) locks the builder, sends the required
inputs over SSH and runs the requested command in the builder's
`LeanCode/` directory. Concurrent requests for named Curvature modules
share a single upload and Lake invocation when already waiting at the
start of a batch. The local queue lives in `.lake/worldstream-builds/`.
If some targets fail, the wrapper reads the local import graph to
identify requests blocked by those failures. It reuses the upload to
obtain a separate Lake exit status for the remaining modules. Only a successful exit counts as success.
Scratch runs, root builds and checkpoints keep the exclusive builder lock.
New and modified `Curvature/**/*.lean` files travel
before a Git commit. Put temporary probes under `LeanCode/.lake/scratch/`.
Named builds checksum the complete project source tree, root imports,
toolchain, manifest and Lake configuration. Scratch files, the ledger,
report and review data are excluded from this transfer and protected
from deletion. Scratch runs, root builds, `sync` and checks still use
the full input set. Use `python3 scripts/worldstream.py sync` for a
transfer alone.

## Build turnaround

The wrapper automatically reuses an SSH connection for up to 60 seconds
of idle time. Its socket is private to the editing user in
`.lake/ws-ssh/`. If that directory is unsuitable the wrapper uses ordinary
SSH. Set `L2C_SSH_REUSE=0` for one command to disable reuse. The remote
lock still spans transfer, compilation and verification. A long Lean
job can still make other batches wait. Every build requires a successful
Lake exit.

On 22 December 2026 we alternated the wrapper at `9529a58` and the
updated wrapper twice per workload on the same hosts. These are mean
wall times in seconds with existing compiled imports and warm SSH reuse
for the updated wrapper.

| Workload | Previous | Updated | Speedup |
|---|---:|---:|---:|
| Cached build of `Curvature.Optical.Bootstrap.GraphSource.Interior` | 5.04 | 2.47 | 2.05× |
| Elaborate `.lake/scratch/OpenOrientation.lean` | 5.72 | 3.50 | 1.63× |

The first cached request with a fresh connection took 3.43 seconds.
Six simultaneous cached requests shared one batch and finished in
2.69 seconds. These small samples measure command turnaround. Long
proofs spend a larger fraction of their time inside Lean. To assess
the target of 1.5–2× more verified labels per unit of weekly allowance,
record the start and end meter and verified count over comparable
work. Keep partial entries at zero.

Run `python3 scripts/worldstream.py timings` on the editing host without
contacting the builder. It reads the last 100 named build batches from
`.lake/worldstream-builds/timings.jsonl`. Wait time covers the batch
leader's local queue and remote lock. Lake time includes retries.
The slowest modules come from Lake's build messages. Cached hits may
have no individual time.

* When waiting dominates, group ready targets and let the existing job
  finish while developing independent proofs. Avoid concurrent changes
  to widely imported modules.
* When one Lean file dominates, isolate the expensive lemma and check
  its types and coercions. Prefer a reusable projection or comparison
  lemma over repeating a large simplification.
* Use `python3 scripts/test_worldstream.py` for local wrapper regression
  tests. These use disposable fixtures without Lean or SSH.

The mirror is disposable. Removed Lean sources disappear there on the
next sync. Its package checkouts, build artifacts and local replay cache
survive. Never edit the mirror, copy a whole home directory, or run a
second independent checkout against it. Only the build inputs are
refreshed. Read the current TeX and notes from the editing checkout.

## Entry 539 drafts

The [archived scratch patch](docs/entry-539.patch) predates the
integrated proofs in [Slots.lean](Curvature/DivCurl/Recovery/Slots.lean)
and [Regular.lean](Curvature/DivCurl/Recovery/Regular.lean).
Both now build as project modules. A fresh checkout needs no patch.
For a focused check use the following command.

```sh
python3 scripts/worldstream.py build Curvature.DivCurl.Recovery.AmbientCutoff
```

## Verify and save a checkpoint

Pause edits for project-wide verification. A second overlapping
`check --checkpoint` from this checkout exits with an explicit error
before contacting the builder. Collect the first command's result.
One coordinator runs these
commands, with the working directory still `LeanCode/`.

```sh
python3 scripts/worldstream.py check --checkpoint
git diff -- ledger.tsv verified.tsv
python3 scripts/check.py --summary
```

This one pass builds the integrated root, checks the pins, source coverage
and ledger, then returns `verified.tsv` to Xeonhetzner. Do not run a
separate comparison or axiom audit. Keep the coverage in the
[root README](../README.md) and [handoff](HANDOFF.md) current.
Check the mathematics, update TeX for substantive repairs and run the
required TeX checks on Xeonhetzner. Run
`python3 scripts/worldstream.py check` for the final full kernel replay
and report comparison. Both commands also build and compare
[the two showcase files](README.md#the-statement-for-readers), the replay checks their axioms. The replay uses all cores
of the builder and took 13 minutes on 23 December 2026. See [verification details](README.md#incremental-verification).

Review and commit on Xeonhetzner. When authorized to publish, run
`git push origin HEAD:main` and compare `git rev-parse HEAD` with
`git ls-remote origin refs/heads/main`. The wrapper never pushes.
If the remote has diverged, reconcile it before pushing. Keep Git
credentials on the editing host.

## Recovery

A replacement editor can clone the private GitHub repository, configure
its own SSH alias `worldstream` and run
`git config --local l2c.worldstream true` in the clone. Ensure
`ssh -o BatchMode=yes worldstream hostname` works from Xeonhetzner.
Only the active editing checkout should use this setting.

To replace the builder, create an empty private directory at the exact
path above on Worldstream. With no Git checkout there, put the single
line `L2-Curvature-Conjecture build mirror v1` in `.l2c-worldstream` at
its root. Install Elan, Git, Python 3, rsync and flock. Run the wrapper's
`sync` on Xeonhetzner. Then use `lake exe cache get` from the builder's
`LeanCode/` with `$HOME/.elan/bin` on PATH and run the remote checkpoint
from Xeonhetzner. Preserve the pins. GitHub contains the reproducible
sources and reports. The local build caches and optional scratch files
are excluded from Git.
