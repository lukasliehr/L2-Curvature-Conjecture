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
python3 scripts/worldstream.py check --incremental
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
python3 scripts/worldstream.py replay Curvature.DivCurl.Recovery.Gauss
```

Pass several module names to one build for parallel Lake jobs. The
[wrapper](scripts/worldstream.py) locks the builder, sends the current
build inputs over SSH and runs the requested command in the builder's
`LeanCode/` directory. New and modified `Curvature/**/*.lean` files travel
before a Git commit. Put temporary probes under `LeanCode/.lake/scratch/`.
Use `python3 scripts/worldstream.py sync` for a transfer alone.

The mirror is disposable. Removed Lean sources disappear there on the
next sync. Its package checkouts, build artifacts and local replay cache
survive. Never edit the mirror, copy a whole home directory, or run a
second independent checkout against it. Only the build inputs are
refreshed. Read the current TeX and notes from the editing checkout.

## Entry 539 drafts

The [handoff patch](docs/entry-539.patch) preserves both experiments
outside the verified library. They are already present on Xeonhetzner.
In a new checkout with neither draft, run
`git apply LeanCode/docs/entry-539.patch` once from the repository root.
From `LeanCode/` compile the first draft before working on the second.

```sh
python3 scripts/worldstream.py lean --root=.lake/scratch -o .lake/scratch/Frontier/Slots.olean .lake/scratch/Frontier/Slots.lean
python3 scripts/worldstream.py lean --root=.lake/scratch .lake/scratch/Frontier/Regular.lean
```

The second command reproduces an open proof issue. The scratch search
path is enabled only for the wrapper's `lean` command. Integrate finished
proofs under `Curvature/`, then run all project checks before counting them.

## Verify and save a checkpoint

Pause edits for project-wide verification. One coordinator runs these
commands, with the working directory still `LeanCode/`.

```sh
python3 scripts/worldstream.py check --record --incremental
git diff -- ledger.tsv verified.tsv
python3 scripts/worldstream.py check --incremental
python3 scripts/worldstream.py check
python3 scripts/check.py --summary
```

Recording returns only `verified.tsv` to Xeonhetzner. The comparison
checks the uploaded report. The last remote check performs full kernel
replay at milestones and handoff. The local summary reads the ledger.
See [verification details](README.md#incremental-verification). Keep
the coverage in [the root README](../README.md) and [handoff](HANDOFF.md)
current. Run the required TeX checks on Xeonhetzner for TeX changes.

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
`LeanCode/` with `$HOME/.elan/bin` on PATH and run the full remote check
from Xeonhetzner. Preserve the pins. GitHub contains the reproducible
sources and reports. The local build caches and optional scratch files
are excluded from Git.
