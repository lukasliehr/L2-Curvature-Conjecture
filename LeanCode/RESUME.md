# Resume a formalization session

The formalization is complete. Both main theorems and all 2,533 labels are proved, and the
full kernel replay has passed. Use the prompts below to extend or maintain the project.

## Xeonhetzner with Worldstream builds

Open `/home/lukas/L2C-Lean-Astra-V2` on Xeonhetzner. Use this prompt
for the configured checkout. Keep a single coordinator for this repository.

> Continue the full Lean 4 formalization from LeanCode/HANDOFF.md.
> Follow AGENTS.md and LeanCode/WORLDSTREAM.md, the READMEs, the mathematical
> review and review/order.tsv. Use Astra 6.3 Max for the coordinator and up
> to six simultaneous Astra 6.3 subagents with disjoint files. Default to
> XHigh and use Max for shared definitions, architecture and difficult proofs.
> Edit and commit on Xeonhetzner. Run all Lean builds, experiments and
> verification on Worldstream using LeanCode/scripts/worldstream.py.
> Preserve both main statements, their independent scopes and the pinned
> dependencies. Prove each obligation rigorously, check the mathematics,
> update TeX for substantive repairs and maintain the ledger, reports,
> design notes and handoff. Start from the handoff's first-build notes.
> Use named builds, batch ready targets and inspect local wrapper timings
> to identify slow modules. Run one integrated check per checkpoint.
> Skip axiom audits. Save full replay for the end after
> both main theorems build. Report verified coverage periodically. Commit
> about every 90 minutes and at major milestones. Push verified checkpoints
> to origin/main without force. Work autonomously until complete or this
> account has 2% of its weekly allowance remaining. Reserve enough to
> verify, commit, push and leave a clean handoff.

Use the [remote start checks](WORLDSTREAM.md#start-a-session) on this host.

## Local-only alternative

Open the existing repository root in the new Codex account. Select
**Astra 6.3, Max** for the coordinator and enable subagents if the
client offers a separate setting. A repository can carry the instructions,
but the active client and account determine model access and effort.
Only one coordinating session should edit this checkout at a time.

### Paste into a local session

> Continue the complete Lean 4 formalization of this repository from
> LeanCode/HANDOFF.md. Follow all formalization and verification instructions
> in the root AGENTS.md, README.md, LeanCode/README.md, the mathematical review
> and review/order.tsv. Use Astra 6.3 Max for the coordinator. I explicitly
> authorize up to eight simultaneous Astra 6.3 reasoning subagents. Default to
> XHigh and switch to Max for architecture, shared definitions, difficult
> proofs and closing gaps. Allocate work dynamically with disjoint file
> ownership. Keep all Lean code in LeanCode and use the exact committed pins.
> Preserve both main statements and prove every obligation rigorously.
> Check the mathematics independently, update TeX for substantive repairs,
> compile continuously and reuse compiled imports. Skip axiom audits and
> reserve full replay for the end after both main theorems build.
> Maintain the ledger, design notes, dependency report and handoff. Report
> verified blueprint coverage in percent periodically. Commit locally about
> every 90 minutes and at major milestones. Work autonomously until complete
> or this account has only 3% of its weekly allowance remaining. Leave a
> clean, reproducible handoff. Keep this work local.

### Start the local checks

Run from the repository root. Read the current branch and uncommitted changes
before assigning files. The local branch can contain progress absent from
GitHub. Preserve it.

```sh
git status --short --branch
git log -1 --oneline
cd LeanCode
python3 scripts/check.py --summary
lean --version
```

Build individual modules as you work. At each checkpoint run
`python3 scripts/check.py --checkpoint` once and inspect the report.
A fresh working copy requires the [initial setup](README.md#reproduce-the-checks).
Keep the manifest and the pinned toolchain unchanged.

Use the first unfinished entry printed by the checker. From `LeanCode/`,
read its statement, proof, cited inputs and surrounding conventions with
`python3 ../review/review.py unit LABEL` and
`python3 ../review/review.py refs LABEL`. Consult the current
[handoff](HANDOFF.md) for proof details and the proposed division of work.
