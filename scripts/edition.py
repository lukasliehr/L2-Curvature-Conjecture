"""Write the working-edition review and its precise links from the validated indexes."""
from route import *
from collections import Counter
import json
s=json.loads((out/'summary.json').read_text())
b=json.loads((out/'batch-summary.json').read_text())
old=json.loads((out/'before-completion/summary.json').read_text())
p={r['label']:r for r in rows(out/'page-index.tsv')}
groups=list(rows(out/'batches.tsv'))
q=list(rows(out/'closing-pass.tsv'))
tot=Counter(r['status'] for r in q)
rev=Counter(r['status'] for r in rows(out/'review-all.tsv'))
full=list(rows(out/'closing-library.tsv'))
loc=list(rows(out/'library-locations.tsv'))
sg=list(rows(out/'closing-stages.tsv'))
assert not list(rows(out/'remaining-order.tsv')) and not list(rows(out/'open-inferences.tsv'))
earlier=out/'before-readiness'
follow=json.loads((out/'readiness.json').read_text())
d0={v['label'] for v in rows(earlier/'unit-hashes.tsv')}
gone={v['label'] for v in rows(out/'readiness-changes.tsv') if v['status']=='retired'}
qgone=len(gone&{v['label'] for v in q})
assert (len(p),len(q),tot['retired'])==(s['working_units'],2220,45+qgone)
assert p.keys()==d0-gone and len(gone)==follow['retired']
a=json.loads((out/'given-summary.json').read_text())
assert len(p)==a['construction']+a['added']==7881-45-24+3+10-len(gone)
def text(label,title):
    r=p[label]
    return f"[{title}](../manuscript/{r['file']}.tex#L{r['start']})"
def row(r):
    return '| '+' | '.join([r['original_stage'].replace('_',' ').capitalize()]+[str(r[i])for i in ('queued','conditional','repaired','retired')])+' |'
coverage='\n'.join(row(r) for r in sg)
def stagetable():
    for stage in rows(out/'completion-cost.tsv'):
        tag=stage['stage']
        nums=[v['batch'] for v in groups if v['stage']==tag]
        if not nums:continue
        region=nums[0] if len(nums)==1 else nums[0]+'–'+nums[-1]
        yield f"| {region} | {text(stage['root'],tag.replace('_',' ').capitalize())} | {int(stage['new']):,} | {int(stage['cumulative']):,} |"
stages='\n'.join(stagetable())
pct=(1-b['batched_with_inputs_bytes']/b['single_with_inputs_bytes'])*100
report=rf"""# Review of the two theorem routes

**16 December 2026 · Working TeX edition**

[Latest checks of the proof and its foundations](READINESS.md) · [Theorem 1.19, uniform existence](../manuscript/S001-01d-main.tex) · [Theorem 1.20, prescribed solution](GIVEN.md)

All {len(q):,} statements in the previous queue have a recorded mathematical assessment.
The resulting candidate is {old['pages']-s['pages']} pages shorter. The 
{text('thm:main','main statement')}, {text('st:p1-signed:theorem','signed estimate')}
and {text('st:a28-optical-prefix:main','optical theorem')} have the same declaration
text as in the source snapshot. Some intermediate hypotheses and definitions
changed. The checks below concern the revised arguments.

**Scope.** The existence theorem concerns smooth one-ended maximal vacuum data with
finite $P_m$ at **every** order. It gives a common time and low bound from $M,\nu$,
higher bounds on that interval, a single weighted end atlas and labelled
comparison. The [second main theorem](GIVEN.md) gives low bounds on a
given smooth admissible development from $P_0$ and positive volume radius.
Each higher bound uses finiteness through its own order. Existence from
data of finite $P_0$ alone would require a further argument.

**Evidence.** Each [active entry](review-all.tsv) checks an inference on its
stated inputs, or checks the conventions and hypotheses of a definition or
remark. There are {rev['conditional']:,} such entries marked conditional and
{rev['repaired']} marked repaired, including clarifications and specializations.
No entry is currently classified as an [unresolved local inference](open-inferences.tsv).
A review can miss an implicit assumption, a nonuniform constant or a mismatch
between records. Library source inspection does not test type inference.
There is no machine verification, global gap-free certification or proof of
minimality. No Lean source was written or run.

## How the existence proof closes

1. Choose one {text('st:xt-208:preparation-exists','preparation')} before the
   physical datum. At given $M,\nu$ use {text('st:main:a-priori','the low estimate')}
   on either kind of interval. The constants are
   $K_0=38C_R M+1$, $v_*=\nu/(2C_V)$, $T_0=T_S(K_0,v_*)$ and
   $C=\max(1,228C_RM,C_V/\nu)$. The factor 228 is $12\cdot19$.
2. Choose the {text('st:zp-s208:prefix-estimate','higher estimates')} once with
   physical bounds $(C,C^{{-1}},T_0)$. Their premise includes a **finite**
   observer supremum on the closed prefix. The
   {text('st:xt-208:regular-seed','seed')} and the definition of a regular
   prefix establish finiteness before this estimate is applied.
3. At a hypothetical stopping time $r<T_0$, every positive smaller endpoint
   is reachable by restriction. Join cuts at $r(1-2^{{-i}})$ into the
   {text('st:fd208-1:cofinal-branch','half-open branch')}. At each $s<r$ use
   the regular cut at $(s+r)/2$. Its estimates use the same constants and
   transfer to the original full fibre. This supplies uniform bounds even
   though no terminal fibre at $r$ has yet been constructed.
4. Recover intrinsic sizes at each order and use
   {text('st:fd208-1:restart-family','a common restart width')} $\sigma>0$
   for that branch. At $s=r-\min(r/2,\sigma/4)$ the glued regular prefix
   reaches $c=s+\sigma>r$. Restrict to $(r+\min(c,T_0))/2$ to contradict
   the supremum. Thus {text('st:fd208-2:reach','the existence step')} reaches
   $T=T_0/2$ without assuming attainment of $T_0$.
5. Apply the estimates to the constructed prefix **before changing the
   carrier universe**. In the {text('st:a21-main:assembly','assembly')},
   the transported charts preserve tangent tests, metric derivatives,
   lengths, Borel volume, open balls and the observer integrals. The
   {text('st:zp-s030:strip','strip comparison')} on the common time set is
   applied directly in the main proof. With the second product denoted by
   $Y'$, the map from the constructed cut to the comparison is
   $Y'\circ Y^{{-1}}$, including the two attained caps when present.

## Reductions and hypothesis changes

* **One level-set proof.** The {text('st:scalar:level-bound','strict-level lemma')}
  uses $H(t)=\mu\{{v>t\}}^{{1/6}}$ and $(l-t)H(l)\le A H(t)^2$.
  If $\|v\|_6\le D$, the levels $b+4AD(1-2^{{-j}})/b$ give
  $H\le(D/b)2^{{-j}}$. Positivity of open volume upgrades the limit to a
  pointwise estimate. At $b=2\sqrt{{AD}}$ it gives $v\le4\sqrt{{AD}}$,
  with the zero cases treated first. This yields the explicit
  {text('st:fd016-2:modulus','Jacobi modulus')}
  $4S_*\sqrt{{C_E C_s B t}}$ from the weighted and unweighted source
  bounds. For the {text('st:coulomb-restart:sup-lemma','Coulomb estimate')}
  smooth truncation of one scalar projection and the one-form Sobolev
  bound give $C_\infty=4C_S^{{3/2}}$.
* **Scalar elliptic theory.** Use {text('sc:weighted-elliptic:euclidean','the scalar inverse')}
  at weight $-1/2$ and the {text('sc:weighted-elliptic:positive','anchored problem')}
  at $1/2$. This removes vector inversion from this part of the proof.
  The separate constraint extension retains the vector arguments it needs.
  The {text('sc:weighted-elliptic:local-recovery','local estimate')} now takes
  pointwise bounds on $Dg$ and $Z$ on the compact buffer and uses the
  divergence coefficient $\sqrt{{\det g}}\,g^{{-1}}$. When a family needs a
  common constant, its uniform bounds must be supplied on the same buffers.
  A bare $L^2$ bound on the potential would not supply this premise.
* **Positive lapse.** {text('sc:harnack:local','Local Harnack')} is specialized to
  the smooth strictly positive solution used in the
  {text('st:global-maximal:harnack','lapse application')}. Use one sixth moment of
  the centred logarithm, the even-power bound and
  {text('st:harnack:log-upper','the nested-cube argument')}. The gap between
  successive radii is at least $N/(8j^2)$. After squaring the local bound,
  the factor $j^6$ cancels against the logarithmic tail. A violation would
  force successive suprema past $\exp(j)$ inside a compact subcube.
* **One intrinsic induction.** At every $j\ge1$ obtain the differentiated
  Codazzi bound first. Div–curl then gives the missing $L^\infty$ estimate
  $Z$ on $\nabla^{{j-1}}k$. In the Gauss products put a positive derivative in
  $L^2$ and its partner in $L^\infty$. This bounds every product by
  $M(M+Z)$, including at $j=1$. The {text('st:fd206-1:higher','same update')}
  now works for every positive order and does not depend on the final order.
* **Regularity and coordinates.** {text('st:fm030-1:weak-limit','Weak extraction on an open set')}
  follows from the whole-space result after zero extension. Select the
  subsequence realizing the original lower limit first. The
  {text('st:fm198-1:matrix-root','matrix root')} uses six symmetric coordinates.
  The {text('st:fd008-1:volume','scaled measure')} is evaluated by the specific
  measure action. The {text('st:a2-curvature-atoms:background','product pushforward')}
  now explicitly requires both factors s-finite.
* **Windows, regularity and ends.** Induct on the whole union of the
  {text('st:fd195-1:iterate','windows')}. Transfer observer regularity to an
  {text('st:zp-s208:regular-transfer','already admissible target')} without
  transporting labels a second time. For the {text('st:fd208-2:join','end atlas')}
  freeze the transition at a single leaf. Cofinality there follows from
  compact caps and decreasing closed tails. Control the weighted fourth
  power directly by $\int w^2|u|^4\le\|u\|_2\|wu\|_6^3$.

## Accounting for the previous queue

The [decision table](closing-pass.tsv) includes removals. The [current pass](closing-review.tsv)
has the {len(q)-tot['retired']:,} retained queued items and three new lemmas.
The first review removed 45 queued and 24 previously reviewed labels.
It added three lemmas, giving 7,815 units for the construction.
The [a priori argument](given-review.tsv) added ten. The
[latest revision](readiness-changes.tsv) removed {qgone} more queued
and {len(gone)-qgone} more previously reviewed items. Both theorems
now use {s['working_units']:,} distinct units together. The
[change table](completion-delta.tsv)
tracks labels across the two editions, including the reasons for retirements.
The table below groups results by their original assignment. Some dependencies
moved in the new schedule.

| Original stage | Queued | Conditional | Repaired | Retired |
|---|---:|---:|---:|---:|
{coverage}
| **Total** | **{len(q):,}** | **{tot['conditional']:,}** | **{tot['repaired']}** | **{tot['retired']}** |

The labelled text fell from {old['working_active_bytes']:,} to {s['working_active_bytes']:,}
UTF-8 bytes in this pass. The original source route had {s['source_active']:,} labels
and {s['source_active_bytes']:,} bytes. These measurements omit the source's
duplicated reference appendices.

## Reading order for later formalization

The [split index](split-files.tsv) maps the {s['working_files']:,} section files to
their parent files. Each argument stays with its statement. The
[dependency order](completion-order.tsv) places each unit once at the first
milestone that needs it. The [batches](batches.tsv) list the earlier groups
needed by each group. For example, from the project or archive root run

~~~sh
python3 scripts/extract.py --batch 1 --inputs
python3 scripts/extract.py --batch {b['batches']} --inputs --library
python3 scripts/extract.py st:main:continuation --inputs
~~~

The first group contains the independent sphere calculation. The last
contains the second main theorem. The excerpts give the selected proofs and, with
the inputs flag, one copy of each directly cited external declaration. This
includes the two cited identities inside other proofs and the introductory
constraint equations when needed. The library flag appends source pointers.
Global conventions and implicit assumptions still require the surrounding text.

| Batches | Last required result of stage | New units | Cumulative |
|---|---|---:|---:|
{stages}

The [cost comparison](batch-cost.tsv) measures printed UTF-8 bytes, including
the source headers. At each stage the planner tries dependency depth,
earliest ready file position, and two depth-first traversals. The sphere
keeps its existing order. For every other stage the planner also tries
moving each complete argument between groups that have room for it.
An earlier group must include or follow every supplier. A later one
must include or precede every user. Moving earlier puts the argument last
in the new group and moving later puts it first. Accept moves that reduce
bytes, or preserve bytes and remove a group. Recalculate the cuts after
each pass and stop after eight passes or when the cost no longer falls.
The final schedule is separately checked against every dependency.

For a fixed order, each eligible last group has
cost equal to its complete arguments plus the union of its outside input
declarations. The minimum over preceding cut positions plus the previously
computed minimum gives the least total cost for that order. Ties prefer
fewer groups. A segment stops growing once a limit is exceeded because
replacing an input declaration by its complete proof cannot reduce the cost.

The targets are 24 KiB of selected arguments and 96 KiB including inputs.
The {b['oversize']} oversized singletons are flagged to keep whole proofs intact.
The largest excerpt with inputs is {b['largest_with_inputs_bytes']:,} bytes.
One argument per call with inputs would print {b['single_with_inputs_bytes']:,}
bytes. The selected {b['batches']:,} groups print {b['batched_with_inputs_bytes']:,}
bytes, a reduction of {pct:.1f}%. On this exact text the best fixed
orders at each stage cost {b['fixed_order_bytes']:,} bytes in total.
Regrouping saves {b['saved_by_regrouping']:,} more bytes. This does not predict model token usage
or establish a globally shortest mathematical proof.

## Foundation and remaining uncertainty

The [full source review](foundation-review.tsv) gives a grouped note for
all {follow['names']:,} distinct library references, with {follow['pairs']:,} pairs of
citing statements and names. The latest pass inspected {follow['followup_names']:,}
previously unmatched names or modules. See the [findings](READINESS.md) for
specific corrections and limitations. Add the option `--hypotheses` to an
excerpt command to include the notes for its named library inputs.

The [earlier review of the completion steps](closing-library.tsv) covers {len(full):,} distinct
names and modules across {sum(int(r['distinct_callers']) for r in full):,}
caller and name pairs. Each row gives the source location, callers and a
hypothesis or use note. The notes are grouped by name. They do not constitute
a separate typed verification of every occurrence. The
[whole-volume index](library-locations.tsv) gives a pinned location for
{len(loc):,} names and modules. Of these, {sum(v['method']=='lexical' for v in loc):,}
locations come from a unique declaration line under a reconstructed namespace.
A lexical match alone establishes neither the types nor the available instances.
See [individual citations](library-uses.tsv) and the [reader checks](reader-library.tsv).

The strongest remaining tests are compatibility across the whole construction.
In particular, the same choices must serve all later multipliers and all orders.
Each use of a completed measure needs the correct representative, each local
estimate needs the stated uniform constants, and every comparison of time
cuts needs the correct induced smooth structure. These checks are especially
important at the transition from the physical estimate to continuation.
"""
(out/'COMPLETION.md').write_text('\n'.join(l.rstrip() for l in report.splitlines())+'\n')

# The prescribed-development estimate is a second root, independent of thm:main.
a=json.loads((out/'given-summary.json').read_text())
reader={v['label']:v for v in rows(out/'given-development.tsv')}
x='thm:given-development'
given_ids={v['label'] for v in rows(out/'given-review.tsv')}
assert len(given_ids)==a['added']
links='\n'.join(f"| {text(k,'No. '+v['number'])} | {v['title']} | {v['page']} | {reader[k]['reader_page']} |"
                for k,v in p.items() if k in given_ids)
report=rf"""# Theorem {p[x]['number']} · A priori estimates on a given development

[Theorem and proof](../manuscript/{p[x]['file']}.tex#L{p[x]['start']}) · [Focused TeX reader](../reader/given/given-development.tex) · [Review of the ten arguments](given-review.tsv) · [Reading order](given-order.tsv)

## What changes in the assumptions

Both results concern smooth one-ended asymptotically flat maximal vacuum data.
They use the [same weighted end conditions](../manuscript/S001-01.tex#L{p['def:af-data']['start']}),
[volume radius](../manuscript/S001-01.tex#L{p['def:volume-radius']['start']}) and
[initial sizes](../manuscript/S001-01b-initial-size.tex#L{p['st:zp-s001:initial-size']['start']}).

| Question | Theorem 1.19 | Theorem 1.20 |
|---|---|---|
| What is given? | Initial data | Initial data and a smooth admissible normalized maximal development on $J$ |
| Are all higher initial sizes finite? | Required | No such assumption |
| What does the low estimate use? | $P_0\le M$ and $v_0\ge\nu>0$ | The same two bounds |
| What does the estimate at $m\ge1$ use? | The all-orders data class and the value of $P_m$ | Only $P_m<\infty$ in addition to the low hypotheses |
| What time is covered? | A constructed closed interval | Every available time in $J\cap[0,T]$, including any attained endpoint |
| What is asserted? | Existence, bounds, an end atlas and labelled comparison | Bounds on the prescribed solution |

The two positive time constants can differ. The construction uses half the
low time. The second theorem uses the entire low time, intersected with $J$.
Both time constants are uniform in the higher sizes. Neither theorem
constructs a development from arbitrary rough data with only finite $P_0$.

The benchmark is [Klainerman, Rodnianski and Szeftel, Theorem 2.2, footnote 14 and Remark 2.3](https://arxiv.org/pdf/1204.1767#page=8).
The manuscript spells out one choice of end and foliation hypotheses.
Part (2) bounds the **sum of the separate time suprema**, hence also the
supremum of their sum. Bounding each term by the prefix bound costs
$m+1$, absorbed into $A(m)$. No interchange of a sum and a supremum
as an equality is required. The result is an a priori statement. It does
not supply missing times when the given solution ends early.

## How to read the argument

Numbers agree in both volumes. The reader opens with the theorem and then
reproduces the quantitative inputs, the local argument and the restart.
Its external references point to the full companion volume.

| TeX | Argument | Full page | Reader page |
|---|---|---:|---:|
{links}

### Why the higher estimate can be applied

Fix one positive $m$ with $P_m<\infty$. The
{text('st:zp-s208:prefix-estimate','conditional estimate')} needs
$\sup_{{[0,a]}}H_m<\infty$. Using its conclusion to establish that
hypothesis would be circular. We establish the required finiteness in
two steps.

1. **Start on a short interval.** On the harmonic end use
   $p=m+1\ge2$ derivatives of $(Dg_0,k_0)$ from
   {text('st:fd205-1:harmonic-data','the fixed-order chart result')}.
   For each outer radius the cutoff data are smooth and constant
   off a compact set. Their higher derivatives can grow with the
   radius. Only the $H^2$ bound for the common time and the $H^p$
   bound for the graph current are uniform. In the borderline
   case $p=2$ the two first derivatives in the commutator pair
   in $L^3$ and $L^6$. The graph traces of curvature have one less
   unit of derivative weight, so one $L^2$ factor suffices there.
2. **Propagate at the first possible loss.** On each already finite
   initial segment use the same coefficient $B_m$. At the supremum of
   their endpoints, lower semicontinuity gives the same bound on the
   limiting leaf. The {text('st:a21-intrinsic-recovery:interval','intrinsic recovery theorem')}
   on that singleton gives finite $P_m$ on the leaf. The
   {text('st:classical-assembly:leaf-data','translated development')}
   therefore admits a fresh short segment of finite supremum.
   Its width may depend on the leaf. The maximum of two finite
   bounds extends the finite segment, a contradiction unless the
   chosen endpoint has been reached.

### Geometric and measure checks

* The clock reversal changes the terminal second form to $-k_0$.
  The corresponding wave velocity in the spatial block is $+2k_0$.
  The observer metric and acceleration are unchanged.
* The graph width is chosen before the outer radius. The tilt stays
  below $1/100$ and the causal speed is bounded by four while the
  radius expands with slope five. Vertical uniqueness allows a finite
  cover of the lifted closed ball for the continuation step.
* On a graph with slope at most one, the positive observer inverse
  has entries bounded by 16, and the induced volume density is at
  most 64. A rank $j+4$ array has $4^{{j+4}}$ entries. This gives
  the factor $64^{{j+5}}$ with every derivative slot retained,
  including at a cap.
* One metric per outer radius serves all centres. The $8^3$ lattice
  classes allow disjoint patching within each class. The exhaustion
  is applied to the fixed physical integral. Neither the comparison
  metrics nor the graph charts have to converge as the radius grows.
* In normal labels the ratio of the two volume densities is continuous.
  Fatou on the label space, commutation of extended roots with lower
  limits and Fatou on a finite counting space give the needed lower
  semicontinuity without a prior full-leaf bound.

## Verification and cost

The two theorem graphs share {a['shared']:,} units. The first uses
{a['construction']:,} and the second uses {a['given']:,}. The combined
edition contains {s['working_units']:,}. The {a['added']} extra units
include six restored arguments, a graph comparison lemma, two propagation
lemmas and the new theorem. The proof of Theorem 1.20 uses shared results
directly and is independent of Theorem 1.19. The local
finiteness argument has no dependency on either main theorem, the
higher-choice record or the conditional prefix estimate.

[Direct shared inputs](given-inputs.tsv) · [Pinned library notes](given-library.tsv) · [Statement order](given-order.tsv) · [Proof batches](batches.tsv)

The new units directly cite {a['direct_old_inputs']} previously active
arguments and {a['direct_library_names']} distinct library names. The
checks compare declarations and hypotheses against the pinned source,
verify the direct references and their order, and check the numerical
margins. The first addition of the new theorem preserved the original
7,815 units of the construction. The [later revisions](readiness-changes.tsv)
track each replacement and retirement separately. Both main theorem texts
are unchanged. For all {follow['identical']:,} unedited units the hashes of
their texts and direct dependency lists agree with the two-theorem baseline. The full
upstream argument still requires independent verification. This is a
mathematical and source audit with no proof-assistant certification.

The additional arguments occupy groups {a['given_batches'][0]}–{a['given_batches'][-1]}.
To obtain the extra work alone, or with each external input stated once,
use these commands from the archive root.

~~~sh
python3 scripts/extract.py thm:given-development --closure --after thm:main
python3 scripts/extract.py --stage given_development --inputs
~~~
"""
(out/'GIVEN.md').write_text(report)
