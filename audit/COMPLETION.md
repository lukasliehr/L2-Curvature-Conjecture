# Review of the two theorem routes

**16 December 2026 · Working TeX edition**

[Latest checks of the proof and its foundations](READINESS.md) · [Theorem 1.19, uniform existence](../manuscript/S001-01d-main.tex) · [Theorem 1.20, prescribed solution](GIVEN.md)

All 2,220 statements in the previous queue have a recorded mathematical assessment.
The resulting candidate is 89 pages shorter. The
[main statement](../manuscript/S001-01d-main.tex#L1), [signed estimate](../manuscript/S136-05l-signed-estimate.tex#L3)
and [optical theorem](../manuscript/S152-04g-optical-output.tex#L1) have the same declaration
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
remark. There are 7,276 such entries marked conditional and
522 marked repaired, including clarifications and specializations.
No entry is currently classified as an [unresolved local inference](open-inferences.tsv).
A review can miss an implicit assumption, a nonuniform constant or a mismatch
between records. Library source inspection does not test type inference.
There is no machine verification, global gap-free certification or proof of
minimality. No Lean source was written or run.

## How the existence proof closes

1. Choose one [preparation](../manuscript/S208-04d-registration.tex#L347) before the
   physical datum. At given $M,\nu$ use [the low estimate](../manuscript/S208-05.tex#L94)
   on either kind of interval. The constants are
   $K_0=38C_R M+1$, $v_*=\nu/(2C_V)$, $T_0=T_S(K_0,v_*)$ and
   $C=\max(1,228C_RM,C_V/\nu)$. The factor 228 is $12\cdot19$.
2. Choose the [higher estimates](../manuscript/S208-05b-prefix-estimate.tex#L1) once with
   physical bounds $(C,C^{-1},T_0)$. Their premise includes a **finite**
   observer supremum on the closed prefix. The
   [seed](../manuscript/S208-05c-fixed-partition.tex#L91) and the definition of a regular
   prefix establish finiteness before this estimate is applied.
3. At a hypothetical stopping time $r<T_0$, every positive smaller endpoint
   is reachable by restriction. Join cuts at $r(1-2^{-i})$ into the
   [half-open branch](../manuscript/S208-05c-fixed-partition.tex#L215). At each $s<r$ use
   the regular cut at $(s+r)/2$. Its estimates use the same constants and
   transfer to the original full fibre. This supplies uniform bounds even
   though no terminal fibre at $r$ has yet been constructed.
4. Recover intrinsic sizes at each order and use
   [a common restart width](../manuscript/S208-05c-fixed-partition.tex#L379) $\sigma>0$
   for that branch. At $s=r-\min(r/2,\sigma/4)$ the glued regular prefix
   reaches $c=s+\sigma>r$. Restrict to $(r+\min(c,T_0))/2$ to contradict
   the supremum. Thus [the existence step](../manuscript/S208-06b-end-atlas.tex#L176) reaches
   $T=T_0/2$ without assuming attainment of $T_0$.
5. Apply the estimates to the constructed prefix **before changing the
   carrier universe**. In the [assembly](../manuscript/S208-06b-end-atlas.tex#L286),
   the transported charts preserve tangent tests, metric derivatives,
   lengths, Borel volume, open balls and the observer integrals. The
   [strip comparison](../manuscript/S030-02e-strip.tex#L4) on the common time set is
   applied directly in the main proof. With the second product denoted by
   $Y'$, the map from the constructed cut to the comparison is
   $Y'\circ Y^{-1}$, including the two attained caps when present.

## Reductions and hypothesis changes

* **One level-set proof.** The [strict-level lemma](../manuscript/S006-02.tex#L74)
  uses $H(t)=\mu\{v>t\}^{1/6}$ and $(l-t)H(l)\le A H(t)^2$.
  If $\|v\|_6\le D$, the levels $b+4AD(1-2^{-j})/b$ give
  $H\le(D/b)2^{-j}$. Positivity of open volume upgrades the limit to a
  pointwise estimate. At $b=2\sqrt{AD}$ it gives $v\le4\sqrt{AD}$,
  with the zero cases treated first. This yields the explicit
  [Jacobi modulus](../manuscript/S016-04c-central.tex#L180)
  $4S_*\sqrt{C_E C_s B t}$ from the weighted and unweighted source
  bounds. For the [Coulomb estimate](../manuscript/S043-01b-inverse-prop.tex#L224)
  smooth truncation of one scalar projection and the one-form Sobolev
  bound give $C_\infty=4C_S^{3/2}$.
* **Scalar elliptic theory.** Use [the scalar inverse](../manuscript/S016-01b-conventions.tex#L166)
  at weight $-1/2$ and the [anchored problem](../manuscript/S016-01d-anchored-space.tex#L65)
  at $1/2$. This removes vector inversion from this part of the proof.
  The separate constraint extension retains the vector arguments it needs.
  The [local estimate](../manuscript/S016-02b-recover-buffer.tex#L51) now takes
  pointwise bounds on $Dg$ and $Z$ on the compact buffer and uses the
  divergence coefficient $\sqrt{\det g}\,g^{-1}$. When a family needs a
  common constant, its uniform bounds must be supplied on the same buffers.
  A bare $L^2$ bound on the potential would not supply this premise.
* **Positive lapse.** [Local Harnack](../manuscript/S012-01d-subsolutions.tex#L73) is specialized to
  the smooth strictly positive solution used in the
  [lapse application](../manuscript/S181-01c-leaf-data.tex#L233). Use one sixth moment of
  the centred logarithm, the even-power bound and
  [the nested-cube argument](../manuscript/S012-01d-subsolutions.tex#L27). The gap between
  successive radii is at least $N/(8j^2)$. After squaring the local bound,
  the factor $j^6$ cancels against the logarithmic tail. A violation would
  force successive suprema past $\exp(j)$ inside a compact subcube.
* **One intrinsic induction.** At every $j\ge1$ obtain the differentiated
  Codazzi bound first. Div–curl then gives the missing $L^\infty$ estimate
  $Z$ on $\nabla^{j-1}k$. In the Gauss products put a positive derivative in
  $L^2$ and its partner in $L^\infty$. This bounds every product by
  $M(M+Z)$, including at $j=1$. The [same update](../manuscript/S206-02c-norm-sum.tex#L472)
  now works for every positive order and does not depend on the final order.
* **Regularity and coordinates.** [Weak extraction on an open set](../manuscript/S030-02b-segment-taylor.tex#L389)
  follows from the whole-space result after zero extension. Select the
  subsequence realizing the original lower limit first. The
  [matrix root](../manuscript/S198-02.tex#L43) uses six symmetric coordinates.
  The [scaled measure](../manuscript/S008-02.tex#L200) is evaluated by the specific
  measure action. The [product pushforward](../manuscript/S193-01e-background.tex#L1)
  now explicitly requires both factors s-finite.
* **Windows, regularity and ends.** Induct on the whole union of the
  [windows](../manuscript/S195-02d-forcing-setting.tex#L499). Transfer observer regularity to an
  [already admissible target](../manuscript/S208-05b-prefix-estimate.tex#L414) without
  transporting labels a second time. For the [end atlas](../manuscript/S208-06.tex#L289)
  freeze the transition at a single leaf. Cofinality there follows from
  compact caps and decreasing closed tails. Control the weighted fourth
  power directly by $\int w^2|u|^4\le\|u\|_2\|wu\|_6^3$.

## Accounting for the previous queue

The [decision table](closing-pass.tsv) includes removals. The [current pass](closing-review.tsv)
has the 2,170 retained queued items and three new lemmas.
The first review removed 45 queued and 24 previously reviewed labels.
It added three lemmas, giving 7,815 units for the construction.
The [a priori argument](given-review.tsv) added ten. The
[latest revision](readiness-changes.tsv) removed 5 more queued
and 22 more previously reviewed items. Both theorems
now use 7,798 distinct units together. The
[change table](completion-delta.tsv)
tracks labels across the two editions, including the reasons for retirements.
The table below groups results by their original assignment. Some dependencies
moved in the new schedule.

| Original stage | Queued | Conditional | Repaired | Retired |
|---|---:|---:|---:|---:|
| Common spacetime | 103 | 103 | 0 | 0 |
| Atlas development | 410 | 317 | 73 | 20 |
| Reference buffers | 419 | 396 | 23 | 0 |
| Reference budgets | 319 | 306 | 13 | 0 |
| Reference improvement | 57 | 53 | 4 | 0 |
| Reference units | 122 | 113 | 9 | 0 |
| Registered windows | 282 | 251 | 16 | 15 |
| Signed units | 235 | 226 | 9 | 0 |
| Common preparation | 73 | 63 | 6 | 4 |
| Low estimates | 2 | 0 | 2 | 0 |
| Prefix estimate | 137 | 120 | 13 | 4 |
| Assembly | 54 | 33 | 14 | 7 |
| Main | 7 | 6 | 1 | 0 |
| **Total** | **2,220** | **1,987** | **183** | **50** |

The labelled text fell from 29,925,827 to 29,453,902
UTF-8 bytes in this pass. The original source route had 8,626 labels
and 33,136,182 bytes. These measurements omit the source's
duplicated reference appendices.

## Reading order for later formalization

The [split index](split-files.tsv) maps the 1,462 section files to
their parent files. Each argument stays with its statement. The
[dependency order](completion-order.tsv) places each unit once at the first
milestone that needs it. The [batches](batches.tsv) list the earlier groups
needed by each group. For example, from the project or archive root run

~~~sh
python3 scripts/extract.py --batch 1 --inputs
python3 scripts/extract.py --batch 1504 --inputs --library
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
| 1 | [Sphere](../manuscript/S115-05g-mask.tex#L121) | 12 | 12 |
| 2–623 | [Optical improvement](../manuscript/S152-04c-first-contact.tex#L118) | 3,322 | 3,334 |
| 624–739 | [Optical prefix](../manuscript/S152-04g-optical-output.tex#L1) | 677 | 4,011 |
| 740–826 | [Angular assembly](../manuscript/S115-04f-angular-assembly.tex#L208) | 416 | 4,427 |
| 827–895 | [Signed hypotheses](../manuscript/S147-06f-domain-verification.tex#L1) | 343 | 4,770 |
| 896–918 | [Signed estimate](../manuscript/S136-05l-signed-estimate.tex#L3) | 135 | 4,905 |
| 919–920 | [Radial pairing](../manuscript/S135-02c-radial-density.tex#L161) | 17 | 4,922 |
| 921–957 | [Normal estimate](../manuscript/S135-02.tex#L342) | 201 | 5,123 |
| 958–972 | [Preparation](../manuscript/S147-07b-preparation.tex#L1) | 51 | 5,174 |
| 973–978 | [Cell errors](../manuscript/S147-02c-localized-pairing.tex#L129) | 33 | 5,207 |
| 979–1051 | [Spectral errors](../manuscript/S180-06e-spectral-errors.tex#L1) | 359 | 5,566 |
| 1052–1066 | [Common spacetime](../manuscript/S034-07f-paired.tex#L207) | 103 | 5,669 |
| 1067–1136 | [Atlas development](../manuscript/S203-02.tex#L130) | 402 | 6,071 |
| 1137–1212 | [Reference buffers](../manuscript/S198-03f-main.tex#L1) | 428 | 6,499 |
| 1213–1265 | [Reference budgets](../manuscript/S179-02f-main.tex#L1) | 319 | 6,818 |
| 1266–1279 | [Reference improvement](../manuscript/S180-02c-bilinear.tex#L369) | 57 | 6,875 |
| 1280–1326 | [Reference units](../manuscript/S180-07e-existence.tex#L1) | 144 | 7,019 |
| 1327–1381 | [Registered windows](../manuscript/S188-02b-fill.tex#L250) | 272 | 7,291 |
| 1382–1435 | [Signed units](../manuscript/S208-04b-ray-bases.tex#L136) | 240 | 7,531 |
| 1436–1445 | [Common preparation](../manuscript/S208-04d-registration.tex#L347) | 14 | 7,545 |
| 1446–1449 | [Low estimates](../manuscript/S208-05.tex#L94) | 16 | 7,561 |
| 1450–1486 | [Prefix estimate](../manuscript/S208-05b-prefix-estimate.tex#L1) | 173 | 7,734 |
| 1487–1497 | [Assembly](../manuscript/S208-06b-end-atlas.tex#L286) | 47 | 7,781 |
| 1498–1499 | [Main](../manuscript/S001-01d-main.tex#L1) | 7 | 7,788 |
| 1500–1504 | [Given development](../manuscript/S001-01e-given-development.tex#L10) | 10 | 7,798 |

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
The 43 oversized singletons are flagged to keep whole proofs intact.
The largest excerpt with inputs is 198,616 bytes.
One argument per call with inputs would print 163,457,737
bytes. The selected 1,504 groups print 98,226,988
bytes, a reduction of 39.9%. On this exact text the best fixed
orders at each stage cost 104,190,027 bytes in total.
Regrouping saves 5,963,039 more bytes. This does not predict model token usage
or establish a globally shortest mathematical proof.

## Foundation and remaining uncertainty

The [full source review](foundation-review.tsv) gives a grouped note for
all 3,225 distinct library references, with 15,374 pairs of
citing statements and names. The latest pass inspected 1,832
previously unmatched names or modules. See the [findings](READINESS.md) for
specific corrections and limitations. Add the option `--hypotheses` to an
excerpt command to include the notes for its named library inputs.

The [earlier review of the completion steps](closing-library.tsv) covers 1,141 distinct
names and modules across 3,019
caller and name pairs. Each row gives the source location, callers and a
hypothesis or use note. The notes are grouped by name. They do not constitute
a separate typed verification of every occurrence. The
[whole-volume index](library-locations.tsv) gives a pinned location for
3,225 names and modules. Of these, 2,562
locations come from a unique declaration line under a reconstructed namespace.
A lexical match alone establishes neither the types nor the available instances.
See [individual citations](library-uses.tsv) and the [reader checks](reader-library.tsv).

The strongest remaining tests are compatibility across the whole construction.
In particular, the same choices must serve all later multipliers and all orders.
Each use of a completed measure needs the correct representative, each local
estimate needs the stated uniform constants, and every comparison of time
cuts needs the correct induced smooth structure. These checks are especially
important at the transition from the physical estimate to continuation.
