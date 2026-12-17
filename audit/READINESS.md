# Readiness of the two theorem routes

**16 December 2026.** The current TeX is a candidate for formalization. Both
main statements are unchanged. This pass found mathematical mismatches
even though the earlier checklist had no open rows. The new checks
identify the sources and hypotheses of the revised steps. They cannot establish
that every proof follows from mathlib.

[Theorem 1.19](../manuscript/S001-01d-main.tex#L1) constructs a closed development for smooth
one-ended data with all initial sizes finite. [Theorem 1.20](../manuscript/S001-01e-given-development.tex#L10)
estimates a given smooth admissible development. At order zero it uses the
low size and positive volume radius. At each higher order it needs finiteness
through that order only. Neither theorem establishes existence from low
regularity data alone. See the [scope comparison](GIVEN.md).

## What was checked

| Check | Result |
|---|---:|
| Statements, definitions and remarks reached from the two theorems | 7,798 |
| Text and direct citation lists unchanged from the previous two-theorem edition | 7,658 |
| Edited units, each with a separate reason | 140 |
| Arguments no longer needed by either theorem | 27 |
| Net reduction in bytes of labelled TeX | 146,875 |
| Current library names and modules with source and use notes | 3,225 |
| Distinct pairs of citing unit and library name | 15,374 |
| Occurrences of named library citations in the units | 17,929 |

The [changes](readiness-changes.tsv) give the old and current locations,
added and removed direct inputs, and the mathematical reason for each edit
or omission. The [counts by target](readiness-routes.tsv) distinguish work
saved in a single subproof from work shared by the two theorems. In particular,
a lemma reused from another chapter may enter a smaller proof while
reducing the total. The [current hashes](unit-hashes.tsv) cover each
unit and its sorted direct input list. The [reading order](COMPLETION.md)
handles the two theorem roots without requiring one as a premise of the other.

The [declaration comparison](declaration-changes.tsv) separates changes of
statement from changes in the proof or in the Uses annotation. Of
140 edited units, 39 changed somewhere in the declaration
block, including headings and cross-references. Six intermediate results
were specialized. The [caller checks](specialization-uses.tsv) cover all
18 direct applications of these six results. For example, the
two remaining uses of the Hessian estimate take smooth metrics. Its
separate continuity estimate is still available for nonsmooth inputs.
For the frequency calculation only the coupled inverse is needed. The
coarea estimate is first used on smooth inputs away from zero frequency.
The inequality for the complete two-row operator then passes by density.

The [additional source review](source-followup.tsv) examined 1,832
names and modules that previously had a lexical or module location outside
the earlier focused source checks. They accounted for 4,166
mentions in 3,531 statement and name pairs. The review
flagged 14 entries for correction and 3 for removal.
The table records the original issue even when another occurrence of a
name survives. The [consolidated source review](foundation-review.tsv)
records the current uses. It includes 2 newly cited names
and omits the 14 no longer used.

The [schedule comparison](batch-cost.tsv) measures repeated prerequisites
in complete excerpts. On this edition, choosing the best of four fixed
orders in each stage costs 104,190,027 bytes. Moving whole
arguments inside the same stage and rechecking the cut positions saves
5,963,039 further bytes, giving 1,504 groups
and 98,226,988 bytes including inputs. This measures
text volume. It does not predict the number of tokens for a formalization.

## Places where source hypotheses mattered

| Issue | Resolution |
|---|---|
| The [permutation result](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Analysis/Analytic/IteratedFDeriv.lean#L281) requires analytic regularity. Smoothness alone does not provide it. | Apply [finite-order commutation](../manuscript/S031-01.tex#L408) to tuples of real directions. Reuse the [coordinate estimates](../manuscript/S011-01c-op-ibp.tex#L230) for complex-valued tests via the underlying real space. The [plane seminorms](../manuscript/S025-01c-plane-action.tex#L341) now use the actual topology theorem. |
| The cited finrank result assumes a subsingleton scalar ring and gives rank one. The argument needs zero-dimensional subspaces. | The [index calculation](../manuscript/S009-01d-closed-range.tex#L232) uses the finite submodule criterion for zero dimension. The [level coordinates](../manuscript/S020-01b-calculus-bridges.tex#L186) compute the kernel dimension by rank-nullity. |
| The [orthogonal complement equivalence](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Analysis/InnerProductSpace/Projection/Submodule.lean#L107) presupposes a projection. A range being tested for density may not be closed. | In the [scale argument](../manuscript/S062-01.tex#L376) take a second orthogonal complement to get the closure. The separate [spectral bound](../manuscript/S024-01.tex#L16) now derives nontriviality from an actual spectral point before invoking the norm-one instance. |
| Completion and restriction were being interchanged in a null-set argument. | In [interval substitution](../manuscript/S160-01.tex#L434) first prove preservation of null sets using a Borel hull. Extend by zero on the full completed line before using [measurability under almost-everywhere equality](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/MeasureTheory/Measure/NullMeasurable.lean#L447). In [product integration](../manuscript/S028-01.tex#L40) impose s-finiteness of both measures when reversing order. |
| Smooth partitions and chart cutoffs had stronger prerequisites than needed. | Construct [a finite partition](../manuscript/S006-01.tex#L473) near the compact support with chart cutoffs. The [smoothing argument](../manuscript/S093-02b-weighted-tests.tex#L222) chooses a Borel version and estimates the convolution in the norm before passing to classes. |

The nonnegative scalar radius in the [series estimates](../manuscript/S081-01.tex#L130)
and normality in [compact approximation](../manuscript/S055-01.tex#L268)
are now stated explicitly. Each of these checks concerns a mathematical
hypothesis, beyond whether a declaration of the right name exists.

## Cross-chapter checks

**Registered intervals.** A terminal size had been indexed only at widths
$b-a\le c_1r\tau_g$. The application quantifies over
$0<b-a\le c_1r$. A bound on the thickness $C(b-a)/r$ does not
by itself imply the narrower width test. The
[revised cap lemma](../manuscript/S195-03b-selection.tex#L298) defines the local norm
on the entire needed domain. Field (i) of the
[family definition](../manuscript/S188-01c-ball-projection.tex#L279) gives each actual chart,
its bounds and the selected extension. Smoothness on a compact inner
ball makes the local norms finite even above the controlled order. The
whole-leaf comparison at those orders remains in the extended nonnegative
reals. The [radius choice](../manuscript/S195-03.tex#L409) no longer includes
a second radius for the same cap.

**Scaling and time.** On a three-dimensional slice the rescaling gives
$r^{j+1/2}$ at derivative order $j$. For $r\le1$ the initial normalized sum
is at most $\sqrt r\,P_j$. Undoing the smallest weight on orders through
$j$ thus costs at most $r^{-j}$. The physical radius is fixed before the
datum. Higher orders can shorten the step width in the
[finite iteration](../manuscript/S195-02d-forcing-setting.tex#L499). With width $d>0$, the positive
endpoint $s_1$ needs $\lceil s_1/d\rceil$ steps, including when $s_1/d$
is an integer. This is at most $\lceil T_{\rm low}/d\rceil$. At low
order the [standing bootstrap](../manuscript/S181-03f-a-priori.tex#L1) now returns
the full intrinsic sum. The [physical estimate](../manuscript/S208-05.tex#L94)
uses this conclusion once. Its initial and final factors give $19(1+11)=228$.

**Optical preparation.** The relevant
[input record](../manuscript/S147-04.tex#L1) contains independent
distortion and $M^2\epsilon$ tests. Indeed,
$M^2\epsilon/\eta=M/C_0$ when $\eta=C_0M\epsilon>0$.
A threshold for $\eta$ alone is insufficient with arbitrary $M$.
The [angular chart proof](../manuscript/S147-05.tex#L1) adjoins parameters
before applying the inverse theorem, so no globally smooth choice of
frame on the sphere is needed. In a fixed chart the transition of
transported labels is independent of time. The
[coefficient estimate](../manuscript/S139-01d-spatial.tex#L1) now uses
the existing short-face magnitude lemma on the same initial interpolation
pair. Restriction to a shorter time interval comes after the estimate.
The [preparation theorem](../manuscript/S147-07b-preparation.tex#L1) assembles
the five fields on the same data. The zero-cap case keeps the positive
slab size as divisor. The case of a singleton time cut retains its initial
trace while the time integral vanishes.

**Harmonic coordinates.** In the
[common chart](../manuscript/S019-01d-harmonic-condition.tex#L323) first obtain one
locally uniform subsequence. Interpolation gives Cauchy gradients in
$L^4$. Subtract the Ricci equations and apply the interior Hessian
estimate on a smaller ball. This makes the Hessians Cauchy before the
weak derivative identities are passed to the limit. The limit is made
[smooth](../manuscript/S019-02f-ricci-flat-smooth.tex#L1) before differentiating the
[limit metric identity](../manuscript/S019-03c-metric-limits.tex#L231). The only
uses of the specialized Hessian input involve smooth chart metrics.
The continuous representative estimate still accepts general $H^2$ data.
The [two distances](../manuscript/S019-03c-metric-limits.tex#L391) are compared using
finite chains of sample centres. For a fixed number $m$ of links, the
extra cost $4m\,2^{-n}$ tends to zero with the net scale. The
[positive radius proof](../manuscript/S019-01e-smooth-correction.tex#L146) reuses the
small correction at tolerance $\min(\epsilon,\epsilon_1)$.

**Extension.** The [extension](../manuscript/S053-03e-momentum-step.tex#L299)
requires smoothness on a neighbourhood of the closed ball, with constraints
on the open ball. The smallness condition tests the perturbation of the
Euclidean metric and the second form. One correction is selected before
the higher derivative bounds. The [radial coefficient](../manuscript/S053-03d-polar-coefficients.tex#L388)
is recovered by varying the scalar by $(r-r_0)^2/2$ at radius $r_0$.
Only the second radial derivative changes there, so the existing smooth
polar curvature formula gives $-4a_f^{-2}$. In passing to the
[end norms](../manuscript/S034-03c-speed.tex#L119), use
$w=(1+|x|^2)^{1/2}\le1+|x|\le\sqrt2\,w$. The undifferentiated
metric term is the only one with a negative weight exponent.

**Prescribed development.** Apply the higher estimate only on prefixes
where the required supremum is finite. At a candidate loss time, the
pointwise observer bound and intrinsic recovery give finite initial
size at that order. The [local restart](../manuscript/S001-01j-propagation.tex#L37)
in the translated leaf labels uses a fresh preparation. Its duration
may depend on the leaf. The transfer back uses the same original time
slices and all ambient tensor slots. No higher-order initial bound is
inserted in this step.

**Fourier inversion.** The high-frequency first row is compared with the
flat transform after cancellation on a smooth core supported away from zero.
The two weights gain one and three powers of the frequency. Truncated
kernels are compact with the required derivative bounds. Their omitted tails
converge uniformly in the homotopy parameter. The coupled operator suffices
for the initial inverse. An additional single-branch index theorem has
no remaining consumer. The fixed-datum regularity result puts the solution
in the order-one space before the quantitative bound is applied. Summing
over two signs and twelve components costs $\sqrt{24}$. With
$e=(1+C_{\rm co})C_F\varepsilon$ the coefficient to absorb is at most
$4\sqrt{24}e\le28e\le1/2$. This gives the gradient estimate with factor
$8$, hence the advertised $8\sqrt2$.

**Choice of chart constants.** Preserve both chart tolerances when the
low preparation already fixed them. At $M_a=aM$, $a=1,2$, the three
sizes are $am$, $a\eta$ and $a^2M^2\epsilon$. The condition
$\eta_{\rm u}\max(1,M/C_0)\le\delta_{\rm pre}$ controls $\eta$ and
$M^2\epsilon$ separately. The factor $1/4$ in the common minimum then
covers the larger squared multiplier. For higher orders it is the step
length that may depend on the order.

**Uniqueness.** Use the scalar maximum principle on each connected,
noncompact leaf. A value of the lapse above one forces an attained
maximum by normalization at infinity. Its Laplacian is nonnegative, so
constancy would contradict the exterior bound. This argument needs the
lapse limit at that time only. In comparing two solutions with the same
labels, equality of the product metrics gives equality of the positive
lapses and of the spatial blocks. Their time variation recovers the
second forms at an interior supremum. A restart is needed only there.
At an attained final cap, continuity of the product metric suffices.

**Starting lemmas.** A separate check looked for inferences with no
recorded statement or library input. In the weighted estimates, several
abbreviations referred back to a summary that itself cited their proofs.
The elementary spectral, adjugate and finite-sum arguments now cite the
underlying facts directly. Other uses name the correct background
remark so the excerpt selector includes it. Open-set integration by parts
now supplies the classical-to-weak derivative identities on every
positive-dimensional Euclidean domain. A second derivation of the
three-dimensional curvature identity has been removed. The antipodal
field identities are proved at the point where they enter the signed
leaf estimates.

**Gradient dual and spectral zero.** For the scalar realization the
Hermitian gradient form is linear in its first slot. Its coordinate
integrand is $g^{ij}\partial_i v\,\overline{\partial_j w}$. There is
exactly one conjugation. The truncated integrals exist for leaf
$L^2$ inputs. Their limit in $L^2$ is only taken on its domain of
convergence. For example, on Euclidean three-space the Fourier profile
$|\xi|^{-1}\mathbf 1_{0<|\xi|<1}$ has squared integral
$4\pi\int_0^1 dr$. The inverse half-power of the positive Laplacian
would give $4\pi\int_0^1 r^{-2}\,dr$ instead, which diverges. A
bound on the gradient of a truncation does not establish convergence of
the truncation itself. The energy-dual construction uses the compact-test
Sobolev inequality and a bounded gradient functional.

**Angular cancellation.** Check both orders of the separated pair.
The first comparison is paid once per unordered pair, and the two
ordered weights are equal. The source and geometry terms are paid
separately in each order. The resulting coefficient is
$K_F/2+2K_S+4K_G$. The spherical argument uses a finite polynomial
for each mask. There is no singular limit on the angular diagonal.
The change of variables, radial Plancherel and coarea give the numerical
factor $48(16/15)^2(129/128)=1376/25<56$ multiplying $\pi^2 C_P^2$.
The later extension uses convergence in the two weighted input norms
and the actual initial traces before passing to weak identities.

**Cofinal cuts.** On the half-open branch, use an open time window
from a longer cut at every included time. Its whole fibre transfers
completeness. The fixed transition joining the end charts is taken at
an included common leaf. The estimates on the two weighted spaces
must hold on that same chart transition. The final change of carrier
comes after the higher-order estimates, so it requires no new common
choice of constants.

## Reproducible checks

The [starting points](starting-points.tsv) list the units without a
recorded statement input. Nineteen elementary lemmas and fifteen
definitions in this list have no named library citation. Their local
arguments and conventions are included in the table. The other
starting points cite library declarations or modules directly.
The count concerns explicit citations and does not infer a minimal
set of prerequisites.

Run [the independent checks](../scripts/check_foundations.py) from
the workspace or the portable archive.

~~~sh
python3 scripts/check_foundations.py
~~~

This checks the cross-reference targets of every extracted declaration,
including equations proved inside other arguments. It also checks the
revised dependency choices in the weighted calculus and the normal-flow
data. For the curvature identity the program tests all 81 tensor entries
on each of the six basis arrays of symmetric forms on the exterior square
in dimension three. The identity is linear in the array. The scalar checks
use exact rational arithmetic for the chart radius, exponents, absorption
and angular constants. These are independent checks of the displayed
models. A person still has to compare their interpretation with the text.

## Additional scope checks

* The construction route starts with a smooth germ. Finite intrinsic
  sizes at all orders are used here, including for the high-derivative
  end bounds. On a chart overlap the gauge comparison extends the
  spatial transition by wave coordinates with zero initial time
  derivative. A time-independent change of spatial coordinates would
  need a separate justification of the gauge condition.
* The radial estimate uses both full slice charts. On compact label
  regions, the transported transition is fixed in time. The projected
  scalar pairing uses the density $bJ$. The second reconstruction
  uses $4N^2=B^2+L^2-2BL-[L,B]$ with $[L,B]=LB-BL$.
  The identity is valid without commuting the two operators.
  Initial traces remain on the actual cap when an interior test is
  extended by zero from a positive restriction.
* The source inspection distinguishes module references from named
  lemmas. Each of the 26 generated-name entries points to an instance,
  derivation or generating declaration. The twelve core source locations
  were also checked at the required toolchain tag. A source location
  alone does not determine the generated name accepted by an elaborator.

## Endpoint and weight tests

**Zero data and equality in the initial tests.** Take the Euclidean metric
and zero second form on $\mathbb R^3$. Balls have volume $4\pi r^3/3$,
so the extreme tests $M=0$ and $\nu=4\pi/3$ can hold together. All
initial curvature sizes vanish. In the proof $K_0=38C_RM+1$ stays
positive. If $v_0=\nu$ in real values, the lower target
$v_0/C_V=2v_*$ still strictly exceeds $v_*$. The strict improvements
therefore remain available at both endpoints. In the higher estimates,
one must handle $P_0=0$ before taking ratios. Nonnegativity and the
smooth representatives give $\operatorname{Ric}=0$ and $\nabla k=0$
pointwise. The scalar constraint then gives $k=0$. In particular no
positive initial higher size can accompany a zero initial low size here.

**Open or very short lifespans.** A forward interval contains a positive
time $d$. For an included $s\le T$, order convexity gives an included
positive right endpoint $b=\max(s,\min(d,T))\le T$. This is enough for the
closed-prefix argument, even at $s=0$. It never requires evaluating
the solution on a missing terminal fibre. Lower semicontinuity enters
only at times already in the closed interval. The extra estimate for
$\sum_{j=0}^m\sup_s N_j(s)$ costs the factor $m+1$ because each $N_j$
is bounded by the same nonnegative observer sum.

**Weighted inverse.** For a power $r^a$ in dimension three the tail of
the squared zeroth-order norm at weight $\delta$ is comparable to
$\int_1^\infty r^{2(a-\delta)-1}\,dr$. Equality $a=\delta$ already
diverges. Thus constants are excluded at weight $-1/2$. When working at
positive weight $1/2$, the separate anchored calculation fixes the
constant. The [central scalar inverse](../manuscript/S016-03c-scalar-critical.tex#L1)
and the [shifted Jacobi inverse](../manuscript/S016-04b-weaker.tex#L1)
have different domains. The shifted theorem gives embeddings for
$-1/2\le\delta<0$ and invertibility at one sufficiently small shift.
In applying it one must keep this same shift. Smoothness near infinity
alone gives no integrable bound near the inner boundary of an exterior
chart. The end construction uses the full exterior norms and compact
buffers for the partitions.

**Lower lapse bound.** The [logarithmic iteration](../manuscript/S012-01d-subsolutions.tex#L27)
uses $r_j=3/4-N/(4j)$ with $j\ge N\ge1$. The successive gap is at least
$N/(8j^2)$. After squaring the local estimate this costs $j^6$.
The measure bound on $\{\log w>j/2\}$ contributes $j^{-6}$, and the
other part uses $j^6e^{-j}\le6^6$. The entire iteration lies in one
compactly contained cube. For the [small reference leaf](../manuscript/S154-02d-comparable-leaf.tex#L32)
the independent quantitative test is $9S^3\eta^2\le\log 2$. This supplies
the factor $1/2$ on the actual reference unit. It is important to
distinguish this bound from a relative-gradient estimate for a general
positive lapse.

## Using the evidence

Read a proof with its direct inputs and named library hypotheses by running

~~~sh
python3 scripts/extract.py st:fm025-1:schwartz-seminorms --inputs --hypotheses
python3 scripts/extract.py st:fd195-2:harmonic-cap --inputs --hypotheses
~~~

The source notes are grouped by name. A module entry may stand for several
facts, and a single name may have many specialized uses. The review does
not elaborate coercions, projections, choice of measure space, universe
arguments or typeclass inference. The graph records explicit citations.
It cannot rule out a missing premise or an implicit circular dependence
through a standing convention. No Lean source was written or run.
The remaining work for a proof over mathlib includes constructing the
geometric records, making the local standing assumptions explicit at
each application and checking the resulting proof terms. The measured
reductions do not establish an absolute shortest proof.
