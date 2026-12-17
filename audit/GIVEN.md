# Theorem 1.20 · A priori estimates on a given development

[Theorem and proof](../manuscript/S001-01e-given-development.tex#L10) · [Focused TeX reader](../reader/given/given-development.tex) · [Review of the ten arguments](given-review.tsv) · [Reading order](given-order.tsv)

## What changes in the assumptions

Both results concern smooth one-ended asymptotically flat maximal vacuum data.
They use the [same weighted end conditions](../manuscript/S001-01.tex#L406),
[volume radius](../manuscript/S001-01.tex#L511) and
[initial sizes](../manuscript/S001-01b-initial-size.tex#L1).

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
| [No. 1.20](../manuscript/S001-01e-given-development.tex#L10) | Bounded curvature on a given maximal development | 23 | 2 |
| [No. 1.21](../manuscript/S001-01f-waves.tex#L10) | Background for finite orders on a given development | 24 | 16 |
| [No. 1.22](../manuscript/S001-01f-waves.tex#L46) | Uniform graph bounds on increasing parts of the end | 24 | 16 |
| [No. 1.23](../manuscript/S001-01g-graphs.tex#L3) | Small graphs from a common acceleration bound | 26 | 19 |
| [No. 1.24](../manuscript/S001-01h-observer-integrals.tex#L3) | Observer integrals in fixed labels | 29 | 22 |
| [No. 1.25](../manuscript/S001-01h-observer-integrals.tex#L104) | Observer sums on closed prefixes and translated cuts | 29 | 22 |
| [No. 1.26](../manuscript/S001-01i-local.tex#L1) | Observer integral on a graph chart | 30 | 23 |
| [No. 1.27](../manuscript/S001-01i-local.tex#L77) | Local observer finiteness at one order | 31 | 24 |
| [No. 1.28](../manuscript/S001-01j-propagation.tex#L3) | First loss of a finite bound | 33 | 27 |
| [No. 1.29](../manuscript/S001-01j-propagation.tex#L37) | Propagation on a prescribed closed interval | 33 | 30 |

### Why the higher estimate can be applied

Fix one positive $m$ with $P_m<\infty$. The
[conditional estimate](../manuscript/S208-05b-prefix-estimate.tex#L1) needs
$\sup_{[0,a]}H_m<\infty$. Using its conclusion to establish that
hypothesis would be circular. We establish the required finiteness in
two steps.

1. **Start on a short interval.** On the harmonic end use
   $p=m+1\ge2$ derivatives of $(Dg_0,k_0)$ from
   [the fixed-order chart result](../manuscript/S205-01b-cutoffs.tex#L319).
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
   limiting leaf. The [intrinsic recovery theorem](../manuscript/S206-02d-bounds.tex#L129)
   on that singleton gives finite $P_m$ on the leaf. The
   [translated development](../manuscript/S208-06d-geometry.tex#L269)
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
  most 64. A rank $j+4$ array has $4^{j+4}$ entries. This gives
  the factor $64^{j+5}$ with every derivative slot retained,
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

The two theorem graphs share 7,759 units. The first uses
7,788 and the second uses 7,769. The combined
edition contains 7,798. The 10 extra units
include six restored arguments, a graph comparison lemma, two propagation
lemmas and the new theorem. The proof of Theorem 1.20 uses shared results
directly and is independent of Theorem 1.19. The local
finiteness argument has no dependency on either main theorem, the
higher-choice record or the conditional prefix estimate.

[Direct shared inputs](given-inputs.tsv) · [Pinned library notes](given-library.tsv) · [Statement order](given-order.tsv) · [Proof batches](batches.tsv)

The new units directly cite 75 previously active
arguments and 17 distinct library names. The
checks compare declarations and hypotheses against the pinned source,
verify the direct references and their order, and check the numerical
margins. The first addition of the new theorem preserved the original
7,815 units of the construction. The [later revisions](readiness-changes.tsv)
track each replacement and retirement separately. Both main theorem texts
are unchanged. For all 7,658 unedited units the hashes of
their texts and direct dependency lists agree with the two-theorem baseline. The full
upstream argument still requires independent verification. This is a
mathematical and source audit with no proof-assistant certification.

The additional arguments occupy groups 1500–1504.
To obtain the extra work alone, or with each external input stated once,
use these commands from the archive root.

~~~sh
python3 scripts/extract.py thm:given-development --closure --after thm:main
python3 scripts/extract.py --stage given_development --inputs
~~~
