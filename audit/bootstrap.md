# Forcing and recovery on the original phase pair

The [44 local checks](bootstrap.tsv) cover the pending rows in S178 and S179 in their original order. Each `local-pass` means the inference works from the stated inputs, or that a definition supplies the stated fields. The checks include orders zero and one, the upper derivative endpoint, changes of time measure, and which constants can be fixed before the interval. I did not independently derive the exterior, optical, elliptic, wave or signed-error theorems cited by these rows. Those remain necessary upstream results.

All locations below refer to the original SPLIT-CLEAN files, before the standalone end-of-input command. The [replacement manifest](../repairs/bootstrap/apply.tsv) uses inclusive line numbers. Use the original coordinates for all spans, or process them in descending order per file. For a shorter proof, apply the spans together. Applying these 17 spans alone in memory reduced the active text by 1,008 lines. All seven removed statement labels have zero surviving mentions, and every remaining literal reference and equation reference resolves. That check covers citations and the balance of TeX environments, without asserting formal verification.

## A false membership test on the July mathlib pin

At S178-01:19–26, `st:a25-reference-forcing:background`(2) infers almost everywhere strong measurability from a finite extended seminorm. In the July pin `520045a`, the file `Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean` defines the power integral at 69–70, the essential supremum at 77–81 and the extended seminorm at 85–87. It defines `MemLp` at 118–119 as the conjunction of almost everywhere strong measurability and finiteness. The power formula at 98–100 takes a nonzero, finite exponent. The formula at 114 covers infinity.

For a counterexample take two points with the trivial sigma algebra and probability one on the whole space. Put 1 at one point and −1 at the other. The absolute value is identically 1, so every stated extended seminorm equals 1. The only null set is empty and the function is nonmeasurable. It has no almost everywhere strongly measurable representative.

[S178-background.tex](../repairs/bootstrap/S178-background.tex) states the conjunction and retains the actual uses of items (2) and (3) at S178-01:1298,1327,1344,1468,1525 and in `st:zp-s180:errors`. All those applications use measurable representatives or Bochner integrable functions. The false implication is dispensable. The old auxiliary rescaled transform has no direct consumer once the background is shortened. The represented derivative proof uses `st:coarea:radial-plancherel` at S178-01:1388–1396, and the atom proof already uses `st:fm161-1:fourier-scale` at S179-02:1894.

I checked all nine occurrences of the two names ending in `memLp_iff_eLpNorm_of_ne_zero` or `memLp_iff_eLpNorm_of_pos` in the active TeX. The other occurrences have the necessary measurability available.

- S006-01:99–103 proves it before line 131. The replacement uses both branches of the seminorm formula.
- S077-01:493,523,543,553 in `st:xb-077:holder` follow from the product lemma S009-01:376–394 and Cauchy–Schwarz on the measurable lengths |f| and |f|³. The sixth moment makes the second length square-integrable.
- S114-01:1173 in `st:xb-114:real-norm-estimates` has the explicit premise at 1160–1161. The replacement uses the product lemma at (4,4,2) and (2,2,1) and the extended triangle inequality.
- S176-01:377–387 assumes Borel real input. Strong measurability follows because the real line is second countable. The first-moment formula uses `Defs.lean` at 109–111 and `Integral/Bochner/Basic.lean` at 505–507.
- S178-01:192 is covered by the premise at 178. The replacement applies `st:xb-109:lp-interpolation` (S109-01:746–758) and treats the two endpoints by equality. The identity on powers also holds for infinite output exponent in `LpSeminorm/Basic.lean` at 454–480.

The proof of `st:fd178-1:sum` uses Borel maps into second-countable spaces at S178-01:1861–1866. This supplies both measurability inputs in `LpSeminorm/TriangleInequality.lean` at 52–53. The domination at `LpSeminorm/Basic.lean` 328–330 accepts different normed targets. The corrected formula spelling at S178-01:1855 uses lowercase `enorm`. At S178-01:383 the change of variables for a translation follows from `st:xb-004:affine-volume` (S004-01:671–684) with determinant one. A coordinate direction exists only in positive dimension.

## Differentiated forcing

The datum `st:fd178-1:datum` (S178-01:1588–1738) distinguishes time supremum estimates, normalized sources and signed families. In particular there is no low-order bound on the unweighted spatial L² norm of the wave source G or on W₀. S179-01:206–224 gives a useful counterexample to such an inference. The time table uses the wave splitting at h=0. Higher products choose three L⁶ factors, including the sole allowed exceptional factor. The remaining factors use spatial infinity. The total index drops by three, and every exceptional factor gets a time L² slot. In the two-factor tables the delicate equality is 13/42+4/21=1/2. The interpolation weight on L⁶ for 21/4 is 13/14. For the frame expansion at S178-01:963–965 the original display contains five literal strings `quad`. [The corrected display](../repairs/bootstrap/S178-frame.tex) writes the six terms as an operator identity matching S040-01:979–992.

The contracted quadratics in S178-01:814–832 must stay contracted. For a skew matrix Ω one has NᵗΩN=0, so its normal contraction sees the screen gradient alone. Under the radial normalization at S178-01:1395 the squared constants from the profile and angular area multiply to 8π². Coarea removes one power of the phase gradient and leaves one bound K. For a curvature coefficient, the zero first pair of slots survives ordered scalar differentiation. This identifies the normal contraction with the null flux of a lower order. Neither argument allows taking absolute values of individual summands before contraction.

[The shorter inverse proof](../repairs/bootstrap/S178-inverse.tex) uses the precise three commutator classes of S178-01:2626–2639. For m≥2 choose the following exponents. The G factor always carries time L², the connection factors time infinity.

| Product | Spatial exponents | Indices |
|---|---|---|
| dʳA dˢ⁺²G | ∞, 2 | r+1, s+1 |
| dʳ⁺¹A dˢ⁺¹G | 3, 6 | r+1, s+1 |
| dʳ¹A dʳ²A dˢ⁺¹G | ∞, ∞, 2 | r₁+1, r₂+1, s |

Here the undecorated lower orders sum to m−2. Every index is below m, the sum is m and the G factor contributes an additional η. The commutator is at most a fixed multiple of η²Dₘ. For m=1 it vanishes. The ordered Hessian estimate now gives the top derivative directly after integrating in time, with density cost at most 2 in squared norms. This removes the a priori finiteness clause at S178-01:1726 from this argument. The independent finiteness theorem still supplies the Jₘ needed for the later interval absorption. The original Young estimate also works given its original extra premise.

## Recovery, thresholds and the normalized error

At S179-02:2018–2019 the second estimate of `st:fd179-1:interval` has nine terms. The proof of `st:a20-reference-budgets:main` at 2660–2662 says to keep the first five and then Xₘ+Yₘ+Zₘ. This skips Kₘ, explicitly required by the conclusion. [The corrected induction](../repairs/bootstrap/S179-closure.tex) keeps the first six and the last three. The interval argument works at m=1 with the empty lower list. Hence the additional threshold 1/(2A₁) at 2652 may be omitted. For every fixed order choose the partition length after Aₘ, using the common upper size e₀. On a piece of length τ≤(2Aₘe₀)⁻² one has Aₘη√τ≤1/2. The number of pieces and the restart growth depend on the order. The smallness threshold does not. Reapply the atom estimate on the whole interval at S179-02:2348–2351 since the selected coefficients are not literal restrictions of the fresh families on the pieces.

The proof of `st:zp-s179:record-budgets` can go directly from `st:zp-s147:errors` (S147-01:2210–2272) to `st:fd179-2:budget-data` (S179-03:2019–2178) and `st:a20-reference-budgets:main` (S179-02:2447–2690). The [replacement statement](../repairs/bootstrap/S179-record-statement.tex) specifies the paired source directly. The [proof](../repairs/bootstrap/S179-record-proof.tex) uses the completed graph for the reference theorem once. On the smooth core the scalar and projected outputs have the gradient norm bound. The source space is complete by S179-03:1655–1736. Both the scalar L² limit and the normalized source limit agree locally in L¹ of time with values in L² on balls by S160-01:1673–1686. Exhaustion identifies their representatives. Division by λ maps the spectral graph continuously to the second-weight pair space by S161-03:65–69. The completed residual thus agrees on the whole graph by density and S161-03:853–872. This avoids comparing two auxiliary graph weights.

The removed S179-03 spans 1738–2017 and 2180–2483 include a stronger intermediate result for a weaker, purely annular hypothesis. The shortened route retains the theorem used at S180-07:26–54,154–176,868–900 and S190-03:397–423. It does not claim that a purely annular bound at the first weight gives a global scalar L² estimate at the second weight. That stronger estimate comes from the normalized error record itself.

## Remaining mathematical inputs

The local results leave the following obligations with their suppliers.

- The signed spatial representations, their masked Bochner limits, and the short-interval gain come from `st:a25-short-atoms:wave`, used at S179-02:1797–1947. The actual scalar source must be in the normalized gradient class. Smoothness alone does not ensure the required global membership.
- S179-03:136–147 asks separately for the two scalar gradient-dual bounds in unweighted Lebesgue time. The bootstrap half-power test at S180-01:190–205 carries a lapse weight. A comparison that loses a factor needs a corresponding constant or margin. This audit used the explicit dual assumptions, as does S171-02:1126–1148.
- The pre-error proposition S179-03:1002–1067 supplies the optical and slice fields. The numerical separated-pair bound S179-03:1341–1344 and both annular error tests at 1646–1647 are additional inputs. The numerical bound is passed through the intrinsic theorem and is needed for the stated downstream record. It is not derived by compact support. The five band bounds follow only after applying S152-01:1604–1669 with both error tests.
- The normal-label paths and finiteness of the positive-order quantities use `st:a25-finiteness:jets` and `st:a25-finiteness:forcing` at S179-03:636–644 and 796–807. The latter's qualitative conclusion is S180-09:1961–2001. Use of these paths for domains is distinct from a numerical estimate depending on the high coordinate norms.
