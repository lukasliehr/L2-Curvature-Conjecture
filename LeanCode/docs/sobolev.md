# Fourier analysis and weak derivatives

All declarations below are in `Curvature.Sobolev`. The table follows
[the schedule](../../review/order.tsv). Entries marked **partial** have
specific unresolved mathematical assertions listed below.

| Order | TeX unit | Lean modules and scope |
|---|---|---|
| 33 | [4.1 `st:fourier:conventions`](../../part01.tex#L3461-L3540) | [Fourier](../Curvature/Sobolev/Fourier.lean) sets `Domain d`, `pairing` and `kernel`. [Complexification](../Curvature/Sobolev/Complexification.lean) proves the real inclusion and projection formulas. [Coordinates](../Curvature/Sobolev/Coordinates.lean) gives `essSupport`, `coordinateDirections`, `monomial`, `HasWeakPartial` and `HasWeakGradient`. [Weight](../Curvature/Sobolev/Weight.lean) gives `weight`. [Cutoff](../Curvature/Sobolev/Cutoff.lean) gives `cutoff`, `Mollifier`, `Mollifier.dilate` and `Mollifier.convolve`. [OpenTests](../Curvature/Sobolev/OpenTests.lean) checks extension by zero of tests and local integrability for the translated convolution. The Schwartz convention is checked at 160. |
| 38 | [29.4 `st:xb-031:commuting-partials`](../../part06.tex#L3040-L3108) | [Directional](../Curvature/Sobolev/Directional.lean) proves `directional_perm`, `directional_eq_iteratedFDeriv` and `commuting_partials` for derivatives up to the stated order on an open set. The outermost derivative occupies the first slot. |
| 47 | [4.8 `st:xb-004:extended-representatives`](../../part01.tex#L4121-L4145) | [Representatives](../Curvature/Sobolev/Representatives.lean) proves `extendedRepresentative` for an arbitrary measurable space, plus `trimCompletion` and `lintegral_completion`. |
| 49 | [9.11 `sc:operator:neumann`](../../part02.tex#L6244-L6272) | [Operators](../Curvature/Sobolev/Operators.lean) proves `neumann` in the operator ring. The sum through index N converges in operator norm to the two-sided inverse. The estimate uses the upper bound on the identity norm, so includes the zero space. |
| 131 | [4.16 `st:fourier:background-completion`](../../part01.tex#L4562-L4635) | [Operators](../Curvature/Sobolev/Operators.lean) uses `UniformSpace.Completion.toComplₗᵢ` with `completion_dense` and `completion_inner`. The statements `extension_of_dense_isometry`, `extension_of_dense_submodule` and `extension_to_completion` give existence, uniqueness and equality of operator norms. |
| 134 | [4.21 `st:fourier:test-separation`](../../part01.tex#L4950-L5001) | [WeakDerivative](../Curvature/Sobolev/WeakDerivative.lean) proves `test_separation_compact` for the Borel measure. [CompletedTests](../Curvature/Sobolev/CompletedTests.lean) proves `test_separation_completion` by extending each compact restriction by zero and applying [the Bochner representative theorem](../Curvature/Measure/Completion.lean). |
| 150 | [4.2 `st:fourier:cutoff-choices`](../../part01.tex#L3542-L3583) | [Cutoff](../Curvature/Sobolev/Cutoff.lean) uses the prescribed `Real.smoothTransition` formula, proves the majorant and normalizes the radius-one mollifier. [ComplexTests](../Curvature/Sobolev/ComplexTests.lean) proves `weakDeriv_iff_complex_tests` and `weakDeriv_embed_iff`. |
| 160 | [11.16 `st:fd011-1:schwartz-coordinates`](../../part03.tex#L715-L763) | [SchwartzCoordinates](../Curvature/Sobolev/SchwartzCoordinates.lean) proves `schwartz_coordinates` and `extendedSeminorm_schwartz`. The operator-norm bound sums all ordered coordinate evaluations. The proof counts repeated directions before commuting them. |
| 161 | [4.22 `st:fourier:foundational-fourier`](../../part01.tex#L5003-L5059) | [Fourier](../Curvature/Sobolev/Fourier.lean) proves `schwartz_integrals`, `schwartz_inverse`, `schwartz_derivative` and `schwartz_plancherel`. Use `MonomialDecay.toSchwartz` for the coordinate formulation. |
| 162 | [4.23 `sc:fourier:plancherel`](../../part01.tex#L5061-L5227) | **Partial.** [Fourier](../Curvature/Sobolev/Fourier.lean) proves (a) by `plancherel_extension` and `plancherel` on `Lp E 2 volume`. |
| 163 | [4.24 `st:fourier:integral-plancherel`](../../part01.tex#L5229-L5286) | [IntegralPlancherel](../Curvature/Sobolev/IntegralPlancherel.lean) proves `integral_plancherel` for a single representative in both spaces. [Fourier](../Curvature/Sobolev/Fourier.lean) supplies absolute convergence at every frequency, continuity, invariance under a.e. equality and the uniform bound with constant one. |
| 164 | [4.25 `st:fourier:Hs-def`](../../part01.tex#L5291-L5393) | [Hs](../Curvature/Sobolev/Hs.lean) constructs the complex Hilbert space, its dense Schwartz embedding and its weighted integrals. [Inclusion](../Curvature/Sobolev/Inclusion.lean) constructs the inclusions and physical realization. [TestAction](../Curvature/Sobolev/TestAction.lean) proves compact smooth frequency density, absolute integrability of the bilinear action and its formula. [Conjugation](../Curvature/Sobolev/Conjugation.lean) and [RealSpace](../Curvature/Sobolev/RealSpace.lean) construct the closed real Hilbert subspace and identify all real physical classes. |
| 165 | [4.26 `sc:fourier:hilbert-spaces`](../../part01.tex#L5395-L5469) | **Partial.** [Inclusion](../Curvature/Sobolev/Inclusion.lean) proves (d) on the complex space and `Hs.mem_range_physical_iff` for all nonnegative orders. [TestAction](../Curvature/Sobolev/TestAction.lean) completes (a) and proves the action estimate and separation in (c). |

## Using the definitions

* Use `EuclideanSpace ℝ (Fin d)` with Borel `volume`. A measurable domain uses
  `volume.restrict Ω`. For a completed Borel measure write `μ.completion`.
  `Lp` is the a.e. quotient. `MemLp` applies to an actual representative.
  Pointwise assertions in these modules identify representatives explicitly.
* Use `TopologicalSpace.Opens` and `TestFunction Ω ℝ ⊤` on the ambient space.
  The closed test support is a compact subset of Ω. The identity
  `test_integral_eq` justifies replacing the integral over Ω by the ambient one.
  `HasWeakDeriv` includes local integrability of both fields. Its congruence
  and uniqueness theorems use a.e. equality for the restricted measure.
  `HasWeakDeriv.append` composes derivative lists. The empty list recovers
  the original class. `hasWeakDeriv_of_contDiffOn` uses integration by parts.
  The arrays `Gradient d E` carry the `PiLp 2` norm, with `gradient_norm_sq`.
* `pairing ℂ u v` means `inner ℂ v u`. The complexification uses one real
  orthonormal basis for all coordinates. Its image has an isometric `embed`,
  a contractive `realPart` and the formula `pairing_ofPair`. The test action
  is bilinear. Real data use `Complexified.memLp_embed_iff` before applying
  the complex Fourier transform.
* `Hs s d E` stores the class of $a_d^s\widehat f$ in ordinary $L^2$.
  The indexed type keeps orders distinct. The exact weight is
  $a_d(ξ)=\sqrt{1+4π^2\lVert ξ\rVert^2}$. The pinned
  [mathlib Sobolev definition](https://github.com/leanprover-community/mathlib4/blob/520045ab14e26149ee970e2e617ca04b09bde5d6/Mathlib/Analysis/Distribution/Sobolev.lean#L13-L24)
  uses a different normalization. `weight_pow_scaled` and `weight_pow_growth`
  justify the factor $2π$ by composing a temperate symbol with a linear dilation.
  The automorphism `weightEquiv` gives the Schwartz-core density proof.
* `Hs.frequency` recovers the unweighted representative. Theorems
  `Hs.existsUnique_of_frequency` and `Hs.frequency_ext` express the quotient
  property. `Hs.lower` requires `r ≤ s`, is contractive, preserves the
  Fourier class and agrees with the identity on the Schwartz core.
  `Hs.physical` requires `0 ≤ s` and uses the inverse unitary transform.
  `Hs.action` sends the completed space continuously into vector-valued
  tempered distributions with the pointwise topology. Reflection in the
  Schwartz test is essential in `Hs.action_integral` and `Hs.action_norm_le`.

* The real Sobolev space is the closed submodule `Hs.realSpace s d E`.
  Conjugating the Fourier kernel gives `fourier_conjugate`. The real-linear
  isometric involution `Hs.reflectStar` acts by conjugation after reflection.
  The average `Hs.projectReal` is contractive, takes a Schwartz map to its
  real part and fixes exactly the desired subspace. This gives
  `Hs.dense_ofRealSchwartz`. The equivalence `Hs.mem_realSpace_iff_physical`
  is restricted to nonnegative orders.

## Remaining analysis

Section 4 still requires the equivalence between weak partials and square-integrable
Fourier multipliers, including the multinomial identity in 4.23 (b)–(c). Compact
physical density, the explicit seminorm bound and the integer-order assertions
of 4.26 remain open. The embeddings and traces elsewhere in §§4–5 require their own proofs.
These files do not certify downstream callers.
