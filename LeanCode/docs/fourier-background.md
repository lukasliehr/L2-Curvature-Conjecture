# Fourier background

Import [`Curvature.Fourier.Background`](../Curvature/Fourier/Background.lean)
for [Remark 4.3](../../Blueprint/part01.tex#L3585-L3969) and the results below.
Names without a namespace in the tables belong to `Curvature.Fourier`.
For shared results the initial `Curvature.` is omitted.

## The stand-alone lemmas

| Order | TeX location | Declarations and hypotheses |
|---|---|---|
| 122 | [4.4, `st:xb-004:sobolev-norms`](../../Blueprint/part01.tex#L3971-L4010) | [`sobolev_norms`](../Curvature/Fourier/Background/Sobolev.lean) gives both `MemLp` conclusions and the real norm bound for `1 ≤ p < finrank ℝ W`. The library constant uses only the source, measure and exponent. The target is an arbitrary real inner product space. |
| 123 | [4.5, `st:xb-004:dominated-integration`](../../Blueprint/part01.tex#L4012-L4040) | [`dominated_integration`](../Curvature/Fourier/Background/Dominated.lean) proves integrability of every term and the limit, together with convergence of the integrals of the norm differences. |
| 124 | [4.6, `st:xb-004:holder-endpoint`](../../Blueprint/part01.tex#L4042-L4064) | [`holder_endpoint` and `holder_endpoint_real`](../Curvature/Fourier/Background/Dominated.lean) use a.e. measurable nonnegative inputs, finite integral of the first factor and finite essential supremum of the second, including supremum zero. |
| 125 | [4.7, `st:xb-004:parameter-integral`](../../Blueprint/part01.tex#L4066-L4119) | [`parameter_integral`](../Curvature/Fourier/Background/Parameter.lean) applies to any fixed direction. Use `EuclideanSpace.single j 1` for coordinate `j`. An integrable bound holds on a single conull set for every parameter. Difference quotients give measurability of the derivative sections. |
| 126 | [4.9, `st:xb-004:affine-volume`](../../Blueprint/part01.tex#L4147-L4196) | [`affine_pushforward`, `affine_lintegral`, `affine_integrable`](../Curvature/Measure/Affine.lean) use the absolute determinant to the power −1. |
| 127 | [4.10, `st:xb-004:simple-finite-fibres`](../../Blueprint/part01.tex#L4198-L4223) | [`simple_finite_fibres`](../Curvature/Fourier/Background/Approximation.lean) gives a single simple approximant with strict extended and real error bounds and a finite-measure fibre for each nonzero value. |
| 128 | [4.11, `st:xb-004:separable-l2`](../../Blueprint/part01.tex#L4225-L4258) | [`separable_euclidean_L2` and `separable_interval_L2`](../Curvature/Fourier/Background/Approximation.lean) prove separability for the Borel measure and its completion. Restrictions include an empty interval or a singleton. |
| 129 | [4.12, `st:xb-004:completed-products`](../../Blueprint/part01.tex#L4260-L4321) | [`measurePreserving_completed_product` and `completed_product_representative`](../Curvature/Measure/CompletedProducts.lean) compare the completion of a product with the product of completions. |
| 130 | [4.13, `st:fm004-1:mixed-integral`](../../Blueprint/part01.tex#L4323-L4383) | [`lintegral_minkowski`](../Curvature/Fourier/Background/Minkowski.lean) and [`sectionSize_le`, `mixed_integral`](../Curvature/Fourier/Background/MixedIntegral.lean) work with an a.e. strongly measurable kernel. A finite mixed size gives a.e. existence of the section integrals, `MemLp` for the integrated field and the real section size, and both norm bounds. |
| 131 | [4.16, `st:fourier:background-completion`](../../Blueprint/part01.tex#L4562-L4635) | [`Sobolev.completion_dense`, `Sobolev.completion_inner`, `Sobolev.extension_of_dense_submodule`, `Sobolev.extension_to_completion`](../Curvature/Sobolev/Operators.lean) supply the isometric inclusion and the exact extension norm. |

In Lemma 4.13 the proof works directly with a.e. measurable sections.
For the scalar inequality the integrand truncated on finite-measure
sets is the $p$-th power of the section size. Its $p$-th root is the
minorant used in Hölder's inequality. The proof separates the zero case
before cancelling a finite factor. For $p=1$ the proof is Tonelli's
identity. The outer measure need only be s-finite, which includes the
stated sigma-finite case.

## Remark 4.3

| Item | Formal correspondence |
|---|---|
| [1. Fourier isometry](../../Blueprint/part01.tex#L3595-L3612) | [`fourier_L2`](../Curvature/Fourier/Background/Transforms.lean), [`Sobolev.plancherel` and `Sobolev.plancherel_extension`](../Curvature/Sobolev/Fourier.lean) include both inverse identities and the first-linear pairing convention. |
| [2. Directional multiplier](../../Blueprint/part01.tex#L3613-L3629) | [`schwartz_multiplier`](../Curvature/Fourier/Background/Transforms.lean) gives the real Fréchet derivative and the multiplier for any direction and frequency. |
| [3. Density](../../Blueprint/part01.tex#L3630-L3646) | [`schwartz_density` and `volume_haar`](../Curvature/Fourier/Background/Transforms.lean) give the density statement for each finite exponent and the measure instances for Euclidean volume. |
| [4. Sobolev](../../Blueprint/part01.tex#L3647-L3662) | [`sobolev_extended`](../Curvature/Fourier/Background/Sobolev.lean) uses real reciprocals of nonnegative real exponents and includes the zero convention. The strict range for the real bound is in `sobolev_norms`. |
| [5a. Class limits](../../Blueprint/part01.tex#L3663-L3685) | `Einstein.complete_Lp`, [`convergence_representatives`](../Curvature/Fourier/Background/MeasureRules.lean) and [`common_subsequence`](../Curvature/Fourier/Background.lean) allow any versions of the classes. The indices of the subsequence can be fixed before choosing the representatives. |
| 5b. Limits of integrals | [`Wave.increasing_integral` and `Wave.dominated_integral_seq`](../Curvature/Wave/Background/Integration.lean), [`monotone_ae`](../Curvature/Fourier/Background/MeasureRules.lean), [`fatou_extended`](../Curvature/Measure/GeometryBackground.lean), and Lemma 4.5. |
| 5c. Products | [`tonelli`](../Curvature/Fourier/Background/MeasureRules.lean), [`Wave.finite_measure_decomposition`, `Wave.product_integrals`, `Wave.stronglyMeasurable_sections`](../Curvature/Wave/Background/Integration.lean). Both Fubini identities use the same representative and the two s-finite measures. |
| 5d. Hölder and Minkowski | [`holder_integral`](../Curvature/Fourier/Background/MeasureRules.lean) treats the conjugate exponents, the finite-factor conclusions and the real integral. [`holder_norm_mul_norm`](../Curvature/Measure/Holder.lean) covers lengths. Lemmas 4.6 and 4.13 cover the endpoint and the mixed integral. |
| 5e. Differentiation | [`derivative_integral_at` and `parameter_integral`](../Curvature/Fourier/Background/Parameter.lean) distinguish the single-point hypotheses from the continuous coordinate derivative. |
| 5f. Substitution | [`pushforward`, `bochner_pushforward`, `translation`](../Curvature/Fourier/Background/MeasureRules.lean), [`measurePreserving_polar` and `sphere_measure_eq_count_of_finrank_one`](../Curvature/Measure/Polar.lean), Lemma 4.9 and [`Sobolev.extendedRepresentative`](../Curvature/Sobolev/Representatives.lean). The a.e. equality of representatives pulls back under the measurable map. |
| 5g. Calculus | [`Wave.pairing_bound`](../Curvature/Wave/Background/Norms.lean), [`GeometryBackground.chain`](../Curvature/Geometry/Background/Calculus.lean), [`bilinear_derivative`, `segment_increment`, `fundamental`](../Curvature/Fourier/Background/Calculus.lean). |
| 5h. Higher regularity | [`derivative_criterion`, `higher_regularity`, `finite_combinations`](../Curvature/Fourier/Background/Calculus.lean) use ordinary derivatives on the open domain. |
| 5i. Radial integration | [`integral_radial_power`](../Curvature/Fourier/Background/Calculus.lean) proves integrability on the open interval and the exact real power integral. |
| [6. Schwartz transforms](../../Blueprint/part01.tex#L3845-L3860) | [`schwartz_equivalence` and `schwartz_kernel_formulas`](../Curvature/Fourier/Background/Transforms.lean) work for general complex Banach targets, using [`Sobolev.kernel` and `Sobolev.integrable_kernel_smul`](../Curvature/Sobolev/Fourier.lean). |
| [7. Completion](../../Blueprint/part01.tex#L3861-L3869) | The declarations for 4.16 above. |
| [8. Bochner conventions](../../Blueprint/part01.tex#L3870-L3900) | [`simple_limits`, `strongly_measurable_of_separable`, `bochner_rules`](../Curvature/Fourier/Background/MeasureRules.lean), [`simple_approximation`](../Curvature/Fourier/Background.lean) and Lemma 4.10. |
| [9. Product measures](../../Blueprint/part01.tex#L3901-L3915) | `product_borel`, [`measurePreserving_concat`, `measurePreserving_prependTime_restrict`, `restrict_time_singleton_prod_eq_zero`](../Curvature/Measure/ProductVolume.lean), [`exists_measurable_representative`](../Curvature/Measure/Representative.lean) and Lemma 4.12. |
| [10. Cutoffs](../../Blueprint/part01.tex#L3916-L3929) | [`cutoff_schwartz_tendsto` and `schwartz_cutoff_approximation`](../Curvature/Fourier/Background/Cutoff.lean). The choice of the Schwartz map precedes the eventual bound in the cutoff index. |
| [11. Riesz](../../Blueprint/part01.tex#L3930-L3940) | [`riesz_representation`](../Curvature/Fourier/Background/Transforms.lean) gives uniqueness and equality of norms over either scalar field. |
| [12. Elementary spaces](../../Blueprint/part01.tex#L3941-L3959) | [`complete_scalars` and `orthonormal_basis`](../Curvature/Fourier/Background/Calculus.lean), [`Optical.compact_iff_closed_bounded` and `Optical.compact_extrema`](../Curvature/Optical/Background.lean), [`Einstein.compact_spheres`](../Curvature/Einstein/Background.lean) and Lemma 4.11. |

The kernel and class checks are separate. A Schwartz function has
pointwise integrals at every frequency. A general $L^2$ input is a class
and its transform is defined by the isometry. The claims in this file
refer to the Lean declarations under the project pin. To check this part
in isolation run `lake build Curvature.Fourier.Background` from `LeanCode`.
