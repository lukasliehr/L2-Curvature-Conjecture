import Curvature.Elliptic.Background.Integration
import Curvature.Elliptic.Background.Algebra
import Curvature.Elliptic.Background.Calculus
import Curvature.Measure.Mollifier

/-!
# Elliptic background

Part 2, Remark 7.1 (`st:elliptic:background`). The component modules
supply the elliptic applications. The following declarations are shared
with the preceding parts.

* B1 uses `Sobolev.plancherel_extension` and `Sobolev.weakDeriv_embed_iff`
  with `Elliptic.fourier_classes` and `Elliptic.real_inclusion`.
* B5 and B7 use `Elliptic.contraction_fixed_point` and `Elliptic.radial_integral`.
* B8 uses `holder_norm_mul_norm`, `Fourier.convergence_representatives`,
  `Wave.product_integrals`, `Fourier.tonelli`, `Wave.dominated_integral_seq`,
  `Wave.dominated_integral`, `Fourier.monotone_ae`, `fatou_extended`,
  `Sobolev.test_separation` and `Sobolev.test_separation_completion`.
* B9 uses `PowerSeries.smooth_series` and `smooth_compact_cutoff`, together
  with the Frobenius, spectral and calculus lemmas.
* B10 uses `smooth_limits` and `Hilbert.implicit_graph`.
* B11 uses `diffeomorphism_substitution`, `Elliptic.smooth_inverse`,
  `Elliptic.translate_measure`, `Elliptic.volume_scale` and
  `Elliptic.volume_point_ball`.
* B12 and B13 use `Elliptic.riesz_isometry` and `Elliptic.coercive_isomorphism`.
* B14 and B15 use `Time.leibniz`, `Time.interval_linear`, `Time.interval_primitive`,
  `Time.interval_increment`, `Time.interval_same`, `Sobolev.classical_weak`
  and the linear, bilinear and smooth composition rules.
* B16 is `Elliptic.binomial_sums`.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace Curvature.Elliptic

/-- B8. The same strongly measurable Borel version works before and
after completion. Any other version agrees with it off one Borel null set.
The norm of the resulting class is unchanged even at infinity. -/
theorem completed_lp_version {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {f : X → E} {p : ℝ≥0∞}
    (hf : MemLp (α := NullMeasurableSpace X μ) f p μ.completion) :
    ∃ g : X → E, Measurable g ∧ StronglyMeasurable g ∧ f =ᵐ[μ.completion] g ∧
      MemLp g p μ ∧ ‖(memLp_completion_iff.mp hf).toLp f‖ =
        (eLpNorm (α := NullMeasurableSpace X μ) f p μ.completion).toReal ∧
      ∀ v : X → E, f =ᵐ[μ.completion] v →
        ∃ N : Set X, MeasurableSet N ∧ μ N = 0 ∧ EqOn g v Nᶜ := by
  obtain ⟨g, hm, hs, he⟩ := measurable_version_completion hf.1
  have ha := memLp_completion_iff.mp hf
  refine ⟨g, hm, hs, he, ha.ae_eq he, ?_,
    fun _ hv ↦ agree_off_measurable_null (he.symm.trans hv)⟩
  rw [Lp.norm_toLp, eLpNorm_completion_eq ha.1]

end Curvature.Elliptic
