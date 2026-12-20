import Curvature.Elliptic.CZBackground.Euclidean

/-!
# Calderón–Zygmund background

Part 3, Remark 11.1 (`st:cz-a:background`). The component modules
cover the measurable sets, limit theorems and geometric applications.
The following facts are shared with other sections.

* B4 uses `lintegral_polar_three`, `integral_polar_three`,
  `polar_preimage_null`, `Angular.sphere_mass_ennreal` and `CZ.completed_polar`.
* B5 uses `CZ.scalar_convolution` and `CZ.convolution_congr`.
* B6(a) uses `CZ.tonelli_right`, `CZ.tonelli_left`, `Fourier.tonelli`,
  `Wave.product_integrals` and `MeasureTheory.integral_undef`.
* B6(b,c) use `CZ.monotone_integral`, `fatou_extended`,
  `CZ.dominated_nonnegative`, `Wave.dominated_integral_seq`,
  `Wave.dominated_integral` and `CZ.set_limits`.
* B6(d) uses `power_threshold`, `CZ.threshold_length`,
  `holder_extended_real`, `holder_extended_endpoint` and `CZ.cauchy_schwarz`.
* B6(e,f) use `CZ.lp_formula`, `CZ.lp_threshold_limit`,
  `CZ.in_measure_subsequence`, `CZ.in_measure_unique` and
  `Sobolev.extension_of_dense_submodule`.
* B7 and B10 use `CZ.completion`, `CZ.measurable_bounds`,
  `CZ.countably_generated`, `CZ.original_version` and
  `Sobolev.euclidean_borel_representative`.
* B12 and B13 use `CZ.ball_finite`, `CZ.proper_euclidean`, `CZ.affine_null`,
  `ball_volume_two_three`, `unitBallVolume_two`, `unitBallVolume_three`,
  `CZ.translation`, `CZ.radial_formula`, `power_tail` and `inverse_square_tail`.
* B15 is `mixed_coordinate_partials`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Curvature.Elliptic.CZ

/-- The non-strict superlevel bound and its limit for finite exponents.
A threshold at infinity gives the empty set pointwise. -/
theorem lp_threshold_limit {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p < ⊤)
    {f : ℕ → Lp E p μ} {g : Lp E p μ} (h : Tendsto f atTop (𝓝 g)) {t : ℝ} (ht : 0 < t) :
    TendstoInMeasure μ (fun n ↦ ⇑(f n)) atTop g ∧
    (∀ n, {x | ⊤ ≤ ‖f n x - g x‖ₑ} = ∅) ∧
    (∀ n, μ {x | ENNReal.ofReal t ≤ ‖f n x - g x‖ₑ} ≤
      ENNReal.ofReal (t ^ (-p.toReal)) * ‖f n - g‖ₑ ^ p.toReal) ∧
    Tendsto (fun n ↦ ENNReal.ofReal (t ^ (-p.toReal)) * ‖f n - g‖ₑ ^ p.toReal) atTop (𝓝 0) := by
  have hp₀ := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hq := ENNReal.toReal_pos hp₀.ne' hp.ne
  refine ⟨tendstoInMeasure_of_tendsto_Lp h, ?_, ?_, ?_⟩
  · intro n
    exact eq_empty_of_forall_notMem (fun x hx ↦ (show ‖f n x - g x‖ₑ < ⊤ from enorm_lt_top).not_ge hx)
  · intro n
    have he := threshold_length ((Lp.memLp (f n)).1.sub (Lp.memLp g).1) ht hq
    rw [ENNReal.ofReal_toReal hp.ne, ← eLpNorm_congr_ae (Lp.coeFn_sub (f n) g), ← Lp.enorm_def] at he
    exact he
  · have h₀ := (h.sub (tendsto_const_nhds (x := g))).enorm
    rw [sub_self, enorm_zero] at h₀
    have hh := (ENNReal.continuous_rpow_const (y := p.toReal)).continuousAt.tendsto.comp h₀
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hq, mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (t ^ (-p.toReal))) hh (.inr ENNReal.ofReal_ne_top)

end Curvature.Elliptic.CZ
