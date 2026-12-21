import Curvature.Measure.Coarea.Polar
import Curvature.Measure.BallVolume
import Curvature.Measure.Holder
import Curvature.Wave.Background.Integration
import Curvature.Parabolic.Background.Bochner
import Curvature.Parabolic.Background.Calculus
import Curvature.Geometry.HarmonicBackground.Topology
import Curvature.Calculus.MatrixBounds
import Curvature.Calculus.RestrictedSubstitution
import Curvature.Calculus.WeakProduct

/-!
# Weighted elliptic background

Part 3, `st:weighted-elliptic-a:background`.

* (B1) `Coarea.Polar.round_volume`, `Coarea.Polar.round_mass`,
  `Coarea.Polar.polar_nonneg`, `Coarea.Polar.polar_complex` and
  `balls` below include the exceptional-section convention.
* (B2) `tonelli`, `Wave.product_integrals`, `integral_undef`,
  `increasing`, `Wave.dominated_integral_seq`, `holder_norm_mul_norm`,
  `Parabolic.lp_complete`, `Submodule.closed_of_finiteDimensional`.
* (B3) `intervalIntegral.integral_eq_sub_of_hasDerivAt` and
  `oriented_increment` below.
* (B5) `MeasureTheory.map_add_left_eq_self`,
  `RestrictedSubstitution.translate_nonnegative` and
  `RestrictedSubstitution.translate_bochner`.
* (B6) `Parabolic.chain_rule`, `HarmonicBackground.bilinear` and
  `MatrixBounds.inverse_derivative`.
* (B7) `HarmonicBackground.second_countable_cover` and
  `HarmonicBackground.subsequence`.
* (B9) `Weighted.LocalSobolev.weak_product` and
  `Weighted.LocalSobolev.weak_product_diagonal`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real

namespace Curvature.Weighted.EllipticBackground

theorem balls (c : X) (r : ℝ) (hr : 0 < r) :
    volume (Metric.ball c r) = ENNReal.ofReal (4 * π * r ^ 3 / 3) ∧ volume (sphere c r) = 0 := by
  refine ⟨?_,Measure.addHaar_sphere volume c r⟩
  rw [(ball_volume_two_three (Or.inr rfl) c r).1,unitBallVolume_three,max_eq_left hr.le]
  congr 1
  ring

theorem tonelli {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {f : A × B → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) :=
  ⟨lintegral_prod _ hf, lintegral_prod_symm _ hf⟩

theorem increasing {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : ℕ → A → ℝ≥0∞} {F : A → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hm : ∀ᵐ x ∂μ, Monotone fun i => f i x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (F x))) :
    Monotone (fun i => ∫⁻ x, f i x ∂μ) ∧
      Tendsto (fun i => ∫⁻ x, f i x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) :=
  ⟨fun _ _ h => lintegral_mono_ae (hm.mono fun _ hx => hx h),
    lintegral_tendsto_of_tendsto_of_monotone hf hm ht⟩

theorem oriented_increment {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {a b : ℝ} {U : Set ℝ} {h : ℝ → B} (ho : IsOpen U) (hs : uIcc a b ⊆ U)
    (hh : ContDiffOn ℝ 1 h U) :
    IntervalIntegrable (deriv h) volume a b ∧ (∫ t in a..b, deriv h t) = h b - h a := by
  have hc : ContinuousOn (deriv h) (uIcc a b) := by
    intro x hx
    exact (((hh.contDiffAt (ho.mem_nhds (hs hx))).continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  have hi : IntervalIntegrable (deriv h) volume a b := hc.intervalIntegrable
  exact ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => ((hh.contDiffAt (ho.mem_nhds (hs hx))).differentiableAt
      one_ne_zero).hasDerivAt) hi⟩

end Curvature.Weighted.EllipticBackground
