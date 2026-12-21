import Curvature.Initial.ScalarImplicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Cartesian cutoff background

Remark 45.6 (`st:initial-cont:cartesian-buffer:background`).
The graph assertion is `Initial.scalar_implicit`. For chain, bilinear,
permutation, and convex bounds use `GeometryBackground.chain`,
`HarmonicBackground.bilinear`, `Sobolev.directional_perm`, and
`GeometryBackground.mean_value`. The image and substitution statements
are `Wave.jacobian_substitution` and `Wave.patch_derivative`. Compactness,
finite subcovers, and maxima are `Optical.compact_iff_closed_bounded`,
`GeometryBackground.compact_cover`, and `Optical.compact_extrema`.
-/

open MeasureTheory

namespace Curvature.Initial

theorem lower_increment {h : ℝ → ℝ} {c v w : ℝ} (hd : Differentiable ℝ h)
    (hl : ∀ t, c ≤ deriv h t) (hvw : v ≤ w) :
    c * (w-v) ≤ h w - h v :=
  mul_sub_le_image_sub_of_le_deriv hd hl hvw

/-- This includes Euclidean volume and its completion, which have
the same almost-everywhere filter. -/
theorem continuous_bound {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℝ} {b : ℝ} (hf : Continuous f)
    (h : ∀ᵐ x ∂μ, f x ≤ b) (x : X) : f x ≤ b := by
  by_contra! hlt
  have ho : IsOpen {y | b < f y} := isOpen_lt continuous_const hf
  exact (ho.measure_pos μ ⟨x,hlt⟩).ne'
    (measure_mono_null (fun _ hy => not_le.mpr hy) (ae_iff.mp h))

end Curvature.Initial
