import Curvature.Exterior.GraphBounds.Inverse
import Curvature.Exterior.Velocity.Christoffel

/-!
# Metric comparison on a buffered graph

The metric bounds of `st:fd094-1:graph-domain` use the Frobenius
norm of the full spacetime defect at the actual graph point. The
same smallness bound gives ellipticity and both inverse thresholds.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (X Mat SpatialVector eta entryNorm)
open Sobolev (classicalGradient axis)
open Weighted.TensorChange (Comparable)
open GraphBounds (induced)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)
    {Y : ℝ × SpatialVector → SpatialVector} {t : ℝ} {z : SpatialVector}

theorem graphMetric_induced (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector) :
    d.graphMetric Y t z =
      induced (d.G (d.graph Y t z)).val (classicalGradient (d.height Y t) z) := by
  ext i k
  rw [graphMetric,Matrix.of_apply,graphTangent_axis,graphTangent_axis]
  rfl

theorem metric_frobenius {x : X} (hx : x ∈ target τ) :
    ‖(d.G x).val - eta.val‖ ≤ C 0 * f.amplitude j := by
  refine le_trans ?_ (d.metric_bound hx)
  apply le_of_sq_le_sq _ (show 0 ≤ entryNorm (d.G x - eta) from norm_nonneg _)
  rw [frobenius_norm_sq,Einstein.entryNorm_sq]
  exact le_rfl

variable (hi : GraphInverse (width f j) d.projection Y) (ht : t ∈ Icc 0 (width f j))
    (hz : z ∈ ball (0:SpatialVector) (3/8))

include hi ht hz

theorem graph_deviation (hp : ‖classicalGradient (d.height Y t) z‖ ≤ 1/4) :
    ‖d.graphMetric Y t z - 1‖ ≤
      ‖classicalGradient (d.height Y t) z‖^2 + 2*C 0 * f.amplitude j := by
  have hh := d.metric_frobenius (d.graph_target hi ht hz)
  have he : 1 + ‖classicalGradient (d.height Y t) z‖^2 ≤ 2 := by
    nlinarith [norm_nonneg (classicalGradient (d.height Y t) z)]
  rw [graphMetric_induced,mul_assoc]
  exact (GraphBounds.deviation _ _).trans
    (add_le_add le_rfl (mul_le_mul he hh (norm_nonneg _) (by norm_num)))

theorem graph_bounds (hp : ‖classicalGradient (d.height Y t) z‖ ≤ 1/4)
    (hsmall : ‖classicalGradient (d.height Y t) z‖^2 + 2*C 0 * f.amplitude j ≤
      min 1 graphThreshold / 2) :
    Comparable (d.graphMetric Y t z) (1/2) 2 ∧
      ‖(d.graphMetric Y t z)⁻¹ - 1‖ ≤ graphThreshold := by
  have h := (d.graph_deviation hi ht hz hp).trans hsmall
  have hh := h.trans (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num))
  exact ⟨GraphBounds.comparison hh,(GraphBounds.invert hh).2.2.trans
    (by linarith only [h,min_le_right (1:ℝ) graphThreshold])⟩

end Curvature.Exterior.Comparison
