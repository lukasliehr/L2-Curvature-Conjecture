import Curvature.Strategy.Provisional.GraphLabels
import Curvature.Strategy.Provisional.Straightening

/-!
# The comparison of transported charts

For `st:a28-optical-prefix:tails`. If the differentials of a chart and of its inverse are at most
`D` on all slices and `Λ⁻¹I ≤ g ≤ ΛI`, then the metric in the labels lies between `(ΛD²)⁻¹` and
`ΛD²` times the Euclidean one. The transitions between the graph and angular labels have
differentials of norm at most `D²` in both directions. So bounded differentials give the comparison
of the labels.
-/

open Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (join join_norm)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}

/-- Bounds of the differentials in both directions compare the metric with that of the labels. -/
theorem FaceChart.comparison_of_differentials {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)
    (h : UniformDatum T Λ) (hD : 1 ≤ D)
    (h₁ : ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels, ‖fderiv ℝ (fun q => C.X (t,q)) q w‖ ≤ D * ‖join w‖)
    (h₂ : ∀ t ∈ Icc 0 S, ∀ x v : Space,
      ‖join (fderiv ℝ (fun x => C.inverse (t,x)) x v)‖ ≤ D * ‖v‖) :
    C.Comparison (Λ*D^2) := by
  intro t ht q w
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le h.one
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let z : Space := Parabolic.spatialDeriv C.X (t,q) w
  have k₁ : ‖z‖ ≤ D * ‖join w‖ := h₁ t ht q w
  have k₂ : ‖join w‖ ≤ D * ‖z‖ := by
    have k := h₂ t ht (C.X (t,q)) z
    rwa [C.inverse_deriv ht q w] at k
  obtain ⟨m₁,m₂⟩ := h.comparison t ht (C.X (t,q)) z
  rw [← join_norm]
  change _ ≤ T.slab.slice (t,C.X (t,q)) z z ∧ T.slab.slice (t,C.X (t,q)) z z ≤ _
  constructor
  · refine le_trans ?_ m₁
    rw [mul_inv,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hΛ₀.le)
    rw [inv_mul_le_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) k₂ 2
  · refine m₂.trans ?_
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k₁ 2) hΛ₀.le

private theorem trans_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e f : FaceLabels ≃ₘ[ℝ] F) (hD : 0 ≤ D) (he : ∀ q w, ‖fderiv ℝ e q w‖ ≤ D * ‖join w‖)
    (hf : ∀ x v, ‖join (fderiv ℝ f.symm x v)‖ ≤ D * ‖v‖) (q w : FaceLabels) :
    ‖join (fderiv ℝ (e.trans f.symm) q w)‖ ≤ D^2 * ‖join w‖ := by
  have hd : fderiv ℝ (e.trans f.symm) q w = fderiv ℝ f.symm (e q) (fderiv ℝ e q w) :=
    DFunLike.congr_fun (fderiv_comp q (f.symm.contDiff.differentiable (by simp) (e q))
      (e.contDiff.differentiable (by simp) q)) w
  rw [hd,sq,mul_assoc]
  exact (hf _ _).trans (mul_le_mul_of_nonneg_left (he q w) hD)

/-- Bounded differentials of both families of charts give the comparison of the labels. -/
theorem LabelCharts.Differentials.bounded {L : LabelCharts h}
    (H : L.Differentials (Icc 0 S) D) (hD : 1 ≤ D) : L.Bounded (Λ*D^2) := by
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hle : D^2 ≤ Λ*D^2 := le_mul_of_one_le_left (sq_nonneg _) h.one
  exact
    { one := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hD)
      graph := fun σ θ => (L.graphChart σ θ).comparison_of_differentials h hD (H.graph σ θ)
        (H.graph_symm σ θ)
      angular := fun σ θ => (L.angularChart σ θ).comparison_of_differentials h hD (H.angular σ θ)
        (H.angular_symm σ θ)
      transition := fun σ θ t ht q w => (trans_bound (L.graph σ θ t) (L.angular σ θ t) hD₀
        (H.graph σ θ t ht) (H.angular_symm σ θ t ht) q w).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      transition_symm := fun σ θ t ht q w => (trans_bound (L.angular σ θ t) (L.graph σ θ t) hD₀
        (H.angular σ θ t ht) (H.graph_symm σ θ t ht) q w).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) }

end Curvature.Strategy.Provisional
