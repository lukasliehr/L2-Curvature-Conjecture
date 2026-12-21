import Curvature.Harmonic.Exterior
import Curvature.Harmonic.Exterior.Decay.Cutoff
import Curvature.Harmonic.InteriorHessian.Matrix

/-!
# Uniform smallness of the exterior inverse metric

Step 2 of `st:a3-harmonic-order:coordinates`. The chosen radius
depends only on the two input radii, the comparison factor and the
weighted order-two bound. Higher intrinsic norms are not used.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted weightedNorm exterior)
open Weighted.ExteriorBound (pointCost)

local notation "I" => 𝓘(ℝ,X)

def firstRadius (R r Λ M : ℝ) : ℝ := max R 0 + 1 + (2 * Λ * pointCost ((R+r)/2) R * M) ^ 2

theorem firstRadius_ge_one (R r Λ M : ℝ) : 1 ≤ firstRadius R r Λ M := by
  unfold firstRadius
  exact (le_add_of_nonneg_left (le_max_right _ _)).trans (le_add_of_nonneg_right (sq_nonneg _))

variable {R r Λ M : ℝ}

theorem firstRadius_ge (_hr : 0 < r) (_hR : r < R) (_hΛ : 1 ≤ Λ) (_hm : 0 ≤ M) :
    R ≤ firstRadius R r Λ M :=
  (le_max_left R 0).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (sq_nonneg _)))

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace X M₀] [IsManifold I ∞ M₀]
    {g : BilinearField I M₀} {hg : IsRiemannian I g} (c : ExteriorChart hg r Λ)

theorem inverse_difference {x : X} (hx : x ∈ c.y.target) :
    ‖c.a x - 1‖ ≤ Λ * ‖c.G x - 1‖ := by
  have he : c.a x * (c.G x - 1) = -(c.a x - 1) := by
    rw [Matrix.mul_sub,Matrix.mul_one,neg_sub]
    unfold a
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (c.positive hx).det_pos.ne')]
  rw [← norm_neg (c.a x - 1),← he]
  exact (MatrixBounds.frobenius_mul _ _).trans
    (mul_le_mul_of_nonneg_right (c.inv_bound hx) (norm_nonneg _))

theorem metric_decay (hR : r < R)
    (hM : MemWeighted (exterior ((R+r)/2)) 2 (-1/2) (c.G - 1))
    (h : weightedNorm (exterior ((R+r)/2)) 2 (-1/2) (c.G - 1) ≤ ENNReal.ofReal M)
    (hm : 0 ≤ M) {x : X} (hx : R < ‖x‖) :
    Real.sqrt (Weighted.weight x) * ‖c.G x - 1‖ ≤ pointCost ((R+r)/2) R * M := by
  letI := InteriorHessian.frobeniusInner 3
  have hr := c.radius
  have hc : ContinuousOn (c.G - 1) (exterior ((R+r)/2)) := by
    refine (c.smooth.continuousOn.mono ?_).sub continuousOn_const
    intro z hz
    exact c.mem_target.mpr ((show r < (R+r)/2 by linarith).trans hz)
  exact Weighted.ExteriorBound.decay (by linarith) (by linarith) hM hc h hm hx

theorem inverse_tail (hR : r < R)
    (hM : MemWeighted (exterior ((R+r)/2)) 2 (-1/2) (c.G - 1))
    (h : weightedNorm (exterior ((R+r)/2)) 2 (-1/2) (c.G - 1) ≤ ENNReal.ofReal M)
    (hm : 0 ≤ M) : ∀ x ∈ exterior (firstRadius R r Λ M), ‖c.a x - 1‖ ≤ 1/2 := by
  intro x hx
  have hx' : R < ‖x‖ := (firstRadius_ge c.radius hR c.one hm).trans_lt hx
  have hd := c.metric_decay hR hM h hm hx'
  have hv := c.inverse_difference (c.mem_target.mpr (hR.trans hx'))
  have hΛ := zero_lt_one.trans_le c.one
  have hs : 2 * Λ * pointCost ((R+r)/2) R * M ≤ Real.sqrt (Weighted.weight x) := by
    apply Real.le_sqrt_of_sq_le
    exact (le_add_of_nonneg_left (show 0 ≤ max R 0 + 1 by positivity)).trans
      ((le_of_lt hx).trans (Weighted.norm_le_weight x))
  have hp := Real.sqrt_pos.mpr (Weighted.weight_pos x)
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ Real.sqrt (Weighted.weight x) * (Λ * ‖c.G x - 1‖) :=
      mul_le_mul_of_nonneg_left hv hp.le
    _ = Λ * (Real.sqrt (Weighted.weight x) * ‖c.G x - 1‖) := mul_left_comm _ _ _
    _ ≤ Λ * (pointCost ((R+r)/2) R * M) := mul_le_mul_of_nonneg_left hd hΛ.le
    _ ≤ _ := by linarith

end Curvature.Harmonic.ExteriorChart
