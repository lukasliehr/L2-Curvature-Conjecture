import Curvature.Initial.FluxDerivative.Defects
import Curvature.Initial.NormalLapseEstimate.Geometry
import Curvature.Initial.LapseBridge.Smooth

/-!
# Components of the two-slot source in the graph

For `st:fd069-2:differentiated` use the increasing graph extension
and one Cartesian representative of the combined source on its
open image. The test vectors at each prefix point have length
at most two. This includes both time endpoints.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FluxDerivative
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed)
open RicciCoordinates (Mat form field)
open Continuity (times box frame length)
open Local (rotate)
open Sobolev (axis)
local notation "I" => 𝓘(ℝ,Ambient)
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open LapseBridge (g k phase ambient tensor levels N T chart k_regular smoothData
  X Xj Z J M ρ a β A mem before leaf X_eq Z_eq smooth_Z)
open NormalLapseEstimate (R₀ W defectSize)
open PrefixTilt.Model (fr ortho fr_apply)
open SpatialBounds (thetaSize vLength partialLength)
open Continuity (derivativeLength tensorLength ricciLength)

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

def U (j : Fin 2) (s : ℝ) (y : Plane) :=
  Tensor.oneFormEquiv _ ((levels H).divergenceTensor ((levels H).sourceTensor (tensor H))
    (X H s y)) (Xj H j s y) + (levels H).sourceC (tensor H) (Z H j) (X H s y)

variable {s : ℝ} (hs : s ∈ times b) (y : Plane)

include hs

theorem axis_length (j : Fin 2) :
    length (g H (X H s y)) (Xj H j s y) ≤ 2 := by
  rw [X_eq H hs,Xj]
  unfold LapseBridge.f
  rw [GraphExtension.slope_at hs.1]
  apply Real.sqrt_le_iff.mpr
  have hh := (H.measures.metric_bounds (s,y) ⟨hs,trivial⟩ (axis j)).2
  rw [Parabolic.Graph.metric,Parabolic.Graph.gamma_form,Parabolic.Graph.lift_axis,Sobolev.norm_axis]
    at hh
  exact ⟨by norm_num,hh.trans (by norm_num)⟩

theorem normal_length : length (g H (X H s y)) (N H (X H s y)) = 1 := by
  change √(ambient H (X H s y) (N H (X H s y)) (N H (X H s y))) = 1
  rw [(levels H).unit (mem H (before H hs) y),Real.sqrt_one]

theorem combined (v z : Ambient) :
    |T H (X H s y) v z| ≤ R₀ (g H) (k H) u.solution.f (s,y) *
      length (g H (X H s y)) v * length (g H (X H s y)) z := by
  have hx := mem H (before H hs) y
  have hh := (levels H).combined_le (tensor H) hx v z
  have h₁ := NormalLapseEstimate.derivative_eq (chart H) hx
  have h₂ := NormalLapseEstimate.ricci_eq (chart H) hx
  change (levels H).metric.tensorNorm (Tensor.covariantDerivative (finBasis ℝ Ambient)
    (levels H).metric.toSmoothMetric (Tensor.ofFormField (tensor H)) (X H s y)) =
    derivativeLength (g H) (k H) (X H s y) at h₁
  change (levels H).metric.tensorNorm ((levels H).metric.ricciJetTensor 0 (X H s y)) =
    ricciLength (g H) (X H s y) at h₂
  rw [h₁,h₂] at hh
  rw [R₀,← X_eq H hs]
  exact hh

theorem J_le (j : Fin 2) :
    |J H j s y| ≤ 2 * R₀ (g H) (k H) u.solution.f (s,y) := by
  rw [J,abs_neg]
  refine (combined H hs y _ _).trans ?_
  rw [normal_length H hs,mul_one,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (axis_length H hs y j)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem M_le (i j : Fin 2) :
    |M H i j s y| ≤ 4 * R₀ (g H) (k H) u.solution.f (s,y) := by
  refine (combined H hs y _ _).trans ?_
  have h₀ : 0 ≤ R₀ (g H) (k H) u.solution.f (s,y) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (axis_length H hs y i) h₀)
    (axis_length H hs y j) (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  ring

end Curvature.Initial.FluxDerivative
