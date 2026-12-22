import Curvature.Initial.SelectedErrors.Basic
import Curvature.Initial.SelectedCartesian.Sphere
import Curvature.Initial.SmoothProfile.Components

/-!
# Unshifted angular derivative of the normal

The differential of the round inclusion contributes the two
orthonormal vectors. Add their square-sum norm before converting
the Cartesian output slot to metric length.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedErrors
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient)
open PacketInput (Parameters Base H2real)
open DiagonalCaps (Geometry H1real)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε C : ℝ} {D : Base P ε}

def inclusion (w : Sphere) : Gradient 2 Space :=
  WithLp.toLp 2 fun i => (frame w i).val

def normal (D : Base P ε) (w : Sphere) (x : Space) : Gradient 2 Space :=
  WithLp.toLp 2 fun i => d (fun z => D.graph.N z x) w (frame w i)

theorem inclusion_norm (w : Sphere) : ‖inclusion w‖ = √2 := by
  have he (i) : ‖inclusion w i‖ = 1 := (frame w).orthonormal.1 i
  rw [← Real.sqrt_sq (norm_nonneg _),Sobolev.gradient_norm_sq]
  simp [he]

variable (D : Base P ε) (w : Sphere) (x : Space)

theorem error_eq (v : planeAt w) :
    d (fun z => D.normalError z x) w v =
      d (fun z => D.graph.N z x) w v - v.val := by
  have hn := AngularChain.extension (SelectedCartesian.angular_normal D.graph.toRegular x w)
  have he : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (fun z : Sphere => z.val) w :=
    contMDiff_coe_sphere w
  have hi := AngularChain.extension he
  have h₀ : (fun z => D.normalError z x) ∘ Coercivity.radial =
      ((fun z => D.graph.N z x) ∘ Coercivity.radial) -
        ((fun z : Sphere => z.val) ∘ Coercivity.radial) := rfl
  rw [d,h₀,fderiv_sub (hn.differentiableAt (by simp)) (hi.differentiableAt (by simp)),sub_apply]
  exact congrArg (_ - ·) (SmoothProfile.angular_id w v)

theorem error_length : ‖normal D w x - inclusion w‖ = ‖D.angularError w x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Sobolev.gradient_norm_sq,D.angularError_sq]
  simp_rw [error_eq]
  rfl

theorem normal_length :
    D.geometry.dNLength w x ≤ √2 * (√2 + ‖D.angularError w x‖) := by
  have hh := (AuxiliaryMetric.slot (g := D.g) D.graph.comparable x
    (fun i => d (fun z => D.graph.N z x) w (frame w i))).1
  have hu : D.geometry.dNLength w x ≤ √2 * ‖normal D w x‖ := by
    conv_rhs => rw [← Real.sqrt_sq (norm_nonneg (normal D w x)),Sobolev.gradient_norm_sq]
    exact hh
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← inclusion_norm w,← error_length]
  exact (norm_le_norm_sub_add (normal D w x) (inclusion w)).trans_eq (add_comm _ _)

end Curvature.Initial.SelectedErrors
