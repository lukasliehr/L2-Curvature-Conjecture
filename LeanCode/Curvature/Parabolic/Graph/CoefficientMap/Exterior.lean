import Curvature.Parabolic.Graph.CoefficientMap.Jet

/-!
# The coefficients outside the data ball

The inverse is verified by multiplication. All dependencies
on height disappear, including the translated vertical variable.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (form grad)
open Sobolev (axis)

def square (p : Plane) := vecMulVec p.ofLp p.ofLp

theorem gamma_one (p : Plane) : gamma 1 p = 1 + square p := by
  ext i j
  change form 1 (point (axis i) (p i)) (point (axis j) (p j)) = _
  rw [form_one,point_inner,← form_one]
  change form 1 (RicciCoordinates.axis i) (RicciCoordinates.axis j) + _ = _
  rw [RicciCoordinates.form_axis]
  rfl

theorem square_mul (p : Plane) : square p * square p = ‖p‖^2 • square p := by
  have he : p.ofLp ⬝ᵥ p.ofLp = ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [square,vecMulVec_mul_vecMulVec,he]
  ext i j
  rw [Matrix.smul_apply,vecMulVec_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    mul_left_comm]

theorem gamma_one_inverse (p : Plane) :
    (gamma 1 p)⁻¹ - 1 = -((1+‖p‖^2)⁻¹ • square p) := by
  have hh : (1 + square p) * square p = (1 + ‖p‖^2) • square p := by
    rw [add_mul,one_mul,square_mul,add_smul,one_smul]
  have hi : gamma 1 p * (1-(1+‖p‖^2)⁻¹ • square p) = 1 := by
    rw [gamma_one,mul_sub,mul_one,mul_smul_comm,hh,inv_smul_smul₀ (by positivity),add_sub_cancel_right]
  rw [Matrix.inv_eq_right_inv hi,sub_right_comm,sub_self,zero_sub]

theorem W_one (p : Plane) : W 1 p = √(1+‖p‖^2) := by
  rw [W,Matrix.inv_eq_right_inv (one_mul (1:RicciCoordinates.Mat 3)),form_one,real_inner_self_eq_norm_sq,q,point_norm_sq,norm_neg,
    one_pow,add_comm]

theorem B_one (p : Plane) : B 1 0 0 p = √(1+‖p‖^2) := by
  have hc : C 1 0 p = 0 := by
    have hh (u v : Ambient) : connection 1 0 u v = 0 := by
      ext i
      simp [connection,RicciCoordinates.G,RicciCoordinates.L]
    ext i j
    simp [C,hh]
  simp [B,hc,W_one,Graph.trace,RicciCoordinates.form_apply]

variable {R : ℝ} {g k : Field} (h : Data R g k)

include h

theorem exterior {w : Source} (hw : R < ‖position w‖) :
    (coeff (J g k w)).fst.val = -((1+‖direction w‖^2)⁻¹ • square (direction w)) ∧
    (coeff (J g k w)).snd = √(1+‖direction w‖^2)-1 := by
  have hh : g =ᶠ[𝓝 (position w)] fun _ => 1 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hw)).mono fun x hx =>
      (h.exterior _ hx).1
  have he : grad g (position w) = 0 := by
    funext i
    exact (DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)) (axis i)).trans (by simp)
  have heq := substitution h w
  rwa [(h.exterior _ hw).1,(h.exterior _ hw).2,he,gamma_one_inverse,B_one] at heq

end Curvature.Parabolic.Graph.Coefficient
