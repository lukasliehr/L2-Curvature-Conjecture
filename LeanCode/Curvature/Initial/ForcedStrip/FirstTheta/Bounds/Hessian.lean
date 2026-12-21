import Curvature.Initial.ForcedStrip.Levels.Scalar
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm
import Curvature.Initial.ForcedStrip.VectorTrace.Regular
import Curvature.Initial.ForcedStrip.LapseMultipliers.Continuity

/-!
# The leaf Hessian as a projected derivative

For `st:initial-angular:first-T`, first differentiate the projected
gradient on the whole closed strip. Projection of the output and
the differentiation argument gives the actual chart Hessian. Both
projections decrease the metric square sum.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)
open Continuity (frame length)
open VectorTrace (regular_dP)
open VectorTrace.Elliptic (frame_sq linear_le)
open LapseMultipliers (length_sq projection_le)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ)
    {x : Ambient}

set_option maxHeartbeats 480000

namespace Bounds

def projected (F : Phase) (g : Field) (w : Sphere) (φ : Ambient → ℝ) (x : Ambient) :=
  (F.projectionCLM g w x).comp
    ((F.vectorDCLM g w x (F.dP g w φ)).comp (F.projectionCLM g w x))

include H hφ

theorem derivative (hx : x ∈ F.S w) (u : Ambient) :
    F.vectorD g w (F.dP g w φ) x u =
    F.vectorD g w (F.gradScalar g w φ) x u -
      fderivWithin ℝ (F.nScalar g w φ) (F.S w) x u • F.N g w x -
      F.nScalar g w φ x • F.vectorD g w (F.N g w) x u := by
  have he : F.dP g w φ = fun z =>
      F.gradScalar g w φ z - F.nScalar g w φ z • F.N g w z := by
    funext z
    rw [Phase.dP,Phase.projection,form_symm (H.ambient.data.metric_symm z)]
    rfl
  have hq := (H.inverse.regular_nScalar H.ambient hφ).smooth.differentiableOn (by simp) _ hx
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx
  have hg : Regular (F.S w) (F.gradScalar g w φ) :=
    ((H.ambient.joint_inverse F).restrict w).apply (hφ.differential (F.unique w))
  have hu := F.unique w x hx
  have hqn : DifferentiableWithinAt ℝ (fun z => F.nScalar g w φ z • F.N g w z) (F.S w) x :=
    hq.smul hn
  rw [he]
  simp only [Phase.vectorD,fderivWithin_fun_sub hu (hg.smooth.differentiableOn (by simp) _ hx) hqn,
    fderivWithin_fun_smul hu hq hn,sub_apply,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,map_smul,map_sub,smul_add]
  abel

theorem hessian_projected (hx : x ∈ F.S w) (u v : Ambient) :
    F.hessianP g w φ x u v = form (g x) (projected F g w φ x u) v := by
  have hp := H.ambient.data.positive
  have he (z) := F.projected_tangent w hp H.inverse hx z
  have hu := H.hessian_tangent hx hφ (he u) (he v)
  have he' (z) := F.projection_idem w x z (H.inverse.unit hp w hx)
  have hn : form (g x) (F.N g w x) (F.projection g w x v) = 0 :=
    (form_symm (H.ambient.data.metric_symm x) _ _).trans
      (F.projected_unit hp w x v (H.inverse.unit hp w hx))
  simp only [Phase.hessian_apply,Phase.hessianP,Phase.theta,Phase.vectorDP,he'] at hu
  rw [projected,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Phase.projectionCLM_apply,Phase.projectionCLM_apply,Phase.vectorDCLM_apply,
    F.projection_adjoint hp,derivative H hφ hx]
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hn,mul_zero,
    sub_zero,hu,Phase.hessianP]
  ring

theorem projected_sq (hx : x ∈ F.S w) :
    F.hessianLength g w φ x ^ 2 =
      ∑ i, length (g x) (projected F g w φ x (frame (g x) i))^2 := by
  rw [Phase.hessianLength,Continuity.norm₂,Real.sq_sqrt (by positivity)]
  simp_rw [hessian_projected H hφ hx,frame_sq (H.ambient.data.positive x)]

omit hφ in
theorem split_length (hx : x ∈ F.S w) (L : Ambient →L[ℝ] Ambient) :
    (∑ i, length (g x) (L (frame (g x) i))^2) =
      (∑ i, length (g x) (L (F.leafFrame g w x i))^2) + length (g x) (L (F.N g w x))^2 := by
  simp_rw [length_sq (H.ambient.data.positive x)]
  exact LapseMultipliers.split H hx ((form (g x)).bilinearComp L L)

theorem projected_le (hx : x ∈ F.S w) :
    F.hessianLength g w φ x ≤ F.vectorDLength g w (F.dP g w φ) x := by
  let L := projected F g w φ x
  let e := F.leafFrame g w x
  let V := F.dP g w φ
  have hp := H.ambient.data.positive
  have hs := split_length H hx L
  have hn : L (F.N g w x) = 0 := by
    have hz : F.projectionCLM g w x (F.N g w x) = 0 := by
      rw [Phase.projectionCLM_apply,Phase.projection,H.inverse.unit hp w hx,one_smul,sub_self]
    simp only [L,projected,ContinuousLinearMap.comp_apply,hz,map_zero]
  have hi (i) : length (g x) (L (e i)) ≤ length (g x) (F.vectorD g w V x (e i)) := by
    rw [show L (e i) = F.projection g w x
      (F.vectorD g w V x (F.projection g w x (e i))) from rfl,
      F.projection_fixed w hp H.inverse hx _ (F.frame_du w g H.inverse hx i)]
    exact projection_le H hx _
  apply le_of_sq_le_sq _ (show 0 ≤ F.vectorDLength g w V x from Real.sqrt_nonneg _)
  rw [projected_sq H hφ hx,hs,hn,show length (g x) 0 = 0 by simp [length],zero_pow
    (by decide : (2:ℕ) ≠ 0),add_zero,LapseMultipliers.derivative_sq H hx V]
  refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
  rw [Phase.vectorPLength,Real.sq_sqrt (by positivity)]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (show 0 ≤ length (g x) (L (e i)) from Real.sqrt_nonneg _) (hi i) 2

end Bounds

include H hφ

theorem hessianP_le (hx : x ∈ F.S w) (u v : Ambient) :
    |F.hessianP g w φ x u v| ≤ F.hessianLength g w φ x * length (g x) u * length (g x) v := by
  let L := Bounds.projected F g w φ x
  let A := (form (g x)).comp L
  have hp := H.ambient.data.positive x
  have he : (∑ i, A.flip v (frame (g x) i) ^ 2) ≤
      (F.hessianLength g w φ x * length (g x) v) ^ 2 := by
    rw [mul_pow,Bounds.projected_sq H hφ hx,Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := VectorTrace.Elliptic.form_le hp (L (frame (g x) i)) v
    simpa only [sq_abs,mul_pow] using! pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [Bounds.hessian_projected H hφ hx]
  exact (linear_le hp (A.flip v) u).trans ((mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),he⟩)
    (Real.sqrt_nonneg _)).trans_eq (mul_right_comm _ _ _))

end Curvature.Initial.ForcedStrip.FirstTheta
