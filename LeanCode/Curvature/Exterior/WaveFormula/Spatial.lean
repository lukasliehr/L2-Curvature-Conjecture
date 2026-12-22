import Curvature.Exterior.WaveFormula.Null

/-!
# Spatial trace of the phase Hessian

For `st:fd094-2:wave-formula`, the covariant derivative of −rN
has one term proportional to the derivative of N, and a rank-one
term with trace −N(r). Compute the first trace in the Cartesian basis.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event)
open NormalFoliation (space spaceL sliceGamma grad hessian laplacian)
open Chart (traceL traceL_eq_sum)
open RicciCoordinates (Γ basis basis_apply basis_repr Γ_chart)
open Sobolev (axis)

variable {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S) (w : Sphere) {z : Event}

theorem direction_diff (hz : z ∈ inside S) : DifferentiableAt ℝ (direction d w) z :=
  (((normal_smooth d w).mono (inside_subset _)).contDiffAt
    ((inside_open _).mem_nhds hz)).differentiableAt (by simp)

theorem connection (hz : z ∈ inside S) (i : Fin 3) (v : Space) :
    sliceGamma (leaf d) z (axis i) v i =
      ∑ j, Γ (spatial d z.1) i i j z.2 * v j := by
  have ht := (inside_subset S hz).1
  have hg : ContDiffOn ℝ ∞ (spatial d z.1) univ := (d.smooth_g.spatial ht).contDiffOn
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm,Γ_chart (metric₂ d ht) hg (mem_univ _) i i j]
  rfl

def covariant (z : Event) : Space →L[ℝ] Space :=
  (fderiv ℝ (direction d w) z).comp (spaceL Space) +
    (sliceGamma (leaf d) z).flip (direction d w z)

theorem divergence_eq (hz : z ∈ inside S) :
    traceL (covariant d w z) = divergence d z.1 z.2 w := by
  rw [traceL_eq_sum _ (basis 3),divergence,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis_apply,basis_repr,covariant,add_apply,PiLp.add_apply,ContinuousLinearMap.flip_apply]
  change ((fderiv ℝ (direction d w) z).comp (spaceL Space) (axis i)) i +
    sliceGamma (leaf d) z (axis i) (direction d w z) i = _
  rw [connection d hz i,← NormalFoliation.slice_derivative (direction_diff d w hz)]
  rfl

theorem raised_hessian (hz : z ∈ inside S) :
    (leaf d z).inverse.comp (hessian (leaf d) (phase d w) z) =
      -(rate d w z) • covariant d w z -
        ((fderiv ℝ (rate d w) z).comp (spaceL Space)).smulRight (direction d w z) := by
  have hn := (inside_open _).mem_nhds hz
  have hr : DifferentiableAt ℝ (rate d w) z :=
    (((rate_smooth d w).mono (inside_subset _)).contDiffAt hn).differentiableAt (by simp)
  have he : grad (leaf d) (phase d w) =ᶠ[𝓝 z] (-rate d w) • direction d w :=
    ((inside_open _).eventually_mem hz).mono fun _ hy => leaf_gradient d w hy
  apply ContinuousLinearMap.ext
  intro v
  have hh : hessian (leaf d) (phase d w) z v =
      leaf d z (fderiv ℝ (grad (leaf d) (phase d w)) z (space v) +
        sliceGamma (leaf d) z v (grad (leaf d) (phase d w) z)) :=
    ContinuousLinearMap.ext fun u => ((block d).derivative_grad (phase_inside d w) hz v u).symm
  rw [ContinuousLinearMap.comp_apply,hh,((block d).spatial_invertible hz).inverse_apply_self,
    he.fderiv_eq,he.eq_of_nhds,fderiv_smul hr.neg (direction_diff d w hz),fderiv_neg]
  simp only [add_apply,smul_apply,Pi.neg_apply,Pi.smul_apply',neg_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.flip_apply,map_neg,map_smul,neg_smul,
    sub_apply,covariant,ContinuousLinearMap.comp_apply,NormalFoliation.spaceL_apply,smul_add]
  abel

theorem laplace (hz : z ∈ inside S) :
    laplacian (leaf d) (phase d w) z =
      -(rate d w z) * divergence d z.1 z.2 w -
        fderiv ℝ (rate d w) z (space (direction d w z)) := by
  rw [laplacian,raised_hessian d w hz,map_sub,map_smul,smul_eq_mul,divergence_eq d w hz]
  exact congrArg (_ - ·) (LinearMap.trace_smulRight
    ((fderiv ℝ (rate d w) z).comp (spaceL Space)).toLinearMap (direction d w z))

end Curvature.Exterior.WaveFormula
