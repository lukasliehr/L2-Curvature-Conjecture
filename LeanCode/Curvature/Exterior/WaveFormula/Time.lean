import Curvature.Exterior.WaveFormula.Null

/-!
# Time component of the wave operator

For `st:fd094-2:wave-formula`, the negative sign in the definition
of k gives D_N T = −k♯(N). Thus the mixed Hessian is N(r) − r k(N,N).
The unit normal has negative square, so the time term in the wave
operator equals this mixed Hessian.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event)
open NormalFoliation (space normalD normalDerivative sliceHessian sliceHessian_field laplacian)
open NormalFoliation renaming normal → T
open Chart (scalarLaplace scalarHessian)

variable {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S) (w : Sphere) {z : Event}

theorem derivative_normal (hz : z ∈ inside S) (v : Space) :
    fderiv ℝ (phase d w) z (normalD d.n (metric d) z v) =
      rate d w z * NormalFoliation.k d.n (metric d) z v (direction d w z) := by
  rw [(block d).normalD_eq hz,map_neg,← (block d).grad_lower hz,leaf_gradient d w hz,
    map_smul,smul_apply,smul_eq_mul,(block d).spatial_symm hz (direction d w z),
    (block d).shape_lower hz,neg_mul,neg_neg]

theorem mixed (hz : z ∈ inside S) (v : Space) :
    scalarHessian (metric d) (phase d w) z (space v) (T d.n z) =
      fderiv ℝ (rate d w) z (space v) -
        rate d w z * NormalFoliation.k d.n (metric d) z v (direction d w z) := by
  have hn := (inside_open _).mem_nhds hz
  have hd := (((phase_inside d w).fderiv_of_isOpen (inside_open _) (m := ∞) (by simp)).contDiffAt
    hn).differentiableAt (by simp)
  have ht := ((block d).normal_smooth.contDiffAt hn).differentiableAt (by simp)
  have he : normalDerivative d.n (phase d w) =ᶠ[𝓝 z] rate d w :=
    ((inside_open _).eventually_mem hz).mono fun _ hy => phase_normal d w hy
  change sliceHessian (metric d) (phase d w) z (space v) (T d.n z) = _
  rw [← he.fderiv_eq,← derivative_normal d w hz v]
  exact sliceHessian_field (metric d) hd ht (fun _ => space v)

theorem split (hm : Maximal d) (hz : z ∈ inside S) :
    scalarLaplace (metric d) (phase d w) z =
      fderiv ℝ (rate d w) z (space (direction d w z)) -
        rate d w z * NormalFoliation.k d.n (metric d) z (direction d w z) (direction d w z) +
          laplacian (leaf d) (phase d w) z := by
  have he := hessian_sum d w hz
  rw [(block d).hessian_normal (phase_inside d w) hz,mixed d w hz] at he
  rw [(block d).wave_split (phase_inside d w) hz,mean_zero d hm hz,zero_mul,add_zero]
  linarith only [he]

end Curvature.Exterior.WaveFormula
