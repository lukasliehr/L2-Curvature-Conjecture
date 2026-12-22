import Curvature.Exterior.WaveFormula.Geometry
import Curvature.Exterior.WaveFormula.Regular

/-!
# The null gradient in the physical coordinates

For `st:fd094-2:wave-formula`, write r = Tu and use the orientation
grad u = −r (T + N). The differentiated null identity determines
the time block of the Hessian from the mixed block.
-/

open Filter Set
open scoped ContDiff Topology Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.WaveFormula

open Angular (Sphere Space)
open Optical.NormalData (Event momentum column_apply)
open NormalFoliation (space time normalDerivative grad)
open NormalFoliation renaming normal → T
open Chart (scalarGradient scalarHessian gradientSquare)

variable {Λ R R₀ S : ℝ} (d : ScaledPhase Λ R R₀ S) (w : Sphere) {z : Event}

def rate (z : Event) := (b d z.1 z.2 w)⁻¹
def direction (z : Event) := N d z.1 z.2 w

theorem phase_inside : ContDiffOn ℝ ∞ (phase d w) (inside S) :=
  (phase_smooth d w).smooth.mono (inside_subset _)

theorem rate_pos (hz : z ∈ inside S) : 0 < rate d w z :=
  inv_pos.mpr (b_pos d (inside_subset S hz).1 z.2 w)

theorem phase_time (hz : z ∈ inside S) :
    fderiv ℝ (phase d w) z (time Space) = d.n z * rate d w z := by
  have hd := ((phase_inside d w).contDiffAt ((inside_open _).mem_nhds hz)).differentiableAt
    (by simp)
  have he := hd.hasFDerivAt.comp_hasDerivAt z.1
    ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
  have ht := d.equation _ (inside_subset S hz).1 z.2 w
  simp only [rate,b,Star.β,inv_inv]
  exact (uniqueDiffOn_Icc d.time.1 _ (inside_subset S hz).1).eq_deriv _
    he.hasDerivWithinAt ht

theorem phase_normal (hz : z ∈ inside S) :
    normalDerivative d.n (phase d w) z = rate d w z := by
  rw [NormalFoliation.normalDerivative_eq,phase_time d w hz,
    inv_mul_cancel_left₀ ((block d).positive _ hz).ne']

theorem leaf_gradient (hz : z ∈ inside S) :
    grad (leaf d) (phase d w) z = -rate d w z • direction d w z := by
  have hd := ((phase_inside d w).contDiffAt ((inside_open _).mem_nhds hz)).differentiableAt
    (by simp)
  have hs := (inside_subset S hz).1
  apply ((block d).spatial_invertible hz).injective
  ext v
  have h : ⟪momentum d.u z.1 z.2 w,v⟫ = fderiv ℝ (phase d w) z (space v) := by
    rw [momentum,column_apply]
    exact DFunLike.congr_fun (NormalFoliation.slice_derivative hd) v
  rw [(block d).grad_lower hz,← h,map_smul,smul_apply,smul_eq_mul,
    (block d).spatial_symm hz (direction d w z),leaf,Parabolic.Graph.form_inner,direction,N,
    Star.dual (positive d hs z.2),real_inner_comm v]
  have hb := b_pos d hs z.2 w
  change _ = -(b d z.1 z.2 w)⁻¹ * (-b d z.1 z.2 w * _)
  rw [← mul_assoc,neg_mul_neg,inv_mul_cancel₀ hb.ne',one_mul]

theorem spacetime_gradient (hz : z ∈ inside S) :
    scalarGradient (metric d) (phase d w) z =
      -rate d w z • (T d.n z + space (direction d w z)) := by
  rw [(block d).wave_gradient hz,phase_time d w hz,leaf_gradient d w hz]
  have hn := (block d).positive z hz
  apply Prod.ext
  · simp only [Prod.smul_fst,Prod.fst_add,T,space,time,smul_eq_mul,mul_one,add_zero]
    field_simp
  · simp [T,space,time]

theorem null (hz : z ∈ inside S) : gradientSquare (metric d) (phase d w) z = 0 := by
  rw [gradientSquare,spacetime_gradient d w hz,map_smul,smul_eq_mul,map_add,
    ← NormalFoliation.normalDerivative,phase_normal d w hz,← (block d).grad_lower hz,
    leaf_gradient d w hz,map_smul,smul_apply,smul_eq_mul]
  have hn : leaf d z (direction d w z) (direction d w z) = 1 :=
    normal_unit d (inside_subset S hz).1 z.2 w
  rw [hn,mul_one,add_neg_cancel,mul_zero]

theorem hessian_sum (hz : z ∈ inside S) :
    scalarHessian (metric d) (phase d w) z (T d.n z) (T d.n z) +
      scalarHessian (metric d) (phase d w) z (space (direction d w z)) (T d.n z) = 0 := by
  have he : gradientSquare (metric d) (phase d w) =ᶠ[𝓝 z] fun _ => 0 :=
    ((inside_open _).eventually_mem hz).mono fun _ hy => null d w hy
  have hh := (block d).ambient.gradientSquare_deriv (phase_inside d w) hz (T d.n z)
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,spacetime_gradient d w hz,
    map_smul,smul_eq_mul,map_add,(block d).ambient.scalarHessian_symm
      (phase_inside d w) hz (T d.n z) (space _)] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left (by norm_num))).resolve_left
    (neg_ne_zero.mpr (rate_pos d w hz).ne')

end Curvature.Exterior.WaveFormula
