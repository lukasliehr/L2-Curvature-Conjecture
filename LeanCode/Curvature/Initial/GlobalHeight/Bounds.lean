import Curvature.Initial.GlobalHeight.Smooth
import Curvature.Initial.EntireGraph.Induced

/-!
# Sharp height control and a numerical pullback comparison

For `st:fd057-1:global-height`, differentiate the full level identity.
The vertical error in the graph differential bounds the difference
of the two Euclidean lengths. Absorbing it simultaneously gives the
horizontal, time and metric estimates. The reference quadratic form
is the square sum of the time and spatial entries.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Initial.GlobalHeight
open Parabolic.Graph (Field Label Ambient Plane point pointMap point_norm_sq)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient)

theorem point_distance (y : Plane) (s t : ℝ) :
    ‖point y s - point y t‖ = |s-t| := by
  change ‖pointMap (y,s) - pointMap (y,t)‖ = _
  rw [← map_sub]
  change ‖point (y-y) (s-t)‖ = _
  rw [sub_self,norm_vertical]

namespace Data
variable {Q : Mat 3} {U : Ambient → ℝ} {δ : ℝ} (h : Data Q U δ)
include h

theorem derivative (w d : Label) :
    fderiv ℝ (Y Q U) w d =
      euclideanOperator Q (point d.2 (fderiv ℝ (height Q U) w d)) := by
  have hd := (h.smooth_height.differentiable (by simp) w).hasFDerivAt
  have he := (euclideanOperator Q).hasFDerivAt.comp w
    (pointMap.hasFDerivAt.comp w (hasFDerivAt_snd.prodMk hd))
  exact DFunLike.congr_fun he.fderiv d

theorem differentiated_level (w d : Label) :
    fderiv ℝ U (Y Q U w) (fderiv ℝ (Y Q U) w d) = d.1 := by
  have he := ((h.smooth.differentiable (by simp) (Y Q U w)).hasFDerivAt.comp w
    ((h.smooth_Y.differentiable (by simp) w).hasFDerivAt)).fderiv
  rw [show U ∘ Y Q U = Prod.fst from funext h.level,fderiv_fst] at he
  exact DFunLike.congr_fun he.symm d

theorem vertical_error (w d : Label) :
    |fderiv ℝ (height Q U) w d - d.1| ≤ δ * ‖fderiv ℝ (Y Q U) w d‖ := by
  have he := h.differentiated_level w d
  rw [h.derivative] at he
  have hh := h.error (Y Q U w) d.2 (fderiv ℝ (height Q U) w d)
  rw [he,abs_sub_comm] at hh
  rw [h.derivative,Local.norm_map h.orthogonal]
  exact hh

theorem length_comparison (w d : Label) :
    4/5 * ‖point d.2 d.1‖ ≤ ‖fderiv ℝ (Y Q U) w d‖ ∧
    ‖fderiv ℝ (Y Q U) w d‖ ≤ 4/3 * ‖point d.2 d.1‖ := by
  have he := (h.vertical_error w d).trans (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))
  have hd : |‖fderiv ℝ (Y Q U) w d‖ - ‖point d.2 d.1‖| ≤
      |fderiv ℝ (height Q U) w d - d.1| := by
    rw [h.derivative,Local.norm_map h.orthogonal,← point_distance d.2 (fderiv ℝ (height Q U) w d) d.1]
    exact abs_norm_sub_norm_le _ _
  constructor <;> linarith [(abs_le.mp (hd.trans he)).1,(abs_le.mp (hd.trans he)).2]

theorem height_error (w d : Label) :
    |fderiv ℝ (height Q U) w d - d.1| ≤ 4/3 * δ * ‖point d.2 d.1‖ := by
  exact (h.vertical_error w d).trans
    ((mul_le_mul_of_nonneg_left (h.length_comparison w d).2 h.nonneg).trans_eq (by ring))

theorem time_error (s : ℝ) (y : Plane) :
    |deriv (fun t => height Q U (t,y)) s - 1| ≤ 4/3 * δ := by
  have he := ((h.smooth_height.differentiable (by simp) (s,y)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).deriv
  have hh := h.height_error (s,y) (1,0)
  rw [show deriv (fun t => height Q U (t,y)) s = fderiv ℝ (height Q U) (s,y) (1,0) from he]
  simpa only [norm_vertical,abs_one,mul_one] using hh

theorem spatial_error (s : ℝ) (y : Plane) :
    ‖fderiv ℝ (fun z => height Q U (s,z)) y‖ ≤ 4/3 * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) h.nonneg) fun v => ?_
  have he := ((h.smooth_height.differentiable (by simp) (s,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)).fderiv
  have hh : fderiv ℝ (fun z => height Q U (s,z)) y v =
      fderiv ℝ (height Q U) (s,y) (0,v) := DFunLike.congr_fun he v
  rw [hh,Real.norm_eq_abs]
  simpa only [sub_zero,norm_horizontal] using h.height_error (s,y) (0,v)

theorem bounds (s : ℝ) (y : Plane) :
    ‖classicalGradient (fun z => height Q U (s,z)) y‖ +
      |deriv (fun t => height Q U (t,y)) s - 1| ≤ 8/3 * δ := by
  rw [EntireGraph.norm_gradient]
  linarith [h.spatial_error s y,h.time_error s y]

theorem pullback {g : Field} (hg : ∀ x, EntireGraph.Comparable (g x)) (w d : Label) :
    (1/4:ℝ) * (d.1^2 + ‖d.2‖^2) ≤
      form (g (Y Q U w)) (fderiv ℝ (Y Q U) w d) (fderiv ℝ (Y Q U) w d) ∧
    form (g (Y Q U w)) (fderiv ℝ (Y Q U) w d) (fderiv ℝ (Y Q U) w d) ≤
      4 * (d.1^2 + ‖d.2‖^2) := by
  obtain ⟨hl,hu⟩ := h.length_comparison w d
  have hl' := pow_le_pow_left₀ (by positivity) hl 2
  have hu' := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [mul_pow,point_norm_sq] at hl' hu'
  obtain ⟨hg₁,hg₂⟩ := hg (Y Q U w) (fderiv ℝ (Y Q U) w d)
  constructor <;> nlinarith [sq_nonneg d.1,sq_nonneg ‖d.2‖]

end Data
end Curvature.Initial.GlobalHeight
