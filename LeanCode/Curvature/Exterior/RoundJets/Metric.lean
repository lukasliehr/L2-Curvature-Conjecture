import Curvature.Exterior.RoundJets.Charts

/-!
# Round metric and chart differential

For `st:fd094-2:round-jets`, bound the inverse differential using
orthogonal projection. For the forward differential estimate the
missing component by projecting its coordinate axis into the tangent plane.
-/

open Filter Metric Set Manifold
open scoped ContDiff Manifold Real RealInnerProductSpace Topology
noncomputable section

namespace Curvature.Exterior.RoundJets

open Angular (Sphere Space ChartPlane planeAt identifyPlane tangentIncl)
open Initial Initial.Local
open RotationCharts (projection projection_bound projection_tangent)
open Coarea.Polar (roundMetric round_riemannian)
open Optical.JetProducts (jet)
open Sobolev (axis)

variable (c : Index) {z : ChartPlane}

theorem tangent_orthogonal (hz : z ∈ ball (0 : ChartPlane) 1) (v : ChartPlane) :
    ⟪position c z, fderiv ℝ (position c) z v⟫ = 0 := by
  have he : (fun y => ⟪position c y,position c y⟫) =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [real_inner_self_eq_norm_sq,← omega_val c hy,Rotation.unit,one_pow]
  have hd := ((Rotation.inverse_smooth c).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [Coercivity.inner_deriv hd hd,real_inner_comm (fderiv ℝ _ _ _),
    fderiv_const_apply,zero_apply] at h
  rw [real_inner_comm,position]
  linarith only [h]

theorem omitted_bound {x : Space} {p : Sphere} (hp : p ∈ Rotation.patch (1/2) c)
    (hx : ⟪p.val,x⟫ = 0) : (Rotation.sign c * x c.1)^2 ≤ 3/4 * ‖x‖^2 := by
  let v := axis c.1 - p.val c.1 • p.val
  have hv : ‖v‖^2 = 1 - (p.val c.1)^2 := by
    have hu : ⟪axis c.1,p.val⟫ = p.val c.1 := by simp [axis,EuclideanSpace.inner_single_left]
    unfold v
    rw [norm_sub_sq_real,Sobolev.norm_axis,real_inner_smul_right,
      hu,norm_smul,Rotation.unit,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have hv' : ‖v‖^2 ≤ 3/4 := by
    change 1/2 < Rotation.sign c * p.val c.1 at hp
    have h : (1/2:ℝ)^2 ≤ (Rotation.sign c * p.val c.1)^2 :=
      pow_le_pow_left₀ (by norm_num) hp.le 2
    rw [mul_pow,Rotation.sign_sq] at h
    linarith
  have he : ⟪v,x⟫ = x c.1 := by
    unfold v
    rw [inner_sub_left,real_inner_smul_left,hx,mul_zero,sub_zero]
    simp [axis,EuclideanSpace.inner_single_left]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  rw [sq_abs,he,mul_pow] at h
  rw [mul_pow,Rotation.sign_sq,one_mul]
  exact h.trans (mul_le_mul_of_nonneg_right hv' (sq_nonneg _))

/-- The order-one bound used in the terminal momentum estimate. -/
theorem derivative_le (hz : z ∈ U) : ‖fderiv ℝ (position c) z‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hp : omega c z ∈ Rotation.patch (1/2) c := (image c) ▸ mem_image_of_mem _ hz
  have hx := tangent_orthogonal c (inside hz) v
  rw [← omega_val c (inside hz)] at hx
  have h := omitted_bound c hp hx
  have he := Rotation.norm_sq c (fderiv ℝ (position c) z v)
  have hd : Rotation.project c (fderiv ℝ (position c) z v) = v :=
    projection_tangent c (inside hz) v
  rw [hd] at he
  apply le_of_sq_le_sq _ (by positivity)
  linarith

def metric := Atlas.coefficients (chart c) roundMetric

def Γ := Chart.christoffel (metric c)

theorem isMetric : Chart.IsMetricOn (metric c) (ball 0 1) :=
  round_riemannian.toSmoothMetric.chart_metric (chart_smooth c)

theorem metric_apply (hz : z ∈ ball (0 : ChartPlane) 1) (u v : ChartPlane) :
    metric c z u v = ⟪fderiv ℝ (position c) z u,fderiv ℝ (position c) z v⟫ := by
  have he : (fun x => ((chart c).symm x : Space)) =ᶠ[𝓝 z] position c :=
    (isOpen_ball.eventually_mem hz).mono fun _ hy => omega_val c hy
  rw [metric,Coarea.Polar.round_coefficients (chart_smooth c) hz,he.fderiv_eq]

theorem Γ_smooth : ContDiffOn ℝ ∞ (Γ c) (ball 0 1) := (isMetric c).smooth_christoffel

theorem Γ_jets (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : Index, ∀ z ∈ U, jet m (Γ i) z ≤ B :=
  uniform Γ_smooth m

/-- Coordinates of a tangent direction are obtained by deleting slot c.1. -/
theorem coordinates {p : Sphere} (hp : p ∈ (chart c).source) (u : planeAt p) :
    Atlas.differential (chart_smooth c) hp ((identifyPlane p).symm u) =
      projection c u.val := by
  have hd := RoundConnection.position_deriv (chart_smooth c) hp ((identifyPlane p).symm u)
  have hz : chart c p ∈ ball (0 : ChartPlane) 1 := (chart c).map_source hp
  have he : RoundConnection.position (chart c) =ᶠ[𝓝 (chart c p)] position c :=
    (isOpen_ball.eventually_mem hz).mono fun _ hy => omega_val c hy
  rw [he.fderiv_eq,← Angular.identifyPlane_coe,LinearEquiv.apply_symm_apply] at hd
  rw [← hd]
  exact (projection_tangent c hz _).symm

end Curvature.Exterior.RoundJets
