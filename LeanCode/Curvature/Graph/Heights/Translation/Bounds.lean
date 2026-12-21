import Curvature.Graph.Heights.Translation.Geometry

/-!
# Uniform estimates for the moving coordinates

The admissible parameter condition is exactly the half-size bound
on the perturbation of the identity. Both derivative suprema are
finite because the scalar cutoff is compactly supported.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

def Dη := ⨆ x, ‖fderiv ℝ P.η x‖
def Hη := ⨆ x, ‖fderiv ℝ (fderiv ℝ P.η) x‖

private theorem sup_norm_le {V : Type*} [NormedAddCommGroup V] {f : X → V}
    (hc : Continuous f) (hk : HasCompactSupport f) (x : X) :
    ‖f x‖ ≤ ⨆ z, ‖f z‖ :=
  le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport hk.norm) x

theorem Dη_le (x : X) : ‖fderiv ℝ P.η x‖ ≤ P.Dη :=
  sup_norm_le P.derivative_smooth.continuous (P.compact_η.fderiv ℝ) x

theorem Hη_le (x : X) : ‖fderiv ℝ (fderiv ℝ P.η) x‖ ≤ P.Hη :=
  sup_norm_le (P.derivative_smooth.continuous_fderiv (by simp))
    ((P.compact_η.fderiv ℝ).fderiv ℝ) x

theorem Dη_nonneg : 0 ≤ P.Dη := Real.iSup_nonneg fun _ => norm_nonneg _
theorem Hη_nonneg : 0 ≤ P.Hη := Real.iSup_nonneg fun x => norm_nonneg (fderiv ℝ (fderiv ℝ P.η) x)

def small (h : X) := ‖h‖ * P.Dη ≤ 1/2

theorem small_zero : P.small 0 := by norm_num [small]

theorem scale_tendsto (B : ℝ) : Tendsto (fun h : X => ‖h‖ * B) (𝓝 0) (𝓝 0) := by
  simpa only [Pi.mul_apply,norm_zero,zero_mul] using!
    (continuous_norm.mul (continuous_const (y := B)) : Continuous (fun h : X => ‖h‖ * B)).tendsto 0

theorem small_nhds : ∀ᶠ h in 𝓝 (0:X), P.small h :=
  ((scale_tendsto P.Dη).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono
    fun _ hh => hh.le

theorem offset_bound (h x : X) : ‖fderiv ℝ (P.offset h) x‖ ≤ ‖h‖ * P.Dη := by
  rw [P.offset_deriv]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) P.Dη_nonneg)
  intro v
  rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_comm _ ‖h‖,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((fderiv ℝ P.η x).le_of_opNorm_le (P.Dη_le x) v) (norm_nonneg _)

theorem move_bound (h x : X) : ‖P.move h x - x‖ ≤ ‖h‖ := by
  rw [move,add_sub_cancel_left,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (P.abs_η x)

theorem linear_bound (h x : X) :
    ‖P.linear h x - ContinuousLinearMap.id ℝ X‖ ≤ ‖h‖ * P.Dη := by
  rw [P.linear_eq,add_sub_cancel_left,← P.offset_deriv]
  exact P.offset_bound h x

theorem linear_norm (hh : P.small h) (x : X) : ‖P.linear h x‖ ≤ 3/2 := by
  rw [P.linear_eq]
  refine (norm_add_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_id,← P.offset_deriv]
  linarith [(P.offset_bound h x).trans hh]

theorem second_bound (h x : X) : ‖P.secondMap h x‖ ≤ ‖h‖ * P.Hη := by
  have hp := mul_nonneg (norm_nonneg h) P.Hη_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ hp
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp (norm_nonneg v))
  intro w
  rw [P.second_formula,norm_smul,mul_comm _ ‖h‖,mul_assoc ‖h‖,mul_assoc ‖h‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((fderiv ℝ (fderiv ℝ P.η) x) v).le_of_opNorm_le
    ((fderiv ℝ (fderiv ℝ P.η) x).le_of_opNorm_le (P.Hη_le x) v) w

theorem move_uniform : TendstoUniformly P.move id (𝓝 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds (0:X) hε] with h hh x
  rw [dist_comm,dist_eq_norm]
  exact (P.move_bound h x).trans_lt (mem_ball_zero_iff.mp hh)

theorem linear_uniform :
    TendstoUniformly P.linear (fun _ => ContinuousLinearMap.id ℝ X) (𝓝 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(scale_tendsto P.Dη).eventually (gt_mem_nhds hε)] with h hh x
  rw [dist_comm,dist_eq_norm]
  exact (P.linear_bound h x).trans_lt hh

private theorem uniform_zero {V : Type*} [NormedAddCommGroup V] {f : X → X → V} {B : ℝ}
    (hb : ∀ h x, ‖f h x‖ ≤ ‖h‖ * B) : TendstoUniformly f 0 (𝓝 0) := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(scale_tendsto B).eventually (gt_mem_nhds hε)] with h hh x
  rw [Pi.zero_apply,dist_zero_left]
  exact (hb h x).trans_lt hh

theorem second_uniform : TendstoUniformly P.secondMap 0 (𝓝 0) :=
  uniform_zero (V := X →L[ℝ] X →L[ℝ] X) (f := P.secondMap) (B := P.Hη) P.second_bound

end Curvature.Graph.Heights.Ball
