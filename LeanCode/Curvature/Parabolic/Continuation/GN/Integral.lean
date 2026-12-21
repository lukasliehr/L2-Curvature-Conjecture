import Curvature.Parabolic.Cutoffs
import Curvature.Parabolic.GraphSetting.Coordinates
import Curvature.Wave.CompactPartial

/-!
# Integrable divergence on the plane

For Lemma 21.2 (`sc:paracont:gn`), differentiate compactly supported
fields first. The sum of the differentiated fields is bounded by the
original divergence and an integrable multiple of the field. Thus no
integrability assumption on an individual partial is needed.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.GN
open Graph (Plane)
open Sobolev (axis)

private def cut (n : ℕ) := Cutoffs.spatial 0 (n+1) (n+2)

private theorem cut_smooth (n : ℕ) : ContDiff ℝ 1 (cut n) :=
  (Cutoffs.spatial_smooth ..).of_le (by simp)

private theorem cut_compact (n : ℕ) : HasCompactSupport (cut n) :=
  Cutoffs.spatial_compact _ (by positivity) (by linarith)

private theorem cut_bound (n : ℕ) (i : Fin 2) (x : Plane) :
    ‖fderiv ℝ (cut n) x (axis i)‖ ≤ Cutoffs.constant 1 := by
  have h := Cutoffs.ordered 0 (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 < n+2) [i] x
  simpa only [cut,List.map_cons,List.map_nil,Sobolev.directional,List.length_cons,
    List.length_nil,zero_add,show (n:ℝ)+2-(n+1) = 1 by ring,inv_one,one_pow,mul_one] using h

private theorem cut_near (x : Plane) :
    ∀ᶠ n : ℕ in atTop, cut n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)] with n hn
  have hu : x ∈ ball (0 : Plane) ((n:ℝ)+1) := by
    rw [mem_ball,dist_zero_right]
    linarith
  filter_upwards [isOpen_ball.mem_nhds hu] with y hy
  exact Cutoffs.spatial_one (by positivity) (by linarith)
    (mem_closedBall_iff_norm.mp (ball_subset_closedBall hy))

variable {Y : Fin 2 → Plane → ℝ}

private theorem compact_sum (hc : ∀ i, ContDiff ℝ 1 (Y i)) (hk : ∀ i, HasCompactSupport (Y i)) :
    (∫ x, ∑ i, fderiv ℝ (Y i) x (axis i)) = 0 := by
  have h (i : Fin 2) : Integrable (fun x => fderiv ℝ (Y i) x (axis i)) volume ∧
      (∫ x, fderiv ℝ (Y i) x (axis i)) = 0 :=
    Wave.integral_compact_partial i (hk i)
      (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun x => ((hc i).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt _)
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem integral_divergence (hc : ∀ i, ContDiff ℝ 1 (Y i)) (hi : ∀ i, Integrable (Y i) volume)
    (hd : Integrable (fun x => ∑ i, fderiv ℝ (Y i) x (axis i)) volume) :
    (∫ x, ∑ i, fderiv ℝ (Y i) x (axis i)) = 0 := by
  let D (x : Plane) := ∑ i, fderiv ℝ (Y i) x (axis i)
  let A (n : ℕ) (i : Fin 2) (x : Plane) := cut n x * Y i x
  let F (n : ℕ) (x : Plane) := ∑ i, fderiv ℝ (A n i) x (axis i)
  let G (x : Plane) := ‖D x‖ + ∑ i, ‖Y i x‖ * Cutoffs.constant 1
  have ha (n i) : ContDiff ℝ 1 (A n i) := (cut_smooth n).mul (hc i)
  have he (n : ℕ) : (∫ x, F n x) = 0 :=
    compact_sum (ha n) (fun _ => (cut_compact n).mul_right)
  have hg : Integrable G volume := hd.norm.add
    (integrable_finsetSum _ fun i _ => (hi i).norm.mul_const _)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume :=
    (continuous_finsetSum _ (fun i _ =>
      ((ha n i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable
  have hb (n : ℕ) (x : Plane) : ‖F n x‖ ≤ G x := by
    have hr : cut n x ∈ Icc (0:ℝ) 1 := Cutoffs.spatial_range ..
    have h : F n x = cut n x * D x + ∑ i, Y i x * fderiv ℝ (cut n) x (axis i) := by
      unfold F D A
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [fderiv_fun_mul ((cut_smooth n).differentiable one_ne_zero x)
          ((hc i).differentiable one_ne_zero x),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    rw [h]
    refine (norm_add_le ..).trans (add_le_add ?_ ((norm_sum_le ..).trans ?_))
    · rw [norm_mul,Real.norm_of_nonneg hr.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hr.2
    · exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (cut_bound n i x) (norm_nonneg _)
  have ht (x : Plane) : Tendsto (fun n => F n x) atTop (𝓝 (D x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_near x] with n hn
    refine Finset.sum_congr rfl fun i _ => ?_
    have heq : A n i =ᶠ[𝓝 x] Y i := hn.mono fun y hy => by simp [A,hy]
    rw [heq.fderiv_eq]
  have h := tendsto_integral_of_dominated_convergence G hm hg
    (fun n => .of_forall (hb n)) (.of_forall ht)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun n => (he n).symm))

end Curvature.Parabolic.Continuation.GN
