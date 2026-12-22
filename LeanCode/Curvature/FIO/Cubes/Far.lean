import Curvature.FIO.Cubes.Frozen
import Curvature.FIO.Cubes.Support

/-!
# Uniform local lower bounds for the scalar cutoffs

Lemma 26.5 (`fio:cubes`). For a cube meeting the high frequency
region use a single affine approximation throughout its enclosing
ball. The error vanishes outside the original compact set. For all
other cubes the cutoff agrees with the unmodified phase.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Branch.Data

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (d : Data) (σ : Sign) (N : Scale)
open CubeAverage (cut cube dichotomy)

def cubeCost (L c : ℝ) :=
  √(volume.real d.K) * (|normalization| * (2*c * (√3 * L)^2 * √(L^3)))

variable {L c : ℝ} (hL : 0 ≤ L) (n : ℕ+) (hc : 0 ≤ c)
    (h₂ : ∀ (x : X) {ξ : X}, ξ ≠ 0 →
      ‖fderiv ℝ (fderiv ℝ (d.Φ σ n x)) ξ‖ ≤ c / ‖ξ‖)

include hL hc h₂ in
theorem cube_error (z : X) (hz : z ≠ 0)
    (hfar : ∀ ξ ∈ closedBall z (√3 * L), (n:ℝ) / 2 ≤ ‖ξ‖) (f : D) :
    ‖d.regularized σ n (cut L z f) - d.frozen σ n hz (cut L z f)‖ ≤
      (d.cubeCost L c / (n:ℝ)) * ‖(cut L z f).val‖ := by
  let v := cut L z f
  have hn := scale_pos n
  have h₀ (ξ) (hξ : ξ ∈ closedBall z (√3*L)) : ξ ≠ 0 :=
    norm_pos_iff.mp ((half_pos hn).trans_le (hfar ξ hξ))
  let C := (2*c / (n:ℝ)) * (√3 * L)^2
  have hc' : 0 ≤ C := by unfold C; positivity
  have he (x : X) : ‖d.M σ n v x - Cubes.phase (d.affine σ n z) v x‖ ≤
      |normalization| * (C * (√(L^3) * ‖v.val‖)) := by
    rw [M_phase]
    refine (Cubes.phase_diff (Φ := d.Φ σ n) (d.measurable_Φ σ n) (d.affine_measurable σ n hz)
      v x (c := C) ?_).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Cubes.cut_L1 hL z f) hc') (abs_nonneg _))
    filter_upwards [Cubes.cut_vanish L z f] with ξ hξ hv
    have hm : ξ ∈ cube L z := Classical.byContradiction fun h => hv (hξ h)
    refine d.affine_bound σ n hL (show 0 ≤ 2*c / (n:ℝ) by positivity) x z h₀ ?_ hm
    intro η hη
    refine (h₂ x (h₀ η hη)).trans ?_
    have hp := (half_pos hn).trans_le (hfar η hη)
    rw [div_le_div_iff₀ hp hn]
    nlinarith only [mul_le_mul_of_nonneg_left (hfar η hη) hc]
  refine (Cubes.compact_L2 d.compact _ (show 0 ≤ |normalization| * (C * (√(L^3) * ‖v.val‖))
    by positivity) ?_).trans_eq ?_
  · filter_upwards [Lp.coeFn_sub (d.regularized σ n v) (d.frozen σ n hz v),
      d.regularized_ae σ n v,d.frozen_ae σ n hz v] with x hx h₁ h₃
    rw [hx,Pi.sub_apply,h₁,h₃]
    refine ⟨fun h => sub_eq_zero.mpr ?_,he x⟩
    rw [d.M_exterior σ n v h,← Cubes.flat_eq]
    simp only [Cubes.phase,d.affine_outside σ n hz h,Cubes.flat]
  · unfold cubeCost C v
    ring

theorem cube_near (z : X) (hnear : cube L z ⊆ closedBall 0 (n:ℝ)) (f : D) :
    d.regularized σ n (cut L z f) = d.regularized σ ⊤ (cut L z f) := by
  let v := cut L z f
  apply Lp.ext
  refine (d.regularized_ae σ n v).trans (.trans ?_ (d.regularized_ae σ ⊤ v).symm)
  refine .of_forall fun x => ?_
  rw [M_apply,M_apply]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  filter_upwards [Cubes.cut_vanish L z f] with ξ hξ
  by_cases hm : ξ ∈ cube L z
  · rw [Φ_low d σ n x (mem_closedBall_zero_iff.mp (hnear hm))]
  · have hh : v.val ξ = 0 := hξ hm
    rw [hh,mul_zero,mul_zero]

include hL hc h₂ in
theorem cube_lower
    (hl : ∀ f : D, 3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2)
    (hY : ∀ {z : X}, z ≠ 0 → ∀ x,
      ‖fderiv ℝ (d.Y σ n z) x - ContinuousLinearMap.id ℝ X‖ ≤ 1/64)
    (hs : 4 * √3 * L ≤ (n:ℝ)) (he : 8 * d.cubeCost L c ≤ (n:ℝ))
    (f : D) (z : X) :
    1/2 * ‖(cut L z f).val‖^2 ≤ ‖d.regularized σ n (cut L z f)‖^2 := by
  rcases dichotomy hL z hs with hnear|hfar
  · rw [cube_near d σ n z hnear]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/2 ≤ 3/4) (sq_nonneg _)).trans (hl _)
  have hn := scale_pos n
  have hz : z ≠ 0 :=
    norm_pos_iff.mp ((half_pos hn).trans_le (hfar z (mem_closedBall_self (by positivity))))
  have hb : d.cubeCost L c / (n:ℝ) ≤ 1 / 8 := (div_le_iff₀ hn).mpr (by linarith)
  have ha := (d.cube_error σ hL n hc h₂ z hz hfar f).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hi := d.frozen_norm σ n hz (cut L z f) (hY hz)
  have ht := norm_sub_norm_le (d.frozen σ n hz (cut L z f)) (d.regularized σ n (cut L z f))
  rw [norm_sub_rev] at ht
  have h : (13/16:ℝ) * ‖(cut L z f).val‖ ≤ ‖d.regularized σ n (cut L z f)‖ := by
    linarith only [ha,hi,ht]
  exact le_trans (b := ((13/16:ℝ) * ‖(cut L z f).val‖)^2)
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
    (pow_le_pow_left₀ (by positivity) h 2)

end Curvature.FIO.Branch.Data
