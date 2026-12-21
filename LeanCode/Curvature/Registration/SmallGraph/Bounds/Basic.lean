import Curvature.Registration.Graph.Differential

/-!
# Euclidean estimates near the zero-time block metric

In `st:fe001-1:graphs` use the given operator norm on continuous
bilinear forms and the Euclidean norms on the two coordinate arrays.
-/

open Filter Module Set
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.SmallGraph.Bounds

open Einstein (X spacePart spacetime)
open Sobolev (axis)

variable {G G₀ : Chart.Form X} {S W N : X} {A B : ℝ}

theorem norm_sq (w : X) : ‖w‖ ^ 2 = (w 0) ^ 2 + ‖spacePart w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rfl

theorem space_le (w : X) : ‖spacePart w‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by rw [norm_sq]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)

theorem spatial_norm (v : Harmonic.X) : ‖spacetime (0,v)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq]
  simp

theorem spatial_part_sub (v w : X) : spacePart (v-w) = spacePart v - spacePart w := rfl

theorem spatial_part_axis : spacePart (axis 0) = 0 := by
  ext i
  simp [spacePart,axis]

theorem remove_time (w : X) : w - w 0 • axis 0 = spacetime (0,spacePart w) := by
  ext i
  cases i using Fin.cases <;> simp [axis,spacePart]

theorem row_close (hG : ‖G‖ ≤ 8) (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hB : ‖G-G₀‖ ≤ B) (S w : X) :
    |G S w + w 0| ≤ (8 * ‖S-axis 0‖ + B) * ‖w‖ := by
  have he : G S w + w 0 = G (S - axis 0) w + (G-G₀) (axis 0) w := by
    rw [map_sub,sub_apply,sub_apply,sub_apply,h₀]
    ring
  have h₁ := (G (S-axis 0)).le_of_opNorm_le (G.le_of_opNorm_le hG _) w
  have h₂ := ((G-G₀) (axis 0)).le_of_opNorm_le ((G-G₀).le_of_opNorm_le hB _) w
  rw [Sobolev.norm_axis,mul_one] at h₂
  rw [he,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem denominator (hG : ‖G‖ ≤ 8) (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hnear : ‖G-G₀‖ ≤ 1/100) (hs : ‖S-axis 0‖ ≤ 1/100) :
    1/2 < -G S (axis 0) := by
  have h := row_close hG h₀ hnear S (axis 0)
  rw [Sobolev.norm_axis,mul_one,show (axis (0:Fin 4)) 0 = 1 by simp [axis],abs_le] at h
  linarith

theorem numerator (hG : ‖G‖ ≤ 8) (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hB : ‖G-G₀‖ ≤ B) (v : Harmonic.X) :
    |G S (spacetime (0,v))| ≤ (8 * ‖S-axis 0‖ + B) * ‖v‖ := by
  have h := row_close hG h₀ hB S (spacetime (0,v))
  rwa [spatial_norm,show spacetime (0,v) 0 = 0 from rfl,add_zero] at h

theorem slope (hG : ‖G‖ ≤ 8) (h₀ : ∀ w, G₀ (axis 0) w = -w 0)
    (hnear : ‖G-G₀‖ ≤ 1/100) (hs : ‖S-axis 0‖ ≤ 1/100)
    (hB : ‖G-G₀‖ ≤ B) (d : Harmonic.X →L[ℝ] ℝ)
    (hd : ∀ i : Fin 3, d (axis i) = G S (axis i.succ) / (-G S (axis 0))) :
    ‖d‖ ≤ 2 * (8 * ‖S-axis 0‖ + B) := by
  have hp := denominator hG h₀ hnear hs
  have hb := (norm_nonneg _).trans hB
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hpos : 0 < -G S (axis 0) := by linarith
  have he : d v * (-G S (axis 0)) = G S (spacetime (0,v)) := by
    let L := spacetime.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ Harmonic.X)
    change d v * (-G S (axis 0)) = G S (L v)
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    conv_rhs => rw [← Sobolev.sum_coord_axis v]
    rw [map_sum,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul L,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,hd,
      div_mul_cancel₀ _ hpos.ne',show L (axis i) = axis i.succ from Einstein.spacetime_space i]
  have hi := numerator (S := S) hG h₀ hB v
  rw [← he,abs_mul,abs_of_pos hpos] at hi
  rw [Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hp.le (abs_nonneg (d v))]

end Curvature.Registration.SmallGraph.Bounds
