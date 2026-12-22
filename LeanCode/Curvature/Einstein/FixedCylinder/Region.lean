import Curvature.Einstein.CanonicalSlab

/-!
# A common open vacuum region around the closed cylinder

Step 2 of `st:a16-harmonic-overlap:model`. The time bound is fixed by
the uniform slab and propagation speed. The distance estimate only
requires a lower bound, including at the centre of the spatial ball.
-/

open Filter Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.FixedCylinder
open Iteration (Domain openSlab)
open CanonicalSlab (strictRegion)

def duration (T c : ℝ) : ℝ := min (T/2) (8*c)⁻¹

def region (T c : ℝ) : Set X :=
  {z | |z 0| < T ∧ ‖spacePart z‖ + c * |z 0| < 7/4}

variable {T c t : ℝ} {y : Domain}

theorem duration_mem (hT : 0 < T) (hc : 0 < c) : duration T c ∈ Ioo (0:ℝ) T :=
  ⟨lt_min (by positivity) (by positivity),(min_le_left _ _).trans_lt (half_lt_self hT)⟩

theorem opened (T c : ℝ) : IsOpen (region T c) := by
  have ht : Continuous (fun x : X => x 0) := (EuclideanSpace.proj 0 : X →L[ℝ] ℝ).continuous
  have hs : Continuous spacePart := (spacetime.symm.continuous.snd : Continuous
    (fun v => (spacetime.symm v).2))
  exact (isOpen_lt ht.abs continuous_const).inter
    (isOpen_lt (hs.norm.add (continuous_const.mul ht.abs)) continuous_const)

theorem cylinder (hT : 0 < T) (hc : 0 < c) (ht : |t| ≤ duration T c)
    (hy : y ∈ ball (0:Domain) (5/4)) : point t y ∈ region T c := by
  have hb : c * |t| ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_left (ht.trans (min_le_right _ _)) hc.le).trans_eq ?_
    field_simp
  rw [mem_ball_zero_iff] at hy
  simp only [region,mem_setOf_eq,point_time,spacePart_point]
  exact ⟨ht.trans_lt (duration_mem hT hc).2,by linarith⟩

theorem margin (y : Domain) :
    ENNReal.ofReal (7/4 - ‖y‖) ≤ infEDist y (ball (0:Domain) (7/4))ᶜ := by
  refine le_infEDist.mpr fun x hx => ?_
  rw [edist_dist,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  have he : 7/4 ≤ ‖x‖ := le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)
  linarith [(abs_le.mp (abs_norm_sub_norm_le y x)).1]

theorem strict (T : ℝ) (hc : 0 < c) :
    region T c ⊆ strictRegion T c (ball (0:Domain) (7/4)) := by
  intro z hz
  obtain ⟨ht,hy⟩ := hz
  have h : c * |z 0| < 7/4 - ‖spacePart z‖ := by linarith
  exact ⟨abs_lt.mp ht,((ENNReal.ofReal_lt_ofReal_iff
    ((mul_nonneg hc.le (abs_nonneg _)).trans_lt h)).mpr h).trans_le (margin _)⟩

theorem slab (T : ℝ) (hc : 0 < c) : region T c ⊆ openSlab T :=
  fun _ hz => (strict T hc hz).1

end Curvature.Einstein.FixedCylinder
