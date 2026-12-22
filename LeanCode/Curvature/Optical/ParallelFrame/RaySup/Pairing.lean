import Curvature.Optical.ParallelFrame.RaySup.Metric
import Curvature.Optical.ClosedData.Values

/-!
# Scalar controls from the metric differentiation identity

For `st:fm096-1:ray-sup` only the pairing of the section with
itself and continuity of derivative pairings enter. The time
direction uses the within derivative at both caps. No comparison
of the section metrics is needed for either quadratic estimate.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.RaySup

open Sharp (X time slab xt)

variable {s A : ℝ} {V : Base → Type*} [∀ z, NormedAddCommGroup (V z)]
    [∀ z, InnerProductSpace ℝ (V z)] {F : ∀ z, V z} {D : Derivative V}

def length (F : ∀ z, V z) (z : Base) := ‖F z‖

/-- Scalar consequences of smoothness and metricity for the given section. -/
structure Pairing (s : ℝ) (F : ∀ z, V z) (D : Derivative V) : Prop where
  smooth : ContDiffOn ℝ 1 (fun z => ‖F z‖^2) (strip s)
  regular : ∀ v w : Base, ContinuousOn (fun z => ⟪D z v,D z w⟫) (strip s)
  rule : ∀ z ∈ strip s, ∀ v : Base,
    fderivWithin ℝ (fun y => ‖F y‖^2) (strip s) z v = 2 * ⟪D z v,F z⟫

namespace Pairing

variable (d : Pairing s F D)
include d

theorem continuous : ContinuousOn (length F) (strip s) :=
  d.smooth.continuousOn.sqrt.congr fun _ _ => (Real.sqrt_sq (norm_nonneg _)).symm

theorem continuous_time : ContinuousOn (temporal D) (strip s) := by
  refine (d.regular (1,0) (1,0)).sqrt.congr fun z _ => ?_
  simp only [temporal,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem control_time (hs : 0 < s) : TimeControl s (length F) (temporal D) := by
  refine ⟨hs,fun _ _ => norm_nonneg _,fun _ _ => norm_nonneg _,
    d.continuous,d.continuous_time,d.smooth,?_⟩
  intro z hz
  have he := (ClosedData.time_derivative
    (f := fun z => ‖F z‖^2) (a := 0) (c := s) (z := z)
    (d.smooth.differentiableOn one_ne_zero _ hz)).derivWithin (uniqueDiffOn_Icc hs _ hz.1)
  change |derivWithin (fun t => ‖F (t,z.2)‖^2) (Icc 0 s) z.1| ≤ _
  rw [show ClosedData.cylinder 0 s X = strip s from rfl] at he
  rw [he,d.rule z hz,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
    (by norm_num)

theorem control (hs : 0 < s) (m : Metric s) (hA : 1 ≤ A)
    (h : ∀ z ∈ strip s, ∀ v, m.γ z v v ≤ A * ‖v‖^2) :
    Control s A (length F) (temporal D) (spatial m D) := by
  refine ⟨d.control_time hs,hA,m.spatial_continuous D d.regular,
    fun _ _ => Real.sqrt_nonneg _,?_⟩
  intro t ht x
  have hz : (t,x) ∈ strip s := ⟨ht,mem_univ _⟩
  have hp : 0 ≤ spatial m D (t,x) := Real.sqrt_nonneg _
  have he := (ClosedData.slice_fderiv
    (f := fun z => ‖F z‖^2) (a := 0) (c := s) (z := (t,x)) ht
    (d.smooth.differentiableOn one_ne_zero _ hz)).fderiv
  unfold length
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [show ClosedData.cylinder 0 s X = strip s from rfl] at he
  rw [he,ContinuousLinearMap.comp_apply,d.rule _ hz,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)).trans ?_
  change 2 * (‖D (t,x) (0,v)‖ * ‖F (t,x)‖) ≤ _
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (m.spatial_le hz D (h _ hz) v) (norm_nonneg _))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Pairing
end Curvature.Optical.RaySup
