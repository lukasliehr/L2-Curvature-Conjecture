import Curvature.Registration.BoostImprovement.Cylinder
import Curvature.Registration.BallSup

/-!
# Uniform bound on the graph

For `st:fd034-2:boost-improvement`, apply the ball estimate to the
entire current spatial slice after integrating on a fixed cylinder.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology

noncomputable section

namespace Curvature.Registration.BoostImprovement

open Harmonic (X)
open Temporal (Model)

variable {a t : ℝ} {p : CapParameters}

private theorem factor (ha : p.b₀ ≤ a) (ht : t ∈ Ioc a 0) :
    BallSup.H p.R * ((0-t)*(2*(p.G^(3/8:ℝ)*size p)) + p.G^(7/8:ℝ)*size p)
      ≤ p.L * (p.κ+p.η) := by
  have hh := BallSup.H_pos p.R_pos
  have hp := p.G_pos
  have hx := size_nonneg p
  have hy : (0-t)*(2*(p.G^(3/8:ℝ)*size p)) ≤ p.G^(7/8:ℝ)*size p := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (show (0-t)*2 ≤ 1 by
      linarith [duration ha ht])).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le p.G_ge (by norm_num)) hx)
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hy _) hh.le).trans_eq ?_
  unfold CapParameters.L Threshold.L size CapParameters.G
  ring

theorem uniform {u : Model → ℝ} (ha : p.b₀ ≤ a) (hD : UniqueDiffOn ℝ (p.E a))
    (hu : ContDiffOn ℝ 1 u (p.E a)) (hz : ∀ z ∈ p.E a, z.1 = 0 → u z = 0)
    (he : ∀ s ∈ Ioc a 0, ∀ r ≤ p.r s, SliceEstimate p a u s r)
    {z : Model} (hm : z ∈ p.E a) : u z ≤ p.L * (p.κ+p.η) := by
  obtain ⟨t,x⟩ := z
  have ht : t ∈ Ioc a 0 := hm.1
  have hx : x ∈ ball (0:X) (p.r t) := mem_ball_zero_iff.mpr hm.2
  have hr := p.radius_bounds (t := t) ⟨ha.trans ht.1.le,ht.2⟩
  have hp := p.G_pos
  have hn := size_nonneg p
  have hv : ContinuousOn (vertical p a u) (p.E a) :=
    ((hu.continuousOn_fderivWithin hD le_rfl).clm_apply continuousOn_const).abs
  have vs (s) (hs : s ∈ Icc t 0) :=
    vertical_norm hD hu (show s ∈ Ioc a 0 from ⟨ht.1.trans_le hs.1,hs.2⟩)
      (nested p hs.1) hr.2 (he s ⟨ht.1.trans_le hs.1,hs.2⟩ _ (nested p hs.1))
  obtain ⟨h₀,h₀'⟩ := vertical_bound ht.2
    (by positivity : 0 ≤ 2*(p.G^(3/8:ℝ)*size p))
    (hu.continuousOn.mono (cylinder p ht)) (hv.mono (cylinder p ht))
    (fun y hy => hz (0,y) (cylinder p ht ⟨right_mem_Icc.mpr ht.2,hy⟩) rfl)
    (fun _ hy _ hs => ⟨_,column_derivative ht hu hy hs,le_rfl⟩) vs
  obtain ⟨hf,h₁,h₁'⟩ := horizontal_norm hu ht le_rfl hr.2 (he t ht _ le_rfl)
  exact (le_abs_self _).trans ((BallSup.bound p.R_pos hr hf h₀ h₁ hx).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h₀' h₁') (BallSup.H_pos p.R_pos).le).trans
      (factor ha ht)))

end Curvature.Registration.BoostImprovement
