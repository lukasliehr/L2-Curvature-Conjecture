import Curvature.Initial.SelectedCutoff.Regularity

/-!
# Multiplication by the Cartesian cutoff

For `st:initial-bounds:selected-phase:angular`, use the actual
supremum of the first derivative norm. The angular factors remain
unchanged since the cutoff is independent of direction. Only the
ordinary and mixed spatial derivative require the product rule.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedCutoff
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere)
open ForcedStrip (Phase S2 Direction JointRegular)
open Strip (Uniform)
open StripSelection (Frame phase ball_subset s2)
open CutoffData (R)
open SelectedAngular (jet ArcBounds Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
    {F : Phase} {w : Sphere} {x : Ambient}

local notation "A" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

def cost (a : CutoffData.Spatial) := ⨆ x, ‖fderiv ℝ a.φ x‖

section Multiplier
variable (a : CutoffData.Spatial) {M : ℝ} {u : Ambient → ℝ}

theorem bounded :
    BddAbove (Set.range (fun x => ‖fderiv ℝ a.φ x‖)) := by
  obtain ⟨C,h⟩ := (a.compact.fderiv ℝ).exists_bound_of_continuous
    (a.smooth.continuous_fderiv (by simp))
  exact ⟨C,by rintro _ ⟨x,rfl⟩; exact h x⟩

theorem derivative_le (x : Ambient) : ‖fderiv ℝ a.φ x‖ ≤ cost a :=
  le_ciSup (f := fun x => ‖fderiv ℝ a.φ x‖) (bounded a) x

theorem cost_nonneg : 0 ≤ cost a := (norm_nonneg _).trans (derivative_le a 0)

theorem product (hM : 0 ≤ M) (hu : DifferentiableAt ℝ u x)
    (hv : |u x| ≤ M) (hd : ‖fderiv ℝ u x‖ ≤ M) :
    ‖fderiv ℝ (fun y => a.φ y * u y) x‖ ≤ (1+cost a)*M := by
  change ‖fderiv ℝ (a.φ * u) x‖ ≤ _
  rw [fderiv_mul (a.smooth.differentiable (by simp) x) hu]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (a.range x).1,Real.norm_eq_abs,add_mul,
    mul_comm (cost a)]
  exact add_le_add (mul_le_mul (a.range x).2 hd (norm_nonneg _) zero_le_one)
    (mul_le_mul hv (derivative_le a x) (norm_nonneg _) hM)

theorem product_exterior (hx : 3/2 < ‖x‖) (u : Ambient → ℝ) :
    fderiv ℝ (fun y => a.φ y * u y) x = 0 := by
  have he : (fun y => a.φ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    rw [a.zero y (le_of_lt hy),zero_mul]
  rw [he.fderiv_eq,fderiv_const_apply]

end Multiplier

variable (U : Uniform e D CL CG g k) (B : Frame) (a : CutoffData.Spatial)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w x, x ∈ (phase U B).inside w → ArcBounds (R (phase U B)) w x M)
local notation "G" => phase U B

include hM h

private theorem scale (x : Ambient) (w : Sphere) (u : Ambient → ℝ)
    (hv : ArcBounds (R G) w x M → |u x| ≤ M)
    (hd : ArcBounds (R G) w x M → ‖fderiv ℝ u x‖ ≤ M)
    (hs : x ∈ (G).inside w → DifferentiableAt ℝ u x) :
    |a.φ x * u x| ≤ M ∧ ‖fderiv ℝ (fun y => a.φ y * u y) x‖ ≤ (1+cost a)*M := by
  by_cases hx : x ∈ (G).inside w
  · have H := h w x hx
    refine ⟨?_,product a hM (hs hx) (hv H) (hd H)⟩
    rw [abs_mul,abs_of_nonneg (a.range x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (a.range x).2).trans (hv H)
  have he : 3/2 < ‖x‖ := lt_of_lt_of_le (by norm_num : (3:ℝ)/2 < 7/4)
    (le_of_not_gt fun h' => hx (ball_subset U B w (mem_ball_zero_iff.mpr h')))
  rw [a.zero x he.le,zero_mul,abs_zero,product_exterior a he,norm_zero]
  exact ⟨hM,mul_nonneg (add_nonneg zero_le_one (cost_nonneg a)) hM⟩

theorem multiply (x : Ambient) (w : Sphere) :
    ArcBounds (Bounds.deviation (CutoffData.U a G)) w x ((1+cost a)*M) := by
  have hm := le_mul_of_one_le_left hM (le_add_of_nonneg_right (cost_nonneg a))
  have h₀ := scale U B a hM h x w (fun y => R G (y,w)) (fun H => H.value)
    (fun H => H.spatial) (fun hx => (smooth_R (s2 U B) hx).differentiableAt (by simp))
  have h₁ (d : Direction w) := scale U B a hM h x w (jet (R G) w d 1)
    (fun H => H.first d) (fun H => H.mixed d)
    (fun hx => (smooth_jet (s2 U B) d 1 hx).differentiableAt (by simp))
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [deviation]
    exact h₀.1.trans hm
  · intro d
    rw [jet_mul]
    exact (h₁ d).1.trans hm
  · intro d
    rw [jet_mul,abs_mul,abs_of_nonneg (a.range x).1]
    refine le_trans ?_ hm
    by_cases hx : x ∈ (G).inside w
    · exact (mul_le_of_le_one_left (abs_nonneg _) (a.range x).2).trans ((h w x hx).second d)
    have he : 3/2 ≤ ‖x‖ := le_trans (by norm_num : (3:ℝ)/2 ≤ 7/4)
      (le_of_not_gt fun h' => hx (ball_subset U B w (mem_ball_zero_iff.mpr h')))
    rw [a.zero x he,zero_mul]
    exact hM
  · simp only [Optical.Dx,deviation]
    exact h₀.2
  · intro d
    rw [jet_mul]
    exact (h₁ d).2

end Curvature.Initial.SelectedCutoff
