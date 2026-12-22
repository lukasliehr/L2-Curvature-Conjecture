import Curvature.Initial.NarrowCap.Scale

/-!
# Uniform rectangular bounds for the rescaled phase

For `st:initial-coercivity:narrow-cap`, each of the zero, first
and mixed second angular derivatives costs at most one factor
Λh². The same three bounds apply after a radial derivative.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Rectangular (Point)

def phaseCost (B R : ℝ) := B * (4 * secondCost * R^2)

theorem phaseCost_pos {B R : ℝ} (hb : 2 ≤ B) (hr : 1 ≤ R) : 0 < phaseCost B R := by
  have hh := secondCost_pos
  have h₁ : 0 < B := by linarith
  have h₂ : 0 < R := by linarith
  unfold phaseCost
  positivity

variable {B R Λ h C : ℝ} (s : Scales B R Λ h) {ν : Sphere} (b : Frame ν)
    {p : Seed} (hp : Smooth p) {x : Space} (hc : 0 ≤ C) (ha : AffineBound p x C)

local notation "P" => residual b p x
local notation "K" => (4 * secondCost * R^2 * C)

include s hp hc ha

theorem scaled_value (u : Point) (hu : u ∈ domain B R) : |Λ * P (h • u.2)| ≤ K := by
  have hl := s.positive.2.2
  have hy : ‖h • u.2‖ ≤ h*R := by
    rw [norm_smul,Real.norm_of_nonneg s.width.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hu.2) s.width.le
  have hk := secondCost_pos
  rw [abs_mul,abs_of_pos hl]
  refine (mul_le_mul_of_nonneg_left (value_estimate b hp hc ha (s.small hu)) hl.le).trans ?_
  calc
    _ ≤ Λ * (4 * (secondCost*C) * (h*R)^2) := by gcongr
    _ = Λ*h*h * K := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) s.square

theorem scaled_first (i : Fin 2) (u : Point) (hu : u ∈ domain B R) :
    |Λ*h * velocity P (axis i) (h • u.2)| ≤ K := by
  have hl := s.positive.2.2
  have hh := s.width
  have hr := s.radius
  have hk := secondCost_pos
  rw [abs_mul,abs_of_pos (mul_pos hl hh)]
  refine (mul_le_mul_of_nonneg_left (first_estimate b hp hc ha (s.small hu) i)
    (mul_pos hl hh).le).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hh.le]
  have hy : ‖u.2‖ ≤ R^2 := (mem_closedBall_zero_iff.mp hu.2).trans (le_self_pow₀ hr (by decide))
  calc
    _ ≤ Λ*h * (4 * (secondCost*C) * (h * R^2)) := by gcongr; norm_num
    _ = Λ*h*h * K := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) s.square

theorem scaled_second (i j : Fin 2) (u : Point) (hu : u ∈ domain B R) :
    |Λ*h*h * velocity (velocity P (axis j)) (axis i) (h • u.2)| ≤ K := by
  have hl := s.positive.2.2
  have hh := s.width
  have hr := one_le_pow₀ s.radius (n := 2)
  have hk := secondCost_pos
  rw [abs_mul,abs_of_pos (by positivity : 0 < Λ*h*h)]
  refine (mul_le_of_le_one_left (abs_nonneg _) s.square).trans
    ((uniform_second.choose_spec.2 b hp hc ha _ (s.small hu) i j).trans ?_)
  rw [show 4 * secondCost * R^2 * C = 4 * R^2 * (secondCost*C) by ring]
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (by norm_num) hr)

theorem phase_good :
    Good (1/B) (B-1/B) R [2,1,0] (phaseCost B R * C) (phase Λ h P) := by
  have hk : 0 ≤ K := by have := secondCost_pos; positivity
  have h₀ := smooth_residual b hp x
  have h₁ (i : Fin 2) := Coercivity.velocity_smooth h₀ (axis i)
  have h₂ := Coercivity.velocity_smooth (h₁ 1) (axis 0)
  have hp₀ := control s h₀ hk (scaled_value s b hp hc ha)
  have hp₁ (i) := control s (h₁ i) hk (scaled_first s b hp hc ha i)
  have hp₂ := control s h₂ hk (scaled_second s b hp hc ha 0 1)
  have he : phaseCost B R * C = B*K := by unfold phaseCost; ring
  rw [he,Good.iff_bounds]
  exact ⟨⟨_,_,_,_,_,_,_,radial_partial _ _ _ _ _ _,angular_partial s Λ h₀ 0,angular_partial s Λ h₀ 1,
    radial_partial _ _ _ _ _ _,radial_partial _ _ _ _ _ _,angular_partial s (Λ*h) (h₁ 1) 0,radial_partial _ _ _ _ _ _,
    hp₀.1,hp₀.2,(hp₁ 0).1,(hp₁ 1).1,(hp₁ 0).2,(hp₁ 1).2,hp₂.1,hp₂.2⟩⟩

end Curvature.Initial.NarrowCap
