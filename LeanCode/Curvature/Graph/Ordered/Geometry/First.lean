import Curvature.Graph.Ordered.Geometry.Height
import Curvature.Graph.Ordered.Geometry.Induced

/-!
# First jets in the ordered graph rectangle

The bounds for `st:a15-graph:ordered` hold on every extended
working chart. The estimates for the supremum also hold with
a common strict margin for each fixed input.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered

open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open FirstJets (Ch Ch_pos slope)
open Labels (read working extended)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

variable [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (Z : Plan L Λ M) (D : JacobiData Y) {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {ρs s : ℝ} {u : D.core.XSpace δ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
open Rectangle (openSet pair)


theorem small_input (hz : pair s u ∈ openSet _ (T Z/4) (radius Z D hd ρs)) :
    |s| + heightCost Z D hd * ‖u‖ < T Z/2 ∧
      heightCost Z D hd * ‖u‖ < (2*Z.c.C^2)⁻¹ ∧
      heightCost Z D hd * ‖u‖ < (3*Ch Z.c.C Z.c.a)⁻¹ := by
  have hc := zero_lt_one.trans_le (heightCost_one Z D hd)
  have hc' := zero_lt_one.trans_le Z.c.C_ge
  have hp := Ch_pos Z.c.C_ge Z.c.a
  have ht : |s| < T Z/4 := hz.1
  have hu : ‖u‖ < radius Z D hd ρs := hz.2
  rw [radius,lt_min_iff,lt_min_iff,lt_min_iff] at hu
  obtain ⟨_,h₁,h₂,h₃⟩ := hu
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂ h₃
  refine ⟨by linarith,?_,?_⟩
  · rw [← one_div,lt_div_iff₀ (by positivity)]
    linarith
  · rw [← one_div,lt_div_iff₀ (by positivity)]
    linarith

section
variable {g k : BilinearField I Y} {hg : IsRiemannian I g} (d : D.Member hg k)

theorem time_bound (hz : pair s u ∈ openSet _ (T Z/4) (radius Z D hd ρs)) (y : Y) :
    |s+rep D hd d u y| < T Z/2 :=
  (abs_add_le ..).trans_lt ((add_le_add le_rfl (value_bound Z D hd d u y)).trans_lt
    (small_input Z D hd hz).1)

theorem in_strip (hz : pair s u ∈ openSet _ (T Z/4) (radius Z D hd ρs)) (y : Y) :
    s+rep D hd d u y ∈ Strip.times Z :=
  abs_le.mp ((time_bound Z D hd d hz y).le.trans ((half_le_self (T_pos Z).le).trans (T_le_strip Z)))

theorem in_collar (hz : pair s u ∈ openSet _ (T Z/4) (radius Z D hd ρs)) (y : Y) :
    s+rep D hd d u y ∈ Z.params.interval :=
  Strip.time_mem Z (in_strip Z D hd d hz y)

theorem first_jet (hc : Z.E.Controlled g Z.c.C)
    (hz : pair s u ∈ openSet _ (T Z/4) (radius Z D hd ρs)) (i : Strip.Index Z)
    {x : X} (hx : x ∈ extended Z.selection i) :
    let f := fun y => s + read Z.selection i (rep D hd d u) y
    f x ∈ Strip.times Z ∧ ‖fderiv ℝ f x‖ < (2*Z.c.C^2)⁻¹ ∧
      ‖fderiv ℝ f x‖ < (3*Ch Z.c.C Z.c.a)⁻¹ ∧
      ‖fderiv ℝ f x‖ < FirstJets.slope Z.c.C Z.c.a := by
  intro f
  have hh : ‖fderiv ℝ f x‖ ≤ heightCost Z D hd * ‖u‖ := by
    unfold f
    rw [fderiv_const_add]
    refine (SmoothMap.slope_bound Z.selection D hd d hc i u
      (Labels.extended_target Z.selection i hx)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans (Labels.one_le_constant Z.selection D hd Z.c.C))
        (by norm_num : (1:ℝ) ≤ 2)) (norm_nonneg _)
  have h := (small_input Z D hd hz).2
  exact ⟨in_strip Z D hd d hz _,hh.trans_lt h.1,hh.trans_lt h.2,
    (hh.trans_lt h.2).trans (slope_lt Z.c.C_ge _)⟩

end
end Curvature.Graph.Ordered
