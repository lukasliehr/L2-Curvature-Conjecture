import Curvature.Sequence.ControlledCover.Basic
import Curvature.Calculus.MetricDensity

/-!
# Charts for a controlled cover

Part 19, `st:fd189-1:cover-chart`. Use the extended length distance
for the physical balls. The inverse images of Euclidean balls are
restricted to the actual chart source, and the coordinate metric is
the original metric before rescaling by the physical radius.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix
noncomputable section

namespace Curvature.Sequence

open Harmonic (X metricMatrix)
open Atlas (coefficients)

local notation "I" => 𝓘(ℝ,X)

namespace CoverChart

def δ : ℝ := 1 / 20
def lower : ℝ := (1 - δ) ^ (3 / 2 : ℝ)
def upper : ℝ := (1 + δ) ^ (3 / 2 : ℝ)
def scale : ℝ := √(1 + δ)
def ω₃ : ℝ := 4 * π / 3

theorem delta_lt : δ < 1 := by norm_num [δ]
theorem delta_pos : 0 < δ := by norm_num [δ]
theorem lower_pos : 0 < lower := Real.rpow_pos_of_pos (sub_pos.mpr delta_lt) _
theorem upper_pos : 0 < upper := Real.rpow_pos_of_pos (by have := delta_pos; positivity) _
theorem scale_pos : 0 < scale := Real.sqrt_pos.mpr (by have := delta_pos; positivity)
theorem omega_pos : 0 < ω₃ := by unfold ω₃; positivity

end CoverChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M}

structure CoverChart (hg : IsRiemannian I g) (p : M) (r : ℝ) where
  complete : hg.LengthComplete
  radius : r ∈ Ioc (0 : ℝ) 1
  y : OpenPartialHomeomorph M X
  chart : y ∈ maximalAtlas I ∞ M
  center : p ∈ y.source
  origin : y p = 0
  target : closedBall (0 : X) 24 ⊆ y.target
  comparison : ∀ x ∈ ball (0 : X) 24, ∀ v : X,
    (1-CoverChart.δ) * ‖v‖ ^ 2 ≤ (r^2)⁻¹ * (v.ofLp ⬝ᵥ metricMatrix y g x *ᵥ v.ofLp) ∧
    (r^2)⁻¹ * (v.ofLp ⬝ᵥ metricMatrix y g x *ᵥ v.ofLp) ≤ (1+CoverChart.δ) * ‖v‖ ^ 2
  inclusions : ∀ a ∈ Ioc (0 : ℝ) 12,
    hg.spatialBall p (a*r/2) ⊆ y.source ∩ y ⁻¹' ball 0 a ∧
    y.source ∩ y ⁻¹' ball 0 a ⊆ hg.spatialBall p (2*a*r)

namespace CoverChart

variable {hg : IsRiemannian I g} {p : M} {r : ℝ} (c : CoverChart hg p r)

def patch (a : ℝ) : Set M := c.y.source ∩ c.y ⁻¹' ball 0 a

theorem isOpen_patch (a : ℝ) : IsOpen (c.patch a) :=
  c.y.isOpen_inter_preimage isOpen_ball

theorem image_patch {a : ℝ} (ha : a ≤ 24) : c.y '' c.patch a = ball 0 a := by
  have hs : ball (0:X) a ⊆ c.y.target :=
    (ball_subset_ball ha).trans (ball_subset_closedBall.trans c.target)
  refine subset_antisymm (image_subset_iff.mpr (fun _ hx => hx.2)) ?_
  intro x hx
  exact ⟨c.y.symm x,⟨c.y.map_target (hs hx),by rw [mem_preimage,c.y.right_inv (hs hx)]; exact hx⟩,
    c.y.right_inv (hs hx)⟩

theorem at_two : hg.spatialBall p r ⊆ c.patch 2 ∧ c.patch 2 ⊆ hg.spatialBall p (4*r) := by
  have h := c.inclusions 2 (by norm_num)
  rw [show (2:ℝ)*r/2 = r by ring,show (2:ℝ)*2*r = 4*r by ring] at h
  exact h

theorem metric {x : X} (hx : x ∈ ball 0 24) (v : X) :
    (r * √(1-δ)) ^ 2 * ‖v‖ ^ 2 ≤ coefficients c.y g x v v ∧
      coefficients c.y g x v v ≤ (r * scale) ^ 2 * ‖v‖ ^ 2 := by
  have hr := c.radius.1
  have h := c.comparison x hx v
  rw [Harmonic.metric_quadratic,le_inv_mul_iff₀ (sq_pos_of_pos hr),
    inv_mul_le_iff₀ (sq_pos_of_pos hr)] at h
  rw [scale,mul_pow,Real.sq_sqrt (sub_nonneg.mpr delta_lt.le),mul_pow,
    Real.sq_sqrt (add_nonneg zero_le_one delta_pos.le),mul_assoc,mul_assoc]
  exact h

end CoverChart
end Curvature.Sequence
