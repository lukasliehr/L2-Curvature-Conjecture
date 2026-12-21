import Curvature.WaveAtlas.Restricted
import Curvature.Geometry.BallVolume

/-!
# A common spatial comparison chart

First step of `st:fd203-3:local`. The two labels are compared on
a ball around the first coordinate, even when the original point
is arbitrarily close to the edge of the smaller label overlap.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.WaveAtlas.Exit

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R : ℝ} {N : ℕ}

structure Data (L : Layout Y r R N) (i j : L.Patches) (x : Y) (Λ : ℝ) where
  e : OpenPartialHomeomorph X X
  source : e.source = ball (0:X) (2*(r/(16*Λ)))
  smooth : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  transition : ∀ y ∈ e.source, e y = L.θ j ((L.θ i).symm (y+L.θ i x))
  labels : ∀ y ∈ e.source, (L.θ i).symm (y+L.θ i x) ∈ (L.θ j).source
  left_target : ∀ y ∈ e.source, y+L.θ i x ∈ (L.θ i).target
  right_target : ∀ y ∈ e.source, e y ∈ (L.θ j).target
  small : ∀ y ∈ e.source, ‖e y - L.θ j x‖ < r/4
  left : ∀ y ∈ e.source, ∀ z, ‖z-(y+L.θ i x)‖ < r/8 → z ∈ Domains.Ω r R i
  right : ∀ y ∈ e.source, ∀ z, ‖z-e y‖ < r/8 → z ∈ Domains.Ω r R j

theorem small_radius {Λ : ℝ} (hr : 0 < r) (hΛ : 1 ≤ Λ) : 2*(r/(16*Λ)) ≤ r/8 := by
  have hp := zero_lt_one.trans_le hΛ
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem inside {L : Layout Y r R N} {i : L.Patches} {x : Y} (hi : x ∈ L.U i)
    {z : X} (hz : ‖z-L.θ i x‖ ≤ r/4) : z ∈ (L.θ i).target := by
  have hh := Domains.margin_large L.r_mem.1 R i (subset_closure hi.2)
    (show ‖z - L.θ i x‖ < 3*r/8 by linarith [L.r_mem.1])
  exact (L.θ_target i).symm.le (Domains.O_sub L.r_mem.1 R i
    (Domains.Ω_sub L.r_mem.1 R i hh))

theorem margin {L : Layout Y r R N} {i : L.Patches} {x : Y} (hi : x ∈ L.U i)
    {y : X} (hy : ‖y-L.θ i x‖ < r/4) (z : X) (hz : ‖z-y‖ < r/8) :
    z ∈ Domains.Ω r R i := by
  refine Domains.margin_large L.r_mem.1 R i (subset_closure hi.2) ?_
  linarith [norm_sub_le_norm_sub_add_norm_sub z y (L.θ i x)]

end Curvature.WaveAtlas.Exit
