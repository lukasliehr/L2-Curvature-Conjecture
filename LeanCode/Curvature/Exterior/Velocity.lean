import Curvature.Exterior.Velocity.Growth
import Curvature.Exterior.Velocity.Height

/-!
# Velocity and height in a comparison chart

Lemma 70.7 (`st:fd094-1:velocity`). The same constants control
the pushed normal, the time component of the placement and the
observer norm. Only K, M and the first two metric bounds occur.
-/

open Filter Metric Set
noncomputable section

namespace Curvature.Exterior

open Einstein (X SpatialVector point metric)
open Sobolev (axis)

namespace Velocity

def threshold (K M M₀ M₁ : ℝ) :=
  min (heightThreshold (growth K M M₁) K M M₀) ((1/400) / (M₀*K))

def constant (K M M₀ M₁ : ℝ) :=
  max (growth K M M₁) (max (heightConstant (growth K M M₁) K M M₀) (factor M))

variable {K M M₀ : ℝ}

theorem threshold_mem (hK : 1 ≤ K) (hM : 1 ≤ M) (h₀ : 0 < M₀) (M₁ : ℝ) :
    threshold K M M₀ M₁ ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min (heightThreshold_pos (growth_pos hK _ _) hK hM h₀) (by positivity),
    (min_le_left _ _).trans (heightThreshold_le_one ..)⟩

theorem constant_pos (hK : 1 ≤ K) (M M₀ M₁ : ℝ) : 0 < constant K M M₀ M₁ :=
  (growth_pos hK _ _).trans_le (le_max_left _ _)

end Velocity

namespace Comparison

open Velocity (growth factor threshold constant)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)

structure VelocityBounds (B : ℝ) : Prop where
  positive : 0 < B
  increment : ∀ t ∈ Icc 0 (width f j), ∀ y ∈ ball (0:SpatialVector) (1/2),
    ‖d.V (point t y) - axis 0‖ ≤ B * (η + f.amplitude j * t)
  forward : ∀ t ∈ Icc 0 (width f j), ∀ y ∈ ball (0:SpatialVector) (1/2),
    1/2 ≤ d.V (point t y) 0
  height : ∀ t ∈ Icc 0 (width f j), ∀ y ∈ ball (0:SpatialVector) (1/2),
    |d.F (point t y) 0 - t| ≤ B * (f.amplitude j + η^2) * t
  orientation : ∀ t ∈ Icc 0 (width f j), ∀ y ∈ ball (0:SpatialVector) (1/2),
    metric d.G (d.F (point t y)) (d.V (point t y)) (axis 0) ≤ -1/4
  length : ∀ z ∈ source f j, ∀ u : X,
    B⁻¹ * ‖u‖ ≤ d.observerLength z u ∧ d.observerLength z u ≤ B * ‖u‖

include d in
theorem velocity_small (hη : η ≤ threshold p.K M (C 0) (C 1)) :
    C 0 * f.amplitude j ≤ 1/400 := by
  have hk := zero_lt_one.trans_le p.size
  exact (mul_le_mul_of_nonneg_left (d.input.amplitude_le j) (d.costs 0).le).trans (by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ (mul_pos (d.costs 0) hk)).mp (hη.trans (min_le_right _ _)))

theorem velocity_bounds (hη : η ≤ threshold p.K M (C 0) (C 1)) :
    d.VelocityBounds (constant p.K M (C 0) (C 1)) := by
  have hs := d.velocity_small hη
  have hp := Velocity.constant_pos p.size M (C 0) (C 1)
  have hv := fun t (ht : t ∈ Icc 0 (width f j)) y (hy : y ∈ ball (0:SpatialVector) (1/2)) =>
    d.velocity_growth hs ht hy
  have hh := fun t (ht : t ∈ Icc 0 (width f j)) y (hy : y ∈ ball (0:SpatialVector) (1/2)) =>
    d.height_estimate (Velocity.growth_pos p.size M (C 1)) hv (hη.trans (min_le_left _ _)) ht hy
  refine ⟨hp,?_,fun t ht y hy => (hh t ht y hy).1,?_,fun t ht y hy => (hh t ht y hy).2.2,?_⟩
  · intro t ht y hy
    exact (hv t ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg d.input.small.1 (mul_nonneg (d.input.amplitude_nonneg _) ht.1)))
  · intro t ht y hy
    exact (hh t ht y hy).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (add_nonneg (d.input.amplitude_nonneg j) (sq_nonneg _))) ht.1)
  · intro z hz u
    have hc : factor M ≤ constant p.K M (C 0) (C 1) :=
      (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨h₁,h₂⟩ := d.observer_comparison hz ((d.metric_bound (d.map.maps hz)).trans
      (hs.trans (by norm_num))) u
    exact ⟨(inv_mul_le_iff₀ hp).mpr
      (h₁.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))),
      h₂.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

end Comparison
end Curvature.Exterior
