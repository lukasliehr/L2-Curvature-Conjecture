import Curvature.Harmonic.PositiveRadius.Charts.Center
import Curvature.Harmonic.PositiveRadius.Charts.Dilation

/-!
# Rescaled charts at a point of a smooth Riemannian three-manifold

Step 1 of `sc:harmonic:positive-radius`. A fixed centred chart supplies
all the rescalings. At index n use the metric multiplied by the inverse
square of the same radius as in the coordinate dilation.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.PositiveRadius

open Extension.Ball.Density
open LimitNotation

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M}

/-- The target is exactly the radius-four ball for every member of the
sequence. Both norms in β are finite even before removing a prefix. -/
theorem charts (hg : IsRiemannian I g) (p : M) :
    ∃ (r : ℕ → ℝ) (χ : ℕ → OpenPartialHomeomorph M X),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, χ n ∈ maximalAtlas I ∞ M ∧ p ∈ (χ n).source ∧ χ n p = 0 ∧
        (χ n).target = ball 0 4) ∧
      (∀ n, Finish.beta (metricMatrix (χ n) (((r n)^2)⁻¹ • g)) < ⊤) ∧
      Tendsto (fun n => Finish.beta (metricMatrix (χ n) (((r n)^2)⁻¹ • g))) atTop (𝓝 0) := by
  obtain ⟨ξ, ha, hp, hc, h₀⟩ := centered_chart hg p
  have hξ : (0 : X) ∈ ξ.target := hc ▸ ξ.map_source hp
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ξ.open_target.mem_nhds hξ)
  let R := δ/4
  have hR : 0 < R := by unfold R; positivity
  have hh : Metric.closedBall (0 : X) (4*R) ⊆ ξ.target := by
    rwa [show 4*R = δ by unfold R; ring]
  let r := fun n : ℕ => R / (n+1)
  have hr (n) : 0 < r n := by unfold r; positivity
  have hrR (n) : r n ≤ R := div_le_self hR.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa only [r, ← mul_div_assoc, mul_one, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  let χ := fun n => fourChart ξ (hr n)
  have he (n) := fourChart_metric ha g (hr n) (fun _ hx => hh (dilation_mem (hr n) (hrR n) hx))
  have hf (x) (hx : x ∈ Metric.closedBall (0 : X) (4*R)) :=
    (smooth_metricMatrix hg ha).contDiffAt (ξ.open_target.mem_nhds (hh hx))
  have hk := isCompact_closedBall (0 : X) (4*R)
  have h₁ : ContinuousOn (D₁ (metricMatrix ξ g)) (Metric.closedBall 0 (4*R)) :=
    fun x hx => (continuousAt_D₁ (hf x hx)).continuousWithinAt
  have h₂ : ContinuousOn (D₂ (metricMatrix ξ g)) (Metric.closedBall 0 (4*R)) :=
    fun x hx => (continuousAt_D₂ (hf x hx)).continuousWithinAt
  obtain ⟨m₁, hm₁⟩ := hk.exists_bound_of_continuousOn h₁
  obtain ⟨m₂, hm₂⟩ := hk.exists_bound_of_continuousOn h₂
  have hb (n) := beta_bound (hr n) (hrR n) h₀ hf hm₁ hm₂ (he n).2
  refine ⟨r, χ, hr, ht, fun n => ?_, fun n => (hb n).trans_lt ENNReal.ofReal_lt_top, ?_⟩
  · have h := fourChart_domain hp hc (hr n)
    exact ⟨fourChart_atlas ha (hr n), h.1, h.2, (he n).1⟩
  · have hd := ((dilationBound_continuous m₁ m₂).tendsto 0).comp ht
    rw [dilationBound_zero] at hd
    have hu := (ENNReal.continuous_ofReal.tendsto 0).comp hd
    rw [ENNReal.ofReal_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) hb

end Curvature.Harmonic.PositiveRadius
