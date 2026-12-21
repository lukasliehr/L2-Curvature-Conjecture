import Curvature.Registration.ReferenceSlab.Smooth
import Curvature.Registration.ReferenceSlab.Bounds
import Curvature.Registration.ReferenceSlab.Norms
import Curvature.Registration.ReferenceSlab.Labels

/-!
# Size conditions on a reference development

In `st:global-maximal:reference` the pointwise lapse estimates,
the separate second form suprema and the joint curvature and flux
estimate involve the very same phases as the subsequent sources.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration

variable {terminal : Bool} {n : ℕ} (R : UnitSlab terminal)

structure UnitSlab.ReferenceBounds (ph : Fin n → UnitPhase R) (C η : ℝ) : Prop where
  constant : 1 ≤ C
  size : η ∈ Ioc (0:ℝ) 1
  branches : n = 1 ∨ n = 2
  curvature : (⨆ s, R.curvatureSize s) + (⨆ i, (ph i).flux) ≤ ENNReal.ofReal (C * η)
  second : (⨆ s, R.kH1 s) + (⨆ s, R.dkSize s) ≤ ENNReal.ofReal (C * η)
  lapse : R.lapseError + R.lapseGradient ≤ ENNReal.ofReal (C * η)
  phase : ∀ i, (ph i).Bounds C η
  remainder : R.remainder ≤ ENNReal.ofReal (C * η^2)

theorem UnitSlab.ReferenceBounds.optical_bounds {R : UnitSlab terminal} {ph : Fin n → UnitPhase R}
    {C η : ℝ} (h : R.ReferenceBounds ph C η) (i : Fin n) (θ : Angular.Sphere) (p : R.M) :
    (ph i).b θ p ∈ Icc (Real.sqrt C)⁻¹ (Real.sqrt C) ∧
    ((ph i).b θ p)⁻¹ ∈ Icc (Real.sqrt C)⁻¹ (Real.sqrt C) := by
  obtain ⟨hb,hi⟩ := (ph i).b_bounds θ (h.phase i) h.constant p
  have hc := Real.sqrt_pos.mpr (zero_lt_one.trans_le h.constant)
  have hp := (ph i).positive θ p
  exact ⟨⟨(inv_le_comm₀ hc hp).mpr hi,hb⟩,⟨(inv_le_inv₀ hc hp).mpr hb,hi⟩⟩

end Curvature.Registration
