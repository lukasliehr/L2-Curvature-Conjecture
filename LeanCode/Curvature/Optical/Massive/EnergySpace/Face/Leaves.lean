import Curvature.Optical.Massive.Setting

/-!
# Only slice bounds for component energy

In `st:fm110-2:energy-space` neither the lapse estimates nor the
face-energy bound is assumed. The plane on each cut is the one
induced by the given Hodge setting.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold Real
noncomputable section

namespace Curvature.Optical.Massive.EnergySpace

open Heat.Parameter (Time)

structure Leaves (C₀ h η s : ℝ) (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    extends Hodge.Setting s E M where
  slices : ∀ t, (atTime toSetting t).Bounds C₀ h η

namespace Leaves

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s C₀ h η : ℝ} (D : Leaves C₀ h η s E M)

include D in
theorem one : 1 ≤ C₀ := (D.slices ⟨0,D.initial⟩).one

def ofFace (F : Massive.Face C₀ h η s E M) : Leaves C₀ h η s E M := ⟨F.toSetting,F.slices⟩

def family (hc : h + η ≤ (2*C₀)⁻¹) : Family C₀ h η s where
  time := D.time
  slice t := ⟨⟨atTime D.toSetting t,D.slices t⟩,hc⟩
  g := D.γ
  e := D.e
  metric := D.γ_smooth
  smooth := D.parallel.smooth
  g_eq _ _ := rfl
  e_eq _ := rfl

end Leaves
end Curvature.Optical.Massive.EnergySpace
