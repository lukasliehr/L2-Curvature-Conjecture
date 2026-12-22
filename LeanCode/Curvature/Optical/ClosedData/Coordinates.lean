import Curvature.Optical.ClosedData.Basic

/-!
# Optical quantities in a closed product chart

For `st:x3-098:closed-optical-data`, ordinary derivatives within the
slab retain all directions, including the time direction at each cap.
The spatial chart is required to meet the point only locally.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ClosedData

open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {a c : ℝ} (d : ClosedData a c E M) (χ : OpenPartialHomeomorph M E)

def dUIn (z : ℝ × E) := fderivWithin ℝ (scalar χ d.U) (cylinder a c E) z

def TUIn (z : ℝ × E) := (d.ambient.lapseIn χ z)⁻¹ * d.dUIn χ z (1,0)

def bIn (z : ℝ × E) := -(d.TUIn χ z)⁻¹

def gradientIn (z : ℝ × E) : E :=
  (d.ambient.spatialIn χ z).inverse ((d.dUIn χ z).comp (spaceL E))

def VIn (z : ℝ × E) : E := d.bIn χ z • d.gradientIn χ z

def TIn (z : ℝ × E) : ℝ × E := ((d.ambient.lapseIn χ z)⁻¹,0)

def LIn (z : ℝ × E) : ℝ × E := ((d.ambient.lapseIn χ z)⁻¹,d.VIn χ z)

def BIn (z : ℝ × E) : ℝ × E := ((d.ambient.lapseIn χ z)⁻¹,-d.VIn χ z)

end Curvature.Optical.ClosedData
