import Curvature.Harmonic.Exterior.Coordinates
import Curvature.Harmonic.Exterior.Orders
import Curvature.Introduction.End

/-!
# Harmonic exterior norms at integer orders

Lemma 134.6 (`st:fd205-1:harmonic-data`). The same exterior and chart
work for every smaller end and every admissible order. At orders zero
and one no hypothesis on an intrinsic size is needed.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.MaximalData

open Harmonic (X ExteriorChart)
open Weighted (MemWeighted MemSobolev exterior)
open Weighted.TensorChange (Comparable)
open Extension.Ball.Density (D₁)

variable (D : MaximalData)

/-- The compact core is `c.y.sourceᶜ` and the target of the smooth
harmonic chart is exactly the exterior of radius `s₀`. -/
theorem harmonic_data (h : D.AsymptoticallyFlat) :
    ∃ (s₀ : ℝ) (c : ExteriorChart D.metric s₀ (25/8)), 1 < s₀ ∧ IsCompact c.y.sourceᶜ ∧
      (∀ x ∈ exterior s₀, Comparable (c.G x) (8/25) (8/3)) ∧
      MemWeighted (exterior s₀) 2 (-1/2) (c.G-1) ∧
      MemWeighted (exterior s₀) 1 (-3/2) (c.J D.k) ∧
      ∀ s > s₀, ∀ q : ℕ, (2 ≤ q → D.P (q-1) < ⊤) →
        MemSobolev (exterior s) q (D₁ c.G) ∧ MemSobolev (exterior s) q (c.J D.k) := by
  obtain ⟨a,hm,hn⟩ := h
  obtain ⟨_,s₀,_,c,_,hr,_,hc,_,_,_,_,he,hg,hk⟩ :=
    Harmonic.ExteriorCoordinates.coordinates a D.metric D.complete D.regular hm hn
  refine ⟨s₀,c,hr,hc,he,hg,hk,fun s hs q hq => ?_⟩
  have hw (r : ℝ) (hr : s₀ < r) : ExteriorChart.Orders.WeightedAt D c r :=
    ⟨hg.restrict (Weighted.exterior_anti hr.le),hk.restrict (Weighted.exterior_anti hr.le)⟩
  obtain ⟨h₁,h₂,_⟩ := ExteriorChart.coordinates D c hw hs q hq
  exact ⟨h₁,h₂⟩

end Curvature.MaximalData
