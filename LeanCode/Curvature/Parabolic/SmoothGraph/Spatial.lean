import Curvature.Parabolic.SmoothGraph.Spatial.Power
import Curvature.Parabolic.SmoothGraph.Spatial.Symbol

/-!
# Smooth spatial lifts of arbitrary translated paths

The spatial part of `sc:parabolic:smooth-graph`. Apply the
bounded inverse symbol to the entire continuous path. The
identity of the resulting classes is asserted separately at
each parameter and time, including both faces.
-/

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.SmoothGraph
open Sobolev (Domain Hs)
open Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Λ : Set E} {T : ℝ} {U : E × Domain 2 → C(Icc 0 T,H 4)}

theorem lift_order (ho : IsOpen Λ) (hU : ContDiffOn ℝ ∞ U (Λ ×ˢ ball 0 1))
    (h : ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t y, Hs.realRepresentative (U p t) y =
      Hs.realRepresentative (U (p.1,0) t) (y+p.2)) (j : ℕ) (hj : 4 ≤ (j:ℝ)) :
    ∃ V : E × Domain 2 → C(Icc 0 T,H (j:ℝ)), ContDiffOn ℝ ∞ V (Λ ×ˢ ball 0 1) ∧
      ∀ p ∈ Λ ×ˢ ball 0 1, ∀ t, realLower hj 2 ℝ (V p t) = U p t := by
  have hu := orbit_of_values hU h
  have he : (j:ℝ) ≤ order j := by unfold order; linarith
  let L : H 4 →L[ℝ] H (j:ℝ) := (realLower he 2 ℝ).comp (restore j)
  refine ⟨_,(L.compLeftContinuous ℝ (Icc 0 T)).contDiff.comp_contDiffOn
    (hu.orbit_W ho j).smooth,?_⟩
  intro p hp t
  change realLower hj 2 ℝ (realLower he 2 ℝ (restore j (W U j p t))) = _
  rw [realLower_trans]
  exact restore_eq j (hu.frequency_W ho j hp t)

end Curvature.Parabolic.SmoothGraph
