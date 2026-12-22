import Curvature.AngularCutoff.Arcs.Divergence
import Curvature.AngularCutoff.Arcs.Segment
import Curvature.AngularCutoff.Chord

/-!
# Sphere arcs, areas and integration by parts

Lemma `st:fm115-1:spherical-arcs`. One great circle carries the unit-speed
segment between the two points and the normalized chord. The area of a closed
cap comes from chord coordinates. The round connection is the Levi-Civita
connection of the induced metric, and its area is the measure `σ`.
-/

open Filter Metric Set Manifold MeasureTheory
open scoped ENNReal ContDiff Manifold Real RealInnerProductSpace Topology ComplexConjugate
noncomputable section

namespace Curvature.AngularCutoff.Arcs
open Angular (Sphere Space σ planeAt roundAngle)
open Coarea.Polar (roundMetric round_riemannian)

/-- The great-circle segment from `ν` to `w`, its length, the chord bound and
the position of the normalized chord. For `ν = w` the angle is zero and the
segment is constant on `[0,0]`. -/
theorem arcs (ν w : Sphere) :
    roundAngle ν w = Real.arccos ⟪ν.val, w.val⟫ ∧
    roundAngle ν w ≤ π * ‖w.val - ν.val‖ / 2 ∧
    ∃ (e : planeAt ν) (c : ℝ → Sphere), ‖e‖ = 1 ∧
      (∀ t, (c t).val = Real.cos t • ν.val + Real.sin t • e.val) ∧
      c 0 = ν ∧ c (roundAngle ν w) = w ∧ ContDiff ℝ ∞ (fun t => (c t).val) ∧
      (∀ t, ‖deriv (fun s => (c s).val) t‖ = 1) ∧
      Angular.roundLength c 0 (roundAngle ν w) = roundAngle ν w ∧
      (‖w.val - ν.val‖ < 2 → ∀ s ∈ Icc (0 : ℝ) 1, segment ν w s ≠ 0 ∧
        (∃ r ∈ Icc 0 (roundAngle ν w), (c r).val = normalized ν w s) ∧
        ‖normalized ν w s - ν.val‖ ≤ ‖w.val - ν.val‖ ∧
        ‖normalized ν w s - w.val‖ ≤ ‖w.val - ν.val‖) := by
  obtain ⟨e, c, he, hc, h₀, h₁, hs, hv, hl⟩ := Initial.RoundCaps.arc ν w
  refine ⟨rfl, (Chord.angle_le ν w).trans_eq (by ring), e, c, he, hc, h₀, h₁, hs, hv, hl,
    fun hd s hs' => ⟨norm_pos_iff.mp (segment_pos hd s), ?_, normalized_first hd hs',
      normalized_second hd hs'⟩⟩
  obtain ⟨r, hr, hz⟩ := normalized_arc hd hs' (by simpa using he) (tangent_inner ν e)
    (by rw [← hc, h₁])
  exact ⟨r, hr, (hc r).trans hz⟩

/-- The closed cap of any radius `r ≥ 0`. -/
theorem cap_area (ν : Sphere) {r : ℝ} (hr : 0 ≤ r) :
    σ (closedBall ν r) = ENNReal.ofReal (π * min (r ^ 2) 4) := (Chord.caps ν hr).2

/-- The connection used in `nabla` is the Levi-Civita connection of the metric
induced on the sphere, and the measure is the volume of this metric. -/
theorem round_structure :
    IsLeviCivitaOn (round_riemannian.toSmoothMetric).cov roundMetric univ ∧
    round_riemannian.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ) = σ :=
  ⟨Initial.RoundConnection.levi_civita isOpen_univ, Coarea.Polar.round_volume⟩

end Curvature.AngularCutoff.Arcs
