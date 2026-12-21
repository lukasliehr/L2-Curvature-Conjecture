import Curvature.Registration.Family.Phases.Metric
import Curvature.Registration.Family.Phases.Generator

/-!
# Full reference faces on the comparison cylinder

For (C6)–(C8) in `st:fm188-1:family` and
`st:a2-registered-family:windows`, use the original phase and its
normalized generator in the given normal coordinates. The chart
covers the entire time slab. Restricting to the closed radial
section leaves the phase level and the generator unchanged.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open SpatialCap (slab Cylinder Parameters Face)
local notation "A" => 𝓡∂ 4

variable {R : UnitSlab true} {p : Parameters} {M η : ℝ} (P : UnitPhase R)
    (C : Cylinder p) (hG : C.g = R.coordMetric) (hT : EqOn C.T R.coordT p.K)
    (hF : C.future = R.coordT) (hbound : P.Bounds M η) (hM : 1 ≤ M)
    (hΛ : M ≤ p.Λ) (θ : Sphere) (v : ℝ)

def faceChart : Face C where
  y := P.normalChart θ
  smooth := P.normalChart_smooth θ
  inverse := P.normalChart_inverse_smooth θ
  comparison := P.normalChart_comparison θ C hG hbound hM hΛ
  v := v
  L := P.coordL θ
  regular z hz := by
    obtain ⟨f,U,ho,hm,hf,he⟩ := P.coordL_smooth θ z hz.1
    exact ⟨f,U,ho,hm,hf,fun _ h => he ⟨h.1.1,h.2⟩⟩
  null z hz := by rw [hG,P.coordL_null θ hz.1]
  normal z hz w := by rw [hG]; exact P.coordL_normal θ hz.1 w
  normalized z hz _ := by rw [hG,hT hz,P.coordL_normalized θ (p.subset hz)]
  future z hz := by rw [hG,hF,P.coordL_normalized θ hz.1]; norm_num

theorem faceChart_y {z : Model} (hz : z ∈ slab) :
    (P.faceChart C hG hT hF hbound hM hΛ θ v).y z.1 z.2 =
      rotate θ (P.spatial θ (R.Y z)) := P.normalChart_forward θ hz

theorem faceChart_L {z : Model} (hz : z ∈ slab) :
    R.frame z.1 z.2 ((P.faceChart C hG hT hF hbound hM hΛ θ v).L z) =
      P.L θ (R.Y z) := P.push_coordL θ hz

theorem faceChart_level :
    (P.faceChart C hG hT hF hbound hM hΛ θ v).level =
      {z ∈ slab | P.u θ (R.Y z) = v} := by
  ext z
  exact and_congr_right fun hz => iff_of_eq (congrArg (· = v) (P.normalChart_phase θ hz))

theorem faceChart_section (t : ℝ) :
    (P.faceChart C hG hT hF hbound hM hΛ θ v).closedSection t =
      {x : X | t ∈ SpatialCap.times ∧ P.u θ (R.Y (t,x)) = v} ∩ Metric.closedBall 0 (p.R t) := by
  rw [Face.closedSection,Face.sectionAt,P.faceChart_level]
  ext x
  simp [SpatialCap.slab]

end Curvature.Registration.UnitPhase
