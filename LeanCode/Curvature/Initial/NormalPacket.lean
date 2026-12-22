import Curvature.Initial.NormalPacket.Uniform

/-!
# Weak normal lapse on the auxiliary strip

Theorem `st:PI-nabla2a:forced-strip:packet`. The bound and both
endpoint restrictions use the graph supplied by the selected
preparation. The constant remains fixed at every smaller threshold.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.NormalPacket
open Parabolic.Graph (Field Ambient Label Plane Φ slope speed strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Extension.Classical (Setup Matrix3)
open Local (rotate)
open Continuity (times box Incoming Prepared)
open Sobolev (axis)
open SelectedStrip (Preparation)
open Continuity (Na area leafSup incoming_prefix)
open NormalLapseEstimate (Nq L)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

open SelectedStrip (Datum)

theorem packet (P : Preparation p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε₀ ∈ Ioc (0:ℝ) P.threshold,
      ∀ η ∈ Ioc (0:ℝ) ε₀, ∀ D : Datum P, D.ε ≤ η →
        ∀ {Q : Matrix3} (hQ : D.basis Q),
          Result (cap D.uniform Q hQ.1) (rotate Q D.g)
            (D.graph hQ).solution.f (D.graph hQ).solution.dt C D.ε := by
  obtain ⟨C,hC,ε₀,hε,h⟩ := uniform P
  exact ⟨C,hC,ε₀,hε,fun _ hη D hs Q hQ =>
    h D.input (hs.trans hη.2) D.uniform Q hQ.1⟩

end Curvature.Initial.NormalPacket
