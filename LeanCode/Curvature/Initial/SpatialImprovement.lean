import Curvature.Initial.SpatialImprovement.Witness
import Curvature.Initial.HeatRecovery

/-!
# Uniform spatial improvement with supported forcing

Proposition `st:PI-regx:forced-strip:improve`. The output is a single
witness for the fixed cutoff preparation and prefix constant. The joined
metric and second fundamental form used for the pointwise forcing are
the ones supplying the incoming graph.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open Extension.Classical (Choices Setup)
open Annulus (Parameters CutoffInput)
attribute [local irreducible] NormalLapseEstimate.Defect

theorem improve {c : Choices} {S : Setup c} (p : Parameters S) (C₀ : ℝ) (hC : 1 ≤ C₀) :
    ∃ D₀ CL CG εL : ℝ, Improvement.Witness p C₀ D₀ CL CG εL := by
  obtain ⟨CD,_,_,hCD,_,_,ha⟩ := Annulus.Auxiliary.auxiliary p
  exact witness p C₀ hC hCD (fun D => (ha D).pointwise)
    (fun H hF hs => HeatRecovery.estimate H hCD hF hs)

end Curvature.Initial.SpatialImprovement
