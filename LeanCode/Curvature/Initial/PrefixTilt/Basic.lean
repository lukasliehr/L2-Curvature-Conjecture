import Curvature.Initial.NormalizedPrefix
import Curvature.Initial.Propagation.Compare
import Curvature.Initial.Propagation.Norms.Volume
import Curvature.Initial.SpatialBounds

/-!
# The prefix norm and tilt conclusions

Lemma `st:PI-regx:forced-strip:tilt`. The time parameter c is the
one from the given prefix, including its endpoint derivatives.
The first six geometric quantities use metric volume. The
connection averages use ordinary horizontal Lebesgue measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixTilt
open Parabolic.Graph (Field Ambient Label Plane Φ metric slope normal)
open Continuity (times box bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (thetaSize firstLength secondLength geometricSum componentError
  Bγ partialLength normalError metricSup planeSup)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate)

def T (b c ε : ℝ) (g : Field) (f dt : Label → ℝ) :=
  ENNReal.ofReal ε + bulk b g f 2 (thetaSize c g f dt) + bulk b g f 2 (gradLength c g f dt) +
    bulk b g f 2 (thetaLength c g f dt) + bulk b g f 2 (tangentLength c g f dt) +
    bulk b g f 4 (thetaSize c g f dt) ^ 2 + bulk b g f 4 (gradLength c g f dt) ^ 2

def slopeSup (b : ℝ) (f : Label → ℝ) := ⨆ w ∈ box b, ‖slope f w‖ₑ

def trace (g : Field) (f F : Label → ℝ) (p : ℝ≥0∞) (s : ℝ) :=
  eLpNorm (fun y => F (s,y)) p (Continuity.area g f s)

structure Trace (b : ℝ) (g : Field) (f F : Label → ℝ) (p : ℝ≥0∞) : Prop where
  continuous : ContinuousOn (trace g f F p) (times b)
  essential : essSup (trace g f F p) (volume.restrict (times b)) = leafSup b g f p F
  finite : leafSup b g f p F < ⊤

structure Result (b c ε : ℝ) (Q : Mat 3) (g₀ : Field) (f dt : Label → ℝ) (C : ℝ) : Prop where
  finite : T b c ε (rotate Q g₀) f dt < ⊤
  geometric : geometricSum b c Q g₀ f dt ≤ ENNReal.ofReal C * T b c ε (rotate Q g₀) f dt
  horizontal : metricSup (rotate Q g₀) f b + slopeSup b f ≤
    ENNReal.ofReal C * T b c ε (rotate Q g₀) f dt
  euclidean : ∀ w ∈ box b, ‖Parabolic.Graph.normal (rotate Q g₀) f w - axis 2‖ ≤ √2 * normalError (rotate Q g₀) f w
  normal : ∀ w ∈ box b, normalError (rotate Q g₀) f w ≤ C * (T b c ε (rotate Q g₀) f dt).toReal
  slope : ∀ w ∈ box b, ‖Parabolic.Graph.slope f w‖ ≤ C * (T b c ε (rotate Q g₀) f dt).toReal
  metric : ∀ w ∈ box b, ‖Parabolic.Graph.metric (rotate Q g₀) f w - 1‖ ≤
    C * (T b c ε (rotate Q g₀) f dt).toReal
  component : ∀ i w, w ∈ box b → |componentError Q g₀ f i w| ≤
    C * (T b c ε (rotate Q g₀) f dt).toReal
  connection : ∀ w ∈ box b, Bγ (rotate Q g₀) f w ≤ C *
    (thetaSize c (rotate Q g₀) f dt w + partialLength (rotate Q g₀) (Φ f w))
  six : eLpNorm (Bγ (rotate Q g₀) f) 6 (volume.restrict (box b)) ≤
    ENNReal.ofReal C * (bulk b (rotate Q g₀) f 6 (thetaSize c (rotate Q g₀) f dt) + ENNReal.ofReal ε)
  leaves : ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
    planeSup b p (Bγ (rotate Q g₀) f) ≤ ENNReal.ofReal C *
      (leafSup b (rotate Q g₀) f p (thetaSize c (rotate Q g₀) f dt) + ENNReal.ofReal ε)
  traces : ∀ p : ℝ≥0∞, p = 2 ∨ p = 4 →
    Trace b (rotate Q g₀) f (thetaSize c (rotate Q g₀) f dt) p

end Curvature.Initial.PrefixTilt
