import Curvature.Initial.StripParabolic.Transport

/-!
# Equality of the angular and Cartesian scalar operators

The leaf metric uses the actual differential of the original
chart in the two spatial slots. The only restrictions needed are
the endpoint-preserving agreement of the two graph heights and
the usual within-strip differentiability of the scalar.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open Local (rotate)
open ForcedStrip (Phase S2)
open Angular (Sphere)
open RicciCoordinates (form Mat)
open Parabolic.Graph (Ambient)


namespace Transport
variable {F : Phase} {w : Sphere} {g : Field} {f dt : Label → ℝ}
    (h : GraphMeasures.Data 2 (rotate (F.Q w) g) f dt)
    (hp : Continuity.Prefix 2 f dt)
    (he : EqOn (F.f w) f (box 2))
    (hf : S2 F) (hg : ∀ x, (g x).PosDef) {φ : Ambient → ℝ}
    (hd : DifferentiableOn ℝ φ (F.S w))

include h he in
theorem metric_eq {s : ℝ} (hs : s ∈ times 2) :
    F.gamma g w s = fun y => metric (rotate (F.Q w) g) f (s,y) := by
  have hh : (fun y => F.f w (s,y)) = fun y => f (s,y) :=
    funext fun _ => he ⟨hs,trivial⟩
  rw [Phase.gamma,hh]
  funext y
  rw [EntireGraph.induced,h.gradient_eq hs]
  rfl

include h hp he hf hg hd

theorem normal_eq :
    EqOn (F.nScalar g w φ ∘ F.X w)
      (N 2 (rotate (F.Q w) g) f dt (φ ∘ F.X w)) (box 2) := by
  intro z hz
  rw [Function.comp_apply,F.nScalar_eq hg,(normal_lapse h hp he hf hg hz).2,N]
  exact (pull hp he hz (hd _ (F.mem w hz)) _).symm

theorem source_eq :
    EqOn (F.L g w φ ∘ F.X w)
      (L 2 (rotate (F.Q w) g) f dt (φ ∘ F.X w)) (box 2) := by
  rintro ⟨s,y⟩ hz
  have hn := normal_eq h hp he hf hg hd hz
  rw [Function.comp_apply] at hn
  rw [Function.comp_apply,Phase.L,hn,(normal_lapse h hp he hf hg hz).1,L,
    Phase.laplaceP,F.u_X w hz,F.foot_X,metric_eq h he hz.1]
  rfl

end Transport

open ForcedStrip.Norms (timeLp timeMeasure mixedH leafH timeSup)
open PlanarHeat (measure)

variable {F : Phase} {w : Sphere} {φ : Ambient → ℝ} {b : ℝ}

theorem mixed_eq_strip (h : Data 2 (φ ∘ F.X w)) (hb : b ≤ 3) :
    mixedH F w 2 b φ = mixed 2 b (cast (φ ∘ F.X w)) := by
  have hc := level_cont (cast_data h) hb
  have hm : AEMeasurable (fun s => leafH F w s b φ) timeMeasure :=
    hc.aemeasurable measurableSet_Icc
  rw [mixedH,timeLp,if_pos hm]
  rfl

theorem top_eq_strip :
    timeSup (fun s => leafH F w s b φ) = top 2 b (cast (φ ∘ F.X w)) := rfl

end Curvature.Initial.StripParabolic
