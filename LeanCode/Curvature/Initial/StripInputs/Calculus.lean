import Curvature.Initial.StripAngular
import Curvature.Initial.StripTraces
import Curvature.Initial.HorizontalCalculus

/-!
# The calculus assumptions and angular finiteness for the same selected graph
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripInputs
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open ForcedStrip (Types S1 S2 S3 Low Inputs Datum)
open Parabolic.Graph (Field)
open NormalPacket (Member Statement)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CS Cq CL L J ε : ℝ} {g k : Field}

theorem enlarge (h : S1 CS ε g k) (hc : CS ≤ CL) : S1 CL ε g k := by
  have he := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc h.positive.le)
  obtain ⟨K,hK,hb,hv,hd⟩ := h.compact
  exact ⟨h.constant.trans hc,h.positive,h.unit,h.data,h.exterior,h.trace_zero,h.elliptic,
    h.size.trans he,⟨K,hK,hb,hv.trans (ENNReal.ofReal_le_ofReal hc),hd⟩,h.defects.trans he⟩

def cost (P : Preparation p) (R : Types) :=
  max (StripParabolic.constant P.Cp)
    (max (HorizontalCalculus.constant R P.Cp P.D₀) (StripTraces.constant R P.Cp))

theorem cost_one (P : Preparation p) (R : Types) : 1 ≤ cost P R :=
  (StripParabolic.constant_one P.Cp).trans (le_max_left ..)

variable (P : Preparation p) (R : Types) (D : CutoffInput p)
    (hs : D.d.η.toReal ≤ P.threshold) (hp : 0 < D.d.η.toReal) (U : Member P D) (B : Frame)

include hs hp in
theorem calculus (hsmall : P.D₀^2 * D.d.η.toReal ≤ StripParabolic.smallness P.Cp)
    (hc : cost P R ≤ CL) :
    Inputs R CL D.d.η.toReal D.g (phase U B) ∧ ForcedStrip.Finiteness D.g (phase U B) := by
  obtain ⟨ha,hb⟩ := max_le_iff.mp hc
  obtain ⟨hh,ht⟩ := max_le_iff.mp hb
  obtain ⟨hang,hfin⟩ := StripAngular.inputs P D hs hp U B hsmall ha
  have htrial (w : Sphere) := P.trial D hs hp U (B.Q w) (B.orthogonal w)
  have he (w : Sphere) :
      EqOn ((phase U B).f w) (U.member (B.Q w) (B.orthogonal w)).graph.solution.f
        (Continuity.box 2) := fun _ _ => rfl
  have h₁ := hsmall.trans (StripParabolic.smallness_mem P.Cp).2
  obtain ⟨hpb,hcal⟩ := HorizontalCalculus.assemble (F := phase U B)
    (fun w => HorizontalCalculus.result (htrial w) h₁ (he w) hh)
  have htrace : ForcedStrip.Traces R CL D.g (phase U B) :=
    StripTraces.traces (ε := D.d.η.toReal) (k := D.k) (d := P.D₀) ht
      fun w => ⟨_,_,htrial w,he w⟩
  exact ⟨⟨hang,hpb,hcal,htrace⟩,hfin⟩

end Curvature.Initial.StripInputs
