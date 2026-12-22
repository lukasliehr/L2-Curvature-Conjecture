import Curvature.Initial.IncomingMultipliers.Result

/-!
# Incoming graph multipliers at every horizontal order

Lemma 53.22 (`st:fd067-2:incoming`), multiplier conclusions.
The theorem `from_inputs` combines the three incoming trace bounds
with the pointwise graph coefficient estimates. The chosen actions
on different orders agree under Sobolev inclusion.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.IncomingMultipliers.Bound
open ForcedStrip.Norms (Horizontal)
open PlanarMultipliers (Action)
open Sobolev (Hs)

variable {m : Scalar} {K J r s : ℝ} (h : Bound m K J)

def multiplier (hr : |r| ≤ 3/2) : Action (embed m) r K :=
  Classical.choice (h.action r hr)

theorem compatible (hr : |r| ≤ 3/2) (hs : |s| ≤ 3/2) (hle : s ≤ r) (u : Horizontal r) :
    Hs.lower hle ((h.multiplier hr).op u) = (h.multiplier hs).op (Hs.lower hle u) :=
  (h.multiplier hr).lower (h.multiplier hs) hle u

end Curvature.Initial.IncomingMultipliers.Bound
