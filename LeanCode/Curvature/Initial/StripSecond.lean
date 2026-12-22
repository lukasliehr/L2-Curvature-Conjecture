import Curvature.Initial.StripSecond.Coordinates

/-!
# The second fundamental form estimate (L5)

The scalar fourth norms are unchanged by rotating the whole graph. The
half-order Fourier norm uses an ordered component sum, so it incurs the
fixed cost of rotating the nine Cartesian components back.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripSecond
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open RicciCoordinates (Mat field)
open Local (rotate)
open Continuity (times box region frame tensorLength)
open ForcedStrip
open ForcedStrip.Norms (leafLp stripLp componentsH components magnitude timeSup count)
open ForcedStrip.Low (kArray secondSize)
open Sobolev (axis)
open StripParabolic.Transport (position)
open FirstOrder (tensorCost)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "Q" => F.Q w
local notation "g'" => rotate (F.Q w) g
local notation "k'" => rotate (F.Q w) k
local notation "f'" => u.solution.f
local notation "E" => ENNReal.ofReal (tensorCost 1 0 2 C * C * ε)

def constant (C : ℝ) :=
  max 1 ((1 + (count 0 2 * count 0 2 + 1)) * (tensorCost 1 0 2 C * C))

theorem constant_one (C : ℝ) : 1 ≤ constant C := le_max_left _ _

include H he

theorem half {s : ℝ} (hs : s ∈ times 2) :
    componentsH F w s (1/2) (components (kArray k)) ≤
      ENNReal.ofReal (count 0 2) * (ENNReal.ofReal (count 0 2) * E) := by
  have hi : Qᵀᵀ * Qᵀ = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.mp (F.orthogonal w)
  refine (Norms.change_both hi F w s (1/2) (kArray k)).2.trans (mul_le_mul_right ?_ _)
  unfold componentsH
  refine (Finset.sum_le_sum fun I _ => half_component H he hs I).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,ENNReal.ofReal_natCast]

theorem second :
    secondSize F g k w ≤ ENNReal.ofReal (constant C * ε) := by
  have hm := zero_le_one.trans (FirstOrder.tensorCost_one 1 0 2 C)
  have hc := zero_le_one.trans H.prepared.constant
  have hp := H.prepared.positive_size.le
  have hn : 0 ≤ count 0 2 := by unfold count; positivity
  have hi : timeSup (fun s => componentsH F w s (1/2) (components (kArray k)) +
      leafLp F g w s 4 (magnitude g (kArray k))) ≤
        ENNReal.ofReal (count 0 2) * (ENNReal.ofReal (count 0 2) * E) + E := by
    refine iSup₂_le fun s hs => ?_
    exact add_le_add (half H he hs) (leaf H he hs)
  refine (add_le_add (bulk H he) hi).trans ?_
  rw [← ENNReal.ofReal_mul hn,← ENNReal.ofReal_mul hn,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))

end Curvature.Initial.StripSecond
