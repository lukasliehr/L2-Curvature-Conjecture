import Curvature.Initial.HeatRecovery.Product
import Curvature.Initial.HeatRecovery.Sobolev

/-!
# Lapse control at orders one and two

For `st:fd067-2:heat-q`, the interval estimate at forcing order
zero gives an ordinary H¹ trace supremum and product L² bounds
for every ordered second Cartesian partial. All powers of d
are retained until comparison with the common size L.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open StripParabolic (space cast mixed top)

def sourceCost (C : ℝ) := 5 * (8 * IncomingAll.constant C)^2 + 8*C
def heatCost (C : ℝ) := StripParabolic.constant C * sourceCost C

theorem L_nonneg (d : ℝ) (he : 0 ≤ ε) : 0 ≤ L d ε := by unfold L; positivity

theorem heatCost_pos (hc : 1 ≤ C) : 0 < heatCost C := by
  have hh := zero_lt_one.trans_le (StripParabolic.constant_one C)
  have hc' := zero_lt_one.trans_le hc
  unfold heatCost sourceCost
  positivity

theorem higher {n : ℕ} (hn : n ≤ 4) (hd : 1 ≤ d) (he : 0 ≤ ε) :
    d^n * ε^2 ≤ L d ε := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd hn) (sq_nonneg ε)).trans ?_
  unfold L
  linarith

theorem eps_le (hd : ℝ) (he : 0 ≤ ε) : ε ≤ L hd ε :=
  le_mul_of_one_le_left he (le_add_of_nonneg_right (by positivity))

private theorem cost_algebra {K : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ d) (he : 0 ≤ ε) :
    (8*K*(d^2*ε))^2 + 8*C*ε + 4*(8*K*ε*(8*K*(d*ε))) ≤
      (5 * (8*K)^2 + 8*C) * L d ε := by
  have ht := mul_le_mul_of_nonneg_left (higher (n := 4) le_rfl hd he) (sq_nonneg (8*K))
  have hu := mul_le_mul_of_nonneg_left (higher (n := 1) (by decide) hd he) (sq_nonneg (8*K))
  have hv := mul_le_mul_of_nonneg_left (eps_le d he) (by linarith : 0 ≤ 8*C)
  linarith only [ht,hu,hv]

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μ" => volume.restrict (box b)

variable (hs : d^2 * ε ≤ StripParabolic.smallness C)
include hs

theorem forcing :
    mixed b 0 (cast (StripParabolic.L b g' f' dt' p')) ≤ ENNReal.ofReal (sourceCost C * L d ε) := by
  rw [mixed_zero (StripParabolic.source_data (lapse_data H) H.measures (StripParabolic.graph_jets H))]
  exact (source_product H (hs.trans (StripParabolic.smallness_mem C).2)).trans
    (ENNReal.ofReal_le_ofReal (cost_algebra H.constant (one_le_two.trans H.size) H.positive.le))

theorem parabolic :
    mixed b 2 (cast p') + top b 1 (cast p') ≤ ENNReal.ofReal (heatCost C * L d ε) := by
  have ht := StripParabolic.parabolic H hs (lapse_data H) (initial H) (b := 0)
    ⟨by norm_num,le_rfl⟩
  rw [zero_add,zero_add] at ht
  rw [heatCost,mul_assoc,ENNReal.ofReal_mul (zero_le_one.trans (StripParabolic.constant_one C))]
  exact le_self_add.trans (ht.trans (mul_le_mul_right (forcing H hs) _))

theorem ordered_bound (i j : Fin 2) :
    eLpNorm (space i (space j p')) 2 μ ≤ ENNReal.ofReal (heatCost C * L d ε) :=
  (ordered (lapse_data H) i j).trans (le_self_add.trans (parabolic H hs))

theorem first_bound (ht : s ∈ times b) (i : Fin 2) :
    eLpNorm (fun y => space i p' (s,y)) 2 volume ≤ ENNReal.ofReal (heatCost C * L d ε) :=
  (partial_on_slice (lapse_data H) ht i).trans (le_add_self.trans (parabolic H hs))

theorem lapse_bound :
    leafSup b g' f' 2 p' ≤ ENNReal.ofReal (8 * heatCost C * L d ε) := by
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  refine iSup₂_le fun t ht => (FirstOrder.leaf_upper H.measures ht (by norm_num) _).trans ?_
  exact mul_le_mul_right ((value_on_slice (lapse_data H) ht).trans
    (le_add_self.trans (parabolic H hs))) _

end Curvature.Initial.HeatRecovery
