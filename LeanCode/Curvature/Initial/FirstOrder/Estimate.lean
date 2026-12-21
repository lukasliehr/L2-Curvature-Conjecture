import Curvature.Initial.FirstOrder.Cartesian
import Curvature.Initial.FirstOrder.Leaves
import Curvature.Initial.FirstOrder.Metric

/-!
# The combined first-order estimate

Lemma 53.14 (`st:fd067-1:graph-first-order`). The cost is fixed
by the preparation bound, component comparison factor and number
of real slots before the graph and tensor are supplied. The bound
with zero initial trace requires only a finite derivative norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Ambient Label Φ)
open Continuity (times box region dV area)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open RicciCoordinates (grad)

def estimateCost (n : ℕ) (C K : ℝ) :=
  cartesianCost n C K + 2048 +
  leafCost K 1 * traceCost n C K +
  leafCost K planeCost * traceCost n C K + traceCost n C K

def commonCost (n : ℕ) (C K : ℝ) :=
  (1 + estimateCost n C K) * 3073 + ENNReal.ofReal (Metric.metricCost C)

theorem commonCost_finite (n : ℕ) (C K : ℝ) : commonCost n C K < ⊤ := by
  have hc := componentCost_finite C K
  have ht := cartesianCost_finite n C K
  have hp := planeCost_finite
  have hl : leafCost K 1 < ⊤ := by unfold leafCost; finiteness
  have hl' : leafCost K planeCost < ⊤ := by unfold leafCost; finiteness
  have hr : traceCost n C K < ⊤ := by unfold traceCost; finiteness
  have he : estimateCost n C K < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ht,by norm_num⟩,ENNReal.mul_lt_top hl hr⟩,
      ENNReal.mul_lt_top hl' hr⟩,hr⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.one_lt_top,he⟩) (by norm_num),ENNReal.ofReal_lt_top⟩

theorem incoming_cost (n : ℕ) (C K : ℝ) : 3072 ≤ commonCost n C K := by
  unfold commonCost
  exact (by norm_num : (3072:ℝ≥0∞) ≤ 3073).trans
    ((le_mul_of_one_le_left zero_le le_self_add).trans le_self_add)

theorem estimate_cost (n : ℕ) (C K : ℝ) : estimateCost n C K ≤ commonCost n C K := by
  unfold commonCost
  exact (show estimateCost n C K ≤ 1 + estimateCost n C K from le_add_self).trans
    ((le_mul_of_one_le_right zero_le (by norm_num : (1:ℝ≥0∞) ≤ 3073)).trans le_self_add)

variable {ι : Type*} [Fintype ι] {b C K ε : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)
    (hcomp : HasCompactSupport (grad g)) (hC : 1 ≤ C) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hsize : eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε))

def total (b : ℝ) (g : Field) (f : Label → ℝ) (T : ι → Ambient → ℝ)
    (u : Ambient → ℝ) (z : ι → Trace b) :=
  Bx b f T + eLpNorm u 6 (stripVolume b g f) + supLeaf b g f u 2 + supLeaf b g f u 4 +
    traceSize z

include h c hcomp hC hε hε' hsize

theorem estimate (he : energy b g f u v < ⊤) :
    ∃ z : ι → Trace b, Represents b f T z ∧
      total b g f T u z ≤ estimateCost (Fintype.card ι) C K * energy b g f u v := by
  have hG := (Metric.four h hcomp hC hε hε' hsize).trans
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Metric.metricCost_nonneg C) hε'))
  obtain ⟨z,hz,ht⟩ := trace_bound h c hG he
  obtain ⟨h₂,h₄⟩ := leaf_pair h c hz
  refine ⟨z,hz,?_⟩
  rw [estimateCost,add_mul,add_mul,add_mul,add_mul,
    mul_assoc (leafCost K 1),mul_assoc (leafCost K planeCost)]
  exact add_le_add (add_le_add (add_le_add
    (add_le_add (cartesian h c hG) (six h c)) (h₂.trans (mul_le_mul_right ht _)))
    (h₄.trans (mul_le_mul_right ht _))) ht

theorem vanishing (hz : ∀ i y, T i (Φ f (-2,y)) = 0)
    (hd : eLpNorm v 2 (stripVolume b g f) < ⊤) :
    ∃ z : ι → Trace b, Represents b f T z ∧
      total b g f T u z + energy b g f u v ≤
        commonCost (Fintype.card ι) C K * eLpNorm v 2 (stripVolume b g f) := by
  have hi := zero_trace h c hz
  have he := hi.trans_lt (ENNReal.mul_lt_top (by norm_num) hd)
  obtain ⟨z,hz',ht⟩ := estimate h c hcomp hC hε hε' hsize he
  refine ⟨z,hz',?_⟩
  rw [add_comm]
  refine (add_le_add le_rfl ht).trans ?_
  rw [← one_add_mul]
  exact (mul_le_mul_right hi _).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_left le_self_add _))

end Curvature.Initial.FirstOrder
