import Curvature.Initial.LowConnection.Global

/-!
# The connection estimate in (L4)

Transfer the uniform Euclidean trace estimate to the actual area measure
on each closed slice. The supremum here includes the two caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LowConnection
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open RicciCoordinates (Γ part)
open Sobolev (axis classicalGradient)
open Local (rotate)
open Continuity (times box Prepared)
open ForcedStrip (Low Phase)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength)
open FirstOrder.Metric (metricCost metricCost_nonneg)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}

open ForcedStrip.Norms (leafLp timeSup)

def constant (C : ℝ) := max 1 (globalCost C + 432 * metricCost C)

theorem constant_one (C : ℝ) : 1 ≤ constant C := le_max_left _ _

variable (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
include H he

theorem leaf {s : ℝ} (ht : s ∈ times 2) {p : ℝ≥0∞} (hp : p = 2 ∨ p = 4) :
    leafLp F g w s p (Low.symbolLength g) ≤ ENNReal.ofReal (216 * metricCost C * ε) := by
  have hc : F.chartArea g w s ≤ (4:ℝ≥0∞) • volume := by
    change (volume.withDensity fun y => ENNReal.ofReal (F.rho g w s y)) ≤ (4:ℝ≥0∞) • volume
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards with y
    rw [HorizontalGraph.rho_eq H he ht]
    exact (ENNReal.ofReal_le_ofReal (H.measures.rho_bounds _ ⟨ht,trivial⟩).2).trans_eq
      (by norm_num)
  have hr : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr (by rcases hp with rfl|rfl <;> norm_num))
  have hl := (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4) hr).trans_eq
    (ENNReal.rpow_one _)
  refine (eLpNorm_le_of_measure_le_smul (f := HorizontalCalculus.symbols g F w s) hc).trans
    ((mul_le_mul' hl (HorizontalGraph.symbol_lp H he ht hp)).trans_eq ?_)
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem trace :
    timeSup (fun s => leafLp F g w s 2 (Low.symbolLength g) +
      leafLp F g w s 4 (Low.symbolLength g)) ≤ ENNReal.ofReal (432 * metricCost C * ε) := by
  have hm := metricCost_nonneg C
  have hp := H.prepared.positive_size.le
  refine iSup_le fun s => iSup_le fun ht => (add_le_add
    (leaf H he ht (Or.inl rfl)) (leaf H he ht (Or.inr rfl))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem connection :
    Low.connectionSize F g w ≤ ENNReal.ofReal (constant C * ε) := by
  have hm := metricCost_nonneg C
  have hp := H.prepared.positive_size.le
  have hc := zero_le_one.trans H.prepared.constant
  have hg : 0 ≤ globalCost C := by unfold globalCost derivativeCost; positivity
  refine (add_le_add (ambient H) (trace H he)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end Curvature.Initial.LowConnection
