import Curvature.Initial.HorizontalCalculus.Basic

/-!
# Comparing area and planar measure in the leaf chart

All comparisons use only the density bound on the specified slice.
Smoothness is obtained from the supplied local extensions restricted
to the chart, including the endpoint leaves.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open ForcedStrip.Leaf (Smooth pull)

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s)

include h

theorem smooth_pull {φ : Ambient → ℂ} (hφ : Smooth F w s φ) :
    ContDiff ℝ ∞ (pull F w s φ) := by
  let X := fun y => F.X w (s,y)
  have hc : ContDiff ℝ ∞ X := (F.chart w h.time).1
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hx : X y ∈ F.P w s := ⟨F.mem w ⟨h.time,trivial⟩,F.u_X w ⟨h.time,trivial⟩⟩
  obtain ⟨V,v,ho,hV,hv,he⟩ := hφ (X y) hx
  refine ((hv.contDiffAt (ho.mem_nhds hV)).comp y hc.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt (ho.mem_nhds hV)] with z hz
  exact (he ⟨hz,F.mem w ⟨h.time,trivial⟩⟩).symm

theorem chart_compare :
    volume ≤ (4:ℝ≥0∞) • F.chartArea g w s ∧ F.chartArea g w s ≤ (4:ℝ≥0∞) • volume := by
  change volume ≤ (4:ℝ≥0∞) • (volume.withDensity fun y => ENNReal.ofReal (F.rho g w s y)) ∧
    (volume.withDensity fun y => ENNReal.ofReal (F.rho g w s y)) ≤ (4:ℝ≥0∞) • volume
  constructor
  · rw [← withDensity_smul' _ _ (by norm_num)]
    refine (withDensity_one (μ := volume)).symm.trans_le (withDensity_mono ?_)
    filter_upwards with y
    change 1 ≤ (4:ℝ≥0∞) * ENNReal.ofReal (F.rho g w s y)
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.one_le_ofReal.mpr (by linarith [(h.density y).1])
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun y =>
      (ENNReal.ofReal_le_ofReal (h.density y).2).trans_eq (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

omit h in
private theorem compare {μ ν : Measure Plane} (hc : μ ≤ (4:ℝ≥0∞) • ν) (hp : 1 ≤ p)
    (v : Plane → E) : eLpNorm v p μ ≤ 4 * eLpNorm v p ν := by
  refine (eLpNorm_le_of_measure_le_smul hc).trans (mul_le_mul_left ?_ _)
  have he : (1 / p).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one,one_div]; exact ENNReal.inv_le_one.mpr hp)
  exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 4) he).trans_eq
    (ENNReal.rpow_one _)

theorem to_volume (hp : 1 ≤ p) (v : Plane → E) :
    eLpNorm v p volume ≤ 4 * eLpNorm v p (F.chartArea g w s) :=
  compare (chart_compare h).1 hp v

theorem to_area (hp : 1 ≤ p) (v : Plane → E) :
    eLpNorm v p (F.chartArea g w s) ≤ 4 * eLpNorm v p volume :=
  compare (chart_compare h).2 hp v

end Curvature.Initial.HorizontalCalculus
