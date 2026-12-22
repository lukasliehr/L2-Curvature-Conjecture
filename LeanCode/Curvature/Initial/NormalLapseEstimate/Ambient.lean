import Curvature.Initial.NormalLapseEstimate.Basic
import Curvature.Initial.PrefixTilt.Connection

/-!
# Ambient source size on the graph product

Lemma 55.3 (`st:fd069-2:differentiated`). Transfer the original
two geometric norms to the Cartesian chart before multiplying
with the fields on the slices.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open Continuity (frame)
open FirstOrder (product stripVolume)
variable {g k : Field} (h : Local.SmoothData g k)
include h

theorem frame_continuous (i : Fin 3) : Continuous (fun x => frame (g x) i) := by
  have hr : ContDiff ℝ (∞:ℕ∞ω) (fun x => Continuity.invRoot (g x)) := contDiffOn_univ.mp
    (Alignment.MatrixRoots.field_smooth h.metric.contDiffOn (fun x _ => h.positive x)).2
  apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
  apply (contDiff_piLp 2).mpr
  intro j
  change ContDiff ℝ ∞ (fun x => ∑ l, Continuity.invRoot (g x) j l * axis i l)
  exact ContDiff.sum fun l _ =>
    ((RicciCoordinates.coord j l).contDiff.comp hr).mul contDiff_const

theorem ricci_continuous : Continuous (ricciLength g) := by
  have hc := (contDiffOn_univ.mp h.patch.chart.smooth_ricci).continuous
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hc.clm_apply (frame_continuous h i)).clm_apply (frame_continuous h j)).pow 2).sqrt

theorem field_continuous : ContDiff ℝ ∞ (field k) :=
  contDiffOn_univ.mp (RicciCoordinates.field_regular h.tensor.contDiffOn)

theorem tensor_continuous : Continuous (tensorLength g k) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (((field_continuous h).continuous.clm_apply (frame_continuous h i)).clm_apply
      (frame_continuous h j)).pow 2).sqrt

theorem derivative_continuous : Continuous (derivativeLength g k) := by
  have hc := (contDiffOn_univ.mp h.patch.chart.smooth_christoffel).continuous
  have hd := (field_continuous h).continuous_fderiv (by simp)
  have he := (field_continuous h).continuous
  have hf := frame_continuous h
  refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun l _ => Continuous.pow ?_ 2)
  simp_rw [Chart.formD_apply ((field_continuous h).differentiable (by simp) _)]
  exact (((hd.clm_apply (hf i)).clm_apply (hf j)).clm_apply (hf l)).sub
    (((he.clm_apply ((hc.clm_apply (hf i)).clm_apply (hf j))).clm_apply (hf l)).add
      ((he.clm_apply (hf j)).clm_apply ((hc.clm_apply (hf i)).clm_apply (hf l))))

omit h
variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : NormalizedPrefix C ε g₀ k₀ Q u b)
local notation "g'" => rotate Q g₀
local notation "k'" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem R₀_continuous : ContinuousOn (R₀ g' k' f') (box b) := by
  have he := Local.of_radius H.rotated.local_data.toData
  exact ((derivative_continuous he).add (ricci_continuous he)).comp_continuousOn
    H.measures.smooth_graph.continuousOn

theorem R₀_two :
    eLpNorm (R₀ g' k' f') 2 (volume.restrict (box b)) ≤ ENNReal.ofReal (8 * C * ε) := by
  have he := Local.of_radius H.rotated.local_data.toData
  let R := derivativeLength g' k' + ricciLength g'
  have hc : Continuous R := (derivative_continuous he).add (ricci_continuous he)
  have hd := eLpNorm_add_le (μ := dV g') (derivative_continuous he).aestronglyMeasurable
    (ricci_continuous he).aestronglyMeasurable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hr : eLpNorm R 2 (dV g') ≤ ENNReal.ofReal (C * ε) := by
    refine hd.trans ?_
    rw [add_comm]
    exact (add_le_add le_self_add le_rfl).trans H.rotated.geometric
  refine (FirstOrder.product_lower H.measures hc.continuousOn (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  exact mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hr) _

end Curvature.Initial.NormalLapseEstimate
