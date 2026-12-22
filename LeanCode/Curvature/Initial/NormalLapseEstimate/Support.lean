import Curvature.Initial.NormalLapseEstimate.Basic
import Curvature.Initial.Annulus.Auxiliary.Locality
import Curvature.Initial.IncomingCoefficients.Point

/-!
# Compact-cylinder bound for the differentiated defects

Both constraints vanish on the open exterior. Their derivatives
therefore vanish there as well. This gives a common L² error term
even though the planes in the graph are unbounded.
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


open Metric
open Annulus (covJLength dELength jLength)
open Extension.Classical (Spatial christoffel scalarCurvature normKsq)
open Extension.Radial (partial₁)

def cylinder := Icc (-2:ℝ) 2 ×ˢ closedBall (0:Plane) 1

theorem cylinder_compact : IsCompact cylinder :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

def volumeCost := ((volume cylinder) ^ (1 / 2 : ℝ)).toReal

theorem volumeCost_nonneg : 0 ≤ volumeCost := ENNReal.toReal_nonneg

def cutoff : Label → ℝ := cylinder.indicator (fun _ => 1)

theorem cutoff_measurable : Measurable cutoff :=
  measurable_const.indicator cylinder_compact.measurableSet

theorem cutoff_nonneg (w : Label) : 0 ≤ cutoff w := indicator_nonneg (fun _ _ => zero_le_one) w

theorem cutoff_two (b : ℝ) :
    eLpNorm cutoff 2 (volume.restrict (box b)) ≤ ENNReal.ofReal volumeCost := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  rw [cutoff,eLpNorm_indicator_const cylinder_compact.measurableSet (by norm_num)
    (by norm_num),enorm_one,one_mul,ENNReal.toReal_ofNat,volumeCost,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      cylinder_compact.measure_lt_top.ne)]

variable {C CD ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)
local notation "ĝ" => rotate Q g₀
local notation "ḱ" => rotate Q k₀
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

private theorem flat (x : Ambient) (hx : 1 < ‖x‖) :
    Annulus.E ĝ ḱ x = 0 ∧ Annulus.J ĝ ḱ x = 0 := by
  have h : ∀ᶠ z in 𝓝 x, ĝ z = 1 ∧ ḱ z = 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono fun z hz =>
      H.rotated.local_data.exterior_closed z hz.le
  obtain ⟨ha,hb⟩ := Annulus.Auxiliary.local_defects (g' := fun _ => 1) (k' := fun _ => 0)
    (h.mono fun _ hz => hz.1) (h.mono fun _ hz => hz.2)
  rw [ha,hb]
  have hΓ (i j l : Spatial) : christoffel partial₁ (fun _ => 1) i j l = fun _ => 0 := by
    funext z
    simp [christoffel,partial₁]
  simp [Annulus.E,Annulus.J,scalarCurvature,normKsq,Extension.Classical.divergence,hΓ,partial₁]
  rfl

theorem outside (x : Ambient) (hx : 1 < ‖x‖) :
    jLength ĝ ḱ x = 0 ∧ covJLength ĝ ḱ x = 0 ∧ dELength ĝ ḱ x = 0 := by
  have h : ∀ᶠ z in 𝓝 x, Annulus.E ĝ ḱ z = 0 ∧ Annulus.J ĝ ḱ z = 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono (flat H)
  have he : Annulus.E ĝ ḱ =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hz => hz.1
  have hj : Annulus.J ĝ ḱ =ᶠ[𝓝 x] fun _ => 0 := h.mono fun _ hz => hz.2
  simp [jLength,covJLength,dELength,Continuity.norm₂,Annulus.covJ,
    hj.eq_of_nhds,hj.fderiv_eq (𝕜 := ℝ),he.fderiv_eq (𝕜 := ℝ)]

theorem defect_le (hD : Defect b ε ĝ ḱ f' CD) {s : ℝ} (hs : s ∈ times b) (y : Plane) :
    defectSize ĝ ḱ f' (s,y) ≤ CD * ε * cutoff (s,y) := by
  by_cases h : (s,y) ∈ cylinder
  · rw [cutoff,indicator_of_mem h,mul_one]
    exact (add_le_add (le_add_of_nonneg_left (Real.sqrt_nonneg _)) le_rfl).trans
      (hD _ (show (s,y) ∈ box b from ⟨hs,trivial⟩))
  have hy : 1 < ‖y‖ := lt_of_not_ge fun hz => h ⟨⟨hs.1,hs.2.trans H.interval.2⟩,
    mem_closedBall_zero_iff.mpr hz⟩
  have ht := IncomingCoefficients.horizontal_le (Φ f' (s,y))
  rw [Φ,Parabolic.Graph.horizontal_point] at ht
  obtain ⟨_,hc,he⟩ := outside H (Φ f' (s,y)) (hy.trans_le ht)
  rw [defectSize,hc,he,cutoff,indicator_of_notMem h,mul_zero,add_zero]

end Curvature.Initial.NormalLapseEstimate
