import Curvature.Initial.LapseRecovery.Bounds
import Curvature.Initial.LapseRecovery.Slice
import Curvature.Initial.LapseRecovery.Morrey
import Curvature.Initial.PrefixTilt.Scalar
import Curvature.Initial.Incoming.Vector

/-!
# First-order recovery and the pointwise lapse

The incoming trace estimates for a scalar and a covector are applied
to a−1 and v respectively. The horizontal bound uses the chart
gradient restricted to the tangent plane, so no trace of the normal
derivative is required beyond its second norm.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

open FirstOrder (tensorCost stripVolume)
open Continuity (region)
open PrefixTilt (scalarCost)

def vectorCost (C : ℝ) : ℝ≥0∞ := ENNReal.ofReal (tensorCost 1 0 1 C) * 2292
def lapseCost (C : ℝ) : ℝ≥0∞ := ENNReal.ofReal planeCost * (scalarCost * 6 + 16 * vectorCost C)

theorem vectorCost_finite (C : ℝ) : vectorCost C < ⊤ := by unfold vectorCost; finiteness

theorem lapseCost_finite (C : ℝ) : lapseCost C < ⊤ := by
  have ht := PrefixTilt.scalarCost_finite
  have hv := vectorCost_finite C
  unfold lapseCost
  finiteness

variable {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "α" => a g' f' dt'
local notation "δ" => gradLength c' g' f' dt'
local notation "θ" => thetaSize c' g' f' dt'
local notation "T" => tangentLength c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "q" => Na c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂v" => DvLength c' g' f' dt'
local notation "∂²a" => D2aLength c' g' f' dt'

local notation "R₀" => R b c' g' f' dt'
include H

theorem M4_v (hf : R₀ < ⊤) :
    leafSup b g' f' 4 V + bulk b g' f' 6 V ≤ vectorCost C * R₀ := by
  have hd := (Dv_R H).trans_lt (ENNReal.mul_lt_top (by norm_num) hf)
  exact (Incoming.trace_v H hd).trans
    ((mul_le_mul_right (Dv_R H) _).trans_eq (mul_assoc ..).symm)

theorem plane_lapse (s : ℝ) (hs : s ∈ times b) :
    eLpNorm (slice g' f' dt' s) 4 volume ≤ scalarCost * 6 * R₀ := by
  obtain ⟨c,_,_,h,he⟩ := PrefixTilt.extension H
  let L := deviation c g' (plus f')
  have hh (x : Ambient) (hx : x ∈ region b f') : ContDiffAt ℝ ∞ L x := by
    obtain ⟨w,hw,rfl⟩ := hx
    exact (smooth_deviation h).contDiffAt (h.open_U.mem_nhds (h.maps_original hw))
  have hz (y : Plane) : L (Φ f' (-2,y)) = 0 := by
    rw [show L (Φ f' (-2,y)) = _ from deviation_at h he (Incoming.initial H y)]
    rw [(Incoming.collar H).unit_lapse
      (show ((-2:ℝ),y) ∈ box (-1) from ⟨left_mem_Icc.mpr (by norm_num),trivial⟩),sub_self]
  have hd : eLpNorm (fderiv ℝ L) 2 (stripVolume b g' f') ≤ 2 * bulk b g' f' 2 δ := by
    conv_rhs => lhs; rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
    obtain ⟨w,hw,rfl⟩ := hx
    rw [Function.comp_apply,H.prefix.inverse hw,
      Real.norm_of_nonneg (show 0 ≤ δ w from Real.sqrt_nonneg _)]
    exact ambient_bound h H.prefix he H.measures hw
  have hb : eLpNorm (fderiv ℝ L) 2 (stripVolume b g' f') ≤ 6 * R₀ :=
    hd.trans ((mul_le_mul_right (bulk_grad_R H) 2).trans_eq (by ring))
  have hi := PrefixTilt.scalar H.measures hh hz
  rw [slice_eq h he hs]
  refine (le_iSup₂_of_le s hs le_rfl).trans (le_add_self.trans (hi.trans ?_))
  exact (mul_le_mul_right hb _).trans_eq (mul_assoc ..).symm

theorem plane_gradient (hf : R₀ < ⊤) (s : ℝ) (hs : s ∈ times b) :
    eLpNorm (classicalGradient (slice g' f' dt' s)) 4 volume ≤ 16 * vectorCost C * R₀ := by
  obtain ⟨c,_,_,h,he⟩ := PrefixTilt.extension H
  have hg := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (μ := volume) (f := classicalGradient (slice g' f' dt' s)) (g := fun y => V (s,y))
    (c := 2) (.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0 ≤ V (s,y) from Real.sqrt_nonneg _)]
      exact slice_gradient h H.prefix he H.measures hs y) 4
  rw [ENNReal.ofReal_ofNat] at hg
  have hb : eLpNorm (fun y => V (s,y)) 4 (Continuity.area g' f' s) ≤ vectorCost C * R₀ :=
    (le_iSup₂_of_le s hs le_rfl).trans (le_self_add.trans (M4_v H hf))
  exact hg.trans ((mul_le_mul_right ((FirstOrder.leaf_lower H.measures hs (by norm_num :
    (1:ℝ≥0∞) ≤ 4) _).trans (mul_le_mul_right hb _)) _).trans_eq (by ring))

theorem pointwise (hf : R₀ < ⊤) (hw : w ∈ box b) :
    ‖α w - 1‖ₑ ≤ lapseCost C * R₀ := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H
  have hh := plane (slice_smooth h he H.measures hw.1) w.2
  exact hh.trans ((mul_le_mul_right (add_le_add (plane_lapse H _ hw.1)
    (plane_gradient H hf _ hw.1)) _).trans_eq (by unfold lapseCost; ring))

theorem lapse_sup (hf : R₀ < ⊤) :
    bulk b g' f' ⊤ (fun w => α w - 1) ≤ lapseCost C * R₀ := by
  rw [bulk,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  exact pointwise H hf (Parabolic.Graph.labels_mem hx)

end Curvature.Initial.LapseRecovery
