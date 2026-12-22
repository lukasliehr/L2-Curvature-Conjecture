import Curvature.Initial.TrialCurvature.Plane
import Curvature.Initial.TrialCurvature.Hodge
import Curvature.Initial.TrialCurvature.Volume

/-!
# Absorbing the only third-order perturbation

The estimate for the differentiated Euclidean Laplacian is integrated
on the entire graph product. The Hodge identity supplies finiteness
of the third derivative independently of this inequality.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

def threshold (C : ℝ) := 1 / (16 * IncomingAll.constant C)

theorem threshold_mem (C : ℝ) : threshold C ∈ Ioc (0:ℝ) 1 := by
  have hh := IncomingAll.constant_one C
  have hp : 0 < IncomingAll.constant C := zero_lt_one.trans_le hh
  exact ⟨by unfold threshold; positivity,(one_div_le_one_div_of_le one_pos (by linarith : 1 ≤ 16 * IncomingAll.constant C)).trans
    (by norm_num)⟩

private theorem absorb {T B : ℝ≥0∞} (ht : T < ⊤) (hb : B < ⊤)
    (h : T ≤ B + ENNReal.ofReal (1/2) * T) : T ≤ 2*B := by
  have he := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add hb.ne (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (by norm_num : (0:ℝ) ≤ 1/2)] at he
  rw [← ENNReal.toReal_le_toReal ht.ne (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  linarith

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "θ" => thetaSize c' g' f' dt'
local notation "μB" => volume.restrict (box b)
local notation "F" => forcing c' g' k' f' dt'

include H

theorem phase_eq (w : Label) (hw : w ∈ box b) :
    mean g' f' w - form (k' (Φ f' w)) (Parabolic.Graph.normal g' f' w)
      (Parabolic.Graph.normal g' f' w) = 1 - Continuity.a g' f' dt' w := by
  obtain ⟨_,_,_,D,_⟩ := GraphExtension.rotated H.chart.orthogonal H.prepared u
    H.flat H.interval H.before
  have hh := D.equation (Φ f' w) (mem_image_of_mem _ hw)
  rwa [GraphExtension.Equation,D.agreement.mean w hw,D.agreement.normal w hw,
    D.agreement.lapse w hw] at hh

theorem defect_small (hs : d^2 * ε ≤ threshold C) (w : Label) (hw : w ∈ box b) :
    8 * ‖IncomingCoefficients.A g' f' w‖ ≤ 1/2 := by
  have hi := IncomingAll.estimates H (hs.trans (threshold_mem C).2)
  have he := hi.coefficients.A_le w hw
  have hp := zero_lt_one.trans_le (IncomingAll.constant_one C)
  have hl := (le_div_iff₀ (by positivity : 0 < 16 * IncomingAll.constant C)).mp hs
  linarith only [he,hl]

theorem laplace_control (hs : d^2 * ε ≤ threshold C) (w : Label) (hw : w ∈ box b) :
    laplaceSize f' w ≤ 200000000 * F w + 1/2 * thirdSize f' w := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H.toNormalizedPrefix
  exact (laplace_bound h H.prefix he H.toNormalizedPrefix.measures (phase_eq H) hw).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (defect_small H hs w hw)
      (Real.sqrt_nonneg _)))

theorem laplace_norm (hs : d^2 * ε ≤ threshold C) :
    eLpNorm (laplaceSize f') 2 μB ≤ ENNReal.ofReal 200000000 * eLpNorm F 2 μB +
      ENNReal.ofReal (1/2) * eLpNorm (thirdSize f') 2 μB := by
  have hf := (forcing_continuous H).aestronglyMeasurable (μ := volume)
    (GraphMeasures.measurable_box b)
  have ht := (hodge H.toNormalizedPrefix).2.2.aestronglyMeasurable (μ := volume)
    (GraphMeasures.measurable_box b)
  have hh := eLpNorm_add_le (hf.const_smul (200000000:ℝ)) (ht.const_smul (1/2:ℝ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 200000000),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hh
  refine le_trans (eLpNorm_mono_ae ?_) hh
  filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
  rw [Real.norm_of_nonneg (show 0 ≤ laplaceSize f' w from Real.sqrt_nonneg _)]
  exact (laplace_control H hs w hw).trans (le_abs_self _)

theorem third_bound_l2 (hs : d^2 * ε ≤ threshold C) :
    eLpNorm (thirdSize f') 2 μB ≤ ENNReal.ofReal 400000000 * eLpNorm F 2 μB := by
  obtain ⟨he,hf,_⟩ := hodge H.toNormalizedPrefix
  have hh := laplace_norm H hs
  rw [← he] at hh
  have hb := (forcing_bound H (hs.trans (threshold_mem C).2)).trans_lt ENNReal.ofReal_lt_top
  exact (absorb hf (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb) hh).trans_eq (by
    have he' : (2:ℝ≥0∞) * ENNReal.ofReal 200000000 = ENNReal.ofReal 400000000 := by
      rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    rw [← mul_assoc,he'])

end Curvature.Initial.TrialCurvature
