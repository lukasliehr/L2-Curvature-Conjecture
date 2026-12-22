import Curvature.Initial.TrialCurvature.Absorb
import Curvature.Initial.TrialCurvature.Point

/-!
# Curvature and the improved derivative on a trial prefix

Lemma `st:fd067-2:curvature`. The plane estimate is obtained by
differentiating the height equation and applying Hodge to the two
Hessian columns. Both norms below use the original strip volume.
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


private theorem from_box (m : GraphMeasures.Data b g f dt) (h : Prefix b f dt)
    {v : Label → ℝ} (hc : ContinuousOn v (box b)) :
    bulk b g f 2 v ≤ ENNReal.ofReal 8 * eLpNorm v 2 (volume.restrict (box b)) := by
  let V := v ∘ labels (times b) f
  have he : ContinuousOn V (region b f) :=
    hc.comp h.continuous_inverse (fun _ hx => Parabolic.Graph.labels_mem hx)
  have he' : v =ᵐ[volume.restrict (box b)] V ∘ Φ f := by
    filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box b)] with w hw
    simp only [V,Function.comp_apply,h.inverse hw]
  rw [eLpNorm_congr_ae he',ENNReal.ofReal_ofNat]
  exact FirstOrder.product_upper m he (by norm_num)

private theorem bulk_control (h : Prefix b f dt) {v u : Label → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ∀ w ∈ box b, |u w| ≤ a * v w) :
    bulk b g f 2 u ≤ ENNReal.ofReal a * bulk b g f 2 v := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  filter_upwards [ae_restrict_mem h.closed_region.measurableSet] with x hx
  have hw := Parabolic.Graph.labels_mem hx
  exact (hu _ hw).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha)

def constant (C : ℝ) :=
  max (145 * gaussCost C) (10000000000 * 8 * (400000000+1) * forcingCost C)

theorem constant_one (C : ℝ) : 1 ≤ constant C :=
  le_max_of_le_left (by linarith only [gaussCost_one C])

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

theorem gauss_norm (hs : d^2 * ε ≤ threshold C) :
    bulk b g' f' 2 (Continuity.gauss g' f') ≤
      ENNReal.ofReal (constant C * ((1+d^4*ε)*ε)) := by
  obtain ⟨_,_,_,h,_⟩ := PrefixTilt.extension H.toNormalizedPrefix
  have ht := bulk_control (g := g') H.prefix (by norm_num : (0:ℝ) ≤ 145)
    (fun _ hw => gauss_le h H.prefix H.toNormalizedPrefix.measures hw)
  refine ht.trans ((mul_le_mul_right (gauss_bound H (hs.trans (threshold_mem C).2)) _).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 145),← mul_assoc]
  have he := H.positive
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem derivative_norm (hs : d^2 * ε ≤ threshold C) :
    bulk b g' f' 2 (thetaLength c' g' f' dt') ≤
      ENNReal.ofReal (constant C * ((d+d^4*ε)*ε)) := by
  obtain ⟨_,_,_,h,he⟩ := PrefixTilt.extension H.toNormalizedPrefix
  have hθ (w : Label) (hw : w ∈ box b) :
      |thetaLength c' g' f' dt' w| ≤ 10000000000 * (thirdSize f' + F) w := by
    rw [abs_of_nonneg (show 0 ≤ thetaLength c' g' f' dt' w from Real.sqrt_nonneg _)]
    exact shape_point h H.prefix he H.toNormalizedPrefix.measures hw
  have ht := (hodge H.toNormalizedPrefix).2.2
  have hf := forcing_continuous H
  have hb : eLpNorm (thirdSize f' + F) 2 μB ≤
      ENNReal.ofReal (400000000+1) * eLpNorm F 2 μB := by
    refine (eLpNorm_add_le (ht.aestronglyMeasurable (GraphMeasures.measurable_box b))
      (hf.aestronglyMeasurable (GraphMeasures.measurable_box b)) (by norm_num)).trans
        ((add_le_add (third_bound_l2 H hs) le_rfl).trans_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by norm_num),ENNReal.ofReal_one,add_mul,one_mul]
  have hv := from_box H.toNormalizedPrefix.measures H.prefix (ht.add hf)
  have ha := (bulk_control (g := g') H.prefix (by norm_num) hθ).trans
    (mul_le_mul_right (hv.trans (mul_le_mul_right (hb.trans (mul_le_mul_right
      (forcing_bound H (hs.trans (threshold_mem C).2)) _)) _)) _)
  refine ha.trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 400000000+1),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10000000000)]
  have he' := H.positive
  have hd := zero_lt_two.trans_le H.size
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (10000000000 * 8 * (400000000+1) * forcingCost C) * ((d+d^4*ε)*ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem estimates (hs : d^2 * ε ≤ threshold C) :
    bulk b g' f' 2 (Continuity.gauss g' f') ≤
      ENNReal.ofReal (constant C * ((1+d^4*ε)*ε)) ∧
    bulk b g' f' 2 (thetaLength c' g' f' dt') ≤
      ENNReal.ofReal (constant C * ((d+d^4*ε)*ε)) :=
  ⟨gauss_norm H hs,derivative_norm H hs⟩

omit H in
theorem curvature (C₀ : ℝ) (_h : 1 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ τ ∈ Ioc (0:ℝ) 1,
      ∀ {ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
        {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
        (H : TrialPrefix C₀ ε g k Q u b d), d^2 * ε ≤ τ →
        bulk b (rotate Q g) u.solution.f 2 (Continuity.gauss (rotate Q g) u.solution.f) ≤
          ENNReal.ofReal (K * ((1+d^4*ε)*ε)) ∧
        bulk b (rotate Q g) u.solution.f 2
          (thetaLength H.prefix.cap (rotate Q g) u.solution.f u.solution.dt) ≤
          ENNReal.ofReal (K * ((d+d^4*ε)*ε)) :=
  ⟨constant C₀,constant_one _,threshold C₀,threshold_mem _,fun H hs => estimates H hs⟩

end Curvature.Initial.TrialCurvature
