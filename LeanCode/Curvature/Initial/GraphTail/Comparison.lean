import Curvature.Initial.GraphTail.Leaf

/-!
# Comparing volume and mixed powers

For `st:fd067-1:graph-tail-norms`, the common product integrand
has the area factor only. The volume integral has the additional
lapse. No extension of the chart beyond the caps is needed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.GraphTail
open Parabolic.Graph (Plane Label Field)
open Continuity (times box rho area leafSup a)

def chart (b : ℝ) (g : Field) (f dt : Label → ℝ) : Measure Label :=
  (volume.restrict (box b)).withDensity fun w => ENNReal.ofReal (a g f dt w * rho g f w)

variable {b p A : ℝ} {g : Field} {f dt u : Label → ℝ}

theorem box_measurable (b : ℝ) : MeasurableSet (box b) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem times_bound (hb : b ≤ 2) : volume (times b) ≤ 4 := by
  rw [times,Real.volume_Icc]
  exact (ENNReal.ofReal_le_ofReal (show b - (-2) ≤ 4 by linarith)).trans_eq (by norm_num)

theorem box_volume (b : ℝ) :
    volume.restrict (box b) = (volume.restrict (times b)).prod (volume : Measure Plane) :=
  (Measure.restrict_prod_eq_prod_univ _).symm

theorem mixed_eq (b : ℝ) (g : Field) (f u : Label → ℝ) (hp : 1 ≤ p) :
    mixed b g f u p ^ p = ∫⁻ s in times b, trace g f u p s ^ p := by
  rw [mixed,norm_power _ _ hp]
  rfl

theorem mixed_le {K : ℝ≥0∞} (hp : 1 ≤ p) (hb : b ≤ 2)
    (hK : ∀ s ∈ times b, trace g f u p s ^ p ≤ K) :
    ENNReal.ofReal (5/4) * mixed b g f u p ^ p ≤ 5 * K := by
  have he : mixed b g f u p ^ p ≤ K * 4 := by
    rw [mixed_eq _ _ _ _ hp]
    refine le_trans (b := ∫⁻ _ in times b, K) ?_ ?_
    · exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hK)
    rw [setLIntegral_const]
    exact mul_le_mul_right (times_bound hb) _
  refine (mul_le_mul_right he _).trans_eq ?_
  rw [mul_comm K,← mul_assoc]
  congr 1
  rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/4)]
  norm_num

theorem mixed_upper (g : Field) (f u : Label → ℝ) (hp : 1 ≤ p) (hb : b ≤ 2) :
    ENNReal.ofReal (5/4) * mixed b g f u p ^ p ≤
      5 * leafSup b g f (ENNReal.ofReal p) u ^ p := by
  apply mixed_le hp hb
  intro s hs
  exact ENNReal.rpow_le_rpow (le_iSup₂_of_le s hs le_rfl) (zero_le_one.trans hp)

namespace Decay
variable (h : Decay b u A) (hr : ContinuousOn (rho g f) (box b))
    (hr' : ∀ w ∈ box b, rho g f w ≤ 4) (ha : ContinuousOn (a g f dt) (box b))
    (ha' : ∀ w ∈ box b, 3/4 ≤ a g f dt w ∧ a g f dt w ≤ 5/4) (hp : 1 ≤ p)

include h hr hp

theorem mixed_product :
    mixed b g f u p ^ p = ∫⁻ w in box b, ENNReal.ofReal (mass g f u p w) := by
  have hm := ((h.mass_continuous hr hp).aemeasurable (μ := volume)
    (box_measurable b)).ennreal_ofReal
  rw [box_volume] at hm
  rw [mixed_eq _ _ _ _ hp,box_volume,lintegral_prod _ hm]
  exact lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ hs =>
    h.trace_power hr hp hs)

include ha ha'

theorem volume_product :
    eLpNorm u (ENNReal.ofReal p) (chart b g f dt) ^ p =
      ∫⁻ w in box b, ENNReal.ofReal (a g f dt w) * ENNReal.ofReal (mass g f u p w) := by
  have hm := ((ha.mul hr).aemeasurable (μ := volume) (box_measurable b)).ennreal_ofReal
  simp only [Pi.mul_apply] at hm
  have hu := (h.cont.aemeasurable (μ := volume) (box_measurable b)).enorm.pow_const p
  rw [norm_power _ _ hp,chart,lintegral_withDensity_eq_lintegral_mul₀ hm hu]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (box_measurable b)] with w hw
  rw [Pi.mul_apply,mass_eq g f u hp,ENNReal.ofReal_mul
    ((by norm_num : (0:ℝ) ≤ 3/4).trans (ha' w hw).1),mul_assoc]

theorem compare :
    ENNReal.ofReal (3/4) * mixed b g f u p ^ p ≤
      eLpNorm u (ENNReal.ofReal p) (chart b g f dt) ^ p ∧
    eLpNorm u (ENNReal.ofReal p) (chart b g f dt) ^ p ≤
      ENNReal.ofReal (5/4) * mixed b g f u p ^ p := by
  rw [h.volume_product hr ha ha' hp,h.mixed_product hr hp,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal (5/4)) _ ENNReal.ofReal_ne_top]
  constructor
  · exact lintegral_mono_ae ((ae_restrict_mem (box_measurable b)).mono
      fun w hw => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ha' w hw).1) _)
  · exact lintegral_mono_ae ((ae_restrict_mem (box_measurable b)).mono
      fun w hw => mul_le_mul_left (ENNReal.ofReal_le_ofReal (ha' w hw).2) _)

include hr' in
theorem volume_bound (hb : b ≤ 2) :
    eLpNorm u (ENNReal.ofReal p) (chart b g f dt) ≤ ENNReal.ofReal (C p * A) := by
  apply (ENNReal.rpow_le_rpow_iff (zero_lt_one.trans_le hp)).mp
  refine (h.compare hr ha ha' hp).2.trans ((mixed_le hp hb
    (fun s hs => h.leaf_bound hr hr' hp hs)).trans_eq ?_)
  rw [cost_power hp h.nonneg,show (5:ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]
  congr 1
  ring

end Decay
end Curvature.Initial.GraphTail
