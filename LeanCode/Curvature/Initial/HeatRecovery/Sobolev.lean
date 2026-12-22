import Curvature.Initial.HeatRecovery.Regularity

/-!
# Plane norms from the order-zero heat estimate

For `st:fd067-2:heat-q`, identify the horizontal zeroth order
with the actual L² representative. A Cartesian derivative costs
one Fourier order. Integration in time at the same exponent
gives the norm in the unweighted product measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Label Plane)
open StripParabolic (space cast cast_data level slab mixed top path_rep Controlled)
open MeasurableScale (Data)
open Continuity (times box)
open ForcedStrip.Norms (size)

private theorem square {Y Z : Type*} [MeasurableSpace Y] [ENorm Z] (μ : Measure Y) (v : Y → Z) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ y, ‖v y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

variable {b s : ℝ} {p : Label → ℝ} (hp : Data b p)

include hp

theorem level_zero (hs : s ∈ times b) :
    level 0 (cast p) s = eLpNorm (fun y => p (s,y)) 2 volume := by
  have hc : Continuous (slab (cast p) s) := ((cast_data hp).slice_smooth [] hs).continuous
  rw [level,ForcedStrip.Norms.size_zero hc.aestronglyMeasurable]
  exact eLpNorm_congr_norm_ae (.of_forall fun y => Complex.norm_real _)

theorem mixed_zero : mixed b 0 (cast p) = eLpNorm p 2 (volume.restrict (box b)) := by
  have hm := hp.smooth.continuousOn.aestronglyMeasurable (μ := volume)
    (MeasurableScale.box_measurable b)
  rw [MeasurableScale.box_product] at hm ⊢
  apply (ENNReal.pow_right_strictMono (by decide : (2:ℕ) ≠ 0)).injective
  dsimp only
  rw [mixed,square,square,lintegral_prod _ (hm.enorm.pow_const (2:ℕ))]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-2:ℝ)) (b := b))]
    with s hs
  rw [enorm_eq_self,level_zero hp hs,square]

theorem level_derivative (hs : s ∈ times b) (i : Fin 2) {r : ℝ} (hr : r ≤ 3) :
    level (r-1) (cast (space i p)) s ≤ level r (cast p) s := by
  have hs' := (path_rep (cast_data hp) hs).lower hr
  have hd := (Controlled.exact_norm hs').derivative
    ((cast_data hp).slice_smooth [] hs) i rfl
  obtain ⟨v,hv,he⟩ := hd
  rw [show Horizontal.FourierDerivative.part i (slab (cast p) s) =
    slab (cast (space i p)) s from funext (StripParabolic.part_cast hp hs i)] at hv
  rw [level,level,hv.size_eq,hs'.size_eq]
  exact enorm_le_iff_norm_le.mpr he

theorem value_on_slice (hs : s ∈ times b) :
    eLpNorm (fun y => p (s,y)) 2 volume ≤ top b 1 (cast p) := by
  rw [← level_zero hp hs]
  exact (ForcedStrip.Norms.lower_le zero_le_one _).trans (le_iSup₂_of_le s hs le_rfl)

theorem partial_on_slice (hs : s ∈ times b) (i : Fin 2) :
    eLpNorm (fun y => space i p (s,y)) 2 volume ≤ top b 1 (cast p) := by
  have he := level_derivative hp hs i (by norm_num : (1:ℝ) ≤ 3)
  rw [sub_self,level_zero (StripParabolic.space_data hp i) hs] at he
  exact he.trans (le_iSup₂_of_le s hs le_rfl)

theorem ordered (i j : Fin 2) :
    eLpNorm (space i (space j p)) 2 (volume.restrict (box b)) ≤ mixed b 2 (cast p) := by
  have hj := StripParabolic.space_data hp j
  rw [← mixed_zero (StripParabolic.space_data hj i)]
  unfold mixed
  refine eLpNorm_mono_enorm_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (-2:ℝ)) (b := b))]
    with s hs
  have h₁ := level_derivative hj hs i (by norm_num : (1:ℝ) ≤ 3)
  have h₂ := level_derivative hp hs j (by norm_num : (2:ℝ) ≤ 3)
  rw [sub_self] at h₁
  rw [show (2:ℝ)-1 = 1 by norm_num] at h₂
  exact h₁.trans h₂

end Curvature.Initial.HeatRecovery
