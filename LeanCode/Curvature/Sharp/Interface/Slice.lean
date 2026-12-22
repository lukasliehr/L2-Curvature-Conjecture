import Curvature.Sharp.Interface.Basic

/-!
# Admissible slices and the zero convention

These constructions first concern a particular version of the
joint field. The geometric pivot and the fixed list space are
related by the bounded frame component equivalence at each time.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Sharp.Interface

open Frame (Leaf ListSpace leaf_two)
open Heat.Parameter (Time completed Lists)
open Fourier.ProductL2 (slice slice_square coe_slice slice_zero)

variable {T K : ℝ} {p q : ℕ} (L : Time T → Leaf K) (F : Field T p q)

def admissible (t : Time T) : Prop :=
  MemLp (fun x => entries L F (t,x)) 2 (L t).P.μ

def lists (t : Time T) : Lists (p+q) := slice volume (entries L F) t

def input (t : Time T) : (L t).Pivot (p+q) := ((L t).read (p+q)).symm (lists L F t)

theorem read_input (t : Time T) : (L t).read (p+q) (input L F t) = lists L F t :=
  ((L t).read (p+q)).apply_symm_apply _

theorem admissible_iff (t : Time T) :
    admissible L F t ↔ MemLp (fun x => entries L F (t,x)) 2 volume := by
  obtain ⟨hl,hu⟩ := leaf_two (L t).P (fun x => entries L F (t,x))
  exact ⟨fun h => ⟨h.1.mono_ac (L t).P.volume_ac,
    hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩,
    fun h => ⟨h.1.mono_ac (withDensity_absolutelyContinuous _ _),
      hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩⟩

theorem lists_ae {t : Time T} (h : admissible L F t) :
    ⇑(lists L F t) =ᵐ[volume] fun x => entries L F (t,x) :=
  coe_slice ((admissible_iff L F t).mp h)

theorem input_ae {t : Time T} (h : admissible L F t) :
    ⇑(input L F t) =ᵐ[(L t).P.μ] fun x => entries L F (t,x) :=
  ((L t).unread_ae _ _).trans ((L t).P.ae_iff.mpr (lists_ae L F h))

theorem input_norm {t : Time T} (h : admissible L F t) :
    ‖input L F t‖ₑ = (L t).size (fun x => F (t,x)) := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (input_ae L F h),(L t).size_list]
  rfl

theorem input_tensor {t : Time T} (h : admissible L F t) :
    (L t).tensor p q (input L F t) =ᵐ[(L t).P.μ] fun x => F (t,x) := by
  filter_upwards [input_ae L F h] with x hx
  rw [Frame.Leaf.tensor,hx,entries]
  exact (Frame.components _ _ _).symm_apply_apply _

theorem lists_zero {t : Time T} (h : ¬ admissible L F t) : lists L F t = 0 :=
  slice_zero (mt (admissible_iff L F t).mpr h)

theorem input_zero {t : Time T} (h : ¬ admissible L F t) : input L F t = 0 := by
  rw [input,lists_zero L F h,map_zero]

variable {L F}

namespace Joint
variable (hL : Joint L) (hF : Borel F)
include hL hF

theorem area_measurable :
    Measurable (fun t => (L t).size (fun x => F (t,x)) ^ 2) := by
  let R (z : Time T × X) := ENNReal.ofReal ((L z.1).P.ρ z.2)
  let W (z : Time T × X) := ‖entries L F z‖ₑ ^ 2
  have hm : Measurable W := (hL.measurable_entries hF).enorm.pow_const _
  have hr : Measurable R := hL.density.measurable.ennreal_ofReal
  have he (t : Time T) : (L t).size (fun x => F (t,x)) ^ 2 = ∫⁻ x, (R * W) (t,x) := by
    rw [(L t).size_list,slice_square]
    exact lintegral_withDensity_eq_lintegral_mul volume (g := fun x => W (t,x))
      (L t).P.density_smooth.continuous.measurable.ennreal_ofReal
      (hm.comp measurable_prodMk_left)
  simp_rw [he]
  exact (hr.mul hm).lintegral_prod_right'

theorem size_iff (t : Time T) :
    admissible L F t ↔ (L t).size (fun x => F (t,x)) < ⊤ := by
  have hm : Measurable (fun x => entries L F (t,x)) :=
    (hL.measurable_entries hF).comp (measurable_const.prodMk measurable_id)
  rw [(L t).size_list]
  exact ⟨fun h => h.2,fun h => ⟨hm.aestronglyMeasurable,h⟩⟩

theorem good : MeasurableSet {t | admissible L F t} := by
  simp_rw [admissible_iff]
  exact Fourier.ProductL2.measurable_good volume (hL.measurable_entries hF).stronglyMeasurable

theorem measurable_lists : StronglyMeasurable (lists L F) := by
  letI : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
    (Fourier.separable_euclidean_L2 2 ℝ).1
  exact Fourier.ProductL2.measurable_slice (ν := volume) (hL.measurable_entries hF)

theorem completed_lists : StronglyMeasurable[completed T] (lists L F) :=
  (hL.measurable_lists hF).mono (completed_le T)

end Joint
end Curvature.Sharp.Interface
