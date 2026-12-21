import Curvature.Fourier.TimeSlices.Representative
import Curvature.Fourier.ProductL2
import Curvature.Sobolev.Gradient

/-!
# Classical slices at every time

For `st:initial-dyadic:trace`, first use the product representatives
to integrate the time derivative along almost every spatial line.
One good slice determines the integration constant. The fundamental
theorem then identifies the continuous L² path on every slice.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Domain)
open Fourier.TimeSlices (length Represents interval_eq interval_integrable primitive primitive_continuous)
open Fourier.ProductL2 (toSlices represents norm_toSlices)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev X := Domain 2
abbrev slab (a b : ℝ) : Measure (ℝ × X) := (length a b).prod volume

variable {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f g : ℝ × X → E}

theorem size_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} {u : A → E}
    (hu : MemLp u 2 μ) :
    (eLpNorm u 2 μ).toReal ^ 2 = ∫ r, ‖u r‖^2 ∂μ := by
  rw [hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ r, ‖u r‖ ^ 2 ∂μ) (n := 2) (by positivity) (by decide)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance sep : SeparableSpace (Lp ℝ 2 (volume : Measure X)) :=
  (Fourier.separable_euclidean_L2 2 ℝ).1

theorem slices (hf : MemLp f 2 (slab a b)) :
    ∃ v : ℝ → L2Class 2 E, MemLp v 2 (length a b) ∧
      (∀ᵐ t ∂length a b, ⇑(v t) =ᵐ[volume] fun y => f (t,y)) ∧
      (∫ t, ‖v t‖^2 ∂length a b) = (eLpNorm f 2 (slab a b)).toReal^2 := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let u := hf.toLp _
  let v := toSlices (ν := (volume : Measure X)) (μ := length a b) u
  refine ⟨v,Lp.memLp v,?_,?_⟩
  · filter_upwards [represents u,Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp] with t ht he
    exact ht.symm.trans he
  rw [← size_sq (Lp.memLp v),← Lp.norm_def]
  exact congrArg (· ^ 2) ((norm_toSlices u).trans (Lp.norm_toLp _ hf))

theorem primitive_value (hg : MemLp g 2 (slab a b)) {w : ℝ → L2Class 2 E}
    (hw : Integrable w (length a b))
    (he : ∀ᵐ t ∂length a b, ⇑(w t) =ᵐ[volume] fun y => g (t,y))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ y ∂volume, IntervalIntegrable (fun r => g (r,y)) volume a t ∧
      primitive a w t y = ∫ r in a..t, g (r,y) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let u := hg.toLp _
  have hi : length a t ≤ length a b := Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2)
  have hc : ∀ᵐ r ∂length a t, (fun y => u (r,y)) =ᵐ[volume] w r := by
    apply Eventually.filter_mono (ae_mono hi)
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hg.coeFn_toLp,he] with r hr hs
    exact hr.trans hs.symm
  obtain ⟨hu,_,hu'⟩ := Fourier.TimeSlices.integrate_joint (hw.mono_measure hi)
    (Lp.stronglyMeasurable u) hc
  have hr : ∀ᵐ y ∂volume, (fun r => u (r,y)) =ᵐ[length a b] fun r => g (r,y) :=
    Measure.ae_ae_eq_curry_of_prod ((Measure.measurePreserving_swap (μ := volume)
      (ν := length a b)).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)
  filter_upwards [hr,hu,hu'] with y hy hy' hy''
  have hs := hy.filter_mono (ae_mono hi)
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr (hy'.congr hs)
  rw [primitive,interval_eq ht.1,interval_eq ht.1]
  exact hy''.symm.trans (integral_congr_ae hs)

theorem classical_path (hab : a < b) (hf : MemLp f 2 (slab a b)) (hg : MemLp g 2 (slab a b))
    (hc : ∀ y, ContinuousOn (fun t => f (t,y)) (Icc a b))
    (hd : ∀ y, ∀ t ∈ Ioo a b, HasDerivAt (fun r => f (r,y)) (g (t,y)) t) :
    ∃ v w : ℝ → L2Class 2 E, Represents a b v w v ∧
      (∀ t ∈ Icc a b, ⇑(v t) =ᵐ[volume] fun y => f (t,y)) ∧
      MemLp v 2 (length a b) ∧ MemLp w 2 (length a b) ∧
      (∫ t, ‖v t‖^2 ∂length a b) = (eLpNorm f 2 (slab a b)).toReal^2 ∧
      (∫ t, ‖w t‖^2 ∂length a b) = (eLpNorm g 2 (slab a b)).toReal^2 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u,hu,hu',hu''⟩ := slices hf
  obtain ⟨w,hw,hw',hw''⟩ := slices hg
  have hi := hw.integrable (by norm_num)
  have hincr (t : ℝ) (ht : t ∈ Icc a b) :
      ∀ᵐ y ∂volume, primitive a w t y = f (t,y) - f (a,y) := by
    filter_upwards [primitive_value hg hi hw' ht] with y hy
    exact hy.2.trans (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((hc y).mono (Icc_subset_Icc_right ht.2))
      (fun r hr => (hd y r (Ioo_subset_Ioo_right ht.2 hr)).hasDerivWithinAt) hy.1)
  haveI : NeZero (length a b) := by
    constructor
    rw [length,Ne,Measure.restrict_eq_zero,Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨s,hs,hs'⟩ := (hu'.and (ae_restrict_mem measurableSet_Ioo)).exists
  let c := u s - primitive a w s
  let v (t : ℝ) := c + primitive a w t
  have hv (t : ℝ) (ht : t ∈ Icc a b) : ⇑(v t) =ᵐ[volume] fun y => f (t,y) := by
    filter_upwards [hs,hincr s (Ioo_subset_Icc_self hs'),hincr t ht,
      Lp.coeFn_sub (u s) (primitive a w s),Lp.coeFn_add c (primitive a w t)] with y h₁ h₂ h₃ h₄ h₅
    rw [show v t = c + primitive a w t from rfl,h₅,Pi.add_apply,show c = u s - primitive a w s from rfl,h₄,
      Pi.sub_apply,h₁,h₂,h₃]
    abel
  have he : u =ᵐ[length a b] v := by
    filter_upwards [hu',ae_restrict_mem measurableSet_Ioo] with t ht ht'
    exact Lp.ext (ht.trans (hv t (Ioo_subset_Icc_self ht')).symm)
  refine ⟨v,w,⟨continuousOn_const.add (primitive_continuous hab.le hi),EventuallyEq.rfl,?_⟩,
    hv,hu.ae_eq he,hw,?_,hw''⟩
  · intro r hr t ht
    unfold v primitive
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (interval_integrable hi (left_mem_Icc.mpr hab.le) ht)
      (interval_integrable hi (left_mem_Icc.mpr hab.le) hr)
  exact (integral_congr_ae (he.mono fun _ h => congrArg (fun z => ‖z‖^2) h)).symm.trans hu''

end Curvature.Initial.ProductTrace
