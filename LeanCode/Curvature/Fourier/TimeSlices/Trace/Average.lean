import Curvature.Fourier.TimeSlices.Trace.Form
import Curvature.Measure.Holder

/-!
# Time averaging of the truncated quadratic form

A single increment estimate works at every time. Averaging uses
the open interval, whose endpoints have zero measure.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Distributions Real RealInnerProductSpace
noncomputable section

namespace Curvature.Fourier.TimeSlices.Trace
open Sobolev (L2Class Hs Domain weight weight_pos)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
attribute [local instance 50] InnerProductSpace.complexToReal

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {T : ℝ} {v w : ℝ → L2Class d E} {u : ℝ → Hs 1 d E}

def rhs (T : ℝ) (u : ℝ → Hs 1 d E) (w : ℝ → L2Class d E) :=
  T⁻¹ * (eLpNorm u 2 (length 0 T)).toReal ^ 2 +
    2 * (eLpNorm u 2 (length 0 T)).toReal * (eLpNorm w 2 (length 0 T)).toReal

theorem increment (hv : ContinuousOn v (Icc 0 T))
    (hu : MemLp u 2 (length 0 T)) (hw : MemLp w 2 (length 0 T))
    (he : ∀ᵐ r ∂length 0 T, Hs.physical zero_le_one (u r) = v r)
    (hp : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ r in (0:ℝ)..t, w r)
    (m : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    form m (v 0) (v 0) ≤ form m (v t) (v t) +
      2 * (eLpNorm u 2 (length 0 T)).toReal * (eLpNorm w 2 (length 0 T)).toReal := by
  have hs : length 0 t ≤ length 0 T := Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2)
  have hi := (hw.mono_measure hs).integrable (by norm_num)
  have hh := Heat.time_product (form m) ht.1 hi (hv.mono (Icc_subset_Icc_right ht.2))
    (fun s h => hp s (Icc_subset_Icc_right ht.2 h))
  have hz : (fun r => form m (w r) (v r)) = (fun r => form m (v r) (w r)) :=
    funext fun _ => symmetric ..
  rw [hz,interval_eq ht.1] at hh
  have hb : |∫ r, form m (v r) (w r) ∂length 0 t| ≤
      (eLpNorm u 2 (length 0 T)).toReal * (eLpNorm w 2 (length 0 T)).toReal := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [← Real.enorm_eq_ofReal_abs,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hu.2.ne,ENNReal.ofReal_toReal hw.2.ne]
    refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono' hs le_rfl).trans ?_)
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) hu.1 hw.1 zero_le_one ?_).trans_eq
      (by rw [ENNReal.ofReal_one,one_mul])
    filter_upwards [he] with r hr
    rw [Real.norm_eq_abs,one_mul,← hr]
    exact form_bound ..
  linarith [(abs_le.mp hb).1]

theorem average (hT : 0 < T) (hv : ContinuousOn v (Icc 0 T))
    (hu : MemLp u 2 (length 0 T)) (hw : MemLp w 2 (length 0 T))
    (he : ∀ᵐ r ∂length 0 T, Hs.physical zero_le_one (u r) = v r)
    (hd : WeakTime 0 T v w) (m : ℕ) : form m (v 0) (v 0) ≤ rhs T u w := by
  have hv' : Integrable v (length 0 T) :=
    (hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  obtain ⟨V,hV⟩ := representative hT hv' (hw.integrable (by norm_num)) hd
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : v t = v 0 + ∫ r in (0:ℝ)..t, w r := by
    have hh := hV.unique hT hv EventuallyEq.rfl
    rw [← hh ht,← hh (left_mem_Icc.mpr hT.le)]
    exact hV.formula ht
  let c := 2 * (eLpNorm u 2 (length 0 T)).toReal * (eLpNorm w 2 (length 0 T)).toReal
  have ha : ∀ᵐ t ∂length 0 T, form m (v 0) (v 0) - c ≤ ‖u t‖^2 := by
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with t ht ht'
    refine (sub_le_iff_le_add.mpr (increment hv hu hw he hp m (Ioo_subset_Icc_self ht'))).trans ?_
    rw [← ht,sq]
    exact (le_abs_self _).trans ((form_bound ..).trans
      (mul_le_mul_of_nonneg_left (Hs.physical_norm_le _ _) (norm_nonneg _)))
  have hb := integral_mono_ae (integrable_const _) (memLp_two_iff_integrable_sq_norm hu.1 |>.mp hu) ha
  have hsq : (eLpNorm u 2 (length 0 T)).toReal ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂length 0 T := by
    rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness), ENNReal.toReal_ofNat]
    simp_rw [Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity)]
    simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (x := ∫ t, ‖u t‖ ^ 2 ∂length 0 T) (n := 2) (by positivity) (by decide)
  rw [integral_const,Measure.real,length,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
    ENNReal.toReal_ofReal hT.le,smul_eq_mul,← hsq] at hb
  exact sub_le_iff_le_add.mp ((le_inv_mul_iff₀ hT).mpr hb)

end Curvature.Fourier.TimeSlices.Trace
