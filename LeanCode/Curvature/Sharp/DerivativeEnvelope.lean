import Curvature.Sharp.DerivativeEnvelope.Time

/-!
# The derivative envelope and both time boundaries

Lemma `sc:sharp:derivative-envelope`. When the differentiated
index is larger, move the derivative to the other factor and retain
both boundary products. The coefficient is independent of the time
window, the input fields and all three frequency indices.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.DerivativeEnvelope

open ProductEnvelope (Plane constant)
open Fourier.ProductL2 (slice slice_square)
open Fourier.TimeSlices (length interval_eq)

variable {T t : ℝ} (C : Cutoff) (k l m : ℕ) (u w : Energy T ℂ)

def rate := ENNReal.ofReal (constant 1) * envelopeKernel ((k:ℤ)-l) * envelopeKernel ((k:ℤ)-m)

theorem rate_finite : rate k l m < ⊤ := by
  rw [rate,envelopeKernel_apply,envelopeKernel_apply]
  finiteness

theorem B_bound (v z : Plane) :
    ‖B C k l m v z‖ₑ ≤ rate k l m *
      (ENNReal.ofReal (scale l ^ (1/2:ℝ)) * ‖project C l v‖ₑ) *
      (ENNReal.ofReal (scale m ^ (1/2:ℝ)) * ‖project C m z‖ₑ) :=
  ProductEnvelope.localized C le_rfl (project_localized C l v) (project_localized C m z) k

theorem boundary (ht : t ∈ Icc 0 T) :
    ‖B C k l m (u.value t) (w.value t)‖ₑ ≤ rate k l m * u.N C l * w.N C m :=
  (B_bound C k l m _ _).trans
    (mul_le_mul' (mul_le_mul_right (u.trace_le C l ht) _) (w.trace_le C m ht))

theorem holder {f g : ℝ → Plane} (hf : MemLp f 2 (time T)) (hg : MemLp g 2 (time T)) :
    (∫⁻ s, ‖f s‖ₑ * ‖g s‖ₑ ∂time T) ≤ eLpNorm f 2 (time T) * eLpNorm g 2 (time T) := by
  have he (v : ℝ → Plane) :
      (∫⁻ s, ‖v s‖ₑ ^ 2 ∂time T) ^ (1/2:ℝ) = eLpNorm v 2 (time T) := by
    rw [← slice_square,one_div,← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero]
  simpa only [Pi.mul_apply,ENNReal.rpow_two,he] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq (time T) Real.HolderConjugate.two_two hf.1.enorm hg.1.enorm

theorem low (hlm : l ≤ m) (ht : t ∈ Icc 0 T) :
    ‖P C k l m u w t‖ₑ ≤ rate k l m * u.N C l * w.N C m := by
  have hs : length 0 t ≤ time T := by
    rw [time_open]
    exact Measure.restrict_mono_set _ (Ioo_subset_Ioo_right ht.2)
  have he : ENNReal.ofReal (scale l ^ (1/2:ℝ)) * ENNReal.ofReal (scale m ^ (1/2:ℝ)) ≤
      ENNReal.ofReal (scale m) := by
    rw [← ProductEnvelope.scale_half_sq m,sq]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
      (scale_pos _).le (scale_mono hlm) (by norm_num))) _
  let a := rate k l m * ENNReal.ofReal (scale m)
  have hb (s : ℝ) : ‖B C k l m (slice volume u.dt s) (w.value s)‖ₑ ≤
      a * (‖u.bandDt C l s‖ₑ * ‖w.bandValue C m s‖ₑ) := by
    refine (B_bound C k l m _ _).trans ?_
    unfold a
    refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right he _) _)
    unfold Energy.bandDt Energy.bandValue
    exact le_of_eq (by ring)
  rw [P,interval_eq ht.1]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono' hs
    (show _ ≤ _ from hb)).trans ?_)
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (rate_finite k l m).ne ENNReal.ofReal_ne_top)]
  refine (mul_le_mul_right (holder (u.bandDt_mem C l) (w.bandValue_mem C m)) _).trans ?_
  refine le_trans ?_ (mul_le_mul' (mul_le_mul_right (u.dSize_le C l) _) (w.spatialSize_le C m))
  unfold Energy.dSize Energy.spatialSize
  exact le_of_eq (by ring)

theorem pointwise (ht : t ∈ Icc 0 T) :
    ‖P C k l m u w t‖ₑ ≤ 3 * rate k l m * u.N C l * w.N C m := by
  let A := rate k l m * u.N C l * w.N C m
  have he : 3 * rate k l m * u.N C l * w.N C m = A + A + A := by unfold A; ring
  rw [he]
  rcases le_total l m with hlm|hml
  · exact (low C k l m u w hlm ht).trans (le_self_add.trans le_self_add)
  have h := low C k m l w u hml ht
  have hh : ‖P C k m l w u t‖ₑ ≤ A := h.trans_eq (by unfold A rate; ring)
  rw [eq_sub_of_add_eq (integration_by_parts C k l m u w ht)]
  exact enorm_sub_le.trans (add_le_add (enorm_sub_le.trans
    (add_le_add (boundary C k l m u w ht)
      (boundary C k l m u w (left_mem_Icc.mpr u.pos.le)))) hh)

theorem derivative_envelope :
    ‖path C k l m u w‖ₑ ≤ 3 * rate k l m * u.N C l * w.N C m := by
  rw [ContinuousMap.enorm_eq_iSup_enorm]
  exact iSup_le fun t => pointwise C k l m u w t.property

end Curvature.Sharp.DerivativeEnvelope
