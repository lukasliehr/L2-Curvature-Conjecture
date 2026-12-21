import Curvature.Initial.ProductTrace.Continuity

/-!
# The time variation of the truncated norm

In `st:initial-dyadic:trace`, the total squared energy bounds the
variation on every subinterval independently of the truncation.
Averaging works with the original interval for every target time.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Initial.ProductTrace
open Sobolev (L2Class Hs)
open Fourier.TimeSlices (length Represents interval_eq interval_integrable primitive primitive_continuous)
open Fourier.TimeSlices.Trace (form form_bound symmetric member)
attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {a b s t : ℝ} {v w : ℝ → L2Class 2 E} {q : ℝ → ℝ}

structure Energy (a b : ℝ) (v w : ℝ → L2Class 2 E) (q : ℝ → ℝ) : Prop where
  path : Represents a b v w v
  time : Integrable w (length a b)
  finite : Integrable q (length a b)
  order : ∀ᵐ r ∂length a b, ∃ u : Hs 1 2 E,
    Hs.physical zero_le_one u = v r ∧ ‖u‖^2 + ‖w r‖^2 = q r

namespace Energy
variable (h : Energy a b v w q)
include h

theorem nonneg : 0 ≤ᵐ[length a b] q := by
  filter_upwards [h.order] with r hr
  obtain ⟨_,_,he⟩ := hr
  change 0 ≤ q r
  rw [← he]
  positivity

theorem variation (m : ℕ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |form m (v t) (v t) - form m (v s) (v s)| ≤ ∫ r, q r ∂length s t := by
  have hi : length s t ≤ length a b :=
    Measure.restrict_mono_set _ (Ioo_subset_Ioo hs.1 ht.2)
  have hc := h.path.continuous.mono (Icc_subset_Icc hs.1 ht.2)
  have hw := h.time.mono_measure hi
  have hp (r : ℝ) (hr : r ∈ Icc s t) : v r = v s + ∫ u in s..r, w u :=
    eq_add_of_sub_eq' (h.path.increment s hs r (Icc_subset_Icc hs.1 ht.2 hr))
  have he := Heat.time_product (form m) hst hw hc hp
  have hz : (fun r => form m (w r) (v r)) = (fun r => form m (v r) (w r)) :=
    funext fun _ => symmetric ..
  rw [he,← hz,interval_eq hst,← integral_add (Heat.time_test_integrable (form m) hw hc)
    (Heat.time_test_integrable (form m) hw hc)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((Heat.time_test_integrable (form m) hw hc).add
      (Heat.time_test_integrable (form m) hw hc)).abs (h.finite.mono_measure hi) ?_)
  filter_upwards [h.order.filter_mono (ae_mono hi)] with r hr
  obtain ⟨u,hu,hq⟩ := hr
  rw [symmetric m (w r) (v r),← hu,← hq,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [form_bound m u (w r),sq_nonneg (‖u‖ - ‖w r‖)]

theorem increment (m : ℕ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |form m (v t) (v t) - form m (v s) (v s)| ≤ |primitive a q t - primitive a q s| ∧
    |form m (v t) (v t) - form m (v s) (v s)| ≤ ∫ r, q r ∂length a b := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm,abs_sub_comm (primitive a q t)]
    exact this ht hs (le_of_not_ge hst)
  have he := h.variation m hs ht hst
  constructor
  · have ha : a ∈ Icc a b := left_mem_Icc.mpr (hs.1.trans hs.2)
    rw [primitive,primitive,intervalIntegral.integral_interval_sub_left
      (interval_integrable h.finite ha ht) (interval_integrable h.finite ha hs),interval_eq hst]
    exact he.trans (le_abs_self _)
  · exact he.trans (integral_mono_measure
      (Measure.restrict_mono_set _ (Ioo_subset_Ioo hs.1 ht.2)) h.nonneg h.finite)

theorem bound (hab : 1 ≤ b-a) (m : ℕ) (ht : t ∈ Icc a b) :
    form m (v t) (v t) ≤ 2 * ∫ r, q r ∂length a b := by
  let c := ∫ r, q r ∂length a b
  have hi : ∀ᵐ s ∂length a b, form m (v t) (v t) - c ≤ q s := by
    filter_upwards [h.order,ae_restrict_mem measurableSet_Ioo] with s hq hs
    obtain ⟨u,hu,he⟩ := hq
    have hh := (abs_le.mp (h.increment m (Ioo_subset_Icc_self hs) ht).2).2
    rw [← hu] at hh
    have hb := (le_abs_self _).trans (form_bound m u (Hs.physical zero_le_one u))
    have hc := mul_le_mul_of_nonneg_left (Hs.physical_norm_le zero_le_one u) (norm_nonneg u)
    change form m (v t) (v t) - form m _ _ ≤ c at hh
    nlinarith [sq_nonneg ‖w s‖]
  have hh := integral_mono_ae (integrable_const _) h.finite hi
  rw [integral_const,Measure.real,length,Measure.restrict_apply_univ,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith),smul_eq_mul] at hh
  have hc : 0 ≤ c := integral_nonneg_of_ae h.nonneg
  change (b-a) * (form m (v t) (v t) - c) ≤ c at hh
  change _ ≤ 2 * c
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_right hab
    (by linarith : 0 ≤ form m (v t) (v t) - c)
  linarith

theorem trace (hab : 1 ≤ b-a) :
    ∃ z : ℝ → Hs (1/2) 2 E, ContinuousOn z (Icc a b) ∧ ∀ t ∈ Icc a b,
      Hs.physical (by norm_num) (z t) = v t ∧ ‖z t‖^2 ≤ 2 * ∫ r, q r ∂length a b := by
  have hh (t : ℝ) : ∃ u : Hs (1/2) 2 E, t ∈ Icc a b →
      Hs.physical (by norm_num) u = v t ∧ ‖u‖^2 ≤ 2 * ∫ r, q r ∂length a b := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨u,hu⟩ := member (v t) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (integral_nonneg_of_ae h.nonneg)) (fun m => h.bound hab m ht)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose z hz using hh
  refine ⟨z,half_continuous z (h.path.continuous.congr fun t ht => (hz t ht).1)
    (primitive_continuous (by linarith : a ≤ b) h.finite) ?_,hz⟩
  intro t ht s hs m
  rw [(hz t ht).1,(hz s hs).1]
  exact (le_abs_self _).trans (h.increment m hs ht).1

end Energy
end Curvature.Initial.ProductTrace
