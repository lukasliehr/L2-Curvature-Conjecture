import Curvature.Heat.Scale.Integral.Dilation

/-!
# Resolvent truncations and their uniform error after multiplication

Lemma 49.3 (`st:fm062-1:scale`). Compare the omitted tails after
multiplication by the spectral coordinate. The proof bounds the
error even at zero, without taking any negative power there.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Heat.Scale

open Interpolation (kernel c)

open Interpolation (integrable_kernel)

variable {s : ℝ} {y : Y} {n m : ℕ}

theorem scaled_le (hs : s ∈ Ioo (0:ℝ) 1) (y : Y) {t : ℝ} (ht : 0 < t) :
    (y:ℝ) * scaled s y t ≤ kernel s t := by
  have hp := y.property.1
  have hd : (y:ℝ) * (1+t^2) ≤ (y:ℝ) + t^2 := by
    rw [mul_add,mul_one]
    exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) y.property.2)
  have he : scaled s y t ≤ integrand s t y :=
    mul_le_of_le_one_left (integrand_nonneg s ht y) (Real.rpow_le_one hp y.property.2 hs.1.le)
  refine (mul_le_mul_of_nonneg_left he hp).trans ?_
  rw [integrand_apply s ht,kernel,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (show (y:ℝ) * t ^ (1-2*s) * (1+t^2) = t ^ (1-2*s) * ((y:ℝ) * (1+t^2))
    from by ring).trans_le (mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg ht.le _))

theorem error_bound (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) (y : Y) :
    (y:ℝ) * (c s - g s n y) ∈ Icc 0 (c s - k s n endpoint) := by
  refine ⟨mul_nonneg y.property.1 (sub_nonneg.mpr (g_le hs n y)),?_⟩
  rcases y.property.1.eq_or_lt with hy|hy
  · rw [← hy,zero_mul,← g_one hs]
    exact sub_nonneg.mpr (g_le hs n endpoint)
  obtain ⟨hi,he⟩ := scaled_integral hs hy
  let V := Ioi (0:ℝ) \ cut n
  have hu : IntegrableOn (scaled s y) V := hi.mono_set sdiff_subset
  have hv : IntegrableOn (kernel s) V := (integrable_kernel hs).mono_set sdiff_subset
  have h := setIntegral_mono_on (hu.const_mul (y:ℝ)) hv
    (measurableSet_Ioi.diff (cut_measurable n)) (fun _ ht => scaled_le hs y ht.1)
  rw [integral_const_mul,setIntegral_sdiff (cut_measurable n) hi (cut_pos n),
    setIntegral_sdiff (cut_measurable n) (integrable_kernel hs) (cut_pos n),he] at h
  rw [k_real,g_integral hs]
  exact h

theorem difference_bound (hs : s ∈ Ioo (0:ℝ) 1) (hnm : n ≤ m) (y : Y) :
    symbol s y * (k s m y - k s n y) ^ 2 ≤ c s * (k s m y - k s n y) := by
  rw [sq,← mul_assoc,mul_sub (symbol s y)]
  have hu : g s m y - g s n y ≤ c s :=
    (sub_le_self _ (g_nonneg hs n y)).trans (g_le hs m y)
  exact mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (k_mono s hnm y))

end Curvature.Heat.Scale
