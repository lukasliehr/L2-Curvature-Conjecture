import Curvature.ScalarRegion.MetricNorm.Pointwise
import Curvature.ScalarRegion.MetricNorm.Measure

/-!
# Comparison of coordinate Sobolev norms

Lemma 124.3 (`st:fd187-1:metric-norm`). The value and the
differential need no compatibility condition. A complex target
is viewed as a real inner product space throughout.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.MetricNorm
open Harmonic (X)
open SpatialCap (Comparable)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : ℝ}

theorem scale (hΛ : 1 ≤ Λ) : (Λ ^ (5/4:ℝ))^2 = Λ ^ (3/2:ℝ) * Λ := by
  have hp := zero_lt_one.trans_le hΛ
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add_one hp.ne']
  norm_num

theorem pointwise (hΛ : 1 ≤ Λ) {G : Chart.Form X}
    (hs : ∀ u v, G u v = G v u) (hc : Comparable Λ G) (F : X →L[ℝ] E) :
    density G * ‖length G F‖^2 ≤ (Λ^(5/4:ℝ))^2 * ‖euclideanLength F‖^2 ∧
    ‖euclideanLength F‖^2 ≤ (Λ^(5/4:ℝ))^2 * (density G * ‖length G F‖^2) := by
  have hp := zero_lt_one.trans_le hΛ
  obtain ⟨hl,hu⟩ := (SpatialCap.density_bound hΛ hs hc).1
  obtain ⟨h₁,h₂⟩ := lengthSq_bounds F hΛ hs hc
  have he : 0 ≤ euclideanSq F := by unfold euclideanSq; positivity
  have hn := (mul_nonneg (inv_nonneg.mpr hp.le) he).trans h₁
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,length_sq F hΛ hs hc,
    euclideanLength,Real.sq_sqrt he,scale hΛ]
  rw [neg_div,Real.rpow_neg hp.le] at hl
  constructor
  · rw [mul_assoc]
    exact mul_le_mul hu h₂ hn (by positivity)
  · have hh : 1 ≤ Λ ^ (3/2:ℝ) * density G :=
      (inv_le_iff_one_le_mul₀' (by positivity : 0 < Λ ^ (3/2:ℝ))).mp hl
    calc
      _ ≤ Λ * lengthSq G F := (inv_mul_le_iff₀ hp).mp h₁
      _ ≤ (Λ ^ (3/2:ℝ) * density G) * (Λ * lengthSq G F) :=
        le_mul_of_one_le_left (mul_nonneg hp.le hn) hh
      _ = _ := by ring

theorem comparison (hΛ : 1 ≤ Λ) {G : X → Chart.Form X} {A : Set X}
    (hA : MeasurableSet A) (hs : ∀ᵐ x ∂volume.restrict A, ∀ v w, G x v w = G x w v)
    (hc : ∀ᵐ x ∂volume.restrict A, Comparable Λ (G x))
    (hG : AEStronglyMeasurable G (volume.restrict A)) (f : X → E) (F : X → (X →L[ℝ] E)) :
    size G A f F ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * euclideanSize A f F ∧
    euclideanSize A f F ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * size G A f F := by
  have hp := zero_lt_one.trans_le hΛ
  have hpos : 0 ≤ Λ ^ (5/4:ℝ) := by positivity
  have h₁ := weighted_sq hA hG f
  have h₂ := lp_sq (volume.restrict A) f
  have h₃ := weighted_sq hA hG (fun x => length (G x) (F x))
  have h₄ := lp_sq (volume.restrict A) (fun x => euclideanLength (F x))
  rw [size,euclideanSize,mul_add,mul_add]
  refine ⟨add_le_add (integral_bound h₁ h₂ hpos ?_) (integral_bound h₃ h₄ hpos ?_),
    add_le_add (integral_bound h₂ h₁ hpos ?_) (integral_bound h₄ h₃ hpos ?_)⟩
  · filter_upwards [hs,hc] with x hx hc'
    rw [scale hΛ]
    exact mul_le_mul_of_nonneg_right (((SpatialCap.density_bound hΛ hx hc').1.2).trans
      (le_mul_of_one_le_right (by positivity) hΛ)) (sq_nonneg _)
  · filter_upwards [hs,hc] with x hx hc' using (pointwise hΛ hx hc' (F x)).1
  · filter_upwards [hs,hc] with x hx hc'
    have hh := (SpatialCap.density_bound hΛ hx hc').1.1
    rw [neg_div,Real.rpow_neg hp.le] at hh
    have hd : 1 ≤ Λ ^ (3/2:ℝ) * density (G x) :=
      (inv_le_iff_one_le_mul₀' (by positivity : 0 < Λ ^ (3/2:ℝ))).mp hh
    rw [scale hΛ,← mul_assoc]
    apply le_mul_of_one_le_left (sq_nonneg _)
    exact hd.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hΛ)
      (Real.sqrt_nonneg _))
  · filter_upwards [hs,hc] with x hx hc' using (pointwise hΛ hx hc' (F x)).2

end Curvature.ScalarRegion.MetricNorm
