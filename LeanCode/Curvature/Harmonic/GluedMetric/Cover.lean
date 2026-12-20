import Curvature.Harmonic.Finish.Coefficient.Norms
import Curvature.Harmonic.MetricChange.Basic

/-!
# Summing the metric estimate over a finite cover

For `st:fd019-3:glued-metric`, all target patches are restrictions of
one chart. The patches may overlap or be empty. Finiteness of the global
norm follows from the estimate and is not required in the argument.
-/

open Filter MeasureTheory Metric Set Finset
open scoped ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.MetricChange
open Extension.Ball.Density

variable {A : Type*} [Fintype A] {U : Set X} {V : A → Set X}
    {E : Type*} [NormedAddCommGroup E]

theorem two_cover (hc : U ⊆ ⋃ a, V a) (f : X → E) :
    eLpNorm f 2 (volume.restrict U) ≤ ∑ a, eLpNorm f 2 (volume.restrict (V a)) := by
  have he (S : Set X) : eLpNorm f 2 (volume.restrict S) ^ 2 = ∫⁻ x in S, ‖f x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume.restrict S)
      (p := 2) two_ne_zero
  have h := lintegral_iUnion_le (μ := volume) V (fun x => ‖f x‖ₑ ^ 2)
  rw [tsum_fintype] at h
  simp_rw [← he] at h
  apply (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hc)).trans
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two,ENNReal.rpow_two]
  refine h.trans ?_
  simp only [sq, Finset.sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_right (single_le_sum
    (f := fun a => eLpNorm f 2 (volume.restrict (V a))) (fun _ _ => zero_le) (mem_univ i)) _

theorem top_cover (hc : U ⊆ ⋃ a, V a) (f : X → E) :
    eLpNorm f ⊤ (volume.restrict U) ≤ ∑ a, eLpNorm f ⊤ (volume.restrict (V a)) := by
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hc)).trans ?_
  simp only [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ((ae_restrict_iUnion_iff _ _).mpr fun a => ?_)
  filter_upwards [enorm_ae_le_eLpNormEssSup f (volume.restrict (V a))] with x hx
  exact hx.trans (single_le_sum (f := fun b => eLpNormEssSup f (volume.restrict (V b)))
    (fun _ _ => zero_le) (mem_univ a))

theorem target_cover (hc : U ⊆ ⋃ a, V a) (H : X → RicciCoordinates.Mat 3) :
    targetSize U H ≤ ∑ a, targetSize (V a) H := by
  simp only [targetSize,sum_add_distrib]
  exact add_le_add (top_cover hc H) (add_le_add (add_le_add (two_cover hc H)
    (two_cover hc (D₁ H))) (two_cover hc (D₂ H)))

theorem beta_le_target (g : X → RicciCoordinates.Mat 3) :
    Finish.beta g ≤ targetSize (ball 0 4) (g - 1) := by
  rw [Finish.beta,add_comm]
  exact add_le_add le_rfl (Finish.h2_le_sum _ _)

end Curvature.Harmonic.MetricChange
