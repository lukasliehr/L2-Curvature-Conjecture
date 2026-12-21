import Curvature.Regional.Estimate.Volume

/-!
# An essential supremum on each full time slice

For `st:global-maximal:regional-estimate`, use the actual error
array of the single Cartan potential. Integration of the essential
supremum costs no factor since the clock interval has volume one.
No pointwise bound on a particular exceptional slice is needed.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration
attribute [local instance] sliceCountable
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)
variable {terminal : Bool} (R : UnitSlab terminal)

def errorLength : R.M → ℝ := R.arrayLength (R.potential.error R.C)

def errorSize (s : ℝ) : ℝ≥0∞ := eLpNorm (errorLength R) ⊤ (slice R s)

theorem error_continuous : Continuous (errorLength R) :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ =>
      (R.potential.smooth_error R.C i j k).mdifferentiable.continuous.pow 2).sqrt

theorem error_measurable : Measurable (errorSize R) :=
  Cartan.Mixed.measurable_lp (R.cartan.slab.measurable_slice b₃)
    (error_continuous R).measurable ⊤

theorem error_eq :
    eLpNorm (errorSize R) 2 (volume.restrict R.J.carrier) = R.remainder := by
  have he (p : R.M) : (Real.toNNReal (errorLength R p) : ℝ) = errorLength R p :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  unfold UnitSlab.remainder UnitSlab.arrayMixed
  unfold errorLength at he
  simp only [Cartan.Mixed.Size.eval,he]
  rfl

theorem time_bound : (∫⁻ s in R.J.carrier, errorSize R s) ≤ R.remainder := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    ((error_measurable R).aestronglyMeasurable (μ := volume.restrict R.J.carrier))
  rw [Measure.restrict_apply_univ,unit_volume R,ENNReal.one_rpow,mul_one,error_eq,
    eLpNorm_one_eq_lintegral_enorm] at h
  simpa only [enorm_eq_self] using h

variable {R} {D : Set R.M} {m : ℕ} {W : Field R (m+1)}

theorem weighted_bound (hw : ContinuousFieldOn R W D) (hd : MeasurableSet D) :
    (∫⁻ p in D, ‖length R W p‖ₑ ^ 2 * ‖errorLength R p‖ₑ ∂R.dV) ≤
      energy R W D ^ 2 * R.remainder := by
  have hm := (measurable_mask hd hw.norm).enorm.pow_const (2:ℕ)
  let f := fun p => ‖D.indicator (length R W) p‖ₑ ^ 2 * ‖errorLength R p‖ₑ
  have hf : Measurable f := hm.mul (error_continuous R).measurable.enorm
  have he : D.indicator (fun p => ‖length R W p‖ₑ ^ 2 * ‖errorLength R p‖ₑ) = f := by
    funext p
    by_cases hp : p ∈ D <;> simp [f,hp]
  rw [← lintegral_indicator hd,he]
  refine (volume_bound R hf (B := fun s => energy R W D ^ 2 * errorSize R s) ?_).trans ?_
  · intro s
    refine le_trans ?_ (mul_le_mul_left (slice_bound hw hd s) (errorSize R s.val))
    rw [← lintegral_mul_const _ hm]
    apply lintegral_mono_ae
    filter_upwards [enorm_ae_le_eLpNormEssSup (errorLength R) (slice R s.val)] with p hp
    exact mul_le_mul_right (show ‖errorLength R p‖ₑ ≤ errorSize R s.val by
      rw [errorSize,eLpNorm_exponent_top]; exact hp) _
  · rw [lintegral_const_mul _ (error_measurable R)]
    exact mul_le_mul_right (time_bound R) _

end Curvature.Regional
