import Curvature.ScalarRegion.MetricNorm.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.Instances.Matrix

/-!
# Measurability and weighted square integrals

Lemma 124.3 (`st:fd187-1:metric-norm`). The global formula using
the adjugate extends the inverse matrix measurably even off the
specified set. All integrals are extended nonnegative integrals.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.ScalarRegion.MetricNorm
open Harmonic (X)
open Sobolev (axis)
open SpatialCap (matrix)

theorem matrix_continuous : Continuous (SpatialCap.matrix : Chart.Form X → _) :=
  continuous_matrix fun _ _ => (continuous_id.clm_apply continuous_const).clm_apply continuous_const

theorem density_continuous : Continuous density := matrix_continuous.matrix_det.sqrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem measurable_length {α : Type*} [MeasurableSpace α] {g : α → Chart.Form X}
    {d : α → (X →L[ℝ] E)} (hg : StronglyMeasurable g) (hd : StronglyMeasurable d) :
    Measurable (fun x => length (g x) (d x)) := by
  have ha (i j : Fin 3) : Measurable (fun x => (matrix (g x))⁻¹ i j) := by
    have hc : Continuous (fun G : Chart.Form X => (matrix G).adjugate i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp matrix_continuous.matrix_adjugate)
    simp only [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul]
    exact (matrix_continuous.matrix_det.comp_stronglyMeasurable hg).measurable.inv.mul
      (hc.comp_stronglyMeasurable hg).measurable
  have h (i : Fin 3) : StronglyMeasurable (fun x => d x (axis i)) :=
    (show Continuous (fun F : X →L[ℝ] E => F (axis i)) from
      continuous_id.clm_apply continuous_const).comp_stronglyMeasurable hd
  refine Real.continuous_sqrt.measurable.comp (show Measurable
    (fun x => lengthSq (g x) (d x)) from ?_)
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (ha i j).mul ((h i).inner (h j)).measurable

omit [InnerProductSpace ℝ E] in
theorem lp_sq (μ : Measure X) (f : X → E) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂μ := by
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.coe_ofNat,
    NNReal.coe_ofNat,ENNReal.rpow_two] using
    eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

variable {G : X → Chart.Form X} {A : Set X}

omit [InnerProductSpace ℝ E] in
theorem weighted_sq (hA : MeasurableSet A) (hG : AEStronglyMeasurable G (volume.restrict A))
    (f : X → E) :
    eLpNorm f 2 ((measure G).restrict A) ^ 2 =
      ∫⁻ x in A, ENNReal.ofReal (density (G x) * ‖f x‖^2) := by
  have hw : AEMeasurable (fun x => ENNReal.ofReal (density (G x))) (volume.restrict A) :=
    (density_continuous.comp_aestronglyMeasurable hG).aemeasurable.ennreal_ofReal
  rw [lp_sq,measure,restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_congr fun _ => (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

theorem integral_bound {f g : X → ℝ} {a b : ℝ≥0∞}
    (ha : a^2 = ∫⁻ x in A, ENNReal.ofReal (f x))
    (hb : b^2 = ∫⁻ x in A, ENNReal.ofReal (g x)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂volume.restrict A, f x ≤ c^2 * g x) :
    a ≤ ENNReal.ofReal c * b := by
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,ENNReal.rpow_two,
    mul_pow,ha,hb,← ENNReal.ofReal_pow hc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun x hx => ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hx

end Curvature.ScalarRegion.MetricNorm
