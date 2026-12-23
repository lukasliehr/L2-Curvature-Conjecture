import Curvature.ProductSlab.Impulse.SourceWindow
import Curvature.ProductSlab.MeasureBounds

/-!
# The time integral of the slice norms of a source

For `st:fd161-2:spectral-impulses`. The slice norms `‖dG(s)‖_{2,s}` of a measurable curve of
classes are almost everywhere measurable in s, by a joint Borel version of the gradients. With the
bound `n ≥ 1/2` the Cauchy-Schwarz inequality in time gives
`B_G = ∫_I‖dG(s)‖_{2,s}ds ≤ √(2|I|)‖dG‖_{L²(dV;I)}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Angular (Space)
open Optical.NormalizedPhase.Interval (incl)
open Restart.Completed (HomOne length cov leafVolume_ac)
open TransportCap (square_norm)

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The number `B_G = ∫_I‖dG(s)‖_{2,s}ds`. -/
def sliceMass (F : ℝ → HomOne) : ℝ≥0∞ := ∫⁻ s in Icc W.a W.b, gradientSize (D.leaf s) (F s)

variable {F F' : ℝ → HomOne}

theorem sliceMass_congr (h : F =ᵐ[stripTime W.a W.b] F') : sliceMass D W F = sliceMass D W F' := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with s hs
  rw [hs]

/-- The slice norms are measurable in time. -/
theorem gradient_aemeasurable (hF : AEStronglyMeasurable F (stripTime W.a W.b)) :
    AEMeasurable (fun s => gradientSize (D.leaf s) (F s)) (stripTime W.a W.b) := by
  obtain ⟨P,hP⟩ := joint_gradient hF
  have hm : Measurable fun q : W.J × Space =>
      length (D.form W q.1 q.2) (cov (P (incl q))) :=
    length_borel D (hP.measurable.comp (incl_measurable W).measurable)
  have h₂ := D.norm_measurable W hm.enorm (p := 2) ENNReal.ofNat_ne_top
  have he : (fun r : W.J => gradientSize (D.leaf r) (F r)) =ᵐ[W.dt]
      D.norm W 2 fun q => length (D.form W q.1 q.2) (cov (P (incl q))) := by
    filter_upwards [ae_window W hP.slices] with r hr
    rw [gradientSize,Framed.norm,← D.volume_form W r,← D.leaf_eq W r]
    refine eLpNorm_congr_ae ?_
    filter_upwards [leafVolume_ac.ae_le hr] with x hx
    rw [← hx,D.leaf_eq W r]
    rfl
  have h₃ : MeasurePreserving (Subtype.val : W.J → ℝ) W.dt (stripTime W.a W.b) :=
    measurePreserving_subtype_coe measurableSet_Icc
  rw [← h₃.map_eq]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).aemeasurable_map_iff.mpr
    (h₂.aemeasurable.congr he.symm)

variable {D W} {lam K : ℝ} (hc : D.Cut W lam K)
include hc

/-- The bound `B_G ≤ √(2|I|)‖dG‖_{L²(dV;I)}`. -/
theorem sliceMass_le (hF : AEStronglyMeasurable F (stripTime W.a W.b)) :
    sliceMass D W F ≤ ENNReal.ofReal √(2 * (W.b - W.a)) * D.homNorm W F := by
  have h₁ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
    (gradient_aemeasurable D W hF).aestronglyMeasurable
  have he : (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal : ℝ) = 1/2 := by norm_num
  rw [eLpNorm_one_eq_lintegral_enorm,Measure.restrict_apply_univ,he,Real.volume_Icc] at h₁
  simp only [enorm_eq_self] at h₁
  have h₂ : eLpNorm (fun s => gradientSize (D.leaf s) (F s)) 2 (stripTime W.a W.b) ^ 2 ≤
      2 * D.homNorm W F ^ 2 := by
    rw [enorm_square,Framed.homNorm_sq,← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    rw [enorm_eq_self]
    exact (hc.slice_bounds hs _).2
  have hl : 0 ≤ 2 * (W.b - W.a) := mul_nonneg zero_le_two (sub_nonneg.mpr W.lt.le)
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ((pow_le_pow_left' h₁ 2).trans ?_)
  rw [mul_pow,Framed.root_sq,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt hl,
    ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_right_comm]
  exact mul_le_mul_left h₂ _

omit hc in
/-- The numbers `B_G` are subadditive. -/
theorem sliceMass_add (hc : D.Cut W lam K) (F F' : HomForcing W.a W.b) :
    sliceMass D W (F + F' : HomForcing W.a W.b) ≤ sliceMass D W F + sliceMass D W F' := by
  rw [sliceMass,sliceMass,sliceMass,
    ← lintegral_add_left' (gradient_aemeasurable D W (Lp.aestronglyMeasurable F))]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_add F F',ae_restrict_mem measurableSet_Icc] with s hs hm
  have hG : Chart.IsMetricOn (D.leaf s) univ := by
    rw [D.leaf_apply W hm]
    exact D.form_metric W ⟨s,hm⟩
  have h := gradientSize_triangle (hc.leafMetrics.elliptic s hm) hG (F s + F' s) (F s)
  rwa [add_sub_cancel_left,← Pi.add_apply,← hs] at h

theorem sliceMass_finite (F : HomForcing W.a W.b) : sliceMass D W F < ⊤ := by
  refine (sliceMass_le hc (Lp.aestronglyMeasurable F)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact (hc.hom_bounds F).1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Lp.eLpNorm_lt_top F))

end Curvature.ProductSlab.Impulse
