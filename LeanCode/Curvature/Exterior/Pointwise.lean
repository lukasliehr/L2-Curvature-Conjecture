import Curvature.Einstein.BottomConstraints.Slices
import Curvature.Exterior.Input
import Curvature.Optical.PositiveMaps.Spaces
import Curvature.Sobolev.Embedding

/-!
# Pointwise lapse estimates on the closed slab

For `st:fd094-1:rescale` and `st:fd094-1:velocity`, the positive
slice density transfers almost everywhere bounds to Euclidean space.
Joint continuity includes the endpoints, using the derivative within
the slab before restriction to a spatial slice.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Einstein (X Mat Sym SpatialVector point spacePart)
open Einstein.BottomConstraints (domain mem_domain inclusion_derivative)
open Parabolic.Graph (metricGradient gradientLength)
open Sobolev (axis classicalGradient)

variable {p : Parameters} {η t : ℝ} {f : Fields}

namespace Fields

def logDerivative (f : Fields) (z : X) : SpatialVector :=
  WithLp.toLp 2 fun i : Fin 3 => fderivWithin ℝ (Real.log ∘ f.n) f.D z (axis i.succ)

def logVector (f : Fields) (z : X) : SpatialVector :=
  euclideanOperator (f.g z).val⁻¹ (f.logDerivative z)

def accelerationSize (f : Fields) (z : X) : ℝ :=
  Real.sqrt (RicciCoordinates.form (f.g z).val (f.logVector z) (f.logVector z))

end Fields

namespace Input
variable (d : Input p η f)
include d

omit d in
theorem point_mem (ht : t ∈ Icc 0 f.S) (x : SpatialVector) : point t x ∈ f.D :=
  mem_domain.mpr ⟨ht,mem_univ _⟩

theorem log_smooth : ContDiffOn ℝ ∞ (Real.log ∘ f.n) f.D :=
  d.geometry.lapse_smooth.log fun z hz => (d.geometry.positive z hz).ne'

theorem logDerivative_eq (ht : t ∈ Icc 0 f.S) (x : SpatialVector) :
    f.logDerivative (point t x) = classicalGradient (Real.log ∘ f.lapse t) x := by
  have hd := (d.log_smooth.differentiableOn (by simp) _ (point_mem (f := f) ht x)).hasFDerivWithinAt
  have h := hd.comp_hasFDerivAt x (inclusion_derivative t x) (Eventually.of_forall (point_mem (f := f) ht))
  apply PiLp.ext
  intro i
  change fderivWithin ℝ (Real.log ∘ f.n) f.D (point t x) (axis i.succ) =
    fderiv ℝ ((Real.log ∘ f.n) ∘ point t) x (axis i)
  rw [h.fderiv,ContinuousLinearMap.comp_apply,Einstein.CanonicalData.sliceIn_axis]

theorem accelerationSize_eq (ht : t ∈ Icc 0 f.S) (x : SpatialVector) :
    f.accelerationSize (point t x) = f.logLength t x := by
  unfold Fields.accelerationSize Fields.logVector
  rw [d.logDerivative_eq ht]
  rfl

theorem accelerationSize_continuous : ContinuousOn f.accelerationSize f.D := by
  have hg : ContDiffOn ℝ ∞ (fun z => (f.g z).val) f.D := by
    let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Mat 3 :=
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (Einstein.symmetric_entry d.geometry.spatial_smooth i))
  have hi := MatrixBounds.smooth_inverse hg fun z hz => (d.geometry.definite z hz).det_pos.ne'
  have hu : ContinuousOn f.logDerivative f.D :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun _ =>
      ((d.log_smooth.fderivWithin d.geometry.unique
        (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).continuousOn.clm_apply continuousOn_const))
  have hv : ContinuousOn f.logVector f.D :=
    (Optical.PositiveMaps.operator.continuous.comp_continuousOn hi.continuousOn).clm_apply hu
  have hm : ContinuousOn (fun z => RicciCoordinates.form (f.g z).val) f.D := by
    unfold RicciCoordinates.form
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (Einstein.symmetric_entry d.geometry.spatial_smooth i j).continuousOn.smul continuousOn_const
  exact ((hm.clm_apply hv).clm_apply hv).sqrt

theorem continuous_logLength (ht : t ∈ Icc 0 f.S) : Continuous (f.logLength t) := by
  have hc : Continuous (point t) := Einstein.spacetime.continuous.comp
    (continuous_const.prodMk continuous_id)
  rw [← show f.accelerationSize ∘ point t = f.logLength t from funext (d.accelerationSize_eq ht)]
  exact continuousOn_univ.mp (d.accelerationSize_continuous.comp hc.continuousOn
    (fun x _ => point_mem (f := f) ht x))

theorem pointwise (ht : t ∈ Icc 0 f.S) {u : SpatialVector → ℝ} {b : ℝ}
    (hu : Continuous u) (hb : 0 ≤ b) (h : eLpNorm u ⊤ (f.μ t) ≤ ENNReal.ofReal b)
    (x : SpatialVector) : |u x| ≤ b := by
  have hc := (contDiffOn_univ.mp (d.patch ht).smooth_metric).continuous
  have hm := hc.matrix_det.sqrt.measurable.ennreal_ofReal
  have hh : ∀ᵐ y ∂f.μ t, ‖u y‖ₑ ≤ ENNReal.ofReal b :=
    (enorm_ae_le_eLpNormEssSup u (f.μ t)).mono fun _ hy => hy.trans h
  have ha : ∀ᵐ y ∂volume, ‖u y‖ₑ ≤ ENNReal.ofReal b := by
    filter_upwards [(ae_withDensity_iff' hm.aemeasurable).mp hh] with y hy
    exact hy (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr
      ((d.patch ht).positive y (mem_univ _)).det_pos)).ne'
  rw [← Real.norm_eq_abs,← ENNReal.ofReal_le_ofReal_iff hb,ofReal_norm]
  refine (le_iSup (fun y => ‖u y‖ₑ) x).trans ?_
  rw [Sobolev.continuous_sup_eq_eLpNorm hu,eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_enorm_bound ha

theorem log_le (ht : t ∈ Icc 0 f.S) (x : SpatialVector) :
    f.logLength t x ≤ p.K * η :=
  (le_abs_self _).trans (d.pointwise ht (d.continuous_logLength ht)
    (mul_nonneg (zero_le_one.trans p.size) d.small.1) (d.log t ht) x)

theorem deviation_le (ht : t ∈ Icc 0 f.S) (x : SpatialVector) :
    |1 - f.lapse t x| ≤ p.K * η^2 := by
  have hc : Continuous (point t) := Einstein.spacetime.continuous.comp
    (continuous_const.prodMk continuous_id)
  have hn : Continuous (f.lapse t) := continuousOn_univ.mp
    (d.geometry.lapse_smooth.continuousOn.comp hc.continuousOn (fun y _ => point_mem (f := f) ht y))
  exact d.pointwise ht (continuous_const.sub hn)
    (mul_nonneg (zero_le_one.trans p.size) (sq_nonneg _)) (d.deviation t ht) x

end Input
end Curvature.Exterior
